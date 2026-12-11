From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import Values Memory AST.
From compcert.cfrontend Require Import Ctypes Clight Cop.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaArithAux CertifiedEvaFloat CertifiedEvaDomain
  CertifiedEvaExprSound CertifiedEvaMemSound CertifiedEvaRelState
  CertifiedEvaRelTransfer CertifiedEvaListPool CertifiedEvaListTransfer
  CertifiedEvaListSound CertifiedEvaListLoadSound CertifiedEvaListStoreSound.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* CertifiedEvaListStoreMain.v                                               *)
(*                                                                           *)
(* Main CompCert 3.18 store soundness theorem `dlist_transfer_store_sound`:  *)
(* proves that every accepted store preserves `gamma_dlist_state` across     *)
(* frame stores, DPInit (vListInitialise), DPInsert (vListInsertEnd and      *)
(* vListInsertSorted), and DPRemove (uxListRemove), and proves that every    *)
(* non-frame store is region-disjoint from all `dl_frames` (preserving all   *)
(* scalar/struct `flow_slot`s in `q@0..79`, etc.).                           *)
(* ========================================================================= *)

Lemma list_field_valid_chunk_size : forall foff elem_ty,
  list_field_valid foff elem_ty = true ->
  0 <= foff /\ foff + size_chunk (chunk_of_btype elem_ty) <= list_hdr_size.
Proof.
  intros foff [|sz sg vol| | |et vol| | | |] H; simpl in H; try discriminate.
  - destruct sz, sg, vol; try discriminate; repeat rewrite orb_true_iff in H;
    destruct H as [[E|E]|E]; apply Z.eqb_eq in E; subst foff; simpl; unfold list_hdr_size; lia.
  - destruct vol; [discriminate|]; repeat rewrite orb_true_iff in H;
    destruct H as [[E|E]|E]; apply Z.eqb_eq in E; subst foff; simpl; rewrite size_chunk_mptr; unfold list_hdr_size; lia.
Qed.

Lemma item_field_valid_chunk_size : forall foff elem_ty,
  item_field_valid foff elem_ty = true ->
  0 <= foff /\ foff + size_chunk (chunk_of_btype elem_ty) <= list_item_size.
Proof.
  intros foff [|sz sg vol| | |et vol| | | |] H; simpl in H; try discriminate.
  - destruct sz, sg, vol; try discriminate; rewrite orb_true_iff in H;
    destruct H as [E|E]; apply Z.eqb_eq in E; subst foff; simpl; unfold list_item_size; lia.
  - destruct vol; [discriminate|]; rewrite orb_true_iff in H;
    destruct H as [E|E]; apply Z.eqb_eq in E; subst foff; simpl; rewrite size_chunk_mptr; unfold list_item_size; lia.
Qed.

(* Helper: store inside a single wr (disjoint from all lists, frees, frames, other raws) *)
Lemma store_inside_wr_preserves_rest : forall bs le m dls w wr chunk b ofs v m' dls_ph',
  Mem.store chunk m b ofs v = Some m' ->
  gamma_dlist_world bs le m dls w ->
  In wr (dw_raws w) ->
  b = dwr_b wr ->
  dwr_off wr <= ofs /\ ofs + size_chunk chunk <= dwr_off wr + list_hdr_size ->
  phase_active_lid dls_ph' = phase_active_lid (dl_phase dls) ->
  gamma_dlist_phase bs le m' w dls_ph' ->
  gamma_dlist_world bs le m'
    (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
       (dl_nodes dls) (dl_adj dls) (dl_idx_vars dls) (dl_num_vars dls)
       (dl_num_alias dls) (dl_frames dls) dls_ph') w /\
  (forall fv lo hi fb, In (fv, lo, hi) (dl_frames dls) ->
     Maps.PTree.get (pos_of_z fv) le = Some (Vptr fb Ptrofs.zero) ->
     region_disj b ofs (size_chunk chunk) fb lo (hi - lo)).
Proof.
  intros bs le m dls w wr chunk b ofs v m' dls_ph' Hst
    [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [Hnuma Hfrm]]]]]]]]]]]]]]
    Hinwr Eb Hrng Hphid Hph'.
  subst b.
  assert (Hdwl : forall wl, In wl (dw_lists w) -> wl_disj_reg wl (dwr_b wr) ofs (size_chunk chunk)).
  { intros wl Hinw; destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj)))))) wl wr Hinw Hinwr) as [_ [Ha Hb]].
    split; [eapply region_disj_sub; [exact Ha | lia | lia | lia | lia]
           |intros nd Hnd; eapply region_disj_sub; [exact (Hb nd Hnd) | lia | lia | lia | lia]]. }
  assert (Hld_wl : forall wl ch foff, In wl (dw_lists w) -> 0 <= foff -> foff + size_chunk ch <= list_hdr_size ->
            Mem.load ch m' (dwl_b wl) (dwl_off wl + foff) = Mem.load ch m (dwl_b wl) (dwl_off wl + foff)).
  { intros wl ch foff Hinw Hf1 Hf2; eapply region_disj_load_store_other; [exact Hst|].
    apply region_disj_sym; eapply region_disj_sub; [exact (proj1 (Hdwl wl Hinw)) | lia | lia | lia | lia]. }
  split.
  - unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
    split; [exact Hdisj | split; [|split; [|split; [|split; [exact Hph'|]]]]].
    + intros wl Hinw; destruct (Hwl wl Hinw) as [Hg Hl]; split;
      [eapply store_preserves_valid_dlist_geom; eassumption
      |intro Hact; eapply store_disj_wl_preserves_links; [exact Hst | exact (Hdwl wl Hinw) | apply Hl; congruence]].
    + intros r0 Hinr; eapply valid_list_hdr_store; [exact Hst | exact (Hwr r0 Hinr)].
    + intros f0 Hinf; eapply valid_item_region_store; [exact Hst | exact (Hwf f0 Hinf)].
    + split; [exact Hdl | split; [exact Hda | split; [exact Hdr | split; [exact Hdf | split; [exact Hdn | split; [exact Hadj | split; [|split; [|split; [|exact Hfrm]]]]]]]]].
      * intros x lid Hin; destruct (Hidx x lid Hin) as [Hv [wl [idx_nd [Hf [Hld Hpt]]]]]; destruct (find_wl_in _ _ _ Hf) as [Hinw _].
        split; [exact Hv | exists wl, idx_nd; split; [exact Hf | split; [rewrite Hld_wl by (try exact Hinw; try rewrite size_chunk_mptr; unfold list_off_idx, list_hdr_size; lia); exact Hld | exact Hpt]]].
      * intros x lid d Hin; destruct (Hnum x lid d Hin) as [Hv [Hd [wl [n_i [Hf [Hld [Hbd Hpt]]]]]]]; destruct (find_wl_in _ _ _ Hf) as [Hinw _].
        split; [exact Hv | split; [exact Hd | exists wl, n_i; split; [exact Hf | split; [rewrite Hld_wl by (try exact Hinw; simpl; unfold list_off_num, list_hdr_size; lia); exact Hld | split; [exact Hbd | exact Hpt]]]]].
      * intros x av Hin; destruct (Hnuma x av Hin) as [Hv [Hav [lid [wl [n_i [Hf [Hpt1 [Hld Hpt2]]]]]]]]; destruct (find_wl_in _ _ _ Hf) as [Hinw _].
        split; [exact Hv | split; [exact Hav | exists lid, wl, n_i; split; [exact Hf | split; [exact Hpt1 | split; [rewrite Hld_wl by (try exact Hinw; simpl; unfold list_off_num, list_hdr_size; lia); exact Hld | exact Hpt2]]]]].
  - intros fv lo hi fb Hinf Hpt; destruct (Hfrm fv lo hi Hinf) as [_ [_ [b0 [Hpt0 [_ [Fr _]]]]]].
    rewrite Hpt in Hpt0; injection Hpt0 as <-; eapply region_disj_sub; [exact (Fr wr Hinwr) | lia | lia | lia | lia].
Qed.

(* Helper: store inside a single wf (free item) *)
Lemma store_inside_wf_preserves_rest : forall bs le m dls w wf chunk b ofs v m' dls_ph',
  Mem.store chunk m b ofs v = Some m' ->
  gamma_dlist_world bs le m dls w ->
  In wf (dw_frees w) ->
  b = dwr_b wf ->
  dwr_off wf <= ofs /\ ofs + size_chunk chunk <= dwr_off wf + list_item_size ->
  (forall wl, In wl (dw_lists w) -> phase_active_lid dls_ph' <> Some (dwl_id wl) -> phase_active_lid (dl_phase dls) <> Some (dwl_id wl)) ->
  gamma_dlist_phase bs le m' w dls_ph' ->
  gamma_dlist_world bs le m'
    (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
       (dl_nodes dls) (dl_adj dls) (dl_idx_vars dls) (dl_num_vars dls)
       (dl_num_alias dls) (dl_frames dls) dls_ph') w /\
  (forall fv lo hi fb, In (fv, lo, hi) (dl_frames dls) ->
     Maps.PTree.get (pos_of_z fv) le = Some (Vptr fb Ptrofs.zero) ->
     region_disj b ofs (size_chunk chunk) fb lo (hi - lo)).
Proof.
  intros bs le m dls w wf chunk b ofs v m' dls_ph' Hst
    [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [Hnuma Hfrm]]]]]]]]]]]]]]
    Hinwf Eb Hrng Hphimp Hph'.
  subst b.
  assert (Hdwl : forall wl, In wl (dw_lists w) -> wl_disj_reg wl (dwr_b wf) ofs (size_chunk chunk)).
  { intros wl Hinw; destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wl wf Hinw Hinwf) as [Ha Hb].
    split; [eapply region_disj_sub; [exact Ha | lia | lia | lia | lia]
           |intros nd Hnd; eapply region_disj_sub; [exact (Hb nd Hnd) | lia | lia | lia | lia]]. }
  assert (Hld_wl : forall wl ch foff, In wl (dw_lists w) -> 0 <= foff -> foff + size_chunk ch <= list_hdr_size ->
            Mem.load ch m' (dwl_b wl) (dwl_off wl + foff) = Mem.load ch m (dwl_b wl) (dwl_off wl + foff)).
  { intros wl ch foff Hinw Hf1 Hf2; eapply region_disj_load_store_other; [exact Hst|].
    apply region_disj_sym; eapply region_disj_sub; [exact (proj1 (Hdwl wl Hinw)) | lia | lia | lia | lia]. }
  split.
  - unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
    split; [exact Hdisj | split; [|split; [|split; [|split; [exact Hph'|]]]]].
    + intros wl Hinw; destruct (Hwl wl Hinw) as [Hg Hl]; split;
      [eapply store_preserves_valid_dlist_geom; eassumption
      |intro Hact; eapply store_disj_wl_preserves_links; [exact Hst | exact (Hdwl wl Hinw) | exact (Hl (Hphimp wl Hinw Hact))]].
    + intros r0 Hinr; eapply valid_list_hdr_store; [exact Hst | exact (Hwr r0 Hinr)].
    + intros f0 Hinf; eapply valid_item_region_store; [exact Hst | exact (Hwf f0 Hinf)].
    + split; [exact Hdl | split; [exact Hda | split; [exact Hdr | split; [exact Hdf | split; [exact Hdn | split; [exact Hadj | split; [|split; [|split; [|exact Hfrm]]]]]]]]].
      * intros x lid Hin; destruct (Hidx x lid Hin) as [Hv [wl [idx_nd [Hf [Hld Hpt]]]]]; destruct (find_wl_in _ _ _ Hf) as [Hinw _].
        split; [exact Hv | exists wl, idx_nd; split; [exact Hf | split; [rewrite Hld_wl by (try exact Hinw; try rewrite size_chunk_mptr; unfold list_off_idx, list_hdr_size; lia); exact Hld | exact Hpt]]].
      * intros x lid d Hin; destruct (Hnum x lid d Hin) as [Hv [Hd [wl [n_i [Hf [Hld [Hbd Hpt]]]]]]]; destruct (find_wl_in _ _ _ Hf) as [Hinw _].
        split; [exact Hv | split; [exact Hd | exists wl, n_i; split; [exact Hf | split; [rewrite Hld_wl by (try exact Hinw; simpl; unfold list_off_num, list_hdr_size; lia); exact Hld | split; [exact Hbd | exact Hpt]]]]].
      * intros x av Hin; destruct (Hnuma x av Hin) as [Hv [Hav [lid [wl [n_i [Hf [Hpt1 [Hld Hpt2]]]]]]]]; destruct (find_wl_in _ _ _ Hf) as [Hinw _].
        split; [exact Hv | split; [exact Hav | exists lid, wl, n_i; split; [exact Hf | split; [exact Hpt1 | split; [rewrite Hld_wl by (try exact Hinw; simpl; unfold list_off_num, list_hdr_size; lia); exact Hld | exact Hpt2]]]]].
  - intros fv lo hi fb Hinf Hpt; destruct (Hfrm fv lo hi Hinf) as [_ [_ [b0 [Hpt0 [_ [_ Ff]]]]]].
    rewrite Hpt in Hpt0; injection Hpt0 as <-; eapply region_disj_sub; [exact (Ff wf Hinwf) | lia | lia | lia | lia].
Qed.

(* Helper: store inside a single active list wl (either header or a node of wl) *)
Lemma store_inside_wl_preserves_other : forall bs le m dls w wl chunk b ofs v m'
  dls_ph' adj' idx' num' numa',
  Mem.store chunk m b ofs v = Some m' ->
  gamma_dlist_world bs le m dls w ->
  In wl (dw_lists w) ->
  ((b = dwl_b wl /\ dwl_off wl <= ofs /\ ofs + size_chunk chunk <= dwl_off wl + list_hdr_size) \/
   (exists nd, In nd (dwl_xs wl) /\ b = fst nd /\ snd nd <= ofs /\ ofs + size_chunk chunk <= snd nd + list_item_size)) ->
  phase_active_lid dls_ph' = Some (dwl_id wl) ->
  (forall w0, In w0 (dw_lists w) -> dwl_id w0 <> dwl_id wl -> phase_active_lid (dl_phase dls) <> Some (dwl_id w0)) ->
  gamma_dlist_phase bs le m' w dls_ph' ->
  (forall lid pv nv, In (lid, pv, nv) adj' -> In (lid, pv, nv) (dl_adj dls)) ->
  (forall x lid, In (x, lid) idx' ->
     In (x, lid) (dl_idx_vars dls) /\
     (lid = dwl_id wl -> region_disj b ofs (size_chunk chunk) (dwl_b wl) (dwl_off wl + list_off_idx) 8)) ->
  (forall x lid d, In (x, lid, d) num' ->
     In (x, lid, d) (dl_num_vars dls) /\
     (lid = dwl_id wl -> region_disj b ofs (size_chunk chunk) (dwl_b wl) (dwl_off wl + list_off_num) 4)) ->
  (forall x av, In (x, av) numa' ->
     In (x, av) (dl_num_alias dls) /\
     region_disj b ofs (size_chunk chunk) (dwl_b wl) (dwl_off wl + list_off_num) 4) ->
  gamma_dlist_world bs le m'
    (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
       (dl_nodes dls) adj' idx' num' numa' (dl_frames dls) dls_ph') w /\
  (forall fv lo hi fb, In (fv, lo, hi) (dl_frames dls) ->
     Maps.PTree.get (pos_of_z fv) le = Some (Vptr fb Ptrofs.zero) ->
     region_disj b ofs (size_chunk chunk) fb lo (hi - lo)).
Proof.
  intros bs le m dls w wl chunk b ofs v m' dls_ph' adj' idx' num' numa' Hst
    [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [Hnuma Hfrm]]]]]]]]]]]]]]
    Hinwl Hloc Hph_act Hother_act Hph' Hadj' Hidx' Hnum' Hnuma'.
  assert (Hdwl_oth : forall w0, In w0 (dw_lists w) -> dwl_id w0 <> dwl_id wl -> wl_disj_reg w0 b ofs (size_chunk chunk)).
  { intros w0 Hin0 Hne0; destruct (proj1 (proj2 (proj2 (proj2 Hdisj))) w0 wl Hin0 Hinwl Hne0) as [[Ha Hb] Hc].
    destruct Hloc as [[-> Hrng] | [nd [Hnd [-> Hrng]]]].
    - split; [eapply region_disj_sub; [exact Ha | lia | lia | lia | lia]
             |intros nd0 Hnd0; eapply region_disj_sub; [exact (Hb nd0 Hnd0) | lia | lia | lia | lia]].
    - destruct (Hc nd Hnd) as [Ha' Hb'].
      split; [eapply region_disj_sub; [exact Ha' | lia | lia | lia | lia]
             |intros nd0 Hnd0; eapply region_disj_sub; [exact (Hb' nd0 Hnd0) | lia | lia | lia | lia]]. }
  assert (Hld_oth : forall w0 ch foff, In w0 (dw_lists w) -> dwl_id w0 <> dwl_id wl ->
            0 <= foff -> foff + size_chunk ch <= list_hdr_size ->
            Mem.load ch m' (dwl_b w0) (dwl_off w0 + foff) = Mem.load ch m (dwl_b w0) (dwl_off w0 + foff)).
  { intros w0 ch foff Hin0 Hne0 Hf1 Hf2; eapply region_disj_load_store_other; [exact Hst|].
    apply region_disj_sym; eapply region_disj_sub; [exact (proj1 (Hdwl_oth w0 Hin0 Hne0)) | lia | lia | lia | lia]. }
  split.
  - unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
    split; [exact Hdisj | split; [|split; [|split; [|split; [exact Hph'|]]]]].
    + intros w0 Hin0; destruct (Hwl w0 Hin0) as [Hg Hl]; split;
      [eapply store_preserves_valid_dlist_geom; eassumption|].
      intro Hact; rewrite Hph_act in Hact; assert (Hne0 : dwl_id w0 <> dwl_id wl) by congruence.
      eapply store_disj_wl_preserves_links; [exact Hst | exact (Hdwl_oth w0 Hin0 Hne0) | exact (Hl (Hother_act w0 Hin0 Hne0))].
    + intros r0 Hinr; eapply valid_list_hdr_store; [exact Hst | exact (Hwr r0 Hinr)].
    + intros f0 Hinf; eapply valid_item_region_store; [exact Hst | exact (Hwf f0 Hinf)].
    + split; [exact Hdl | split; [exact Hda | split; [exact Hdr | split; [exact Hdf | split; [exact Hdn | split; [|split; [|split; [|split; [|exact Hfrm]]]]]]]]].
      * intros lid pv nv Hin; exact (Hadj lid pv nv (Hadj' lid pv nv Hin)).
      * intros x lid Hin; destruct (Hidx' x lid Hin) as [Hini Hdj].
        destruct (Hidx x lid Hini) as [Hv [w0 [idx_nd [Hf [Hld Hpt]]]]]; destruct (find_wl_in _ _ _ Hf) as [Hin0 Hid0].
        split; [exact Hv | exists w0, idx_nd; split; [exact Hf | split; [|exact Hpt]]].
        destruct (Z.eq_dec (dwl_id w0) (dwl_id wl)) as [Eeq | Hne].
        -- assert (w0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hin0 | exact Eeq | exact Hinwl | reflexivity]); subst w0.
           erewrite region_disj_load_store_other; [exact Hld | exact Hst | rewrite size_chunk_mptr; apply Hdj; congruence].
        -- rewrite Hld_oth by (try exact Hin0; try exact Hne; try rewrite size_chunk_mptr; unfold list_off_idx, list_hdr_size; lia); exact Hld.
      * intros x lid d Hin; destruct (Hnum' x lid d Hin) as [Hini Hdj].
        destruct (Hnum x lid d Hini) as [Hv [Hd [w0 [n_i [Hf [Hld [Hbd Hpt]]]]]]]; destruct (find_wl_in _ _ _ Hf) as [Hin0 Hid0].
        split; [exact Hv | split; [exact Hd | exists w0, n_i; split; [exact Hf | split; [|split; [exact Hbd | exact Hpt]]]]].
        destruct (Z.eq_dec (dwl_id w0) (dwl_id wl)) as [Eeq | Hne].
        -- assert (w0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hin0 | exact Eeq | exact Hinwl | reflexivity]); subst w0.
           erewrite region_disj_load_store_other; [exact Hld | exact Hst | simpl; apply Hdj; congruence].
        -- rewrite Hld_oth by (try exact Hin0; try exact Hne; simpl; unfold list_off_num, list_hdr_size; lia); exact Hld.
      * intros x av Hin; destruct (Hnuma' x av Hin) as [Hini Hdj].
        destruct (Hnuma x av Hini) as [Hv [Hav [lid [w0 [n_i [Hf [Hpt1 [Hld Hpt2]]]]]]]]; destruct (find_wl_in _ _ _ Hf) as [Hin0 Hid0].
        split; [exact Hv | split; [exact Hav | exists lid, w0, n_i; split; [exact Hf | split; [exact Hpt1 | split; [|exact Hpt2]]]]].
        destruct (Z.eq_dec (dwl_id w0) (dwl_id wl)) as [Eeq | Hne].
        -- assert (w0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hin0 | exact Eeq | exact Hinwl | reflexivity]); subst w0.
           erewrite region_disj_load_store_other; [exact Hld | exact Hst | simpl; exact Hdj].
        -- rewrite Hld_oth by (try exact Hin0; try exact Hne; simpl; unfold list_off_num, list_hdr_size; lia); exact Hld.
  - intros fv lo hi fb Hinf Hpt; destruct (Hfrm fv lo hi Hinf) as [_ [_ [b0 [Hpt0 [Fl _]]]]].
    rewrite Hpt in Hpt0; injection Hpt0 as <-; destruct (Fl wl Hinwl) as [Ha Hb].
    destruct Hloc as [[-> Hrng] | [nd [Hnd [-> Hrng]]]].
    + eapply region_disj_sub; [exact Ha | lia | lia | lia | lia].
    + eapply region_disj_sub; [exact (Hb nd Hnd) | lia | lia | lia | lia].
Qed.

(* Helper: node at index j in ring is disjoint from header@0..15 and every other node i <> j *)
Lemma ring_node_store_disj_hdr_field : forall bs m hb ho xs hi j sz_hdr foff_nd foff_hdr,
  valid_dlist_geom bs m hb ho xs hi ->
  let sent := (hb, ho + list_off_sent) in
  let ring := sent :: xs in
  (j < length ring)%nat ->
  (foff_nd = 8 \/ foff_nd = 16) ->
  (foff_hdr = 0 \/ foff_hdr = 8) ->
  sz_hdr <= 8 ->
  region_disj (fst (nth j ring sent)) (snd (nth j ring sent) + foff_nd) 8
              hb (ho + foff_hdr) sz_hdr.
Proof.
  intros bs m hb ho xs hi j sz_hdr foff_nd foff_hdr [_ [_ [_ [Hdh _]]]] sent ring Hj Hfnd Hfhdr Hsz.
  destruct j as [|j'].
  - simpl; unfold list_off_sent; right; right; lia.
  - assert (Hin : In (nth (S j') ring sent) xs) by (simpl; apply nth_In; simpl in Hj; lia).
    apply region_disj_sym; eapply region_disj_sub; [exact (Hdh _ Hin) | lia | unfold list_hdr_size; lia | lia | unfold list_item_size; lia].
Qed.

Lemma ring_node_store_disj_other_node : forall bs m hb ho xs hi j i foff_j foff_i,
  valid_dlist_geom bs m hb ho xs hi ->
  let sent := (hb, ho + list_off_sent) in
  let ring := sent :: xs in
  (j < length ring)%nat ->
  (i < length ring)%nat ->
  (foff_j = 8 \/ foff_j = 16) ->
  (foff_i = 8 \/ foff_i = 16) ->
  (i <> j \/ foff_i <> foff_j) ->
  region_disj (fst (nth j ring sent)) (snd (nth j ring sent) + foff_j) 8
              (fst (nth i ring sent)) (snd (nth i ring sent) + foff_i) 8.
Proof.
  intros bs m hb ho xs hi j i foff_j foff_i [_ [_ [_ [_ [Hpw _]]]]] sent ring Hj Hi Hfj Hfi [Hne | Hnef].
  - unfold ring, sent in *; unfold ring_pairwise_disj, node_addr in *.
    eapply region_disj_sub; [exact (Hpw j i (hb, ho + list_off_sent) Hj Hi ltac:(lia)) | lia | unfold list_item_size; lia | lia | unfold list_item_size; lia].
  - destruct (Nat.eq_dec j i) as [-> | Hnej].
    + destruct Hfj as [-> | ->]; destruct Hfi as [-> | ->]; try congruence; [right; left | right; right]; lia.
    + unfold ring, sent in *; unfold ring_pairwise_disj, node_addr in *.
      eapply region_disj_sub; [exact (Hpw j i (hb, ho + list_off_sent) Hj Hi Hnej) | lia | unfold list_item_size; lia | lia | unfold list_item_size; lia].
Qed.

Lemma rhs_is_num_delta_eval : forall ge e0 le m bs dls w wl rhs lid delta n0 v_wr,
  gamma_dlist_world bs le m dls w ->
  In wl (dw_lists w) ->
  dwl_id wl = lid ->
  Mem.load Mint32 m (dwl_b wl) (dwl_off wl + list_off_num) = Some (Vint n0) ->
  rhs_is_num_delta dls lid rhs delta = true ->
  Clight.eval_expr ge e0 le m (to_clight_expr rhs) v_wr ->
  v_wr = Vint (Int.repr (Int.unsigned n0 + delta)).
Proof.
  intros ge e0 le m bs dls w wl rhs lid delta n0 v_wr Hw Hinwl Hidwl Hln0 Hrhs Hevr.
  destruct Hw as [Hdisj [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hnum _]]]]]]]]]]]]].
  unfold rhs_is_num_delta in Hrhs.
  destruct rhs; try discriminate.
  - destruct ty as [|szr sgr volr| | | | | | |]; try discriminate; destruct szr, sgr, volr; try discriminate.
    apply existsb_exists in Hrhs; destruct Hrhs as [[[nv nl] d] [Hinn Hcn]].
    repeat rewrite andb_true_iff in Hcn; destruct Hcn as [[Env Enl] Edd];
      apply Z.eqb_eq in Env; apply Z.eqb_eq in Enl; apply Z.eqb_eq in Edd; subst nv nl d.
    destruct (Hnum tid lid delta Hinn) as [_ [_ [wl1 [n1 [Hfw1 [Hld1 [_ Hpt1]]]]]]].
    destruct (find_wl_in _ _ _ Hfw1) as [Hin1 Hid1].
    assert (wl1 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hin1 | congruence | exact Hinwl | congruence]); subst wl1.
    rewrite Hln0 in Hld1; injection Hld1 as <-.
    simpl in Hevr; inversion Hevr; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); congruence.
  - destruct op; try discriminate;
      destruct rhs1; try discriminate;
      destruct ty0 as [|sz1 sg1 vol1| | | | | | |]; try discriminate; destruct sz1, sg1, vol1; try discriminate;
      destruct rhs2; try discriminate;
      destruct v as [|p|p]; try discriminate; destruct p; try discriminate;
      destruct ty0 as [|sz2 sg2 vol2| | | | | | |]; try discriminate; destruct sz2, sg2, vol2; try discriminate;
      destruct ty as [|sz3 sg3 vol3| | | | | | |]; try discriminate; destruct sz3, sg3, vol3; try discriminate;
      apply andb_true_iff in Hrhs; destruct Hrhs as [Hd Hex]; apply Z.eqb_eq in Hd; subst delta;
      apply existsb_exists in Hex; destruct Hex as [[[nv nl] d] [Hinn Hcn]];
      repeat rewrite andb_true_iff in Hcn; destruct Hcn as [[Env Enl] Ed0];
      apply Z.eqb_eq in Env; apply Z.eqb_eq in Enl; apply Z.eqb_eq in Ed0; subst nv nl d;
      destruct (Hnum tid lid 0 Hinn) as [_ [_ [wl1 [n1 [Hfw1 [Hld1 [_ Hpt1]]]]]]];
      destruct (find_wl_in _ _ _ Hfw1) as [Hin1 Hid1];
      assert (wl1 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hin1 | congruence | exact Hinwl | congruence]); subst wl1;
      rewrite Hln0 in Hld1; injection Hld1 as <-;
      rewrite Z.add_0_r, Int.repr_unsigned in Hpt1;
      simpl in Hevr; inversion Hevr; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
      lazymatch goal with
      | He1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z _) _) ?v1,
        He2 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) ?v2,
        Hsm : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some v_wr |- _ =>
          assert (Hv1 : v1 = Vint n0) by (inversion He1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); congruence);
          assert (Hv2 : v2 = Vint (Int.repr 1)) by (inversion He2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); reflexivity);
          subst v1 v2; cbn [to_ctype to_intsize to_signedness to_attr] in Hsm;
          cbv [Cop.sem_binary_operation Cop.sem_add Cop.sem_sub Cop.classify_add Cop.classify_sub Cop.sem_binarith Cop.binarith_type Cop.sem_cast Cop.classify_cast Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes] in Hsm;
          change Archi.ptr64 with true in Hsm; cbv beta iota in Hsm; injection Hsm as <-; f_equal;
          unfold Int.add, Int.sub; rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); f_equal; lia
      end.
Qed.

Theorem dlist_transfer_store_sound : forall ge e0 le m bs dls ptr rhs elem_ty b ofs v_wr m' dls',
  gamma_dlist_state bs le m dls ->
  Clight.eval_expr ge e0 le m (to_clight_expr ptr) (Vptr b ofs) ->
  Clight.eval_expr ge e0 le m (to_clight_expr rhs) v_wr ->
  Mem.store (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) v_wr = Some m' ->
  dlist_transfer_store dls ptr rhs elem_ty = Some dls' ->
  gamma_dlist_state bs le m' dls' /\
  (store_in_frame dls ptr elem_ty = false ->
   forall fv lo hi fb, In (fv, lo, hi) (dl_frames dls) ->
     Maps.PTree.get (pos_of_z fv) le = Some (Vptr fb Ptrofs.zero) ->
     region_disj b (Ptrofs.unsigned ofs) (size_chunk (chunk_of_btype elem_ty)) fb lo (hi - lo)).
Proof.
  intros ge e0 le m bs dls ptr rhs elem_ty b ofs v_wr m' dls' [w Hw] Hevp Hevr Hst Htr.
  unfold dlist_transfer_store in Htr.
  destruct (store_in_frame dls ptr elem_ty) eqn:Esf.
  - (* Case 0: Store inside a frame region *)
    injection Htr as <-; split; [|discriminate].
    unfold store_in_frame in Esf.
    destruct (is_scalar_or_ptr_btype elem_ty) eqn:Esc; [|discriminate]; simpl in Esf.
    destruct (ptr_var_const_offset ptr) as [[v off]|] eqn:Eptr; [|discriminate].
    apply andb_true_iff in Esf; destruct Esf as [Hsz_pos Hex].
    apply existsb_exists in Hex; destruct Hex as [[[fv lo] hi] [Hinf Hc]].
    repeat rewrite andb_true_iff in Hc; destruct Hc as [[Ev Hlo] Hhi].
    apply Z.eqb_eq in Ev; apply Z.leb_le in Hlo; apply Z.leb_le in Hhi; subst fv.
    destruct (ptr_var_const_offset_eval ge e0 le m ptr v off b ofs Eptr Hevp) as [o0 [Hpt0 Hofs]].
    pose proof (ptr_var_const_offset_bounds ptr v off Eptr) as [_ Hoff_rng].
    pose proof Hw as Hw_save.
    destruct Hw as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hfrm]]]]]]]]]]]]]].
    destruct (Hfrm v lo hi Hinf) as [_ [_ [b0 [Hpt1 [Fl [Fr Ff]]]]]].
    rewrite Hpt0 in Hpt1; injection Hpt1 as -> ->.
    change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hofs.
    assert (Hofs_eq : Ptrofs.unsigned ofs = off) by (rewrite Hofs by lia; lia).
    exists w; eapply store_disj_world_preserves; [exact Hst | exact Hw_save | | |];
    rewrite Hofs_eq, (scalar_or_ptr_chunk_size _ Esc).
    + intros wl Hinw; destruct (Fl wl Hinw) as [Ha Hb];
      split; [eapply region_disj_sub; [exact Ha | lia | lia | lia | lia]
             |intros nd Hnd; eapply region_disj_sub; [exact (Hb nd Hnd) | lia | lia | lia | lia]].
    + intros wr Hinw; eapply region_disj_sub; [exact (Fr wr Hinw) | lia | lia | lia | lia].
    + intros wf Hinw; eapply region_disj_sub; [exact (Ff wf Hinw) | lia | lia | lia | lia].
  - destruct (dlist_is_raw_only dls &&
              negb (match ptr_var_const_offset ptr with
                    | Some (v, off) =>
                        match find_dre_at v off (dl_raws dls) with
                        | Some _ => true
                        | None => false
                        end
                    | None => false
                    end)) eqn:Ero.
    { apply andb_true_iff in Ero; destruct Ero as [Hro _].
      injection Htr as <-.
      unfold dlist_is_raw_only in Hro.
      destruct dls as [ls al rs fs ns ad ix nm na fr ph]; simpl in Hro.
      destruct ls, al, fs, ns, ad, ix, nm, na, fr, ph; try discriminate.
      destruct Hw as [Hdisj [_ [Hwr [_ [_ [_ [_ [Hdr _]]]]]]]].
      split; [|intros _ ? ? ? ? []].
      exists (mk_dlist_world nil (dw_raws w) nil).
      destruct Hdisj as [_ [Hnr [_ [_ [Hrr _]]]]].
      unfold gamma_dlist_world; simpl.
      split; [unfold world_disj_ok; simpl; repeat split; try exact (NoDup_nil _); try exact Hnr; try exact Hrr; intros; contradiction|].
      split; [intros ? [] | split; [intros wr Hinwr; exact (valid_list_hdr_store bs m (dwr_b wr, dwr_off wr) _ _ _ _ m' Hst (Hwr wr Hinwr))|]].
      split; [intros ? [] | split; [exact I | split; [intros ? [] | split; [intros ? [] | split; [exact Hdr|]]]]].
      repeat split; intros; contradiction. }
    destruct (ptr_var_const_offset ptr) as [[v off]|] eqn:Eptr; [|discriminate].
    destruct (ptr_var_const_offset_eval ge e0 le m ptr v off b ofs Eptr Hevp) as [o0 [Hpt0 Hofs]].
    pose proof Hw as Hw_save.
    destruct Hw as [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [Hnuma Hfrm]]]]]]]]]]]]]].
    (* Case 1: Store to raw list -> DPInit *)
    destruct (find_dre_at v off (dl_raws dls)) as [[r foff]|] eqn:Edr.
    + apply find_dre_at_some in Edr; destruct Edr as [Hinr [Ev [Hrng Efoff]]]; subst v foff.
      destruct (Hdr r Hinr) as [_ [_ [wr [o1 [Hfw [Hpt1 Ho1]]]]]].
      rewrite Hpt0 in Hpt1; injection Hpt1 as Eb Eo; subst b o1.
      destruct (find_wr_in _ _ _ Hfw) as [Hinwr Hidwr]; pose proof (Hwr wr Hinwr) as [H0 [Hle [Hbm _]]].
      assert (Hofs_eq : Ptrofs.unsigned ofs = dwr_off wr + (off - dre_off r))
        by (unfold list_hdr_size in *; rewrite Hofs by lia; lia).
      set (rid := dre_id r) in *.
      set (st0 := match dl_phase dls with
                  | DPNone => (true, false, false, false, false)
                  | DPInit r0 a b0 c d => (Z.eqb r0 rid, a, b0, c, d)
                  | _ => (false, false, false, false, false)
                  end) in *.
      destruct st0 as [[[[ok_ph bi] bn] bp] bnum] eqn:Est0.
      destruct ok_ph; [|discriminate]; simpl in Htr.
      destruct (list_field_valid (off - dre_off r) elem_ty) eqn:Hlfv; [|discriminate]; simpl in Htr.
      pose proof (list_field_valid_chunk_size _ _ Hlfv) as Hcsz.
      assert (Hph_prev : (bi = true -> Mem.load Mptr m (dwr_b wr) (dwr_off wr + list_off_idx) = Some (Vptr (dwr_b wr) (Ptrofs.repr (dwr_off wr + list_off_sent)))) /\
                         (bn = true -> Mem.load Mptr m (dwr_b wr) (dwr_off wr + list_off_sent + item_off_next) = Some (Vptr (dwr_b wr) (Ptrofs.repr (dwr_off wr + list_off_sent)))) /\
                         (bp = true -> Mem.load Mptr m (dwr_b wr) (dwr_off wr + list_off_sent + item_off_prev) = Some (Vptr (dwr_b wr) (Ptrofs.repr (dwr_off wr + list_off_sent)))) /\
                         (bnum = true -> Mem.load Mint32 m (dwr_b wr) (dwr_off wr + list_off_num) = Some (Vint Int.zero))).
      { destruct (dl_phase dls) as [|r0 a b0 c d| | ] eqn:Eph; inversion Est0; subst; [repeat split; discriminate|].
        apply Z.eqb_eq in H1; subst r0; destruct Hph as [wr0 [Hfw0 Hrest]]; rewrite Hfw in Hfw0; injection Hfw0 as <-; rewrite Z.eqb_refl; exact Hrest. }
      assert (Hsent_rhs :
        (match ptr_var_const_offset rhs with
         | Some (rv, roff) => match find_dre_at rv roff (dl_raws dls) with Some (r2, 16) => Z.eqb (dre_id r2) rid | _ => false end
         | None => false
         end) = true ->
        v_wr = Vptr (dwr_b wr) (Ptrofs.repr (dwr_off wr + list_off_sent))).
      { intro Hsr; destruct (ptr_var_const_offset rhs) as [[rv roff]|] eqn:Erhs; [|discriminate].
        destruct (find_dre_at rv roff (dl_raws dls)) as [[r2 f2]|] eqn:Edr2; [|discriminate].
        destruct (Z.eq_dec f2 16) as [-> | Hne16]; [|destruct f2 as [|p|p]; try discriminate; destruct p; try discriminate; destruct p; try discriminate; destruct p; try discriminate; destruct p; try discriminate; destruct p; try discriminate; congruence].
        apply Z.eqb_eq in Hsr; apply find_dre_at_some in Edr2; destruct Edr2 as [Hinr2 [Erv [_ Ef2]]]; subst rv.
        destruct (Hdr r2 Hinr2) as [_ [_ [wr2 [o2 [Hfw2 [Hpt2 Ho2]]]]]].
        rewrite Hsr, Hfw in Hfw2; injection Hfw2 as <-.
        unfold list_off_sent, list_hdr_size in *; replace (dwr_off wr + 16) with (Ptrofs.unsigned o2 + roff) by lia.
        eapply ptr_var_const_offset_eval_total; [exact Erhs | exact Hpt2 | exact Hevr | lia]. }
      set (is_sent := match ptr_var_const_offset rhs with
                      | Some (rv, roff) => match find_dre_at rv roff (dl_raws dls) with Some (r2, 16) => Z.eqb (dre_id r2) rid | _ => false end
                      | None => false end) in *.
      set (bits' := if Z.eqb (off - dre_off r) 8 then (is_sent, bn, bp, bnum)
                    else if Z.eqb (off - dre_off r) 24 then (bi, is_sent, bp, bnum)
                    else if Z.eqb (off - dre_off r) 32 then (bi, bn, is_sent, bnum)
                    else if Z.eqb (off - dre_off r) 0 then (bi, bn, bp, expr_is_zero_u32 rhs)
                    else (bi, bn, bp, bnum)) in *.
      destruct bits' as [[[bi' bn'] bp'] bnum'] eqn:Ebits.
      assert (Hph_step : gamma_dlist_phase bs le m' w (DPInit rid bi' bn' bp' bnum')).
      { destruct Hph_prev as [Hpa [Hpb [Hpc Hpd]]]; exists wr; split; [exact Hfw|].
        assert (Hst_at : Mem.store (chunk_of_btype elem_ty) m (dwr_b wr) (dwr_off wr + (off - dre_off r)) v_wr = Some m')
          by (rewrite <- Hofs_eq; exact Hst).
        destruct (Z.eqb (off - dre_off r) 8) eqn:E8.
        - apply Z.eqb_eq in E8; rewrite E8 in Hst_at, Hlfv; inversion Ebits; subst.
          destruct elem_ty as [|sz sg vol| | |et vol| | | |]; simpl in Hlfv; try (destruct sz, sg, vol); try (destruct vol); try discriminate; simpl in Hst_at.
          split; [intro H; rewrite (Hsent_rhs H) in Hst_at; eapply store_load_same_mptr; exact Hst_at|].
          split; [intro H; erewrite region_disj_load_store_other; [exact (Hpb H) | exact Hst_at | rewrite !size_chunk_mptr; unfold list_off_sent, item_off_next; right; left; lia]|].
          split; [intro H; erewrite region_disj_load_store_other; [exact (Hpc H) | exact Hst_at | rewrite !size_chunk_mptr; unfold list_off_sent, item_off_prev; right; left; lia]|].
          intro H; erewrite region_disj_load_store_other; [exact (Hpd H) | exact Hst_at | rewrite size_chunk_mptr; simpl; unfold list_off_num; right; right; lia].
        - destruct (Z.eqb (off - dre_off r) 24) eqn:E24.
          + apply Z.eqb_eq in E24; rewrite E24 in Hst_at, Hlfv; inversion Ebits; subst.
            destruct elem_ty as [|sz sg vol| | |et vol| | | |]; simpl in Hlfv; try (destruct sz, sg, vol); try (destruct vol); try discriminate; simpl in Hst_at.
            split; [intro H; erewrite region_disj_load_store_other; [exact (Hpa H) | exact Hst_at | rewrite !size_chunk_mptr; unfold list_off_idx; right; right; lia]|].
            split; [intro H; rewrite (Hsent_rhs H) in Hst_at; unfold list_off_sent, item_off_next; replace (dwr_off wr + 16 + 8) with (dwr_off wr + 24) by lia; eapply store_load_same_mptr; exact Hst_at|].
            split; [intro H; erewrite region_disj_load_store_other; [exact (Hpc H) | exact Hst_at | rewrite !size_chunk_mptr; unfold list_off_sent, item_off_prev; right; left; lia]|].
            intro H; erewrite region_disj_load_store_other; [exact (Hpd H) | exact Hst_at | rewrite size_chunk_mptr; simpl; unfold list_off_num; right; right; lia].
          + destruct (Z.eqb (off - dre_off r) 32) eqn:E32.
            * apply Z.eqb_eq in E32; rewrite E32 in Hst_at, Hlfv; inversion Ebits; subst.
              destruct elem_ty as [|sz sg vol| | |et vol| | | |]; simpl in Hlfv; try (destruct sz, sg, vol); try (destruct vol); try discriminate; simpl in Hst_at.
              split; [intro H; erewrite region_disj_load_store_other; [exact (Hpa H) | exact Hst_at | rewrite !size_chunk_mptr; unfold list_off_idx; right; right; lia]|].
              split; [intro H; erewrite region_disj_load_store_other; [exact (Hpb H) | exact Hst_at | rewrite !size_chunk_mptr; unfold list_off_sent, item_off_next; right; right; lia]|].
              split; [intro H; rewrite (Hsent_rhs H) in Hst_at; unfold list_off_sent, item_off_prev; replace (dwr_off wr + 16 + 16) with (dwr_off wr + 32) by lia; eapply store_load_same_mptr; exact Hst_at|].
              intro H; erewrite region_disj_load_store_other; [exact (Hpd H) | exact Hst_at | rewrite size_chunk_mptr; simpl; unfold list_off_num; right; right; lia].
            * destruct (Z.eqb (off - dre_off r) 0) eqn:E0.
              -- apply Z.eqb_eq in E0; rewrite E0 in Hst_at, Hlfv; inversion Ebits; subst.
                 destruct elem_ty as [|sz sg vol| | |et vol| | | |]; simpl in Hlfv; try (destruct sz, sg, vol); try (destruct vol); try discriminate; simpl in Hst_at.
                 split; [intro H; erewrite region_disj_load_store_other; [exact (Hpa H) | exact Hst_at | rewrite size_chunk_mptr; simpl; unfold list_off_idx; right; left; lia]|].
                 split; [intro H; erewrite region_disj_load_store_other; [exact (Hpb H) | exact Hst_at | rewrite size_chunk_mptr; simpl; unfold list_off_sent, item_off_next; right; left; lia]|].
                 split; [intro H; erewrite region_disj_load_store_other; [exact (Hpc H) | exact Hst_at | rewrite size_chunk_mptr; simpl; unfold list_off_sent, item_off_prev; right; left; lia]|].
                 intro H; rewrite (expr_is_zero_u32_eval _ _ _ _ _ _ H Hevr) in Hst_at; eapply store_load_same_mint32; exact Hst_at.
              -- inversion Ebits; subst.
                 assert (Hfoff_16_40 : (off - dre_off r = 16 \/ off - dre_off r = 40) /\ size_chunk (chunk_of_btype elem_ty) = 4).
                 { destruct elem_ty as [|sz sg vol| | |et vol| | | |]; simpl in Hlfv; try discriminate.
                   - destruct sz, sg, vol; try discriminate; repeat rewrite orb_true_iff in Hlfv;
                     destruct Hlfv as [[E|E]|E]; apply Z.eqb_eq in E; try (rewrite E in E0; discriminate); split; [left; exact E | reflexivity | right; exact E | reflexivity].
                   - destruct vol; try discriminate; repeat rewrite orb_true_iff in Hlfv;
                     destruct Hlfv as [[E|E]|E]; apply Z.eqb_eq in E; [rewrite E in E8 | rewrite E in E24 | rewrite E in E32]; discriminate. }
                 destruct Hfoff_16_40 as [[E16 | E40] Hsz4]; [rewrite E16 in Hst_at | rewrite E40 in Hst_at];
                 (split; [intro H; erewrite region_disj_load_store_other; [exact (Hpa H) | exact Hst_at | rewrite Hsz4, size_chunk_mptr; unfold list_off_idx; right; right; lia]|];
                  split; [intro H; erewrite region_disj_load_store_other; [exact (Hpb H) | exact Hst_at | rewrite Hsz4, size_chunk_mptr; unfold list_off_sent, item_off_next; right; ((left; lia) || (right; lia))]|];
                  split; [intro H; erewrite region_disj_load_store_other; [exact (Hpc H) | exact Hst_at | rewrite Hsz4, size_chunk_mptr; unfold list_off_sent, item_off_prev; right; ((left; lia) || (right; lia))]|];
                  intro H; erewrite region_disj_load_store_other; [exact (Hpd H) | exact Hst_at | rewrite Hsz4; simpl; unfold list_off_num; right; right; lia]). }
      assert (Hphid : phase_active_lid (DPInit rid bi' bn' bp' bnum') = phase_active_lid (dl_phase dls))
        by (destruct (dl_phase dls); try discriminate Est0; reflexivity).
      destruct (store_inside_wr_preserves_rest bs le m dls w wr (chunk_of_btype elem_ty) (dwr_b wr) (Ptrofs.unsigned ofs) v_wr m'
                  (DPInit rid bi' bn' bp' bnum') Hst Hw_save Hinwr eq_refl ltac:(lia) Hphid Hph_step) as [Hw_mid Hfrm_disj].
      destruct (bi' && bn' && bp' && bnum') eqn:Eall; injection Htr as <-; split; try (intros _; exact Hfrm_disj).
      * repeat rewrite andb_true_iff in Eall; destruct Eall as [[[-> ->] ->] ->].
        eapply promote_dpinit_world; [exact Hw_mid | exact Hfw].
      * exists w; exact Hw_mid.
    + (* Case 2: Store to free item *)
      destruct (find_dfe_at v off (dl_frees dls)) as [[f foff]|] eqn:Edf.
      * apply find_dfe_at_some in Edf; destruct Edf as [Hinf [Ev [Hrng Efoff]]]; subst v foff.
        destruct (item_field_valid (off - dfe_off f) elem_ty) eqn:Hifv; [|discriminate]; simpl in Htr.
        pose proof (item_field_valid_chunk_size _ _ Hifv) as Hcsz.
        destruct (Hdf f Hinf) as [_ [_ [wf [o1 [Hff [Hpt1 Ho1]]]]]].
        rewrite Hpt0 in Hpt1; injection Hpt1 as Eb Eo; subst b o1.
        destruct (find_wr_in _ _ _ Hff) as [Hinwf Hidwf]; pose proof (Hwf wf Hinwf) as [H0 [Hle [Hbm _]]].
        assert (Hofs_eq : Ptrofs.unsigned ofs = dwr_off wf + (off - dfe_off f))
          by (unfold list_item_size in *; rewrite Hofs by lia; lia).
        assert (Hfrm_disj : forall fv lo hi fb, In (fv, lo, hi) (dl_frames dls) ->
                  Maps.PTree.get (pos_of_z fv) le = Some (Vptr fb Ptrofs.zero) ->
                  region_disj (dwr_b wf) (Ptrofs.unsigned ofs) (size_chunk (chunk_of_btype elem_ty)) fb lo (hi - lo)).
        { intros fv lo hi fb Hinf' Hpt'; destruct (Hfrm fv lo hi Hinf') as [_ [_ [b0 [Hpt0' [_ [_ Ff]]]]]];
          rewrite Hpt' in Hpt0'; injection Hpt0' as <-; eapply region_disj_sub; [exact (Ff wf Hinwf) | lia | lia | lia | lia]. }
        destruct (dl_phase dls) eqn:Eph.
        -- (* DPNone: either harmless free-item write, or start DPInsert on f->next = node *)
           assert (Hkeep_same : gamma_dlist_state bs le m' dls).
           { destruct (store_inside_wf_preserves_rest bs le m dls w wf (chunk_of_btype elem_ty) (dwr_b wf) (Ptrofs.unsigned ofs) v_wr m'
                         DPNone Hst Hw_save Hinwf eq_refl ltac:(lia) ltac:(intros ? ? _; try rewrite Eph; discriminate) I) as [Hw' _].
             exists w; destruct dls; simpl in Eph; subst; exact Hw'. }
           destruct (Z.eqb (off - dfe_off f) 8) eqn:E8; [|injection Htr as <-; split; [exact Hkeep_same | intros _; exact Hfrm_disj]].
           destruct (ptr_var_const_offset rhs) as [[rv roff]|] eqn:Erhs; [|injection Htr as <-; split; [exact Hkeep_same | intros _; exact Hfrm_disj]].
           destruct roff; [|injection Htr as <-; split; [exact Hkeep_same | intros _; exact Hfrm_disj]|injection Htr as <-; split; [exact Hkeep_same | intros _; exact Hfrm_disj]].
           destruct (find_dnv rv (dl_nodes dls)) as [n0|] eqn:Edn; [|injection Htr as <-; split; [exact Hkeep_same | intros _; exact Hfrm_disj]].
           destruct (dnv_lids n0) as [|lid [|? ?]] eqn:Elids; [injection Htr as <-; split; [exact Hkeep_same | intros _; exact Hfrm_disj]| |injection Htr as <-; split; [exact Hkeep_same | intros _; exact Hfrm_disj]].
           destruct (existsb (fun e => Z.eqb (dle_id e) lid && Z.ltb (dle_hi e) u32_max) (dl_lists dls)) eqn:Ehi;
             [|injection Htr as <-; split; [exact Hkeep_same | intros _; exact Hfrm_disj]].
           injection Htr as <-; split; [|intros _; exact Hfrm_disj].
           apply Z.eqb_eq in E8; apply find_dnv_some in Edn; destruct Edn as [Hinn Erv]; subst rv.
           apply existsb_exists in Ehi; destruct Ehi as [el0 [Hine0 Hce0]]; apply andb_true_iff in Hce0; destruct Hce0 as [Eel0 Hhl0]; apply Z.eqb_eq in Eel0; apply Z.ltb_lt in Hhl0.
           destruct (Hdn n0 Hinn) as [Hnvpos [lid' [wl [nd [Hinl [Hfw [Hinr [Hptn _]]]]]]]].
           rewrite Elids in Hinl; destruct Hinl as [<- | []].
           destruct (Hdl el0 Hine0) as [_ [_ [wl0 [_ [Hfw0 [_ [_ [Hhi_le _]]]]]]]].
           destruct (find_wl_in _ _ _ Hfw) as [Hinwl Hidwl]; destruct (find_wl_in _ _ _ Hfw0) as [Hinwl0 Hidwl0].
           assert (wl0 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hinwl0 | congruence | exact Hinwl | exact Hidwl]); subst wl0.
           destruct (Hwl wl Hinwl) as [Hgeom Hlnks]; destruct (Hlnks ltac:(try rewrite Eph; discriminate)) as [Hidx0 [Hnum0 Hring]].
           assert (Hnd_in : In nd ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl))
             by (destruct (dnv_non_sent n0); [right; exact Hinr | exact Hinr]).
           set (sent := (dwl_b wl, dwl_off wl + list_off_sent)) in *.
           set (ring := sent :: dwl_xs wl) in *.
           apply (In_nth _ _ sent) in Hnd_in; destruct Hnd_in as [j [Hj Hndj]].
           set (k := ring_prev_idx (length ring) j).
           assert (Hk : (k < length ring)%nat) by (unfold k; apply ring_prev_idx_lt; unfold ring; simpl; lia).
           assert (Hrnk : ring_next ring sent k = nd)
             by (unfold ring_next, k; rewrite ring_next_prev_id by exact Hj; exact Hndj).
           rewrite E8 in Hifv; destruct elem_ty as [|sz sg vol| | |et vol| | | |]; simpl in Hifv; try (destruct sz, sg, vol); try (destruct vol); try discriminate; simpl in Hst.
           assert (Hvwr : v_wr = Vptr (fst nd) (Ptrofs.repr (snd nd))).
           { pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs (dnv_var n0) 0 _ _ v_wr Erhs Hptn Hevr
                           ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd nd))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hr.
             rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hr; exact Hr. }
           assert (Hst_mptr : Mem.store Mptr m (dwr_b wf) (dwr_off wf + item_off_next) (Vptr (fst nd) (Ptrofs.repr (snd nd))) = Some m')
             by (unfold item_off_next; rewrite <- E8, <- Hofs_eq, <- Hvwr; exact Hst).
           assert (Hdwf_wl : wl_disj_reg wl (dwr_b wf) (dwr_off wf + item_off_next) 8).
           { destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wl wf Hinwl Hinwf) as [Ha Hb].
             split; [eapply region_disj_sub; [exact Ha | lia | lia | unfold item_off_next; lia | unfold item_off_next, list_item_size; lia]
                    |intros nd' Hnd'; eapply region_disj_sub; [exact (Hb nd' Hnd') | lia | lia | unfold item_off_next; lia | unfold item_off_next, list_item_size; lia]]. }
           assert (Hph_new : gamma_dlist_phase bs le m' w
             (DPInsert lid (dfe_id f)
                (flat_map (fun '(al, pv, nv) => if Z.eqb al lid && Z.eqb nv (dnv_var n0) then [pv] else nil) (dl_adj dls))
                [dnv_var n0] true false false false false)).
           { exists wl, wf, k; split; [exact Hfw | split; [exact Hff | split; [lia | split; [exact Hk | split; [|split; [|split; [|split; [|split; [|split; [discriminate|]]]]]]]]]].
             - intros pv Hpv; apply in_flat_map in Hpv; destruct Hpv as [[[al pv0] nv0] [Hina He]].
               destruct (Z.eqb al lid && Z.eqb nv0 (dnv_var n0)) eqn:Ec; [|contradiction];
               apply andb_true_iff in Ec; destruct Ec as [Eal Env]; apply Z.eqb_eq in Eal; apply Z.eqb_eq in Env; subst al nv0.
               destruct He as [-> | []]; destruct (Hadj lid pv (dnv_var n0) Hina) as [Hpv_pos [_ [wl1 [k1 [Hfw1 [Hk1 [Hptp1 Hptn1]]]]]]].
               destruct (find_wl_in _ _ _ Hfw1) as [Hinwl1 Hidwl1].
               assert (wl1 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hinwl1 | exact Hidwl1 | exact Hinwl | exact Hidwl]); subst wl1.
               rewrite Hptn in Hptn1.
               assert (Hnd_eq : ring_next ring sent k1 = nd).
               { destruct (ring_next ring sent k1) as [b1 o1] eqn:Er1; destruct nd as [b2 o2] eqn:End2.
                 assert (Hreg1 : valid_item_region bs m (b1, o1))
                   by (rewrite <- Er1; eapply valid_dlist_ring_item_valid; [exact Hgeom | unfold ring_next; apply nth_In; apply ring_next_idx_lt; unfold ring; simpl; lia]).
                 assert (Hreg2 : valid_item_region bs m (b2, o2))
                   by (eapply valid_dlist_ring_item_valid; [exact Hgeom | rewrite <- Hndj; apply nth_In; exact Hj]).
                 destruct Hreg1 as [Ha1 [Hb1 [Hc1 _]]]; destruct Hreg2 as [Ha2 [Hb2 [Hc2 _]]].
                 change ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) with ring in Hptn1;
                 change (dwl_b wl, dwl_off wl + list_off_sent) with sent in Hptn1;
                 rewrite Er1 in Hptn1; simpl in Hptn1.
                 assert (Eb12 : b2 = b1) by congruence; assert (Eo12 : Ptrofs.repr o2 = Ptrofs.repr o1) by congruence.
                 subst b2; f_equal; rewrite <- (ptrofs_unsigned_repr_u64 o1) by (unfold list_item_size in *; lia);
                 rewrite <- (ptrofs_unsigned_repr_u64 o2) by (unfold list_item_size in *; lia); rewrite Eo12; reflexivity. }
               assert (Hk1_eq : k1 = k).
               { unfold ring_next in Hnd_eq; rewrite <- Hndj in Hnd_eq.
                 assert (Hidx_eq : ring_next_idx (length ring) k1 = j)
                   by (eapply eq_ring_idx_unique; [exact (proj1 (proj2 Hgeom)) | apply ring_next_idx_lt; unfold ring; simpl; lia | exact Hj | exact Hnd_eq]).
                 unfold k; rewrite <- Hidx_eq; symmetry; apply ring_prev_next_id; exact Hk1. }
               subst k1; split; [exact Hpv_pos | exact Hptp1].
             - intros x [<- | []]; split; [exact Hnvpos | unfold ring, sent in Hrnk; rewrite Hrnk; exact Hptn].
             - destruct Hidx0 as [idx_nd [Hi Hli]]; exists idx_nd; split; [exact Hi|].
               erewrite region_disj_load_store_other; [exact Hli | exact Hst_mptr | rewrite size_chunk_mptr; apply region_disj_sym; eapply region_disj_sub; [exact (proj1 Hdwf_wl) | unfold list_off_idx; lia | unfold list_off_idx, list_hdr_size; lia | lia | lia]].
             - destruct Hnum0 as [n_i [Hln Hnu]]; exists n_i; split; [|lia].
               erewrite region_disj_load_store_other; [exact Hln | exact Hst_mptr | simpl; rewrite size_chunk_mptr; apply region_disj_sym; eapply region_disj_sub; [exact (proj1 Hdwf_wl) | unfold list_off_num; lia | unfold list_off_num, list_hdr_size; lia | lia | lia]].
             - intros _; simpl; unfold ring, sent in Hrnk; rewrite Hrnk; eapply store_load_same_mptr; exact Hst_mptr.
             - intros i Hi'; destruct (store_disj_wl_preserves_links m wl Mptr (dwr_b wf) (dwr_off wf + item_off_next) (Vptr (fst nd) (Ptrofs.repr (snd nd))) m' Hst_mptr ltac:(rewrite size_chunk_mptr; exact Hdwf_wl) (conj Hidx0 (conj Hnum0 Hring))) as [_ [_ Hring']].
               exact (Hring' i Hi'). }
           destruct (store_inside_wf_preserves_rest bs le m dls w wf Mptr (dwr_b wf) (Ptrofs.unsigned ofs) v_wr m' _
                       Hst Hw_save Hinwf eq_refl ltac:(rewrite Hofs_eq, E8, size_chunk_mptr; unfold list_item_size; lia) ltac:(intros ? ? _; try rewrite Eph; discriminate) Hph_new) as [Hw' _].
           exists w; exact Hw'.
        -- (* DPInit: store to a free item preserves DPInit *)
           injection Htr as <-; split; [|intros _; exact Hfrm_disj].
           destruct Hph as [wr0 [Hfw0 [Ha [Hb [Hc Hd]]]]]; destruct (find_wr_in _ _ _ Hfw0) as [Hinwr0 _].
           assert (Hdj_rf : region_disj (dwr_b wr0) (dwr_off wr0) list_hdr_size (dwr_b wf) (Ptrofs.unsigned ofs) (size_chunk (chunk_of_btype elem_ty)))
             by (eapply region_disj_sub; [exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wr0 wf Hinwr0 Hinwf) | lia | lia | lia | lia]).
           assert (Hph' : gamma_dlist_phase bs le m' w (DPInit rid b_idx b_nxt b_prv b_num)).
           { exists wr0; split; [exact Hfw0 |].
             split; [intro H; erewrite region_disj_load_store_other; [exact (Ha H) | exact Hst | apply region_disj_sym; eapply region_disj_sub; [exact Hdj_rf | unfold list_off_idx; lia | rewrite size_chunk_mptr; unfold list_off_idx, list_hdr_size; lia | lia | lia]]|].
             split; [intro H; erewrite region_disj_load_store_other; [exact (Hb H) | exact Hst | apply region_disj_sym; eapply region_disj_sub; [exact Hdj_rf | unfold list_off_sent, item_off_next; lia | rewrite size_chunk_mptr; unfold list_off_sent, item_off_next, list_hdr_size; lia | lia | lia]]|].
             split; [intro H; erewrite region_disj_load_store_other; [exact (Hc H) | exact Hst | apply region_disj_sym; eapply region_disj_sub; [exact Hdj_rf | unfold list_off_sent, item_off_prev; lia | rewrite size_chunk_mptr; unfold list_off_sent, item_off_prev, list_hdr_size; lia | lia | lia]]|].
             intro H; erewrite region_disj_load_store_other; [exact (Hd H) | exact Hst | apply region_disj_sym; eapply region_disj_sub; [exact Hdj_rf | unfold list_off_num; lia | simpl; unfold list_off_num, list_hdr_size; lia | lia | lia]]. }
           destruct (store_inside_wf_preserves_rest bs le m dls w wf (chunk_of_btype elem_ty) (dwr_b wf) (Ptrofs.unsigned ofs) v_wr m' _
                       Hst Hw_save Hinwf eq_refl ltac:(lia) ltac:(intros ? ? _; try rewrite Eph; discriminate) Hph') as [Hw' _].
           exists w; destruct dls; simpl in Eph; subst; exact Hw'.
        -- (* DPInsert: either other free item, harmless val/owner, or new_item->prev = p_var *)
           destruct Hph as [wl [wf0 [k [Hfw [Hff0 [Hhi_lt [Hk [Hpvs [Hnvs [Hidx0 [Hnum0 [Hwnxt [Hwprv Hring]]]]]]]]]]]]].
           destruct (find_wl_in _ _ _ Hfw) as [Hinwl Hidwl]; destruct (find_wr_in _ _ _ Hff0) as [Hinwf0 Hidwf0].
           assert (Hdwf_wl : wl_disj_reg wl (dwr_b wf) (Ptrofs.unsigned ofs) (size_chunk (chunk_of_btype elem_ty))).
           { destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wl wf Hinwl Hinwf) as [Ha Hb];
             split; [eapply region_disj_sub; [exact Ha | lia | lia | lia | lia] | intros nd' Hnd'; eapply region_disj_sub; [exact (Hb nd' Hnd') | lia | lia | lia | lia]]. }
           assert (Hpres_wl :
             (exists idx_nd, In idx_nd ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) /\
                Mem.load Mptr m' (dwl_b wl) (dwl_off wl + list_off_idx) = Some (Vptr (fst idx_nd) (Ptrofs.repr (snd idx_nd)))) /\
             (exists n_i, Mem.load Mint32 m' (dwl_b wl) (dwl_off wl + list_off_num) = Some (Vint n_i) /\
                Int.unsigned n_i = Z.of_nat (length (dwl_xs wl)) + (if w_num then 1 else 0)) /\
             (forall i, (i < length ((dwl_b wl, (dwl_off wl + list_off_sent)%Z) :: dwl_xs wl))%nat ->
                let sent := (dwl_b wl, dwl_off wl + list_off_sent) in
                let ring := sent :: dwl_xs wl in
                let nd := nth i ring sent in
                let nxt := if w_p_nxt && Nat.eqb i k then (dwr_b wf0, dwr_off wf0) else ring_next ring sent i in
                let prv := if w_n_prv && Nat.eqb i (ring_next_idx (length ring) k) then (dwr_b wf0, dwr_off wf0) else ring_prev ring sent i in
                Mem.load Mptr m' (fst nd) (snd nd + item_off_next) = Some (Vptr (fst nxt) (Ptrofs.repr (snd nxt))) /\
                Mem.load Mptr m' (fst nd) (snd nd + item_off_prev) = Some (Vptr (fst prv) (Ptrofs.repr (snd prv))))).
           { split; [destruct Hidx0 as [idx_nd [Hi Hli]]; exists idx_nd; split; [exact Hi | erewrite region_disj_load_store_other; [exact Hli | exact Hst | rewrite size_chunk_mptr; apply region_disj_sym; eapply region_disj_sub; [exact (proj1 Hdwf_wl) | unfold list_off_idx; lia | unfold list_off_idx, list_hdr_size; lia | lia | lia]]]|].
             split; [destruct Hnum0 as [n_i [Hln Hnu]]; exists n_i; split; [erewrite region_disj_load_store_other; [exact Hln | exact Hst | simpl; apply region_disj_sym; eapply region_disj_sub; [exact (proj1 Hdwf_wl) | unfold list_off_num; lia | unfold list_off_num, list_hdr_size; lia | lia | lia]] | exact Hnu]|].
             intros i Hi'; destruct (Hring i Hi') as [H1 H2];
             assert (Hnd_disj : region_disj (dwr_b wf) (Ptrofs.unsigned ofs) (size_chunk (chunk_of_btype elem_ty))
                                  (fst (nth i ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent)))
                                  (snd (nth i ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent))) list_item_size).
             { destruct i as [|i']; [simpl; apply region_disj_sym; eapply region_disj_sub; [exact (proj1 Hdwf_wl) | unfold list_off_sent; lia | unfold list_off_sent, list_item_size, list_hdr_size; lia | lia | lia]|].
               apply region_disj_sym; apply (proj2 Hdwf_wl); simpl; apply nth_In; simpl in Hi'; lia. }
             split; [erewrite region_disj_load_store_other; [exact H1 | exact Hst | rewrite size_chunk_mptr; eapply region_disj_sub; [exact Hnd_disj | lia | lia | unfold item_off_next; lia | unfold item_off_next, list_item_size; lia]]
                    |erewrite region_disj_load_store_other; [exact H2 | exact Hst | rewrite size_chunk_mptr; eapply region_disj_sub; [exact Hnd_disj | lia | lia | unfold item_off_prev; lia | unfold item_off_prev, list_item_size; lia]]]. }
           destruct Hpres_wl as [Hidx' [Hnum' Hring']].
           destruct (negb (Z.eqb (dfe_id f) fid)) eqn:Enef.
           ++ apply negb_true_iff, Z.eqb_neq in Enef; injection Htr as <-; split; [|intros _; exact Hfrm_disj].
              assert (Hdj_ff : region_disj (dwr_b wf0) (dwr_off wf0) list_item_size (dwr_b wf) (Ptrofs.unsigned ofs) (size_chunk (chunk_of_btype elem_ty)))
                by (eapply region_disj_sub; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))) wf0 wf Hinwf0 Hinwf ltac:(congruence)) | lia | lia | lia | lia]).
              assert (Hph' : gamma_dlist_phase bs le m' w (DPInsert lid fid p_vars n_vars w_new_nxt w_new_prv w_n_prv w_p_nxt w_num)).
              { exists wl, wf0, k; split; [exact Hfw | split; [exact Hff0 | split; [exact Hhi_lt | split; [exact Hk | split; [exact Hpvs | split; [exact Hnvs | split; [exact Hidx' | split; [exact Hnum' | split; [|split; [|exact Hring']]]]]]]]]];
                [intro H; simpl; erewrite region_disj_load_store_other; [exact (Hwnxt H) | exact Hst | apply region_disj_sym; eapply region_disj_sub; [exact Hdj_ff | unfold item_off_next; lia | rewrite size_chunk_mptr; unfold item_off_next, list_item_size; lia | lia | lia]]
                |intro H; simpl; erewrite region_disj_load_store_other; [exact (Hwprv H) | exact Hst | apply region_disj_sym; eapply region_disj_sub; [exact Hdj_ff | unfold item_off_prev; lia | rewrite size_chunk_mptr; unfold item_off_prev, list_item_size; lia | lia | lia]]]. }
              destruct (store_inside_wf_preserves_rest bs le m dls w wf (chunk_of_btype elem_ty) (dwr_b wf) (Ptrofs.unsigned ofs) v_wr m' _
                          Hst Hw_save Hinwf eq_refl ltac:(lia) ltac:(intros ? ? Hact; rewrite Eph; exact Hact) Hph') as [Hw' _].
              exists w; destruct dls; simpl in Eph; subst; exact Hw'.
           ++ apply negb_false_iff, Z.eqb_eq in Enef.
              assert (wf0 = wf) by (eapply (find_wr_unique _ fid); [exact (proj1 (proj2 (proj2 Hdisj))) | exact Hinwf0 | exact Hidwf0 | exact Hinwf | congruence]); subst wf0.
              destruct (Z.eqb (off - dfe_off f) 16) eqn:E16.
              ** apply Z.eqb_eq in E16; destruct (ptr_var_const_offset rhs) as [[rv roff]|] eqn:Erhs; [|discriminate].
                 destruct roff; try discriminate; destruct (z_in_list rv p_vars) eqn:Ervp; [|discriminate].
                 apply z_in_list_true_iff in Ervp; destruct (Hpvs rv Ervp) as [_ Hptrv].
                 rewrite E16 in Hifv; destruct elem_ty as [|sz sg vol| | |et vol| | | |]; simpl in Hifv; try (destruct sz, sg, vol); try (destruct vol); try discriminate; simpl in Hst.
                 assert (Hvwr : v_wr = Vptr (fst (nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent)))
                                            (Ptrofs.repr (snd (nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent))))).
                 { pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs rv 0 _ _ v_wr Erhs Hptrv Hevr
                                 ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd (nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent))))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hr.
                   rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hr; exact Hr. }
                 assert (Hst_mptr : Mem.store Mptr m (dwr_b wf) (dwr_off wf + item_off_prev) v_wr = Some m')
                   by (unfold item_off_prev; rewrite <- E16, <- Hofs_eq; exact Hst).
                 assert (Hph' : gamma_dlist_phase bs le m' w (DPInsert lid fid p_vars n_vars w_new_nxt true w_n_prv w_p_nxt w_num)).
                 { exists wl, wf, k; split; [exact Hfw | split; [exact Hff0 | split; [exact Hhi_lt | split; [exact Hk | split; [exact Hpvs | split; [exact Hnvs | split; [exact Hidx' | split; [exact Hnum' | split; [|split; [|exact Hring']]]]]]]]]].
                   - intro H; simpl; erewrite region_disj_load_store_other; [exact (Hwnxt H) | exact Hst_mptr | rewrite !size_chunk_mptr; unfold item_off_prev, item_off_next; right; right; lia].
                   - intros _; simpl; rewrite Hvwr in Hst_mptr; eapply store_load_same_mptr; exact Hst_mptr. }
                 destruct (store_inside_wf_preserves_rest bs le m dls w wf Mptr (dwr_b wf) (Ptrofs.unsigned ofs) v_wr m'
                             (DPInsert lid fid p_vars n_vars w_new_nxt true w_n_prv w_p_nxt w_num)
                             Hst Hw_save Hinwf eq_refl ltac:(rewrite Hofs_eq, E16, size_chunk_mptr; unfold list_item_size; lia) ltac:(intros ? ? Hact; rewrite Eph; exact Hact) Hph') as [Hw_mid _].
                 destruct (w_new_nxt && true && w_n_prv && w_p_nxt && w_num) eqn:Eall; injection Htr as <-; split; try (intros _; exact Hfrm_disj).
                 --- repeat rewrite andb_true_iff in Eall; destruct Eall as [[[[-> _] ->] ->] ->].
                     eapply promote_dpinsert_world; destruct Hw_mid as [A [B [C [D [E [F [G [H [I0 [J [_ [K [_ [_ L]]]]]]]]]]]]]];
                     unfold gamma_dlist_world; simpl; split; [exact A | split; [exact B | split; [exact C | split; [exact D | split; [exact E |
                     split; [exact F | split; [exact G | split; [exact H | split; [exact I0 | split; [exact J | split; [intros ? ? ? [] | split; [exact K | split; [intros ? ? ? [] | split; [intros ? ? [] | exact L]]]]]]]]]]]]]].
                 --- exists w; exact Hw_mid.
              ** destruct (Z.eqb (off - dfe_off f) 0 || Z.eqb (off - dfe_off f) 24) eqn:E024; [|discriminate].
                 injection Htr as <-; split; [|intros _; exact Hfrm_disj].
                 rewrite orb_true_iff in E024; destruct E024 as [E0 | E24];
                 [apply Z.eqb_eq in E0; rewrite E0 in Hifv, Hofs_eq | apply Z.eqb_eq in E24; rewrite E24 in Hifv, Hofs_eq];
                 destruct elem_ty as [|sz sg vol| | |et vol| | | |]; simpl in Hifv; try (destruct sz, sg, vol); try (destruct vol); try discriminate; simpl in Hst;
                 assert (Hph' : gamma_dlist_phase bs le m' w (DPInsert lid fid p_vars n_vars w_new_nxt w_new_prv w_n_prv w_p_nxt w_num));
                 try (exists wl, wf, k; split; [exact Hfw | split; [exact Hff0 | split; [exact Hhi_lt | split; [exact Hk | split; [exact Hpvs | split; [exact Hnvs | split; [exact Hidx' | split; [exact Hnum' | split; [|split; [|exact Hring']]]]]]]]]];
                      [intro H; simpl; erewrite region_disj_load_store_other; [exact (Hwnxt H) | exact Hst | rewrite Hofs_eq, size_chunk_mptr; simpl; unfold item_off_next; right; ((left; lia) || (right; lia))]
                      |intro H; simpl; erewrite region_disj_load_store_other; [exact (Hwprv H) | exact Hst | rewrite Hofs_eq, size_chunk_mptr; simpl; unfold item_off_prev; right; ((left; lia) || (right; lia))]]);
                 (destruct (store_inside_wf_preserves_rest bs le m dls w wf Mint32 (dwr_b wf) (Ptrofs.unsigned ofs) v_wr m' _
                              Hst Hw_save Hinwf eq_refl ltac:(rewrite Hofs_eq; simpl; unfold list_item_size; lia) ltac:(intros ? ? Hact; rewrite Eph; exact Hact) Hph') as [Hw' _];
                  exists w; destruct dls; simpl in Eph; subst; exact Hw').
        -- (* DPRemove: store to a free item preserves DPRemove *)
           injection Htr as <-; split; [|intros _; exact Hfrm_disj].
           destruct Hph as [wl [k [Hfw [Hk [Hivs [Hpvs [Hnvs [Hidx0 [Hnum0 [Hiclr Hring]]]]]]]]]].
           destruct (find_wl_in _ _ _ Hfw) as [Hinwl _].
           assert (Hdwf_wl : wl_disj_reg wl (dwr_b wf) (Ptrofs.unsigned ofs) (size_chunk (chunk_of_btype elem_ty))).
           { destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wl wf Hinwl Hinwf) as [Ha Hb];
             split; [eapply region_disj_sub; [exact Ha | lia | lia | lia | lia] | intros nd' Hnd'; eapply region_disj_sub; [exact (Hb nd' Hnd') | lia | lia | lia | lia]]. }
           assert (Hnd_disj : forall i, (i < length ((dwl_b wl, (dwl_off wl + list_off_sent)%Z) :: dwl_xs wl))%nat ->
                     region_disj (dwr_b wf) (Ptrofs.unsigned ofs) (size_chunk (chunk_of_btype elem_ty))
                       (fst (nth i ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent)))
                       (snd (nth i ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent))) list_item_size).
           { intros [|i'] Hi'; [simpl; apply region_disj_sym; eapply region_disj_sub; [exact (proj1 Hdwf_wl) | unfold list_off_sent; lia | unfold list_off_sent, list_item_size, list_hdr_size; lia | lia | lia]|].
             apply region_disj_sym; apply (proj2 Hdwf_wl); simpl; apply nth_In; simpl in Hi'; lia. }
           assert (Hph' : gamma_dlist_phase bs le m' w (DPRemove lid item_vars p_vars n_vars w_n_prv w_p_nxt idx_safe item_cleared w_num)).
           { exists wl, k; split; [exact Hfw | split; [exact Hk | split; [exact Hivs | split; [exact Hpvs | split; [exact Hnvs | split; [|split; [|split]]]]]]].
             - destruct Hidx0 as [idx_nd [Hi [Hne Hli]]]; exists idx_nd; split; [exact Hi | split; [exact Hne|]].
               erewrite region_disj_load_store_other; [exact Hli | exact Hst | rewrite size_chunk_mptr; apply region_disj_sym; eapply region_disj_sub; [exact (proj1 Hdwf_wl) | unfold list_off_idx; lia | unfold list_off_idx, list_hdr_size; lia | lia | lia]].
             - destruct Hnum0 as [n_i [Hln Hnu]]; exists n_i; split; [|exact Hnu].
               erewrite region_disj_load_store_other; [exact Hln | exact Hst | simpl; apply region_disj_sym; eapply region_disj_sub; [exact (proj1 Hdwf_wl) | unfold list_off_num; lia | unfold list_off_num, list_hdr_size; lia | lia | lia]].
             - intro H; destruct (Hiclr H) as [H1 H2];
               split; [erewrite region_disj_load_store_other; [exact H1 | exact Hst | rewrite size_chunk_mptr; eapply region_disj_sub; [exact (Hnd_disj k (proj2 Hk)) | lia | lia | unfold item_off_next; lia | unfold item_off_next, list_item_size; lia]]
                      |erewrite region_disj_load_store_other; [exact H2 | exact Hst | rewrite size_chunk_mptr; eapply region_disj_sub; [exact (Hnd_disj k (proj2 Hk)) | lia | lia | unfold item_off_prev; lia | unfold item_off_prev, list_item_size; lia]]].
             - intros i Hi' Hne'; destruct (Hring i Hi' Hne') as [H1 H2];
               split; [erewrite region_disj_load_store_other; [exact H1 | exact Hst | rewrite size_chunk_mptr; eapply region_disj_sub; [exact (Hnd_disj i Hi') | lia | lia | unfold item_off_next; lia | unfold item_off_next, list_item_size; lia]]
                      |erewrite region_disj_load_store_other; [exact H2 | exact Hst | rewrite size_chunk_mptr; eapply region_disj_sub; [exact (Hnd_disj i Hi') | lia | lia | unfold item_off_prev; lia | unfold item_off_prev, list_item_size; lia]]]. }
           destruct (store_inside_wf_preserves_rest bs le m dls w wf (chunk_of_btype elem_ty) (dwr_b wf) (Ptrofs.unsigned ofs) v_wr m' _
                       Hst Hw_save Hinwf eq_refl ltac:(lia) ltac:(intros ? ? Hact; rewrite Eph; exact Hact) Hph') as [Hw' _].
           exists w; destruct dls; simpl in Eph; subst; exact Hw'.
      * (* Case 3: Store to list header (list->num_items or list->index) *)
        destruct (find_dle_at v off (dl_lists dls)) as [[e foff]|] eqn:Ede.
        -- apply find_dle_at_some in Ede; destruct Ede as [Hine [Ev [Hrng Efoff]]]; subst v foff.
           destruct (Hdl e Hine) as [_ [_ [wl [o1 [Hfw [Hpt1 [Ho1 _]]]]]]].
           rewrite Hpt0 in Hpt1; injection Hpt1 as Eb Eo; subst b o1.
           destruct (find_wl_in _ _ _ Hfw) as [Hinwl Hidwl]; destruct (Hwl wl Hinwl) as [Hgeom _].
           pose proof Hgeom as [[H0 [Hle [Hbm _]]] _].
           assert (Hofs_eq : Ptrofs.unsigned ofs = dwl_off wl + (off - dle_off e))
             by (unfold list_hdr_size in *; rewrite Hofs by lia; lia).
           destruct (dl_phase dls) eqn:Eph; try discriminate.
           ++ (* DPInsert: list->num_items = t (+1) *)
              destruct (Z.eqb (dle_id e) lid && Z.eqb (off - dle_off e) 0 && negb w_num &&
                        match elem_ty with BTint BI32 BUnsigned false => true | _ => false end &&
                        rhs_is_num_delta dls (dle_id e) rhs 1) eqn:Egd; [|discriminate].
              repeat rewrite andb_true_iff in Egd; destruct Egd as [[[[Elid E0] Hwn0] Hty] Hrhs].
              apply Z.eqb_eq in Elid; apply Z.eqb_eq in E0; apply negb_true_iff in Hwn0; subst w_num lid.
              destruct elem_ty as [|sz sg vol| | | | | | |]; try discriminate; destruct sz, sg, vol; try discriminate; simpl in Hst.
              destruct Hph as [wl0 [wf0 [k [Hfw0 [Hff0 [Hhi_lt [Hk [Hpvs [Hnvs [Hidx0 [[n0 [Hln0 Hnu0]] [Hwnxt [Hwprv Hring]]]]]]]]]]]]].
              destruct (find_wl_in _ _ _ Hfw0) as [Hin0 Hid0].
              assert (wl0 = wl) by (eapply (find_wl_unique _ (dle_id e)); [exact (proj1 Hdisj) | exact Hin0 | exact Hid0 | exact Hinwl | congruence]); subst wl0.
              pose proof (rhs_is_num_delta_eval ge e0 le m bs dls w wl rhs (dle_id e) 1 n0 v_wr Hw_save Hinwl Hidwl Hln0 Hrhs Hevr) as Hvwr.
              assert (Hst0 : Mem.store Mint32 m (dwl_b wl) (dwl_off wl + list_off_num) (Vint (Int.repr (Int.unsigned n0 + 1))) = Some m')
                by (unfold list_off_num; rewrite <- E0, <- Hofs_eq, <- Hvwr; exact Hst).
              destruct (find_wr_in _ _ _ Hff0) as [Hinwf0 _].
              assert (Hdwf0 : region_disj (dwl_b wl) (dwl_off wl + list_off_num) 4 (dwr_b wf0) (dwr_off wf0) list_item_size)
                by (eapply region_disj_sub; [exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wl wf0 Hinwl Hinwf0)) | unfold list_off_num; lia | unfold list_off_num, list_hdr_size; lia | lia | lia]).
              assert (Hph' : gamma_dlist_phase bs le m' w (DPInsert (dle_id e) fid p_vars n_vars w_new_nxt w_new_prv w_n_prv w_p_nxt true)).
              { exists wl, wf0, k; split; [exact Hfw0 | split; [exact Hff0 | split; [exact Hhi_lt | split; [exact Hk | split; [exact Hpvs | split; [exact Hnvs | split; [|split; [|split; [|split]]]]]]]]].
                - destruct Hidx0 as [idx_nd [Hi Hli]]; exists idx_nd; split; [exact Hi | erewrite region_disj_load_store_other; [exact Hli | exact Hst0 | simpl; rewrite size_chunk_mptr; unfold list_off_num, list_off_idx; right; left; lia]].
                - exists (Int.repr (Int.unsigned n0 + 1)); split; [eapply store_load_same_mint32; exact Hst0|].
                  pose proof (proj2 (proj2 (proj2 (proj2 Hgeom)))) as Hlen_hi;
                  rewrite Int.unsigned_repr by (unfold Int.max_unsigned, u32_max in *; change Int.modulus with 4294967296; lia); lia.
                - intro H; simpl; erewrite region_disj_load_store_other; [exact (Hwnxt H) | exact Hst0 | simpl; rewrite size_chunk_mptr; eapply region_disj_sub; [exact Hdwf0 | lia | lia | unfold item_off_next; lia | unfold item_off_next, list_item_size; lia]].
                - intro H; simpl; erewrite region_disj_load_store_other; [exact (Hwprv H) | exact Hst0 | simpl; rewrite size_chunk_mptr; eapply region_disj_sub; [exact Hdwf0 | lia | lia | unfold item_off_prev; lia | unfold item_off_prev, list_item_size; lia]].
                - intros i Hi'; destruct (Hring i Hi') as [H1 H2];
                  split; [erewrite region_disj_load_store_other; [exact H1 | exact Hst0 | apply region_disj_sym; rewrite size_chunk_mptr; eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hi' | left; reflexivity | left; reflexivity | simpl; lia]]
                         |erewrite region_disj_load_store_other; [exact H2 | exact Hst0 | apply region_disj_sym; rewrite size_chunk_mptr; eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hi' | right; reflexivity | left; reflexivity | simpl; lia]]]. }
              destruct (store_inside_wl_preserves_other bs le m dls w wl Mint32 (dwl_b wl) (Ptrofs.unsigned ofs) v_wr m'
                          (DPInsert (dle_id e) fid p_vars n_vars w_new_nxt w_new_prv w_n_prv w_p_nxt true) (dl_adj dls) (dl_idx_vars dls) nil nil
                          Hst Hw_save Hinwl ltac:(left; split; [reflexivity | simpl; unfold list_hdr_size; lia])
                          ltac:(simpl; congruence) ltac:(intros ? ? Hne; try rewrite Eph; simpl; congruence) Hph'
                          ltac:(intros ? ? ? H; exact H)
                          ltac:(intros x l0 H; split; [exact H | intros _; rewrite Hofs_eq, E0; simpl; unfold list_off_idx; right; left; lia])
                          ltac:(intros ? ? ? []) ltac:(intros ? ? [])) as [Hw_mid Hfrm_disj].
              destruct (w_new_nxt && w_new_prv && w_n_prv && w_p_nxt) eqn:Eall; injection Htr as <-; split; try (intros _; exact Hfrm_disj).
              ** repeat rewrite andb_true_iff in Eall; destruct Eall as [[[-> ->] ->] ->].
                 eapply promote_dpinsert_world; destruct Hw_mid as [A [B [C [D [E [F [G [H [I0 [J [_ [K [_ [_ L]]]]]]]]]]]]]];
                 unfold gamma_dlist_world; simpl; split; [exact A | split; [exact B | split; [exact C | split; [exact D | split; [exact E |
                 split; [exact F | split; [exact G | split; [exact H | split; [exact I0 | split; [exact J | split; [intros ? ? ? [] | split; [exact K | split; [intros ? ? ? [] | split; [intros ? ? [] | exact L]]]]]]]]]]]]]].
              ** exists w; exact Hw_mid.
           ++ (* DPRemove: either list->index = p_var (foff=8) or list->num_items = t (-1) (foff=0) *)
              destruct Hph as [wl0 [k [Hfw0 [Hk [Hivs [Hpvs [Hnvs [Hidx0 [Hnum0 [Hiclr Hring]]]]]]]]]].
              destruct (find_wl_in _ _ _ Hfw0) as [Hin0 Hid0].
              destruct (Z.eqb (dle_id e) lid && Z.eqb (off - dle_off e) 8 &&
                        match elem_ty with BTpointer _ false => true | _ => false end) eqn:Egd8.
              ** repeat rewrite andb_true_iff in Egd8; destruct Egd8 as [[Elid E8] Hty]; apply Z.eqb_eq in Elid; apply Z.eqb_eq in E8; subst lid.
                 assert (wl0 = wl) by (eapply (find_wl_unique _ (dle_id e)); [exact (proj1 Hdisj) | exact Hin0 | exact Hid0 | exact Hinwl | congruence]); subst wl0.
                 destruct elem_ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate; simpl in Hst.
                 destruct (ptr_var_const_offset rhs) as [[rv roff]|] eqn:Erhs; [|discriminate]; destruct roff; try discriminate.
                 destruct (z_in_list rv p_vars) eqn:Ervp; [|discriminate]; apply z_in_list_true_iff in Ervp.
                 destruct (Hpvs rv Ervp) as [_ Hptrv].
                 set (sent := (dwl_b wl, dwl_off wl + list_off_sent)) in *.
                 set (ring := sent :: dwl_xs wl) in *.
                 assert (Hvwr : v_wr = Vptr (fst (ring_prev ring sent k)) (Ptrofs.repr (snd (ring_prev ring sent k)))).
                 { pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs rv 0 _ _ v_wr Erhs Hptrv Hevr
                                 ltac:(match goal with |- Ptrofs.unsigned ?x + 0 <= u64_max => pose proof (Ptrofs.unsigned_range x); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia end)) as Hr.
                   rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hr; exact Hr. }
                 assert (Hst8 : Mem.store Mptr m (dwl_b wl) (dwl_off wl + list_off_idx) v_wr = Some m')
                   by (unfold list_off_idx; rewrite <- E8, <- Hofs_eq; exact Hst).
                 assert (Hprv_neq : ring_prev ring sent k <> nth k ring sent).
                 { unfold ring_prev; intro Heq.
                   assert (Hidx_eq : ring_prev_idx (length ring) k = k)
                     by (eapply eq_ring_idx_unique; [exact (proj1 (proj2 Hgeom)) | apply ring_prev_idx_lt; unfold ring; simpl; lia | exact (proj2 Hk) | exact Heq]).
                   unfold ring_prev_idx in Hidx_eq; cbv zeta in Hk; destruct Hk as [Hk1 Hk2].
                   assert (Hk_pos : (k + length ring - 1 = (k - 1) + length ring)%nat) by lia.
                   rewrite Hk_pos, nat_mod_add_1, Nat.mod_small in Hidx_eq by lia; lia. }
                 assert (Hph' : gamma_dlist_phase bs le m' w (DPRemove (dle_id e) item_vars p_vars n_vars w_n_prv w_p_nxt true item_cleared w_num)).
                 { exists wl, k; split; [exact Hfw0 | split; [exact Hk | split; [exact Hivs | split; [exact Hpvs | split; [exact Hnvs | split; [|split; [|split]]]]]]].
                   - exists (ring_prev ring sent k); split; [unfold ring_prev; apply nth_In; apply ring_prev_idx_lt; unfold ring; simpl; lia | split; [intros _; exact Hprv_neq | rewrite Hvwr in Hst8; eapply store_load_same_mptr; exact Hst8]].
                   - destruct Hnum0 as [n_i [Hln Hnu]]; exists n_i; split; [erewrite region_disj_load_store_other; [exact Hln | exact Hst8 | rewrite size_chunk_mptr; simpl; unfold list_off_idx, list_off_num; right; right; lia] | exact Hnu].
                   - intro H; destruct (Hiclr H) as [H1 H2];
                     split; [erewrite region_disj_load_store_other; [exact H1 | exact Hst8 | apply region_disj_sym; rewrite size_chunk_mptr; eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact (proj2 Hk) | left; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]]
                            |erewrite region_disj_load_store_other; [exact H2 | exact Hst8 | apply region_disj_sym; rewrite size_chunk_mptr; eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact (proj2 Hk) | right; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]]].
                   - intros i Hi' Hne'; destruct (Hring i Hi' Hne') as [H1 H2];
                     split; [erewrite region_disj_load_store_other; [exact H1 | exact Hst8 | apply region_disj_sym; rewrite size_chunk_mptr; eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hi' | left; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]]
                            |erewrite region_disj_load_store_other; [exact H2 | exact Hst8 | apply region_disj_sym; rewrite size_chunk_mptr; eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hi' | right; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]]]. }
                 destruct (store_inside_wl_preserves_other bs le m dls w wl Mptr (dwl_b wl) (Ptrofs.unsigned ofs) v_wr m'
                             (DPRemove (dle_id e) item_vars p_vars n_vars w_n_prv w_p_nxt true item_cleared w_num)
                             (dl_adj dls) (filter (fun '(_, il) => negb (Z.eqb il (dle_id e))) (dl_idx_vars dls)) (dl_num_vars dls) (dl_num_alias dls)
                             Hst Hw_save Hinwl ltac:(left; split; [reflexivity | rewrite size_chunk_mptr; unfold list_hdr_size; lia])
                             ltac:(simpl; congruence) ltac:(intros ? ? Hne; try rewrite Eph; simpl; congruence) Hph'
                             ltac:(intros ? ? ? H; exact H)
                             ltac:(intros x l0 H; apply filter_In in H; destruct H as [Hi Hne]; apply negb_true_iff, Z.eqb_neq in Hne; split; [exact Hi | intro; congruence])
                             ltac:(intros x l0 d H; split; [exact H | intros _; rewrite Hofs_eq, E8, size_chunk_mptr; unfold list_off_num; right; right; lia])
                             ltac:(intros x av H; split; [exact H | rewrite Hofs_eq, E8, size_chunk_mptr; unfold list_off_num; right; right; lia])) as [Hw_mid Hfrm_disj].
                 destruct (w_n_prv && w_p_nxt && w_num) eqn:Eall; injection Htr as <-; split; try (intros _; exact Hfrm_disj).
                 --- repeat rewrite andb_true_iff in Eall; destruct Eall as [[-> ->] ->].
                     eapply promote_dpremove_world; destruct Hw_mid as [A [B [C [D [E [F [G [H [I0 [_ [_ [_ [_ [_ L]]]]]]]]]]]]]];
                     unfold gamma_dlist_world; simpl; split; [exact A | split; [exact B | split; [exact C | split; [exact D | split; [exact E |
                     split; [exact F | split; [exact G | split; [exact H | split; [exact I0 | split; [intros ? [] | split; [intros ? ? ? [] | split; [intros ? ? [] | split; [intros ? ? ? [] | split; [intros ? ? [] | exact L]]]]]]]]]]]]]].
                 --- exists w; exact Hw_mid.
              ** destruct (Z.eqb (dle_id e) lid && Z.eqb (off - dle_off e) 0 && negb w_num &&
                           match elem_ty with BTint BI32 BUnsigned false => true | _ => false end &&
                           rhs_is_num_delta dls (dle_id e) rhs (-1)) eqn:Egd0; [|discriminate].
                 repeat rewrite andb_true_iff in Egd0; destruct Egd0 as [[[[Elid E0] Hwn0] Hty] Hrhs].
                 apply Z.eqb_eq in Elid; apply Z.eqb_eq in E0; apply negb_true_iff in Hwn0; subst w_num lid.
                 assert (wl0 = wl) by (eapply (find_wl_unique _ (dle_id e)); [exact (proj1 Hdisj) | exact Hin0 | exact Hid0 | exact Hinwl | congruence]); subst wl0.
                 destruct elem_ty as [|sz sg vol| | | | | | |]; try discriminate; destruct sz, sg, vol; try discriminate; simpl in Hst.
                 destruct Hnum0 as [n0 [Hln0 Hnu0]].
                 pose proof (rhs_is_num_delta_eval ge e0 le m bs dls w wl rhs (dle_id e) (-1) n0 v_wr Hw_save Hinwl Hidwl Hln0 Hrhs Hevr) as Hvwr.
                 assert (Hst0 : Mem.store Mint32 m (dwl_b wl) (dwl_off wl + list_off_num) (Vint (Int.repr (Int.unsigned n0 + (-1)))) = Some m')
                   by (unfold list_off_num; rewrite <- E0, <- Hofs_eq, <- Hvwr; exact Hst).
                 assert (Hph' : gamma_dlist_phase bs le m' w (DPRemove (dle_id e) item_vars p_vars n_vars w_n_prv w_p_nxt idx_safe item_cleared true)).
                 { exists wl, k; split; [exact Hfw0 | split; [exact Hk | split; [exact Hivs | split; [exact Hpvs | split; [exact Hnvs | split; [|split; [|split]]]]]]].
                   - destruct Hidx0 as [idx_nd [Hi [Hne Hli]]]; exists idx_nd; split; [exact Hi | split; [exact Hne|]].
                     erewrite region_disj_load_store_other; [exact Hli | exact Hst0 | simpl; rewrite size_chunk_mptr; unfold list_off_num, list_off_idx; right; left; lia].
                   - exists (Int.repr (Int.unsigned n0 + (-1))); split; [eapply store_load_same_mint32; exact Hst0|].
                     pose proof (Int.unsigned_range n0) as Hrng_n0;
                     assert (Hlen1 : 1 <= Z.of_nat (length (dwl_xs wl)))
                       by (destruct Hk as [Hk1 Hk2]; simpl in Hk2;
                           pose proof (proj1 (Nat2Z.inj_le _ _) Hk1) as H1;
                           pose proof (proj1 (Nat2Z.inj_lt _ _) Hk2) as H2;
                           rewrite Nat2Z.inj_succ in H2; apply Z.lt_succ_r in H2; simpl in H1;
                           exact (Z.le_trans _ _ _ H1 H2));
                     simpl in Hnu0;
                     rewrite Int.unsigned_repr; [simpl; lia | unfold Int.max_unsigned; change Int.modulus with 4294967296 in *; lia].
                   - intro H; destruct (Hiclr H) as [H1 H2];
                     split; [erewrite region_disj_load_store_other; [exact H1 | exact Hst0 | apply region_disj_sym; rewrite size_chunk_mptr; eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact (proj2 Hk) | left; reflexivity | left; reflexivity | simpl; lia]]
                            |erewrite region_disj_load_store_other; [exact H2 | exact Hst0 | apply region_disj_sym; rewrite size_chunk_mptr; eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact (proj2 Hk) | right; reflexivity | left; reflexivity | simpl; lia]]].
                   - intros i Hi' Hne'; destruct (Hring i Hi' Hne') as [H1 H2];
                     split; [erewrite region_disj_load_store_other; [exact H1 | exact Hst0 | apply region_disj_sym; rewrite size_chunk_mptr; eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hi' | left; reflexivity | left; reflexivity | simpl; lia]]
                            |erewrite region_disj_load_store_other; [exact H2 | exact Hst0 | apply region_disj_sym; rewrite size_chunk_mptr; eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hi' | right; reflexivity | left; reflexivity | simpl; lia]]]. }
                 destruct (store_inside_wl_preserves_other bs le m dls w wl Mint32 (dwl_b wl) (Ptrofs.unsigned ofs) v_wr m'
                             (DPRemove (dle_id e) item_vars p_vars n_vars w_n_prv w_p_nxt idx_safe item_cleared true)
                             (dl_adj dls) (dl_idx_vars dls) nil nil
                             Hst Hw_save Hinwl ltac:(left; split; [reflexivity | simpl; unfold list_hdr_size; lia])
                             ltac:(simpl; congruence) ltac:(intros ? ? Hne; try rewrite Eph; simpl; congruence) Hph'
                             ltac:(intros ? ? ? H; exact H)
                             ltac:(intros x l0 H; split; [exact H | intros _; rewrite Hofs_eq, E0; simpl; unfold list_off_idx; right; left; lia])
                             ltac:(intros ? ? ? []) ltac:(intros ? ? [])) as [Hw_mid Hfrm_disj].
                 destruct (w_n_prv && w_p_nxt && idx_safe) eqn:Eall; injection Htr as <-; split; try (intros _; exact Hfrm_disj).
                 --- repeat rewrite andb_true_iff in Eall; destruct Eall as [[-> ->] ->].
                     eapply promote_dpremove_world; destruct Hw_mid as [A [B [C [D [E [F [G [H [I0 [_ [_ [_ [_ [_ L]]]]]]]]]]]]]];
                     unfold gamma_dlist_world; simpl; split; [exact A | split; [exact B | split; [exact C | split; [exact D | split; [exact E |
                     split; [exact F | split; [exact G | split; [exact H | split; [exact I0 | split; [intros ? [] | split; [intros ? ? ? [] | split; [intros ? ? [] | split; [intros ? ? ? [] | split; [intros ? ? [] | exact L]]]]]]]]]]]]]].
                 --- exists w; exact Hw_mid.
        -- (* Case 4: Store to a ring node (DPInsert p->next/n->prev, DPRemove p->next/n->prev/item->0, DPNone->DPRemove) *)
           destruct elem_ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate; simpl in Hst.
           destruct (dl_phase dls) eqn:Eph; try discriminate.
           ++ (* DPNone -> DPRemove: n_var->prev = p_var *)
              destruct (Z.eqb off 16) eqn:E16; [|discriminate]; apply Z.eqb_eq in E16; subst off.
              destruct (ptr_var_const_offset rhs) as [[rv roff]|] eqn:Erhs; [|discriminate]; destruct roff; try discriminate.
              destruct (find _ (dl_adj dls)) as [[[lid iv] nv0]|] eqn:Efnd; [|discriminate].
              injection Htr as <-.
              apply find_some in Efnd; destruct Efnd as [Hin_adj1 Hcond].
              repeat rewrite andb_true_iff in Hcond; destruct Hcond as [[Env Hex2] Hex3].
              apply Z.eqb_eq in Env; subst nv0.
              apply existsb_exists in Hex2; destruct Hex2 as [[[l2 pv2] iv2] [Hin_adj2 Hc2]];
              repeat rewrite andb_true_iff in Hc2; destruct Hc2 as [[El2 Epv2] Eiv2];
              apply Z.eqb_eq in El2; apply Z.eqb_eq in Epv2; apply Z.eqb_eq in Eiv2; subst l2 pv2 iv2.
              apply existsb_exists in Hex3; destruct Hex3 as [dn [Hin_dn Hc3]];
              repeat rewrite andb_true_iff in Hc3; destruct Hc3 as [[Ednv Hns] El3].
              apply Z.eqb_eq in Ednv; destruct (dnv_lids dn) as [|l3 [|? ?]] eqn:Elids; try discriminate; apply Z.eqb_eq in El3; subst l3.
              destruct (Hadj lid iv v Hin_adj1) as [Hiv_pos [Hv_pos [wl [k [Hfw [Hk [Hpt_iv Hpt_v]]]]]]].
              destruct (Hadj lid rv iv Hin_adj2) as [Hrv_pos [_ [wl2 [k2 [Hfw2 [Hk2 [Hpt_rv Hpt_iv2]]]]]]].
              destruct (Hdn dn Hin_dn) as [_ [lid3 [wl3 [nd3 [Hinl3 [Hfw3 [Hinr3 [Hpt_dn _]]]]]]]].
              rewrite Elids in Hinl3; destruct Hinl3 as [<- | []]; rewrite Hns in Hinr3; rewrite Ednv in Hpt_dn.
              destruct (find_wl_in _ _ _ Hfw) as [Hinwl Hidwl]; destruct (find_wl_in _ _ _ Hfw2) as [Hinwl2 Hidwl2]; destruct (find_wl_in _ _ _ Hfw3) as [Hinwl3 Hidwl3].
              assert (wl2 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hinwl2 | exact Hidwl2 | exact Hinwl | exact Hidwl]); subst wl2.
              assert (wl3 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hinwl3 | exact Hidwl3 | exact Hinwl | exact Hidwl]); subst wl3.
              destruct (Hwl wl Hinwl) as [Hgeom Hlnks]; destruct (Hlnks ltac:(try rewrite Eph; discriminate)) as [Hidx0 [Hnum0 Hring]].
              set (sent := (dwl_b wl, dwl_off wl + list_off_sent)) in *.
              set (ring := sent :: dwl_xs wl) in *.
              assert (Hk_ge1 : (1 <= k)%nat).
              { destruct k as [|k']; [|lia]; exfalso.
                destruct nd3 as [b3 o3]; rewrite Hpt_iv in Hpt_dn; simpl in Hpt_dn.
                destruct Hgeom as [[H0 [Hle [Hbm _]]] [Hnd [Hxs _]]].
                pose proof (Hxs (b3, o3) Hinr3) as [H0' [Hle' [Hbm' _]]].
                assert (Eb : dwl_b wl = b3) by congruence; assert (Eo : Ptrofs.repr (dwl_off wl + list_off_sent) = Ptrofs.repr o3) by congruence.
                assert (Ho : dwl_off wl + list_off_sent = o3)
                  by (rewrite <- (ptrofs_unsigned_repr_u64 (dwl_off wl + list_off_sent)) by (unfold list_off_sent, list_hdr_size in *; lia);
                      rewrite <- (ptrofs_unsigned_repr_u64 o3) by (unfold list_item_size in *; lia); rewrite Eo; reflexivity).
                inversion Hnd as [|? ? Hns' _]; subst; apply Hns'; exact Hinr3. }
              assert (Hk2_eq : k2 = ring_prev_idx (length ring) k).
              { rewrite Hpt_iv in Hpt_iv2.
                assert (Hnd_eq : ring_next ring sent k2 = nth k ring sent).
                { destruct (ring_next ring sent k2) as [b1 o1] eqn:Er1; destruct (nth k ring sent) as [b2 o2] eqn:Er2.
                  pose proof (valid_dlist_ring_item_valid _ _ _ _ _ _ (b1, o1) Hgeom ltac:(rewrite <- Er1; unfold ring_next; apply nth_In; apply ring_next_idx_lt; unfold ring; simpl; lia)) as [Ha1 [Hb1 [Hc1 _]]].
                  pose proof (valid_dlist_ring_item_valid _ _ _ _ _ _ (b2, o2) Hgeom ltac:(rewrite <- Er2; apply nth_In; exact Hk)) as [Ha2 [Hb2 [Hc2 _]]].
                  simpl in Hpt_iv2; assert (Eb : b2 = b1) by congruence; assert (Eo : Ptrofs.repr o2 = Ptrofs.repr o1) by congruence.
                  subst b2; f_equal; rewrite <- (ptrofs_unsigned_repr_u64 o1) by (unfold list_item_size in *; lia);
                  rewrite <- (ptrofs_unsigned_repr_u64 o2) by (unfold list_item_size in *; lia); rewrite Eo; reflexivity. }
                unfold ring_next in Hnd_eq; assert (Hie : ring_next_idx (length ring) k2 = k)
                  by (eapply eq_ring_idx_unique; [exact (proj1 (proj2 Hgeom)) | apply ring_next_idx_lt; unfold ring; simpl; lia | exact Hk | exact Hnd_eq]).
                rewrite <- Hie; symmetry; apply ring_prev_next_id; exact Hk2. }
              subst k2.
              set (n_idx := ring_next_idx (length ring) k) in *.
              assert (Hn_lt : (n_idx < length ring)%nat) by (unfold n_idx; apply ring_next_idx_lt; unfold ring; simpl; lia).
              assert (Hreg_n : valid_item_region bs m (nth n_idx ring sent))
                by (eapply valid_dlist_ring_item_valid; [exact Hgeom | apply nth_In; exact Hn_lt]).
              destruct (nth n_idx ring sent) as [nb no] eqn:En_eq.
              assert (Hpt_v' : Maps.PTree.get (pos_of_z v) le = Some (Vptr nb (Ptrofs.repr no)))
                by (change (Vptr nb (Ptrofs.repr no)) with (Vptr (fst (nb, no)) (Ptrofs.repr (snd (nb, no)))); rewrite <- En_eq; exact Hpt_v).
              rewrite Hpt0 in Hpt_v'; injection Hpt_v' as Eb Eo; subst b o0; destruct Hreg_n as [H0n [Hlen [Hbmn _]]].
              assert (Hofs_eq : Ptrofs.unsigned ofs = no + item_off_prev)
                by (unfold item_off_prev, list_item_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
              assert (Hvwr : v_wr = Vptr (fst (ring_prev ring sent k)) (Ptrofs.repr (snd (ring_prev ring sent k)))).
              { pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs rv 0 _ _ v_wr Erhs Hpt_rv Hevr
                              ltac:(match goal with |- Ptrofs.unsigned ?x + 0 <= u64_max => pose proof (Ptrofs.unsigned_range x); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia end)) as Hr.
                rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hr; exact Hr. }
              assert (Hst_n : Mem.store Mptr m nb (no + item_off_prev) v_wr = Some m') by (rewrite <- Hofs_eq; exact Hst).
              assert (Hloc_n : (nb = dwl_b wl /\ dwl_off wl <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + size_chunk Mptr <= dwl_off wl + list_hdr_size) \/
                               (exists nd, In nd (dwl_xs wl) /\ nb = fst nd /\ snd nd <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + size_chunk Mptr <= snd nd + list_item_size)).
              { destruct n_idx as [|n']; [simpl in En_eq; injection En_eq as <- <-; left; rewrite Hofs_eq, size_chunk_mptr; unfold list_off_sent, item_off_prev, list_hdr_size; split; [reflexivity | lia]|].
                right; exists (nb, no); split; [rewrite <- En_eq; simpl; apply nth_In; unfold ring in Hn_lt; simpl in Hn_lt; lia | simpl; rewrite Hofs_eq, size_chunk_mptr; unfold item_off_prev, list_item_size; lia]. }
              assert (Hph' : gamma_dlist_phase bs le m' w (DPRemove lid [iv] [rv] [v] true false false false false)).
              { exists wl, k; split; [exact Hfw | split; [split; [exact Hk_ge1 | exact Hk] | split; [intros x [<- | []]; split; [exact Hiv_pos | exact Hpt_iv] | split; [intros x [<- | []]; split; [exact Hrv_pos | exact Hpt_rv] | split; [intros x [<- | []]; split; [exact Hv_pos | exact Hpt_v] | split; [|split; [|split]]]]]]].
                - destruct Hidx0 as [idx_nd [Hi Hli]]; exists idx_nd; split; [exact Hi | split; [discriminate|]].
                  erewrite region_disj_load_store_other; [exact Hli | exact Hst_n | rewrite size_chunk_mptr;
                    replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity);
                    eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]].
                - destruct Hnum0 as [n_i [Hln Hnu]]; exists n_i; split; [|lia].
                  erewrite region_disj_load_store_other; [exact Hln | exact Hst_n | rewrite size_chunk_mptr; simpl;
                    replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity);
                    eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | left; reflexivity | simpl; lia]].
                - intros _; destruct (Hring k Hk) as [H1 H2];
                  assert (Hnek : k <> n_idx) by (unfold n_idx, ring_next_idx; destruct (Nat.eq_dec (k + 1) (length ring)) as [He | Hne]; [rewrite He, Nat.Div0.mod_same; lia | rewrite Nat.mod_small; lia]).
                  split; [erewrite region_disj_load_store_other; [exact H1 | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hn_lt | exact Hk | right; reflexivity | left; reflexivity | left; exact Hnek]]
                         |erewrite region_disj_load_store_other; [exact H2 | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hn_lt | exact Hk | right; reflexivity | right; reflexivity | left; exact Hnek]]].
                - intros i Hi' Hnek; destruct (Hring i Hi') as [H1 H2]; cbv zeta; split.
                  + erewrite region_disj_load_store_other; [exact H1 | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hn_lt | exact Hi' | right; reflexivity | left; reflexivity | right; unfold item_off_next, item_off_prev; lia]].
                  + destruct (Nat.eqb i n_idx) eqn:Ein.
                    * apply Nat.eqb_eq in Ein; subst i; change (ring_next_idx (length ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl)) k) with n_idx; rewrite Nat.eqb_refl; cbn [andb]; rewrite Hvwr in Hst_n; pose proof (store_load_same_mptr _ _ _ _ _ _ Hst_n) as Hsl; replace nb with (fst (nth n_idx ring sent)) in Hsl by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) in Hsl by (rewrite En_eq; reflexivity); exact Hsl.
                    * apply Nat.eqb_neq in Ein; change (ring_next_idx (length ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl)) k) with n_idx; rewrite (proj2 (Nat.eqb_neq _ _) Ein); cbn [andb]; erewrite region_disj_load_store_other; [exact H2 | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hn_lt | exact Hi' | right; reflexivity | right; reflexivity | left; exact Ein]]. }
              destruct (store_inside_wl_preserves_other bs le m dls w wl Mptr nb (Ptrofs.unsigned ofs) v_wr m'
                          (DPRemove lid [iv] [rv] [v] true false false false false) nil (dl_idx_vars dls) (dl_num_vars dls) (dl_num_alias dls)
                          Hst Hw_save Hinwl Hloc_n ltac:(simpl; congruence) ltac:(intros ? ? _; try rewrite Eph; discriminate) Hph'
                          ltac:(intros ? ? ? [])
                          ltac:(intros x l0 H; split; [exact H | intros _; rewrite Hofs_eq, size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]])
                          ltac:(intros x l0 d H; split; [exact H | intros _; rewrite Hofs_eq, size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | left; reflexivity | simpl; lia]])
                          ltac:(intros x av H; split; [exact H | rewrite Hofs_eq, size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | left; reflexivity | simpl; lia]])) as [Hw_mid Hfrm_disj].
              split; [exists w; exact Hw_mid | intros _; exact Hfrm_disj].
           ++ (* DPInsert: p->next = new_item (off=8) or n->prev = new_item (off=16) *)
              destruct Hph as [wl [wf [k [Hfw [Hff [Hhi_lt [Hk [Hpvs [Hnvs [Hidx0 [Hnum0 [Hwnxt [Hwprv Hring]]]]]]]]]]]]].
              destruct (find_wl_in _ _ _ Hfw) as [Hinwl Hidwl]; destruct (find_wr_in _ _ _ Hff) as [Hinwf Hidwf].
              destruct (Hwl wl Hinwl) as [Hgeom _].
              set (sent := (dwl_b wl, dwl_off wl + list_off_sent)) in *.
              set (ring := sent :: dwl_xs wl) in *.
              destruct (match ptr_var_const_offset rhs with
                        | Some (rv, roff) => match find_dfe_at rv roff (dl_frees dls) with Some (f2, 0) => Z.eqb (dfe_id f2) fid | _ => false end
                        | None => false end) eqn:Enew; [|discriminate]; simpl in Htr.
              assert (Hvwr : v_wr = Vptr (dwr_b wf) (Ptrofs.repr (dwr_off wf))).
              { destruct (ptr_var_const_offset rhs) as [[rv roff]|] eqn:Erhs; [|discriminate].
                destruct (find_dfe_at rv roff (dl_frees dls)) as [[f2 f2o]|] eqn:Edf2; [|discriminate]; destruct f2o; try discriminate.
                apply Z.eqb_eq in Enew; apply find_dfe_at_some in Edf2; destruct Edf2 as [Hinf2 [Erv [_ E0]]]; subst rv.
                destruct (Hdf f2 Hinf2) as [_ [_ [wf2 [o2 [Hff2 [Hpt2 Ho2]]]]]].
                destruct (find_wr_in _ _ _ Hff2) as [Hin2 Hid2].
                assert (wf2 = wf) by (eapply (find_wr_unique _ fid); [exact (proj1 (proj2 (proj2 Hdisj))) | exact Hin2 | congruence | exact Hinwf | exact Hidwf]); subst wf2.
                destruct (Hwf wf Hinwf) as [H0f [Hlef [Hbmf _]]].
                replace (dwr_off wf) with (Ptrofs.unsigned o2 + roff) by lia.
                eapply ptr_var_const_offset_eval_total; [exact Erhs | exact Hpt2 | exact Hevr | unfold list_item_size in *; lia]. }
              assert (Hdj_wf_node : forall j foff_nd, (j < length ring)%nat -> (foff_nd = 8 \/ foff_nd = 16) ->
                        region_disj (fst (nth j ring sent)) (snd (nth j ring sent) + foff_nd) 8 (dwr_b wf) (dwr_off wf) list_item_size).
              { intros j foff_nd Hj Hfnd; destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wl wf Hinwl Hinwf) as [Ha Hb].
                destruct j as [|j']; [simpl; eapply region_disj_sub; [exact Ha | unfold list_off_sent; lia | unfold list_off_sent, list_hdr_size; lia | lia | lia]|].
                unfold ring, sent in *; simpl in *;
                assert (Hinj' : In (nth j' (dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent)) (dwl_xs wl))
                  by (apply (@nth_In node_addr); change (@length (block * Z) (dwl_xs wl)) with (@length node_addr (dwl_xs wl)) in *; lia);
                specialize (Hb _ Hinj'); change (@nth node_addr) with (@nth (block * Z)) in Hb;
                eapply region_disj_sub; [exact Hb | lia | unfold list_item_size; lia | lia | lia]. }
              destruct (Z.eqb off 8 && z_in_list v p_vars) eqn:Ep8.
              ** apply andb_true_iff in Ep8; destruct Ep8 as [Eo8 Evp]; apply Z.eqb_eq in Eo8; apply z_in_list_true_iff in Evp; subst off.
                 destruct (Hpvs v Evp) as [_ Hptv].
                 pose proof (valid_dlist_ring_item_valid _ _ _ _ _ _ (nth k ring sent) Hgeom (@nth_In _ k ring sent Hk)) as Hregp.
                 destruct (nth k ring sent) as [pb po] eqn:Ep_eq.
                 assert (Hptv' : Maps.PTree.get (pos_of_z v) le = Some (Vptr pb (Ptrofs.repr po)))
                   by (exact Hptv || (change (Vptr pb (Ptrofs.repr po)) with (Vptr (fst (pb, po)) (Ptrofs.repr (snd (pb, po)))); rewrite <- Ep_eq; exact Hptv)).
                 rewrite Hpt0 in Hptv'; injection Hptv' as Eb Eo; subst b o0; destruct Hregp as [H0p [Hlep [Hbmp _]]].
                 assert (Hofs_eq : Ptrofs.unsigned ofs = po + item_off_next)
                   by (unfold item_off_next, list_item_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
                 assert (Hst_p : Mem.store Mptr m pb (po + item_off_next) v_wr = Some m') by (rewrite <- Hofs_eq; exact Hst).
                 assert (Hloc_p : (pb = dwl_b wl /\ dwl_off wl <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + size_chunk Mptr <= dwl_off wl + list_hdr_size) \/
                                  (exists nd, In nd (dwl_xs wl) /\ pb = fst nd /\ snd nd <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + size_chunk Mptr <= snd nd + list_item_size)).
                 { destruct k as [|k']; [simpl in Ep_eq; injection Ep_eq as <- <-; left; rewrite Hofs_eq, size_chunk_mptr; unfold list_off_sent, item_off_next, list_hdr_size; split; [reflexivity | lia]|].
                   right; exists (pb, po); split; [rewrite <- Ep_eq; simpl; apply nth_In; unfold ring in Hk; simpl in Hk; lia | simpl; rewrite Hofs_eq, size_chunk_mptr; unfold item_off_next, list_item_size; lia]. }
                 assert (Hph' : gamma_dlist_phase bs le m' w (DPInsert lid fid p_vars n_vars w_new_nxt w_new_prv w_n_prv true w_num)).
                 { exists wl, wf, k; split; [exact Hfw | split; [exact Hff | split; [exact Hhi_lt | split; [exact Hk | split; [rewrite <- Ep_eq in Hpvs; exact Hpvs | split; [exact Hnvs | split; [|split; [|split; [|split]]]]]]]]].
                   - destruct Hidx0 as [idx_nd [Hi Hli]]; exists idx_nd; split; [exact Hi | erewrite region_disj_load_store_other; [exact Hli | exact Hst_p | rewrite size_chunk_mptr; replace pb with (fst (nth k ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth k ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hk | left; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]]].
                   - destruct Hnum0 as [n_i [Hln Hnu]]; exists n_i; split; [erewrite region_disj_load_store_other; [exact Hln | exact Hst_p | rewrite size_chunk_mptr; simpl; replace pb with (fst (nth k ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth k ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hk | left; reflexivity | left; reflexivity | simpl; lia]] | exact Hnu].
                   - intro H; simpl; erewrite region_disj_load_store_other; [exact (Hwnxt H) | exact Hst_p | rewrite size_chunk_mptr; replace pb with (fst (nth k ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth k ring sent)) by (rewrite Ep_eq; reflexivity); eapply region_disj_sub; [exact (Hdj_wf_node k 8 Hk (or_introl eq_refl)) | unfold item_off_next; lia | unfold item_off_next; lia | unfold item_off_next; lia | unfold item_off_next, list_item_size; lia]].
                   - intro H; simpl; erewrite region_disj_load_store_other; [rewrite <- Ep_eq in Hwprv; exact (Hwprv H) | exact Hst_p | rewrite size_chunk_mptr; replace pb with (fst (nth k ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth k ring sent)) by (rewrite Ep_eq; reflexivity); eapply region_disj_sub; [exact (Hdj_wf_node k 8 Hk (or_introl eq_refl)) | unfold item_off_next; lia | unfold item_off_next; lia | unfold item_off_prev; lia | unfold item_off_prev, list_item_size; lia]].
                   - intros i Hi'; destruct (Hring i Hi') as [H1 H2]; cbv zeta; split.
                     + destruct (Nat.eqb i k) eqn:Eik.
                       * apply Nat.eqb_eq in Eik; subst i; try rewrite Nat.eqb_refl; cbn [andb]; rewrite Hvwr in Hst_p; pose proof (store_load_same_mptr _ _ _ _ _ _ Hst_p) as Hsl; replace pb with (fst (nth k ring sent)) in Hsl by (rewrite Ep_eq; reflexivity); replace po with (snd (nth k ring sent)) in Hsl by (rewrite Ep_eq; reflexivity); exact Hsl.
                       * apply Nat.eqb_neq in Eik; try rewrite (proj2 (Nat.eqb_neq _ _) Eik) in H1 |- *; try rewrite !andb_false_r in H1 |- *; cbn [andb] in H1 |- *.
                         erewrite region_disj_load_store_other; [exact H1 | exact Hst_p | rewrite size_chunk_mptr; replace pb with (fst (nth k ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth k ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hk | exact Hi' | left; reflexivity | left; reflexivity | left; exact Eik]].
                     + erewrite region_disj_load_store_other; [exact H2 | exact Hst_p | rewrite size_chunk_mptr; replace pb with (fst (nth k ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth k ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hk | exact Hi' | left; reflexivity | right; reflexivity | right; unfold item_off_next, item_off_prev; lia]]. }
                 destruct (store_inside_wl_preserves_other bs le m dls w wl Mptr pb (Ptrofs.unsigned ofs) v_wr m'
                             (DPInsert lid fid p_vars n_vars w_new_nxt w_new_prv w_n_prv true w_num) nil (dl_idx_vars dls) (dl_num_vars dls) (dl_num_alias dls)
                             Hst Hw_save Hinwl Hloc_p ltac:(simpl; congruence) ltac:(intros ? ? Hne; try rewrite Eph; simpl; congruence) Hph'
                             ltac:(intros ? ? ? [])
                             ltac:(intros x l0 H; split; [exact H | intros _; rewrite Hofs_eq, size_chunk_mptr; replace pb with (fst (nth k ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth k ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hk | left; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]])
                             ltac:(intros x l0 d H; split; [exact H | intros _; rewrite Hofs_eq, size_chunk_mptr; replace pb with (fst (nth k ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth k ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hk | left; reflexivity | left; reflexivity | simpl; lia]])
                             ltac:(intros x av H; split; [exact H | rewrite Hofs_eq, size_chunk_mptr; replace pb with (fst (nth k ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth k ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hk | left; reflexivity | left; reflexivity | simpl; lia]])) as [Hw_mid Hfrm_disj].
                 destruct (w_new_nxt && w_new_prv && w_n_prv && w_num) eqn:Eall; injection Htr as <-; split; try (intros _; exact Hfrm_disj).
                 --- repeat rewrite andb_true_iff in Eall; destruct Eall as [[[-> ->] ->] ->].
                     eapply promote_dpinsert_world; destruct Hw_mid as [A [B [C [D [E [F [G [H [I0 [J [_ [K [_ [_ L]]]]]]]]]]]]]];
                     unfold gamma_dlist_world; simpl; split; [exact A | split; [exact B | split; [exact C | split; [exact D | split; [exact E |
                     split; [exact F | split; [exact G | split; [exact H | split; [exact I0 | split; [exact J | split; [intros ? ? ? [] | split; [exact K | split; [intros ? ? ? [] | split; [intros ? ? [] | exact L]]]]]]]]]]]]]].
                 --- exists w; exact Hw_mid.
              ** destruct (Z.eqb off 16 && z_in_list v n_vars) eqn:En16; [|discriminate].
                 apply andb_true_iff in En16; destruct En16 as [Eo16 Evn]; apply Z.eqb_eq in Eo16; apply z_in_list_true_iff in Evn; subst off.
                 destruct (Hnvs v Evn) as [_ Hptv].
                 set (n_idx := ring_next_idx (length ring) k) in *.
                 assert (Hn_lt : (n_idx < length ring)%nat) by (unfold n_idx; apply ring_next_idx_lt; unfold ring; simpl; lia).
                 pose proof (valid_dlist_ring_item_valid _ _ _ _ _ _ (nth n_idx ring sent) Hgeom (@nth_In _ n_idx ring sent Hn_lt)) as Hregn.
                 destruct (nth n_idx ring sent) as [nb no] eqn:En_eq.
                 assert (Hptv' : Maps.PTree.get (pos_of_z v) le = Some (Vptr nb (Ptrofs.repr no)))
                   by (change (Vptr nb (Ptrofs.repr no)) with (Vptr (fst (nb, no)) (Ptrofs.repr (snd (nb, no)))); rewrite <- En_eq; exact Hptv).
                 rewrite Hpt0 in Hptv'; injection Hptv' as Eb Eo; subst b o0; destruct Hregn as [H0n [Hlen [Hbmn _]]].
                 assert (Hofs_eq : Ptrofs.unsigned ofs = no + item_off_prev)
                   by (unfold item_off_prev, list_item_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
                 assert (Hst_n : Mem.store Mptr m nb (no + item_off_prev) v_wr = Some m') by (rewrite <- Hofs_eq; exact Hst).
                 assert (Hloc_n : (nb = dwl_b wl /\ dwl_off wl <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + size_chunk Mptr <= dwl_off wl + list_hdr_size) \/
                                  (exists nd, In nd (dwl_xs wl) /\ nb = fst nd /\ snd nd <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + size_chunk Mptr <= snd nd + list_item_size)).
                 { destruct n_idx as [|n']; [simpl in En_eq; injection En_eq as <- <-; left; rewrite Hofs_eq, size_chunk_mptr; unfold list_off_sent, item_off_prev, list_hdr_size; split; [reflexivity | lia]|].
                   right; exists (nb, no); split; [rewrite <- En_eq; simpl; apply nth_In; unfold ring in Hn_lt; simpl in Hn_lt; lia | simpl; rewrite Hofs_eq, size_chunk_mptr; unfold item_off_prev, list_item_size; lia]. }
                 assert (Hph' : gamma_dlist_phase bs le m' w (DPInsert lid fid p_vars n_vars w_new_nxt w_new_prv true w_p_nxt w_num)).
                 { exists wl, wf, k; split; [exact Hfw | split; [exact Hff | split; [exact Hhi_lt | split; [exact Hk | split; [exact Hpvs | split; [exact Hnvs | split; [|split; [|split; [|split]]]]]]]]].
                   - destruct Hidx0 as [idx_nd [Hi Hli]]; exists idx_nd; split; [exact Hi | erewrite region_disj_load_store_other; [exact Hli | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]]].
                   - destruct Hnum0 as [n_i [Hln Hnu]]; exists n_i; split; [erewrite region_disj_load_store_other; [exact Hln | exact Hst_n | rewrite size_chunk_mptr; simpl; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | left; reflexivity | simpl; lia]] | exact Hnu].
                   - intro H; simpl; erewrite region_disj_load_store_other; [exact (Hwnxt H) | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply region_disj_sub; [exact (Hdj_wf_node n_idx 16 Hn_lt (or_intror eq_refl)) | unfold item_off_prev; lia | unfold item_off_prev; lia | unfold item_off_next; lia | unfold item_off_next, list_item_size; lia]].
                   - intro H; simpl; erewrite region_disj_load_store_other; [exact (Hwprv H) | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply region_disj_sub; [exact (Hdj_wf_node n_idx 16 Hn_lt (or_intror eq_refl)) | unfold item_off_prev; lia | unfold item_off_prev; lia | unfold item_off_prev; lia | unfold item_off_prev, list_item_size; lia]].
                   - intros i Hi'; destruct (Hring i Hi') as [H1 H2]; cbv zeta; split.
                     + erewrite region_disj_load_store_other; [exact H1 | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hn_lt | exact Hi' | right; reflexivity | left; reflexivity | right; unfold item_off_next, item_off_prev; lia]].
                     + destruct (Nat.eqb i n_idx) eqn:Ein.
                       * apply Nat.eqb_eq in Ein; subst i; change (ring_next_idx (length ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl)) k) with n_idx; rewrite Nat.eqb_refl; cbn [andb]; rewrite Hvwr in Hst_n; pose proof (store_load_same_mptr _ _ _ _ _ _ Hst_n) as Hsl; replace nb with (fst (nth n_idx ring sent)) in Hsl by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) in Hsl by (rewrite En_eq; reflexivity); exact Hsl.
                       * apply Nat.eqb_neq in Ein; cbv zeta in H2; try change (ring_next_idx (length ring) k) with n_idx in H2; try change (ring_next_idx (length ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl)) k) with n_idx in H2; try change (ring_next_idx (length ring) k) with n_idx; try change (ring_next_idx (length ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl)) k) with n_idx; try rewrite (proj2 (Nat.eqb_neq _ _) Ein) in H2; try rewrite (proj2 (Nat.eqb_neq _ _) Ein); try rewrite !andb_false_r in H2; try rewrite !andb_false_r; cbn [andb] in H2 |- *.
                         erewrite region_disj_load_store_other; [exact H2 | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hn_lt | exact Hi' | right; reflexivity | right; reflexivity | left; exact Ein]]. }
                 destruct (store_inside_wl_preserves_other bs le m dls w wl Mptr nb (Ptrofs.unsigned ofs) v_wr m'
                             (DPInsert lid fid p_vars n_vars w_new_nxt w_new_prv true w_p_nxt w_num) nil (dl_idx_vars dls) (dl_num_vars dls) (dl_num_alias dls)
                             Hst Hw_save Hinwl Hloc_n ltac:(simpl; congruence) ltac:(intros ? ? Hne; try rewrite Eph; simpl; congruence) Hph'
                             ltac:(intros ? ? ? [])
                             ltac:(intros x l0 H; split; [exact H | intros _; rewrite Hofs_eq, size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]])
                             ltac:(intros x l0 d H; split; [exact H | intros _; rewrite Hofs_eq, size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | left; reflexivity | simpl; lia]])
                             ltac:(intros x av H; split; [exact H | rewrite Hofs_eq, size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | left; reflexivity | simpl; lia]])) as [Hw_mid Hfrm_disj].
                 destruct (w_new_nxt && w_new_prv && w_p_nxt && w_num) eqn:Eall; injection Htr as <-; split; try (intros _; exact Hfrm_disj).
                 --- repeat rewrite andb_true_iff in Eall; destruct Eall as [[[-> ->] ->] ->].
                     eapply promote_dpinsert_world; destruct Hw_mid as [A [B [C [D [E [F [G [H [I0 [J [_ [K [_ [_ L]]]]]]]]]]]]]];
                     unfold gamma_dlist_world; simpl; split; [exact A | split; [exact B | split; [exact C | split; [exact D | split; [exact E |
                     split; [exact F | split; [exact G | split; [exact H | split; [exact I0 | split; [exact J | split; [intros ? ? ? [] | split; [exact K | split; [intros ? ? ? [] | split; [intros ? ? [] | exact L]]]]]]]]]]]]]].
                 --- exists w; exact Hw_mid.
           ++ (* DPRemove: p->next = n, n->prev = p, or item->next/prev = NULL *)
              destruct Hph as [wl [k [Hfw [Hk [Hivs [Hpvs [Hnvs [Hidx0 [Hnum0 [Hiclr Hring]]]]]]]]]].
              destruct (find_wl_in _ _ _ Hfw) as [Hinwl Hidwl]; destruct (Hwl wl Hinwl) as [Hgeom _].
              set (sent := (dwl_b wl, dwl_off wl + list_off_sent)) in *.
              set (ring := sent :: dwl_xs wl) in *.
              assert (Hnek_p : k <> ring_prev_idx (length ring) k).
              { intro Heq; unfold ring_prev_idx in Heq; cbv zeta in Hk; destruct Hk as [Hk1 Hk2];
                replace (k + length ring - 1)%nat with ((k - 1) + length ring)%nat in Heq by lia;
                rewrite nat_mod_add_1, Nat.mod_small in Heq by lia; lia. }
              assert (Hnek_n : k <> ring_next_idx (length ring) k).
              { intro Heq; unfold ring_next_idx in Heq; cbv zeta in Hk; destruct Hk as [Hk1 Hk2];
                destruct (Nat.eq_dec (k + 1) (length ring)) as [H1 | H2]; [rewrite H1, Nat.Div0.mod_same in Heq; lia | rewrite Nat.mod_small in Heq; lia]. }
              destruct (Z.eqb off 8 && z_in_list v p_vars) eqn:Ep8.
              ** apply andb_true_iff in Ep8; destruct Ep8 as [Eo8 Evp]; apply Z.eqb_eq in Eo8; apply z_in_list_true_iff in Evp; subst off.
                 destruct (ptr_var_const_offset rhs) as [[rv roff]|] eqn:Erhs; [|discriminate]; destruct roff; try discriminate.
                 destruct (z_in_list rv n_vars) eqn:Ervn; [|discriminate]; apply z_in_list_true_iff in Ervn.
                 destruct (Hpvs v Evp) as [_ Hptv]; destruct (Hnvs rv Ervn) as [_ Hptrv].
                 set (p_idx := ring_prev_idx (length ring) k) in *.
                 assert (Hp_lt : (p_idx < length ring)%nat) by (unfold p_idx; apply ring_prev_idx_lt; unfold ring; simpl; lia).
                 pose proof (valid_dlist_ring_item_valid _ _ _ _ _ _ (nth p_idx ring sent) Hgeom (@nth_In _ p_idx ring sent Hp_lt)) as Hregp.
                 destruct (nth p_idx ring sent) as [pb po] eqn:Ep_eq.
                 assert (Hptv' : Maps.PTree.get (pos_of_z v) le = Some (Vptr pb (Ptrofs.repr po)))
                   by (exact Hptv || (change (Vptr pb (Ptrofs.repr po)) with (Vptr (fst (pb, po)) (Ptrofs.repr (snd (pb, po)))); rewrite <- Ep_eq; exact Hptv)).
                 rewrite Hpt0 in Hptv'; injection Hptv' as Eb Eo; subst b o0; destruct Hregp as [H0p [Hlep [Hbmp _]]].
                 assert (Hofs_eq : Ptrofs.unsigned ofs = po + item_off_next)
                   by (unfold item_off_next, list_item_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
                 assert (Hvwr : v_wr = Vptr (fst (ring_next ring sent k)) (Ptrofs.repr (snd (ring_next ring sent k)))).
                 { pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs rv 0 _ _ v_wr Erhs Hptrv Hevr
                                 ltac:(match goal with |- Ptrofs.unsigned ?x + 0 <= u64_max => pose proof (Ptrofs.unsigned_range x); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia end)) as Hr.
                   rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hr; exact Hr. }
                 assert (Hst_p : Mem.store Mptr m pb (po + item_off_next) v_wr = Some m') by (rewrite <- Hofs_eq; exact Hst).
                 assert (Hloc_p : (pb = dwl_b wl /\ dwl_off wl <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + size_chunk Mptr <= dwl_off wl + list_hdr_size) \/
                                  (exists nd, In nd (dwl_xs wl) /\ pb = fst nd /\ snd nd <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + size_chunk Mptr <= snd nd + list_item_size)).
                 { destruct p_idx as [|p']; [simpl in Ep_eq; injection Ep_eq as <- <-; left; rewrite Hofs_eq, size_chunk_mptr; unfold list_off_sent, item_off_next, list_hdr_size; split; [reflexivity | lia]|].
                   right; exists (pb, po); split; [rewrite <- Ep_eq; simpl; apply nth_In; unfold ring in Hp_lt; simpl in Hp_lt; lia | simpl; rewrite Hofs_eq, size_chunk_mptr; unfold item_off_next, list_item_size; lia]. }
                 assert (Hph' : gamma_dlist_phase bs le m' w (DPRemove lid item_vars p_vars n_vars w_n_prv true idx_safe item_cleared w_num)).
                 { exists wl, k; split; [exact Hfw | split; [exact Hk | split; [exact Hivs | split; [exact Hpvs | split; [exact Hnvs | split; [|split; [|split]]]]]]].
                   - destruct Hidx0 as [idx_nd [Hi [Hne Hli]]]; exists idx_nd; split; [exact Hi | split; [exact Hne | erewrite region_disj_load_store_other; [exact Hli | exact Hst_p | rewrite size_chunk_mptr; replace pb with (fst (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hp_lt | left; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]]]].
                   - destruct Hnum0 as [n_i [Hln Hnu]]; exists n_i; split; [erewrite region_disj_load_store_other; [exact Hln | exact Hst_p | rewrite size_chunk_mptr; simpl; replace pb with (fst (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hp_lt | left; reflexivity | left; reflexivity | simpl; lia]] | exact Hnu].
                   - intro H; destruct (Hiclr H) as [H1 H2];
                     split; [erewrite region_disj_load_store_other; [exact H1 | exact Hst_p | rewrite size_chunk_mptr; replace pb with (fst (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hp_lt | exact (proj2 Hk) | left; reflexivity | left; reflexivity | left; exact Hnek_p]]
                            |erewrite region_disj_load_store_other; [exact H2 | exact Hst_p | rewrite size_chunk_mptr; replace pb with (fst (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hp_lt | exact (proj2 Hk) | left; reflexivity | right; reflexivity | left; exact Hnek_p]]].
                   - intros i Hi' Hnek; destruct (Hring i Hi' Hnek) as [H1 H2]; cbv zeta; split.
                     + destruct (Nat.eqb i p_idx) eqn:Eip.
                       * apply Nat.eqb_eq in Eip; subst i; change (ring_prev_idx (length ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl)) k) with p_idx; rewrite Nat.eqb_refl; cbn [andb]; rewrite Hvwr in Hst_p; pose proof (store_load_same_mptr _ _ _ _ _ _ Hst_p) as Hsl; replace pb with (fst (nth p_idx ring sent)) in Hsl by (rewrite Ep_eq; reflexivity); replace po with (snd (nth p_idx ring sent)) in Hsl by (rewrite Ep_eq; reflexivity); exact Hsl.
                       * apply Nat.eqb_neq in Eip; cbv zeta in H1; try change (ring_prev_idx (length ring) k) with p_idx in H1; try change (ring_prev_idx (length ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl)) k) with p_idx in H1; try change (ring_prev_idx (length ring) k) with p_idx; try change (ring_prev_idx (length ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl)) k) with p_idx; try rewrite (proj2 (Nat.eqb_neq _ _) Eip) in H1; try rewrite (proj2 (Nat.eqb_neq _ _) Eip); try rewrite !andb_false_r in H1; try rewrite !andb_false_r; cbn [andb] in H1 |- *.
                         erewrite region_disj_load_store_other; [exact H1 | exact Hst_p | rewrite size_chunk_mptr; replace pb with (fst (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hp_lt | exact Hi' | left; reflexivity | left; reflexivity | left; exact Eip]].
                     + erewrite region_disj_load_store_other; [exact H2 | exact Hst_p | rewrite size_chunk_mptr; replace pb with (fst (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hp_lt | exact Hi' | left; reflexivity | right; reflexivity | right; unfold item_off_next, item_off_prev; lia]]. }
                 destruct (store_inside_wl_preserves_other bs le m dls w wl Mptr pb (Ptrofs.unsigned ofs) v_wr m'
                             (DPRemove lid item_vars p_vars n_vars w_n_prv true idx_safe item_cleared w_num) nil (dl_idx_vars dls) (dl_num_vars dls) (dl_num_alias dls)
                             Hst Hw_save Hinwl Hloc_p ltac:(simpl; congruence) ltac:(intros ? ? Hne; try rewrite Eph; simpl; congruence) Hph'
                             ltac:(intros ? ? ? [])
                             ltac:(intros x l0 H; split; [exact H | intros _; rewrite Hofs_eq, size_chunk_mptr; replace pb with (fst (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hp_lt | left; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]])
                             ltac:(intros x l0 d H; split; [exact H | intros _; rewrite Hofs_eq, size_chunk_mptr; replace pb with (fst (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hp_lt | left; reflexivity | left; reflexivity | simpl; lia]])
                             ltac:(intros x av H; split; [exact H | rewrite Hofs_eq, size_chunk_mptr; replace pb with (fst (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); replace po with (snd (nth p_idx ring sent)) by (rewrite Ep_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hp_lt | left; reflexivity | left; reflexivity | simpl; lia]])) as [Hw_mid Hfrm_disj].
                 destruct (w_n_prv && idx_safe && w_num) eqn:Eall; injection Htr as <-; split; try (intros _; exact Hfrm_disj).
                 --- repeat rewrite andb_true_iff in Eall; destruct Eall as [[-> ->] ->].
                     eapply promote_dpremove_world; destruct Hw_mid as [A [B [C [D [E [F [G [H [I0 [_ [_ [_ [_ [_ L]]]]]]]]]]]]]];
                     unfold gamma_dlist_world; simpl; split; [exact A | split; [exact B | split; [exact C | split; [exact D | split; [exact E |
                     split; [exact F | split; [exact G | split; [exact H | split; [exact I0 | split; [intros ? [] | split; [intros ? ? ? [] | split; [intros ? ? [] | split; [intros ? ? ? [] | split; [intros ? ? [] | exact L]]]]]]]]]]]]]].
                 --- exists w; exact Hw_mid.
              ** destruct (Z.eqb off 16 && z_in_list v n_vars) eqn:En16.
                 --- apply andb_true_iff in En16; destruct En16 as [Eo16 Evn]; apply Z.eqb_eq in Eo16; apply z_in_list_true_iff in Evn; subst off.
                     destruct (ptr_var_const_offset rhs) as [[rv roff]|] eqn:Erhs; [|discriminate]; destruct roff; try discriminate.
                     destruct (z_in_list rv p_vars) eqn:Ervp; [|discriminate]; apply z_in_list_true_iff in Ervp.
                     destruct (Hnvs v Evn) as [_ Hptv]; destruct (Hpvs rv Ervp) as [_ Hptrv].
                     set (n_idx := ring_next_idx (length ring) k) in *.
                     assert (Hn_lt : (n_idx < length ring)%nat) by (unfold n_idx; apply ring_next_idx_lt; unfold ring; simpl; lia).
                     pose proof (valid_dlist_ring_item_valid _ _ _ _ _ _ (nth n_idx ring sent) Hgeom (@nth_In _ n_idx ring sent Hn_lt)) as Hregn.
                     destruct (nth n_idx ring sent) as [nb no] eqn:En_eq.
                     assert (Hptv' : Maps.PTree.get (pos_of_z v) le = Some (Vptr nb (Ptrofs.repr no)))
                       by (change (Vptr nb (Ptrofs.repr no)) with (Vptr (fst (nb, no)) (Ptrofs.repr (snd (nb, no)))); rewrite <- En_eq; exact Hptv).
                     rewrite Hpt0 in Hptv'; injection Hptv' as Eb Eo; subst b o0; destruct Hregn as [H0n [Hlen [Hbmn _]]].
                     assert (Hofs_eq : Ptrofs.unsigned ofs = no + item_off_prev)
                       by (unfold item_off_prev, list_item_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
                     assert (Hvwr : v_wr = Vptr (fst (ring_prev ring sent k)) (Ptrofs.repr (snd (ring_prev ring sent k)))).
                     { pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs rv 0 _ _ v_wr Erhs Hptrv Hevr
                                     ltac:(match goal with |- Ptrofs.unsigned ?x + 0 <= u64_max => pose proof (Ptrofs.unsigned_range x); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia end)) as Hr.
                       rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hr; exact Hr. }
                     assert (Hst_n : Mem.store Mptr m nb (no + item_off_prev) v_wr = Some m') by (rewrite <- Hofs_eq; exact Hst).
                     assert (Hloc_n : (nb = dwl_b wl /\ dwl_off wl <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + size_chunk Mptr <= dwl_off wl + list_hdr_size) \/
                                      (exists nd, In nd (dwl_xs wl) /\ nb = fst nd /\ snd nd <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + size_chunk Mptr <= snd nd + list_item_size)).
                     { destruct n_idx as [|n']; [simpl in En_eq; injection En_eq as <- <-; left; rewrite Hofs_eq, size_chunk_mptr; unfold list_off_sent, item_off_prev, list_hdr_size; split; [reflexivity | lia]|].
                       right; exists (nb, no); split; [rewrite <- En_eq; simpl; apply nth_In; unfold ring in Hn_lt; simpl in Hn_lt; lia | simpl; rewrite Hofs_eq, size_chunk_mptr; unfold item_off_prev, list_item_size; lia]. }
                     assert (Hph' : gamma_dlist_phase bs le m' w (DPRemove lid item_vars p_vars n_vars true w_p_nxt idx_safe item_cleared w_num)).
                     { exists wl, k; split; [exact Hfw | split; [exact Hk | split; [exact Hivs | split; [exact Hpvs | split; [exact Hnvs | split; [|split; [|split]]]]]]].
                       - destruct Hidx0 as [idx_nd [Hi [Hne Hli]]]; exists idx_nd; split; [exact Hi | split; [exact Hne | erewrite region_disj_load_store_other; [exact Hli | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]]]].
                       - destruct Hnum0 as [n_i [Hln Hnu]]; exists n_i; split; [erewrite region_disj_load_store_other; [exact Hln | exact Hst_n | rewrite size_chunk_mptr; simpl; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | left; reflexivity | simpl; lia]] | exact Hnu].
                       - intro H; destruct (Hiclr H) as [H1 H2];
                         split; [erewrite region_disj_load_store_other; [exact H1 | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hn_lt | exact (proj2 Hk) | right; reflexivity | left; reflexivity | left; exact Hnek_n]]
                                |erewrite region_disj_load_store_other; [exact H2 | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hn_lt | exact (proj2 Hk) | right; reflexivity | right; reflexivity | left; exact Hnek_n]]].
                       - intros i Hi' Hnek; destruct (Hring i Hi' Hnek) as [H1 H2]; cbv zeta; split.
                         + erewrite region_disj_load_store_other; [exact H1 | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hn_lt | exact Hi' | right; reflexivity | left; reflexivity | right; unfold item_off_next, item_off_prev; lia]].
                         + destruct (Nat.eqb i n_idx) eqn:Ein.
                           * apply Nat.eqb_eq in Ein; subst i; change (ring_next_idx (length ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl)) k) with n_idx; rewrite Nat.eqb_refl; cbn [andb]; rewrite Hvwr in Hst_n; pose proof (store_load_same_mptr _ _ _ _ _ _ Hst_n) as Hsl; replace nb with (fst (nth n_idx ring sent)) in Hsl by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) in Hsl by (rewrite En_eq; reflexivity); exact Hsl.
                           * apply Nat.eqb_neq in Ein; cbv zeta in H2; try change (ring_next_idx (length ring) k) with n_idx in H2; try change (ring_next_idx (length ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl)) k) with n_idx in H2; try change (ring_next_idx (length ring) k) with n_idx; try change (ring_next_idx (length ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl)) k) with n_idx; try rewrite (proj2 (Nat.eqb_neq _ _) Ein) in H2; try rewrite (proj2 (Nat.eqb_neq _ _) Ein); try rewrite !andb_false_r in H2; try rewrite !andb_false_r; cbn [andb] in H2 |- *.
                             erewrite region_disj_load_store_other; [exact H2 | exact Hst_n | rewrite size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact Hn_lt | exact Hi' | right; reflexivity | right; reflexivity | left; exact Ein]]. }
                     destruct (store_inside_wl_preserves_other bs le m dls w wl Mptr nb (Ptrofs.unsigned ofs) v_wr m'
                                 (DPRemove lid item_vars p_vars n_vars true w_p_nxt idx_safe item_cleared w_num) nil (dl_idx_vars dls) (dl_num_vars dls) (dl_num_alias dls)
                                 Hst Hw_save Hinwl Hloc_n ltac:(simpl; congruence) ltac:(intros ? ? Hne; try rewrite Eph; simpl; congruence) Hph'
                                 ltac:(intros ? ? ? [])
                                 ltac:(intros x l0 H; split; [exact H | intros _; rewrite Hofs_eq, size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | right; reflexivity | try rewrite size_chunk_mptr; lia]])
                                 ltac:(intros x l0 d H; split; [exact H | intros _; rewrite Hofs_eq, size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | left; reflexivity | simpl; lia]])
                                 ltac:(intros x av H; split; [exact H | rewrite Hofs_eq, size_chunk_mptr; replace nb with (fst (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); replace no with (snd (nth n_idx ring sent)) by (rewrite En_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact Hn_lt | right; reflexivity | left; reflexivity | simpl; lia]])) as [Hw_mid Hfrm_disj].
                     destruct (w_p_nxt && idx_safe && w_num) eqn:Eall; injection Htr as <-; split; try (intros _; exact Hfrm_disj).
                     +++ repeat rewrite andb_true_iff in Eall; destruct Eall as [[-> ->] ->].
                         eapply promote_dpremove_world; destruct Hw_mid as [A [B [C [D [E [F [G [H [I0 [_ [_ [_ [_ [_ L]]]]]]]]]]]]]];
                         unfold gamma_dlist_world; simpl; split; [exact A | split; [exact B | split; [exact C | split; [exact D | split; [exact E |
                         split; [exact F | split; [exact G | split; [exact H | split; [exact I0 | split; [intros ? [] | split; [intros ? ? ? [] | split; [intros ? ? [] | split; [intros ? ? ? [] | split; [intros ? ? [] | exact L]]]]]]]]]]]]]].
                     +++ exists w; exact Hw_mid.
                 --- (* item->next = NULL or item->prev = NULL *)
                     destruct ((Z.eqb off 8 || Z.eqb off 16) && z_in_list v item_vars && w_n_prv && w_p_nxt && idx_safe && expr_is_null_ptr rhs) eqn:Eclr; [|discriminate].
                     repeat rewrite andb_true_iff in Eclr; destruct Eclr as [[[[[Eo816 Evi] Hwnp] Hwpn] His] Hnul].
                     apply z_in_list_true_iff in Evi; injection Htr as <-.
                     destruct (Hivs v Evi) as [_ Hptv].
                     pose proof (valid_dlist_ring_item_valid _ _ _ _ _ _ (nth k ring sent) Hgeom (@nth_In _ k ring sent (proj2 Hk))) as Hregi.
                     destruct (nth k ring sent) as [ib io] eqn:Ei_eq.
                     assert (Hptv' : Maps.PTree.get (pos_of_z v) le = Some (Vptr ib (Ptrofs.repr io)))
                       by (exact Hptv || (change (Vptr pb (Ptrofs.repr po)) with (Vptr (fst (pb, po)) (Ptrofs.repr (snd (pb, po)))); rewrite <- Ep_eq; exact Hptv)).
                     rewrite Hpt0 in Hptv'; injection Hptv' as Eb Eo; subst b o0; destruct Hregi as [H0i [Hlei [Hbmi _]]].
                     assert (Ho_or : off = 8 \/ off = 16) by (rewrite orb_true_iff in Eo816; destruct Eo816 as [E|E]; apply Z.eqb_eq in E; [left | right]; exact E).
                     assert (Hofs_eq : Ptrofs.unsigned ofs = io + off)
                       by (unfold list_item_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
                     assert (Hst_i : Mem.store Mptr m ib (io + off) v_wr = Some m') by (rewrite <- Hofs_eq; exact Hst).
                     assert (Hloc_i : (ib = dwl_b wl /\ dwl_off wl <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + size_chunk Mptr <= dwl_off wl + list_hdr_size) \/
                                      (exists nd, In nd (dwl_xs wl) /\ ib = fst nd /\ snd nd <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + size_chunk Mptr <= snd nd + list_item_size)).
                     { destruct k as [|k']; [cbv zeta in Hk; lia|].
                       right; exists (ib, io); split; [rewrite <- Ei_eq; simpl; apply nth_In; cbv zeta in Hk; unfold ring in Hk; simpl in Hk; lia | simpl; rewrite Hofs_eq, size_chunk_mptr; unfold list_item_size; lia]. }
                     assert (Hph' : gamma_dlist_phase bs le m' w (DPRemove lid item_vars p_vars n_vars w_n_prv w_p_nxt idx_safe true w_num)).
                     { exists wl, k; split; [exact Hfw | split; [exact Hk | split; [rewrite <- Ei_eq in Hivs; exact Hivs | split; [exact Hpvs | split; [exact Hnvs | split; [|split; [|split; [discriminate|]]]]]]]].
                       - destruct Hidx0 as [idx_nd [Hi [Hne Hli]]]; exists idx_nd; split; [exact Hi | split; [rewrite <- Ei_eq in Hne; exact Hne | erewrite region_disj_load_store_other; [exact Hli | exact Hst_i | rewrite size_chunk_mptr; replace ib with (fst (nth k ring sent)) by (rewrite Ei_eq; reflexivity); replace io with (snd (nth k ring sent)) by (rewrite Ei_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact (proj2 Hk) | exact Ho_or | right; reflexivity | try rewrite size_chunk_mptr; lia]]]].
                       - destruct Hnum0 as [n_i [Hln Hnu]]; exists n_i; split; [erewrite region_disj_load_store_other; [exact Hln | exact Hst_i | rewrite size_chunk_mptr; simpl; replace ib with (fst (nth k ring sent)) by (rewrite Ei_eq; reflexivity); replace io with (snd (nth k ring sent)) by (rewrite Ei_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact (proj2 Hk) | exact Ho_or | left; reflexivity | simpl; lia]] | exact Hnu].
                       - intros i Hi' Hnek; destruct (Hring i Hi' Hnek) as [H1 H2];
                         split; [erewrite region_disj_load_store_other; [exact H1 | exact Hst_i | rewrite size_chunk_mptr; replace ib with (fst (nth k ring sent)) by (rewrite Ei_eq; reflexivity); replace io with (snd (nth k ring sent)) by (rewrite Ei_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact (proj2 Hk) | exact Hi' | exact Ho_or | left; reflexivity | left; exact Hnek]]
                                |erewrite region_disj_load_store_other; [exact H2 | exact Hst_i | rewrite size_chunk_mptr; replace ib with (fst (nth k ring sent)) by (rewrite Ei_eq; reflexivity); replace io with (snd (nth k ring sent)) by (rewrite Ei_eq; reflexivity); eapply ring_node_store_disj_other_node; [exact Hgeom | exact (proj2 Hk) | exact Hi' | exact Ho_or | right; reflexivity | left; exact Hnek]]]. }
                     destruct (store_inside_wl_preserves_other bs le m dls w wl Mptr ib (Ptrofs.unsigned ofs) v_wr m'
                                 (DPRemove lid item_vars p_vars n_vars w_n_prv w_p_nxt idx_safe true w_num) nil (dl_idx_vars dls) (dl_num_vars dls) (dl_num_alias dls)
                                 Hst Hw_save Hinwl Hloc_i ltac:(simpl; congruence) ltac:(intros ? ? Hne; try rewrite Eph; simpl; congruence) Hph'
                                 ltac:(intros ? ? ? [])
                                 ltac:(intros x l0 H; split; [exact H | intros _; rewrite Hofs_eq, size_chunk_mptr; replace ib with (fst (nth k ring sent)) by (rewrite Ei_eq; reflexivity); replace io with (snd (nth k ring sent)) by (rewrite Ei_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact (proj2 Hk) | exact Ho_or | right; reflexivity | try rewrite size_chunk_mptr; lia]])
                                 ltac:(intros x l0 d H; split; [exact H | intros _; rewrite Hofs_eq, size_chunk_mptr; replace ib with (fst (nth k ring sent)) by (rewrite Ei_eq; reflexivity); replace io with (snd (nth k ring sent)) by (rewrite Ei_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact (proj2 Hk) | exact Ho_or | left; reflexivity | simpl; lia]])
                                 ltac:(intros x av H; split; [exact H | rewrite Hofs_eq, size_chunk_mptr; replace ib with (fst (nth k ring sent)) by (rewrite Ei_eq; reflexivity); replace io with (snd (nth k ring sent)) by (rewrite Ei_eq; reflexivity); eapply ring_node_store_disj_hdr_field; [exact Hgeom | exact (proj2 Hk) | exact Ho_or | left; reflexivity | simpl; lia]])) as [Hw_mid Hfrm_disj].
                     split; [exists w; exact Hw_mid | intros _; exact Hfrm_disj].
Qed.
