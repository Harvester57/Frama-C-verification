From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import Values Memory AST.
From compcert.cfrontend Require Import Ctypes Clight Cop.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaArithAux CertifiedEvaFloat CertifiedEvaDomain
  CertifiedEvaExprSound CertifiedEvaMemSound CertifiedEvaRelState
  CertifiedEvaRelTransfer CertifiedEvaListPool CertifiedEvaListTransfer
  CertifiedEvaListSound.

Import ListNotations.
Open Scope Z_scope.


Lemma eq_ring_idx_unique : forall (ring : list node_addr) d i j,
  NoDup ring ->
  (i < length ring)%nat ->
  (j < length ring)%nat ->
  nth i ring d = nth j ring d ->
  i = j.
Proof.
  intros ring d i j Hnd Hi Hj Heq; pose proof (NoDup_nth ring d) as [Himp _]; exact (Himp Hnd i j Hi Hj Heq).
Qed.

Theorem dlist_transfer_load_sound : forall ge e0 le m bs dls dst ptr elem_ty b ofs vl,
  dst > 0 ->
  gamma_dlist_state bs le m dls ->
  Clight.eval_expr ge e0 le m (to_clight_expr ptr) (Vptr b ofs) ->
  Mem.load (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) = Some vl ->
  gamma_dlist_state bs (Maps.PTree.set (pos_of_z dst) vl le) m (dlist_transfer_load dls dst ptr elem_ty).
Proof.
  intros ge e0 le m bs dls dst ptr elem_ty b ofs vl Hdst [w Hw] Hevp Hld.
  pose proof (kill_dlist_var_world_sound bs le m dls w dst vl Hdst Hw) as Hk.
  destruct Hw as [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [Hnuma Hfrm]]]]]]]]]]]]]].
  destruct Hk as [_ [HwlK [_ [_ [HphK [HdlK [HdaK [HdrK [HdfK [HdnK [HadjK [HidxK [HnumK [HnumaK HfrmK]]]]]]]]]]]]]].
  assert (Hbase : gamma_dlist_world bs (Maps.PTree.set (pos_of_z dst) vl le) m (kill_dlist_var dst dls) w)
    by (unfold gamma_dlist_world; repeat (split; [assumption|]); exact HfrmK).
  exists w; unfold dlist_transfer_load.
  destruct (Z.leb dst 0) eqn:Edst; [apply Z.leb_le in Edst; lia|].
  destruct (ptr_var_const_offset ptr) as [[v off]|] eqn:Eptr; [|exact Hbase].
  destruct (ptr_var_const_offset_eval ge e0 le m ptr v off b ofs Eptr Hevp) as [o0 [Hpt0 Hofs]].
  destruct elem_ty as [|sz sg vol| | |et vol| | | |]; try exact Hbase.
  - (* D. Loading list->num_items (BTint BI32 BUnsigned false) *)
    destruct sz, sg, vol; try exact Hbase.
    unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
    split; [exact Hdisj | split; [exact HwlK | split; [exact Hwr | split; [exact Hwf | split; [exact HphK|]]]]].
    split; [exact HdlK | split; [exact HdaK | split; [exact HdrK | split; [exact HdfK | split; [exact HdnK |
    split; [exact HadjK | split; [exact HidxK | split; [|split; [|exact HfrmK]]]]]]]]].
    + intros x lid delta Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HnumK x lid delta Hold)].
      destruct (find_dle_at v off (dl_lists dls)) as [[ed0 foff]|] eqn:Ede; [|contradiction].
      destruct foff; try contradiction; destruct Hnew as [Heq | []]; injection Heq as <- <- <-.
      apply find_dle_at_some in Ede; destruct Ede as [Hine [Ev [Hrng E0]]]; subst v.
      destruct (Hdl ed0 Hine) as [_ [_ [wl [o1 [Hfw [Hpt1 [Ho1 _]]]]]]].
      rewrite Hpt0 in Hpt1; injection Hpt1 as Eb Eo; subst b o1.
      destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [[[H0 [Hle [Hbm _]]] _] Hlnks].
      assert (Hofs_eq : Ptrofs.unsigned ofs = dwl_off wl + list_off_num)
        by (unfold list_off_num, list_hdr_size in *; rewrite Hofs by lia; lia).
      simpl in Hld; rewrite Hofs_eq in Hld.
      assert (Hni_ex : exists n_i, vl = Vint n_i /\ Mem.load Mint32 m (dwl_b wl) (dwl_off wl + list_off_num) = Some (Vint n_i)).
      { destruct (dl_phase dls) eqn:Eph.
        - destruct (Hlnks ltac:(discriminate)) as [_ [[n_i [Hldn _]] _]]; rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | exact Hldn].
        - destruct (Hlnks ltac:(discriminate)) as [_ [[n_i [Hldn _]] _]]; rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | exact Hldn].
        - destruct (Z.eq_dec lid (dwl_id wl)) as [El | Hne].
          + destruct Hph as [wl0 [_ [_ [Hfw0 [_ [_ [_ [_ [_ [_ [[n_i [Hldn _]] _]]]]]]]]]]].
            destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
            assert (wl0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hinw0 | congruence | exact Hinw | reflexivity]); subst wl0.
            rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | exact Hldn].
          + destruct (Hlnks ltac:(simpl; congruence)) as [_ [[n_i [Hldn _]] _]]; rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | exact Hldn].
        - destruct (Z.eq_dec lid (dwl_id wl)) as [El | Hne].
          + destruct Hph as [wl0 [k [Hfw0 [_ [_ [_ [_ [_ [[n_i [Hldn _]] _]]]]]]]]].
            destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
            assert (wl0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hinw0 | congruence | exact Hinw | reflexivity]); subst wl0.
            rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | exact Hldn].
          + destruct (Hlnks ltac:(simpl; congruence)) as [_ [[n_i [Hldn _]] _]]; rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | exact Hldn]. }
      destruct Hni_ex as [n_i [-> Hldn]]; pose proof (Int.unsigned_range n_i).
      split; [exact Hdst | split; [lia | exists wl, n_i; split; [exact Hfw | split; [exact Hldn | split]]]].
      * change Int.modulus with 4294967296 in *; unfold u32_max; lia.
      * rewrite Maps.PTree.gss, Z.add_0_r, Int.repr_unsigned; reflexivity.
    + intros x av Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HnumaK x av Hold)].
      destruct (Z.eqb off 0) eqn:Eo0; [|contradiction]; apply Z.eqb_eq in Eo0; subst off.
      destruct (find_dla v (dl_aliases dls)) as [a0|] eqn:Eda; [|contradiction].
      destruct (negb (Z.eqb (dla_var a0) dst)) eqn:Hne; [|contradiction]; apply negb_true_iff, Z.eqb_neq in Hne.
      destruct Hnew as [Heq | []]; injection Heq as <- <-.
      apply find_dla_some in Eda; destruct Eda as [Hina Ev]; subst v.
      destruct (Hda a0 Hina) as [Ha0 [lid [wl [Hinl [Hfw [Hpt1 _]]]]]].
      rewrite Hpt0 in Hpt1; injection Hpt1 as Eb Eo; subst b o0.
      destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [[[H0 [Hle [Hbm _]]] _] Hlnks].
      assert (Hofs_eq : Ptrofs.unsigned ofs = dwl_off wl + list_off_num)
        by (unfold list_off_num, list_hdr_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
      simpl in Hld; rewrite Hofs_eq in Hld.
      assert (Hni_ex : exists n_i, vl = Vint n_i /\ Mem.load Mint32 m (dwl_b wl) (dwl_off wl + list_off_num) = Some (Vint n_i)).
      { destruct (dl_phase dls) eqn:Eph.
        - destruct (Hlnks ltac:(discriminate)) as [_ [[n_i [Hldn _]] _]]; rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | exact Hldn].
        - destruct (Hlnks ltac:(discriminate)) as [_ [[n_i [Hldn _]] _]]; rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | exact Hldn].
        - destruct (Z.eq_dec lid0 (dwl_id wl)) as [El | Hnel].
          + destruct Hph as [wl0 [_ [_ [Hfw0 [_ [_ [_ [_ [_ [_ [[n_i [Hldn _]] _]]]]]]]]]]].
            destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
            assert (wl0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hinw0 | congruence | exact Hinw | reflexivity]); subst wl0.
            rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | exact Hldn].
          + destruct (Hlnks ltac:(simpl; congruence)) as [_ [[n_i [Hldn _]] _]]; rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | exact Hldn].
        - destruct (Z.eq_dec lid0 (dwl_id wl)) as [El | Hnel].
          + destruct Hph as [wl0 [k [Hfw0 [_ [_ [_ [_ [_ [[n_i [Hldn _]] _]]]]]]]]].
            destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
            assert (wl0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hinw0 | congruence | exact Hinw | reflexivity]); subst wl0.
            rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | exact Hldn].
          + destruct (Hlnks ltac:(simpl; congruence)) as [_ [[n_i [Hldn _]] _]]; rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | exact Hldn]. }
      destruct Hni_ex as [n_i [-> Hldn]].
      split; [exact Hdst | split; [exact Ha0 | exists lid, wl, n_i; split; [exact Hfw | split; [|split; [exact Hldn | rewrite Maps.PTree.gss; reflexivity]]]]].
      rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt0.
  - (* A/B/C. Pointer load (BTpointer et false) *)
    destruct vol; [exact Hbase|].
    simpl in Hld.
    destruct (find_dle_at v off (dl_lists dls)) as [[ed0 foff]|] eqn:Ede.
    + apply find_dle_at_some in Ede; destruct Ede as [Hine [Ev [Hrng Efoff]]]; subst v foff.
      destruct (Hdl ed0 Hine) as [_ [_ [wl [o1 [Hfw [Hpt1 [Ho1 [_ [_ Hne]]]]]]]]].
      rewrite Hpt0 in Hpt1; injection Hpt1 as Eb Eo; subst b o1.
      destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [[Hhdr _] Hlnks].
      destruct Hhdr as [H0 [Hle [Hbm _]]].
      destruct (Z.eqb (off - dle_off ed0) 8) eqn:Ef8.
      * apply Z.eqb_eq in Ef8.
        assert (Hofs_eq : Ptrofs.unsigned ofs = dwl_off wl + list_off_idx)
          by (unfold list_off_idx, list_hdr_size in *; rewrite Hofs by lia; lia).
        rewrite Hofs_eq in Hld.
        assert (Hidx_ex : exists idx_nd,
                  In idx_nd ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) /\
                  Mem.load Mptr m (dwl_b wl) (dwl_off wl + list_off_idx) =
                    Some (Vptr (fst idx_nd) (Ptrofs.repr (snd idx_nd))) /\
                  vl = Vptr (fst idx_nd) (Ptrofs.repr (snd idx_nd))).
        { destruct (dl_phase dls) eqn:Eph.
          - destruct (Hlnks ltac:(discriminate)) as [[idx_nd [Hi Hli]] _]; rewrite Hli in Hld; injection Hld as <-; exists idx_nd; repeat split; assumption.
          - destruct (Hlnks ltac:(discriminate)) as [[idx_nd [Hi Hli]] _]; rewrite Hli in Hld; injection Hld as <-; exists idx_nd; repeat split; assumption.
          - destruct (Z.eq_dec lid (dwl_id wl)) as [El | Hnel].
            + destruct Hph as [wl0 [_ [_ [Hfw0 [_ [_ [_ [_ [_ [[idx_nd [Hi Hli]] _]]]]]]]]]].
              destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
              assert (wl0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hinw0 | congruence | exact Hinw | reflexivity]); subst wl0.
              rewrite Hli in Hld; injection Hld as <-; exists idx_nd; repeat split; assumption.
            + destruct (Hlnks ltac:(simpl; congruence)) as [[idx_nd [Hi Hli]] _]; rewrite Hli in Hld; injection Hld as <-; exists idx_nd; repeat split; assumption.
          - destruct (Z.eq_dec lid (dwl_id wl)) as [El | Hnel].
            + destruct Hph as [wl0 [k [Hfw0 [_ [_ [_ [_ [[idx_nd [Hi [_ Hli]]] _]]]]]]]].
              destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
              assert (wl0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hinw0 | congruence | exact Hinw | reflexivity]); subst wl0.
              rewrite Hli in Hld; injection Hld as <-; exists idx_nd; repeat split; assumption.
            + destruct (Hlnks ltac:(simpl; congruence)) as [[idx_nd [Hi Hli]] _]; rewrite Hli in Hld; injection Hld as <-; exists idx_nd; repeat split; assumption. }
        destruct Hidx_ex as [idx_nd [Hini [Hli ->]]].
        unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
        split; [exact Hdisj | split; [exact HwlK | split; [exact Hwr | split; [exact Hwf | split; [exact HphK|]]]]].
        split; [exact HdlK | split; [exact HdaK | split; [exact HdrK | split; [exact HdfK | split; [|
        split; [exact HadjK | split; [|split; [exact HnumK | split; [exact HnumaK | exact HfrmK]]]]]]]]].
        -- intros nv [<- | Hold]; [|exact (HdnK nv Hold)].
           cbn [dnv_var dnv_lids dnv_non_sent dnv_alias_var]; split; [exact Hdst|]; exists (dle_id ed0), wl, idx_nd; rewrite Maps.PTree.gss;
           split; [left; reflexivity | split; [exact Hfw | split; [exact Hini | split; [reflexivity | lia]]]].
        -- intros x lid [Heq | Hold]; [|exact (HidxK x lid Hold)].
           injection Heq as <- <-; split; [exact Hdst|]; exists wl, idx_nd; rewrite Maps.PTree.gss; repeat split; assumption.
      * destruct ((Z.eqb (off - dle_off ed0) 24 || Z.eqb (off - dle_off ed0) 32) &&
                  match dl_phase dls with DPNone => true | _ => false end) eqn:E24; [|exact Hbase].
        apply andb_true_iff in E24; destruct E24 as [E2432 Eph0].
        destruct (dl_phase dls) eqn:Eph; try discriminate.
        destruct (Hlnks ltac:(discriminate)) as [_ [_ Hring]].
        specialize (Hring 0%nat ltac:(simpl; lia)); destruct Hring as [Hsnxt Hsprv]; cbn [nth fst snd] in Hsnxt, Hsprv.
        unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
        split; [exact Hdisj | split; [exact HwlK | split; [exact Hwr | split; [exact Hwf | split; [exact HphK|]]]]].
        split; [exact HdlK | split; [exact HdaK | split; [exact HdrK | split; [exact HdfK | split; [|
        split; [exact HadjK | split; [exact HidxK | split; [exact HnumK | split; [exact HnumaK | exact HfrmK]]]]]]]]].
        intros nv [<- | Hold]; [|exact (HdnK nv Hold)].
        cbn [dnv_var dnv_lids dnv_non_sent dnv_alias_var]; split; [exact Hdst|].
        destruct (Z.eqb (off - dle_off ed0) 24) eqn:Ef24.
        -- apply Z.eqb_eq in Ef24.
           assert (Hofs_eq : Ptrofs.unsigned ofs = dwl_off wl + list_off_sent + item_off_next)
             by (unfold list_off_sent, item_off_next, list_hdr_size in *; rewrite Hofs by lia; lia).
           rewrite Hofs_eq in Hld.
           destruct (dle_nonempty ed0) eqn:Ene.
           ++ destruct (valid_dlist_nonempty_sent_next bs m (dwl_b wl) (dwl_off wl) (dwl_xs wl) (dwl_hi wl)
                         (conj (proj1 (Hwl wl Hinw)) (proj2 (Hwl wl Hinw) ltac:(discriminate))) (Hne eq_refl)) as [nd [Hinxs Hldnd]].
              rewrite Hldnd in Hld; injection Hld as <-.
              exists (dle_id ed0), wl, nd; rewrite Maps.PTree.gss;
              split; [left; reflexivity | split; [exact Hfw | split; [exact Hinxs | split; [reflexivity | lia]]]].
           ++ rewrite Hsnxt in Hld; injection Hld as <-.
              exists (dle_id ed0), wl, (ring_next ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) 0%nat).
              rewrite Maps.PTree.gss; split; [left; reflexivity | split; [exact Hfw | split; [unfold ring_next; apply nth_In; apply ring_next_idx_lt; simpl; lia | split; [reflexivity | lia]]]].
        -- simpl in E2432; apply Z.eqb_eq in E2432.
           assert (Hofs_eq : Ptrofs.unsigned ofs = dwl_off wl + list_off_sent + item_off_prev)
             by (unfold list_off_sent, item_off_prev, list_hdr_size in *; rewrite Hofs by lia; lia).
           rewrite Hofs_eq in Hld; rewrite Hsprv in Hld; injection Hld as <-.
           exists (dle_id ed0), wl, (ring_prev ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) 0%nat).
           rewrite Maps.PTree.gss; split; [left; reflexivity | split; [exact Hfw | split; [unfold ring_prev; apply nth_In; apply ring_prev_idx_lt; simpl; lia | split; [reflexivity | lia]]]].
    + destruct (find_dla v (dl_aliases dls)) as [a0|] eqn:Eda.
      * apply find_dla_some in Eda; destruct Eda as [Hina Ev]; subst v.
        destruct (Hda a0 Hina) as [Ha0 [lid [wl [Hinl [Hfw [Hpt1 Hne]]]]]].
        rewrite Hpt0 in Hpt1; injection Hpt1 as Eb Eo; subst b o0.
        destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [[Hhdr _] Hlnks].
        destruct Hhdr as [H0 [Hle [Hbm _]]].
        destruct (Z.eqb off 8 && match dl_phase dls with DPNone => true | _ => false end) eqn:Ef8.
        -- apply andb_true_iff in Ef8; destruct Ef8 as [Eo8 Eph0]; apply Z.eqb_eq in Eo8; subst off.
           destruct (dl_phase dls) eqn:Eph; try discriminate.
           destruct (Hlnks ltac:(discriminate)) as [[idx_nd [Hini Hli]] _].
           assert (Hofs_eq : Ptrofs.unsigned ofs = dwl_off wl + list_off_idx)
             by (unfold list_off_idx, list_hdr_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
           rewrite Hofs_eq, Hli in Hld; injection Hld as <-.
           unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
           split; [exact Hdisj | split; [exact HwlK | split; [exact Hwr | split; [exact Hwf | split; [exact HphK|]]]]].
           split; [exact HdlK | split; [exact HdaK | split; [exact HdrK | split; [exact HdfK | split; [|
           split; [exact HadjK | split; [exact HidxK | split; [exact HnumK | split; [exact HnumaK | exact HfrmK]]]]]]]]].
           intros nv [<- | Hold]; [|exact (HdnK nv Hold)].
           cbn [dnv_var dnv_lids dnv_non_sent dnv_alias_var]; split; [exact Hdst|]; exists lid, wl, idx_nd; rewrite Maps.PTree.gss;
           split; [exact Hinl | split; [exact Hfw | split; [exact Hini | split; [reflexivity|]]]].
           destruct (Z.eqb (dla_var a0) dst) eqn:Ed; [lia|]; apply Z.eqb_neq in Ed; intros _;
           rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt0.
        -- destruct ((Z.eqb off 24 || Z.eqb off 32) && match dl_phase dls with DPNone => true | _ => false end) eqn:E24; [|exact Hbase].
           apply andb_true_iff in E24; destruct E24 as [E2432 Eph0].
           destruct (dl_phase dls) eqn:Eph; try discriminate.
           destruct (Hlnks ltac:(discriminate)) as [_ [_ Hring]].
           specialize (Hring 0%nat ltac:(simpl; lia)); destruct Hring as [Hsnxt Hsprv]; cbn [nth fst snd] in Hsnxt, Hsprv.
           unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
           split; [exact Hdisj | split; [exact HwlK | split; [exact Hwr | split; [exact Hwf | split; [exact HphK|]]]]].
           split; [exact HdlK | split; [exact HdaK | split; [exact HdrK | split; [exact HdfK | split; [|
           split; [exact HadjK | split; [exact HidxK | split; [exact HnumK | split; [exact HnumaK | exact HfrmK]]]]]]]]].
           intros nv [<- | Hold]; [|exact (HdnK nv Hold)].
           cbn [dnv_var dnv_lids dnv_non_sent dnv_alias_var]; split; [exact Hdst|].
           destruct (Z.eqb off 24) eqn:Ef24.
           ++ apply Z.eqb_eq in Ef24; subst off.
              assert (Hofs_eq : Ptrofs.unsigned ofs = dwl_off wl + list_off_sent + item_off_next)
                by (unfold list_off_sent, item_off_next, list_hdr_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
              rewrite Hofs_eq in Hld.
              destruct (dla_nonempty a0) eqn:Ene.
              ** destruct (valid_dlist_nonempty_sent_next bs m (dwl_b wl) (dwl_off wl) (dwl_xs wl) (dwl_hi wl)
                            (conj (proj1 (Hwl wl Hinw)) (proj2 (Hwl wl Hinw) ltac:(discriminate))) (Hne eq_refl)) as [nd [Hinxs Hldnd]].
                 rewrite Hldnd in Hld; injection Hld as <-.
                 exists lid, wl, nd; rewrite Maps.PTree.gss; split; [exact Hinl | split; [exact Hfw | split; [exact Hinxs | split; [reflexivity|]]]].
                 destruct (Z.eqb (dla_var a0) dst) eqn:Ed; [lia|]; apply Z.eqb_neq in Ed; intros _;
                 rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt0.
              ** rewrite Hsnxt in Hld; injection Hld as <-.
                 exists lid, wl, (ring_next ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) 0%nat).
                 rewrite Maps.PTree.gss; split; [exact Hinl | split; [exact Hfw | split; [unfold ring_next; apply nth_In; apply ring_next_idx_lt; simpl; lia | split; [reflexivity|]]]].
                 destruct (Z.eqb (dla_var a0) dst) eqn:Ed; [lia|]; apply Z.eqb_neq in Ed; intros _;
                 rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt0.
           ++ simpl in E2432; apply Z.eqb_eq in E2432; subst off.
              assert (Hofs_eq : Ptrofs.unsigned ofs = dwl_off wl + list_off_sent + item_off_prev)
                by (unfold list_off_sent, item_off_prev, list_hdr_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
              rewrite Hofs_eq, Hsprv in Hld; injection Hld as <-.
              exists lid, wl, (ring_prev ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) 0%nat).
              rewrite Maps.PTree.gss; split; [exact Hinl | split; [exact Hfw | split; [unfold ring_prev; apply nth_In; apply ring_prev_idx_lt; simpl; lia | split; [reflexivity|]]]].
              destruct (Z.eqb (dla_var a0) dst) eqn:Ed; [lia|]; apply Z.eqb_neq in Ed; intros _;
              rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt0.
      * destruct (dl_phase dls) eqn:Eph; try exact Hbase.
        -- (* DPNone: steady-state node->next / node->prev *)
           destruct (find_dnv v (dl_nodes dls)) as [n0|] eqn:Edn; [|exact Hbase].
           apply find_dnv_some in Edn; destruct Edn as [Hinn Ev]; subst v.
           destruct (Z.eqb off 8 || Z.eqb off 16) eqn:Eo816; [|exact Hbase].
           destruct (Hdn n0 Hinn) as [Hv0 [lid [wl [nd [Hinl [Hfw [Hinr [Hpt1 Hpt2]]]]]]]].
           rewrite Hpt0 in Hpt1; injection Hpt1 as Eb Eo; subst b o0.
           destruct (find_wl_in _ _ _ Hfw) as [Hinw Hidw].
           destruct (Hwl wl Hinw) as [Hgeom Hlnks].
           assert (Hin_ring : In nd ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl))
             by (destruct (dnv_non_sent n0); [right; exact Hinr | exact Hinr]).
           pose proof (valid_dlist_ring_item_valid _ _ _ _ _ _ nd Hgeom Hin_ring) as Hreg.
           destruct nd as [nb no]; cbn [fst snd] in Hpt0, Hofs, Hld, Hreg; destruct Hreg as [H0 [Hle [Hbm _]]].
           set (sent := (dwl_b wl, dwl_off wl + list_off_sent)) in *.
           set (ring := sent :: dwl_xs wl) in *.
           apply (In_nth _ _ sent) in Hin_ring; destruct Hin_ring as [k [Hk Hndk]].
           destruct (Hlnks ltac:(discriminate)) as [_ [_ Hring]].
           destruct (Hring k Hk) as [Hknxt Hkprv]; fold sent ring in Hknxt, Hkprv.
           rewrite Hndk in Hknxt, Hkprv; simpl in Hknxt, Hkprv.
           unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
           split; [exact Hdisj | split; [exact HwlK | split; [exact Hwr | split; [exact Hwf | split; [exact HphK|]]]]].
           split; [exact HdlK | split; [exact HdaK | split; [exact HdrK | split; [exact HdfK | split; [|
           split; [|split; [exact HidxK | split; [exact HnumK | split; [exact HnumaK | exact HfrmK]]]]]]]]].
           ++ intros nv [<- | Hold]; [|exact (HdnK nv Hold)].
              cbn [dnv_var dnv_lids dnv_non_sent dnv_alias_var]; split; [exact Hdst|].
              destruct (Z.eqb off 8) eqn:Eo8.
              ** apply Z.eqb_eq in Eo8; subst off.
                 assert (Hofs_eq : Ptrofs.unsigned ofs = no + item_off_next)
                   by (unfold item_off_next, list_item_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
                 rewrite Hofs_eq, Hknxt in Hld; injection Hld as <-.
                 exists lid, wl, (ring_next ring sent k); rewrite Maps.PTree.gss;
                 split; [exact Hinl | split; [exact Hfw | split; [unfold ring_next; apply nth_In; apply ring_next_idx_lt; simpl; lia | split; [reflexivity|]]]].
                 destruct (Z.eqb (dnv_alias_var n0) dst) eqn:Ed; [lia|]; apply Z.eqb_neq in Ed; intro Hav;
                 rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact (Hpt2 Hav).
              ** simpl in Eo816; apply Z.eqb_eq in Eo816; subst off.
                 assert (Hofs_eq : Ptrofs.unsigned ofs = no + item_off_prev)
                   by (unfold item_off_prev, list_item_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
                 rewrite Hofs_eq, Hkprv in Hld; injection Hld as <-.
                 exists lid, wl, (ring_prev ring sent k); rewrite Maps.PTree.gss;
                 split; [exact Hinl | split; [exact Hfw | split; [unfold ring_prev; apply nth_In; apply ring_prev_idx_lt; simpl; lia | split; [reflexivity|]]]].
                 destruct (Z.eqb (dnv_alias_var n0) dst) eqn:Ed; [lia|]; apply Z.eqb_neq in Ed; intro Hav;
                 rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact (Hpt2 Hav).
           ++ intros lid0 pv nv Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HadjK lid0 pv nv Hold)].
              destruct (dnv_lids n0) as [|l0 [|? ?]]; try contradiction.
              destruct (negb (Z.eqb (dnv_var n0) dst)) eqn:Hne; [|contradiction]; apply negb_true_iff, Z.eqb_neq in Hne.
              destruct Hinl as [<- | []].
              destruct (Z.eqb off 8) eqn:Eo8.
              ** apply Z.eqb_eq in Eo8; subst off; destruct Hnew as [Heq | []]; injection Heq as <- <- <-.
                 assert (Hofs_eq : Ptrofs.unsigned ofs = no + item_off_next)
                   by (unfold item_off_next, list_item_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
                 rewrite Hofs_eq, Hknxt in Hld; injection Hld as <-.
                 split; [exact Hv0 | split; [exact Hdst | exists wl, k; split; [exact Hfw | split; [exact Hk|]]]].
                 cbv zeta; rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia);
                 fold sent ring; rewrite Hndk; split; [exact Hpt0 | reflexivity].
              ** simpl in Eo816; apply Z.eqb_eq in Eo816; subst off; destruct Hnew as [Heq | []]; injection Heq as <- <- <-.
                 assert (Hofs_eq : Ptrofs.unsigned ofs = no + item_off_prev)
                   by (unfold item_off_prev, list_item_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
                 rewrite Hofs_eq, Hkprv in Hld; injection Hld as <-.
                 split; [exact Hdst | split; [exact Hv0 | exists wl, (ring_prev_idx (length ring) k); split; [exact Hfw | split; [apply ring_prev_idx_lt; simpl; lia|]]]].
                 cbv zeta; rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia);
                 fold sent ring; unfold ring_next; split; [reflexivity|];
                 rewrite Hpt0; f_equal; f_equal; [change nb with (fst (nb, no)) | f_equal; change no with (snd (nb, no))];
                 f_equal; rewrite <- Hndk; f_equal; symmetry; apply ring_next_prev_id; exact Hk.
        -- (* DPInsert phase loads *)
           unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
           destruct Hph as [wl [wf [k [Hfw [Hff [Hhi [Hk [Hpvs [Hnvs [Hi0 [Hnum0 [Hwnxt [Hwprv Hring]]]]]]]]]]]]].
           destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [Hgeom _].
           set (sent := (dwl_b wl, dwl_off wl + list_off_sent)) in *.
           set (ring := sent :: dwl_xs wl) in *.
           split; [exact Hdisj | split; [unfold kill_dlist_var in HwlK; rewrite Eph in HwlK; exact HwlK | split; [exact Hwr | split; [exact Hwf | split]]]].
           ++ exists wl, wf, k; split; [exact Hfw | split; [exact Hff | split; [exact Hhi | split; [exact Hk | split; [|split; [|split; [exact Hi0 | split; [exact Hnum0 | split; [exact Hwnxt | split; [exact Hwprv | exact Hring]]]]]]]]]].
              ** intros x Hx.
                 destruct (Z.eqb off 16 && negb w_n_prv && z_in_list v n_vars) eqn:Ec.
                 --- repeat rewrite andb_true_iff in Ec; destruct Ec as [[Eo16 Hnp] Evn].
                     apply Z.eqb_eq in Eo16; apply negb_true_iff in Hnp; apply z_in_list_true_iff in Evn; subst off w_n_prv.
                     destruct Hx as [<- | Hx].
                     +++ destruct (Hnvs v Evn) as [_ Hptv].
                         assert (Hn_in : In (ring_next ring sent k) ring) by (unfold ring_next; apply nth_In; apply ring_next_idx_lt; simpl; lia).
                         pose proof (valid_dlist_ring_item_valid _ _ _ _ _ _ (ring_next ring sent k) Hgeom Hn_in) as Hreg.
                         destruct (ring_next ring sent k) as [nb no] eqn:En_eq.
                         cbn [fst snd] in Hptv; rewrite Hpt0 in Hptv; injection Hptv as Eb Eo; subst b o0; destruct Hreg as [H0 [Hle [Hbm _]]].
                         assert (Hofs_eq : Ptrofs.unsigned ofs = no + item_off_prev)
                           by (unfold item_off_prev, list_item_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
                         destruct (Hring (ring_next_idx (length ring) k) (ring_next_idx_lt (length ring) k ltac:(unfold ring; simpl; lia))) as [_ Hnprv].
                         cbv zeta in Hnprv; cbn [andb] in Hnprv; fold sent ring in Hnprv.
                         change (nth (ring_next_idx (length ring) k) ring sent) with (ring_next ring sent k) in Hnprv.
                         rewrite En_eq in Hnprv; cbn [fst snd] in Hnprv.
                         unfold ring_prev in Hnprv; rewrite ring_prev_next_id in Hnprv by exact Hk.
                         rewrite Hofs_eq, Hnprv in Hld; injection Hld as <-.
                         split; [exact Hdst | rewrite Maps.PTree.gss; reflexivity].
                     +++ apply filter_In in Hx; destruct Hx as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
                         destruct (Hpvs x Hinx) as [Hx0 Hptx]; split; [exact Hx0 | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hptx].
                 --- apply filter_In in Hx; destruct Hx as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
                     destruct (Hpvs x Hinx) as [Hx0 Hptx]; split; [exact Hx0 | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hptx].
              ** intros x Hx.
                 destruct (match find_dfe_at v off (dl_frees dls) with Some (f, 8) => Z.eqb (dfe_id f) fid && w_new_nxt | _ => false end) eqn:Ec.
                 --- destruct (find_dfe_at v off (dl_frees dls)) as [[f0 foff]|] eqn:Edf; [|discriminate].
                     destruct foff as [|p|p]; try discriminate; destruct p; try discriminate; destruct p; try discriminate; destruct p; try discriminate; destruct p; try discriminate.
                     apply andb_true_iff in Ec; destruct Ec as [Efid Hwn]; apply Z.eqb_eq in Efid; subst w_new_nxt.
                     destruct Hx as [<- | Hx].
                     +++ apply find_dfe_at_some in Edf; destruct Edf as [Hinf [Ev [_ E8]]]; subst v.
                         destruct (Hdf f0 Hinf) as [_ [_ [wf0 [o1 [Hff0 [Hpt1 Ho1]]]]]].
                         rewrite Hpt0 in Hpt1; injection Hpt1 as Eb Eo; subst b o1.
                         destruct (find_wr_in _ _ _ Hff) as [Hinfw Hidw]; destruct (find_wr_in _ _ _ Hff0) as [Hinfw0 Hidw0].
                         assert (wf0 = wf) by (eapply (find_wr_unique _ fid); [exact (proj1 (proj2 (proj2 Hdisj))) | exact Hinfw0 | congruence | exact Hinfw | exact Hidw]); subst wf0.
                         destruct (Hwf wf Hinfw) as [H0 [Hle [Hbm _]]].
                         assert (Hofs_eq : Ptrofs.unsigned ofs = dwr_off wf + item_off_next)
                           by (unfold item_off_next, list_item_size in *; rewrite Hofs by lia; lia).
                         specialize (Hwnxt eq_refl); simpl in Hwnxt.
                         rewrite Hofs_eq, Hwnxt in Hld; injection Hld as <-.
                         split; [exact Hdst | rewrite Maps.PTree.gss; reflexivity].
                     +++ apply filter_In in Hx; destruct Hx as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
                         destruct (Hnvs x Hinx) as [Hx0 Hptx]; split; [exact Hx0 | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hptx].
                 --- apply filter_In in Hx; destruct Hx as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
                     destruct (Hnvs x Hinx) as [Hx0 Hptx]; split; [exact Hx0 | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hptx].
           ++ split; [exact HdlK | split; [exact HdaK | split; [exact HdrK | split; [exact HdfK | split; [exact HdnK |
              split; [exact HadjK | split; [exact HidxK | split; [exact HnumK | split; [exact HnumaK | exact HfrmK]]]]]]]]].
        -- (* DPRemove phase loads *)
           unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
           destruct Hph as [wl [k [Hfw [Hk [Hivs [Hpvs [Hnvs [Hi0 [Hnum0 [Hiclr Hring]]]]]]]]]].
           destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [Hgeom _].
           set (sent := (dwl_b wl, dwl_off wl + list_off_sent)) in *.
           set (ring := sent :: dwl_xs wl) in *.
           split; [exact Hdisj | split; [unfold kill_dlist_var in HwlK; rewrite Eph in HwlK; exact HwlK | split; [exact Hwr | split; [exact Hwf | split]]]].
           ++ exists wl, k; split; [exact Hfw | split; [exact Hk | split; [|split; [|split; [|split; [exact Hi0 | split; [exact Hnum0 | split; [exact Hiclr | exact Hring]]]]]]]].
              ** intros x Hx; apply filter_In in Hx; destruct Hx as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
                 destruct (Hivs x Hinx) as [Hx0 Hptx]; split; [exact Hx0 | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hptx].
              ** intros x Hx.
                 destruct (Z.eqb off 16 && negb item_cleared && z_in_list v item_vars) eqn:Ec.
                 --- repeat rewrite andb_true_iff in Ec; destruct Ec as [[Eo16 Hic] Evi].
                     apply Z.eqb_eq in Eo16; apply negb_true_iff in Hic; apply z_in_list_true_iff in Evi; subst off item_cleared.
                     destruct Hx as [<- | Hx].
                     +++ destruct (Hivs v Evi) as [_ Hptv].
                         pose proof (valid_dlist_ring_item_valid _ _ _ _ _ _ (nth k ring sent) Hgeom (@nth_In _ k ring sent (proj2 Hk))) as Hreg.
                         destruct (nth k ring sent) as [ib io] eqn:Eit.
                         cbn [fst snd] in Hptv; rewrite Hpt0 in Hptv; injection Hptv as Eb Eo; subst b o0; destruct Hreg as [H0 [Hle [Hbm _]]].
                         assert (Hofs_eq : Ptrofs.unsigned ofs = io + item_off_prev)
                           by (unfold item_off_prev, list_item_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
                         destruct (Hiclr eq_refl) as [_ Hiprv]; cbn [fst snd] in Hiprv.
                         rewrite Hofs_eq, Hiprv in Hld; injection Hld as <-.
                         split; [exact Hdst | rewrite Maps.PTree.gss; reflexivity].
                     +++ apply filter_In in Hx; destruct Hx as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
                         destruct (Hpvs x Hinx) as [Hx0 Hptx]; split; [exact Hx0 | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hptx].
                 --- apply filter_In in Hx; destruct Hx as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
                     destruct (Hpvs x Hinx) as [Hx0 Hptx]; split; [exact Hx0 | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hptx].
              ** intros x Hx.
                 destruct (Z.eqb off 8 && negb item_cleared && z_in_list v item_vars) eqn:Ec.
                 --- repeat rewrite andb_true_iff in Ec; destruct Ec as [[Eo8 Hic] Evi].
                     apply Z.eqb_eq in Eo8; apply negb_true_iff in Hic; apply z_in_list_true_iff in Evi; subst off item_cleared.
                     destruct Hx as [<- | Hx].
                     +++ destruct (Hivs v Evi) as [_ Hptv].
                         pose proof (valid_dlist_ring_item_valid _ _ _ _ _ _ (nth k ring sent) Hgeom (@nth_In _ k ring sent (proj2 Hk))) as Hreg.
                         destruct (nth k ring sent) as [ib io] eqn:Eit.
                         cbn [fst snd] in Hptv; rewrite Hpt0 in Hptv; injection Hptv as Eb Eo; subst b o0; destruct Hreg as [H0 [Hle [Hbm _]]].
                         assert (Hofs_eq : Ptrofs.unsigned ofs = io + item_off_next)
                           by (unfold item_off_next, list_item_size in *; rewrite ptrofs_unsigned_repr_u64 in Hofs by lia; rewrite Hofs by lia; lia).
                         destruct (Hiclr eq_refl) as [Hinxt _]; cbn [fst snd] in Hinxt.
                         rewrite Hofs_eq, Hinxt in Hld; injection Hld as <-.
                         split; [exact Hdst | rewrite Maps.PTree.gss; reflexivity].
                     +++ apply filter_In in Hx; destruct Hx as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
                         destruct (Hnvs x Hinx) as [Hx0 Hptx]; split; [exact Hx0 | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hptx].
                 --- apply filter_In in Hx; destruct Hx as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
                     destruct (Hnvs x Hinx) as [Hx0 Hptx]; split; [exact Hx0 | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hptx].
           ++ split; [exact HdlK | split; [exact HdaK | split; [exact HdrK | split; [exact HdfK | split; [exact HdnK |
              split; [exact HadjK | split; [exact HidxK | split; [exact HnumK | split; [exact HnumaK | exact HfrmK]]]]]]]]].
Qed.

Lemma ptr_var_const_offset_typeof : forall e v d,
  ptr_var_const_offset e = Some (v, d) ->
  exists et, clight_typeof e = BTpointer et false.
Proof.
  intros e v d H; destruct e; simpl in H; try discriminate.
  - destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate; eexists; reflexivity.
  - destruct op; try discriminate; destruct e2; try discriminate;
    destruct ty0 as [|sz sg vol0| | | | | | |]; try discriminate; destruct sz, sg, vol0; try discriminate;
    destruct ty as [| | | |et vol2| | | |]; try discriminate; destruct vol2; try discriminate; eexists; reflexivity.
  - destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate; eexists; reflexivity.
Qed.

Theorem dlist_transfer_branch_cmp_sound : forall ge e0 le m bs dls op e1 e2 v1 v2 vr take_true,
  gamma_dlist_state bs le m dls ->
  Clight.eval_expr ge e0 le m (to_clight_expr e1) v1 ->
  Clight.eval_expr ge e0 le m (to_clight_expr e2) v2 ->
  Cop.sem_binary_operation ge (to_clight_binop op) v1 (to_ctype (clight_typeof e1))
    v2 (to_ctype (clight_typeof e2)) m = Some vr ->
  Cop.bool_val vr (to_ctype (BTint BI32 BSigned false)) m = Some take_true ->
  gamma_dlist_state bs le m (dlist_transfer_branch_cmp dls op e1 e2 take_true).
Proof.
  intros ge e0 le m bs dls op e1 e2 v1 v2 vr take_true [w Hw] Hev1 Hev2 Hsem Hbv.
  destruct Hw as [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [Hnuma Hfrm]]]]]]]]]]]]]].
  assert (Hbase_ph : gamma_dlist_phase bs le m w
    (match dl_phase dls, if take_true then op else negate_cmp_op op with
     | DPRemove lid ivs pvs nvs wnprv wpnxt false iclr wnum, BNe =>
         match ptr_var_const_offset e1, ptr_var_const_offset e2 with
         | Some (v1_, 0), Some (v2_, 0) =>
             let is_idx_vs_item :=
               (existsb (fun '(iv, il) => Z.eqb iv v1_ && Z.eqb il lid) (dl_idx_vars dls) && z_in_list v2_ ivs) ||
               (existsb (fun '(iv, il) => Z.eqb iv v2_ && Z.eqb il lid) (dl_idx_vars dls) && z_in_list v1_ ivs) in
             if is_idx_vs_item then DPRemove lid ivs pvs nvs wnprv wpnxt true iclr wnum
             else dl_phase dls
         | _, _ => dl_phase dls
         end
     | _, _ => dl_phase dls
     end)).
  { destruct (dl_phase dls) eqn:Eph; try exact Hph.
    destruct idx_safe; [exact Hph|].
    destruct (if take_true then op else negate_cmp_op op) eqn:Eeff; try exact Hph.
    destruct (ptr_var_const_offset e1) as [[u1 o1]|] eqn:Ep1; try exact Hph; destruct o1; try exact Hph.
    destruct (ptr_var_const_offset e2) as [[u2 o2]|] eqn:Ep2; try exact Hph; destruct o2; try exact Hph.
    destruct ((existsb (fun '(iv, il) => Z.eqb iv u1 && Z.eqb il lid) (dl_idx_vars dls) && z_in_list u2 item_vars) ||
              (existsb (fun '(iv, il) => Z.eqb iv u2 && Z.eqb il lid) (dl_idx_vars dls) && z_in_list u1 item_vars)) eqn:Ehit; [|exact Hph].
    destruct Hph as [wl [k [Hfw [Hk [Hivs [Hpvs [Hnvs [[idx_nd [Hini [_ Hldi]]] [Hnum0 [Hiclr Hring]]]]]]]]]].
    assert (Hpt_ne : forall b1 i1, v1 = Vptr b1 i1 -> v2 = Vptr b1 i1 -> False).
    { intros b1 i1 -> ->.
      assert (Hcase : (op = BNe /\ take_true = true) \/ (op = BEq /\ take_true = false))
        by (destruct take_true, op; simpl in Eeff; try discriminate; [left | right]; split; reflexivity).
      assert (Hvr_eq : vr = Vint (if take_true then Int.zero else Int.one)).
      { destruct (ptr_var_const_offset_typeof _ _ _ Ep1) as [et1 Et1].
        destruct (ptr_var_const_offset_typeof _ _ _ Ep2) as [et2 Et2].
        rewrite Et1, Et2 in Hsem.
        destruct Hcase as [[-> ->] | [-> ->]];
        cbn [to_clight_binop to_ctype] in Hsem;
        unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp, Cop.cmp_ptr,
               Val.cmplu_bool, Val.cmpu_bool, Mem.weak_valid_pointer, option_map in Hsem;
        change Archi.ptr64 with true in Hsem; simpl in Hsem;
        rewrite dec_eq_true, Ptrofs.eq_true in Hsem; simpl in Hsem;
        destruct (Mem.valid_pointer m b1 (Ptrofs.unsigned i1) || Mem.valid_pointer m b1 (Ptrofs.unsigned i1 - 1));
        simpl in Hsem; try discriminate; injection Hsem as <-; reflexivity. }
      rewrite Hvr_eq in Hbv; destruct take_true; simpl in Hbv;
      unfold Cop.bool_val, Cop.classify_bool in Hbv; simpl in Hbv; discriminate. }
    assert (Hidx_neq : idx_nd <> nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent)).
    { intro Heq_nd.
      destruct (find_wl_in _ _ _ Hfw) as [Hinw Hidw].
      rewrite orb_true_iff in Ehit; destruct Ehit as [Hc1 | Hc2];
      [ apply andb_true_iff in Hc1; destruct Hc1 as [Hex Eu2]; apply existsb_exists in Hex; destruct Hex as [[iv il] [Hini' Hc]];
        apply andb_true_iff in Hc; destruct Hc as [Eu1 Eil]; apply Z.eqb_eq in Eu1; apply Z.eqb_eq in Eil; subst iv il;
        apply z_in_list_true_iff in Eu2;
        destruct (Hidx u1 lid Hini') as [_ [wl0 [idx0 [Hfw0 [Hld0 Hpt_u1]]]]];
        destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0];
        assert (wl0 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hinw0 | exact Hidw0 | exact Hinw | exact Hidw]); subst wl0;
        rewrite Hldi in Hld0; assert (Eidx0 : Vptr (fst idx_nd) (Ptrofs.repr (snd idx_nd)) = Vptr (fst idx0) (Ptrofs.repr (snd idx0))) by congruence;
        destruct (Hivs u2 Eu2) as [_ Hpt_u2];
        pose proof (ptr_var_const_offset_eval_total ge e0 le m e1 u1 0 _ _ v1 Ep1 Hpt_u1 Hev1
                      ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd idx0))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hv1;
        pose proof (ptr_var_const_offset_eval_total ge e0 le m e2 u2 0 _ _ v2 Ep2 Hpt_u2 Hev2
                      ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd (nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent))))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hv2;
        rewrite !Z.add_0_r, !Ptrofs.repr_unsigned in Hv1, Hv2;
        eapply Hpt_ne; [exact Hv1 | rewrite Hv2, <- Heq_nd, Eidx0; reflexivity]
      | apply andb_true_iff in Hc2; destruct Hc2 as [Hex Eu1]; apply existsb_exists in Hex; destruct Hex as [[iv il] [Hini' Hc]];
        apply andb_true_iff in Hc; destruct Hc as [Eu2 Eil]; apply Z.eqb_eq in Eu2; apply Z.eqb_eq in Eil; subst iv il;
        apply z_in_list_true_iff in Eu1;
        destruct (Hidx u2 lid Hini') as [_ [wl0 [idx0 [Hfw0 [Hld0 Hpt_u2]]]]];
        destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0];
        assert (wl0 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hinw0 | exact Hidw0 | exact Hinw | exact Hidw]); subst wl0;
        rewrite Hldi in Hld0; assert (Eidx0 : Vptr (fst idx_nd) (Ptrofs.repr (snd idx_nd)) = Vptr (fst idx0) (Ptrofs.repr (snd idx0))) by congruence;
        destruct (Hivs u1 Eu1) as [_ Hpt_u1];
        pose proof (ptr_var_const_offset_eval_total ge e0 le m e2 u2 0 _ _ v2 Ep2 Hpt_u2 Hev2
                      ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd idx0))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hv2;
        pose proof (ptr_var_const_offset_eval_total ge e0 le m e1 u1 0 _ _ v1 Ep1 Hpt_u1 Hev1
                      ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd (nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent))))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hv1;
        rewrite !Z.add_0_r, !Ptrofs.repr_unsigned in Hv1, Hv2;
        eapply Hpt_ne; [exact Hv1 | rewrite Hv2, <- Eidx0, Heq_nd; reflexivity] ]. }
    exists wl, k; split; [exact Hfw | split; [exact Hk | split; [exact Hivs | split; [exact Hpvs | split; [exact Hnvs | split; [|split; [exact Hnum0 | split; [exact Hiclr | exact Hring]]]]]]]].
    exists idx_nd; split; [exact Hini | split; [intros _; exact Hidx_neq | exact Hldi]]. }
  assert (Hph_id : phase_active_lid
    (match dl_phase dls, if take_true then op else negate_cmp_op op with
     | DPRemove lid ivs pvs nvs wnprv wpnxt false iclr wnum, BNe =>
         match ptr_var_const_offset e1, ptr_var_const_offset e2 with
         | Some (v1_, 0), Some (v2_, 0) =>
             let is_idx_vs_item :=
               (existsb (fun '(iv, il) => Z.eqb iv v1_ && Z.eqb il lid) (dl_idx_vars dls) && z_in_list v2_ ivs) ||
               (existsb (fun '(iv, il) => Z.eqb iv v2_ && Z.eqb il lid) (dl_idx_vars dls) && z_in_list v1_ ivs) in
             if is_idx_vs_item then DPRemove lid ivs pvs nvs wnprv wpnxt true iclr wnum
             else dl_phase dls
         | _, _ => dl_phase dls
         end
     | _, _ => dl_phase dls
     end) = phase_active_lid (dl_phase dls)).
  { destruct (dl_phase dls); try reflexivity; destruct idx_safe; try reflexivity.
    destruct (if take_true then op else negate_cmp_op op); try reflexivity.
    destruct (ptr_var_const_offset e1) as [[? [| |]]|]; try reflexivity.
    destruct (ptr_var_const_offset e2) as [[? [| |]]|]; try reflexivity.
    destruct (_ || _); reflexivity. }
  exists w; unfold dlist_transfer_branch_cmp.
  set (ph' := match dl_phase dls, if take_true then op else negate_cmp_op op with
               | DPRemove lid ivs pvs nvs wnprv wpnxt false iclr wnum, BNe =>
                   match ptr_var_const_offset e1, ptr_var_const_offset e2 with
                   | Some (v1_, 0), Some (v2_, 0) =>
                       let is_idx_vs_item :=
                         (existsb (fun '(iv, il) => Z.eqb iv v1_ && Z.eqb il lid) (dl_idx_vars dls) && z_in_list v2_ ivs) ||
                         (existsb (fun '(iv, il) => Z.eqb iv v2_ && Z.eqb il lid) (dl_idx_vars dls) && z_in_list v1_ ivs) in
                       if is_idx_vs_item then DPRemove lid ivs pvs nvs wnprv wpnxt true iclr wnum
                       else dl_phase dls
                   | _, _ => dl_phase dls
                   end
               | _, _ => dl_phase dls
               end) in *.
  assert (Hnv_nz : forall nv,
    match if take_true then op else negate_cmp_op op, e1, e2 with
    | BNe, KETemp v (BTint BI32 BUnsigned false), KEConstInt 0 (BTint BI32 BUnsigned false) => Some v
    | BNe, KEConstInt 0 (BTint BI32 BUnsigned false), KETemp v (BTint BI32 BUnsigned false) => Some v
    | BGt, KETemp v (BTint BI32 BUnsigned false), KEConstInt 0 (BTint BI32 BUnsigned false) => Some v
    | BLt, KEConstInt 0 (BTint BI32 BUnsigned false), KETemp v (BTint BI32 BUnsigned false) => Some v
    | _, _, _ => None
    end = Some nv ->
    Maps.PTree.get (pos_of_z nv) le <> Some (Vint Int.zero)).
  { intros nv Hmv Hptz.
    destruct (if take_true then op else negate_cmp_op op) eqn:Eeff; try discriminate.
    - (* BNe *)
      assert (Hcase : (op = BNe /\ take_true = true) \/ (op = BEq /\ take_true = false))
        by (destruct take_true, op; simpl in Eeff; try discriminate; [left | right]; split; reflexivity).
      destruct e1; try discriminate.
      + destruct v as [|?|?]; try discriminate; destruct ty as [|s1 g1 vl1| | | | | | |]; try discriminate; destruct s1, g1, vl1; try discriminate.
        destruct e2; try discriminate; destruct ty as [|s2 g2 vl2| | | | | | |]; try discriminate; destruct s2, g2, vl2; try discriminate.
        injection Hmv as <-.
        simpl in Hev1, Hev2; inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
        inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
        lazymatch goal with Hpt' : Maps.PTree.get (pos_of_z tid) le = Some v2 |- _ => rewrite Hptz in Hpt'; injection Hpt' as <- end.
        destruct Hcase as [[-> ->] | [-> ->]]; simpl in Hsem; unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp in Hsem;
        simpl in Hsem; injection Hsem as <-; simpl in Hbv; unfold Cop.bool_val, Cop.classify_bool in Hbv; simpl in Hbv; discriminate.
      + destruct ty as [|s1 g1 vl1| | | | | | |]; try discriminate; destruct s1, g1, vl1; try discriminate.
        destruct e2; try discriminate; destruct v as [|?|?]; try discriminate; destruct ty as [|s2 g2 vl2| | | | | | |]; try discriminate; destruct s2, g2, vl2; try discriminate.
        injection Hmv as <-.
        simpl in Hev1, Hev2; inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
        inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
        lazymatch goal with Hpt' : Maps.PTree.get (pos_of_z tid) le = Some v1 |- _ => rewrite Hptz in Hpt'; injection Hpt' as <- end.
        destruct Hcase as [[-> ->] | [-> ->]]; simpl in Hsem; unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp in Hsem;
        simpl in Hsem; injection Hsem as <-; simpl in Hbv; unfold Cop.bool_val, Cop.classify_bool in Hbv; simpl in Hbv; discriminate.
    - (* BLt: 0 < nv *)
      assert (Hcase : (op = BLt /\ take_true = true) \/ (op = BGe /\ take_true = false))
        by (destruct take_true, op; simpl in Eeff; try discriminate; [left | right]; split; reflexivity).
      destruct e1; try discriminate; destruct v as [|?|?]; try discriminate; destruct ty as [|s1 g1 vl1| | | | | | |]; try discriminate; destruct s1, g1, vl1; try discriminate.
      destruct e2; try discriminate; destruct ty as [|s2 g2 vl2| | | | | | |]; try discriminate; destruct s2, g2, vl2; try discriminate.
      injection Hmv as <-.
      simpl in Hev1, Hev2; inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
      inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
      lazymatch goal with Hpt' : Maps.PTree.get (pos_of_z tid) le = Some v2 |- _ => rewrite Hptz in Hpt'; injection Hpt' as <- end.
      destruct Hcase as [[-> ->] | [-> ->]]; simpl in Hsem; unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp in Hsem;
      simpl in Hsem; injection Hsem as <-; simpl in Hbv; unfold Cop.bool_val, Cop.classify_bool in Hbv; simpl in Hbv; discriminate.
    - (* BGt: nv > 0 *)
      assert (Hcase : (op = BGt /\ take_true = true) \/ (op = BLe /\ take_true = false))
        by (destruct take_true, op; simpl in Eeff; try discriminate; [left | right]; split; reflexivity).
      destruct e1; try discriminate; destruct ty as [|s1 g1 vl1| | | | | | |]; try discriminate; destruct s1, g1, vl1; try discriminate.
      destruct e2; try discriminate; destruct v as [|?|?]; try discriminate; destruct ty as [|s2 g2 vl2| | | | | | |]; try discriminate; destruct s2, g2, vl2; try discriminate.
      injection Hmv as <-.
      simpl in Hev1, Hev2; inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
      inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
      lazymatch goal with Hpt' : Maps.PTree.get (pos_of_z tid) le = Some v1 |- _ => rewrite Hptz in Hpt'; injection Hpt' as <- end.
      destruct Hcase as [[-> ->] | [-> ->]]; simpl in Hsem; unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp in Hsem;
      simpl in Hsem; injection Hsem as <-; simpl in Hbv; unfold Cop.bool_val, Cop.classify_bool in Hbv; simpl in Hbv; discriminate. }
  destruct (match dl_phase dls, if take_true then op else negate_cmp_op op, e1, e2 with
            | DPNone, BNe, KETemp v (BTint BI32 BUnsigned false), KEConstInt 0 (BTint BI32 BUnsigned false) => Some v
            | DPNone, BNe, KEConstInt 0 (BTint BI32 BUnsigned false), KETemp v (BTint BI32 BUnsigned false) => Some v
            | DPNone, BGt, KETemp v (BTint BI32 BUnsigned false), KEConstInt 0 (BTint BI32 BUnsigned false) => Some v
            | DPNone, BLt, KEConstInt 0 (BTint BI32 BUnsigned false), KETemp v (BTint BI32 BUnsigned false) => Some v
            | _, _, _, _ => None
            end) as [nv|] eqn:Envm.
  - destruct (dl_phase dls) eqn:Eph; try discriminate Envm.
    specialize (Hnv_nz nv Envm).
    unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
    split; [exact Hdisj | split; [rewrite Hph_id; exact Hwl | split; [exact Hwr | split; [exact Hwf | split; [exact Hbase_ph|]]]]].
    split; [|split; [|split; [exact Hdr | split; [exact Hdf | split; [exact Hdn |
    split; [exact Hadj | split; [exact Hidx | split; [exact Hnum | split; [exact Hnuma | exact Hfrm]]]]]]]]].
    + intros e Hin; apply in_map_iff in Hin; destruct Hin as [e1_ [<- Hine]].
      destruct (existsb _ (dl_num_vars dls)) eqn:Hex; [|exact (Hdl e1_ Hine)].
      apply existsb_exists in Hex; destruct Hex as [[[v0 l0] d0] [Hin0 Hc]].
      repeat rewrite andb_true_iff in Hc; destruct Hc as [[Ev0 El0] Ed0].
      apply Z.eqb_eq in Ev0; apply Z.eqb_eq in El0; apply Z.eqb_eq in Ed0; subst v0 l0 d0.
      destruct (Hdl e1_ Hine) as [Hv [Ho [wl [o [Hfw [Hpt [Ho1 [Hh1 [Hh2 _]]]]]]]]].
      destruct (Hnum nv (dle_id e1_) 0 Hin0) as [_ [_ [wl0 [n_i [Hfw0 [Hld0 [_ Hpt0]]]]]]].
      destruct (find_wl_in _ _ _ Hfw) as [Hinw Hidw]; destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
      assert (wl0 = wl) by (eapply (find_wl_unique _ (dle_id e1_)); [exact (proj1 Hdisj) | exact Hinw0 | exact Hidw0 | exact Hinw | exact Hidw]); subst wl0.
      simpl; split; [exact Hv | split; [exact Ho | exists wl, o; split; [exact Hfw | split; [exact Hpt | split; [exact Ho1 | split; [exact Hh1 | split; [exact Hh2|]]]]]]].
      intros _ Hnil; rewrite Z.add_0_r, Int.repr_unsigned in Hpt0.
      destruct (Hwl wl Hinw) as [_ Hlnks]; destruct (Hlnks ltac:(discriminate)) as [_ [[n0 [Hldn Hnu]] _]].
      rewrite Hldn in Hld0; injection Hld0 as <-; rewrite Hnil in Hnu; simpl in Hnu.
      replace n0 with Int.zero in Hpt0 by (rewrite <- (Int.repr_unsigned n0), Hnu; reflexivity); exact (Hnv_nz Hpt0).
    + intros a Hin; apply in_map_iff in Hin; destruct Hin as [a1_ [<- Hina]].
      destruct (existsb _ (dl_num_alias dls)) eqn:Hex; [|exact (Hda a1_ Hina)].
      apply existsb_exists in Hex; destruct Hex as [[v0 av0] [Hin0 Hc]].
      apply andb_true_iff in Hc; destruct Hc as [Ev0 Eav0]; apply Z.eqb_eq in Ev0; apply Z.eqb_eq in Eav0; subst v0 av0.
      destruct (Hda a1_ Hina) as [Hav [lid [wl [Hinl [Hfw [Hpt _]]]]]].
      destruct (Hnuma nv (dla_var a1_) Hin0) as [_ [_ [lid0 [wl0 [n_i [Hfw0 [Hpt0 [Hld0 Hptnv]]]]]]]].
      rewrite Hpt in Hpt0; assert (Eb0 : dwl_b wl = dwl_b wl0) by congruence;
      assert (Eo0 : Ptrofs.repr (dwl_off wl) = Ptrofs.repr (dwl_off wl0)) by congruence.
      destruct (find_wl_in _ _ _ Hfw) as [Hinw Hidw]; destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
      assert (wl0 = wl).
      { destruct (Z.eq_dec (dwl_id wl0) (dwl_id wl)) as [Heq | Hne].
        - eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hinw0 | exact Heq | exact Hinw | reflexivity].
        - exfalso; destruct Hdisj as [_ [_ [_ [Hww _]]]].
          destruct (Hww wl0 wl Hinw0 Hinw Hne) as [[Hrd _] _].
          destruct (Hwl wl Hinw) as [[[H0 [Hle [Hbm _]]] _] _]; destruct (Hwl wl0 Hinw0) as [[[H0' [Hle' [Hbm' _]]] _] _].
          assert (Ho_eq : dwl_off wl = dwl_off wl0)
            by (rewrite <- (ptrofs_unsigned_repr_u64 (dwl_off wl)) by (unfold list_hdr_size in *; lia);
                rewrite <- (ptrofs_unsigned_repr_u64 (dwl_off wl0)) by (unfold list_hdr_size in *; lia);
                rewrite Eo0; reflexivity).
          unfold region_disj, list_hdr_size in Hrd; lia. }
      subst wl0; simpl; split; [exact Hav | exists lid, wl; split; [exact Hinl | split; [exact Hfw | split; [exact Hpt|]]]].
      intros _ Hnil; destruct (Hwl wl Hinw) as [_ Hlnks]; destruct (Hlnks ltac:(discriminate)) as [_ [[n0 [Hldn Hnu]] _]].
      rewrite Hldn in Hld0; injection Hld0 as <-; rewrite Hnil in Hnu; simpl in Hnu.
      replace n0 with Int.zero in Hptnv by (rewrite <- (Int.repr_unsigned n0), Hnu; reflexivity); exact (Hnv_nz Hptnv).
  - unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
    split; [exact Hdisj | split; [rewrite Hph_id; exact Hwl | split; [exact Hwr | split; [exact Hwf | split; [exact Hbase_ph|]]]]].
    repeat (split; [assumption|]); exact Hfrm.
Qed.
