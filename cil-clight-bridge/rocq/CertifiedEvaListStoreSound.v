From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import Values Memory AST.
From compcert.cfrontend Require Import Ctypes Clight Cop.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaArithAux CertifiedEvaFloat CertifiedEvaDomain
  CertifiedEvaExprSound CertifiedEvaMemSound CertifiedEvaRelState
  CertifiedEvaRelTransfer CertifiedEvaListPool CertifiedEvaListTransfer
  CertifiedEvaListSound CertifiedEvaListLoadSound.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* CertifiedEvaListStoreSound.v                                              *)
(*                                                                           *)
(* CompCert 3.18 Memory & Clight soundness proofs for:                       *)
(*   - dlist_transfer_alloc_sound (fresh allocation splitting)               *)
(*   - dlist_transfer_store_sound (frame, DPInit, DPInsert, DPRemove)        *)
(*   - dlist_store_preserves_frame_mem (slot preservation across list ops)   *)
(* ========================================================================= *)

(* ========================================================================= *)
(* 1. World pruning and fresh allocation splitting soundness                 *)
(* ========================================================================= *)

Lemma nodup_filter_map : forall (A B : Type) (f : A -> B) (p : A -> bool) (l : list A),
  NoDup (map f l) -> NoDup (map f (filter p l)).
Proof.
  intros A B f p l; induction l as [|a l IH]; intro Hnd; simpl in *; [constructor|].
  inversion Hnd as [|? ? Hnin Hnd']; subst.
  destruct (p a); [|exact (IH Hnd')].
  simpl; constructor; [|exact (IH Hnd')].
  intro Hin; apply Hnin; apply in_map_iff in Hin; destruct Hin as [x [Hx Hin]].
  apply filter_In in Hin; destruct Hin as [Hinl _]; apply in_map_iff; exists x; split; assumption.
Qed.

Lemma find_wl_filter_keep : forall id ls p wl,
  find_wl id ls = Some wl ->
  p wl = true ->
  find_wl id (filter p ls) = Some wl.
Proof.
  intros id ls p wl; induction ls as [|a ls IH]; simpl; intro Hf; [discriminate|].
  intro Hpw; unfold find_wl in Hf |- *; simpl in Hf |- *.
  destruct (Z.eqb (dwl_id a) id) eqn:Eeq.
  - injection Hf as ->; rewrite Hpw; simpl; rewrite Eeq; reflexivity.
  - destruct (p a); simpl; [rewrite Eeq |]; exact (IH Hf Hpw).
Qed.

Lemma find_wr_filter_keep : forall id rs p wr,
  find_wr id rs = Some wr ->
  p wr = true ->
  find_wr id (filter p rs) = Some wr.
Proof.
  intros id rs p wr; induction rs as [|a rs IH]; simpl; intro Hf; [discriminate|].
  intro Hpw; unfold find_wr in Hf |- *; simpl in Hf |- *.
  destruct (Z.eqb (dwr_id a) id) eqn:Eeq.
  - injection Hf as ->; rewrite Hpw; simpl; rewrite Eeq; reflexivity.
  - destruct (p a); simpl; [rewrite Eeq |]; exact (IH Hf Hpw).
Qed.

Lemma dlist_prune_world_sound : forall bs le m dls w,
  dl_num_alias dls = nil ->
  gamma_dlist_world bs le m dls w ->
  exists w',
    gamma_dlist_world bs le m dls w' /\
    (forall wl, In wl (dw_lists w') -> In (dwl_id wl) (all_lids dls)) /\
    (forall wr, In wr (dw_raws w') -> In (dwr_id wr) (all_rids dls)) /\
    (forall wf, In wf (dw_frees w') -> In (dwr_id wf) (all_fids dls)) /\
    (forall wl, In wl (dw_lists w') -> In wl (dw_lists w)) /\
    (forall wr, In wr (dw_raws w') -> In wr (dw_raws w)) /\
    (forall wf, In wf (dw_frees w') -> In wf (dw_frees w)).
Proof.
  intros bs le m dls w Hna [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [_ Hfrm]]]]]]]]]]]]]].
  set (pl := fun wl => z_in_list (dwl_id wl) (all_lids dls)).
  set (pr := fun wr => z_in_list (dwr_id wr) (all_rids dls)).
  set (pf := fun wf => z_in_list (dwr_id wf) (all_fids dls)).
  set (w' := mk_dlist_world (filter pl (dw_lists w)) (filter pr (dw_raws w)) (filter pf (dw_frees w))).
  assert (Hkeep_l : forall id wl, find_wl id (dw_lists w) = Some wl -> In id (all_lids dls) -> find_wl id (dw_lists w') = Some wl).
  { intros id wl Hf Hin; apply find_wl_filter_keep; [exact Hf|].
    unfold pl; apply z_in_list_true_iff; destruct (find_wl_in _ _ _ Hf) as [_ ->]; exact Hin. }
  assert (Hkeep_r : forall id wr, find_wr id (dw_raws w) = Some wr -> In id (all_rids dls) -> find_wr id (dw_raws w') = Some wr).
  { intros id wr Hf Hin; apply find_wr_filter_keep; [exact Hf|].
    unfold pr; apply z_in_list_true_iff; destruct (find_wr_in _ _ _ Hf) as [_ ->]; exact Hin. }
  assert (Hkeep_f : forall id wf, find_wr id (dw_frees w) = Some wf -> In id (all_fids dls) -> find_wr id (dw_frees w') = Some wf).
  { intros id wf Hf Hin; apply find_wr_filter_keep; [exact Hf|].
    unfold pf; apply z_in_list_true_iff; destruct (find_wr_in _ _ _ Hf) as [_ ->]; exact Hin. }
  exists w'; split; [|split; [|split; [|split; [|split; [|split]]]]].
  - unfold gamma_dlist_world; split; [|split; [|split; [|split; [|split]]]].
    + unfold world_disj_ok; split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
      * apply nodup_filter_map; exact (proj1 Hdisj).
      * apply nodup_filter_map; exact (proj1 (proj2 Hdisj)).
      * apply nodup_filter_map; exact (proj1 (proj2 (proj2 Hdisj))).
      * intros w1 w2 H1 H2 Hne; apply filter_In in H1; apply filter_In in H2;
        exact (proj1 (proj2 (proj2 (proj2 Hdisj))) w1 w2 (proj1 H1) (proj1 H2) Hne).
      * intros r1 r2 H1 H2 Hne; apply filter_In in H1; apply filter_In in H2;
        exact (proj1 (proj2 (proj2 (proj2 (proj2 Hdisj)))) r1 r2 (proj1 H1) (proj1 H2) Hne).
      * intros f1 f2 H1 H2 Hne; apply filter_In in H1; apply filter_In in H2;
        exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))) f1 f2 (proj1 H1) (proj1 H2) Hne).
      * intros wl wr H1 H2; apply filter_In in H1; apply filter_In in H2;
        exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj)))))) wl wr (proj1 H1) (proj1 H2)).
      * intros wl wf H1 H2; apply filter_In in H1; apply filter_In in H2;
        exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wl wf (proj1 H1) (proj1 H2)).
      * intros wr wf H1 H2; apply filter_In in H1; apply filter_In in H2;
        exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wr wf (proj1 H1) (proj1 H2)).
    + intros wl Hin; apply filter_In in Hin; exact (Hwl wl (proj1 Hin)).
    + intros wr Hin; apply filter_In in Hin; exact (Hwr wr (proj1 Hin)).
    + intros wf Hin; apply filter_In in Hin; exact (Hwf wf (proj1 Hin)).
    + destruct (dl_phase dls) eqn:Eph; try exact Hph.
      * destruct Hph as [wr [Hfw Hrest]]; exists wr; split; [|exact Hrest].
        apply Hkeep_r; [exact Hfw | unfold all_rids; rewrite Eph, in_app_iff; right; left; reflexivity].
      * destruct Hph as [wl [wf [k [Hfw [Hff Hrest]]]]]; exists wl, wf, k; split; [|split; [|exact Hrest]].
        -- apply Hkeep_l; [exact Hfw | unfold all_lids; rewrite Eph, !in_app_iff; right; right; right; right; right; right; left; reflexivity].
        -- apply Hkeep_f; [exact Hff | unfold all_fids; rewrite Eph, in_app_iff; right; left; reflexivity].
      * destruct Hph as [wl [k [Hfw Hrest]]]; exists wl, k; split; [|exact Hrest].
        apply Hkeep_l; [exact Hfw | unfold all_lids; rewrite Eph, !in_app_iff; right; right; right; right; right; right; left; reflexivity].
    + split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]].
      * intros e Hin; destruct (Hdl e Hin) as [Hv [Ho [wl [o [Hfw Hrest]]]]].
        split; [exact Hv | split; [exact Ho | exists wl, o; split; [|exact Hrest]]].
        apply Hkeep_l; [exact Hfw | unfold all_lids; rewrite !in_app_iff; left; apply in_map; exact Hin].
      * intros a Hin; destruct (Hda a Hin) as [Hv [lid [wl [Hinl [Hfw Hrest]]]]].
        split; [exact Hv | exists lid, wl; split; [exact Hinl | split; [|exact Hrest]]].
        apply Hkeep_l; [exact Hfw | unfold all_lids; rewrite !in_app_iff; right; left; apply in_flat_map; exists a; split; assumption].
      * intros r Hin; destruct (Hdr r Hin) as [Hv [Ho [wr [o [Hfw Hrest]]]]].
        split; [exact Hv | split; [exact Ho | exists wr, o; split; [|exact Hrest]]].
        apply Hkeep_r; [exact Hfw | unfold all_rids; rewrite in_app_iff; left; apply in_map; exact Hin].
      * intros f Hin; destruct (Hdf f Hin) as [Hv [Ho [wf [o [Hfw Hrest]]]]].
        split; [exact Hv | split; [exact Ho | exists wf, o; split; [|exact Hrest]]].
        apply Hkeep_f; [exact Hfw | unfold all_fids; rewrite in_app_iff; left; apply in_map; exact Hin].
      * intros nv Hin; destruct (Hdn nv Hin) as [Hv [lid [wl [nd [Hinl [Hfw Hrest]]]]]].
        split; [exact Hv | exists lid, wl, nd; split; [exact Hinl | split; [|exact Hrest]]].
        apply Hkeep_l; [exact Hfw | unfold all_lids; rewrite !in_app_iff; right; right; left; apply in_flat_map; exists nv; split; assumption].
      * intros lid pv nv Hin; destruct (Hadj lid pv nv Hin) as [Hp [Hn [wl [k [Hfw Hrest]]]]].
        split; [exact Hp | split; [exact Hn | exists wl, k; split; [|exact Hrest]]].
        apply Hkeep_l; [exact Hfw | unfold all_lids; rewrite !in_app_iff; right; right; right; left;
          apply in_map_iff; exists (lid, pv, nv); split; [reflexivity | exact Hin]].
      * intros v lid Hin; destruct (Hidx v lid Hin) as [Hv [wl [idx_nd [Hfw Hrest]]]].
        split; [exact Hv | exists wl, idx_nd; split; [|exact Hrest]].
        apply Hkeep_l; [exact Hfw | unfold all_lids; rewrite !in_app_iff; right; right; right; right; left;
          apply in_map_iff; exists (v, lid); split; [reflexivity | exact Hin]].
      * intros v lid d Hin; destruct (Hnum v lid d Hin) as [Hv [Hd [wl [n_i [Hfw Hrest]]]]].
        split; [exact Hv | split; [exact Hd | exists wl, n_i; split; [|exact Hrest]]].
        apply Hkeep_l; [exact Hfw | unfold all_lids; rewrite !in_app_iff; right; right; right; right; right; left;
          apply in_map_iff; exists (v, lid, d); split; [reflexivity | exact Hin]].
      * intros v av Hin; rewrite Hna in Hin; contradiction.
      * intros v lo hi Hin; destruct (Hfrm v lo hi Hin) as [Hv [Hlo [b [Hpt [Fl [Fr Ff]]]]]].
        split; [exact Hv | split; [exact Hlo | exists b; split; [exact Hpt | split; [|split]]]].
        -- intros wl H1; apply filter_In in H1; exact (Fl wl (proj1 H1)).
        -- intros wr H1; apply filter_In in H1; exact (Fr wr (proj1 H1)).
        -- intros wf H1; apply filter_In in H1; exact (Ff wf (proj1 H1)).
  - intros wl Hin; apply filter_In in Hin; destruct Hin as [_ Hp]; apply z_in_list_true_iff; exact Hp.
  - intros wr Hin; apply filter_In in Hin; destruct Hin as [_ Hp]; apply z_in_list_true_iff; exact Hp.
  - intros wf Hin; apply filter_In in Hin; destruct Hin as [_ Hp]; apply z_in_list_true_iff; exact Hp.
  - intros wl Hin; apply filter_In in Hin; exact (proj1 Hin).
  - intros wr Hin; apply filter_In in Hin; exact (proj1 Hin).
  - intros wf Hin; apply filter_In in Hin; exact (proj1 Hin).
Qed.

Lemma world_valid_blocks_alloc : forall bs bs' le m dls w b_new byte_size m',
  Mem.alloc m 0 byte_size = (m', b_new) ->
  (forall b, b <> b_new -> bs' b = bs b) ->
  gamma_dlist_world bs le m dls w ->
  (forall b, (exists wl, In wl (dw_lists w) /\ (dwl_b wl = b \/ exists nd, In nd (dwl_xs wl) /\ fst nd = b)) \/
             (exists wr, In wr (dw_raws w) /\ dwr_b wr = b) \/
             (exists wf, In wf (dw_frees w) /\ dwr_b wf = b) ->
     Mem.valid_block m b) ->
  gamma_dlist_world bs' le m' dls w.
Proof.
  intros bs bs' le m dls w b_new byte_size m' Halloc Hbs [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [Hnuma Hfrm]]]]]]]]]]]]]] Hvb.
  assert (Hne_wl : forall wl, In wl (dw_lists w) -> dwl_b wl <> b_new).
  { intros wl Hin Heq; subst; eapply Mem.fresh_block_alloc; [exact Halloc | apply Hvb; left; exists wl; split; [exact Hin | left; reflexivity]]. }
  assert (Hne_nd : forall wl nd, In wl (dw_lists w) -> In nd (dwl_xs wl) -> fst nd <> b_new).
  { intros wl nd Hin Hnd Heq; subst; eapply Mem.fresh_block_alloc; [exact Halloc | apply Hvb; left; exists wl; split; [exact Hin | right; exists nd; split; [exact Hnd | reflexivity]]]. }
  assert (Hne_wr : forall wr, In wr (dw_raws w) -> dwr_b wr <> b_new).
  { intros wr Hin Heq; subst; eapply Mem.fresh_block_alloc; [exact Halloc | apply Hvb; right; left; exists wr; split; [exact Hin | reflexivity]]. }
  assert (Hne_wf : forall wf, In wf (dw_frees w) -> dwr_b wf <> b_new).
  { intros wf Hin Heq; subst; eapply Mem.fresh_block_alloc; [exact Halloc | apply Hvb; right; right; exists wf; split; [exact Hin | reflexivity]]. }
  assert (Hvb_ring : forall wl nd, In wl (dw_lists w) -> In nd ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) -> Mem.valid_block m (fst nd)).
  { intros wl nd Hin [<- | Hxs]; apply Hvb; left; exists wl; split; [exact Hin | left; reflexivity | exact Hin | right; exists nd; split; [exact Hxs | reflexivity]]. }
  unfold gamma_dlist_world; split; [exact Hdisj | split; [|split; [|split; [|split]]]].
  - intros wl Hin; destruct (Hwl wl Hin) as [[Hhdr [Hnd [Hxs [Hdh [Hpw [Hlen Hhi]]]]]] Hlnks].
    split.
    + split; [eapply valid_list_hdr_alloc; [exact Halloc | exact Hbs | exact (Hne_wl wl Hin) | exact Hhdr]|].
      split; [exact Hnd | split; [|split; [exact Hdh | split; [exact Hpw | split; [exact Hlen | exact Hhi]]]]].
      intros nd Hinx; eapply valid_item_region_alloc; [exact Halloc | exact Hbs | exact (Hne_nd wl nd Hin Hinx) | exact (Hxs nd Hinx)].
    + intro Hact; destruct (Hlnks Hact) as [[idx_nd [Hi Hli]] [[n_i [Hln Hnu]] Hring]].
      split; [exists idx_nd; split; [exact Hi | erewrite Mem.load_alloc_unchanged; [exact Hli | exact Halloc | apply Hvb; left; exists wl; split; [exact Hin | left; reflexivity]]]|].
      split; [exists n_i; split; [erewrite Mem.load_alloc_unchanged; [exact Hln | exact Halloc | apply Hvb; left; exists wl; split; [exact Hin | left; reflexivity]] | exact Hnu]|].
      intros i Hi'; destruct (Hring i Hi') as [H1 H2];
      split; [erewrite Mem.load_alloc_unchanged; [exact H1 | exact Halloc | eapply Hvb_ring; [exact Hin | apply nth_In; exact Hi']]
             |erewrite Mem.load_alloc_unchanged; [exact H2 | exact Halloc | eapply Hvb_ring; [exact Hin | apply nth_In; exact Hi']]].
  - intros wr Hin; eapply valid_list_hdr_alloc; [exact Halloc | exact Hbs | exact (Hne_wr wr Hin) | exact (Hwr wr Hin)].
  - intros wf Hin; eapply valid_item_region_alloc; [exact Halloc | exact Hbs | exact (Hne_wf wf Hin) | exact (Hwf wf Hin)].
  - destruct (dl_phase dls); try exact Hph.
    + destruct Hph as [wr [Hfw [Ha [Hb [Hc Hd]]]]]; destruct (find_wr_in _ _ _ Hfw) as [Hinw _].
      assert (Hvwr : Mem.valid_block m (dwr_b wr)) by (apply Hvb; right; left; exists wr; split; [exact Hinw | reflexivity]).
      exists wr; split; [exact Hfw | split; [|split; [|split]]];
      [intro H; erewrite Mem.load_alloc_unchanged; [exact (Ha H) | exact Halloc | exact Hvwr]
      |intro H; erewrite Mem.load_alloc_unchanged; [exact (Hb H) | exact Halloc | exact Hvwr]
      |intro H; erewrite Mem.load_alloc_unchanged; [exact (Hc H) | exact Halloc | exact Hvwr]
      |intro H; erewrite Mem.load_alloc_unchanged; [exact (Hd H) | exact Halloc | exact Hvwr]].
    + destruct Hph as [wl [wf [k [Hfw [Hff [Hhi [Hk [Hpvs [Hnvs [[idx_nd [Hi Hli]] [[n_i [Hln Hnu]] [Hwn [Hwp Hring]]]]]]]]]]]]].
      destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (find_wr_in _ _ _ Hff) as [Hinfw _].
      assert (Hvwl : Mem.valid_block m (dwl_b wl)) by (apply Hvb; left; exists wl; split; [exact Hinw | left; reflexivity]).
      assert (Hvwf : Mem.valid_block m (dwr_b wf)) by (apply Hvb; right; right; exists wf; split; [exact Hinfw | reflexivity]).
      exists wl, wf, k; split; [exact Hfw | split; [exact Hff | split; [exact Hhi | split; [exact Hk | split; [exact Hpvs | split; [exact Hnvs | split; [|split; [|split; [|split]]]]]]]]].
      * exists idx_nd; split; [exact Hi | erewrite Mem.load_alloc_unchanged; [exact Hli | exact Halloc | exact Hvwl]].
      * exists n_i; split; [erewrite Mem.load_alloc_unchanged; [exact Hln | exact Halloc | exact Hvwl] | exact Hnu].
      * intro H; erewrite Mem.load_alloc_unchanged; [exact (Hwn H) | exact Halloc | exact Hvwf].
      * intro H; erewrite Mem.load_alloc_unchanged; [exact (Hwp H) | exact Halloc | exact Hvwf].
      * intros i Hi'; destruct (Hring i Hi') as [H1 H2];
        split; [erewrite Mem.load_alloc_unchanged; [exact H1 | exact Halloc | eapply Hvb_ring; [exact Hinw | apply nth_In; exact Hi']]
               |erewrite Mem.load_alloc_unchanged; [exact H2 | exact Halloc | eapply Hvb_ring; [exact Hinw | apply nth_In; exact Hi']]].
    + destruct Hph as [wl [k [Hfw [Hk [Hivs [Hpvs [Hnvs [[idx_nd [Hi [Hne Hli]]] [[n_i [Hln Hnu]] [Hic Hring]]]]]]]]]].
      destruct (find_wl_in _ _ _ Hfw) as [Hinw _].
      assert (Hvwl : Mem.valid_block m (dwl_b wl)) by (apply Hvb; left; exists wl; split; [exact Hinw | left; reflexivity]).
      exists wl, k; split; [exact Hfw | split; [exact Hk | split; [exact Hivs | split; [exact Hpvs | split; [exact Hnvs | split; [|split; [|split]]]]]]].
      * exists idx_nd; split; [exact Hi | split; [exact Hne | erewrite Mem.load_alloc_unchanged; [exact Hli | exact Halloc | exact Hvwl]]].
      * exists n_i; split; [erewrite Mem.load_alloc_unchanged; [exact Hln | exact Halloc | exact Hvwl] | exact Hnu].
      * intro H; destruct (Hic H) as [H1 H2];
        split; [erewrite Mem.load_alloc_unchanged; [exact H1 | exact Halloc | eapply Hvb_ring; [exact Hinw | apply nth_In; exact (proj2 Hk)]]
               |erewrite Mem.load_alloc_unchanged; [exact H2 | exact Halloc | eapply Hvb_ring; [exact Hinw | apply nth_In; exact (proj2 Hk)]]].
      * intros i Hi' Hne'; destruct (Hring i Hi' Hne') as [H1 H2];
        split; [erewrite Mem.load_alloc_unchanged; [exact H1 | exact Halloc | eapply Hvb_ring; [exact Hinw | apply nth_In; exact Hi']]
               |erewrite Mem.load_alloc_unchanged; [exact H2 | exact Halloc | eapply Hvb_ring; [exact Hinw | apply nth_In; exact Hi']]].
  - split; [exact Hdl | split; [exact Hda | split; [exact Hdr | split; [exact Hdf | split; [exact Hdn | split; [exact Hadj | split; [|split; [|split; [|exact Hfrm]]]]]]]]].
    + intros v lid Hin; destruct (Hidx v lid Hin) as [Hv [wl [idx_nd [Hfw [Hld Hpt]]]]].
      destruct (find_wl_in _ _ _ Hfw) as [Hinw _].
      split; [exact Hv | exists wl, idx_nd; split; [exact Hfw | split; [|exact Hpt]]].
      erewrite Mem.load_alloc_unchanged; [exact Hld | exact Halloc | apply Hvb; left; exists wl; split; [exact Hinw | left; reflexivity]].
    + intros v lid d Hin; destruct (Hnum v lid d Hin) as [Hv [Hd [wl [n_i [Hfw [Hld [Hbd Hpt]]]]]]].
      destruct (find_wl_in _ _ _ Hfw) as [Hinw _].
      split; [exact Hv | split; [exact Hd | exists wl, n_i; split; [exact Hfw | split; [|split; [exact Hbd | exact Hpt]]]]].
      erewrite Mem.load_alloc_unchanged; [exact Hld | exact Halloc | apply Hvb; left; exists wl; split; [exact Hinw | left; reflexivity]].
    + intros v av Hin; destruct (Hnuma v av Hin) as [Hv [Hav [lid [wl [n_i [Hfw [Hpt1 [Hld Hpt2]]]]]]]].
      destruct (find_wl_in _ _ _ Hfw) as [Hinw _].
      split; [exact Hv | split; [exact Hav | exists lid, wl, n_i; split; [exact Hfw | split; [exact Hpt1 | split; [|exact Hpt2]]]]].
      erewrite Mem.load_alloc_unchanged; [exact Hld | exact Halloc | apply Hvb; left; exists wl; split; [exact Hinw | left; reflexivity]].
Qed.

Lemma alloc_plan_parts_props : forall used_r used_f byte_size prev_end seen_r seen_f parts,
  0 <= prev_end ->
  (fix check_list (pe : Z) (sr sf : list Z) (ps : list (Z * Z * dlist_alloc_part)) : bool :=
     match ps with
     | nil => true
     | (lo, hi, kind) :: rest =>
         Z.leb pe lo && Z.leb lo hi && Z.leb hi byte_size &&
         match kind with
         | DAPFrame => check_list hi sr sf rest
         | DAPRawList rid =>
             Z.eqb (hi - lo) list_hdr_size && Z.eqb (Z.modulo lo 8) 0 &&
             negb (z_in_list rid used_r) && negb (z_in_list rid sr) &&
             check_list hi (rid :: sr) sf rest
         | DAPFreeItem fid =>
             Z.eqb (hi - lo) list_item_size && Z.eqb (Z.modulo lo 8) 0 &&
             negb (z_in_list fid used_f) && negb (z_in_list fid sf) &&
             check_list hi sr (fid :: sf) rest
         end
     end) prev_end seen_r seen_f parts = true ->
  (forall lo hi k, In (lo, hi, k) parts ->
     prev_end <= lo /\ lo <= hi /\ hi <= byte_size /\
     match k with
     | DAPFrame => True
     | DAPRawList rid => hi - lo = list_hdr_size /\ (8 | lo) /\ ~ In rid used_r /\ ~ In rid seen_r
     | DAPFreeItem fid => hi - lo = list_item_size /\ (8 | lo) /\ ~ In fid used_f /\ ~ In fid seen_f
     end) /\
  NoDup (flat_map (fun '(_, _, k) => match k with DAPRawList r => [r] | _ => nil end) parts) /\
  NoDup (flat_map (fun '(_, _, k) => match k with DAPFreeItem f => [f] | _ => nil end) parts) /\
  (forall i j d, (i < length parts)%nat -> (j < length parts)%nat -> i <> j ->
     let '(lo1, hi1, _) := nth i parts d in
     let '(lo2, hi2, _) := nth j parts d in
     hi1 <= lo2 \/ hi2 <= lo1).
Proof.
  intros used_r used_f byte_size prev_end seen_r seen_f parts; revert prev_end seen_r seen_f.
  induction parts as [|[[lo hi] k] rest IH]; intros prev_end seen_r seen_f Hpe Hck.
  - split; [intros ? ? ? [] | split; [constructor | split; [constructor | intros i j d Hi; simpl in Hi; lia]]].
  - simpl in Hck; repeat rewrite andb_true_iff in Hck.
    destruct Hck as [[[Hpl Hlh] Hhb] Hk]; apply Z.leb_le in Hpl; apply Z.leb_le in Hlh; apply Z.leb_le in Hhb.
    assert (Hhi0 : 0 <= hi) by lia.
    destruct k.
    + destruct (IH hi seen_r seen_f Hhi0 Hk) as [Hin_r [Hndr [Hndf Hdisj]]].
      split; [|split; [exact Hndr | split; [exact Hndf|]]].
      * intros lo0 hi0 k0 [Heq | Hin].
        -- injection Heq as <- <- <-; repeat split; try lia; exact I.
        -- destruct (Hin_r lo0 hi0 k0 Hin) as [H1 [H2 [H3 H4]]]; repeat split; try lia; exact H4.
      * intros [|i] [|j] d Hi Hj Hne; simpl in *; try lia.
        -- destruct (nth j rest d) as [[lo2 hi2] k2] eqn:En;
           assert (Hin2 : In (lo2, hi2, k2) rest) by (rewrite <- En; apply nth_In; lia);
           destruct (Hin_r lo2 hi2 k2 Hin2) as [H1 _]; left; lia.
        -- destruct (nth i rest d) as [[lo1 hi1] k1] eqn:En;
           assert (Hin1 : In (lo1, hi1, k1) rest) by (rewrite <- En; apply nth_In; lia);
           destruct (Hin_r lo1 hi1 k1 Hin1) as [H1 _]; right; lia.
        -- exact (Hdisj i j d ltac:(lia) ltac:(lia) ltac:(lia)).
    + repeat rewrite andb_true_iff in Hk; destruct Hk as [[[[Hsz Hmod] Hnu] Hns] Hrest].
      apply Z.eqb_eq in Hsz; apply Z.eqb_eq in Hmod; apply negb_true_iff in Hnu; apply negb_true_iff in Hns.
      assert (Hal : (8 | lo)) by (exists (lo / 8); pose proof (Z.div_mod lo 8 ltac:(lia)); lia).
      destruct (IH hi (rid :: seen_r) seen_f Hhi0 Hrest) as [Hin_r [Hndr [Hndf Hdisj]]].
      split; [|split; [|split; [exact Hndf|]]].
      * intros lo0 hi0 k0 [Heq | Hin].
        -- injection Heq as <- <- <-; split; [lia | split; [lia | split; [lia | split; [exact Hsz | split; [exact Hal | split]]]]];
           intro H; rewrite <- z_in_list_true_iff in H; congruence.
        -- destruct (Hin_r lo0 hi0 k0 Hin) as [H1 [H2 [H3 H4]]]; split; [lia | split; [lia | split; [lia|]]].
           destruct k0; try exact H4; destruct H4 as [A [B [C D]]]; repeat split; try assumption; intro H; apply D; right; exact H.
      * simpl; constructor; [|exact Hndr].
        intro Hin; apply in_flat_map in Hin; destruct Hin as [[[lo0 hi0] k0] [Hin0 He]].
        destruct k0; try contradiction; destruct He as [Heq | []]; subst.
        destruct (Hin_r lo0 hi0 (DAPRawList rid) Hin0) as [_ [_ [_ [_ [_ [_ Hns']]]]]]; apply Hns'; left; reflexivity.
      * intros [|i] [|j] d Hi Hj Hne; simpl in *; try lia.
        -- destruct (nth j rest d) as [[lo2 hi2] k2] eqn:En;
           assert (Hin2 : In (lo2, hi2, k2) rest) by (rewrite <- En; apply nth_In; lia);
           destruct (Hin_r lo2 hi2 k2 Hin2) as [H1 _]; left; lia.
        -- destruct (nth i rest d) as [[lo1 hi1] k1] eqn:En;
           assert (Hin1 : In (lo1, hi1, k1) rest) by (rewrite <- En; apply nth_In; lia);
           destruct (Hin_r lo1 hi1 k1 Hin1) as [H1 _]; right; lia.
        -- exact (Hdisj i j d ltac:(lia) ltac:(lia) ltac:(lia)).
    + repeat rewrite andb_true_iff in Hk; destruct Hk as [[[[Hsz Hmod] Hnu] Hns] Hrest].
      apply Z.eqb_eq in Hsz; apply Z.eqb_eq in Hmod; apply negb_true_iff in Hnu; apply negb_true_iff in Hns.
      assert (Hal : (8 | lo)) by (exists (lo / 8); pose proof (Z.div_mod lo 8 ltac:(lia)); lia).
      destruct (IH hi seen_r (fid :: seen_f) Hhi0 Hrest) as [Hin_r [Hndr [Hndf Hdisj]]].
      split; [|split; [exact Hndr | split]].
      * intros lo0 hi0 k0 [Heq | Hin].
        -- injection Heq as <- <- <-; split; [lia | split; [lia | split; [lia | split; [exact Hsz | split; [exact Hal | split]]]]];
           intro H; rewrite <- z_in_list_true_iff in H; congruence.
        -- destruct (Hin_r lo0 hi0 k0 Hin) as [H1 [H2 [H3 H4]]]; split; [lia | split; [lia | split; [lia|]]].
           destruct k0; try exact H4; destruct H4 as [A [B [C D]]]; repeat split; try assumption; intro H; apply D; right; exact H.
      * simpl; constructor; [|exact Hndf].
        intro Hin; apply in_flat_map in Hin; destruct Hin as [[[lo0 hi0] k0] [Hin0 He]].
        destruct k0; try contradiction; destruct He as [Heq | []]; subst.
        destruct (Hin_r lo0 hi0 (DAPFreeItem fid) Hin0) as [_ [_ [_ [_ [_ [_ Hns']]]]]]; apply Hns'; left; reflexivity.
      * intros [|i] [|j] d Hi Hj Hne; simpl in *; try lia.
        -- destruct (nth j rest d) as [[lo2 hi2] k2] eqn:En;
           assert (Hin2 : In (lo2, hi2, k2) rest) by (rewrite <- En; apply nth_In; lia);
           destruct (Hin_r lo2 hi2 k2 Hin2) as [H1 _]; left; lia.
        -- destruct (nth i rest d) as [[lo1 hi1] k1] eqn:En;
           assert (Hin1 : In (lo1, hi1, k1) rest) by (rewrite <- En; apply nth_In; lia);
           destruct (Hin_r lo1 hi1 k1 Hin1) as [H1 _]; right; lia.
        -- exact (Hdisj i j d ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.

Theorem dlist_transfer_alloc_sound : forall le m bs dls var_id byte_size parts b_new m' bs',
  var_id > 0 ->
  0 <= byte_size <= u64_max ->
  gamma_dlist_state bs le m dls ->
  Mem.alloc m 0 byte_size = (m', b_new) ->
  (forall b, b <> b_new -> bs' b = bs b) ->
  bs' b_new = byte_size ->
  (forall v b o, v > 0 -> Maps.PTree.get (pos_of_z v) le = Some (Vptr b o) -> Mem.valid_block m b) ->
  (forall b, Mem.valid_block m b \/ ~ Mem.valid_block m b) ->
  gamma_dlist_state bs' (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le) m'
    (dlist_transfer_alloc dls var_id byte_size parts).
Proof.
  intros le m bs dls var_id byte_size parts b_new m' bs' Hvid Hbsz [w0 Hw0] Halloc Hbs_eq Hbs_new Hvb_le _.
  set (base := kill_dlist_var var_id dls).
  assert (Hvb_w : forall w, gamma_dlist_world bs le m dls w ->
    (forall b, (exists wl, In wl (dw_lists w) /\ (dwl_b wl = b \/ exists nd, In nd (dwl_xs wl) /\ fst nd = b)) \/
               (exists wr, In wr (dw_raws w) /\ dwr_b wr = b) \/
               (exists wf, In wf (dw_frees w) /\ dwr_b wf = b) ->
       Mem.valid_block m b)).
  { intros w [_ [Hwl [Hwr [Hwf _]]]] b Hcase.
    destruct Hcase as [[wl [Hin [<- | [nd [Hnd <-]]]]] | [[wr [Hin <-]] | [wf [Hin <-]]]].
    - destruct (Hwl wl Hin) as [[[_ [_ [_ [_ Hrp]]]] _] _].
      eapply Mem.perm_valid_block; apply (Hrp (dwl_off wl)); unfold list_hdr_size; lia.
    - destruct (Hwl wl Hin) as [[_ [_ [Hxs _]]] _]; specialize (Hxs nd Hnd); destruct nd as [nb no]; simpl in *.
      destruct Hxs as [_ [_ [_ [_ Hrp]]]]; eapply Mem.perm_valid_block; apply (Hrp no); unfold list_item_size; lia.
    - destruct (Hwr wr Hin) as [_ [_ [_ [_ Hrp]]]].
      eapply Mem.perm_valid_block; apply (Hrp (dwr_off wr)); unfold list_hdr_size; lia.
    - destruct (Hwf wf Hin) as [_ [_ [_ [_ Hrp]]]].
      eapply Mem.perm_valid_block; apply (Hrp (dwr_off wf)); unfold list_item_size; lia. }
  pose proof (world_valid_blocks_alloc bs bs' le m dls w0 b_new byte_size m' Halloc Hbs_eq Hw0 (Hvb_w w0 Hw0)) as Hw0'.
  pose proof (kill_dlist_var_world_sound bs' le m' dls w0 var_id (Vptr b_new Ptrofs.zero) Hvid Hw0') as Hk0.
  unfold dlist_transfer_alloc; fold base.
  destruct (Z.leb var_id 0 || negb (dlist_alloc_plan_ok base byte_size parts)) eqn:Egd.
  - exists w0; exact Hk0.
  - apply orb_false_iff in Egd; destruct Egd as [_ Hok]; apply negb_false_iff in Hok.
    unfold dlist_alloc_plan_ok in Hok; destruct (dl_num_alias base) eqn:Ena; [|discriminate].
    destruct (dlist_prune_world_sound bs' (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le) m' base w0 Ena Hk0)
      as [wp [Hwp [Hpl [Hpr [Hpf [Hsl [Hsr Hsf]]]]]]].
    assert (Hvb_wp : forall b, (exists wl, In wl (dw_lists wp) /\ (dwl_b wl = b \/ exists nd, In nd (dwl_xs wl) /\ fst nd = b)) \/
                               (exists wr, In wr (dw_raws wp) /\ dwr_b wr = b) \/
                               (exists wf, In wf (dw_frees wp) /\ dwr_b wf = b) ->
                       b <> b_new).
    { intros b Hc Heq; subst b; eapply Mem.fresh_block_alloc; [exact Halloc | apply (Hvb_w w0 Hw0)].
      destruct Hc as [[wl [Hin H2]] | [[wr [Hin H2]] | [wf [Hin H2]]]];
      [left; exists wl; split; [exact (Hsl wl Hin) | exact H2]
      |right; left; exists wr; split; [exact (Hsr wr Hin) | exact H2]
      |right; right; exists wf; split; [exact (Hsf wf Hin) | exact H2]]. }
    destruct (alloc_plan_parts_props (all_rids base ++ all_lids base) (all_fids base) byte_size 0 nil nil parts ltac:(lia) Hok)
      as [Hparts [Hndr_new [Hndf_new Hdisj_parts]]].
    set (new_wraws := flat_map (fun '(lo, _, k) => match k with DAPRawList rid => [mk_dl_world_reg rid b_new lo] | _ => nil end) parts).
    set (new_wfrees := flat_map (fun '(lo, _, k) => match k with DAPFreeItem fid => [mk_dl_world_reg fid b_new lo] | _ => nil end) parts).
    set (w_fin := mk_dlist_world (dw_lists wp) (new_wraws ++ dw_raws wp) (new_wfrees ++ dw_frees wp)).
    assert (Hmap_nr : map dwr_id new_wraws = flat_map (fun '(_, _, k) => match k with DAPRawList r => [r] | _ => nil end) parts).
    { unfold new_wraws; clear; induction parts as [|[[lo hi] [|r|f]] rest IH]; simpl; try rewrite IH; reflexivity. }
    assert (Hmap_nf : map dwr_id new_wfrees = flat_map (fun '(_, _, k) => match k with DAPFreeItem f => [f] | _ => nil end) parts).
    { unfold new_wfrees; clear; induction parts as [|[[lo hi] [|r|f]] rest IH]; simpl; try rewrite IH; reflexivity. }
    assert (Hin_nr : forall wr, In wr new_wraws -> exists hi, In (dwr_off wr, hi, DAPRawList (dwr_id wr)) parts /\ dwr_b wr = b_new).
    { intros wr Hin; unfold new_wraws in Hin; apply in_flat_map in Hin; destruct Hin as [[[lo hi] k] [Hinp He]].
      destruct k; try contradiction; destruct He as [<- | []]; exists hi; split; [exact Hinp | reflexivity]. }
    assert (Hin_nf : forall wf, In wf new_wfrees -> exists hi, In (dwr_off wf, hi, DAPFreeItem (dwr_id wf)) parts /\ dwr_b wf = b_new).
    { intros wf Hin; unfold new_wfrees in Hin; apply in_flat_map in Hin; destruct Hin as [[[lo hi] k] [Hinp He]].
      destruct k; try contradiction; destruct He as [<- | []]; exists hi; split; [exact Hinp | reflexivity]. }
    assert (Hparts_disj_diff : forall lo1 hi1 k1 lo2 hi2 k2,
      In (lo1, hi1, k1) parts -> In (lo2, hi2, k2) parts ->
      (lo1, hi1, k1) <> (lo2, hi2, k2) ->
      hi1 <= lo2 \/ hi2 <= lo1).
    { intros lo1 hi1 k1 lo2 hi2 k2 H1 H2 Hne.
      apply (In_nth _ _ (0, 0, DAPFrame)) in H1; destruct H1 as [i [Hi Ei]].
      apply (In_nth _ _ (0, 0, DAPFrame)) in H2; destruct H2 as [j [Hj Ej]].
      assert (Hij : i <> j) by (intro; subst; congruence).
      pose proof (Hdisj_parts i j (0, 0, DAPFrame) Hi Hj Hij) as Hd; rewrite Ei, Ej in Hd; exact Hd. }
    destruct Hwp as [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [_ Hfrm]]]]]]]]]]]]]].
    assert (Hkeep_r2 : forall id wr, find_wr id (dw_raws wp) = Some wr -> find_wr id (new_wraws ++ dw_raws wp) = Some wr).
    { intros id wr Hf; destruct (find_wr_in _ _ _ Hf) as [Hinw Hidw].
      pose proof (Hpr wr Hinw) as Hinr.
      assert (Hnone : find_wr id new_wraws = None).
      { unfold find_wr; destruct (find _ new_wraws) as [r0|] eqn:E; [|reflexivity].
        apply find_some in E; destruct E as [H1 E2]; apply Z.eqb_eq in E2.
        destruct (Hin_nr r0 H1) as [hi [Hinp _]].
        destruct (Hparts _ _ _ Hinp) as [_ [_ [_ [_ [_ [Hnu _]]]]]]; exfalso; apply Hnu; apply in_app_iff; left; congruence. }
      unfold find_wr in *; clear - Hf Hnone; induction new_wraws as [|a l IH]; simpl in *; [exact Hf|].
      destruct (Z.eqb (dwr_id a) id); [discriminate | exact (IH Hnone)]. }
    assert (Hkeep_f2 : forall id wf, find_wr id (dw_frees wp) = Some wf -> find_wr id (new_wfrees ++ dw_frees wp) = Some wf).
    { intros id wf Hf; destruct (find_wr_in _ _ _ Hf) as [Hinw Hidw].
      pose proof (Hpf wf Hinw) as Hinf.
      assert (Hnone : find_wr id new_wfrees = None).
      { unfold find_wr; destruct (find _ new_wfrees) as [f0|] eqn:E; [|reflexivity].
        apply find_some in E; destruct E as [H1 E2]; apply Z.eqb_eq in E2.
        destruct (Hin_nf f0 H1) as [hi [Hinp _]].
        destruct (Hparts _ _ _ Hinp) as [_ [_ [_ [_ [_ [Hnu _]]]]]]; exfalso; apply Hnu; congruence. }
      unfold find_wr in *; clear - Hf Hnone; induction new_wfrees as [|a l IH]; simpl in *; [exact Hf|].
      destruct (Z.eqb (dwr_id a) id); [discriminate | exact (IH Hnone)]. }
    assert (Hnd_r_fin : NoDup (map dwr_id (new_wraws ++ dw_raws wp))).
    { rewrite map_app, nodup_app_iff; repeat split.
      - rewrite Hmap_nr; exact Hndr_new.
      - exact (proj1 (proj2 Hdisj)).
      - intros id H1 H2; apply in_map_iff in H1; destruct H1 as [r0 [<- H1]]; apply in_map_iff in H2; destruct H2 as [r1 [E1 H2]].
        destruct (Hin_nr r0 H1) as [hi [Hinp _]]; destruct (Hparts _ _ _ Hinp) as [_ [_ [_ [_ [_ [Hnu _]]]]]].
        apply Hnu; apply in_app_iff; left; rewrite <- E1; exact (Hpr r1 H2).
      - intros id H2 H1; apply in_map_iff in H1; destruct H1 as [r0 [<- H1]]; apply in_map_iff in H2; destruct H2 as [r1 [E1 H2]].
        destruct (Hin_nr r0 H1) as [hi [Hinp _]]; destruct (Hparts _ _ _ Hinp) as [_ [_ [_ [_ [_ [Hnu _]]]]]].
        apply Hnu; apply in_app_iff; left; rewrite <- E1; exact (Hpr r1 H2). }
    assert (Hnd_f_fin : NoDup (map dwr_id (new_wfrees ++ dw_frees wp))).
    { rewrite map_app, nodup_app_iff; repeat split.
      - rewrite Hmap_nf; exact Hndf_new.
      - exact (proj1 (proj2 (proj2 Hdisj))).
      - intros id H1 H2; apply in_map_iff in H1; destruct H1 as [f0 [<- H1]]; apply in_map_iff in H2; destruct H2 as [f1 [E1 H2]].
        destruct (Hin_nf f0 H1) as [hi [Hinp _]]; destruct (Hparts _ _ _ Hinp) as [_ [_ [_ [_ [_ [Hnu _]]]]]].
        apply Hnu; rewrite <- E1; exact (Hpf f1 H2).
      - intros id H2 H1; apply in_map_iff in H1; destruct H1 as [f0 [<- H1]]; apply in_map_iff in H2; destruct H2 as [f1 [E1 H2]].
        destruct (Hin_nf f0 H1) as [hi [Hinp _]]; destruct (Hparts _ _ _ Hinp) as [_ [_ [_ [_ [_ [Hnu _]]]]]].
        apply Hnu; rewrite <- E1; exact (Hpf f1 H2). }
    exists w_fin; unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase dw_lists dw_raws dw_frees].
    split; [|split; [exact Hwl | split; [|split; [|split]]]].
    + (* world_disj_ok w_fin *)
      split; [exact (proj1 Hdisj) | split; [exact Hnd_r_fin | split; [exact Hnd_f_fin | split; [exact (proj1 (proj2 (proj2 (proj2 Hdisj)))) | split; [|split; [|split; [|split]]]]]]].
      * intros r1 r2 H1 H2 Hne; apply in_app_iff in H1; apply in_app_iff in H2.
        destruct H1 as [H1 | H1]; destruct H2 as [H2 | H2].
        -- destruct (Hin_nr r1 H1) as [hi1 [Hp1 Eb1]]; destruct (Hin_nr r2 H2) as [hi2 [Hp2 Eb2]].
           destruct (Hparts _ _ _ Hp1) as [_ [_ [_ [Hsz1 _]]]]; destruct (Hparts _ _ _ Hp2) as [_ [_ [_ [Hsz2 _]]]].
           assert (Hnep : (dwr_off r1, hi1, DAPRawList (dwr_id r1)) <> (dwr_off r2, hi2, DAPRawList (dwr_id r2))) by congruence.
           destruct (Hparts_disj_diff _ _ _ _ _ _ Hp1 Hp2 Hnep); [right; left; lia | right; right; lia].
        -- destruct (Hin_nr r1 H1) as [_ [_ Eb1]]; left; rewrite Eb1; intro Heq; apply (Hvb_wp (dwr_b r2)); [right; left; exists r2; split; [exact H2 | reflexivity] | symmetry; exact Heq].
        -- destruct (Hin_nr r2 H2) as [_ [_ Eb2]]; left; rewrite Eb2; apply (Hvb_wp (dwr_b r1)); right; left; exists r1; split; [exact H1 | reflexivity].
        -- exact (proj1 (proj2 (proj2 (proj2 (proj2 Hdisj)))) r1 r2 H1 H2 Hne).
      * intros f1 f2 H1 H2 Hne; apply in_app_iff in H1; apply in_app_iff in H2.
        destruct H1 as [H1 | H1]; destruct H2 as [H2 | H2].
        -- destruct (Hin_nf f1 H1) as [hi1 [Hp1 Eb1]]; destruct (Hin_nf f2 H2) as [hi2 [Hp2 Eb2]].
           destruct (Hparts _ _ _ Hp1) as [_ [_ [_ [Hsz1 _]]]]; destruct (Hparts _ _ _ Hp2) as [_ [_ [_ [Hsz2 _]]]].
           assert (Hnep : (dwr_off f1, hi1, DAPFreeItem (dwr_id f1)) <> (dwr_off f2, hi2, DAPFreeItem (dwr_id f2))) by congruence.
           destruct (Hparts_disj_diff _ _ _ _ _ _ Hp1 Hp2 Hnep); [right; left; lia | right; right; lia].
        -- destruct (Hin_nf f1 H1) as [_ [_ Eb1]]; left; rewrite Eb1; intro Heq; apply (Hvb_wp (dwr_b f2)); [right; right; exists f2; split; [exact H2 | reflexivity] | symmetry; exact Heq].
        -- destruct (Hin_nf f2 H2) as [_ [_ Eb2]]; left; rewrite Eb2; apply (Hvb_wp (dwr_b f1)); right; right; exists f1; split; [exact H1 | reflexivity].
        -- exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))) f1 f2 H1 H2 Hne).
      * intros wl wr H1 H2; apply in_app_iff in H2; destruct H2 as [H2 | H2].
        -- destruct (Hin_nr wr H2) as [hi [Hp Eb]]; destruct (Hparts _ _ _ Hp) as [_ [_ [_ [_ [_ [Hnu _]]]]]].
           split; [intro Heq; apply Hnu; apply in_app_iff; right; rewrite <- Heq; exact (Hpl wl H1)|].
           split; [left; rewrite Eb; apply (Hvb_wp (dwl_b wl)); left; exists wl; split; [exact H1 | left; reflexivity]
                  |intros nd Hnd; left; rewrite Eb; apply (Hvb_wp (fst nd)); left; exists wl; split; [exact H1 | right; exists nd; split; [exact Hnd | reflexivity]]].
        -- exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj)))))) wl wr H1 H2).
      * intros wl wf H1 H2; apply in_app_iff in H2; destruct H2 as [H2 | H2].
        -- destruct (Hin_nf wf H2) as [_ [_ Eb]]; split;
           [left; rewrite Eb; apply (Hvb_wp (dwl_b wl)); left; exists wl; split; [exact H1 | left; reflexivity]
           |intros nd Hnd; left; rewrite Eb; apply (Hvb_wp (fst nd)); left; exists wl; split; [exact H1 | right; exists nd; split; [exact Hnd | reflexivity]]].
        -- exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wl wf H1 H2).
      * intros wr wf H1 H2; apply in_app_iff in H1; apply in_app_iff in H2.
        destruct H1 as [H1 | H1]; destruct H2 as [H2 | H2].
        -- destruct (Hin_nr wr H1) as [hi1 [Hp1 Eb1]]; destruct (Hin_nf wf H2) as [hi2 [Hp2 Eb2]].
           destruct (Hparts _ _ _ Hp1) as [_ [_ [_ [Hsz1 _]]]]; destruct (Hparts _ _ _ Hp2) as [_ [_ [_ [Hsz2 _]]]].
           assert (Hnep : (dwr_off wr, hi1, DAPRawList (dwr_id wr)) <> (dwr_off wf, hi2, DAPFreeItem (dwr_id wf))) by discriminate.
           destruct (Hparts_disj_diff _ _ _ _ _ _ Hp1 Hp2 Hnep); [right; left; lia | right; right; lia].
        -- destruct (Hin_nr wr H1) as [_ [_ Eb1]]; left; rewrite Eb1; intro Heq; apply (Hvb_wp (dwr_b wf)); [right; right; exists wf; split; [exact H2 | reflexivity] | symmetry; exact Heq].
        -- destruct (Hin_nf wf H2) as [_ [_ Eb2]]; left; rewrite Eb2; apply (Hvb_wp (dwr_b wr)); right; left; exists wr; split; [exact H1 | reflexivity].
        -- exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wr wf H1 H2).
    + intros wr Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (Hwr wr Hold)].
      destruct (Hin_nr wr Hnew) as [hi [Hp Eb]]; destruct (Hparts _ _ _ Hp) as [Hlo [_ [Hhi [Hsz [Hal _]]]]].
      unfold valid_list_hdr; rewrite Eb, Hbs_new; repeat split; try lia; try exact Hal.
      intros p Hp'; eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Halloc | lia] | constructor].
    + intros wf Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (Hwf wf Hold)].
      destruct (Hin_nf wf Hnew) as [hi [Hp Eb]]; destruct (Hparts _ _ _ Hp) as [Hlo [_ [Hhi [Hsz [Hal _]]]]].
      unfold valid_item_region; rewrite Eb, Hbs_new; repeat split; try lia; try exact Hal.
      intros p Hp'; eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Halloc | lia] | constructor].
    + destruct (dl_phase base); try exact Hph.
      * destruct Hph as [wr [Hfw Hrest]]; exists wr; split; [apply Hkeep_r2; exact Hfw | exact Hrest].
      * destruct Hph as [wl [wf [k [Hfw [Hff Hrest]]]]]; exists wl, wf, k; split; [exact Hfw | split; [apply Hkeep_f2; exact Hff | exact Hrest]].
    + split; [exact Hdl | split; [exact Hda | split; [|split; [|split; [exact Hdn | split; [exact Hadj | split; [exact Hidx | split; [exact Hnum | split; [intros ? ? [] |]]]]]]]]].
      * intros r Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold].
        -- apply in_flat_map in Hnew; destruct Hnew as [[[lo hi] k] [Hinp He]]; destruct k; try contradiction; destruct He as [<- | []].
           destruct (Hparts _ _ _ Hinp) as [Hlo _].
           simpl; split; [exact Hvid | split; [exact Hlo | exists (mk_dl_world_reg rid b_new lo), Ptrofs.zero]].
           split; [|split; [rewrite Maps.PTree.gss; reflexivity | change (Ptrofs.unsigned Ptrofs.zero) with 0; simpl; lia]].
           apply (find_wr_of_in (new_wraws ++ dw_raws wp) (mk_dl_world_reg rid b_new lo) Hnd_r_fin).
           apply in_app_iff; left; unfold new_wraws; apply in_flat_map; exists (lo, hi, DAPRawList rid); split; [exact Hinp | left; reflexivity].
        -- destruct (Hdr r Hold) as [Hv [Ho [wr [o [Hfw Hrest]]]]]; split; [exact Hv | split; [exact Ho | exists wr, o; split; [apply Hkeep_r2; exact Hfw | exact Hrest]]].
      * intros f Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold].
        -- apply in_flat_map in Hnew; destruct Hnew as [[[lo hi] k] [Hinp He]]; destruct k; try contradiction; destruct He as [<- | []].
           destruct (Hparts _ _ _ Hinp) as [Hlo _].
           simpl; split; [exact Hvid | split; [exact Hlo | exists (mk_dl_world_reg fid b_new lo), Ptrofs.zero]].
           split; [|split; [rewrite Maps.PTree.gss; reflexivity | change (Ptrofs.unsigned Ptrofs.zero) with 0; simpl; lia]].
           apply (find_wr_of_in (new_wfrees ++ dw_frees wp) (mk_dl_world_reg fid b_new lo) Hnd_f_fin).
           apply in_app_iff; left; unfold new_wfrees; apply in_flat_map; exists (lo, hi, DAPFreeItem fid); split; [exact Hinp | left; reflexivity].
        -- destruct (Hdf f Hold) as [Hv [Ho [wf [o [Hfw Hrest]]]]]; split; [exact Hv | split; [exact Ho | exists wf, o; split; [apply Hkeep_f2; exact Hfw | exact Hrest]]].
      * intros v lo hi Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold].
        -- apply in_flat_map in Hnew; destruct Hnew as [[[lo0 hi0] k] [Hinp He]]; destruct k; try contradiction; destruct He as [Heq | []]; injection Heq as <- <- <-.
           destruct (Hparts _ _ _ Hinp) as [Hlo [Hlh _]].
           split; [exact Hvid | split; [lia | exists b_new; split; [rewrite Maps.PTree.gss; reflexivity | split; [|split]]]].
           ++ intros wl Hinw; split;
              [left; apply (Hvb_wp (dwl_b wl)); left; exists wl; split; [exact Hinw | left; reflexivity]
              |intros nd Hnd; left; apply (Hvb_wp (fst nd)); left; exists wl; split; [exact Hinw | right; exists nd; split; [exact Hnd | reflexivity]]].
           ++ intros wr Hinw; apply in_app_iff in Hinw; destruct Hinw as [Hn | Ho].
              ** destruct (Hin_nr wr Hn) as [hi1 [Hp1 Eb1]]; destruct (Hparts _ _ _ Hp1) as [_ [_ [_ [Hsz1 _]]]].
                 assert (Hnep : (dwr_off wr, hi1, DAPRawList (dwr_id wr)) <> (lo0, hi0, DAPFrame)) by discriminate.
                 destruct (Hparts_disj_diff _ _ _ _ _ _ Hp1 Hinp Hnep); [right; left; lia | right; right; lia].
              ** left; apply (Hvb_wp (dwr_b wr)); right; left; exists wr; split; [exact Ho | reflexivity].
           ++ intros wf Hinw; apply in_app_iff in Hinw; destruct Hinw as [Hn | Ho].
              ** destruct (Hin_nf wf Hn) as [hi1 [Hp1 Eb1]]; destruct (Hparts _ _ _ Hp1) as [_ [_ [_ [Hsz1 _]]]].
                 assert (Hnep : (dwr_off wf, hi1, DAPFreeItem (dwr_id wf)) <> (lo0, hi0, DAPFrame)) by discriminate.
                 destruct (Hparts_disj_diff _ _ _ _ _ _ Hp1 Hinp Hnep); [right; left; lia | right; right; lia].
              ** left; apply (Hvb_wp (dwr_b wf)); right; right; exists wf; split; [exact Ho | reflexivity].
        -- destruct (Hfrm v lo hi Hold) as [Hv [Hlo [b [Hpt [Fl [Fr Ff]]]]]].
           assert (Hne_b : b <> b_new).
           { assert (Hv_ne : v <> var_id)
               by (unfold base, kill_dlist_var in Hold; simpl in Hold; apply filter_In in Hold;
                   destruct Hold as [_ Hne]; apply negb_true_iff, Z.eqb_neq in Hne; exact Hne).
             rewrite Maps.PTree.gso in Hpt by (apply pos_of_z_neq; lia).
             intro Heq; subst b; eapply Mem.fresh_block_alloc; [exact Halloc | exact (Hvb_le v b_new Ptrofs.zero Hv Hpt)]. }
           split; [exact Hv | split; [exact Hlo | exists b; split; [exact Hpt | split; [exact Fl | split]]]].
           ++ intros wr Hinw; apply in_app_iff in Hinw; destruct Hinw as [Hn | Ho]; [|exact (Fr wr Ho)].
              destruct (Hin_nr wr Hn) as [_ [_ Eb]]; left; congruence.
           ++ intros wf Hinw; apply in_app_iff in Hinw; destruct Hinw as [Hn | Ho]; [|exact (Ff wf Ho)].
              destruct (Hin_nf wf Hn) as [_ [_ Eb]]; left; congruence.
Qed.

(* ========================================================================= *)
(* 2. Store transfer soundness and frame preservation                        *)
(* ========================================================================= *)

Lemma scalar_or_ptr_chunk_size : forall ty,
  is_scalar_or_ptr_btype ty = true ->
  size_chunk (chunk_of_btype ty) = btype_elem_size ty.
Proof.
  intros [|sz sg vol|sg vol|fs vol|et vol| | | |]; simpl; try discriminate; intro H.
  - destruct vol; [discriminate|]; destruct sz, sg; reflexivity.
  - destruct vol; [discriminate|]; reflexivity.
  - destruct vol; [discriminate|]; destruct fs; reflexivity.
  - destruct vol; [discriminate|]; unfold Mptr; change Archi.ptr64 with true; reflexivity.
Qed.

Lemma size_chunk_mptr : size_chunk Mptr = 8.
Proof. unfold Mptr; change Archi.ptr64 with true; reflexivity. Qed.

Lemma store_load_same_mptr : forall m b ofs bx ox m',
  Mem.store Mptr m b ofs (Vptr bx ox) = Some m' ->
  Mem.load Mptr m' b ofs = Some (Vptr bx ox).
Proof.
  intros m b ofs bx ox m' Hst.
  pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hld.
  unfold Mptr, Val.load_result in Hld; change Archi.ptr64 with true in Hld; simpl in Hld; exact Hld.
Qed.

Lemma store_load_same_mint32 : forall m b ofs n m',
  Mem.store Mint32 m b ofs (Vint n) = Some m' ->
  Mem.load Mint32 m' b ofs = Some (Vint n).
Proof.
  intros m b ofs n m' Hst; exact (Mem.load_store_same _ _ _ _ _ _ Hst).
Qed.

Lemma store_preserves_valid_dlist_geom : forall bs m hb ho xs hi chunk b ofs v m',
  Mem.store chunk m b ofs v = Some m' ->
  valid_dlist_geom bs m hb ho xs hi ->
  valid_dlist_geom bs m' hb ho xs hi.
Proof.
  intros bs m hb ho xs hi chunk b ofs v m' Hst [Hhdr [Hnd [Hxs [Hdh [Hpw [Hlen Hhi]]]]]].
  split; [eapply valid_list_hdr_store; eassumption | split; [exact Hnd | split; [|split; [exact Hdh | split; [exact Hpw | split; [exact Hlen | exact Hhi]]]]]].
  intros nd Hin; eapply valid_item_region_store; [exact Hst | exact (Hxs nd Hin)].
Qed.

Lemma store_disj_wl_preserves_links : forall m wl chunk b ofs v m',
  Mem.store chunk m b ofs v = Some m' ->
  wl_disj_reg wl b ofs (size_chunk chunk) ->
  valid_dlist_links m (dwl_b wl) (dwl_off wl) (dwl_xs wl) ->
  valid_dlist_links m' (dwl_b wl) (dwl_off wl) (dwl_xs wl).
Proof.
  intros m wl chunk b ofs v m' Hst [Hhdr Hxs] [[idx_nd [Hi Hli]] [[n_i [Hln Hnu]] Hring]].
  assert (Hld_hdr : forall ch foff, 0 <= foff -> foff + size_chunk ch <= list_hdr_size ->
            Mem.load ch m' (dwl_b wl) (dwl_off wl + foff) = Mem.load ch m (dwl_b wl) (dwl_off wl + foff)).
  { intros ch foff Hf1 Hf2; eapply region_disj_load_store_other; [exact Hst|].
    apply region_disj_sym; eapply region_disj_sub; [exact Hhdr | lia | lia | lia | lia]. }
  assert (Hld_nd : forall nd ch foff, In nd ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) ->
            0 <= foff -> foff + size_chunk ch <= list_item_size ->
            Mem.load ch m' (fst nd) (snd nd + foff) = Mem.load ch m (fst nd) (snd nd + foff)).
  { intros nd ch foff [<- | Hin] Hf1 Hf2.
    - simpl; replace (dwl_off wl + list_off_sent + foff) with (dwl_off wl + (list_off_sent + foff)) by lia.
      apply Hld_hdr; unfold list_off_sent, list_hdr_size, list_item_size in *; lia.
    - eapply region_disj_load_store_other; [exact Hst|].
      apply region_disj_sym; eapply region_disj_sub; [exact (Hxs nd Hin) | lia | lia | lia | lia]. }
  split; [exists idx_nd; split; [exact Hi | rewrite Hld_hdr by (try rewrite size_chunk_mptr; unfold list_off_idx, list_hdr_size; lia); exact Hli]|].
  split; [exists n_i; split; [rewrite Hld_hdr by (simpl; unfold list_off_num, list_hdr_size; lia); exact Hln | exact Hnu]|].
  intros i Hi'; destruct (Hring i Hi') as [H1 H2];
  split; [rewrite Hld_nd by (try (apply nth_In; exact Hi'); try rewrite size_chunk_mptr; unfold item_off_next, list_item_size; lia); exact H1
         |rewrite Hld_nd by (try (apply nth_In; exact Hi'); try rewrite size_chunk_mptr; unfold item_off_prev, list_item_size; lia); exact H2].
Qed.

Lemma store_disj_world_preserves : forall bs le m dls w chunk b ofs v m',
  Mem.store chunk m b ofs v = Some m' ->
  gamma_dlist_world bs le m dls w ->
  (forall wl, In wl (dw_lists w) -> wl_disj_reg wl b ofs (size_chunk chunk)) ->
  (forall wr, In wr (dw_raws w) -> region_disj (dwr_b wr) (dwr_off wr) list_hdr_size b ofs (size_chunk chunk)) ->
  (forall wf, In wf (dw_frees w) -> region_disj (dwr_b wf) (dwr_off wf) list_item_size b ofs (size_chunk chunk)) ->
  gamma_dlist_world bs le m' dls w.
Proof.
  intros bs le m dls w chunk b ofs v m' Hst
    [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [Hnuma Hfrm]]]]]]]]]]]]]]
    Hdwl Hdwr Hdwf.
  assert (Hld_wl : forall wl ch foff, In wl (dw_lists w) -> 0 <= foff -> foff + size_chunk ch <= list_hdr_size ->
            Mem.load ch m' (dwl_b wl) (dwl_off wl + foff) = Mem.load ch m (dwl_b wl) (dwl_off wl + foff)).
  { intros wl ch foff Hin Hf1 Hf2; eapply region_disj_load_store_other; [exact Hst|].
    apply region_disj_sym; eapply region_disj_sub; [exact (proj1 (Hdwl wl Hin)) | lia | lia | lia | lia]. }
  assert (Hld_nd : forall wl nd ch foff, In wl (dw_lists w) -> In nd ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) ->
            0 <= foff -> foff + size_chunk ch <= list_item_size ->
            Mem.load ch m' (fst nd) (snd nd + foff) = Mem.load ch m (fst nd) (snd nd + foff)).
  { intros wl nd ch foff Hinw [<- | Hin] Hf1 Hf2.
    - simpl; replace (dwl_off wl + list_off_sent + foff) with (dwl_off wl + (list_off_sent + foff)) by lia.
      apply Hld_wl; [exact Hinw | unfold list_off_sent, list_hdr_size, list_item_size in *; lia | unfold list_off_sent, list_hdr_size, list_item_size in *; lia].
    - eapply region_disj_load_store_other; [exact Hst|].
      apply region_disj_sym; eapply region_disj_sub; [exact (proj2 (Hdwl wl Hinw) nd Hin) | lia | lia | lia | lia]. }
  assert (Hld_wr : forall wr ch foff, In wr (dw_raws w) -> 0 <= foff -> foff + size_chunk ch <= list_hdr_size ->
            Mem.load ch m' (dwr_b wr) (dwr_off wr + foff) = Mem.load ch m (dwr_b wr) (dwr_off wr + foff)).
  { intros wr ch foff Hin Hf1 Hf2; eapply region_disj_load_store_other; [exact Hst|].
    apply region_disj_sym; eapply region_disj_sub; [exact (Hdwr wr Hin) | lia | lia | lia | lia]. }
  assert (Hld_wf : forall wf ch foff, In wf (dw_frees w) -> 0 <= foff -> foff + size_chunk ch <= list_item_size ->
            Mem.load ch m' (dwr_b wf) (dwr_off wf + foff) = Mem.load ch m (dwr_b wf) (dwr_off wf + foff)).
  { intros wf ch foff Hin Hf1 Hf2; eapply region_disj_load_store_other; [exact Hst|].
    apply region_disj_sym; eapply region_disj_sub; [exact (Hdwf wf Hin) | lia | lia | lia | lia]. }
  unfold gamma_dlist_world; split; [exact Hdisj | split; [|split; [|split; [|split]]]].
  - intros wl Hin; destruct (Hwl wl Hin) as [Hg Hl]; split.
    + eapply store_preserves_valid_dlist_geom; eassumption.
    + intro Hact; eapply store_disj_wl_preserves_links; [exact Hst | exact (Hdwl wl Hin) | exact (Hl Hact)].
  - intros wr Hin; eapply valid_list_hdr_store; [exact Hst | exact (Hwr wr Hin)].
  - intros wf Hin; eapply valid_item_region_store; [exact Hst | exact (Hwf wf Hin)].
  - destruct (dl_phase dls); try exact Hph.
    + destruct Hph as [wr [Hfw [Ha [Hb [Hc Hd]]]]]; destruct (find_wr_in _ _ _ Hfw) as [Hinw _].
      exists wr; split; [exact Hfw | split; [|split; [|split]]].
      * intro H; rewrite Hld_wr by (try exact Hinw; try rewrite size_chunk_mptr; unfold list_off_idx, list_hdr_size; lia); exact (Ha H).
      * intro H; replace (dwr_off wr + list_off_sent + item_off_next) with (dwr_off wr + 24) by (unfold list_off_sent, item_off_next; lia);
        rewrite Hld_wr by (try exact Hinw; try rewrite size_chunk_mptr; unfold list_hdr_size; lia);
        replace (dwr_off wr + 24) with (dwr_off wr + list_off_sent + item_off_next) by (unfold list_off_sent, item_off_next; lia); exact (Hb H).
      * intro H; replace (dwr_off wr + list_off_sent + item_off_prev) with (dwr_off wr + 32) by (unfold list_off_sent, item_off_prev; lia);
        rewrite Hld_wr by (try exact Hinw; try rewrite size_chunk_mptr; unfold list_hdr_size; lia);
        replace (dwr_off wr + 32) with (dwr_off wr + list_off_sent + item_off_prev) by (unfold list_off_sent, item_off_prev; lia); exact (Hc H).
      * intro H; rewrite Hld_wr by (try exact Hinw; simpl; unfold list_off_num, list_hdr_size; lia); exact (Hd H).
    + destruct Hph as [wl [wf [k [Hfw [Hff [Hhi [Hk [Hpvs [Hnvs [[idx_nd [Hi Hli]] [[n_i [Hln Hnu]] [Hwn [Hwp Hring]]]]]]]]]]]]].
      destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (find_wr_in _ _ _ Hff) as [Hinfw _].
      exists wl, wf, k; split; [exact Hfw | split; [exact Hff | split; [exact Hhi | split; [exact Hk | split; [exact Hpvs | split; [exact Hnvs | split; [|split; [|split; [|split]]]]]]]]].
      * exists idx_nd; split; [exact Hi | rewrite Hld_wl by (try exact Hinw; try rewrite size_chunk_mptr; unfold list_off_idx, list_hdr_size; lia); exact Hli].
      * exists n_i; split; [rewrite Hld_wl by (try exact Hinw; simpl; unfold list_off_num, list_hdr_size; lia); exact Hln | exact Hnu].
      * intro H; simpl; rewrite Hld_wf by (try exact Hinfw; try rewrite size_chunk_mptr; unfold item_off_next, list_item_size; lia); exact (Hwn H).
      * intro H; simpl; rewrite Hld_wf by (try exact Hinfw; try rewrite size_chunk_mptr; unfold item_off_prev, list_item_size; lia); exact (Hwp H).
      * intros i Hi'; destruct (Hring i Hi') as [H1 H2];
        split; [rewrite (Hld_nd wl) by (try exact Hinw; try (apply nth_In; exact Hi'); try rewrite size_chunk_mptr; unfold item_off_next, list_item_size; lia); exact H1
               |rewrite (Hld_nd wl) by (try exact Hinw; try (apply nth_In; exact Hi'); try rewrite size_chunk_mptr; unfold item_off_prev, list_item_size; lia); exact H2].
    + destruct Hph as [wl [k [Hfw [Hk [Hivs [Hpvs [Hnvs [[idx_nd [Hi [Hne Hli]]] [[n_i [Hln Hnu]] [Hic Hring]]]]]]]]]].
      destruct (find_wl_in _ _ _ Hfw) as [Hinw _].
      exists wl, k; split; [exact Hfw | split; [exact Hk | split; [exact Hivs | split; [exact Hpvs | split; [exact Hnvs | split; [|split; [|split]]]]]]].
      * exists idx_nd; split; [exact Hi | split; [exact Hne | rewrite Hld_wl by (try exact Hinw; try rewrite size_chunk_mptr; unfold list_off_idx, list_hdr_size; lia); exact Hli]].
      * exists n_i; split; [rewrite Hld_wl by (try exact Hinw; simpl; unfold list_off_num, list_hdr_size; lia); exact Hln | exact Hnu].
      * intro H; destruct (Hic H) as [H1 H2];
        split; [rewrite (Hld_nd wl) by (try exact Hinw; try (apply nth_In; exact (proj2 Hk)); try rewrite size_chunk_mptr; unfold item_off_next, list_item_size; lia); exact H1
               |rewrite (Hld_nd wl) by (try exact Hinw; try (apply nth_In; exact (proj2 Hk)); try rewrite size_chunk_mptr; unfold item_off_prev, list_item_size; lia); exact H2].
      * intros i Hi' Hne'; destruct (Hring i Hi' Hne') as [H1 H2];
        split; [rewrite (Hld_nd wl) by (try exact Hinw; try (apply nth_In; exact Hi'); try rewrite size_chunk_mptr; unfold item_off_next, list_item_size; lia); exact H1
               |rewrite (Hld_nd wl) by (try exact Hinw; try (apply nth_In; exact Hi'); try rewrite size_chunk_mptr; unfold item_off_prev, list_item_size; lia); exact H2].
  - split; [exact Hdl | split; [exact Hda | split; [exact Hdr | split; [exact Hdf | split; [exact Hdn | split; [exact Hadj | split; [|split; [|split; [|exact Hfrm]]]]]]]]].
    + intros x lid Hin; destruct (Hidx x lid Hin) as [Hv [wl [idx_nd [Hfw [Hld Hpt]]]]]; destruct (find_wl_in _ _ _ Hfw) as [Hinw _].
      split; [exact Hv | exists wl, idx_nd; split; [exact Hfw | split; [rewrite Hld_wl by (try exact Hinw; try rewrite size_chunk_mptr; unfold list_off_idx, list_hdr_size; lia); exact Hld | exact Hpt]]].
    + intros x lid d Hin; destruct (Hnum x lid d Hin) as [Hv [Hd [wl [n_i [Hfw [Hld [Hbd Hpt]]]]]]]; destruct (find_wl_in _ _ _ Hfw) as [Hinw _].
      split; [exact Hv | split; [exact Hd | exists wl, n_i; split; [exact Hfw | split; [rewrite Hld_wl by (try exact Hinw; simpl; unfold list_off_num, list_hdr_size; lia); exact Hld | split; [exact Hbd | exact Hpt]]]]].
    + intros x av Hin; destruct (Hnuma x av Hin) as [Hv [Hav [lid [wl [n_i [Hfw [Hpt1 [Hld Hpt2]]]]]]]]; destruct (find_wl_in _ _ _ Hfw) as [Hinw _].
      split; [exact Hv | split; [exact Hav | exists lid, wl, n_i; split; [exact Hfw | split; [exact Hpt1 | split; [rewrite Hld_wl by (try exact Hinw; simpl; unfold list_off_num, list_hdr_size; lia); exact Hld | exact Hpt2]]]]].
Qed.

Lemma expr_is_zero_u32_eval : forall ge e0 le m e v,
  expr_is_zero_u32 e = true ->
  Clight.eval_expr ge e0 le m (to_clight_expr e) v ->
  v = Vint Int.zero.
Proof.
  intros ge e0 le m e v Hz Hev; destruct e; simpl in Hz; try discriminate.
  destruct v0; try discriminate; destruct ty as [|sz sg vol| | | | | | |]; try discriminate; destruct sz, sg, vol; try discriminate;
  simpl in Hev; inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); reflexivity.
Qed.

(* Helper: promote DPInit raw list rid -> valid_dlist with xs = nil, hi = 0 *)
Lemma promote_dpinit_world : forall bs le m dls w rid wr,
  gamma_dlist_world bs le m (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls)
    (dl_frees dls) (dl_nodes dls) (dl_adj dls) (dl_idx_vars dls) (dl_num_vars dls)
    (dl_num_alias dls) (dl_frames dls) (DPInit rid true true true true)) w ->
  find_wr rid (dw_raws w) = Some wr ->
  gamma_dlist_state bs le m
    (mk_dlist_state
       (flat_map (fun x => if Z.eqb (dre_id x) rid then [mk_dl_list_entry rid (dre_var x) (dre_off x) 0 false] else nil) (dl_raws dls) ++ dl_lists dls)
       (dl_aliases dls)
       (filter (fun x => negb (Z.eqb (dre_id x) rid)) (dl_raws dls))
       (dl_frees dls) (dl_nodes dls) (dl_adj dls) (dl_idx_vars dls)
       (dl_num_vars dls) (dl_num_alias dls) (dl_frames dls) DPNone).
Proof.
  intros bs le m dls w rid wr
    [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [Hnuma Hfrm]]]]]]]]]]]]]] Hfw.
  simpl in Hph, Hwl; destruct Hph as [wr0 [Hfw0 [Ha [Hb [Hc Hd]]]]].
  rewrite Hfw in Hfw0; injection Hfw0 as <-.
  destruct (find_wr_in _ _ _ Hfw) as [Hinwr Hidwr].
  set (wl_new := mk_dl_world_list rid (dwr_b wr) (dwr_off wr) nil 0).
  set (w' := mk_dlist_world (wl_new :: dw_lists w) (filter (fun r => negb (Z.eqb (dwr_id r) rid)) (dw_raws w)) (dw_frees w)).
  assert (Hnin_wl : ~ In rid (map dwl_id (dw_lists w))).
  { intro Hin; apply in_map_iff in Hin; destruct Hin as [wl [Ewl Hinl]].
    destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj)))))) wl wr Hinl Hinwr) as [Hne _]; congruence. }
  assert (Hkeep_l : forall id wl, find_wl id (dw_lists w) = Some wl -> find_wl id (dw_lists w') = Some wl).
  { intros id wl Hf; destruct (find_wl_in _ _ _ Hf) as [Hinl Ewl].
    unfold w', find_wl; simpl; destruct (Z.eqb rid id) eqn:Eeq; [|exact Hf].
    apply Z.eqb_eq in Eeq; exfalso; apply Hnin_wl; apply in_map_iff; exists wl; split; congruence. }
  assert (Hkeep_r : forall id r0, id <> rid -> find_wr id (dw_raws w) = Some r0 -> find_wr id (dw_raws w') = Some r0).
  { intros id r0 Hne Hf; apply find_wr_filter_keep; [exact Hf|].
    destruct (find_wr_in _ _ _ Hf) as [_ E]; apply negb_true_iff, Z.eqb_neq; congruence. }
  pose proof (valid_dlist_init_ok bs m (dwr_b wr) (dwr_off wr) (Hwr wr Hinwr) (Ha eq_refl) (Hb eq_refl) (Hc eq_refl) (Hd eq_refl)) as Hvd_new.
  exists w'; unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase dw_lists dw_raws dw_frees].
  split; [|split; [|split; [|split; [|split]]]].
  - unfold world_disj_ok; cbn [dw_lists dw_raws dw_frees].
    split; [simpl; constructor; [exact Hnin_wl | exact (proj1 Hdisj)]|].
    split; [apply nodup_filter_map; exact (proj1 (proj2 Hdisj))|].
    split; [exact (proj1 (proj2 (proj2 Hdisj)))|].
    split; [|split; [|split; [|split; [|split]]]].
    + intros w1 w2 [<- | H1] [<- | H2] Hne; simpl in *; try congruence.
      * destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj)))))) w2 wr H2 Hinwr) as [_ [H1' H2']].
        split; [split; [apply region_disj_sym; exact H1' | intros ? []]
               |intros nd Hnd; split; [apply region_disj_sym; exact (H2' nd Hnd) | intros ? []]].
      * destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj)))))) w1 wr H1 Hinwr) as [_ Hdr'].
        split; [exact Hdr' | intros ? []].
      * exact (proj1 (proj2 (proj2 (proj2 Hdisj))) w1 w2 H1 H2 Hne).
    + intros r1 r2 H1 H2 Hne; apply filter_In in H1; apply filter_In in H2;
      exact (proj1 (proj2 (proj2 (proj2 (proj2 Hdisj)))) r1 r2 (proj1 H1) (proj1 H2) Hne).
    + exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj)))))).
    + intros wl r0 [<- | H1] H2; apply filter_In in H2; destruct H2 as [H2 Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
      * simpl; split; [congruence | split; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hdisj)))) wr r0 Hinwr H2 ltac:(congruence)) | intros ? []]].
      * exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj)))))) wl r0 H1 H2).
    + intros wl f0 [<- | H1] H2.
      * simpl; split; [exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wr f0 Hinwr H2) | intros ? []].
      * exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wl f0 H1 H2).
    + intros r0 f0 H1 H2; apply filter_In in H1;
      exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) r0 f0 (proj1 H1) H2).
  - intros wl [<- | Hin]; [split; [exact (proj1 Hvd_new) | intros _; exact (proj2 Hvd_new)]|].
    destruct (Hwl wl Hin) as [Hg Hl]; split; [exact Hg | intros _; exact (Hl ltac:(discriminate))].
  - intros r0 Hin; apply filter_In in Hin; exact (Hwr r0 (proj1 Hin)).
  - exact Hwf.
  - exact I.
  - split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]].
    + intros e Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold].
      * apply in_flat_map in Hnew; destruct Hnew as [r0 [Hinr He]].
        destruct (Z.eqb (dre_id r0) rid) eqn:Eid; [|contradiction]; apply Z.eqb_eq in Eid.
        destruct He as [<- | []]; destruct (Hdr r0 Hinr) as [Hv [Ho [wr1 [o [Hfw1 [Hpt Ho1]]]]]].
        rewrite Eid, Hfw in Hfw1; injection Hfw1 as <-.
        simpl; split; [exact Hv | split; [exact Ho | exists wl_new, o; unfold find_wl; simpl; rewrite Z.eqb_refl]].
        repeat split; try assumption; try (unfold u32_max; lia); discriminate.
      * destruct (Hdl e Hold) as [Hv [Ho [wl [o [Hf Hrest]]]]]; split; [exact Hv | split; [exact Ho | exists wl, o; split; [apply Hkeep_l; exact Hf | exact Hrest]]].
    + intros a Hin; destruct (Hda a Hin) as [Hv [lid [wl [Hinl [Hf Hrest]]]]]; split; [exact Hv | exists lid, wl; split; [exact Hinl | split; [apply Hkeep_l; exact Hf | exact Hrest]]].
    + intros r0 Hin; apply filter_In in Hin; destruct Hin as [Hinr Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
      destruct (Hdr r0 Hinr) as [Hv [Ho [wr1 [o [Hf Hrest]]]]]; split; [exact Hv | split; [exact Ho | exists wr1, o; split; [apply Hkeep_r; assumption | exact Hrest]]].
    + exact Hdf.
    + intros nv Hin; destruct (Hdn nv Hin) as [Hv [lid [wl [nd [Hinl [Hf Hrest]]]]]]; split; [exact Hv | exists lid, wl, nd; split; [exact Hinl | split; [apply Hkeep_l; exact Hf | exact Hrest]]].
    + intros lid pv nv Hin; destruct (Hadj lid pv nv Hin) as [Hp [Hn [wl [k [Hf Hrest]]]]]; split; [exact Hp | split; [exact Hn | exists wl, k; split; [apply Hkeep_l; exact Hf | exact Hrest]]].
    + intros v lid Hin; destruct (Hidx v lid Hin) as [Hv [wl [idx_nd [Hf Hrest]]]]; split; [exact Hv | exists wl, idx_nd; split; [apply Hkeep_l; exact Hf | exact Hrest]].
    + intros v lid d Hin; destruct (Hnum v lid d Hin) as [Hv [Hdlta [wl [n_i [Hf Hrest]]]]]; split; [exact Hv | split; [exact Hdlta | exists wl, n_i; split; [apply Hkeep_l; exact Hf | exact Hrest]]].
    + intros v av Hin; destruct (Hnuma v av Hin) as [Hv [Hav [lid [wl [n_i [Hf Hrest]]]]]]; split; [exact Hv | split; [exact Hav | exists lid, wl, n_i; split; [apply Hkeep_l; exact Hf | exact Hrest]]].
    + intros v lo hi Hin; destruct (Hfrm v lo hi Hin) as [Hv [Hlo [b [Hpt [Fl [Fr Ff]]]]]].
      split; [exact Hv | split; [exact Hlo | exists b; split; [exact Hpt | split; [|split; [|exact Ff]]]]].
      * intros wl [<- | Hinl]; [simpl; split; [exact (Fr wr Hinwr) | intros ? []] | exact (Fl wl Hinl)].
      * intros r0 Hinr; apply filter_In in Hinr; exact (Fr r0 (proj1 Hinr)).
Qed.

(* Helper: promote DPInsert lid fid (all 5 flags true) -> DPNone with ring_insert_after *)
Lemma promote_dpinsert_world : forall bs le m dls w lid fid pvs nvs,
  gamma_dlist_world bs le m (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls)
    (dl_frees dls) (dl_nodes dls) nil (dl_idx_vars dls) nil nil
    (dl_frames dls) (DPInsert lid fid pvs nvs true true true true true)) w ->
  gamma_dlist_state bs le m
    (mk_dlist_state
       (map (fun e => if Z.eqb (dle_id e) lid then mk_dl_list_entry (dle_id e) (dle_var e) (dle_off e) (Z.min (dle_hi e + 1) u32_max) true else e) (dl_lists dls))
       (dl_aliases dls) (dl_raws dls)
       (filter (fun x => negb (Z.eqb (dfe_id x) fid)) (dl_frees dls))
       (dl_nodes dls) nil (dl_idx_vars dls) nil nil (dl_frames dls) DPNone).
Proof.
  intros bs le m dls w lid fid pvs nvs
    [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [_ [Hidx [_ [_ Hfrm]]]]]]]]]]]]]].
  simpl in Hph, Hwl.
  destruct Hph as [wl [wf [k [Hfw [Hff [Hhi_lt [Hk [_ [_ [Hidx0 [Hnum0 [Hwnxt [Hwprv Hring]]]]]]]]]]]]].
  destruct (find_wl_in _ _ _ Hfw) as [Hinwl Hidwl]; destruct (find_wr_in _ _ _ Hff) as [Hinwf Hidwf].
  destruct (Hwl wl Hinwl) as [Hgeom _].
  set (new_nd := (dwr_b wf, dwr_off wf)).
  set (xs' := firstn k (dwl_xs wl) ++ new_nd :: skipn k (dwl_xs wl)).
  set (wl' := mk_dl_world_list (dwl_id wl) (dwl_b wl) (dwl_off wl) xs' (dwl_hi wl + 1)).
  assert (Hdisj_wf_wl : wl_disj_reg wl (dwr_b wf) (dwr_off wf) list_item_size)
    by (exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wl wf Hinwl Hinwf)).
  assert (Hvd' : valid_dlist bs m (dwl_b wl) (dwl_off wl) xs' (dwl_hi wl + 1)).
  { eapply valid_dlist_insert_ok; [exact Hgeom | exact Hhi_lt | exact (Hwf wf Hinwf) | exact (proj1 Hdisj_wf_wl) | | exact Hk | exact Hidx0 | exact Hnum0 | exact (Hwnxt eq_refl) | exact (Hwprv eq_refl) |].
    - intros nd [<- | Hinxs].
      + unfold new_nd; simpl; apply region_disj_sym; eapply region_disj_sub; [exact (proj1 Hdisj_wf_wl) | unfold list_off_sent, list_hdr_size, list_item_size; lia | unfold list_off_sent, list_hdr_size, list_item_size; lia | lia | lia].
      + apply region_disj_sym; exact (proj2 Hdisj_wf_wl nd Hinxs).
    - intros i Hi; exact (Hring i Hi). }
  set (upd_wl := fun x => if Z.eqb (dwl_id x) lid then wl' else x).
  set (w' := mk_dlist_world (map upd_wl (dw_lists w)) (dw_raws w) (filter (fun x => negb (Z.eqb (dwr_id x) fid)) (dw_frees w))).
  assert (Hupd_id : forall x, dwl_id (upd_wl x) = dwl_id x).
  { intro x; unfold upd_wl; destruct (Z.eqb (dwl_id x) lid) eqn:E; [apply Z.eqb_eq in E; simpl; congruence | reflexivity]. }
  assert (Hmap_id : map dwl_id (map upd_wl (dw_lists w)) = map dwl_id (dw_lists w)).
  { rewrite map_map; apply map_ext; exact Hupd_id. }
  assert (Hfind_l : forall id x, find_wl id (dw_lists w) = Some x -> find_wl id (dw_lists w') = Some (upd_wl x)).
  { intros id x Hf; destruct (find_wl_in _ _ _ Hf) as [Hinx Eidx].
    replace id with (dwl_id (upd_wl x)) by (rewrite Hupd_id; exact Eidx).
    apply find_wl_of_in; [unfold w'; simpl; rewrite Hmap_id; exact (proj1 Hdisj) | unfold w'; simpl; apply in_map; exact Hinx]. }
  assert (Hxs'_in : forall nd, In nd xs' -> nd = new_nd \/ In nd (dwl_xs wl)).
  { intros nd Hin; unfold xs' in Hin; rewrite in_app_iff in Hin; simpl in Hin.
    pose proof (firstn_skipn k (dwl_xs wl)) as Hfs; destruct Hin as [H1 | [<- | H2]].
    - right; rewrite <- Hfs, in_app_iff; left; exact H1.
    - left; reflexivity.
    - right; rewrite <- Hfs, in_app_iff; right; exact H2. }
  assert (Hxs_sub : forall nd, In nd (dwl_xs wl) -> In nd xs').
  { intros nd Hin; unfold xs'; pose proof (firstn_skipn k (dwl_xs wl)) as Hfs; rewrite <- Hfs, in_app_iff in Hin.
    rewrite in_app_iff; simpl; destruct Hin; [left | right; right]; assumption. }
  assert (Hxs'_ne : xs' <> nil).
  { unfold xs'; intro H; apply app_eq_nil in H; destruct H as [_ H]; discriminate H. }
  exists w'; unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase dw_lists dw_raws dw_frees].
  split; [|split; [|split; [exact Hwr | split; [|split; [exact I|]]]]].
  - unfold world_disj_ok, w'; cbn [dw_lists dw_raws dw_frees]; rewrite Hmap_id.
    split; [exact (proj1 Hdisj) | split; [exact (proj1 (proj2 Hdisj)) | split; [apply nodup_filter_map; exact (proj1 (proj2 (proj2 Hdisj))) | split; [|split; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hdisj))))) | split; [|split; [|split]]]]]]].
    + intros w1 w2 H1 H2 Hne; apply in_map_iff in H1; destruct H1 as [x1 [<- Hx1]]; apply in_map_iff in H2; destruct H2 as [x2 [<- Hx2]].
      rewrite !Hupd_id in Hne; unfold upd_wl.
      destruct (Z.eqb (dwl_id x1) lid) eqn:E1; destruct (Z.eqb (dwl_id x2) lid) eqn:E2;
      try (apply Z.eqb_eq in E1; apply Z.eqb_eq in E2; congruence).
      * apply Z.eqb_eq in E1; assert (x1 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hx1 | exact E1 | exact Hinwl | exact Hidwl]); subst x1.
        pose proof (proj1 (proj2 (proj2 (proj2 Hdisj))) wl x2 Hinwl Hx2 Hne) as [[Ha Hb] Hc].
        pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) x2 wf Hx2 Hinwf) as [Hd He].
        split; [split; [exact Ha | intros nd Hnd; destruct (Hxs'_in nd Hnd) as [-> | Ho]; [apply region_disj_sym; exact Hd | exact (Hb nd Ho)]]
               |intros nd2 Hnd2; split; [exact (proj1 (Hc nd2 Hnd2)) | intros nd1 Hnd1; destruct (Hxs'_in nd1 Hnd1) as [-> | Ho]; [apply region_disj_sym; exact (He nd2 Hnd2) | exact (proj2 (Hc nd2 Hnd2) nd1 Ho)]]].
      * apply Z.eqb_eq in E2; assert (x2 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hx2 | exact E2 | exact Hinwl | exact Hidwl]); subst x2.
        pose proof (proj1 (proj2 (proj2 (proj2 Hdisj))) x1 wl Hx1 Hinwl Hne) as [Ha Hb].
        pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) x1 wf Hx1 Hinwf) as Hc.
        split; [exact Ha | intros nd2 Hnd2; destruct (Hxs'_in nd2 Hnd2) as [-> | Ho]; [exact Hc | exact (Hb nd2 Ho)]].
      * exact (proj1 (proj2 (proj2 (proj2 Hdisj))) x1 x2 Hx1 Hx2 Hne).
    + intros f1 f2 H1 H2 Hne; apply filter_In in H1; apply filter_In in H2;
      exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))) f1 f2 (proj1 H1) (proj1 H2) Hne).
    + intros w1 r0 H1 H2; apply in_map_iff in H1; destruct H1 as [x1 [<- Hx1]]; unfold upd_wl.
      destruct (Z.eqb (dwl_id x1) lid) eqn:E1; [|exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj)))))) x1 r0 Hx1 H2)].
      apply Z.eqb_eq in E1; assert (x1 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hx1 | exact E1 | exact Hinwl | exact Hidwl]); subst x1.
      destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj)))))) wl r0 Hinwl H2) as [Hne [Ha Hb]].
      split; [exact Hne | split; [exact Ha | intros nd Hnd; destruct (Hxs'_in nd Hnd) as [-> | Ho];
        [apply region_disj_sym; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) r0 wf H2 Hinwf) | exact (Hb nd Ho)]]].
    + intros w1 f0 H1 H2; apply in_map_iff in H1; destruct H1 as [x1 [<- Hx1]]; apply filter_In in H2; destruct H2 as [H2 Hnef]; apply negb_true_iff, Z.eqb_neq in Hnef; unfold upd_wl.
      destruct (Z.eqb (dwl_id x1) lid) eqn:E1; [|exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) x1 f0 Hx1 H2)].
      apply Z.eqb_eq in E1; assert (x1 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hx1 | exact E1 | exact Hinwl | exact Hidwl]); subst x1.
      destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wl f0 Hinwl H2) as [Ha Hb].
      split; [exact Ha | intros nd Hnd; destruct (Hxs'_in nd Hnd) as [-> | Ho];
        [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))) wf f0 Hinwf H2 ltac:(congruence)) | exact (Hb nd Ho)]].
    + intros r0 f0 H1 H2; apply filter_In in H2;
      exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) r0 f0 H1 (proj1 H2)).
  - intros w1 Hin; apply in_map_iff in Hin; destruct Hin as [x1 [<- Hx1]]; unfold upd_wl.
    destruct (Z.eqb (dwl_id x1) lid) eqn:E1.
    + apply Z.eqb_eq in E1; assert (x1 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hx1 | exact E1 | exact Hinwl | exact Hidwl]); subst x1.
      split; [exact (proj1 Hvd') | intros _; exact (proj2 Hvd')].
    + apply Z.eqb_neq in E1; destruct (Hwl x1 Hx1) as [Hg Hl]; split; [exact Hg | intros _; exact (Hl ltac:(simpl; congruence))].
  - intros f0 Hin; apply filter_In in Hin; exact (Hwf f0 (proj1 Hin)).
  - split; [|split; [|split; [exact Hdr | split; [|split; [|split; [intros ? ? ? [] | split; [|split; [intros ? ? ? [] | split; [intros ? ? [] |]]]]]]]]].
    + intros e Hin; apply in_map_iff in Hin; destruct Hin as [e0 [<- Hine]].
      destruct (Hdl e0 Hine) as [Hv [Ho [wl0 [o [Hfw0 [Hpt [Ho0 [Hh1 [Hh2 Hne]]]]]]]]].
      destruct (Z.eqb (dle_id e0) lid) eqn:Elid.
      * apply Z.eqb_eq in Elid; destruct (find_wl_in _ _ _ Hfw0) as [Hin0 Hid0].
        assert (wl0 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hin0 | congruence | exact Hinwl | exact Hidwl]); subst wl0.
        pose proof (Hfind_l (dle_id e0) wl Hfw0) as Hfw'; unfold upd_wl in Hfw'; rewrite Hidwl, Z.eqb_refl in Hfw'.
        unfold wl'; simpl; split; [exact Hv | split; [exact Ho | exists wl', o; split; [exact Hfw' | split; [exact Hpt | split; [exact Ho0 | unfold wl'; simpl; split; [lia | split; [lia | intros _; exact Hxs'_ne]]]]]]].
      * pose proof (Hfind_l (dle_id e0) wl0 Hfw0) as Hfw'; unfold upd_wl in Hfw'; destruct (find_wl_in _ _ _ Hfw0) as [_ Hid0]; rewrite Hid0, Elid in Hfw'.
        split; [exact Hv | split; [exact Ho | exists wl0, o; split; [exact Hfw' | split; [exact Hpt | split; [exact Ho0 | split; [exact Hh1 | split; [exact Hh2 | exact Hne]]]]]]].
    + intros a Hin; destruct (Hda a Hin) as [Hv [l0 [wl0 [Hinl [Hfw0 [Hpt Hne]]]]]].
      pose proof (Hfind_l l0 wl0 Hfw0) as Hfw'; destruct (find_wl_in _ _ _ Hfw0) as [Hin0 Hid0].
      split; [exact Hv | exists l0, (upd_wl wl0); split; [exact Hinl | split; [exact Hfw' | unfold upd_wl; destruct (Z.eqb (dwl_id wl0) lid) eqn:El; [|split; [exact Hpt | exact Hne]]]]].
      apply Z.eqb_eq in El; assert (wl0 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hin0 | exact El | exact Hinwl | exact Hidwl]); subst wl0;
      simpl; split; [exact Hpt | intros _; exact Hxs'_ne].
    + intros f0 Hin; apply filter_In in Hin; destruct Hin as [Hinf Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
      destruct (Hdf f0 Hinf) as [Hv [Ho [wf0 [o [Hfw0 Hrest]]]]]; split; [exact Hv | split; [exact Ho | exists wf0, o; split; [|exact Hrest]]].
      apply find_wr_filter_keep; [exact Hfw0 | destruct (find_wr_in _ _ _ Hfw0) as [_ E]; apply negb_true_iff, Z.eqb_neq; congruence].
    + intros nv Hin; destruct (Hdn nv Hin) as [Hv [l0 [wl0 [nd [Hinl [Hfw0 [Hinr [Hpt1 Hpt2]]]]]]]].
      pose proof (Hfind_l l0 wl0 Hfw0) as Hfw'; destruct (find_wl_in _ _ _ Hfw0) as [Hin0 Hid0].
      split; [exact Hv | exists l0, (upd_wl wl0), nd; split; [exact Hinl | split; [exact Hfw' | unfold upd_wl; destruct (Z.eqb (dwl_id wl0) lid) eqn:El; [|split; [exact Hinr | split; [exact Hpt1 | exact Hpt2]]]]]].
      apply Z.eqb_eq in El; assert (wl0 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hin0 | exact El | exact Hinwl | exact Hidwl]); subst wl0;
      simpl; split; [|split; [exact Hpt1 | exact Hpt2]]; destruct (dnv_non_sent nv); [exact (Hxs_sub nd Hinr) | destruct Hinr as [-> | Hr]; [left; reflexivity | right; exact (Hxs_sub nd Hr)]].
    + intros v l0 Hin; destruct (Hidx v l0 Hin) as [Hv [wl0 [idx_nd [Hfw0 [Hld Hpt]]]]].
      pose proof (Hfind_l l0 wl0 Hfw0) as Hfw'; destruct (find_wl_in _ _ _ Hfw0) as [Hin0 Hid0].
      split; [exact Hv | exists (upd_wl wl0), idx_nd; split; [exact Hfw' | unfold upd_wl; destruct (Z.eqb (dwl_id wl0) lid) eqn:El; [|split; [exact Hld | exact Hpt]]]].
      apply Z.eqb_eq in El; assert (wl0 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hin0 | exact El | exact Hinwl | exact Hidwl]); subst wl0;
      simpl; split; [exact Hld | exact Hpt].
    + intros v lo hi Hin; destruct (Hfrm v lo hi Hin) as [Hv [Hlo [b [Hpt [Fl [Fr Ff]]]]]].
      split; [exact Hv | split; [exact Hlo | exists b; split; [exact Hpt | split; [|split; [exact Fr|]]]]].
      * intros w1 H1; apply in_map_iff in H1; destruct H1 as [x1 [<- Hx1]]; unfold upd_wl; destruct (Z.eqb (dwl_id x1) lid) eqn:El; [|exact (Fl x1 Hx1)].
        apply Z.eqb_eq in El; assert (x1 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hx1 | exact El | exact Hinwl | exact Hidwl]); subst x1.
        destruct (Fl wl Hinwl) as [Ha Hb]; split; [exact Ha | intros nd Hnd; destruct (Hxs'_in nd Hnd) as [-> | Ho]; [exact (Ff wf Hinwf) | exact (Hb nd Ho)]].
      * intros f0 H1; apply filter_In in H1; exact (Ff f0 (proj1 H1)).
Qed.

(* Helper: promote DPRemove lid (wnprv=wpnxt=isafe=wnum=true) -> DPNone with ring_remove_at *)
Lemma promote_dpremove_world : forall bs le m dls w lid ivs pvs nvs iclr,
  gamma_dlist_world bs le m (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls)
    (dl_frees dls) nil nil nil nil nil
    (dl_frames dls) (DPRemove lid ivs pvs nvs true true true iclr true)) w ->
  gamma_dlist_state bs le m
    (mk_dlist_state
       (map (fun x => if Z.eqb (dle_id x) lid then mk_dl_list_entry (dle_id x) (dle_var x) (dle_off x) (dle_hi x) false else x) (dl_lists dls))
       (map (fun a => if z_in_list lid (dla_lids a) then mk_dl_list_alias (dla_var a) (dla_lids a) false else a) (dl_aliases dls))
       (dl_raws dls) (dl_frees dls) nil nil nil nil nil (dl_frames dls) DPNone).
Proof.
  intros bs le m dls w lid ivs pvs nvs iclr
    [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [_ [_ [_ [_ [_ Hfrm]]]]]]]]]]]]]].
  simpl in Hph, Hwl.
  destruct Hph as [wl [k [Hfw [Hk [_ [_ [_ [[idx_nd [Hi [Hne Hli]]] [Hnum0 [_ Hring]]]]]]]]]].
  destruct (find_wl_in _ _ _ Hfw) as [Hinwl Hidwl]; destruct (Hwl wl Hinwl) as [Hgeom _].
  set (xs' := ring_remove_at (dwl_xs wl) (k - 1)).
  set (wl' := mk_dl_world_list (dwl_id wl) (dwl_b wl) (dwl_off wl) xs' (dwl_hi wl)).
  assert (Hvd' : valid_dlist bs m (dwl_b wl) (dwl_off wl) xs' (dwl_hi wl)).
  { destruct (valid_dlist_remove_ok bs m (dwl_b wl) (dwl_off wl) (dwl_xs wl) (dwl_hi wl) k Hgeom Hk) as [Hok _];
    [exists idx_nd; split; [exact Hi | split; [exact (Hne eq_refl) | exact Hli]]
    |exact Hnum0
    |intros i Hi' Hnek; exact (Hring i Hi' Hnek)
    |exact Hok]. }
  assert (Hxs'_sub : forall nd, In nd xs' -> In nd (dwl_xs wl)).
  { intros nd Hin; unfold xs' in Hin; destruct Hgeom as [_ [Hnd _]].
    assert (Hring_eq : (dwl_b wl, dwl_off wl + list_off_sent) :: ring_remove_at (dwl_xs wl) (k - 1) =
                       ring_remove_at ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) k)
      by (symmetry; apply ring_remove_at_hd; lia).
    assert (Hinr : In nd (ring_remove_at ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) k))
      by (rewrite <- Hring_eq; right; exact Hin).
    apply (ring_remove_at_in ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) k (dwl_b wl, dwl_off wl + list_off_sent) nd (proj2 Hk) Hnd) in Hinr.
    destruct Hinr as [[Heq | Ho] _]; [|exact Ho].
    exfalso; pose proof (ring_remove_at_nodup ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) k (proj2 Hk) Hnd) as Hnd'.
    rewrite <- Hring_eq in Hnd'; inversion Hnd' as [|? ? Hns _]; subst; exact (Hns Hin). }
  set (upd_wl := fun x => if Z.eqb (dwl_id x) lid then wl' else x).
  set (w' := mk_dlist_world (map upd_wl (dw_lists w)) (dw_raws w) (dw_frees w)).
  assert (Hupd_id : forall x, dwl_id (upd_wl x) = dwl_id x).
  { intro x; unfold upd_wl; destruct (Z.eqb (dwl_id x) lid) eqn:E; [apply Z.eqb_eq in E; simpl; congruence | reflexivity]. }
  assert (Hmap_id : map dwl_id (map upd_wl (dw_lists w)) = map dwl_id (dw_lists w))
    by (rewrite map_map; apply map_ext; exact Hupd_id).
  assert (Hfind_l : forall id x, find_wl id (dw_lists w) = Some x -> find_wl id (dw_lists w') = Some (upd_wl x)).
  { intros id x Hf; destruct (find_wl_in _ _ _ Hf) as [Hinx Eidx].
    replace id with (dwl_id (upd_wl x)) by (rewrite Hupd_id; exact Eidx).
    apply find_wl_of_in; [unfold w'; simpl; rewrite Hmap_id; exact (proj1 Hdisj) | unfold w'; simpl; apply in_map; exact Hinx]. }
  exists w'; unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase dw_lists dw_raws dw_frees].
  split; [|split; [|split; [exact Hwr | split; [exact Hwf | split; [exact I|]]]]].
  - unfold world_disj_ok, w'; cbn [dw_lists dw_raws dw_frees]; rewrite Hmap_id.
    split; [exact (proj1 Hdisj) | split; [exact (proj1 (proj2 Hdisj)) | split; [exact (proj1 (proj2 (proj2 Hdisj))) | split; [|split; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hdisj))))) | split; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj)))))) | split; [|split; [|exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))))]]]]]]]].
    + intros w1 w2 H1 H2 Hne12; apply in_map_iff in H1; destruct H1 as [x1 [<- Hx1]]; apply in_map_iff in H2; destruct H2 as [x2 [<- Hx2]].
      rewrite !Hupd_id in Hne12; unfold upd_wl; destruct (Z.eqb (dwl_id x1) lid) eqn:E1; destruct (Z.eqb (dwl_id x2) lid) eqn:E2;
      try (apply Z.eqb_eq in E1; apply Z.eqb_eq in E2; congruence).
      * apply Z.eqb_eq in E1; assert (x1 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hx1 | exact E1 | exact Hinwl | exact Hidwl]); subst x1.
        destruct (proj1 (proj2 (proj2 (proj2 Hdisj))) wl x2 Hinwl Hx2 Hne12) as [[Ha Hb] Hc].
        split; [split; [exact Ha | intros nd Hnd; exact (Hb nd (Hxs'_sub nd Hnd))]
               |intros nd2 Hnd2; split; [exact (proj1 (Hc nd2 Hnd2)) | intros nd1 Hnd1; exact (proj2 (Hc nd2 Hnd2) nd1 (Hxs'_sub nd1 Hnd1))]].
      * apply Z.eqb_eq in E2; assert (x2 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hx2 | exact E2 | exact Hinwl | exact Hidwl]); subst x2.
        destruct (proj1 (proj2 (proj2 (proj2 Hdisj))) x1 wl Hx1 Hinwl Hne12) as [Ha Hb].
        split; [exact Ha | intros nd2 Hnd2; exact (Hb nd2 (Hxs'_sub nd2 Hnd2))].
      * exact (proj1 (proj2 (proj2 (proj2 Hdisj))) x1 x2 Hx1 Hx2 Hne12).
    + intros w1 r0 H1 H2; apply in_map_iff in H1; destruct H1 as [x1 [<- Hx1]]; unfold upd_wl; destruct (Z.eqb (dwl_id x1) lid) eqn:E1;
      [|exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj)))))) x1 r0 Hx1 H2)].
      apply Z.eqb_eq in E1; assert (x1 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hx1 | exact E1 | exact Hinwl | exact Hidwl]); subst x1.
      destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj)))))) wl r0 Hinwl H2) as [Hne_lr [Ha Hb]].
      split; [exact Hne_lr | split; [exact Ha | intros nd Hnd; exact (Hb nd (Hxs'_sub nd Hnd))]].
    + intros w1 f0 H1 H2; apply in_map_iff in H1; destruct H1 as [x1 [<- Hx1]]; unfold upd_wl; destruct (Z.eqb (dwl_id x1) lid) eqn:E1;
      [|exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) x1 f0 Hx1 H2)].
      apply Z.eqb_eq in E1; assert (x1 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hx1 | exact E1 | exact Hinwl | exact Hidwl]); subst x1.
      destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hdisj))))))) wl f0 Hinwl H2) as [Ha Hb].
      split; [exact Ha | intros nd Hnd; exact (Hb nd (Hxs'_sub nd Hnd))].
  - intros w1 Hin; apply in_map_iff in Hin; destruct Hin as [x1 [<- Hx1]]; unfold upd_wl; destruct (Z.eqb (dwl_id x1) lid) eqn:E1.
    + apply Z.eqb_eq in E1; assert (x1 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hx1 | exact E1 | exact Hinwl | exact Hidwl]); subst x1.
      split; [exact (proj1 Hvd') | intros _; exact (proj2 Hvd')].
    + apply Z.eqb_neq in E1; destruct (Hwl x1 Hx1) as [Hg Hl]; split; [exact Hg | intros _; exact (Hl ltac:(simpl; congruence))].
  - split; [|split; [|split; [exact Hdr | split; [exact Hdf | split; [intros ? [] | split; [intros ? ? ? [] | split; [intros ? ? [] | split; [intros ? ? ? [] | split; [intros ? ? [] |]]]]]]]]].
    + intros e Hin; apply in_map_iff in Hin; destruct Hin as [e0 [<- Hine]].
      destruct (Hdl e0 Hine) as [Hv [Ho [wl0 [o [Hfw0 [Hpt [Ho0 [Hh1 [Hh2 Hne_e]]]]]]]]].
      pose proof (Hfind_l (dle_id e0) wl0 Hfw0) as Hfw'; destruct (find_wl_in _ _ _ Hfw0) as [Hin0 Hid0].
      destruct (Z.eqb (dle_id e0) lid) eqn:Elid.
      * apply Z.eqb_eq in Elid; assert (wl0 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hin0 | congruence | exact Hinwl | exact Hidwl]); subst wl0.
        unfold upd_wl in Hfw'; rewrite Hidwl, Z.eqb_refl in Hfw'.
        simpl; split; [exact Hv | split; [exact Ho | exists wl', o; split; [exact Hfw' | split; [exact Hpt | split; [exact Ho0 | split; [exact Hh1 | split; [exact Hh2 | discriminate]]]]]]].
      * unfold upd_wl in Hfw'; rewrite Hid0, Elid in Hfw'.
        split; [exact Hv | split; [exact Ho | exists wl0, o; split; [exact Hfw' | split; [exact Hpt | split; [exact Ho0 | split; [exact Hh1 | split; [exact Hh2 | exact Hne_e]]]]]]].
    + intros a Hin; apply in_map_iff in Hin; destruct Hin as [a0 [<- Hina]].
      destruct (Hda a0 Hina) as [Hv [l0 [wl0 [Hinl [Hfw0 [Hpt Hne_a]]]]]].
      pose proof (Hfind_l l0 wl0 Hfw0) as Hfw'; destruct (find_wl_in _ _ _ Hfw0) as [Hin0 Hid0].
      destruct (z_in_list lid (dla_lids a0)) eqn:Ezl.
      * simpl; split; [exact Hv | exists l0, (upd_wl wl0); split; [exact Hinl | split; [exact Hfw' | split; [|discriminate]]]].
        unfold upd_wl; destruct (Z.eqb (dwl_id wl0) lid) eqn:El; [|exact Hpt].
        apply Z.eqb_eq in El; assert (wl0 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hin0 | exact El | exact Hinwl | exact Hidwl]); subst wl0; exact Hpt.
      * split; [exact Hv | exists l0, wl0; split; [exact Hinl | split; [|split; [exact Hpt | exact Hne_a]]]].
        unfold upd_wl in Hfw'; assert (Hne0 : dwl_id wl0 <> lid) by (intro; apply z_in_list_true_iff in Hinl; rewrite <- Hid0 in Hinl; congruence).
        rewrite (proj2 (Z.eqb_neq _ _) Hne0) in Hfw'; exact Hfw'.
    + intros v lo hi Hin; destruct (Hfrm v lo hi Hin) as [Hv [Hlo [b [Hpt [Fl [Fr Ff]]]]]].
      split; [exact Hv | split; [exact Hlo | exists b; split; [exact Hpt | split; [|split; [exact Fr | exact Ff]]]]].
      intros w1 H1; apply in_map_iff in H1; destruct H1 as [x1 [<- Hx1]]; unfold upd_wl; destruct (Z.eqb (dwl_id x1) lid) eqn:El; [|exact (Fl x1 Hx1)].
      apply Z.eqb_eq in El; assert (x1 = wl) by (eapply (find_wl_unique _ lid); [exact (proj1 Hdisj) | exact Hx1 | exact El | exact Hinwl | exact Hidwl]); subst x1.
      destruct (Fl wl Hinwl) as [Ha Hb]; split; [exact Ha | intros nd Hnd; exact (Hb nd (Hxs'_sub nd Hnd))].
Qed.
