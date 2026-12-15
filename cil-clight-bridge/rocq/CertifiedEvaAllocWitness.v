(** * CertifiedEvaAllocWitness: No-alloc soundness corollary and concrete
      non-vacuous positive witness demonstrating CFG reachability and CompCert
      3.18 memory/bounds safety across a CIAlloc prologue node into the body. *)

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
  CertifiedEvaRelChecker CertifiedEvaRelCheckerSound.

Import ListNotations.
Open Scope Z_scope.

Lemma check_cfg_fixpoint_rel_no_alloc_sound :
  forall fe ge e f init_st plans callees inv mb bs le0 m0 pc le m,
    mb_injective mb ->
    cfg_has_no_alloc f ->
    check_cfg_fixpoint_rel f init_st plans callees inv = VOk tt ->
    gamma_rel_state mb bs m0 le0 init_st ->
    mem_bounds_ok bs m0 ->
    cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
    (exists st,
       rel_inv_lookup inv pc = Some st /\
       gamma_rel_state mb bs m le st /\
       mem_bounds_ok bs m) /\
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
       exists b ofs m',
         vptr = Vptr b ofs /\
         Mem.valid_access m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Writable /\
         Mem.store (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) v_wr = Some m' /\
         mem_bounds_ok bs m') /\
    (forall scrut cases default_pc vs,
       In (mk_cfg_node pc (CISwitch scrut cases default_pc)) (cg_nodes f) ->
       Clight.eval_expr ge e le m (to_clight_expr scrut) vs ->
       exists k, Cop.sem_switch_arg vs (to_ctype (clight_typeof scrut)) = Some k).
Proof.
  intros fe ge e f init_st plans callees inv mb bs le0 m0 pc le m Hinj Hna Hchk Hg0 Hm0 Hreach.
  destruct (check_cfg_fixpoint_rel_inductive_gen false fe ge e f init_st plans callees inv mb bs le0 m0 pc le m
              Hinj Hchk Hg0 Hm0 (fun _ => Hna) (fun H => match H with end) Hreach)
    as [mb' [bs' [st [_ [Elu [[Hge [Hfs [Hrb Hdl]]] [Hmb [_ Heq]]]]]]]].
  destruct (Heq eq_refl) as [-> ->].
  unfold check_cfg_fixpoint_rel in Hchk.
  destruct (rel_inv_slots_supported inv &&
            ae_le (cg_entry_env f) (rs_env init_st) &&
            ae_le (rs_env init_st) (cg_entry_env f)); [|discriminate].
  unfold vbind in Hchk.
  destruct (check_rel_edge inv init_st (cg_entry f)) as [[]|]; [|discriminate].
  split; [exists st; split; [exact Elu | split; [split; [exact Hge | split; [exact Hfs | split; [exact Hrb | exact Hdl]]] | exact Hmb]]|].
  split; [|split].
  - intros dst ptr elem_ty next vptr Hin Hevp.
    pose proof (check_cfg_nodes_rel_in callees plans inv (cg_nodes f) _ Hchk Hin) as Hnd.
    unfold check_cfg_node_rel in Hnd; cbn [cn_pc cn_instr] in Hnd; rewrite Elu in Hnd; cbv zeta in Hnd.
    destruct (Z.gtb dst 0 && is_supported_mem_btype elem_ty &&
              rel_expr_ub_ok (rs_env st) (rs_rel st) ptr &&
              match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
              rel_ptr_access_ok (rs_env st) (rs_rel st) (rs_dl st) ptr elem_ty) eqn:Hgd; [|discriminate].
    repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[_ Hsup] _] _] Hacc].
    destruct (rel_ptr_access_ok_sound ge e le m mb bs (rs_env st) (rs_rel st) (rs_dl st) ptr elem_ty vptr
                Hmb Hge Hrb Hdl Hsup Hacc Hevp) as [b [ofs [Hv [_ Hvr]]]].
    destruct (Mem.valid_access_load m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Hvr) as [vl Hld].
    exists b, ofs, vl; split; [exact Hv | split; [exact Hvr | exact Hld]].
  - intros ptr rhs elem_ty next vptr v_wr Hin Hevp.
    pose proof (check_cfg_nodes_rel_in callees plans inv (cg_nodes f) _ Hchk Hin) as Hnd.
    unfold check_cfg_node_rel in Hnd; cbn [cn_pc cn_instr] in Hnd; rewrite Elu in Hnd; cbv zeta in Hnd.
    destruct (is_supported_mem_btype elem_ty &&
              rel_expr_ub_ok (rs_env st) (rs_rel st) ptr &&
              rel_expr_ub_ok (rs_env st) (rs_rel st) rhs &&
              match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
              rel_ptr_access_ok (rs_env st) (rs_rel st) (rs_dl st) ptr elem_ty &&
              av_le (rel_expr_eval_av (rs_env st) (rs_rel st) rhs) (av_of_loaded_btype elem_ty)) eqn:Hgd; [|discriminate].
    repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[[Hsup _] _] _] Hacc] _].
    destruct (rel_ptr_access_ok_sound ge e le m mb bs (rs_env st) (rs_rel st) (rs_dl st) ptr elem_ty vptr
                Hmb Hge Hrb Hdl Hsup Hacc Hevp) as [b [ofs [Hv [Hvw _]]]].
    destruct (Mem.valid_access_store m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) v_wr Hvw) as [m' Hst'].
    exists b, ofs, m'; split; [exact Hv | split; [exact Hvw | split; [exact Hst'|]]].
    destruct Hmb as [Hmax Hperm]; split; [exact Hmax | intros b0 o0 Ho0; eapply Mem.perm_store_1; [exact Hst' | apply Hperm; exact Ho0]].
  - intros scrut cases default_pc vs Hin Hevs.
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
    pose proof (abs_eval_expr_sound ge e le m mb bs (rs_env st) scrut vs (proj1 Hmb) Hge Hubs Hevs) as Hgv.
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
(* 5. Concrete non-vacuous positive witness across CIAlloc into CFG body     *)
(* ========================================================================= *)

Definition alloc_witness_u32 : btype := BTint BI32 BUnsigned false.

Definition alloc_witness_cfg : cfg_func :=
  mk_cfg_func 0 nil
    [ mk_cfg_node 0 (CIAlloc 1 1 64 4 1);
      mk_cfg_node 1 (CIStore (KETemp 1 (BTpointer alloc_witness_u32 false))
                             (KEConstInt 42 alloc_witness_u32) alloc_witness_u32 2);
      mk_cfg_node 2 (CILoad 2 (KETemp 1 (BTpointer alloc_witness_u32 false))
                            alloc_witness_u32 3);
      mk_cfg_node 3 (CIBoundsCheck 1 4 4);
      mk_cfg_node 4 CIReturnVoid ].

Definition alloc_witness_init : rel_state :=
  mk_rel_state nil nil empty_rel_bundle empty_dlist_state.

Definition alloc_witness_st1 : rel_state :=
  mk_rel_state [(1, AVPtr 1 0 0 64)] nil empty_rel_bundle empty_dlist_state.

Definition alloc_witness_st2 : rel_state :=
  mk_rel_state [(1, AVPtr 1 0 0 64)] nil empty_rel_bundle empty_dlist_state.

Definition alloc_witness_st3 : rel_state :=
  mk_rel_state [(2, AVUInt 0 u32_max); (1, AVPtr 1 0 0 64)] nil empty_rel_bundle empty_dlist_state.

Definition alloc_witness_inv : rel_inv_map :=
  [ (0, alloc_witness_init);
    (1, alloc_witness_st1);
    (2, alloc_witness_st2);
    (3, alloc_witness_st3);
    (4, alloc_witness_st3) ].

Theorem positive_witness_cialloc_checker_accepts :
  check_cfg_fixpoint_rel alloc_witness_cfg alloc_witness_init nil nil alloc_witness_inv = VOk tt.
Proof.
  vm_compute; reflexivity.
Qed.

Theorem positive_witness_cialloc_body_reachable_and_safe :
  forall fe ge e,
    let le0 := Maps.PTree.empty val in
    let m0 := Mem.empty in
    exists b1 m1 le1 m2 vl le2 bs3,
      Mem.alloc m0 0 64 = (m1, b1) /\
      le1 = Maps.PTree.set (pos_of_z 1) (Vptr b1 Ptrofs.zero) le0 /\
      cfg_reachable fe ge e alloc_witness_cfg (0, le0, m0) (1, le1, m1) /\
      Mem.valid_access m1 Mint32 b1 0 Writable /\
      Mem.store Mint32 m1 b1 0 (Vint (Int.repr 42)) = Some m2 /\
      cfg_reachable fe ge e alloc_witness_cfg (0, le0, m0) (2, le1, m2) /\
      Mem.valid_access m2 Mint32 b1 0 Readable /\
      Mem.load Mint32 m2 b1 0 = Some vl /\
      le2 = Maps.PTree.set (pos_of_z 2) vl le1 /\
      cfg_reachable fe ge e alloc_witness_cfg (0, le0, m0) (3, le2, m2) /\
      mem_bounds_ok bs3 m2 /\
      Maps.PTree.get (pos_of_z 1) le2 = Some (Vptr b1 Ptrofs.zero) /\
      4 <= bs3 b1.
Proof.
  intros fe ge e le0 m0.
  set (mb0 := fun id : Z => (z_to_pos_inj id, 0)).
  set (bs0 := fun _ : block => 0).
  assert (Hinj0 : mb_injective mb0).
  { intros id1 id2 Heq; apply z_to_pos_inj_injective; exact Heq. }
  assert (Hg0 : gamma_rel_state mb0 bs0 m0 le0 alloc_witness_init).
  { unfold gamma_rel_state, alloc_witness_init; simpl.
    split; [intros id _ Hnt; simpl in Hnt; contradiction|].
    split; [intros s H; contradiction|].
    split; [unfold gamma_rel_bundle, gamma_ptr_rels, gamma_cstrs, gamma_cstr_bounds, gamma_cstr_aliases, gamma_copy_prefixes_ext, gamma_byte_idx_aliases, gamma_distinct_bases; simpl; repeat split; intros; contradiction|].
    exists (mk_dlist_world nil nil nil); unfold gamma_dlist_world, world_disj_ok; simpl;
      repeat split; try constructor; try (intros; contradiction); exact I. }
  assert (Hm0 : mem_bounds_ok bs0 m0).
  { split; [intro b; unfold bs0, u64_max; lia | intros b ofs Ho; unfold bs0 in Ho; lia]. }
  assert (Hvb0 : temp_env_valid_blocks m0 le0).
  { intros pid b ofs _ Hpt; rewrite Maps.PTree.gempty in Hpt; discriminate. }
  assert (Hmv0 : mem_ptrs_valid m0) by exact mem_ptrs_valid_empty.
  destruct (Mem.alloc m0 0 64) as [m1 b1] eqn:Halloc.
  set (le1 := Maps.PTree.set (pos_of_z 1) (Vptr b1 Ptrofs.zero) le0).
  assert (Hr1 : cfg_reachable fe ge e alloc_witness_cfg (0, le0, m0) (1, le1, m1)).
  { eapply CReach_step; [apply CReach_refl|].
    eapply CStep_alloc; [left; reflexivity | exact Halloc]. }
  pose proof (check_cfg_fixpoint_rel_sound fe ge e alloc_witness_cfg alloc_witness_init nil nil alloc_witness_inv
                mb0 bs0 le0 m0 1 le1 m1 Hinj0 positive_witness_cialloc_checker_accepts Hg0 Hm0 Hvb0 Hmv0 Hr1)
    as [_ [_ [Hst1 _]]].
  assert (Hevp1 : Clight.eval_expr ge e le1 m1
                    (to_clight_expr (KETemp 1 (BTpointer alloc_witness_u32 false))) (Vptr b1 Ptrofs.zero)).
  { simpl; apply Clight.eval_Etempvar; unfold le1; apply Maps.PTree.gss. }
  destruct (Hst1 (KETemp 1 (BTpointer alloc_witness_u32 false)) (KEConstInt 42 alloc_witness_u32)
              alloc_witness_u32 2 (Vptr b1 Ptrofs.zero) (Vint (Int.repr 42))
              (or_intror (or_introl eq_refl)) Hevp1)
    as [_ [b1' [ofs1' [m2 [Heqp1 [Hvw1 [Hstore1 _]]]]]]].
  injection Heqp1 as <- <-.
  change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hvw1, Hstore1.
  change (chunk_of_btype alloc_witness_u32) with Mint32 in Hvw1, Hstore1.
  assert (Hr2 : cfg_reachable fe ge e alloc_witness_cfg (0, le0, m0) (2, le1, m2)).
  { eapply CReach_step; [exact Hr1|].
    eapply CStep_store; [right; left; reflexivity | exact Hevp1 | simpl; constructor | exact Hstore1]. }
  pose proof (check_cfg_fixpoint_rel_sound fe ge e alloc_witness_cfg alloc_witness_init nil nil alloc_witness_inv
                mb0 bs0 le0 m0 2 le1 m2 Hinj0 positive_witness_cialloc_checker_accepts Hg0 Hm0 Hvb0 Hmv0 Hr2)
    as [_ [Hld2 _]].
  assert (Hevp2 : Clight.eval_expr ge e le1 m2
                    (to_clight_expr (KETemp 1 (BTpointer alloc_witness_u32 false))) (Vptr b1 Ptrofs.zero)).
  { simpl; apply Clight.eval_Etempvar; unfold le1; apply Maps.PTree.gss. }
  destruct (Hld2 2 (KETemp 1 (BTpointer alloc_witness_u32 false)) alloc_witness_u32 3 (Vptr b1 Ptrofs.zero)
              (or_intror (or_intror (or_introl eq_refl))) Hevp2)
    as [b2' [ofs2' [vl [Heqp2 [Hvr2 Hload2]]]]].
  injection Heqp2 as <- <-.
  change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hvr2, Hload2.
  change (chunk_of_btype alloc_witness_u32) with Mint32 in Hvr2, Hload2.
  assert (Hvl_def : val_is_defined_for_btype alloc_witness_u32 vl).
  { pose proof (Mem.load_store_same _ _ _ _ _ _ Hstore1) as Hls.
    rewrite Hload2 in Hls; injection Hls as Hvl; subst vl; simpl; exact I. }
  set (le2 := Maps.PTree.set (pos_of_z 2) vl le1).
  assert (Hr3 : cfg_reachable fe ge e alloc_witness_cfg (0, le0, m0) (3, le2, m2)).
  { eapply CReach_step; [exact Hr2|].
    eapply CStep_load; [right; right; left; reflexivity | exact Hevp2 | exact Hload2 | exact Hvl_def]. }
  pose proof (check_cfg_fixpoint_rel_sound fe ge e alloc_witness_cfg alloc_witness_init nil nil alloc_witness_inv
                mb0 bs0 le0 m0 3 le2 m2 Hinj0 positive_witness_cialloc_checker_accepts Hg0 Hm0 Hvb0 Hmv0 Hr3)
    as [[mb3 [bs3 [st3 [_ [_ [_ [Hmb3 [_ [_ Hbnd3]]]]]]]]] _].
  destruct (Hbnd3 1 4 4 (or_intror (or_intror (or_intror (or_introl eq_refl)))))
    as [b3 [ofs3 [Hpt3 [H03 Hsz3]]]].
  assert (Hpt3' : Maps.PTree.get (pos_of_z 1) le2 = Some (Vptr b1 Ptrofs.zero)).
  { unfold le2, le1; rewrite Maps.PTree.gso by discriminate; apply Maps.PTree.gss. }
  rewrite Hpt3' in Hpt3; injection Hpt3 as <- <-.
  change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hsz3.
  exists b1, m1, le1, m2, vl, le2, bs3.
  split; [reflexivity | split; [reflexivity | split; [exact Hr1 | split; [exact Hvw1 | split; [exact Hstore1 | split; [exact Hr2 | split; [exact Hvr2 | split; [exact Hload2 | split; [reflexivity | split; [exact Hr3 | split; [exact Hmb3 | split; [exact Hpt3' | lia]]]]]]]]]]]].
Qed.
