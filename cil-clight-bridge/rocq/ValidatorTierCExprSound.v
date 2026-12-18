(** * ValidatorTierCExprSound: CompCert 3.18 Clight / ClightBigstep soundness
      proofs and negative/guardrail theorems for `CilClightTierCExpr`.

    Directly imports upstream coq-compcert.3.18 (`Integers`, `Floats`,
    `Values`, `Memory`, `Ctypes`, `Cop`, `Clight`, `ClightBigstep`) with
    zero manual mirrors, zero `Admitted`, and zero custom axioms. *)

From Stdlib Require Import ZArith Arith Lia Bool List.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Errors Values AST Events Globalenvs Memory.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit
  CilClightPostInc CilClightNormalize CilClightValidator CilClightExprNorm
  CilClightStmtNorm CilClightTierBNorm CilClightNestedSc CilClightTierBPolish
  CilClightTierBPolish2 CilClightTierCExpr.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.
Ltac inv_addrof H :=
  simpl in H; inv H; [| match goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv Hlv end].
Ltac inv_eval H :=
  inv H; try match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end.
Ltac use_fwd T := apply (proj1 (proj1 (T _ _ _ _ _) _)).
Ltac use_bwd T := apply (proj2 (proj1 (T _ _ _ _ _) _)).
Ltac use_fwd_lv T := apply (proj1 (proj2 (T _ _ _ _ _) _ _ _)).
Ltac use_bwd_lv T := apply (proj2 (proj2 (T _ _ _ _ _) _ _ _)).
Ltac deref_iff IHev :=
  let H := fresh "H" in
  split; [ intro; simpl; split; intro H; inv H;
           lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ =>
             inv Hl; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; eassumption | exact Hd] end
         | intros ? ? ?; simpl; split; intro H; inv H; eapply Clight.eval_Ederef; apply IHev; eassumption ].
Ltac addrof_iff IHlv :=
  let H := fresh "H" in
  split; [intro; simpl; split; intro H; inv_addrof H; eapply Clight.eval_Eaddrof; apply IHlv; eassumption
         | intros ? ? ?; simpl; split; intro H; inv H].
Ltac field_eq_iff IHev ty_emb ty_norm :=
  let Hlv := fresh "Hlv" in let H := fresh "H" in
  lazymatch goal with |- _ /\ ?Q =>
    assert (Hlv : Q) by
      (intros ? ? ?; split; intro H; simpl in H |- *; inv H;
       [ eapply Clight.eval_Efield_struct | eapply Clight.eval_Efield_union
       | eapply Clight.eval_Efield_struct | eapply Clight.eval_Efield_union ];
       first [ apply IHev; eassumption | rewrite !ty_emb, ty_norm in *; eassumption | eassumption ]);
    split; [intro; simpl; split; intro H; inv H; (eapply Clight.eval_Elvalue; [apply Hlv; eassumption | eassumption]) | exact Hlv] end.
Ltac stmt_switch_ind cs :=
  let k := fresh "k" in let b := fresh "b" in let tl := fresh "tl" in let IHc := fresh "IHc" in
  let Hb := fresh "Hb" in let Htl := fresh "Htl" in
  lazymatch goal with H : _ |- ls_ret_refines _ _ _ _ _ _ =>
    clear - H; induction cs as [|[k b] tl IHc]; simpl in *;
    [exact I | destruct H as [Hb Htl]; repeat split; [exact Hb | exact (IHc Htl)]] end.
Lemma cil_lval_to_expr_typeof : forall lv, cil_typeof (cil_lval_to_expr lv) = cil_lval_typeof lv.
Proof. destruct lv; reflexivity. Qed.

(* === 0. Generalized `stmt_ret_refines` congruence helpers === *)
Lemma stmt_ret_refines_Sif_gen : forall fe ge e ret_ty c1 c2 t1 t2 f1 f2,
  (forall v m, Cop.bool_val v (Clight.typeof c1) m = Cop.bool_val v (Clight.typeof c2) m) ->
  (forall le m v, Clight.eval_expr ge e le m c1 v -> Clight.eval_expr ge e le m c2 v) ->
  stmt_ret_refines fe ge e ret_ty t1 t2 -> stmt_ret_refines fe ge e ret_ty f1 f2 ->
  stmt_ret_refines fe ge e ret_ty (Clight.Sifthenelse c1 t1 f1) (Clight.Sifthenelse c2 t2 f2).
Proof. intros fe ge e ret_ty c1 c2 t1 t2 f1 f2 Hbv Hc Ht Hf le m t le' m' out1 H Hok; inv H; destruct b;
    [ destruct (Ht _ _ _ _ _ _ ltac:(eassumption) Hok) as [out2 [Hx Ho]];
      exists out2; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [apply Hc; eassumption | rewrite <- Hbv; eassumption | exact Hx] | exact Ho]
    | destruct (Hf _ _ _ _ _ _ ltac:(eassumption) Hok) as [out2 [Hx Ho]];
      exists out2; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [apply Hc; eassumption | rewrite <- Hbv; eassumption | exact Hx] | exact Ho] ].
Qed.
Lemma stmt_ret_refines_Scall_gen : forall fe ge e ret_ty optid fn1 fn2 al1 al2,
  Cop.classify_fun (Clight.typeof fn1) = Cop.classify_fun (Clight.typeof fn2) ->
  (forall le m v, Clight.eval_expr ge e le m fn1 v -> Clight.eval_expr ge e le m fn2 v) ->
  (forall le m tyargs tyres cconv vargs,
     Cop.classify_fun (Clight.typeof fn1) = Cop.fun_case_f tyargs tyres cconv ->
     Clight.eval_exprlist ge e le m al1 tyargs vargs -> Clight.eval_exprlist ge e le m al2 tyargs vargs) ->
  stmt_ret_refines fe ge e ret_ty (Clight.Scall optid fn1 al1) (Clight.Scall optid fn2 al2).
Proof. intros fe ge e ret_ty optid fn1 fn2 al1 al2 Hcf Hfn Hal le m t le' m' out H _; inv H.
  match goal with Hc : Cop.classify_fun _ = _, He : Clight.eval_expr _ _ _ _ fn1 _, Hel : Clight.eval_exprlist _ _ _ _ al1 _ _ |- _ =>
    exists Out_normal; split; [econstructor; [rewrite <- Hcf; exact Hc | apply Hfn; exact He | eapply Hal; eassumption | eassumption | eassumption | eassumption] | exact I] end.
Qed.
Lemma stmt_ret_refines_Sswitch_gen : forall fe ge e ret_ty c1 c2 ls1 ls2,
  (forall v, Cop.sem_switch_arg v (Clight.typeof c1) = Cop.sem_switch_arg v (Clight.typeof c2)) ->
  (forall le m v, Clight.eval_expr ge e le m c1 v -> Clight.eval_expr ge e le m c2 v) ->
  ls_ret_refines fe ge e ret_ty ls1 ls2 ->
  stmt_ret_refines fe ge e ret_ty (Clight.Sswitch c1 ls1) (Clight.Sswitch c2 ls2).
Proof. intros fe ge e ret_ty c1 c2 ls1 ls2 Hsa Hc Hls le m t le' m' out1 H Hok.
  assert (Hseq : forall l1 l2, ls_ret_refines fe ge e ret_ty l1 l2 -> stmt_ret_refines fe ge e ret_ty (Clight.seq_of_labeled_statement l1) (Clight.seq_of_labeled_statement l2))
    by (induction l1 as [|k1 s1 tl1 IH]; destruct l2 as [|k2 s2 tl2]; simpl; intro Hl; try contradiction; [apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _)) | destruct Hl as [_ [Hs Htl]]; apply stmt_ret_refines_Sseq; [exact Hs | apply IH; exact Htl]]).
  assert (Hdef : forall l1 l2, ls_ret_refines fe ge e ret_ty l1 l2 -> ls_ret_refines fe ge e ret_ty (Clight.select_switch_default l1) (Clight.select_switch_default l2))
    by (induction l1 as [|k1 s1 tl1 IH]; destruct l2 as [|k2 s2 tl2]; simpl; intro Hl; try contradiction; [exact I | destruct Hl as [Hk [Hs Htl]]; subst k2; destruct k1; [apply IH; exact Htl | repeat split; assumption]]).
  assert (Hcase : forall n l1 l2, ls_ret_refines fe ge e ret_ty l1 l2 -> match Clight.select_switch_case n l1, Clight.select_switch_case n l2 with Some r1, Some r2 => ls_ret_refines fe ge e ret_ty r1 r2 | None, None => True | _, _ => False end)
    by (intros n; induction l1 as [|k1 s1 tl1 IH]; destruct l2 as [|k2 s2 tl2]; simpl; intro Hl; try contradiction; [exact I | destruct Hl as [Hk [Hs Htl]]; subst k2; destruct k1 as [z1|]; [destruct (zeq z1 n); [repeat split; assumption | apply IH; exact Htl] | apply IH; exact Htl]]).
  inv H; match goal with Hev : Clight.eval_expr _ _ _ _ c1 _, Hsw : Cop.sem_switch_arg _ _ = Some ?n, Hsx : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement _) _ _ _ ?out0 |- _ =>
    assert (Hsel : ls_ret_refines fe ge e ret_ty (Clight.select_switch n ls1) (Clight.select_switch n ls2)) by (unfold Clight.select_switch; specialize (Hcase n ls1 ls2 Hls); destruct (Clight.select_switch_case n ls1), (Clight.select_switch_case n ls2); try contradiction; [exact Hcase | apply Hdef; exact Hls]);
    assert (Hok' : outcome_cast_ok ret_ty m' out0) by (destruct out0 as [| | | [[]|]]; exact Hok); destruct (Hseq _ _ Hsel _ _ _ _ _ _ Hsx Hok') as [out2' [Hx2 Ho']];
    exists (outcome_switch out2'); split; [econstructor; [apply Hc; exact Hev | rewrite <- Hsa; exact Hsw | exact Hx2] | destruct out0 as [| | | [[]|]], out2' as [| | | [[]|]]; simpl in *; try contradiction; exact Ho'] end.
Qed.
Lemma stmt_ret_refines_Slabel : forall fe ge e ret_ty l s1 s2,
  stmt_ret_refines fe ge e ret_ty (Clight.Slabel l s1) (Clight.Slabel l s2).
Proof. intros fe ge e ret_ty l s1 s2 le m t le' m' out H _; inv H. Qed.
Lemma stmt_ret_refines_to_result : forall fe ge e ret_ty s1 s2 le m t le' m' out vres,
  stmt_ret_refines fe ge e ret_ty s1 s2 ->
  ClightBigstep.exec_stmt fe ge e le m s1 t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype ret_ty) vres m' ->
  exists out', ClightBigstep.exec_stmt fe ge e le m s2 t le' m' out' /\
               ClightBigstep.outcome_result_value out' (to_ctype ret_ty) vres m'.
Proof. intros fe ge e ret_ty s1 s2 le m t le' m' out vres Href Hx Hres.
  destruct (Href _ _ _ _ _ _ Hx (outcome_result_value_cast_ok _ _ _ _ Hres)) as [out' [Hx' Ho']].
  exists out'; split; [exact Hx' | apply (proj1 (outcome_ret_equiv_result_value _ _ _ _ _ Ho')); exact Hres].
Qed.

(* === 1. Generic soundness for dead-temp-pair rewriter (`tierc_dead_pair_aux`) === *)
Lemma te_agree_sim_refl : forall fe ge eenv s P le1 le2 m tr le2' m' out,
  (forall id, sc_stmt_reads_id id s = true -> P id) ->
  te_agree_on P le1 le2 ->
  ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt s) tr le2' m' out ->
  exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt s) tr le1' m' out /\ te_agree_on P le1' le2'.
Proof. intros fe ge eenv s P le1 le2 m tr le2' m' out Hrd Hag Hx.
  destruct (exec_stmt_te_agree fe ge eenv s le2 le1 m tr le2' m' out Hx P Hrd (te_agree_on_sym _ _ _ Hag)) as [l1 [H1 H2]].
  exists l1; split; [exact H1 | apply te_agree_on_sym; exact H2].
Qed.
Lemma tierc_dead_pair_seq_direct_no_read : forall rw a b s' ex,
  (forall s1 s2 tid m, rw s1 s2 = Some (tid, m) -> sc_stmt_reads_id tid m = false) ->
  tierc_dead_pair_seq_direct rw a b = Some (s', ex) ->
  forall id, In id ex -> sc_stmt_reads_id id s' = false.
Proof. intros rw a b s' ex Hnr H id Hin; unfold tierc_dead_pair_seq_direct in H; destruct (tierc_is_ksseq b) as [[b1 b2]|].
  - destruct (rw a b1) as [[tid m]|] eqn:Hr; [|discriminate]; destruct (negb (sc_stmt_reads_id tid b2)) eqn:Hb2; [|discriminate]; inv H.
    destruct Hin as [<-|[]]; simpl; rewrite (Hnr _ _ _ _ Hr), (proj1 (negb_true_iff _) Hb2); reflexivity.
  - destruct (rw a b) as [[tid m]|] eqn:Hr; [|discriminate]; inv H; destruct Hin as [<-|[]]; exact (Hnr _ _ _ _ Hr).
Qed.
Lemma tierc_dead_pair_aux_no_read : forall rw s s' ex,
  (forall s1 s2 tid m, rw s1 s2 = Some (tid, m) -> sc_stmt_reads_id tid m = false) ->
  tierc_dead_pair_aux rw s = (s', ex) ->
  forall id, In id ex -> sc_stmt_reads_id id s' = false.
Proof. intros rw s; induction s using clight_stmt_ind_full; intros s' ex Hnr Haux id Hin; simpl in Haux; try (inv Haux; inversion Hin).
  - destruct (tierc_dead_pair_aux rw s1) as [a1 ea] eqn:Ha, (tierc_dead_pair_aux rw s2) as [b1 eb] eqn:Hb.
    assert (Hnd : (if ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1 then (KSSeq a1 b1, ea ++ eb) else if ids_disjoint_stmt ea s2 then (KSSeq a1 s2, ea) else if ids_disjoint_stmt eb s1 then (KSSeq s1 b1, eb) else (KSSeq s1 s2, nil)) = (s', ex) -> sc_stmt_reads_id id s' = false).
    { intro Hn; destruct (ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1) eqn:E1;
        [ inv Hn; apply andb_true_iff in E1 as [E1a E1b]; simpl; apply in_app_iff in Hin as [Hin|Hin];
          [rewrite (IHs1 _ _ Hnr eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ E1a Hin) | rewrite (ids_disjoint_stmt_in _ _ _ E1b Hin), (IHs2 _ _ Hnr eq_refl _ Hin)]; reflexivity
        | destruct (ids_disjoint_stmt ea s2) eqn:E2; [inv Hn; simpl; rewrite (IHs1 _ _ Hnr eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ E2 Hin); reflexivity|];
          destruct (ids_disjoint_stmt eb s1) eqn:E3; inv Hn; [simpl; rewrite (ids_disjoint_stmt_in _ _ _ E3 Hin), (IHs2 _ _ Hnr eq_refl _ Hin); reflexivity | inversion Hin] ]. }
    destruct ea, eb; try (apply Hnd; exact Haux).
    destruct (tierc_dead_pair_seq_direct rw s1 s2) as [[sd exd]|] eqn:Hd; [inv Haux; eapply tierc_dead_pair_seq_direct_no_read; eassumption | apply Hnd; exact Haux].
  - destruct (tierc_dead_pair_aux rw s1) as [t1 et] eqn:Ht, (tierc_dead_pair_aux rw s2) as [f1 ef] eqn:Hf.
    destruct (ids_disjoint_expr et c && ids_disjoint_stmt et f1 && ids_disjoint_expr ef c && ids_disjoint_stmt ef t1) eqn:E1;
      [ inv Haux; repeat rewrite andb_true_iff in E1; destruct E1 as [[[H1 H2] H3] H4]; simpl; apply in_app_iff in Hin as [Hin|Hin];
        [rewrite (ids_disjoint_expr_in _ _ _ H1 Hin), (IHs1 _ _ Hnr eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ H2 Hin)
        | rewrite (ids_disjoint_expr_in _ _ _ H3 Hin), (ids_disjoint_stmt_in _ _ _ H4 Hin), (IHs2 _ _ Hnr eq_refl _ Hin)]; reflexivity
      | destruct (ids_disjoint_expr et c && ids_disjoint_stmt et s2) eqn:E2;
          [inv Haux; apply andb_true_iff in E2 as [H1 H2]; simpl; rewrite (ids_disjoint_expr_in _ _ _ H1 Hin), (IHs1 _ _ Hnr eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ H2 Hin); reflexivity|];
        destruct (ids_disjoint_expr ef c && ids_disjoint_stmt ef s1) eqn:E3; inv Haux;
          [apply andb_true_iff in E3 as [H1 H2]; simpl; rewrite (ids_disjoint_expr_in _ _ _ H1 Hin), (ids_disjoint_stmt_in _ _ _ H2 Hin), (IHs2 _ _ Hnr eq_refl _ Hin); reflexivity | inversion Hin] ].
  - destruct (tierc_dead_pair_aux rw s1) as [b1 eb] eqn:Hb, (tierc_dead_pair_aux rw s2) as [i1 ei] eqn:Hi.
    destruct (ids_disjoint_stmt eb i1 && ids_disjoint_stmt ei b1) eqn:E1;
      [ inv Haux; apply andb_true_iff in E1 as [H1 H2]; simpl; apply in_app_iff in Hin as [Hin|Hin];
        [rewrite (IHs1 _ _ Hnr eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ H1 Hin) | rewrite (ids_disjoint_stmt_in _ _ _ H2 Hin), (IHs2 _ _ Hnr eq_refl _ Hin)]; reflexivity
      | destruct (ids_disjoint_stmt eb s2) eqn:E2; [inv Haux; simpl; rewrite (IHs1 _ _ Hnr eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ E2 Hin); reflexivity|];
        destruct (ids_disjoint_stmt ei s1) eqn:E3; inv Haux; [simpl; rewrite (ids_disjoint_stmt_in _ _ _ E3 Hin), (IHs2 _ _ Hnr eq_refl _ Hin); reflexivity | inversion Hin] ].
  - destruct (norm_cases_with (tierc_dead_pair_aux rw) c cases) as [cs1 ecs] eqn:Hnc; inv Haux.
    assert (Hf : forall k b b' eb, In (k, b) cases -> tierc_dead_pair_aux rw b = (b', eb) -> forall id0, In id0 eb -> sc_stmt_reads_id id0 b' = false)
      by (clear - H Hnr; induction cases as [|[k0 b0] tl IHc]; intros k b b' eb Hin0; [inversion Hin0|]; destruct H as [Hb0 Htl]; destruct Hin0 as [Heq|Hin0]; [inv Heq; exact (Hb0 b' eb Hnr) | exact (IHc Htl k b b' eb Hin0)]).
    destruct (norm_cases_with_no_read _ _ _ _ _ Hf Hnc id Hin) as [He Hcs]; rewrite sc_stmt_reads_id_switch, He, Hcs; reflexivity.
  - destruct (tierc_dead_pair_aux rw s) as [s1' e1] eqn:Hs; inv Haux; simpl; apply (IHs _ _ Hnr eq_refl _ Hin).
Qed.
Lemma tierc_dead_pair_seq_direct_sound : forall fe ge eenv rw a b s' ex,
  (forall s1 s2 tid merged le1 le2 m tr le2' m' out (P : ident -> Prop),
     rw s1 s2 = Some (tid, merged) -> (forall id, sc_stmt_reads_id id merged = true -> P id) ->
     ~ P tid -> te_agree_on P le1 le2 ->
     ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt merged) tr le2' m' out ->
     exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2') ->
  tierc_dead_pair_seq_direct rw a b = Some (s', ex) ->
  forall P : ident -> Prop, (forall id, sc_stmt_reads_id id s' = true -> P id) -> (forall id, In id ex -> ~ P id) ->
    forall le1 le2 m tr le2' m' out, te_agree_on P le1 le2 ->
      ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt s') tr le2' m' out ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq a b)) tr le1' m' out /\ te_agree_on P le1' le2'.
Proof. intros fe ge eenv rw a b s' ex Hrw_s Hdir P Hread HnotP le1 le2 m tr le2' m' out Hag Hexec; unfold tierc_dead_pair_seq_direct in Hdir.
  destruct (tierc_is_ksseq b) as [[b1 b2]|] eqn:Hsq.
  - assert (Hb : b = KSSeq b1 b2) by (destruct b; simpl in Hsq; try discriminate; inv Hsq; reflexivity); subst b.
    destruct (rw a b1) as [[tid m0]|] eqn:Hrw; [|discriminate]; destruct (negb (sc_stmt_reads_id tid b2)) eqn:Hb2; [|discriminate]; inv Hdir.
    simpl in Hexec; inv Hexec;
      [ lazymatch goal with Hm : ClightBigstep.exec_stmt _ _ _ le2 m (to_clight_stmt m0) ?t1 ?le2m ?m1 Out_normal, H2 : ClightBigstep.exec_stmt _ _ _ ?le2m ?m1 (to_clight_stmt b2) ?t2 le2' m' out |- _ =>
          destruct (Hrw_s a b1 tid m0 le1 le2 m t1 le2m m1 Out_normal P Hrw (fun id Hid => Hread id ltac:(simpl; rewrite Hid; reflexivity)) (HnotP tid (or_introl eq_refl)) Hag Hm) as [le1m [Hx1 Hag1]];
          destruct (te_agree_sim_refl fe ge eenv b2 P le1m le2m m1 t2 le2' m' out (fun id Hid => Hread id ltac:(simpl; rewrite Hid, orb_true_r; reflexivity)) Hag1 H2) as [le1' [Hx2 Hag2]];
          exists le1'; split; [apply exec_stmt_seq_assoc_l2r; eapply ClightBigstep.exec_Sseq_1; [exact Hx1 | exact Hx2] | exact Hag2] end
      | lazymatch goal with Hm : ClightBigstep.exec_stmt _ _ _ le2 m (to_clight_stmt m0) tr le2' m' out, Hno : out <> Out_normal |- _ =>
          destruct (Hrw_s a b1 tid m0 le1 le2 m tr le2' m' out P Hrw (fun id Hid => Hread id ltac:(simpl; rewrite Hid; reflexivity)) (HnotP tid (or_introl eq_refl)) Hag Hm) as [le1' [Hx1 Hag1]];
          exists le1'; split; [apply exec_stmt_seq_assoc_l2r; eapply ClightBigstep.exec_Sseq_2; [exact Hx1 | exact Hno] | exact Hag1] end ].
  - destruct (rw a b) as [[tid m0]|] eqn:Hrw; [|discriminate]; inv Hdir; eapply Hrw_s; [exact Hrw | exact Hread | apply HnotP; left; reflexivity | exact Hag | exact Hexec].
Qed.
Lemma tierc_dead_pair_aux_sound : forall fe ge eenv rw s s' ex,
  (forall s1 s2 tid m, rw s1 s2 = Some (tid, m) -> sc_stmt_reads_id tid m = false) ->
  (forall s1 s2 tid merged le1 le2 m tr le2' m' out (P : ident -> Prop),
     rw s1 s2 = Some (tid, merged) -> (forall id, sc_stmt_reads_id id merged = true -> P id) ->
     ~ P tid -> te_agree_on P le1 le2 ->
     ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt merged) tr le2' m' out ->
     exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2') ->
  tierc_dead_pair_aux rw s = (s', ex) ->
  forall P : ident -> Prop, (forall id, sc_stmt_reads_id id s' = true -> P id) -> (forall id, In id ex -> ~ P id) ->
    forall le1 le2 m tr le2' m' out, te_agree_on P le1 le2 ->
      ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt s') tr le2' m' out ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt s) tr le1' m' out /\ te_agree_on P le1' le2'.
Proof. intros fe ge eenv rw s; induction s using clight_stmt_ind_full;
    intros s' ex Hnr Hrw_s Haux P Hread HnotP le1 le2 m tr le2' m' out Hag Hexec; simpl in Haux;
    try (inv Haux; eapply te_agree_sim_refl; eassumption).
  - (* KSSeq *)
    destruct (tierc_dead_pair_aux rw s1) as [a1 ea] eqn:Ha, (tierc_dead_pair_aux rw s2) as [b1 eb] eqn:Hb.
    assert (Hseq : forall x1 x2,
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 -> ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt x1) t0 l2' m0' o0 -> exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s1) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 -> ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt x2) t0 l2' m0' o0 -> exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s2) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt (KSSeq x1 x2)) tr le2' m' out ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2').
    { intros x1 x2 Hx1 Hx2 Hx; simpl in Hx; inv Hx;
      [ destruct (Hx1 _ _ _ _ _ _ _ Hag ltac:(eassumption)) as [l1m [H1m Hagm]]; destruct (Hx2 _ _ _ _ _ _ _ Hagm ltac:(eassumption)) as [l1' [H2' Hag']]; exists l1'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag']
      | destruct (Hx1 _ _ _ _ _ _ _ Hag ltac:(eassumption)) as [l1' [H1' Hag']]; exists l1'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Hag'] ]. }
    assert (Hfb : (if ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1 then (KSSeq a1 b1, ea ++ eb) else if ids_disjoint_stmt ea s2 then (KSSeq a1 s2, ea) else if ids_disjoint_stmt eb s1 then (KSSeq s1 b1, eb) else (KSSeq s1 s2, nil)) = (s', ex) ->
                  exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2').
    { intro Hn; destruct (ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1) eqn:E1;
      [ inv Hn; eapply Hseq; [| |exact Hexec]; intros;
        [ eapply IHs1; [exact Hnr | exact Hrw_s | exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | intros id Hin; apply HnotP, in_app_iff; left; exact Hin | eassumption | eassumption]
        | eapply IHs2; [exact Hnr | exact Hrw_s | exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | eassumption | eassumption] ]
      | destruct (ids_disjoint_stmt ea s2) eqn:E2;
        [ inv Hn; eapply Hseq; [| |exact Hexec]; intros;
          [ eapply IHs1; [exact Hnr | exact Hrw_s | exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | exact HnotP | eassumption | eassumption]
          | eapply te_agree_sim_refl; [intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | eassumption | eassumption] ]
        | destruct (ids_disjoint_stmt eb s1) eqn:E3; inv Hn; (eapply Hseq; [| |exact Hexec]); intros;
          try (eapply te_agree_sim_refl; [intros id Hid; apply Hread; simpl; rewrite Hid, ?orb_true_r; reflexivity | eassumption | eassumption]);
          eapply IHs2; [exact Hnr | exact Hrw_s | exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption] ] ]. }
    destruct ea, eb; try (apply Hfb; exact Haux).
    destruct (tierc_dead_pair_seq_direct rw s1 s2) as [[sd exd]|] eqn:Hd; [inv Haux; eapply tierc_dead_pair_seq_direct_sound; eassumption | apply Hfb; exact Haux].
  - (* KSIf *)
    destruct (tierc_dead_pair_aux rw s1) as [t1 et] eqn:Ht, (tierc_dead_pair_aux rw s2) as [f1 ef] eqn:Hf.
    assert (Hif : forall xt xf,
      (forall id, sc_expr_reads_id id c = true -> P id) ->
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 -> ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt xt) t0 l2' m0' o0 -> exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s1) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 -> ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt xf) t0 l2' m0' o0 -> exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s2) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt (KSIf c xt xf)) tr le2' m' out ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSIf c s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2').
    { intros xt xf Hrc Hxt Hxf Hx; simpl in Hx; inv Hx;
      assert (Hevc : Clight.eval_expr ge eenv le1 m (to_clight_expr c) v1) by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [eassumption | reflexivity | intros id Hid; symmetry; apply Hag, Hrc, Hid]);
      destruct b;
      [ destruct (Hxt _ _ _ _ _ _ _ Hag ltac:(eassumption)) as [l1' [H1 Hag']]; exists l1'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hevc | eassumption | exact H1] | exact Hag']
      | destruct (Hxf _ _ _ _ _ _ _ Hag ltac:(eassumption)) as [l1' [H2 Hag']]; exists l1'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hevc | eassumption | exact H2] | exact Hag'] ]. }
    destruct (ids_disjoint_expr et c && ids_disjoint_stmt et f1 && ids_disjoint_expr ef c && ids_disjoint_stmt ef t1) eqn:E1;
      [ inv Haux; eapply Hif; [intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | | | exact Hexec]; intros;
        [ eapply IHs1; [exact Hnr | exact Hrw_s | exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | intros id Hin; apply HnotP, in_app_iff; left; exact Hin | eassumption | eassumption]
        | eapply IHs2; [exact Hnr | exact Hrw_s | exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | eassumption | eassumption] ]
      | destruct (ids_disjoint_expr et c && ids_disjoint_stmt et s2) eqn:E2;
        [ inv Haux; eapply Hif; [intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | | | exact Hexec]; intros;
          [ eapply IHs1; [exact Hnr | exact Hrw_s | exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption]
          | eapply te_agree_sim_refl; [intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity | eassumption | eassumption] ]
        | destruct (ids_disjoint_expr ef c && ids_disjoint_stmt ef s1) eqn:E3; inv Haux; (eapply Hif; [intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | | | exact Hexec]); intros;
          try (eapply te_agree_sim_refl; [intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity | eassumption | eassumption]);
          eapply IHs2; [exact Hnr | exact Hrw_s | exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity | exact HnotP | eassumption | eassumption] ] ].
  - (* KSLoop *)
    destruct (tierc_dead_pair_aux rw s1) as [b1 eb] eqn:Hb, (tierc_dead_pair_aux rw s2) as [i1 ei] eqn:Hi.
    assert (Hlp : forall xb xi,
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 -> ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt xb) t0 l2' m0' o0 -> exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s1) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 -> ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt xi) t0 l2' m0' o0 -> exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s2) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt (KSLoop xb xi)) tr le2' m' out ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSLoop s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2').
    { intros xb xi Hxb Hxi Hx; simpl in Hx;
      destruct (exec_Sloop_te_sim fe ge eenv P (to_clight_stmt xb) (to_clight_stmt s1) (to_clight_stmt xi) (to_clight_stmt s2)
        (fun l2 l1 m0 t0 l2' m0' o0 H0 Hg0 => let '(ex_intro _ l1' (conj H1 Hg1)) := Hxb l1 l2 m0 t0 l2' m0' o0 (te_agree_on_sym _ _ _ Hg0) H0 in ex_intro _ l1' (conj H1 (te_agree_on_sym _ _ _ Hg1)))
        (fun l2 l1 m0 t0 l2' m0' o0 H0 Hg0 => let '(ex_intro _ l1' (conj H1 Hg1)) := Hxi l1 l2 m0 t0 l2' m0' o0 (te_agree_on_sym _ _ _ Hg0) H0 in ex_intro _ l1' (conj H1 (te_agree_on_sym _ _ _ Hg1)))
        le2 le1 m tr le2' m' out Hx (te_agree_on_sym _ _ _ Hag)) as [le1' [H1 Hg1]]; exists le1'; split; [exact H1 | apply te_agree_on_sym; exact Hg1]. }
    destruct (ids_disjoint_stmt eb i1 && ids_disjoint_stmt ei b1) eqn:E1;
      [ inv Haux; eapply Hlp; [| |exact Hexec]; intros;
        [ eapply IHs1; [exact Hnr | exact Hrw_s | exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | intros id Hin; apply HnotP, in_app_iff; left; exact Hin | eassumption | eassumption]
        | eapply IHs2; [exact Hnr | exact Hrw_s | exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | eassumption | eassumption] ]
      | destruct (ids_disjoint_stmt eb s2) eqn:E2;
        [ inv Haux; eapply Hlp; [| |exact Hexec]; intros;
          [ eapply IHs1; [exact Hnr | exact Hrw_s | exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | exact HnotP | eassumption | eassumption]
          | eapply te_agree_sim_refl; [intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | eassumption | eassumption] ]
        | destruct (ids_disjoint_stmt ei s1) eqn:E3; inv Haux; (eapply Hlp; [| |exact Hexec]); intros;
          try (eapply te_agree_sim_refl; [intros id Hid; apply Hread; simpl; rewrite Hid, ?orb_true_r; reflexivity | eassumption | eassumption]);
          eapply IHs2; [exact Hnr | exact Hrw_s | exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption] ] ].
  - (* KSSwitch *)
    destruct (norm_cases_with (tierc_dead_pair_aux rw) c cases) as [cs1 ecs] eqn:Hnc; inv Haux.
    rewrite to_clight_switch_eq in Hexec |- *; inv Hexec.
    assert (Hevc : Clight.eval_expr ge eenv le1 m (to_clight_expr c) v)
      by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [eassumption | reflexivity | intros id Hid; symmetry; apply Hag, Hread; rewrite sc_stmt_reads_id_switch, Hid; reflexivity]).
    assert (Hf : forall k b b' eb, In (k, b) cases -> tierc_dead_pair_aux rw b = (b', eb) ->
      forall l1 l2 m0 t0 l2' m0' o0, (forall id, sc_stmt_reads_id id b' = true -> P id) -> (forall id, In id eb -> ~ P id) -> te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt b') t0 l2' m0' o0 -> exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt b) t0 l1' m0' o0 /\ te_agree_on P l1' l2')
      by (clear - H Hnr Hrw_s; induction cases as [|[k0 b0] tl IHc]; intros k b b' eb Hin0; [inversion Hin0|]; destruct H as [Hb0 Htl]; destruct Hin0 as [Heq|Hin0]; [inv Heq; intros H0 l1 l2 m0 t0 l2' m0' o0 Hr Hnp Hag0 Hx0; exact (Hb0 b' eb Hnr Hrw_s H0 P Hr Hnp l1 l2 m0 t0 l2' m0' o0 Hag0 Hx0) | exact (IHc Htl k b b' eb Hin0)]).
    destruct (norm_cases_with_select_switch fe ge eenv (tierc_dead_pair_aux rw) c cases cs1 ex P n Hf Hnc (fun id Hid => Hread id ltac:(rewrite sc_stmt_reads_id_switch, Hid, orb_true_r; reflexivity)) HnotP le1 le2 m tr le2' m' _ Hag ltac:(eassumption)) as [le1' [Hsw Hag']].
    exists le1'; split; [eapply ClightBigstep.exec_Sswitch; [exact Hevc | eassumption | exact Hsw] | exact Hag'].
  - destruct (tierc_dead_pair_aux rw s) as [s1' e1] eqn:Hs; inv Haux; inv Hexec.
Qed.

Lemma tierc_dead_pair_fst_sound : forall fe ge eenv rw s le m tr le' m' out,
  (forall s1 s2 tid m0, rw s1 s2 = Some (tid, m0) -> sc_stmt_reads_id tid m0 = false) ->
  (forall s1 s2 tid merged le1 le2 m0 tr0 le2' m0' out0 (P : ident -> Prop),
     rw s1 s2 = Some (tid, merged) -> (forall id, sc_stmt_reads_id id merged = true -> P id) ->
     ~ P tid -> te_agree_on P le1 le2 ->
     ClightBigstep.exec_stmt fe ge eenv le2 m0 (to_clight_stmt merged) tr0 le2' m0' out0 ->
     exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m0 (to_clight_stmt (KSSeq s1 s2)) tr0 le1' m0' out0 /\ te_agree_on P le1' le2') ->
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (fst (tierc_dead_pair_aux rw s))) tr le' m' out ->
  exists le1', ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le1' m' out.
Proof. intros fe ge eenv rw s le m tr le' m' out Hnr Hrw_s Hx; destruct (tierc_dead_pair_aux rw s) as [s' ex] eqn:Heq; simpl in Hx.
  set (P := fun id => sc_stmt_reads_id id s' = true).
  assert (HnotP : forall id, In id ex -> ~ P id) by (intros id Hin Hp; unfold P in Hp; pose proof (tierc_dead_pair_aux_no_read rw s s' ex Hnr Heq id Hin); congruence).
  destruct (tierc_dead_pair_aux_sound fe ge eenv rw s s' ex Hnr Hrw_s Heq P (fun _ H => H) HnotP le le m tr le' m' out (te_agree_on_refl P le) Hx) as [le1' [H1 _]]; exists le1'; exact H1.
Qed.

(* ========================================================================= *)
(* 2. Soundness of symmetric CIL `arr + 0` / `(T* )arr + 0` strip            *)
(* ========================================================================= *)
Lemma sem_add_ptr_zero_eq_val : forall ce el len v1 v0 tz m v,
  ((exists sz sg, tz = BTint sz sg false /\ v0 = Vint Int.zero) \/ (exists sg, tz = BTlong sg false /\ v0 = Vlong Int64.zero)) ->
  (Cop.sem_add ce v1 (Ctypes.Tarray el len Ctypes.noattr) v0 (to_ctype tz) m = Some v \/
   Cop.sem_add ce v1 (Ctypes.Tpointer el Ctypes.noattr) v0 (to_ctype tz) m = Some v \/
   Cop.sem_add ce v0 (to_ctype tz) v1 (Ctypes.Tarray el len Ctypes.noattr) m = Some v \/
   Cop.sem_add ce v0 (to_ctype tz) v1 (Ctypes.Tpointer el Ctypes.noattr) m = Some v) ->
  v = v1.
Proof. intros ce el len v1 v0 tz m v [[sz [sg [-> ->]]] | [sg [-> ->]]] [H|[H|[H|H]]];
    unfold Cop.sem_add, Cop.classify_add, Ctypes.typeconv, Cop.sem_add_ptr_int, Cop.sem_add_ptr_long in H;
    try destruct sz; destruct sg; simpl in H; change Archi.ptr64 with true in H; simpl in H; destruct v1; try discriminate; inv H;
    unfold Ptrofs.of_ints, Ptrofs.of_intu, Ptrofs.of_int64 in *;
    rewrite ?Int.signed_zero, ?Int.unsigned_zero, ?Int64.signed_zero, ?Int64.unsigned_zero;
    try (change (Ptrofs.repr 0) with Ptrofs.zero; rewrite Ptrofs.mul_zero, Ptrofs.add_zero; reflexivity);
    try (change (Int64.repr 0) with Int64.zero; rewrite Int64.mul_zero, Int64.add_zero; reflexivity).
Qed.
Lemma eval_tierc_zero_int_cil : forall ge eenv le m z v0,
  tierc_is_zero_int_cil z = true -> Clight.eval_expr ge eenv le m (cil_to_clight_expr z) v0 ->
  (exists sz sg, cil_typeof z = BTint sz sg false /\ v0 = Vint Int.zero) \/
  (exists sg, cil_typeof z = BTlong sg false /\ v0 = Vlong Int64.zero).
Proof. intros ge eenv le m z v0 Hz Hev; destruct z as [v ty|v ty| | | | | | | | | | | | | | |]; simpl in Hz; try discriminate;
    [ destruct ty as [|sz sg []| | | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; inv_eval Hev; left; exists sz, sg; split; reflexivity
    | destruct ty as [| |sg []| | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; inv_eval Hev; right; exists sg; split; reflexivity ].
Qed.
Lemma extract_arr_base_cil_sound : forall ge eenv le m elem' a arr v1,
  extract_arr_base_cil elem' a = Some arr -> Clight.eval_expr ge eenv le m (cil_to_clight_expr a) v1 ->
  exists len, cil_typeof arr = BTarray elem' len false /\ is_nonfn_nonvol elem' = true /\
    (cil_typeof a = BTarray elem' len false \/ cil_typeof a = BTpointer elem' false) /\
    Clight.eval_expr ge eenv le m (cil_to_clight_expr arr) v1.
Proof. intros ge eenv le m elem' a arr v1 Hext Hev; unfold extract_arr_base_cil in Hext.
  destruct a; simpl in Hext;
    try (destruct ty as [| | | | |el ln []| | |]; try discriminate; destruct (btype_eqb el elem' && is_nonfn_nonvol el) eqn:Hg; [|discriminate];
         apply andb_true_iff in Hg as [Hel Hnf]; apply btype_eqb_eq in Hel; subst el; inv Hext; exists ln; repeat split; auto; fail).
  destruct ty as [| | | |pt []| | | |]; try discriminate; destruct (cil_typeof a) as [| | | | |el ln []| | |] eqn:Hti; try discriminate.
  destruct (btype_eqb el pt && btype_eqb el elem' && is_nonfn_nonvol el) eqn:Hg; [|discriminate].
  repeat rewrite andb_true_iff in Hg; destruct Hg as [[Hpt Hel] Hnf]; apply btype_eqb_eq in Hpt; apply btype_eqb_eq in Hel; subst el pt; inv Hext.
  simpl in Hev; inv_eval Hev; lazymatch goal with Hi : Clight.eval_expr _ _ _ _ (cil_to_clight_expr arr) ?v0, Hc : Cop.sem_cast ?v0 _ _ m = Some v1 |- _ =>
    rewrite cil_to_clight_expr_typeof, Hti in Hc; unfold Cop.sem_cast, Cop.classify_cast in Hc; simpl in Hc; change Archi.ptr64 with true in Hc; simpl in Hc; destruct v0; try discriminate; inv Hc; exists ln; repeat split; auto end.
Qed.
Lemma extract_arr_base_cil_typeof : forall elem' a arr,
  extract_arr_base_cil elem' a = Some arr -> exists len, cil_typeof arr = BTarray elem' len false /\ is_nonfn_nonvol elem' = true.
Proof. intros elem' a arr H; unfold extract_arr_base_cil in H; destruct a; simpl in H;
    try (destruct ty as [| | | | |el ln []| | |]; try discriminate; destruct (btype_eqb el elem' && is_nonfn_nonvol el) eqn:Hg; [|discriminate];
         apply andb_true_iff in Hg as [Hel Hnf]; apply btype_eqb_eq in Hel; subst el; inv H; exists ln; auto; fail).
  destruct ty as [| | | |pt []| | | |]; try discriminate; destruct (cil_typeof a) as [| | | | |el ln []| | |] eqn:Hti; try discriminate.
  destruct (btype_eqb el pt && btype_eqb el elem' && is_nonfn_nonvol el) eqn:Hg; [|discriminate].
  repeat rewrite andb_true_iff in Hg; destruct Hg as [[_ Hel] Hnf]; apply btype_eqb_eq in Hel; subst el; inv H; exists ln; auto.
Qed.
Lemma strip_arr_add0_cil_one_typeof : forall e,
  arr_ptr_ty_compat (to_ctype (cil_typeof e)) (to_ctype (cil_typeof (strip_arr_add0_cil_one e))).
Proof. intro e; unfold strip_arr_add0_cil_one; destruct e as [| | | | | | | | |op a b ty| | | | | | |]; try apply arr_ptr_ty_compat_refl.
  destruct op; try apply arr_ptr_ty_compat_refl; destruct ty as [| | | |el []| | | |]; try apply arr_ptr_ty_compat_refl.
  destruct (tierc_is_zero_int_cil b) eqn:Hb;
    [| destruct (tierc_is_zero_int_cil a) eqn:Ha; [|apply arr_ptr_ty_compat_refl] ];
    match goal with |- context [extract_arr_base_cil el ?x] =>
      destruct (extract_arr_base_cil el x) as [arr|] eqn:Hext; [|apply arr_ptr_ty_compat_refl];
      destruct (extract_arr_base_cil_typeof _ _ _ Hext) as [ln [Hta Hnf]];
      right; exists (to_ctype el), ln; rewrite Hta; split; [destruct el; simpl in Hnf; try discriminate; exact I | split; reflexivity] end.
Qed.
Lemma strip_arr_add0_cil_one_sound : forall ge eenv le m e v,
  Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v ->
  Clight.eval_expr ge eenv le m (cil_to_clight_expr (strip_arr_add0_cil_one e)) v.
Proof. intros ge eenv le m e v Hev; unfold strip_arr_add0_cil_one.
  destruct e as [| | | | | | | | |op a b ty| | | | | | |]; try exact Hev; destruct op; try exact Hev; destruct ty as [| | | |el []| | | |]; try exact Hev.
  destruct (tierc_is_zero_int_cil b) eqn:Hb.
  - destruct (extract_arr_base_cil el a) as [arr|] eqn:Hext; [|exact Hev]; simpl in Hev; inv_eval Hev.
    lazymatch goal with H1 : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a) ?v1, H2 : Clight.eval_expr _ _ _ _ (cil_to_clight_expr b) ?v2, Hs : Cop.sem_binary_operation _ Cop.Oadd ?v1 _ ?v2 _ m = Some v |- _ =>
      destruct (extract_arr_base_cil_sound ge eenv le m el a arr v1 Hext H1) as [ln [_ [_ [Hta Harr]]]]; pose proof (eval_tierc_zero_int_cil ge eenv le m b v2 Hb H2) as Hz;
      rewrite !cil_to_clight_expr_typeof in Hs; unfold Cop.sem_binary_operation in Hs;
      assert (Hv : v = v1) by (eapply sem_add_ptr_zero_eq_val; [exact Hz | destruct Hta as [Hta|Hta]; rewrite Hta in Hs; [left | right; left]; exact Hs]); subst v; exact Harr end.
  - destruct (tierc_is_zero_int_cil a) eqn:Ha; [|exact Hev]; destruct (extract_arr_base_cil el b) as [arr|] eqn:Hext; [|exact Hev]; simpl in Hev; inv_eval Hev.
    lazymatch goal with H1 : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a) ?v1, H2 : Clight.eval_expr _ _ _ _ (cil_to_clight_expr b) ?v2, Hs : Cop.sem_binary_operation _ Cop.Oadd ?v1 _ ?v2 _ m = Some v |- _ =>
      destruct (extract_arr_base_cil_sound ge eenv le m el b arr v2 Hext H2) as [ln [_ [_ [Htb Harr]]]]; pose proof (eval_tierc_zero_int_cil ge eenv le m a v1 Ha H1) as Hz;
      rewrite !cil_to_clight_expr_typeof in Hs; unfold Cop.sem_binary_operation in Hs;
      assert (Hv : v = v2) by (eapply sem_add_ptr_zero_eq_val; [exact Hz | destruct Htb as [Htb|Htb]; rewrite Htb in Hs; [right; right; left | right; right; right]; exact Hs]); subst v; exact Harr end.
Qed.
Lemma norm_tierc_arr_add0_cil_typeof : forall e,
  arr_ptr_ty_compat (to_ctype (cil_typeof e)) (to_ctype (cil_typeof (norm_tierc_arr_add0_cil e))).
Proof. induction e; simpl; try apply arr_ptr_ty_compat_refl.
  - destruct e; try apply arr_ptr_ty_compat_refl; destruct op; apply arr_ptr_ty_compat_refl.
  - destruct op; try apply arr_ptr_ty_compat_refl.
    apply (strip_arr_add0_cil_one_typeof (CEBinop BAdd (norm_tierc_arr_add0_cil e1) (norm_tierc_arr_add0_cil e2) ty)).
Qed.
Lemma norm_tierc_arr_add0_lval_typeof : forall lv, cil_lval_typeof (norm_tierc_arr_add0_lval_cil lv) = cil_lval_typeof lv.
Proof. destruct lv as [|a ty| |]; try reflexivity; destruct a; try reflexivity; destruct op; reflexivity. Qed.
Lemma norm_tierc_arr_add0_lval_to_expr : forall lv,
  cil_lval_to_expr (norm_tierc_arr_add0_lval_cil lv) = norm_tierc_arr_add0_cil (cil_lval_to_expr lv).
Proof. induction lv as [|a ty|b IH f ty|b IH f ty]; simpl; try reflexivity; [destruct a; try reflexivity; destruct op; reflexivity | f_equal; exact IH | f_equal; exact IH]. Qed.
Lemma norm_tierc_arr_add0_cil_sound_aux : forall ge eenv le m e,
  (forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v -> Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_tierc_arr_add0_cil e)) v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge eenv le m (cil_to_clight_expr e) loc ofs bf -> Clight.eval_lvalue ge eenv le m (cil_to_clight_expr (norm_tierc_arr_add0_cil e)) loc ofs bf) /\
  (forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v ->
     Clight.eval_expr ge eenv le m
       (cil_to_clight_expr (match e with CEBinop BAdd a b ty0 => CEBinop BAdd (norm_tierc_arr_add0_cil a) (norm_tierc_arr_add0_cil b) ty0 | _ => norm_tierc_arr_add0_cil e end)) v).
Proof. intros ge eenv le m e; induction e; try (repeat split; intros; assumption).
  - destruct IHe as [_ [_ IHd]];
    assert (Hd : norm_tierc_arr_add0_cil (CEDeref e ty) =
      CEDeref (match e with CEBinop BAdd a b ty0 => CEBinop BAdd (norm_tierc_arr_add0_cil a) (norm_tierc_arr_add0_cil b) ty0 | _ => norm_tierc_arr_add0_cil e end) ty)
      by (destruct e; try reflexivity; destruct op; reflexivity);
    assert (Hlv : forall loc ofs bf, Clight.eval_lvalue ge eenv le m (cil_to_clight_expr (CEDeref e ty)) loc ofs bf -> Clight.eval_lvalue ge eenv le m (cil_to_clight_expr (norm_tierc_arr_add0_cil (CEDeref e ty))) loc ofs bf)
      by (intros loc ofs bf H; rewrite Hd; inv H; eapply Clight.eval_Ederef; apply IHd; eassumption);
    assert (Hev : forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEDeref e ty)) v -> Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_tierc_arr_add0_cil (CEDeref e ty))) v)
      by (intros v H; inv H; eapply Clight.eval_Elvalue; [apply Hlv; eassumption | rewrite cil_to_clight_expr_typeof, Hd; exact H1]);
    exact (conj Hev (conj Hlv Hev)).
  - destruct IHe as [_ [IHl _]];
    assert (Hev : forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEAddrof e ty)) v -> Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_tierc_arr_add0_cil (CEAddrof e ty))) v)
      by (intros v H; inv_addrof H; eapply Clight.eval_Eaddrof; apply IHl; eassumption);
    split; [exact Hev | split; [intros loc ofs bf H; inv H | exact Hev]].
  - destruct IHe as [IHr _];
    assert (Hev : forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEUnop op e ty)) v -> Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_tierc_arr_add0_cil (CEUnop op e ty))) v)
      by (intros v H; inv_eval H; eapply Clight.eval_Eunop; [apply IHr; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (arr_ptr_ty_compat_sem_unop _ _ _ _ m (norm_tierc_arr_add0_cil_typeof e)); eassumption]);
    split; [exact Hev | split; [intros loc ofs bf H; inv H | exact Hev]].
  - destruct IHe1 as [IH1 _], IHe2 as [IH2 _].
    assert (Hb : forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op e1 e2 ty)) v -> Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op (norm_tierc_arr_add0_cil e1) (norm_tierc_arr_add0_cil e2) ty)) v)
      by (intros v H; inv_eval H; eapply Clight.eval_Ebinop; [apply IH1; eassumption | apply IH2; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (arr_ptr_ty_compat_sem_binop _ _ _ _ _ _ _ _ m (norm_tierc_arr_add0_cil_typeof e1) (norm_tierc_arr_add0_cil_typeof e2)); eassumption]).
    split; [intros v H; destruct op; [cbn [norm_tierc_arr_add0_cil]; apply strip_arr_add0_cil_one_sound; apply Hb; exact H | apply Hb; exact H ..]|].
    split; [intros loc ofs bf H; inv H | destruct op; exact Hb].
  - destruct IHe as [IHr _];
    assert (Hev : forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr (CECast e ty)) v -> Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_tierc_arr_add0_cil (CECast e ty))) v)
      by (intros v H; inv_eval H; eapply Clight.eval_Ecast; [apply IHr; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (arr_ptr_ty_compat_sem_cast _ _ _ _ m (norm_tierc_arr_add0_cil_typeof e)); eassumption]);
    split; [exact Hev | split; [intros loc ofs bf H; inv H | exact Hev]].
  - destruct IHe as [IHr _]; assert (Hlv : forall loc ofs bf, Clight.eval_lvalue ge eenv le m (cil_to_clight_expr (CEField e fid ty)) loc ofs bf -> Clight.eval_lvalue ge eenv le m (cil_to_clight_expr (norm_tierc_arr_add0_cil (CEField e fid ty))) loc ofs bf)
      by (intros loc ofs bf H; simpl in H |- *; inv H; [eapply Clight.eval_Efield_struct | eapply Clight.eval_Efield_union]; first [apply IHr; eassumption | rewrite cil_to_clight_expr_typeof in *; destruct (norm_tierc_arr_add0_cil_typeof e) as [<- | [el [ln [_ [Heq _]]]]]; [eassumption | rewrite Heq in *; discriminate] | eassumption]);
    assert (Hev : forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEField e fid ty)) v -> Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_tierc_arr_add0_cil (CEField e fid ty))) v)
      by (intros v H; simpl in H |- *; inv H; eapply Clight.eval_Elvalue; [apply Hlv; eassumption | eassumption]);
    exact (conj Hev (conj Hlv Hev)).
Qed.

Lemma norm_tierc_arr_add0_cil_sound : forall ge eenv le m e v,
  Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v ->
  Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_tierc_arr_add0_cil e)) v.
Proof. intros ge eenv le m e v; apply (proj1 (norm_tierc_arr_add0_cil_sound_aux ge eenv le m e)). Qed.

Lemma norm_tierc_arr_add0_stmt_cil_sound : forall fe ge eenv ret_ty s,
  stmt_ret_refines fe ge eenv ret_ty (cil_to_clight_stmt s) (cil_to_clight_stmt (norm_tierc_arr_add0_stmt_cil s)).
Proof. intros fe ge eenv ret_ty s; induction s using cil_stmt_ind_full; cbn [norm_tierc_arr_add0_stmt_cil cil_to_clight_stmt]; try apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _)).
  - apply stmt_ret_refines_Sassign;
      [ rewrite !cil_to_clight_expr_typeof, !cil_lval_to_expr_typeof, norm_tierc_arr_add0_lval_typeof; reflexivity
      | intros le m loc ofs bf; rewrite norm_tierc_arr_add0_lval_to_expr; apply (proj1 (proj2 (norm_tierc_arr_add0_cil_sound_aux ge eenv le m _)))
      | intros le m v [v1 [He Hc]]; exists v1; split; [apply norm_tierc_arr_add0_cil_sound; exact He | rewrite !cil_to_clight_expr_typeof, !cil_lval_to_expr_typeof, norm_tierc_arr_add0_lval_typeof in *; rewrite <- (arr_ptr_ty_compat_sem_cast _ _ _ _ m (norm_tierc_arr_add0_cil_typeof r)); exact Hc] ].
  - apply stmt_ret_refines_Sset; intros le m v; apply norm_tierc_arr_add0_cil_sound.
  - apply stmt_ret_refines_Scall_gen;
      [ rewrite !cil_to_clight_expr_typeof; apply arr_ptr_ty_compat_classify_fun, norm_tierc_arr_add0_cil_typeof
      | intros le m v; apply norm_tierc_arr_add0_cil_sound
      | intros le m tyargs tyres cconv vargs _ Hal; clear - Hal; revert tyargs vargs Hal; induction args as [|a tl IH]; intros tys vs H; simpl in H |- *; inv H; [constructor|];
        econstructor; [apply norm_tierc_arr_add0_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (arr_ptr_ty_compat_sem_cast _ _ _ _ m (norm_tierc_arr_add0_cil_typeof a)); eassumption | apply IH; eassumption] ].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor;
      [ apply norm_tierc_arr_add0_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (arr_ptr_ty_compat_sem_cast _ _ _ _ m (norm_tierc_arr_add0_cil_typeof a)); eassumption | match goal with H2 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H2; constructor end ].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor;
      [ apply norm_tierc_arr_add0_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (arr_ptr_ty_compat_sem_cast _ _ _ _ m (norm_tierc_arr_add0_cil_typeof a)); eassumption
      | match goal with H2 : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv H2; econstructor; [apply norm_tierc_arr_add0_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (arr_ptr_ty_compat_sem_cast _ _ _ _ m (norm_tierc_arr_add0_cil_typeof r)); eassumption | match goal with H3 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H3; constructor end] end ].
  - apply stmt_ret_refines_Sseq; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sif_gen; [intros v m; rewrite !cil_to_clight_expr_typeof; apply arr_ptr_ty_compat_bool_val, norm_tierc_arr_add0_cil_typeof | intros le m v; apply norm_tierc_arr_add0_cil_sound | exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sloop; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sswitch_gen; [intro v; rewrite !cil_to_clight_expr_typeof; apply arr_ptr_ty_compat_sem_switch_arg, norm_tierc_arr_add0_cil_typeof | intros le m v; apply norm_tierc_arr_add0_cil_sound | stmt_switch_ind cases].
  - destruct oe as [re|]; [|apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _))].
    apply stmt_ret_refines_Sreturn; intros le m v [v1 [He Hc]]; exists v1; split; [apply norm_tierc_arr_add0_cil_sound; exact He | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (arr_ptr_ty_compat_sem_cast _ _ _ _ m (norm_tierc_arr_add0_cil_typeof re)); exact Hc].
  - apply stmt_ret_refines_Slabel.
Qed.

(* === 3. Soundness of SSA temp volatile strip, vol-ptr NULL, & vstore inline === *)

Definition outer_vol_ty_compat (t1 t2 : Ctypes.type) : Prop :=
  exists b1 b2, t1 = to_ctype b1 /\ t2 = to_ctype b2 /\ tierc_strip_outer_vol b1 = tierc_strip_outer_vol b2.
Lemma outer_vol_ty_compat_refl : forall b, outer_vol_ty_compat (to_ctype b) (to_ctype b).
Proof. intro b; exists b, b; auto. Qed.
Lemma outer_vol_ty_compat_strip : forall b, outer_vol_ty_compat (to_ctype b) (to_ctype (tierc_strip_outer_vol b)).
Proof. intro b; exists b, (tierc_strip_outer_vol b); repeat split; destruct b; reflexivity. Qed.
Lemma outer_vol_btype_cases : forall b1 b2,
  tierc_strip_outer_vol b1 = tierc_strip_outer_vol b2 ->
  (b1 = BTvoid /\ b2 = BTvoid) \/ (exists sz sg v1 v2, b1 = BTint sz sg v1 /\ b2 = BTint sz sg v2) \/
  (exists sg v1 v2, b1 = BTlong sg v1 /\ b2 = BTlong sg v2) \/ (exists f v1 v2, b1 = BTfloat f v1 /\ b2 = BTfloat f v2) \/
  (exists p v1 v2, b1 = BTpointer p v1 /\ b2 = BTpointer p v2) \/ (exists el n v1 v2, b1 = BTarray el n v1 /\ b2 = BTarray el n v2) \/
  (exists cid v1 v2, b1 = BTstruct cid v1 /\ b2 = BTstruct cid v2) \/ (exists cid v1 v2, b1 = BTunion cid v1 /\ b2 = BTunion cid v2) \/
  (exists a r, b1 = BTfunction a r /\ b2 = BTfunction a r).
Proof. intros b1 b2 H; destruct b1, b2; simpl in H; try discriminate; inv H;
    [ left; auto | right; left; repeat eexists | right; right; left; repeat eexists
    | right; right; right; left; repeat eexists | right; right; right; right; left; repeat eexists
    | right; right; right; right; right; left; repeat eexists | right; right; right; right; right; right; left; repeat eexists
    | right; right; right; right; right; right; right; left; repeat eexists | right; right; right; right; right; right; right; right; repeat eexists ].
Qed.

Ltac dest_ov H :=
  destruct (outer_vol_btype_cases _ _ H) as
    [[-> ->] | [[? [? [? [? [-> ->]]]]] | [[? [? [? [-> ->]]]] | [[? [? [? [-> ->]]]] |
     [[? [? [? [-> ->]]]] | [[? [? [? [? [-> ->]]]]] | [[? [? [? [-> ->]]]] | [[? [? [? [-> ->]]]] | [? [? [-> ->]]]]]]]]]]].
Lemma outer_vol_struct_eq : forall b1 b2 cid a,
  tierc_strip_outer_vol b1 = tierc_strip_outer_vol b2 -> to_ctype b1 = Tstruct cid a -> exists a', to_ctype b2 = Tstruct cid a'.
Proof. intros b1 b2 cid a H E; destruct b1, b2; simpl in *; try discriminate; inv H; inv E; eexists; reflexivity. Qed.
Lemma outer_vol_union_eq : forall b1 b2 cid a,
  tierc_strip_outer_vol b1 = tierc_strip_outer_vol b2 -> to_ctype b1 = Tunion cid a -> exists a', to_ctype b2 = Tunion cid a'.
Proof. intros b1 b2 cid a H E; destruct b1, b2; simpl in *; try discriminate; inv H; inv E; eexists; reflexivity. Qed.
Lemma outer_vol_ty_compat_bool_val : forall v t1 t2 m, outer_vol_ty_compat t1 t2 -> Cop.bool_val v t1 m = Cop.bool_val v t2 m.
Proof. intros v t1 t2 m [b1 [b2 [-> [-> H]]]]; dest_ov H; reflexivity. Qed.
Lemma outer_vol_ty_compat_sem_unop : forall op v t1 t2 m,
  outer_vol_ty_compat t1 t2 -> Cop.sem_unary_operation op v t1 m = Cop.sem_unary_operation op v t2 m.
Proof. intros op v t1 t2 m [b1 [b2 [-> [-> H]]]]; dest_ov H; destruct op; try destruct x; try destruct x0; reflexivity. Qed.
Lemma outer_vol_ty_compat_sem_cast_src : forall v t1 t2 dst m,
  outer_vol_ty_compat t1 t2 -> Cop.sem_cast v t1 dst m = Cop.sem_cast v t2 dst m.
Proof. intros v t1 t2 dst m [b1 [b2 [-> [-> H]]]]; dest_ov H; destruct dst as [|[] [] ?|[] ?|[] ?|? ?|? ? ?|? ?|? ?|? ?]; try destruct x; try destruct x0; reflexivity. Qed.
Lemma outer_vol_ty_compat_sem_cast_dst : forall v src t1 t2 m,
  outer_vol_ty_compat t1 t2 -> Cop.sem_cast v src t1 m = Cop.sem_cast v src t2 m.
Proof. intros v src t1 t2 m [b1 [b2 [-> [-> H]]]]; dest_ov H; destruct src as [|[] [] ?|[] ?|[] ?|? ?|? ? ?|? ?|? ?|? ?]; try destruct x; try destruct x0; reflexivity. Qed.
Lemma outer_vol_ty_compat_sem_binop : forall ce op v1 t1 t1' v2 t2 t2' m,
  outer_vol_ty_compat t1 t1' -> outer_vol_ty_compat t2 t2' ->
  Cop.sem_binary_operation ce op v1 t1 v2 t2 m = Cop.sem_binary_operation ce op v1 t1' v2 t2' m.
Proof. intros ce op v1 t1 t1' v2 t2 t2' m [b1 [b1' [-> [-> H1]]]] [b2 [b2' [-> [-> H2]]]].
  assert (Htc : forall a b, tierc_strip_outer_vol a = tierc_strip_outer_vol b -> forall t,
    Cop.classify_binarith (to_ctype a) t = Cop.classify_binarith (to_ctype b) t /\ Cop.classify_binarith t (to_ctype a) = Cop.classify_binarith t (to_ctype b) /\
    Cop.classify_add (to_ctype a) t = Cop.classify_add (to_ctype b) t /\ Cop.classify_add t (to_ctype a) = Cop.classify_add t (to_ctype b) /\
    Cop.classify_sub (to_ctype a) t = Cop.classify_sub (to_ctype b) t /\ Cop.classify_sub t (to_ctype a) = Cop.classify_sub t (to_ctype b) /\
    Cop.classify_shift (to_ctype a) t = Cop.classify_shift (to_ctype b) t /\ Cop.classify_shift t (to_ctype a) = Cop.classify_shift t (to_ctype b) /\
    Cop.classify_cmp (to_ctype a) t = Cop.classify_cmp (to_ctype b) t /\ Cop.classify_cmp t (to_ctype a) = Cop.classify_cmp t (to_ctype b))
    by (intros a b Hab t; dest_ov Hab; destruct t as [|[] [] ?|[] ?|[] ?|? ?|? ? ?|? ?|? ?|? ?]; try destruct x; try destruct x0; repeat split; reflexivity).
  destruct (Htc b1 b1' H1 (to_ctype b2)) as [Hb1 [_ [Ha1 [_ [Hs1 [_ [Hsh1 [_ [Hc1 _]]]]]]]]].
  destruct (Htc b2 b2' H2 (to_ctype b1')) as [_ [Hb2 [_ [Ha2 [_ [Hs2 [_ [Hsh2 [_ Hc2]]]]]]]]].
  assert (Hba : Cop.classify_binarith (to_ctype b1) (to_ctype b2) = Cop.classify_binarith (to_ctype b1') (to_ctype b2')) by congruence.
  assert (Hadd : Cop.classify_add (to_ctype b1) (to_ctype b2) = Cop.classify_add (to_ctype b1') (to_ctype b2')) by congruence.
  assert (Hsub : Cop.classify_sub (to_ctype b1) (to_ctype b2) = Cop.classify_sub (to_ctype b1') (to_ctype b2')) by congruence.
  assert (Hsh : Cop.classify_shift (to_ctype b1) (to_ctype b2) = Cop.classify_shift (to_ctype b1') (to_ctype b2')) by congruence.
  assert (Hcmp : Cop.classify_cmp (to_ctype b1) (to_ctype b2) = Cop.classify_cmp (to_ctype b1') (to_ctype b2')) by congruence.
  assert (Hc1' : forall d, Cop.sem_cast v1 (to_ctype b1) d m = Cop.sem_cast v1 (to_ctype b1') d m) by (intro d; apply outer_vol_ty_compat_sem_cast_src; exists b1, b1'; auto).
  assert (Hc2' : forall d, Cop.sem_cast v2 (to_ctype b2) d m = Cop.sem_cast v2 (to_ctype b2') d m) by (intro d; apply outer_vol_ty_compat_sem_cast_src; exists b2, b2'; auto).
  destruct op; simpl; unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr, Cop.sem_cmp, Cop.sem_binarith, Cop.sem_shift;
    rewrite ?Hadd, ?Hsub, ?Hsh, ?Hcmp, ?Hba, ?Hc1', ?Hc2'; reflexivity.
Qed.
Lemma outer_vol_ty_compat_sem_switch_arg : forall v t1 t2, outer_vol_ty_compat t1 t2 -> Cop.sem_switch_arg v t1 = Cop.sem_switch_arg v t2.
Proof. intros v t1 t2 [b1 [b2 [-> [-> H]]]]; dest_ov H; reflexivity. Qed.
Lemma outer_vol_ty_compat_classify_fun : forall t1 t2, outer_vol_ty_compat t1 t2 -> Cop.classify_fun t1 = Cop.classify_fun t2.
Proof. intros t1 t2 [b1 [b2 [-> [-> H]]]]; dest_ov H; try destruct x; reflexivity. Qed.

Definition tierc_null_shape (e : Clight.expr) : Prop :=
  (exists sz sg, e = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
  (exists sg, e = Clight.Econst_long Int64.zero (Tlong sg noattr)) \/
  (exists z pt, e = Clight.Ecast z (Tpointer pt noattr) /\
     ((exists sz sg, z = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
      (exists sg, z = Clight.Econst_long Int64.zero (Tlong sg noattr)))).
Lemma tierc_null_eval_cast_iff : forall ge eenv le m e,
  tierc_null_shape e -> forall pt2 a2 v,
    (exists v1, Clight.eval_expr ge eenv le m e v1 /\ Cop.sem_cast v1 (Clight.typeof e) (Tpointer pt2 a2) m = Some v) <->
    (exists v1, Clight.eval_expr ge eenv le m (Clight.Ecast (Clight.Econst_int Int.zero (Tint I32 Signed noattr)) (Tpointer pt2 noattr)) v1 /\ Cop.sem_cast v1 (Tpointer pt2 noattr) (Tpointer pt2 a2) m = Some v).
Proof. intros ge eenv le m e Hshape pt2 a2 v.
  assert (Hca : forall v0 t0, Cop.sem_cast v0 t0 (Tpointer pt2 a2) m = Cop.sem_cast v0 t0 (Tpointer pt2 noattr) m)
    by (intros v0 [|[] [] ?|[] ?|[] ?|? ?|? ? ?|? ?|? ?|? ?]; reflexivity).
  pose proof (eval_null_zero_or_ptr_eval ge eenv le m e Hshape pt2 v) as Hiff.
  split; intros [v1 [He Hc]]; rewrite Hca in Hc;
    [ destruct (proj1 Hiff (ex_intro _ v1 (conj He Hc))) as [v2 [He2 Hc2]] | destruct (proj2 Hiff (ex_intro _ v1 (conj He Hc))) as [v2 [He2 Hc2]] ];
    (exists v2; split; [exact He2 | rewrite Hca; exact Hc2]).
Qed.
Lemma tierc_is_null_zero_or_ptr_cil_shape : forall e, tierc_is_null_zero_or_ptr_cil e = true -> tierc_null_shape (cil_to_clight_expr e).
Proof. intros e H; unfold tierc_is_null_zero_or_ptr_cil in H; apply orb_true_iff in H as [Hz | Hc];
    [ destruct e; simpl in Hz; try discriminate; [destruct ty as [|sz sg []| | | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; left; exists (to_intsize sz), (to_signedness sg); reflexivity | destruct ty as [| |sg []| | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; right; left; exists (to_signedness sg); reflexivity]
    | destruct e; try discriminate; destruct ty as [| | | |pt []| | | |]; try discriminate; right; right; exists (cil_to_clight_expr e), (to_ctype pt); split; [reflexivity|];
      destruct e; simpl in Hc; try discriminate; [destruct ty as [|sz sg []| | | | | | |]; try discriminate; apply Z.eqb_eq in Hc; subst v; left; exists (to_intsize sz), (to_signedness sg); reflexivity | destruct ty as [| |sg []| | | | | |]; try discriminate; apply Z.eqb_eq in Hc; subst v; right; exists (to_signedness sg); reflexivity] ].
Qed.
Lemma tierc_is_null_zero_or_ptr_clight_shape : forall e, tierc_is_null_zero_or_ptr_clight e = true -> tierc_null_shape (to_clight_expr e).
Proof. intros e H; unfold tierc_is_null_zero_or_ptr_clight in H; apply orb_true_iff in H as [Hz | Hc];
    [ destruct e; simpl in Hz; try discriminate; [destruct ty as [|sz sg []| | | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; left; exists (to_intsize sz), (to_signedness sg); reflexivity | destruct ty as [| |sg []| | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; right; left; exists (to_signedness sg); reflexivity]
    | destruct e; try discriminate; destruct ty as [| | | |pt []| | | |]; try discriminate; right; right; exists (to_clight_expr e), (to_ctype pt); split; [reflexivity|];
      destruct e; simpl in Hc; try discriminate; [destruct ty as [|sz sg []| | | | | | |]; try discriminate; apply Z.eqb_eq in Hc; subst v; left; exists (to_intsize sz), (to_signedness sg); reflexivity | destruct ty as [| |sg []| | | | | |]; try discriminate; apply Z.eqb_eq in Hc; subst v; right; exists (to_signedness sg); reflexivity] ].
Qed.
Lemma tierc_eval_cmp_null_vol_eq : forall ge eenv le m op a b a_n pt_a v,
  (op = BEq \/ op = BNe) -> Clight.typeof a = to_ctype pt_a -> tierc_ptr_target_of_btype pt_a <> None -> tierc_null_shape b ->
  forall pt2 ty, a_n = Clight.Ecast (Clight.Econst_int Int.zero (Tint I32 Signed noattr)) (Tpointer pt2 noattr) ->
    (Clight.eval_expr ge eenv le m (Clight.Ebinop (to_clight_binop op) a b ty) v <-> Clight.eval_expr ge eenv le m (Clight.Ebinop (to_clight_binop op) a a_n ty) v) /\
    (Clight.eval_expr ge eenv le m (Clight.Ebinop (to_clight_binop op) b a ty) v <-> Clight.eval_expr ge eenv le m (Clight.Ebinop (to_clight_binop op) a_n a ty) v).
Proof. intros ge eenv le m op a b a_n pt_a v Hop Hta Hptr Hb pt2 ty ->.
  assert (Htc : exists pt0, Ctypes.typeconv (to_ctype pt_a) = Tpointer pt0 noattr)
    by (destruct pt_a as [| | | |p pv|el ln av| | |]; simpl in Hptr; try congruence; [exists (to_ctype p) | exists (to_ctype el)]; reflexivity).
  destruct Htc as [pt0 Htc].
  assert (Han : forall v2, Clight.eval_expr ge eenv le m (Clight.Ecast (Clight.Econst_int Int.zero (Tint I32 Signed noattr)) (Tpointer pt2 noattr)) v2 <-> v2 = Vlong Int64.zero)
    by (intro v2; split; [intro H; inv_eval H; match goal with H0 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _, H1 : Cop.sem_cast _ _ _ _ = Some _ |- _ => inv_eval H0; unfold Cop.sem_cast in H1; simpl in H1; change Archi.ptr64 with true in H1; inv H1; reflexivity end | intros ->; eapply Clight.eval_Ecast; [apply Clight.eval_Econst_int | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity]]).
  assert (Hsem_r : forall v1, exists v_b, (forall v2, Clight.eval_expr ge eenv le m b v2 <-> v2 = v_b) /\
    Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op) v1 (to_ctype pt_a) v_b (Clight.typeof b) m = Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op) v1 (to_ctype pt_a) (Vlong Int64.zero) (Tpointer pt2 noattr) m /\
    Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op) v_b (Clight.typeof b) v1 (to_ctype pt_a) m = Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op) (Vlong Int64.zero) (Tpointer pt2 noattr) v1 (to_ctype pt_a) m).
  { intro v1; destruct Hb as [[sz [sg ->]] | [[sg ->] | [z [pt [-> [[sz [sg ->]] | [sg ->]]]]]]];
    [ exists (Vint Int.zero) | exists (Vlong Int64.zero) | exists (Vlong Int64.zero) | exists (Vlong Int64.zero) ]; repeat split;
    try (intro H; inv_eval H; reflexivity); try (intros ->; constructor);
    try (intro H; inv_eval H; match goal with H0 : Clight.eval_expr _ _ _ _ _ _, H1 : Cop.sem_cast _ _ _ _ = Some _ |- _ => inv_eval H0; unfold Cop.sem_cast in H1; try destruct sg; simpl in H1; change Archi.ptr64 with true in H1; inv H1; reflexivity end);
    try (intros ->; eapply Clight.eval_Ecast; [constructor | unfold Cop.sem_cast; try destruct sg; simpl; change Archi.ptr64 with true; reflexivity]);
    destruct Hop as [-> | ->]; simpl; unfold Cop.sem_cmp, Cop.classify_cmp; rewrite Htc; try destruct sz; try destruct sg; simpl; change Archi.ptr64 with true; reflexivity. }
  split; (split; intro H; inv_eval H);
    [ match goal with Ha : Clight.eval_expr _ _ _ _ a ?v1, Hb0 : Clight.eval_expr _ _ _ _ b ?v2, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => destruct (Hsem_r v1) as [vb [Hvb [Hsr _]]]; apply Hvb in Hb0; subst v2; rewrite Hta, Hsr in Hs; eapply Clight.eval_Ebinop; [exact Ha | apply Han; reflexivity | rewrite Hta; exact Hs] end
    | match goal with Ha : Clight.eval_expr _ _ _ _ a ?v1, Hb0 : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v2, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => destruct (Hsem_r v1) as [vb [Hvb [Hsr _]]]; apply Han in Hb0; subst v2; rewrite Hta in Hs; simpl in Hs; rewrite <- Hsr in Hs; eapply Clight.eval_Ebinop; [exact Ha | apply Hvb; reflexivity | rewrite Hta; exact Hs] end
    | match goal with Ha : Clight.eval_expr _ _ _ _ a ?v1, Hb0 : Clight.eval_expr _ _ _ _ b ?v2, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => destruct (Hsem_r v1) as [vb [Hvb [_ Hsl]]]; apply Hvb in Hb0; subst v2; rewrite Hta, Hsl in Hs; eapply Clight.eval_Ebinop; [apply Han; reflexivity | exact Ha | rewrite Hta; exact Hs] end
    | match goal with Ha : Clight.eval_expr _ _ _ _ a ?v1, Hb0 : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v2, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => destruct (Hsem_r v1) as [vb [Hvb [_ Hsl]]]; apply Han in Hb0; subst v2; rewrite Hta in Hs; simpl in Hs; rewrite <- Hsl in Hs; eapply Clight.eval_Ebinop; [apply Hvb; reflexivity | exact Ha | rewrite Hta; exact Hs] end ].
Qed.
Lemma tierc_cast_idemp_outer_vol_iff : forall ge eenv le m dst_ty tc inner v,
  tierc_is_nonvol_scalar (tierc_strip_outer_vol dst_ty) = true ->
  tierc_strip_outer_vol tc = tierc_strip_outer_vol dst_ty ->
  (exists v1, Clight.eval_expr ge eenv le m (Clight.Ecast inner (to_ctype tc)) v1 /\ Cop.sem_cast v1 (to_ctype tc) (to_ctype dst_ty) m = Some v) <->
  (exists v1, Clight.eval_expr ge eenv le m inner v1 /\ Cop.sem_cast v1 (Clight.typeof inner) (to_ctype dst_ty) m = Some v).
Proof. intros ge eenv le m dst_ty tc inner v Hsc Htc.
  assert (Hsc_e : CilClightExprNorm.is_nonvol_scalar_btype (tierc_strip_outer_vol dst_ty) = true) by (destruct dst_ty; simpl in Hsc |- *; exact Hsc).
  assert (Hcd : forall v0 t0, Cop.sem_cast v0 t0 (to_ctype dst_ty) m = Cop.sem_cast v0 t0 (to_ctype (tierc_strip_outer_vol dst_ty)) m) by (intros v0 t0; apply outer_vol_ty_compat_sem_cast_dst, outer_vol_ty_compat_strip).
  assert (Hct : forall v0 t0, Cop.sem_cast v0 t0 (to_ctype tc) m = Cop.sem_cast v0 t0 (to_ctype (tierc_strip_outer_vol dst_ty)) m) by (intros v0 t0; rewrite <- Htc; apply outer_vol_ty_compat_sem_cast_dst, outer_vol_ty_compat_strip).
  assert (Hcs : forall v0 d0, Cop.sem_cast v0 (to_ctype tc) d0 m = Cop.sem_cast v0 (to_ctype (tierc_strip_outer_vol dst_ty)) d0 m) by (intros v0 d0; rewrite <- Htc; apply outer_vol_ty_compat_sem_cast_src, outer_vol_ty_compat_strip).
  split; intros [v1 [Hev Hc]];
    [ inv_eval Hev; lazymatch goal with Hi : Clight.eval_expr _ _ _ _ inner ?v0, Hci : Cop.sem_cast ?v0 _ _ m = Some v1 |- _ =>
        rewrite Hcd, Hcs in Hc; rewrite Hct in Hci; pose proof (sem_cast_idempotent_scalar _ _ _ _ _ Hsc_e Hci) as Hid; rewrite Hid in Hc; inv Hc; exists v0; split; [exact Hi | rewrite Hcd; exact Hci] end
    | rewrite Hcd in Hc; exists v; split; [eapply Clight.eval_Ecast; [exact Hev | rewrite Hct; exact Hc] | rewrite Hcd, Hcs; exact (sem_cast_idempotent_scalar _ _ _ _ _ Hsc_e Hc)] ].
Qed.

Ltac vol_cast_null_iff Hiff :=
  let H := fresh "H" in let Hex := fresh "Hex" in let v2 := fresh "v2" in let He1 := fresh "He1" in let Hc1 := fresh "Hc1" in
  simpl; lazymatch goal with |- Clight.eval_expr ?ge ?eenv ?le ?m (Clight.Ecast ?e' (Tpointer ?pt0 _)) ?v <-> _ =>
    split; intro H; inv_eval H;
    [ assert (Hex : exists v2, Clight.eval_expr ge eenv le m e' v2 /\ Cop.sem_cast v2 (Clight.typeof e') (Tpointer pt0 noattr) m = Some v) by eauto;
      apply Hiff in Hex as [v2 [He1 Hc1]]; inv_eval He1; unfold Cop.sem_cast in Hc1; simpl in Hc1; change Archi.ptr64 with true in Hc1; destruct v2; try discriminate; inv Hc1; eapply Clight.eval_Ecast; eassumption
    | lazymatch goal with Hev : Clight.eval_expr _ _ _ _ _ ?vx, Hcv : Cop.sem_cast ?vx _ _ _ = Some v |- _ =>
        assert (Hex : exists v2, Clight.eval_expr ge eenv le m (Clight.Ecast (Clight.Econst_int Int.zero (Tint I32 Signed noattr)) (Tpointer pt0 noattr)) v2 /\ Cop.sem_cast v2 (Tpointer pt0 noattr) (Tpointer pt0 noattr) m = Some v)
          by (exists v; split; [eapply Clight.eval_Ecast; eassumption | inv_eval Hev; unfold Cop.sem_cast in Hcv |- *; simpl in Hcv |- *; change Archi.ptr64 with true in Hcv |- *; inv Hcv; reflexivity]);
        apply Hiff in Hex as [v2 [He1 Hc1]]; eapply Clight.eval_Ecast; [exact He1 | exact Hc1] end ] end.

Ltac vol_field_iff IHev ty_lem emb_ty e0 :=
  let Hlv := fresh "Hlv" in let H := fresh "H" in let b1 := fresh "b1" in let b2 := fresh "b2" in
  let Ht1 := fresh "Ht1" in let Ht2 := fresh "Ht2" in let Hst := fresh "Hst" in let a' := fresh "a'" in let Ha' := fresh "Ha'" in
  lazymatch goal with |- _ /\ ?Q =>
    assert (Hlv : Q);
    [ intros ? ? ?; pose proof (ty_lem e0) as [b1 [b2 [Ht1 [Ht2 Hst]]]]; split; intro H; simpl in H |- *; inv H;
      [ lazymatch goal with He : Clight.typeof _ = Tstruct ?cid ?a |- _ => rewrite emb_ty, Ht1 in He; destruct (outer_vol_struct_eq _ _ _ _ Hst He) as [a' Ha']; eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite emb_ty, Ht2; exact Ha' | eassumption | eassumption] end
      | lazymatch goal with He : Clight.typeof _ = Tunion ?cid ?a |- _ => rewrite emb_ty, Ht1 in He; destruct (outer_vol_union_eq _ _ _ _ Hst He) as [a' Ha']; eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite emb_ty, Ht2; exact Ha' | eassumption | eassumption] end
      | lazymatch goal with He : Clight.typeof _ = Tstruct ?cid ?a |- _ => rewrite emb_ty, Ht2 in He; destruct (outer_vol_struct_eq _ _ _ _ (eq_sym Hst) He) as [a' Ha']; eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite emb_ty, Ht1; exact Ha' | eassumption | eassumption] end
      | lazymatch goal with He : Clight.typeof _ = Tunion ?cid ?a |- _ => rewrite emb_ty, Ht2 in He; destruct (outer_vol_union_eq _ _ _ _ (eq_sym Hst) He) as [a' Ha']; eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite emb_ty, Ht1; exact Ha' | eassumption | eassumption] end ]
    | split; [intro; simpl; split; intro H; inv H; (eapply Clight.eval_Elvalue; [apply Hlv; eassumption | eassumption]) | exact Hlv] ] end.
Lemma norm_tierc_vol_temp_cil_typeof : forall e,
  outer_vol_ty_compat (to_ctype (cil_typeof e)) (to_ctype (cil_typeof (norm_tierc_vol_temp_cil e))).
Proof. induction e; simpl; try apply outer_vol_ty_compat_refl; [apply outer_vol_ty_compat_strip | unfold norm_binop_vol_temp_cil; destruct op; apply outer_vol_ty_compat_refl |].
  destruct ty as [| | | |pt []| | | |]; try apply outer_vol_ty_compat_refl; destruct (tierc_is_null_zero_or_ptr_cil _); apply outer_vol_ty_compat_refl.
Qed.
Lemma norm_tierc_vol_temp_lval_cil_typeof : forall lv, cil_lval_typeof (norm_tierc_vol_temp_lval_cil lv) = cil_lval_typeof lv.
Proof. destruct lv; reflexivity. Qed.
Lemma norm_tierc_vol_temp_lval_cil_to_expr : forall lv,
  cil_lval_to_expr (norm_tierc_vol_temp_lval_cil lv) = norm_tierc_vol_temp_cil (cil_lval_to_expr lv).
Proof. induction lv; simpl; try reflexivity; f_equal; exact IHlv. Qed.

Lemma norm_tierc_vol_temp_cil_sound : forall ge eenv le m e,
  (forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v <-> Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_tierc_vol_temp_cil e)) v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge eenv le m (cil_to_clight_expr e) loc ofs bf <-> Clight.eval_lvalue ge eenv le m (cil_to_clight_expr (norm_tierc_vol_temp_cil e)) loc ofs bf).
Proof. intros ge eenv le m e; induction e; try (split; [intro; tauto | intros; tauto]).
  - split; [intro v; simpl; split; intro H; inv_eval H; constructor; assumption | intros loc ofs bf; simpl; split; intro H; inv H].
  - destruct IHe as [IHev _]; deref_iff IHev.
  - destruct IHe as [_ IHlv]; addrof_iff IHlv.
  - destruct IHe as [IHev _]; split; [intro v; simpl; split; intro H; inv_eval H; eapply Clight.eval_Eunop; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_unop _ _ _ _ m (norm_tierc_vol_temp_cil_typeof e)); eassumption | apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite (outer_vol_ty_compat_sem_unop _ _ _ _ m (norm_tierc_vol_temp_cil_typeof e)); eassumption] | intros loc ofs bf; simpl; split; intro H; inv H].
  - destruct IHe1 as [IH1 _], IHe2 as [IH2 _]; split; [|intros loc ofs bf; simpl; unfold norm_binop_vol_temp_cil; destruct op; split; intro H; inv H].
    intro v; assert (Hstep : Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op e1 e2 ty)) v <-> Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op (norm_tierc_vol_temp_cil e1) (norm_tierc_vol_temp_cil e2) ty)) v)
      by (split; intro H; inv_eval H; eapply Clight.eval_Ebinop; [apply IH1; eassumption | apply IH2; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_binop _ _ _ _ _ _ _ _ m (norm_tierc_vol_temp_cil_typeof e1) (norm_tierc_vol_temp_cil_typeof e2)); eassumption | apply IH1; eassumption | apply IH2; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite (outer_vol_ty_compat_sem_binop _ _ _ _ _ _ _ _ m (norm_tierc_vol_temp_cil_typeof e1) (norm_tierc_vol_temp_cil_typeof e2)); eassumption]).
    rewrite Hstep; cbn [norm_tierc_vol_temp_cil]; unfold norm_binop_vol_temp_cil; set (a' := norm_tierc_vol_temp_cil e1); set (b' := norm_tierc_vol_temp_cil e2).
    assert (Hcmp : forall op0, (op0 = BEq \/ op0 = BNe) -> Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op0 a' b' ty)) v <-> Clight.eval_expr ge eenv le m (cil_to_clight_expr (let a1 := match tierc_ptr_target_of_btype (cil_typeof b') with Some pt => tierc_retarget_null_cil pt a' | None => a' end in let b1 := match tierc_ptr_target_of_btype (cil_typeof a1) with Some pt => tierc_retarget_null_cil pt b' | None => b' end in CEBinop op0 a1 b1 ty)) v).
    { intros op0 Hop0; assert (H1 : Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op0 a' b' ty)) v <-> Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op0 (match tierc_ptr_target_of_btype (cil_typeof b') with Some pt => tierc_retarget_null_cil pt a' | None => a' end) b' ty)) v)
        by (destruct (tierc_ptr_target_of_btype (cil_typeof b')) as [pt|] eqn:Hpb; [|tauto]; destruct pt as [| | | |pt0 pv0| | | |]; simpl; try tauto; destruct (tierc_is_null_zero_or_ptr_cil a') eqn:Hza; [|tauto]; apply (proj2 (tierc_eval_cmp_null_vol_eq ge eenv le m op0 (cil_to_clight_expr b') (cil_to_clight_expr a') _ (cil_typeof b') v Hop0 (cil_to_clight_expr_typeof b') ltac:(rewrite Hpb; discriminate) (tierc_is_null_zero_or_ptr_cil_shape a' Hza) (to_ctype pt0) (to_ctype ty) eq_refl)));
      rewrite H1; cbv zeta; set (a1 := match tierc_ptr_target_of_btype (cil_typeof b') with Some pt => tierc_retarget_null_cil pt a' | None => a' end);
      destruct (tierc_ptr_target_of_btype (cil_typeof a1)) as [pt|] eqn:Hpa; [|tauto]; destruct pt as [| | | |pt0 pv0| | | |]; simpl; try tauto; destruct (tierc_is_null_zero_or_ptr_cil b') eqn:Hzb; [|tauto];
      apply (proj1 (tierc_eval_cmp_null_vol_eq ge eenv le m op0 (cil_to_clight_expr a1) (cil_to_clight_expr b') _ (cil_typeof a1) v Hop0 (cil_to_clight_expr_typeof a1) ltac:(rewrite Hpa; discriminate) (tierc_is_null_zero_or_ptr_cil_shape b' Hzb) (to_ctype pt0) (to_ctype ty) eq_refl)). }
    destruct op; try tauto; apply Hcmp; auto.
  - destruct IHe as [IHev _]; split; [|intros loc ofs bf; simpl; destruct ty as [| | | |pt []| | | |]; try (split; intro H; inv H; fail); destruct (tierc_is_null_zero_or_ptr_cil _); split; intro H; inv H].
    intro v; assert (Hstep : Clight.eval_expr ge eenv le m (cil_to_clight_expr (CECast e ty)) v <-> Clight.eval_expr ge eenv le m (cil_to_clight_expr (CECast (norm_tierc_vol_temp_cil e) ty)) v)
      by (split; intro H; inv_eval H; eapply Clight.eval_Ecast; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_cil_typeof e)); eassumption | apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_cil_typeof e)); eassumption]).
    rewrite Hstep; simpl; destruct ty as [| | | |pt []| | | |]; try tauto; destruct (tierc_is_null_zero_or_ptr_cil (norm_tierc_vol_temp_cil e)) eqn:Hz; [|tauto].
    pose proof (tierc_null_eval_cast_iff ge eenv le m (cil_to_clight_expr (norm_tierc_vol_temp_cil e)) (tierc_is_null_zero_or_ptr_cil_shape _ Hz) (to_ctype pt) noattr v) as Hiff; vol_cast_null_iff Hiff.
  - destruct IHe as [IHev _]; vol_field_iff IHev norm_tierc_vol_temp_cil_typeof cil_to_clight_expr_typeof e.
Qed.
Lemma tierc_strip_implicit_cast_cil_sound : forall ge eenv le m dst_ty e v,
  (exists v1, Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v1 /\ Cop.sem_cast v1 (Clight.typeof (cil_to_clight_expr e)) (to_ctype dst_ty) m = Some v) <->
  (exists v1, Clight.eval_expr ge eenv le m (cil_to_clight_expr (tierc_strip_implicit_cast_cil dst_ty e)) v1 /\ Cop.sem_cast v1 (Clight.typeof (cil_to_clight_expr (tierc_strip_implicit_cast_cil dst_ty e))) (to_ctype dst_ty) m = Some v).
Proof. intros ge eenv le m dst_ty e v; unfold tierc_strip_implicit_cast_cil.
  assert (Hret : (exists v1, Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v1 /\ Cop.sem_cast v1 (Clight.typeof (cil_to_clight_expr e)) (to_ctype dst_ty) m = Some v) <->
                 (exists v1, Clight.eval_expr ge eenv le m (cil_to_clight_expr (tierc_retarget_null_cil dst_ty e)) v1 /\ Cop.sem_cast v1 (Clight.typeof (cil_to_clight_expr (tierc_retarget_null_cil dst_ty e))) (to_ctype dst_ty) m = Some v))
    by (unfold tierc_retarget_null_cil; destruct dst_ty as [| | | |pt pv| | | |]; try tauto; destruct (tierc_is_null_zero_or_ptr_cil e) eqn:Hz; [|tauto]; apply (tierc_null_eval_cast_iff ge eenv le m (cil_to_clight_expr e) (tierc_is_null_zero_or_ptr_cil_shape e Hz) (to_ctype pt) (to_attr pv) v)).
  rewrite Hret; set (e1 := tierc_retarget_null_cil dst_ty e); destruct (tierc_is_nonvol_scalar (tierc_strip_outer_vol dst_ty)) eqn:Hsc; [|tauto].
  destruct e1 as [| | | | | | | | | |inner tc| | | | | |]; try tauto; destruct (btype_eqb (tierc_strip_outer_vol tc) (tierc_strip_outer_vol dst_ty) && negb (is_int_const_cil inner)) eqn:Hg; [|tauto].
  apply andb_true_iff in Hg as [Htc _]; apply btype_eqb_eq in Htc; apply tierc_cast_idemp_outer_vol_iff; assumption.
Qed.

Lemma norm_tierc_vol_temp_stmt_cil_sound : forall fe ge eenv ret_ty s,
  stmt_ret_refines fe ge eenv ret_ty (cil_to_clight_stmt s) (cil_to_clight_stmt (norm_tierc_vol_temp_stmt_cil ret_ty s)).
Proof. intros fe ge eenv ret_ty s; induction s using cil_stmt_ind_full; cbn [norm_tierc_vol_temp_stmt_cil cil_to_clight_stmt]; try apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _)).
  - apply stmt_ret_refines_Sassign;
      [ rewrite !cil_to_clight_expr_typeof, !cil_lval_to_expr_typeof, norm_tierc_vol_temp_lval_cil_typeof; reflexivity
      | intros le m loc ofs bf; rewrite norm_tierc_vol_temp_lval_cil_to_expr; use_fwd_lv norm_tierc_vol_temp_cil_sound
      | intros le m v [v1 [He Hc]]; rewrite (cil_to_clight_expr_typeof (cil_lval_to_expr _)), cil_lval_to_expr_typeof, norm_tierc_vol_temp_lval_cil_typeof;
        rewrite (cil_to_clight_expr_typeof (cil_lval_to_expr _)), cil_lval_to_expr_typeof in Hc;
        apply (proj1 (tierc_strip_implicit_cast_cil_sound _ _ _ _ _ _ _)); exists v1; split; [use_fwd norm_tierc_vol_temp_cil_sound; exact He | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_cil_typeof r)); exact Hc] ].
  - apply stmt_ret_refines_Sset; intros le m v; use_fwd norm_tierc_vol_temp_cil_sound.
  - apply stmt_ret_refines_Scall_gen; [rewrite !cil_to_clight_expr_typeof; apply outer_vol_ty_compat_classify_fun, norm_tierc_vol_temp_cil_typeof | intros le m v; use_fwd norm_tierc_vol_temp_cil_sound |].
    intros le m tyargs tyres cconv vargs Hcf Hal.
    assert (Hmap : forall es tys vs, Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr es) tys vs -> Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr (map norm_tierc_vol_temp_cil es)) tys vs)
      by (clear; induction es as [|a tl IH]; intros tys vs H; simpl in H |- *; inv H; [constructor|]; econstructor; [use_fwd norm_tierc_vol_temp_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_cil_typeof a)); eassumption | apply IH; eassumption]).
    destruct (param_tys_of_fn_btype (cil_typeof (norm_tierc_vol_temp_cil f))) as [pts|] eqn:Hpts; [|apply Hmap; exact Hal]; destruct (Nat.eqb (length pts) (length args)); [|apply Hmap; exact Hal].
    assert (Htyeq : tyargs = map to_ctype pts) by (rewrite cil_to_clight_expr_typeof in Hcf; rewrite (outer_vol_ty_compat_classify_fun _ _ (norm_tierc_vol_temp_cil_typeof f)) in Hcf; unfold param_tys_of_fn_btype in Hpts; destruct (cil_typeof (norm_tierc_vol_temp_cil f)) as [| | | |pt pv| | | |]; try discriminate; [destruct pt; try discriminate |]; inv Hpts; simpl in Hcf; inv Hcf; reflexivity).
    subst tyargs; clear - Hal; revert args vargs Hal; induction pts as [|pty ptl IH]; intros [|a atl] vs H; simpl in H |- *; inv H; [constructor|].
    assert (Hex : exists v1', Clight.eval_expr ge eenv le m (cil_to_clight_expr (tierc_retarget_null_cil pty (norm_tierc_vol_temp_cil a))) v1' /\ Cop.sem_cast v1' (Clight.typeof (cil_to_clight_expr (tierc_retarget_null_cil pty (norm_tierc_vol_temp_cil a)))) (to_ctype pty) m = Some v2)
      by (unfold tierc_retarget_null_cil; destruct pty as [| | | |pt pv| | | |]; try (exists v1; split; [use_fwd norm_tierc_vol_temp_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_cil_typeof a)); eassumption]);
          destruct (tierc_is_null_zero_or_ptr_cil (norm_tierc_vol_temp_cil a)) eqn:Hz; [|exists v1; split; [use_fwd norm_tierc_vol_temp_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_cil_typeof a)); eassumption]];
          apply (proj1 (tierc_null_eval_cast_iff ge eenv le m (cil_to_clight_expr (norm_tierc_vol_temp_cil a)) (tierc_is_null_zero_or_ptr_cil_shape _ Hz) (to_ctype pt) (to_attr pv) v2)); exists v1; split; [use_fwd norm_tierc_vol_temp_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_cil_typeof a)); eassumption]).
    destruct Hex as [v1' [He1 Hc1]]; econstructor; [exact He1 | exact Hc1 | apply IH; eassumption].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor;
      [ use_fwd norm_tierc_vol_temp_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_cil_typeof a)); eassumption | match goal with H2 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H2; constructor end ].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor;
      [ use_fwd norm_tierc_vol_temp_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_cil_typeof a)); eassumption
      | lazymatch goal with H2 : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv H2; lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (cil_to_clight_expr r) ?vx, Hcv : Cop.sem_cast ?vx _ _ m = Some ?vy |- _ =>
          assert (Hex : exists v1', Clight.eval_expr ge eenv le m (cil_to_clight_expr (tierc_strip_implicit_cast_cil ty (norm_tierc_vol_temp_cil r))) v1' /\ Cop.sem_cast v1' (Clight.typeof (cil_to_clight_expr (tierc_strip_implicit_cast_cil ty (norm_tierc_vol_temp_cil r)))) (to_ctype ty) m = Some vy)
            by (apply (proj1 (tierc_strip_implicit_cast_cil_sound _ _ _ _ _ _ _)); exists vx; split; [use_fwd norm_tierc_vol_temp_cil_sound; exact Hev | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_cil_typeof r)); exact Hcv]);
          destruct Hex as [v1' [He1 Hc1]]; econstructor; [exact He1 | exact Hc1 | lazymatch goal with H3 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H3; constructor end] end end ].
  - apply stmt_ret_refines_Sseq; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sif_gen; [intros v m; rewrite !cil_to_clight_expr_typeof; apply outer_vol_ty_compat_bool_val, norm_tierc_vol_temp_cil_typeof | intros le m v; use_fwd norm_tierc_vol_temp_cil_sound | exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sloop; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sswitch_gen; [intro v; rewrite !cil_to_clight_expr_typeof; apply outer_vol_ty_compat_sem_switch_arg, norm_tierc_vol_temp_cil_typeof | intros le m v; use_fwd norm_tierc_vol_temp_cil_sound | stmt_switch_ind cases].
  - destruct oe as [re|]; [|apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _))].
    apply stmt_ret_refines_Sreturn; intros le m v [v1 [He Hc]]; apply (proj1 (tierc_strip_implicit_cast_cil_sound _ _ _ _ _ _ _)); exists v1; split; [use_fwd norm_tierc_vol_temp_cil_sound; exact He | rewrite !cil_to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_cil_typeof re)); exact Hc].
  - apply stmt_ret_refines_Slabel.
Qed.
Lemma norm_tierc_vol_temp_clight_typeof : forall e,
  outer_vol_ty_compat (to_ctype (clight_typeof e)) (to_ctype (clight_typeof (norm_tierc_vol_temp_clight e))).
Proof. induction e; simpl; try apply outer_vol_ty_compat_refl; [apply outer_vol_ty_compat_strip | unfold norm_binop_vol_temp_clight; destruct op; apply outer_vol_ty_compat_refl |].
  destruct ty as [| | | |pt []| | | |]; try apply outer_vol_ty_compat_refl; destruct (tierc_is_null_zero_or_ptr_clight _); apply outer_vol_ty_compat_refl.
Qed.
Lemma norm_tierc_vol_temp_clight_lval_typeof : forall ge eenv le m e loc ofs bf,
  Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_tierc_vol_temp_clight e)) loc ofs bf ->
  clight_typeof (norm_tierc_vol_temp_clight e) = clight_typeof e.
Proof. intros ge eenv le m e loc ofs bf H; destruct e; simpl in *; try reflexivity; try (inv H; fail);
    [ unfold norm_binop_vol_temp_clight in H; destruct op; inv H
    | destruct ty as [| | | |pt []| | | |]; try (inv H; fail); destruct (tierc_is_null_zero_or_ptr_clight _); inv H ].
Qed.

Lemma norm_tierc_vol_temp_clight_sound : forall ge eenv le m e,
  (forall v, Clight.eval_expr ge eenv le m (to_clight_expr e) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (norm_tierc_vol_temp_clight e)) v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge eenv le m (to_clight_expr e) loc ofs bf <-> Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_tierc_vol_temp_clight e)) loc ofs bf).
Proof. intros ge eenv le m e; induction e; try (split; [intro; tauto | intros; tauto]).
  - split; [intro v; simpl; split; intro H; inv_eval H; constructor; assumption | intros loc ofs bf; simpl; split; intro H; inv H].
  - destruct IHe as [IHev _]; deref_iff IHev.
  - destruct IHe as [_ IHlv]; addrof_iff IHlv.
  - destruct IHe as [IHev _]; split; [intro v; simpl; split; intro H; inv_eval H; eapply Clight.eval_Eunop; [apply IHev; eassumption | rewrite !to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_unop _ _ _ _ m (norm_tierc_vol_temp_clight_typeof e)); eassumption | apply IHev; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (outer_vol_ty_compat_sem_unop _ _ _ _ m (norm_tierc_vol_temp_clight_typeof e)); eassumption] | intros loc ofs bf; simpl; split; intro H; inv H].
  - destruct IHe1 as [IH1 _], IHe2 as [IH2 _]; split; [|intros loc ofs bf; simpl; unfold norm_binop_vol_temp_clight; destruct op; split; intro H; inv H].
    intro v; assert (Hstep : Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op e1 e2 ty)) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op (norm_tierc_vol_temp_clight e1) (norm_tierc_vol_temp_clight e2) ty)) v)
      by (split; intro H; inv_eval H; eapply Clight.eval_Ebinop; [apply IH1; eassumption | apply IH2; eassumption | rewrite !to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_binop _ _ _ _ _ _ _ _ m (norm_tierc_vol_temp_clight_typeof e1) (norm_tierc_vol_temp_clight_typeof e2)); eassumption | apply IH1; eassumption | apply IH2; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (outer_vol_ty_compat_sem_binop _ _ _ _ _ _ _ _ m (norm_tierc_vol_temp_clight_typeof e1) (norm_tierc_vol_temp_clight_typeof e2)); eassumption]).
    rewrite Hstep; cbn [norm_tierc_vol_temp_clight]; unfold norm_binop_vol_temp_clight; set (a' := norm_tierc_vol_temp_clight e1); set (b' := norm_tierc_vol_temp_clight e2).
    assert (Hcmp : forall op0, (op0 = BEq \/ op0 = BNe) -> Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op0 a' b' ty)) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (let a1 := match tierc_ptr_target_of_btype (clight_typeof b') with Some pt => tierc_retarget_null_clight pt a' | None => a' end in let b1 := match tierc_ptr_target_of_btype (clight_typeof a1) with Some pt => tierc_retarget_null_clight pt b' | None => b' end in KEBinop op0 a1 b1 ty)) v).
    { intros op0 Hop0; assert (H1 : Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op0 a' b' ty)) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op0 (match tierc_ptr_target_of_btype (clight_typeof b') with Some pt => tierc_retarget_null_clight pt a' | None => a' end) b' ty)) v)
        by (destruct (tierc_ptr_target_of_btype (clight_typeof b')) as [pt|] eqn:Hpb; [|tauto]; destruct pt as [| | | |pt0 pv0| | | |]; simpl; try tauto; destruct (tierc_is_null_zero_or_ptr_clight a') eqn:Hza; [|tauto]; apply (proj2 (tierc_eval_cmp_null_vol_eq ge eenv le m op0 (to_clight_expr b') (to_clight_expr a') _ (clight_typeof b') v Hop0 (to_clight_expr_typeof b') ltac:(rewrite Hpb; discriminate) (tierc_is_null_zero_or_ptr_clight_shape a' Hza) (to_ctype pt0) (to_ctype ty) eq_refl)));
      rewrite H1; cbv zeta; set (a1 := match tierc_ptr_target_of_btype (clight_typeof b') with Some pt => tierc_retarget_null_clight pt a' | None => a' end);
      destruct (tierc_ptr_target_of_btype (clight_typeof a1)) as [pt|] eqn:Hpa; [|tauto]; destruct pt as [| | | |pt0 pv0| | | |]; simpl; try tauto; destruct (tierc_is_null_zero_or_ptr_clight b') eqn:Hzb; [|tauto];
      apply (proj1 (tierc_eval_cmp_null_vol_eq ge eenv le m op0 (to_clight_expr a1) (to_clight_expr b') _ (clight_typeof a1) v Hop0 (to_clight_expr_typeof a1) ltac:(rewrite Hpa; discriminate) (tierc_is_null_zero_or_ptr_clight_shape b' Hzb) (to_ctype pt0) (to_ctype ty) eq_refl)). }
    destruct op; try tauto; apply Hcmp; auto.
  - destruct IHe as [IHev _]; split; [|intros loc ofs bf; simpl; destruct ty as [| | | |pt []| | | |]; try (split; intro H; inv H; fail); destruct (tierc_is_null_zero_or_ptr_clight _); split; intro H; inv H].
    intro v; assert (Hstep : Clight.eval_expr ge eenv le m (to_clight_expr (KECast e ty)) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (KECast (norm_tierc_vol_temp_clight e) ty)) v)
      by (split; intro H; inv_eval H; eapply Clight.eval_Ecast; [apply IHev; eassumption | rewrite !to_clight_expr_typeof in *; rewrite <- (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_clight_typeof e)); eassumption | apply IHev; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_clight_typeof e)); eassumption]).
    rewrite Hstep; simpl; destruct ty as [| | | |pt []| | | |]; try tauto; destruct (tierc_is_null_zero_or_ptr_clight (norm_tierc_vol_temp_clight e)) eqn:Hz; [|tauto].
    pose proof (tierc_null_eval_cast_iff ge eenv le m (to_clight_expr (norm_tierc_vol_temp_clight e)) (tierc_is_null_zero_or_ptr_clight_shape _ Hz) (to_ctype pt) noattr v) as Hiff; vol_cast_null_iff Hiff.
  - destruct IHe as [IHev _]; vol_field_iff IHev norm_tierc_vol_temp_clight_typeof to_clight_expr_typeof e.
Qed.
Lemma tierc_strip_implicit_cast_clight_sound : forall ge eenv le m dst_ty e v,
  (exists v1, Clight.eval_expr ge eenv le m (to_clight_expr e) v1 /\ Cop.sem_cast v1 (Clight.typeof (to_clight_expr e)) (to_ctype dst_ty) m = Some v) <->
  (exists v1, Clight.eval_expr ge eenv le m (to_clight_expr (tierc_strip_implicit_cast_clight dst_ty e)) v1 /\ Cop.sem_cast v1 (Clight.typeof (to_clight_expr (tierc_strip_implicit_cast_clight dst_ty e))) (to_ctype dst_ty) m = Some v).
Proof. intros ge eenv le m dst_ty e v; unfold tierc_strip_implicit_cast_clight.
  assert (Hret : (exists v1, Clight.eval_expr ge eenv le m (to_clight_expr e) v1 /\ Cop.sem_cast v1 (Clight.typeof (to_clight_expr e)) (to_ctype dst_ty) m = Some v) <->
                 (exists v1, Clight.eval_expr ge eenv le m (to_clight_expr (tierc_retarget_null_clight dst_ty e)) v1 /\ Cop.sem_cast v1 (Clight.typeof (to_clight_expr (tierc_retarget_null_clight dst_ty e))) (to_ctype dst_ty) m = Some v))
    by (unfold tierc_retarget_null_clight; destruct dst_ty as [| | | |pt pv| | | |]; try tauto; destruct (tierc_is_null_zero_or_ptr_clight e) eqn:Hz; [|tauto]; apply (tierc_null_eval_cast_iff ge eenv le m (to_clight_expr e) (tierc_is_null_zero_or_ptr_clight_shape e Hz) (to_ctype pt) (to_attr pv) v)).
  rewrite Hret; set (e1 := tierc_retarget_null_clight dst_ty e); destruct (tierc_is_nonvol_scalar (tierc_strip_outer_vol dst_ty)) eqn:Hsc; [|tauto].
  destruct e1 as [| | | | | | | | | |inner tc| | |]; try tauto; destruct (btype_eqb (tierc_strip_outer_vol tc) (tierc_strip_outer_vol dst_ty) && negb (is_int_const_clight inner)) eqn:Hg; [|tauto].
  apply andb_true_iff in Hg as [Htc _]; apply btype_eqb_eq in Htc; apply tierc_cast_idemp_outer_vol_iff; assumption.
Qed.

Lemma norm_tierc_vol_temp_stmt_clight_sound : forall fe ge eenv ret_ty s,
  stmt_ret_refines fe ge eenv ret_ty (to_clight_stmt (norm_tierc_vol_temp_stmt_clight ret_ty s)) (to_clight_stmt s).
Proof. intros fe ge eenv ret_ty s; induction s using clight_stmt_ind_full; cbn [norm_tierc_vol_temp_stmt_clight to_clight_stmt]; try apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _)).
  - intros le m t le' m' out H _; inv H.
    lazymatch goal with Hl : Clight.eval_lvalue _ _ ?le0 _ _ ?loc ?ofs ?bf, He : Clight.eval_expr _ _ ?le0 _ _ ?v2, Hc : Cop.sem_cast ?v2 _ _ m = Some ?v, Ha : Clight.assign_loc _ _ m ?loc ?ofs ?bf ?v m' |- _ =>
      pose proof (norm_tierc_vol_temp_clight_lval_typeof _ _ _ _ _ _ _ _ Hl) as Hlt; rewrite (to_clight_expr_typeof (norm_tierc_vol_temp_clight l)) in Hc, Ha;
      assert (Hex : exists v1, Clight.eval_expr ge eenv le0 m (to_clight_expr (norm_tierc_vol_temp_clight r)) v1 /\ Cop.sem_cast v1 (Clight.typeof (to_clight_expr (norm_tierc_vol_temp_clight r))) (to_ctype (clight_typeof (norm_tierc_vol_temp_clight l))) m = Some v)
        by (apply (proj2 (tierc_strip_implicit_cast_clight_sound _ _ _ _ _ _ _)); exists v2; split; [exact He | exact Hc]);
      destruct Hex as [v1 [He1 Hc1]]; rewrite Hlt in Hc1, Ha; exists Out_normal; split; [|exact I];
      eapply ClightBigstep.exec_Sassign; [use_bwd_lv norm_tierc_vol_temp_clight_sound; exact Hl | use_bwd norm_tierc_vol_temp_clight_sound; exact He1 | rewrite !to_clight_expr_typeof in *; rewrite (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_clight_typeof r)); exact Hc1 | rewrite to_clight_expr_typeof; exact Ha] end.
  - apply stmt_ret_refines_Sset; intros le m v; use_bwd norm_tierc_vol_temp_clight_sound.
  - apply stmt_ret_refines_Scall_gen; [rewrite !to_clight_expr_typeof; symmetry; apply outer_vol_ty_compat_classify_fun, norm_tierc_vol_temp_clight_typeof | intros le m v; use_bwd norm_tierc_vol_temp_clight_sound |].
    intros le m tyargs tyres cconv vargs Hcf Hal.
    assert (Hmap : forall es tys vs, Clight.eval_exprlist ge eenv le m (map to_clight_expr (map norm_tierc_vol_temp_clight es)) tys vs -> Clight.eval_exprlist ge eenv le m (map to_clight_expr es) tys vs)
      by (clear; induction es as [|a tl IH]; intros tys vs H; simpl in H |- *; inv H; [constructor|]; econstructor; [use_bwd norm_tierc_vol_temp_clight_sound; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_clight_typeof a)); eassumption | apply IH; eassumption]).
    destruct (param_tys_of_fn_btype (clight_typeof (norm_tierc_vol_temp_clight f))) as [pts|] eqn:Hpts; [|apply Hmap; exact Hal]; destruct (Nat.eqb (length pts) (length args)); [|apply Hmap; exact Hal].
    assert (Htyeq : tyargs = map to_ctype pts) by (rewrite to_clight_expr_typeof in Hcf; unfold param_tys_of_fn_btype in Hpts; destruct (clight_typeof (norm_tierc_vol_temp_clight f)) as [| | | |pt pv| | | |]; try discriminate; [destruct pt; try discriminate |]; inv Hpts; simpl in Hcf; inv Hcf; reflexivity).
    subst tyargs; clear - Hal; revert args vargs Hal; induction pts as [|pty ptl IH]; intros [|a atl] vs H; simpl in H |- *; inv H; [constructor|].
    assert (Hex : exists v1', Clight.eval_expr ge eenv le m (to_clight_expr (norm_tierc_vol_temp_clight a)) v1' /\ Cop.sem_cast v1' (Clight.typeof (to_clight_expr (norm_tierc_vol_temp_clight a))) (to_ctype pty) m = Some v2)
      by (unfold tierc_retarget_null_clight in *; destruct pty as [| | | |pt pv| | | |]; try (exists v1; split; assumption); destruct (tierc_is_null_zero_or_ptr_clight (norm_tierc_vol_temp_clight a)) eqn:Hz; [|exists v1; split; assumption];
          apply (proj2 (tierc_null_eval_cast_iff ge eenv le m (to_clight_expr (norm_tierc_vol_temp_clight a)) (tierc_is_null_zero_or_ptr_clight_shape _ Hz) (to_ctype pt) (to_attr pv) v2)); exists v1; split; assumption).
    destruct Hex as [v1' [He1 Hc1]]; econstructor; [use_bwd norm_tierc_vol_temp_clight_sound; exact He1 | rewrite !to_clight_expr_typeof in *; rewrite (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_clight_typeof a)); exact Hc1 | apply IH; eassumption].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor;
      [ use_bwd norm_tierc_vol_temp_clight_sound; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_clight_typeof a)); eassumption | match goal with H2 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H2; constructor end ].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor;
      [ use_bwd norm_tierc_vol_temp_clight_sound; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_clight_typeof a)); eassumption
      | lazymatch goal with H2 : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv H2; lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (to_clight_expr (tierc_strip_implicit_cast_clight ty (norm_tierc_vol_temp_clight r))) ?vx, Hcv : Cop.sem_cast ?vx _ _ m = Some ?vy |- _ =>
          assert (Hex : exists v1', Clight.eval_expr ge eenv le m (to_clight_expr (norm_tierc_vol_temp_clight r)) v1' /\ Cop.sem_cast v1' (Clight.typeof (to_clight_expr (norm_tierc_vol_temp_clight r))) (to_ctype ty) m = Some vy)
            by (apply (proj2 (tierc_strip_implicit_cast_clight_sound _ _ _ _ _ _ _)); exists vx; split; [exact Hev | exact Hcv]);
          destruct Hex as [v1' [He1 Hc1]]; econstructor; [use_bwd norm_tierc_vol_temp_clight_sound; exact He1 | rewrite !to_clight_expr_typeof in *; rewrite (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_clight_typeof r)); exact Hc1 | lazymatch goal with H3 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H3; constructor end] end end ].
  - apply stmt_ret_refines_Sseq; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sif_gen; [intros v m; rewrite !to_clight_expr_typeof; symmetry; apply outer_vol_ty_compat_bool_val, norm_tierc_vol_temp_clight_typeof | intros le m v; use_bwd norm_tierc_vol_temp_clight_sound | exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sloop; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sswitch_gen; [intro v; rewrite !to_clight_expr_typeof; symmetry; apply outer_vol_ty_compat_sem_switch_arg, norm_tierc_vol_temp_clight_typeof | intros le m v; use_bwd norm_tierc_vol_temp_clight_sound | stmt_switch_ind cases].
  - destruct oe as [re|]; [|apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _))].
    apply stmt_ret_refines_Sreturn; intros le m v [v1 [He Hc]];
      assert (Hex : exists v1', Clight.eval_expr ge eenv le m (to_clight_expr (norm_tierc_vol_temp_clight re)) v1' /\ Cop.sem_cast v1' (Clight.typeof (to_clight_expr (norm_tierc_vol_temp_clight re))) (to_ctype ret_ty) m = Some v)
        by (apply (proj2 (tierc_strip_implicit_cast_clight_sound _ _ _ _ _ _ _)); exists v1; split; assumption);
      destruct Hex as [v1' [He1 Hc1]]; exists v1'; split; [use_bwd norm_tierc_vol_temp_clight_sound; exact He1 | rewrite !to_clight_expr_typeof in *; rewrite (outer_vol_ty_compat_sem_cast_src _ _ _ _ m (norm_tierc_vol_temp_clight_typeof re)); exact Hc1].
  - apply stmt_ret_refines_Slabel.
Qed.
Lemma rewrite_tierc_vstore_pair_no_read : forall s1 s2 tid m,
  rewrite_tierc_vstore_pair s1 s2 = Some (tid, m) -> sc_stmt_reads_id tid m = false.
Proof. intros s1 s2 tid m H; unfold rewrite_tierc_vstore_pair in H.
  destruct s1 as [| |t rhs| | | | | | | | | | | | |]; try discriminate; destruct rhs as [| | | | | | | | | |e tc| | |]; try discriminate.
  destruct s2 as [| | | | |addr val vty| | | | | | | | | |]; try discriminate; destruct val as [| | | | |t' ty_t| | | | | | | |]; try discriminate.
  destruct (Z.gtb t 0 && Z.eqb t t' && btype_eqb (tierc_strip_outer_vol tc) (tierc_strip_outer_vol ty_t) && negb (sc_expr_reads_id (pos_of_z t) addr) && negb (sc_expr_reads_id (pos_of_z t) e)) eqn:Hg; [|discriminate].
  repeat rewrite andb_true_iff in Hg; destruct Hg as [[[[_ _] _] Hna] Hne]; inv H; simpl; rewrite (proj1 (negb_true_iff _) Hna), (proj1 (negb_true_iff _) Hne); reflexivity.
Qed.
Lemma rewrite_tierc_vstore_pair_sound : forall fe ge eenv s1 s2 tid merged le1 le2 m tr le2' m' out (P : ident -> Prop),
  rewrite_tierc_vstore_pair s1 s2 = Some (tid, merged) -> (forall id, sc_stmt_reads_id id merged = true -> P id) ->
  ~ P tid -> te_agree_on P le1 le2 -> ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt merged) tr le2' m' out ->
  exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2'.
Proof. intros fe ge eenv s1 s2 tid merged le1 le2 m tr le2' m' out P Hrw Hread HnotP Hag Hexec; unfold rewrite_tierc_vstore_pair in Hrw.
  destruct s1 as [| |t rhs| | | | | | | | | | | | |]; try discriminate; destruct rhs as [| | | | | | | | | |e tc| | |]; try discriminate.
  destruct s2 as [| | | | |addr val vty| | | | | | | | | |]; try discriminate; destruct val as [| | | | |t' ty_t| | | | | | | |]; try discriminate.
  destruct (Z.gtb t 0 && Z.eqb t t' && btype_eqb (tierc_strip_outer_vol tc) (tierc_strip_outer_vol ty_t) && negb (sc_expr_reads_id (pos_of_z t) addr) && negb (sc_expr_reads_id (pos_of_z t) e)) eqn:Hg; [|discriminate].
  repeat rewrite andb_true_iff in Hg; destruct Hg as [[[[_ Ht] Hty] Hna] Hne]; apply Z.eqb_eq in Ht; apply btype_eqb_eq in Hty; subst t'; inv Hrw; simpl in Hexec; inv Hexec.
  lazymatch goal with Hargs : Clight.eval_exprlist _ _ le2 m _ _ ?vargs, Hec : Events.external_call _ _ _ m tr _ m' |- _ =>
    inv Hargs; lazymatch goal with Ha : Clight.eval_expr _ _ le2 m (to_clight_expr addr) ?va1, Hca : Cop.sem_cast ?va1 _ _ m = Some ?va2, Htl : Clight.eval_exprlist _ _ le2 m (_ :: nil) _ _ |- _ =>
      inv Htl; lazymatch goal with Hv : Clight.eval_expr _ _ le2 m (Clight.Ecast (to_clight_expr e) (to_ctype tc)) ?vv1, Hcv : Cop.sem_cast ?vv1 _ _ m = Some ?vv2, Hnil : Clight.eval_exprlist _ _ le2 m nil _ _ |- _ =>
        inv Hnil; set (le1m := Maps.PTree.set (pos_of_z t) vv1 le1);
        assert (Hev_e : Clight.eval_expr ge eenv le1 m (to_clight_expr (KECast e tc)) vv1) by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hv | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl in Hid |- *; rewrite Hid, orb_true_r; reflexivity]);
        assert (Hagm : te_agree_on P le1m le2) by (intros id Hid; unfold le1m; rewrite Maps.PTree.gso; [apply Hag, Hid | intro Heq; subst; contradiction]);
        assert (Hev_a : Clight.eval_expr ge eenv le1m m (to_clight_expr addr) va1) by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1m)); [exact Ha | reflexivity | intros id Hid; symmetry; apply Hagm, Hread; simpl; rewrite Hid; reflexivity]);
        exists le1m; split; [|exact Hagm]; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1;
        [ simpl; unfold le1m; eapply ClightBigstep.exec_Sset; exact Hev_e
        | simpl; change le1m with (set_opttemp None vres le1m); unfold le1m; eapply ClightBigstep.exec_Sbuiltin; [|exact Hec];
          econstructor; [exact Hev_a | exact Hca |]; econstructor; [eapply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | simpl in Hcv |- *; rewrite <- (outer_vol_ty_compat_sem_cast_src vv1 (to_ctype tc) (to_ctype ty_t) (to_ctype vty) m ltac:(exists tc, ty_t; auto)); exact Hcv | constructor] ] end end end.
Qed.

Lemma norm_tierc_vstore_inline_clight_sound : forall fe ge eenv s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (norm_tierc_vstore_inline_clight s)) tr le' m' out ->
  exists le1', ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le1' m' out.
Proof. intros fe ge eenv s le m tr le' m' out Hx; unfold norm_tierc_vstore_inline_clight in Hx.
  apply (proj2 (norm_reassoc_clight_sound fe ge eenv _ le m tr le' m' out)) in Hx.
  destruct (tierc_dead_pair_fst_sound fe ge eenv rewrite_tierc_vstore_pair _ le m tr le' m' out rewrite_tierc_vstore_pair_no_read (rewrite_tierc_vstore_pair_sound fe ge eenv) Hx) as [le1' H1].
  exists le1'; apply (proj2 (norm_reassoc_clight_sound fe ge eenv s le m tr le1' m' out)); exact H1.
Qed.

(* === 4. Soundness of narrow-int unary negation alignment === *)

Definition narrow_signed_ty_compat (t1 t2 : Ctypes.type) : Prop :=
  t1 = t2 \/ ((t1 = Tint I8 Signed noattr \/ t1 = Tint I16 Signed noattr) /\ t2 = Tint I32 Signed noattr).
Lemma narrow_signed_ty_compat_ops : forall t1 t2, narrow_signed_ty_compat t1 t2 ->
  (forall v m, Cop.bool_val v t1 m = Cop.bool_val v t2 m) /\
  (forall op v m, Cop.sem_unary_operation op v t1 m = Cop.sem_unary_operation op v t2 m) /\
  (forall v dst m, Cop.sem_cast v t1 dst m = Cop.sem_cast v t2 dst m) /\
  (forall v, Cop.sem_switch_arg v t1 = Cop.sem_switch_arg v t2) /\
  (Cop.classify_fun t1 = Cop.classify_fun t2) /\
  (Ctypes.typeconv t1 = Ctypes.typeconv t2).
Proof. intros t1 t2 [-> | [[->| ->] ->]]; repeat split; intros; try destruct op; try destruct dst as [|[] [] ?|[] ?|[] ?|? ?|? ? ?|? ?|? ?|? ?]; reflexivity. Qed.
Lemma narrow_signed_ty_compat_sem_binop : forall ce op v1 t1 t1' v2 t2 t2' m,
  narrow_signed_ty_compat t1 t1' -> narrow_signed_ty_compat t2 t2' ->
  Cop.sem_binary_operation ce op v1 t1 v2 t2 m = Cop.sem_binary_operation ce op v1 t1' v2 t2' m.
Proof. intros ce op v1 t1 t1' v2 t2 t2' m H1 H2.
  destruct (narrow_signed_ty_compat_ops _ _ H1) as [_ [_ [Hc1 [_ [_ Htc1]]]]].
  destruct (narrow_signed_ty_compat_ops _ _ H2) as [_ [_ [Hc2 [_ [_ Htc2]]]]].
  assert (Hadd : Cop.classify_add t1 t2 = Cop.classify_add t1' t2') by (unfold Cop.classify_add; rewrite Htc1, Htc2; reflexivity).
  assert (Hsub : Cop.classify_sub t1 t2 = Cop.classify_sub t1' t2') by (unfold Cop.classify_sub; rewrite Htc1, Htc2; reflexivity).
  assert (Hcmp : Cop.classify_cmp t1 t2 = Cop.classify_cmp t1' t2') by (unfold Cop.classify_cmp; rewrite Htc1, Htc2; reflexivity).
  assert (Hba : Cop.classify_binarith t1 t2 = Cop.classify_binarith t1' t2') by (destruct H1 as [-> | [[->| ->] ->]], H2 as [-> | [[->| ->] ->]]; try destruct t1 as [|[] [] ?|[] ?|[] ?|? ?|? ? ?|? ?|? ?|? ?]; try destruct t2 as [|[] [] ?|[] ?|[] ?|? ?|? ? ?|? ?|? ?|? ?]; reflexivity).
  assert (Hsh : Cop.classify_shift t1 t2 = Cop.classify_shift t1' t2') by (destruct H1 as [-> | [[->| ->] ->]], H2 as [-> | [[->| ->] ->]]; try destruct t1 as [|[] [] ?|[] ?|[] ?|? ?|? ? ?|? ?|? ?|? ?]; try destruct t2 as [|[] [] ?|[] ?|[] ?|? ?|? ? ?|? ?|? ?|? ?]; reflexivity).
  destruct op; simpl; unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr, Cop.sem_cmp, Cop.sem_binarith, Cop.sem_shift;
    rewrite ?Hadd, ?Hsub, ?Hba, ?Hsh, ?Hcmp, ?(Hc1 v1), ?(Hc2 v2); reflexivity.
Qed.
Lemma sem_neg_narrow_cast_eq : forall t v m,
  is_narrow_int_nonvol t = true ->
  Cop.sem_unary_operation Cop.Oneg v (to_ctype t) m =
  match Cop.sem_cast v (to_ctype t) (Tint I32 Signed noattr) m with Some v' => Cop.sem_unary_operation Cop.Oneg v' (Tint I32 Signed noattr) m | None => None end.
Proof. intros t v m Hn; destruct t as [|[] sg []| | | | | | |]; simpl in Hn; try discriminate; destruct v; reflexivity. Qed.
Lemma norm_tierc_narrow_neg_cil_typeof : forall e, cil_typeof (norm_tierc_narrow_neg_cil e) = cil_typeof e.
Proof. induction e; simpl; try reflexivity; unfold norm_narrow_neg_one_cil; destruct op; try reflexivity;
    destruct (norm_tierc_narrow_neg_cil e) as [| | | | | | | | | |inner tc| | | | | |]; try reflexivity;
    destruct tc as [|[] [] []| | | | | | |]; try reflexivity; destruct ty as [|[] [] []| | | | | | |]; try reflexivity; destruct (is_narrow_int_nonvol _); reflexivity.
Qed.
Lemma norm_tierc_narrow_neg_lval_cil_typeof : forall lv, cil_lval_typeof (norm_tierc_narrow_neg_lval_cil lv) = cil_lval_typeof lv.
Proof. destruct lv; reflexivity. Qed.
Lemma norm_tierc_narrow_neg_lval_cil_to_expr : forall lv,
  cil_lval_to_expr (norm_tierc_narrow_neg_lval_cil lv) = norm_tierc_narrow_neg_cil (cil_lval_to_expr lv).
Proof. induction lv; simpl; try reflexivity; f_equal; exact IHlv. Qed.

Lemma norm_tierc_narrow_neg_cil_sound : forall ge eenv le m e,
  (forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v <-> Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_tierc_narrow_neg_cil e)) v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge eenv le m (cil_to_clight_expr e) loc ofs bf <-> Clight.eval_lvalue ge eenv le m (cil_to_clight_expr (norm_tierc_narrow_neg_cil e)) loc ofs bf).
Proof. intros ge eenv le m e; induction e; try (split; [intro; tauto | intros; tauto]).
  - destruct IHe as [IHev _]; deref_iff IHev.
  - destruct IHe as [_ IHlv]; addrof_iff IHlv.
  - destruct IHe as [IHev _]; split; [|intros loc ofs bf; simpl; unfold norm_narrow_neg_one_cil; split; intro H; [inv H|]; destruct op; try (inv H; fail); destruct (norm_tierc_narrow_neg_cil e) as [| | | | | | | | | |inner tc| | | | | |]; try (inv H; fail); destruct tc as [|[] [] []| | | | | | |]; try (inv H; fail); destruct ty as [|[] [] []| | | | | | |]; try (inv H; fail); destruct (is_narrow_int_nonvol _); inv H].
    intro v; assert (Hstep : Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEUnop op e ty)) v <-> Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEUnop op (norm_tierc_narrow_neg_cil e) ty)) v)
      by (split; intro H; inv_eval H; eapply Clight.eval_Eunop; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc_narrow_neg_cil_typeof in *; eassumption | apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc_narrow_neg_cil_typeof in *; eassumption]).
    rewrite Hstep; simpl; unfold norm_narrow_neg_one_cil; destruct op; try tauto; destruct (norm_tierc_narrow_neg_cil e) as [| | | | | | | | | |inner tc| | | | | |]; try tauto; destruct tc as [|[] [] []| | | | | | |]; try tauto; destruct ty as [|[] [] []| | | | | | |]; try tauto; destruct (is_narrow_int_nonvol (cil_typeof inner)) eqn:Hn; [|tauto].
    split; intro H; inv_eval H;
      [ lazymatch goal with He : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?vx, Hu : Cop.sem_unary_operation _ ?vx _ m = Some v |- _ =>
          inv_eval He; lazymatch goal with Hi : Clight.eval_expr _ _ _ _ (cil_to_clight_expr inner) ?vi, Hc : Cop.sem_cast ?vi _ _ m = Some vx |- _ =>
            rewrite cil_to_clight_expr_typeof in Hc; simpl in Hu; change (to_attr false) with noattr in Hc, Hu; eapply Clight.eval_Eunop; [exact Hi | rewrite cil_to_clight_expr_typeof, (sem_neg_narrow_cast_eq _ _ m Hn), Hc; exact Hu] end end
      | lazymatch goal with Hi : Clight.eval_expr _ _ _ _ (cil_to_clight_expr inner) ?vi, Hu : Cop.sem_unary_operation _ ?vi _ m = Some v |- _ =>
          rewrite cil_to_clight_expr_typeof, (sem_neg_narrow_cast_eq _ _ m Hn) in Hu; destruct (Cop.sem_cast vi (to_ctype (cil_typeof inner)) (Tint I32 Signed noattr) m) as [v'|] eqn:Hc; [|discriminate];
          eapply Clight.eval_Eunop; [eapply Clight.eval_Ecast; [exact Hi | rewrite cil_to_clight_expr_typeof; exact Hc] | exact Hu] end ].
  - destruct IHe1 as [IH1 _], IHe2 as [IH2 _]; split; [intro v; split; intro H; inv_eval H; eapply Clight.eval_Ebinop; [apply IH1; eassumption | apply IH2; eassumption | rewrite !cil_to_clight_expr_typeof, !norm_tierc_narrow_neg_cil_typeof in *; eassumption | apply IH1; eassumption | apply IH2; eassumption | rewrite !cil_to_clight_expr_typeof, !norm_tierc_narrow_neg_cil_typeof in *; eassumption] | intros loc ofs bf; simpl; split; intro H; inv H].
  - destruct IHe as [IHev _]; split; [intro v; split; intro H; inv_eval H; eapply Clight.eval_Ecast; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc_narrow_neg_cil_typeof in *; eassumption | apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc_narrow_neg_cil_typeof in *; eassumption] | intros loc ofs bf; simpl; split; intro H; inv H].
  - destruct IHe as [IHev _]; field_eq_iff IHev cil_to_clight_expr_typeof norm_tierc_narrow_neg_cil_typeof.
Qed.

Lemma norm_tierc_narrow_neg_stmt_cil_sound : forall fe ge eenv ret_ty s,
  stmt_ret_refines fe ge eenv ret_ty (cil_to_clight_stmt s) (cil_to_clight_stmt (norm_tierc_narrow_neg_stmt_cil s)).
Proof. intros fe ge eenv ret_ty s; induction s using cil_stmt_ind_full; cbn [norm_tierc_narrow_neg_stmt_cil cil_to_clight_stmt]; try apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _)).
  - apply stmt_ret_refines_Sassign; [rewrite !cil_to_clight_expr_typeof, !cil_lval_to_expr_typeof, norm_tierc_narrow_neg_lval_cil_typeof; reflexivity | intros le m loc ofs bf; rewrite norm_tierc_narrow_neg_lval_cil_to_expr; use_fwd_lv norm_tierc_narrow_neg_cil_sound | intros le m v [v1 [He Hc]]; exists v1; split; [use_fwd norm_tierc_narrow_neg_cil_sound; exact He | rewrite !cil_to_clight_expr_typeof, !cil_lval_to_expr_typeof, norm_tierc_narrow_neg_cil_typeof, norm_tierc_narrow_neg_lval_cil_typeof in *; exact Hc]].
  - apply stmt_ret_refines_Sset; intros le m v; use_fwd norm_tierc_narrow_neg_cil_sound.
  - apply stmt_ret_refines_Scall; [rewrite !cil_to_clight_expr_typeof, norm_tierc_narrow_neg_cil_typeof; reflexivity | intros le m v; use_fwd norm_tierc_narrow_neg_cil_sound | intros le m tyargs tyres cconv vargs _ Hal; clear - Hal; revert tyargs vargs Hal; induction args as [|a tl IH]; intros tys vs H; simpl in H |- *; inv H; [constructor|]; econstructor; [use_fwd norm_tierc_narrow_neg_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc_narrow_neg_cil_typeof in *; eassumption | apply IH; eassumption]].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor; [use_fwd norm_tierc_narrow_neg_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc_narrow_neg_cil_typeof in *; eassumption | match goal with H2 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H2; constructor end].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor; [use_fwd norm_tierc_narrow_neg_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc_narrow_neg_cil_typeof in *; eassumption | match goal with H2 : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv H2; econstructor; [use_fwd norm_tierc_narrow_neg_cil_sound; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc_narrow_neg_cil_typeof in *; eassumption | match goal with H3 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H3; constructor end] end].
  - apply stmt_ret_refines_Sseq; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sif; [rewrite !cil_to_clight_expr_typeof, norm_tierc_narrow_neg_cil_typeof; reflexivity | intros le m v; use_fwd norm_tierc_narrow_neg_cil_sound | exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sloop; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sswitch; [rewrite !cil_to_clight_expr_typeof, norm_tierc_narrow_neg_cil_typeof; reflexivity | intros le m v; use_fwd norm_tierc_narrow_neg_cil_sound | stmt_switch_ind cases].
  - destruct oe as [re|]; [|apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _))]; apply stmt_ret_refines_Sreturn; intros le m v [v1 [He Hc]]; exists v1; split; [use_fwd norm_tierc_narrow_neg_cil_sound; exact He | rewrite !cil_to_clight_expr_typeof, norm_tierc_narrow_neg_cil_typeof in *; exact Hc].
  - apply stmt_ret_refines_Slabel.
Qed.
Lemma norm_tierc_narrow_neg_clight_typeof : forall e,
  narrow_signed_ty_compat (to_ctype (clight_typeof e)) (to_ctype (clight_typeof (norm_tierc_narrow_neg_clight e))).
Proof. induction e; simpl; try (left; reflexivity); unfold norm_narrow_neg_one_clight; destruct op; try (left; reflexivity).
  assert (Hnar : narrow_signed_ty_compat (to_ctype ty) (to_ctype (clight_typeof (if tierc_is_narrow_signed_nv ty && is_narrow_int_nonvol (clight_typeof (norm_tierc_narrow_neg_clight e)) then KEUnop BNeg (norm_tierc_narrow_neg_clight e) (BTint BI32 BSigned false) else KEUnop BNeg (norm_tierc_narrow_neg_clight e) ty))))
    by (destruct (tierc_is_narrow_signed_nv ty && is_narrow_int_nonvol (clight_typeof (norm_tierc_narrow_neg_clight e))) eqn:Hg; [|left; reflexivity]; apply andb_true_iff in Hg as [Hns _]; destruct ty as [|[] [] []| | | | | | |]; simpl in Hns; try discriminate; right; auto).
  destruct (norm_tierc_narrow_neg_clight e) as [| | | | | | | | | |inner tc| | |]; try exact Hnar; destruct tc as [|[] [] []| | | | | | |]; try exact Hnar; destruct ty as [|[] [] []| | | | | | |]; try exact Hnar; destruct (is_narrow_int_nonvol (clight_typeof inner)); left; reflexivity.
Qed.
Lemma norm_tierc_narrow_neg_clight_lval_typeof : forall ge eenv le m e loc ofs bf,
  Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_tierc_narrow_neg_clight e)) loc ofs bf ->
  clight_typeof (norm_tierc_narrow_neg_clight e) = clight_typeof e.
Proof. intros ge eenv le m e loc ofs bf H; destruct e; simpl in *; try reflexivity; try (inv H; fail).
  unfold norm_narrow_neg_one_clight in H; destruct op; try (inv H; fail); destruct (norm_tierc_narrow_neg_clight e) as [| | | | | | | | | |inner tc| | |];
    repeat match goal with H0 : Clight.eval_lvalue _ _ _ _ (to_clight_expr (match ?x with _ => _ end)) _ _ _ |- _ => destruct x end;
    repeat match goal with H0 : Clight.eval_lvalue _ _ _ _ (to_clight_expr (if ?x then _ else _)) _ _ _ |- _ => destruct x end; inv H.
Qed.

Lemma norm_tierc_narrow_neg_clight_sound : forall ge eenv le m e,
  (forall v, Clight.eval_expr ge eenv le m (to_clight_expr e) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (norm_tierc_narrow_neg_clight e)) v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge eenv le m (to_clight_expr e) loc ofs bf <-> Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_tierc_narrow_neg_clight e)) loc ofs bf).
Proof. intros ge eenv le m e; induction e; try (split; [intro; tauto | intros; tauto]).
  - destruct IHe as [IHev _]; deref_iff IHev.
  - destruct IHe as [_ IHlv]; addrof_iff IHlv.
  - destruct IHe as [IHev _]; split.
    + intro v; assert (Hstep : Clight.eval_expr ge eenv le m (to_clight_expr (KEUnop op e ty)) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (KEUnop op (norm_tierc_narrow_neg_clight e) ty)) v)
        by (split; intro H; inv_eval H; eapply Clight.eval_Eunop; [apply IHev; eassumption | rewrite !to_clight_expr_typeof in *; rewrite <- (proj1 (proj2 (narrow_signed_ty_compat_ops _ _ (norm_tierc_narrow_neg_clight_typeof e)))); eassumption | apply IHev; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (proj1 (proj2 (narrow_signed_ty_compat_ops _ _ (norm_tierc_narrow_neg_clight_typeof e)))); eassumption]).
      rewrite Hstep; simpl; unfold norm_narrow_neg_one_clight; destruct op; try tauto.
      assert (Hty_only : forall a0 t1 t2, Clight.eval_expr ge eenv le m (to_clight_expr (KEUnop BNeg a0 t1)) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (KEUnop BNeg a0 t2)) v) by (intros a0 t1 t2; split; intro H; inv_eval H; eapply Clight.eval_Eunop; eassumption).
      destruct (norm_tierc_narrow_neg_clight e) as [| | | | | | | | | |inner tc| | |]; try (destruct (tierc_is_narrow_signed_nv ty && is_narrow_int_nonvol _); [apply Hty_only | tauto]).
      destruct tc as [|[] [] []| | | | | | |]; try (destruct (tierc_is_narrow_signed_nv ty && is_narrow_int_nonvol _); [apply Hty_only | tauto]).
      destruct ty as [|[] [] []| | | | | | |]; try (destruct (tierc_is_narrow_signed_nv _ && is_narrow_int_nonvol _); [apply Hty_only | tauto]).
      destruct (is_narrow_int_nonvol (clight_typeof inner)) eqn:Hn; [|tauto]; split; intro H; inv_eval H;
        [ lazymatch goal with He : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?vx, Hu : Cop.sem_unary_operation _ ?vx _ m = Some v |- _ =>
            inv_eval He; lazymatch goal with Hi : Clight.eval_expr _ _ _ _ (to_clight_expr inner) ?vi, Hc : Cop.sem_cast ?vi _ _ m = Some vx |- _ =>
              rewrite to_clight_expr_typeof in Hc; simpl in Hu; change (to_attr false) with noattr in Hc, Hu; eapply Clight.eval_Eunop; [exact Hi | rewrite to_clight_expr_typeof, (sem_neg_narrow_cast_eq _ _ m Hn), Hc; exact Hu] end end
        | lazymatch goal with Hi : Clight.eval_expr _ _ _ _ (to_clight_expr inner) ?vi, Hu : Cop.sem_unary_operation _ ?vi _ m = Some v |- _ =>
            rewrite to_clight_expr_typeof, (sem_neg_narrow_cast_eq _ _ m Hn) in Hu; destruct (Cop.sem_cast vi (to_ctype (clight_typeof inner)) (Tint I32 Signed noattr) m) as [v'|] eqn:Hc; [|discriminate];
            eapply Clight.eval_Eunop; [eapply Clight.eval_Ecast; [exact Hi | rewrite to_clight_expr_typeof; exact Hc] | exact Hu] end ].
    + intros loc ofs bf; simpl; unfold norm_narrow_neg_one_clight; split; intro H; [inv H|]; destruct op; try (inv H; fail); destruct (norm_tierc_narrow_neg_clight e);
        repeat match goal with H0 : Clight.eval_lvalue _ _ _ _ (to_clight_expr (match ?x with _ => _ end)) _ _ _ |- _ => destruct x end;
        repeat match goal with H0 : Clight.eval_lvalue _ _ _ _ (to_clight_expr (if ?x then _ else _)) _ _ _ |- _ => destruct x end; inv H.
  - destruct IHe1 as [IH1 _], IHe2 as [IH2 _]; split; [intro v; split; intro H; inv_eval H; eapply Clight.eval_Ebinop; [apply IH1; eassumption | apply IH2; eassumption | rewrite !to_clight_expr_typeof in *; rewrite <- (narrow_signed_ty_compat_sem_binop _ _ _ _ _ _ _ _ m (norm_tierc_narrow_neg_clight_typeof e1) (norm_tierc_narrow_neg_clight_typeof e2)); eassumption | apply IH1; eassumption | apply IH2; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (narrow_signed_ty_compat_sem_binop _ _ _ _ _ _ _ _ m (norm_tierc_narrow_neg_clight_typeof e1) (norm_tierc_narrow_neg_clight_typeof e2)); eassumption] | intros loc ofs bf; simpl; split; intro H; inv H].
  - destruct IHe as [IHev _]; split; [intro v; split; intro H; inv_eval H; eapply Clight.eval_Ecast; [apply IHev; eassumption | rewrite !to_clight_expr_typeof in *; rewrite <- (proj1 (proj2 (proj2 (narrow_signed_ty_compat_ops _ _ (norm_tierc_narrow_neg_clight_typeof e))))); eassumption | apply IHev; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (proj1 (proj2 (proj2 (narrow_signed_ty_compat_ops _ _ (norm_tierc_narrow_neg_clight_typeof e))))); eassumption] | intros loc ofs bf; simpl; split; intro H; inv H].
  - destruct IHe as [IHev _]; assert (Hlv : forall loc ofs bf, Clight.eval_lvalue ge eenv le m (to_clight_expr (KEField e fid ty)) loc ofs bf <-> Clight.eval_lvalue ge eenv le m (to_clight_expr (KEField (norm_tierc_narrow_neg_clight e) fid ty)) loc ofs bf)
      by (intros loc ofs bf; pose proof (norm_tierc_narrow_neg_clight_typeof e) as Hc; split; intro H; simpl in H |- *; inv H;
          [ eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite to_clight_expr_typeof in *; destruct Hc as [<- | [[Heq|Heq] _]]; [eassumption | rewrite Heq in *; discriminate | rewrite Heq in *; discriminate] | eassumption | eassumption]
          | eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite to_clight_expr_typeof in *; destruct Hc as [<- | [[Heq|Heq] _]]; [eassumption | rewrite Heq in *; discriminate | rewrite Heq in *; discriminate] | eassumption | eassumption]
          | eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite to_clight_expr_typeof in *; destruct Hc as [-> | [_ Heq]]; [eassumption | rewrite Heq in *; discriminate] | eassumption | eassumption]
          | eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite to_clight_expr_typeof in *; destruct Hc as [-> | [_ Heq]]; [eassumption | rewrite Heq in *; discriminate] | eassumption | eassumption] ]);
      split; [intro v; simpl; split; intro H; inv H; (eapply Clight.eval_Elvalue; [apply Hlv; eassumption | eassumption]) | exact Hlv].
Qed.

Lemma norm_tierc_narrow_neg_stmt_clight_sound : forall fe ge eenv ret_ty s,
  stmt_ret_refines fe ge eenv ret_ty (to_clight_stmt (norm_tierc_narrow_neg_stmt_clight s)) (to_clight_stmt s).
Proof. intros fe ge eenv ret_ty s; induction s using clight_stmt_ind_full; cbn [norm_tierc_narrow_neg_stmt_clight to_clight_stmt]; try apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _)).
  - intros le m t le' m' out H _; inv H.
    lazymatch goal with Hl : Clight.eval_lvalue _ _ ?le0 _ _ ?loc ?ofs ?bf, He : Clight.eval_expr _ _ ?le0 _ _ ?v2, Hc : Cop.sem_cast ?v2 _ _ m = Some ?v, Ha : Clight.assign_loc _ _ m ?loc ?ofs ?bf ?v m' |- _ =>
      pose proof (norm_tierc_narrow_neg_clight_lval_typeof _ _ _ _ _ _ _ _ Hl) as Hlt; rewrite (to_clight_expr_typeof (norm_tierc_narrow_neg_clight l)), Hlt in Hc, Ha; exists Out_normal; split; [|exact I];
      eapply ClightBigstep.exec_Sassign; [use_bwd_lv norm_tierc_narrow_neg_clight_sound; exact Hl | use_bwd norm_tierc_narrow_neg_clight_sound; exact He | rewrite !to_clight_expr_typeof in *; rewrite (proj1 (proj2 (proj2 (narrow_signed_ty_compat_ops _ _ (norm_tierc_narrow_neg_clight_typeof r))))); exact Hc | rewrite to_clight_expr_typeof; exact Ha] end.
  - apply stmt_ret_refines_Sset; intros le m v; use_bwd norm_tierc_narrow_neg_clight_sound.
  - apply stmt_ret_refines_Scall_gen; [rewrite !to_clight_expr_typeof; symmetry; apply (proj1 (proj2 (proj2 (proj2 (proj2 (narrow_signed_ty_compat_ops _ _ (norm_tierc_narrow_neg_clight_typeof f))))))) | intros le m v; use_bwd norm_tierc_narrow_neg_clight_sound | intros le m tyargs tyres cconv vargs _ Hal; clear - Hal; revert tyargs vargs Hal; induction args as [|a tl IH]; intros tys vs H; simpl in H |- *; inv H; [constructor|]; econstructor; [use_bwd norm_tierc_narrow_neg_clight_sound; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (proj1 (proj2 (proj2 (narrow_signed_ty_compat_ops _ _ (norm_tierc_narrow_neg_clight_typeof a))))); eassumption | apply IH; eassumption]].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor; [use_bwd norm_tierc_narrow_neg_clight_sound; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (proj1 (proj2 (proj2 (narrow_signed_ty_compat_ops _ _ (norm_tierc_narrow_neg_clight_typeof a))))); eassumption | match goal with H2 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H2; constructor end].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor; [use_bwd norm_tierc_narrow_neg_clight_sound; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (proj1 (proj2 (proj2 (narrow_signed_ty_compat_ops _ _ (norm_tierc_narrow_neg_clight_typeof a))))); eassumption | match goal with H2 : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv H2; econstructor; [use_bwd norm_tierc_narrow_neg_clight_sound; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (proj1 (proj2 (proj2 (narrow_signed_ty_compat_ops _ _ (norm_tierc_narrow_neg_clight_typeof r))))); eassumption | match goal with H3 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H3; constructor end] end].
  - apply stmt_ret_refines_Sseq; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sif_gen; [intros v m; rewrite !to_clight_expr_typeof; symmetry; apply (proj1 (narrow_signed_ty_compat_ops _ _ (norm_tierc_narrow_neg_clight_typeof c))) | intros le m v; use_bwd norm_tierc_narrow_neg_clight_sound | exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sloop; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sswitch_gen; [intro v; rewrite !to_clight_expr_typeof; symmetry; apply (proj1 (proj2 (proj2 (proj2 (narrow_signed_ty_compat_ops _ _ (norm_tierc_narrow_neg_clight_typeof c)))))) | intros le m v; use_bwd norm_tierc_narrow_neg_clight_sound | stmt_switch_ind cases].
  - destruct oe as [re|]; [|apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _))]; apply stmt_ret_refines_Sreturn; intros le m v [v1 [He Hc]]; exists v1; split; [use_bwd norm_tierc_narrow_neg_clight_sound; exact He | rewrite !to_clight_expr_typeof in *; rewrite (proj1 (proj2 (proj2 (narrow_signed_ty_compat_ops _ _ (norm_tierc_narrow_neg_clight_typeof re))))); exact Hc].
  - apply stmt_ret_refines_Slabel.
Qed.

(* === 5. Soundness of _Bool != 0 strip, u8/u16 post-dec, & Cast(bool -> s32) === *)
Lemma int64_signed_zero_iff : forall i, Int64.repr (Int.signed i) = Int64.zero <-> Int.eq i Int.zero = true.
Proof. intro i; split; intro H; [|apply Int.same_if_eq in H; subst; reflexivity].
  pose proof (Int.signed_range i) as Hr; assert (Hs : Int64.signed (Int64.repr (Int.signed i)) = Int64.signed Int64.zero) by (rewrite H; reflexivity).
  rewrite Int64.signed_repr in Hs by (change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; change Int.min_signed with (-2147483648) in Hr; change Int.max_signed with 2147483647 in Hr; lia).
  rewrite Int64.signed_zero in Hs; assert (Hi : i = Int.zero) by (rewrite <- (Int.repr_signed i), Hs; reflexivity); subst; apply Int.eq_true.
Qed.
Lemma int64_unsigned_zero_iff : forall i, Int64.repr (Int.unsigned i) = Int64.zero <-> Int.eq i Int.zero = true.
Proof. intro i; split; intro H; [|apply Int.same_if_eq in H; subst; reflexivity].
  pose proof (Int.unsigned_range i) as Hr; assert (Hs : Int64.unsigned (Int64.repr (Int.unsigned i)) = Int64.unsigned Int64.zero) by (rewrite H; reflexivity).
  rewrite Int64.unsigned_repr in Hs by (change Int64.max_unsigned with 18446744073709551615; change Int.modulus with 4294967296 in Hr; lia).
  rewrite Int64.unsigned_zero in Hs; assert (Hi : i = Int.zero) by (rewrite <- (Int.repr_unsigned i), Hs; reflexivity); subst; apply Int.eq_true.
Qed.
Lemma sem_cast_i32_preserves_bool : forall t v1 i sg m,
  (match t with BTint _ _ false => True | _ => False end) ->
  Cop.sem_cast v1 (to_ctype t) (Tint I32 sg noattr) m = Some (Vint i) ->
  Cop.sem_cast (Val.of_bool (negb (Int.eq i Int.zero))) (Tint I32 Signed noattr) (Tint IBool Unsigned noattr) m = Cop.sem_cast v1 (to_ctype t) (Tint IBool Unsigned noattr) m.
Proof. intros t v1 i sg m Ht Hc; destruct t as [|[] [] []| | | | | | |]; try contradiction; unfold Cop.sem_cast in *; simpl in *; change Archi.ptr64 with true in *; simpl in *; destruct v1 as [|n| | | |]; try discriminate; inv Hc; destruct (Int.eq i Int.zero); reflexivity. Qed.
Lemma sem_cast_l64_preserves_bool : forall t v1 i sg m,
  tierc_is_int_or_long_nv t = true -> Cop.sem_cast v1 (to_ctype t) (Tlong sg noattr) m = Some (Vlong i) ->
  Cop.sem_cast (Val.of_bool (negb (Int64.eq i Int64.zero))) (Tint I32 Signed noattr) (Tint IBool Unsigned noattr) m = Cop.sem_cast v1 (to_ctype t) (Tint IBool Unsigned noattr) m.
Proof. intros t v1 i sg m Ht Hc; destruct t as [|[] [] []|[] []| | | | | |]; simpl in Ht; try discriminate; unfold Cop.sem_cast in *; simpl in *; change Archi.ptr64 with true in *; simpl in *; destruct v1 as [|n|n| | |]; try discriminate; inv Hc; try (destruct (Int64.eq i Int64.zero); reflexivity);
    first [ destruct (Int64.eq (Int64.repr (Int.signed n)) Int64.zero) eqn:E1, (Int.eq n Int.zero) eqn:E2; try reflexivity; exfalso; [apply Int64.same_if_eq, int64_signed_zero_iff in E1; congruence | apply int64_signed_zero_iff in E2; rewrite E2, Int64.eq_true in E1; discriminate]
          | destruct (Int64.eq (Int64.repr (Int.unsigned n)) Int64.zero) eqn:E1, (Int.eq n Int.zero) eqn:E2; try reflexivity; exfalso; [apply Int64.same_if_eq, int64_unsigned_zero_iff in E1; congruence | apply int64_unsigned_zero_iff in E2; rewrite E2, Int64.eq_true in E1; discriminate] ].
Qed.
Lemma sem_cast_zero_val : forall tz v0 m,
  ((exists sz sg, tz = BTint sz sg false /\ v0 = Vint Int.zero) \/ (exists sg, tz = BTlong sg false /\ v0 = Vlong Int64.zero)) ->
  (forall sg, Cop.sem_cast v0 (to_ctype tz) (Tint I32 sg noattr) m = Some (Vint Int.zero)) /\
  (forall sg, Cop.sem_cast v0 (to_ctype tz) (Tlong sg noattr) m = Some (Vlong Int64.zero)) /\
  (forall t, tierc_is_int_or_long_nv t = true ->
     Cop.classify_cmp (to_ctype t) (to_ctype tz) = Cop.cmp_default /\ Cop.classify_cmp (to_ctype tz) (to_ctype t) = Cop.cmp_default /\
     (forall sg, (Cop.classify_binarith (to_ctype t) (to_ctype tz) = Cop.bin_case_i sg -> match t with BTint _ _ false => True | _ => False end) /\
                 (Cop.classify_binarith (to_ctype tz) (to_ctype t) = Cop.bin_case_i sg -> match t with BTint _ _ false => True | _ => False end) /\
                 Cop.classify_binarith (to_ctype t) (to_ctype tz) <> Cop.bin_case_f /\ Cop.classify_binarith (to_ctype t) (to_ctype tz) <> Cop.bin_case_s /\
                 Cop.classify_binarith (to_ctype tz) (to_ctype t) <> Cop.bin_case_f /\ Cop.classify_binarith (to_ctype tz) (to_ctype t) <> Cop.bin_case_s)).
Proof. intros tz v0 m [[sz [sg [-> ->]]] | [sg [-> ->]]]; (split; [|split]);
    [ intro sg'; destruct sz, sg, sg'; unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity
    | intro sg'; destruct sz, sg, sg'; unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity
    | intros t Ht; destruct t as [|[] [] []|[] []| | | | | |]; simpl in Ht; try discriminate; destruct sz, sg; (repeat split); try reflexivity; intro sg'; (repeat split); try discriminate; intro Hc; try exact I; discriminate
    | intro sg'; destruct sg, sg'; unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity
    | intro sg'; destruct sg, sg'; unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity
    | intros t Ht; destruct t as [|[] [] []|[] []| | | | | |]; simpl in Ht; try discriminate; destruct sg; (repeat split); try reflexivity; intro sg'; (repeat split); try discriminate; intro Hc; try exact I; discriminate ].
Qed.
Lemma sem_cmp_ne0_to_bool_cast : forall ce t v1 v0 tz m vr,
  tierc_is_int_or_long_nv t = true ->
  ((exists sz sg, tz = BTint sz sg false /\ v0 = Vint Int.zero) \/ (exists sg, tz = BTlong sg false /\ v0 = Vlong Int64.zero)) ->
  (Cop.sem_binary_operation ce Cop.One v1 (to_ctype t) v0 (to_ctype tz) m = Some vr \/
   Cop.sem_binary_operation ce Cop.One v0 (to_ctype tz) v1 (to_ctype t) m = Some vr) ->
  Cop.sem_cast vr (Tint I32 Signed noattr) (Tint IBool Unsigned noattr) m = Cop.sem_cast v1 (to_ctype t) (Tint IBool Unsigned noattr) m.
Proof. intros ce t v1 v0 tz m vr Ht Hz Hcmp; destruct (sem_cast_zero_val tz v0 m Hz) as [HzI [HzL Hcl]]; destruct (Hcl t Ht) as [Hcm1 [Hcm2 Hba]].
  destruct Hcmp as [Hcmp | Hcmp]; unfold Cop.sem_binary_operation, Cop.sem_cmp in Hcmp; rewrite ?Hcm1, ?Hcm2 in Hcmp; unfold Cop.sem_binarith in Hcmp; destruct (Cop.classify_binarith _ _) as [sg|sg| | |] eqn:Eba; simpl in Hcmp; try discriminate.
  - destruct (Cop.sem_cast v1 (to_ctype t) (Tint I32 sg noattr) m) as [c1|] eqn:Ec1; [|discriminate]; rewrite (HzI sg) in Hcmp; destruct c1; try discriminate; inv Hcmp; destruct sg; simpl; (eapply sem_cast_i32_preserves_bool; [exact (proj1 (Hba _) eq_refl) | eassumption]).
  - destruct (Cop.sem_cast v1 (to_ctype t) (Tlong sg noattr) m) as [c1|] eqn:Ec1; [|discriminate]; rewrite (HzL sg) in Hcmp; destruct c1; try discriminate; inv Hcmp; destruct sg; simpl; eapply sem_cast_l64_preserves_bool; eassumption.
  - exfalso; exact (proj1 (proj2 (proj2 (Hba Signed))) eq_refl).
  - exfalso; exact (proj1 (proj2 (proj2 (proj2 (Hba Signed)))) eq_refl).
  - rewrite (HzI sg) in Hcmp; destruct (Cop.sem_cast v1 (to_ctype t) (Tint I32 sg noattr) m) as [c1|] eqn:Ec1; [|discriminate]; destruct c1; try discriminate; inv Hcmp; destruct sg; simpl; rewrite Int.eq_sym; (eapply sem_cast_i32_preserves_bool; [exact (proj1 (proj2 (Hba _)) eq_refl) | eassumption]).
  - rewrite (HzL sg) in Hcmp; destruct (Cop.sem_cast v1 (to_ctype t) (Tlong sg noattr) m) as [c1|] eqn:Ec1; [|discriminate]; destruct c1; try discriminate; inv Hcmp; destruct sg; simpl; rewrite Int64.eq_sym; eapply sem_cast_l64_preserves_bool; eassumption.
  - exfalso; exact (proj1 (proj2 (proj2 (proj2 (proj2 (Hba Signed))))) eq_refl).
  - exfalso; exact (proj2 (proj2 (proj2 (proj2 (proj2 (Hba Signed))))) eq_refl).
Qed.

Lemma norm_tierc_bool_assign_cil_sound : forall fe ge eenv ret_ty s,
  stmt_ret_refines fe ge eenv ret_ty (cil_to_clight_stmt s) (cil_to_clight_stmt (norm_tierc_bool_assign_cil s)).
Proof. intros fe ge eenv ret_ty s; induction s using cil_stmt_ind_full; cbn [norm_tierc_bool_assign_cil cil_to_clight_stmt]; try apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _)).
  - apply stmt_ret_refines_Sassign; [reflexivity | intros; assumption |].
    intros le m v [v1 [He Hc]]; unfold strip_bool_assign_ne0_cil; rewrite !cil_to_clight_expr_typeof, !cil_lval_to_expr_typeof in Hc |- *.
    destruct (cil_lval_typeof lv) as [|[] [] []| | | | | | |]; try (exists v1; split; assumption); destruct r as [| | | | | | | | |op a b ty| | | | | | |]; try (exists v1; split; assumption); destruct op; try (exists v1; split; assumption); destruct ty as [|[] [] []| | | | | | |]; try (exists v1; split; assumption).
    destruct (tierc_is_zero_int_cil b && tierc_is_int_or_long_nv (cil_typeof a)) eqn:H1.
    + apply andb_true_iff in H1 as [Hz Ha]; simpl in He, Hc; inv_eval He; lazymatch goal with Ha_ev : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a) ?va, Hb_ev : Clight.eval_expr _ _ _ _ (cil_to_clight_expr b) ?vb, Hbin : Cop.sem_binary_operation _ Cop.One ?va _ ?vb _ m = Some v1 |- _ =>
        rewrite !cil_to_clight_expr_typeof in *; simpl in Hc |- *; change (to_attr false) with noattr in *; exists va; split; [exact Ha_ev | rewrite <- (sem_cmp_ne0_to_bool_cast _ _ va vb _ m v1 Ha (eval_tierc_zero_int_cil _ _ _ _ _ _ Hz Hb_ev) (or_introl Hbin)); exact Hc] end.
    + destruct (tierc_is_zero_int_cil a && tierc_is_int_or_long_nv (cil_typeof b)) eqn:H2; [|exists v1; split; assumption].
      apply andb_true_iff in H2 as [Hz Hb]; simpl in He, Hc; inv_eval He; lazymatch goal with Ha_ev : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a) ?va, Hb_ev : Clight.eval_expr _ _ _ _ (cil_to_clight_expr b) ?vb, Hbin : Cop.sem_binary_operation _ Cop.One ?va _ ?vb _ m = Some v1 |- _ =>
        rewrite !cil_to_clight_expr_typeof in *; simpl in Hc |- *; change (to_attr false) with noattr in *; exists vb; split; [exact Hb_ev | rewrite <- (sem_cmp_ne0_to_bool_cast _ _ vb va _ m v1 Hb (eval_tierc_zero_int_cil _ _ _ _ _ _ Hz Ha_ev) (or_intror Hbin)); exact Hc] end.
  - apply stmt_ret_refines_Sseq; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sif; [reflexivity | intros; assumption | exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sloop; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sswitch; [reflexivity | intros; assumption | stmt_switch_ind cases].
  - apply stmt_ret_refines_Slabel.
Qed.
Lemma rewrite_tierc_postdec_pair_sound : forall fe ge e s1 s2 s2' le m tr le' m' out,
  rewrite_tierc_postdec_pair s1 s2 = Some s2' ->
  ClightBigstep.exec_stmt fe ge e le m (Clight.Ssequence (to_clight_stmt s1) (to_clight_stmt s2')) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (Clight.Ssequence (to_clight_stmt s1) (to_clight_stmt s2)) tr le' m' out.
Proof. intros fe ge e s1 s2 s2' le m tr le' m' out Hrw Hexec; unfold rewrite_tierc_postdec_pair in Hrw.
  destruct s1 as [| |t1 lv1| | | | | | | | | | | | |]; try discriminate; destruct s2 as [|lv2 r2| | | | | | | | | | | | | |]; try discriminate.
  assert (Hlhs : forall lhs lhs' le0 m0 vs vb, is_pure_postinc_lval lv1 = true -> tierc_rewrite_postdec_lhs t1 lv1 lhs = Some lhs' ->
    Clight.eval_expr ge e le0 m0 (to_clight_expr lv1) vs -> Clight.eval_expr ge e (PTree.set (pos_of_z t1) vs le0) m0 (to_clight_expr lhs') vb ->
    Clight.eval_expr ge e (PTree.set (pos_of_z t1) vs le0) m0 (to_clight_expr lhs) vb /\ clight_typeof lhs' = clight_typeof lhs).
  { intros lhs lhs' le0 m0 vs vb Hpure Hrl Hevs Hevb; unfold tierc_rewrite_postdec_lhs in Hrl; destruct lhs as [| | | | |t2 tt2| | | | |inner tc| | |]; try discriminate.
    - destruct (Z.eqb t1 t2 && btype_eqb (clight_typeof lv1) tt2) eqn:Hg; [|discriminate]; apply andb_true_iff in Hg as [Ht Hty]; apply Z.eqb_eq in Ht; apply btype_eqb_eq in Hty; subst t2 tt2; inversion Hrl; subst lhs'; clear Hrl.
      pose proof (eval_postinc_lval_determ ge e le0 _ m0 lv1 vs vb Hpure Hevs Hevb) as ->; split; [apply Clight.eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity].
    - destruct inner as [| | | | |t2 tt2| | | | | | | |]; try discriminate; destruct (Z.eqb t1 t2 && btype_eqb (clight_typeof lv1) tt2 && btype_eqb tc (BTint BI32 BSigned false) && is_narrow_int_nonvol tt2) eqn:Hg; [|discriminate].
      repeat rewrite andb_true_iff in Hg; destruct Hg as [[[Ht Hty] Htc] _]; apply Z.eqb_eq in Ht; apply btype_eqb_eq in Hty; subst t2 tt2; inversion Hrl; subst lhs'; clear Hrl.
      simpl in Hevb; inv_eval Hevb; lazymatch goal with Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr lv1) ?vx, Hcv1 : Cop.sem_cast ?vx _ _ m0 = Some vb |- _ =>
        pose proof (eval_postinc_lval_determ ge e le0 _ m0 lv1 vs vx Hpure Hevs Hev1) as ->; split; [simpl; eapply Clight.eval_Ecast; [apply Clight.eval_Etempvar; rewrite PTree.gss; reflexivity | rewrite to_clight_expr_typeof in Hcv1; exact Hcv1] | reflexivity] end. }
  destruct r2 as [| | | | | | | | |op lhs rhs rty|rc tc| | |]; try discriminate;
    [| destruct rc as [| | | | | | | | |op lhs rhs rty| | | |]; try discriminate ];
    (destruct (Z.gtb t1 0 && tierc_is_postdec_op op && is_pure_postinc_lval lv1 && kexpr_eqb lv1 lv2) eqn:Hg; [|discriminate]);
    (destruct (tierc_rewrite_postdec_lhs t1 lv1 lhs) as [lhs'|] eqn:Hrl; [|discriminate]); inv Hrw;
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[[_ _] Hpure] Hlv]; apply kexpr_eqb_eq in Hlv; subst lv2;
    simpl in Hexec; (inv Hexec; [|match goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end]);
    lazymatch goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ Out_normal, Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Hs1; inv Hs2 end;
    try lazymatch goal with Hc : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) _ |- _ => inv Hc; [|match goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ecast _ _) _ _ _ |- _ => inv Hlv end] end;
    lazymatch goal with Hb : Clight.eval_expr _ _ _ _ (Clight.Ebinop _ _ _ _) _ |- _ => inv Hb; [|match goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ebinop _ _ _ _) _ _ _ |- _ => inv Hlv end] end;
    lazymatch goal with Hevs : Clight.eval_expr _ _ le ?m0 (to_clight_expr lv1) ?vs, Hevb : Clight.eval_expr _ _ (PTree.set _ ?vs le) ?m0 (to_clight_expr lhs') ?vb |- _ =>
      destruct (Hlhs _ _ _ _ _ _ Hpure Hrl Hevs Hevb) as [Hevt Htyt];
      simpl; (eapply ClightBigstep.exec_Sseq_1 with (t1 := E0) (t2 := E0); [eapply ClightBigstep.exec_Sset; exact Hevs|]);
      (eapply ClightBigstep.exec_Sassign; [eassumption | first [eapply Clight.eval_Ebinop; [exact Hevt | eassumption | rewrite !to_clight_expr_typeof, <- Htyt in *; eassumption] | eapply Clight.eval_Ecast; [eapply Clight.eval_Ebinop; [exact Hevt | eassumption | rewrite !to_clight_expr_typeof, <- Htyt in *; eassumption] | eassumption]] | eassumption | eassumption]) end.
Qed.
Lemma norm_tierc_postdec_seq_spec : forall s1 s2,
  (exists s2a rest s2a', s2 = KSSeq s2a rest /\ rewrite_tierc_postdec_pair s1 s2a = Some s2a' /\ norm_tierc_postdec_clight (KSSeq s1 s2) = KSSeq s1 (KSSeq s2a' (norm_tierc_postdec_clight rest))) \/
  (exists s2', rewrite_tierc_postdec_pair s1 s2 = Some s2' /\ norm_tierc_postdec_clight (KSSeq s1 s2) = KSSeq s1 s2') \/
  norm_tierc_postdec_clight (KSSeq s1 s2) = KSSeq (norm_tierc_postdec_clight s1) (norm_tierc_postdec_clight s2).
Proof. intros s1 [| | | | | |s2a rest| | | | | | | | |];
    try (match goal with |- context [norm_tierc_postdec_clight (KSSeq ?a ?x)] =>
      change (norm_tierc_postdec_clight (KSSeq a x)) with (match rewrite_tierc_postdec_pair a x with Some s2' => KSSeq a s2' | None => KSSeq (norm_tierc_postdec_clight a) (norm_tierc_postdec_clight x) end);
      destruct (rewrite_tierc_postdec_pair a x) as [s2'|] eqn:Hrw; [right; left; exists s2'; auto | right; right; reflexivity] end).
  change (norm_tierc_postdec_clight (KSSeq s1 (KSSeq s2a rest))) with (match rewrite_tierc_postdec_pair s1 s2a with Some s2a' => KSSeq s1 (KSSeq s2a' (norm_tierc_postdec_clight rest)) | None => KSSeq (norm_tierc_postdec_clight s1) (norm_tierc_postdec_clight (KSSeq s2a rest)) end).
  destruct (rewrite_tierc_postdec_pair s1 s2a) as [s2a'|] eqn:Hrw; [left; exists s2a, rest, s2a'; auto | right; right; reflexivity].
Qed.

Lemma norm_tierc_postdec_clight_sound : forall fe ge e ks le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc_postdec_clight ks)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt ks) tr le' m' out.
Proof. intros fe ge e ks; remember (postinc_stmt_size ks) as n eqn:Hn; revert ks Hn; induction n as [n IH] using lt_wf_ind.
  intros ks Hn le m tr le' m' out Hexec; destruct ks as [| | | | | |ks1 ks2|cond ks1 ks2|kl1 kl2|kc kcs| | | | | |klbl ks1]; try exact Hexec.
  - destruct (norm_tierc_postdec_seq_spec ks1 ks2) as [[s2a [rest [s2a' [-> [Hrw Hq]]]]] | [[s2' [Hrw Hq]] | Hq]].
    + rewrite Hq in Hexec; simpl in Hexec; inv Hexec; [|eapply ClightBigstep.exec_Sseq_2; eassumption].
      lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt ks1) ?t1 ?le1 ?m1 Out_normal, H23 : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Ssequence (to_clight_stmt s2a') (to_clight_stmt (norm_tierc_postdec_clight rest))) ?t2 _ _ _ |- _ =>
        inv H23; [ rewrite <- Eapp_assoc; lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ le1 m1 (to_clight_stmt s2a') ?ta ?lea ?ma Out_normal, Hr : ClightBigstep.exec_stmt _ _ _ ?lea ?ma (to_clight_stmt (norm_tierc_postdec_clight rest)) ?tr0 _ _ _ |- _ =>
                     assert (H12 : ClightBigstep.exec_stmt fe ge e le m (Ssequence (to_clight_stmt ks1) (to_clight_stmt s2a)) (t1 ** ta) lea ma Out_normal) by (eapply rewrite_tierc_postdec_pair_sound; [exact Hrw | eapply ClightBigstep.exec_Sseq_1; eassumption]);
                     apply exec_stmt_seq_assoc_l2r; eapply ClightBigstep.exec_Sseq_1; [exact H12 | eapply IH with (m := postinc_stmt_size rest); [simpl; lia | reflexivity | exact Hr]] end
                 | assert (H12 : ClightBigstep.exec_stmt fe ge e le m (Ssequence (to_clight_stmt ks1) (to_clight_stmt s2a)) (t1 ** t2) le' m' out) by (eapply rewrite_tierc_postdec_pair_sound; [exact Hrw | eapply ClightBigstep.exec_Sseq_1; eassumption]);
                   apply exec_stmt_seq_assoc_l2r; eapply ClightBigstep.exec_Sseq_2; [exact H12 | assumption] ] end.
    + rewrite Hq in Hexec; simpl in Hexec; eapply rewrite_tierc_postdec_pair_sound; eassumption.
    + rewrite Hq in Hexec; simpl in Hexec; inv Hexec; [eapply ClightBigstep.exec_Sseq_1; [eapply IH with (m := postinc_stmt_size ks1); [simpl; lia | reflexivity | eassumption] | eapply IH with (m := postinc_stmt_size ks2); [simpl; lia | reflexivity | eassumption]] | eapply ClightBigstep.exec_Sseq_2; [eapply IH with (m := postinc_stmt_size ks1); [simpl; lia | reflexivity | eassumption] | assumption]].
  - simpl in Hexec; inv Hexec; destruct b; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [eassumption | eassumption | eapply IH with (m := postinc_stmt_size ks1); [simpl; lia | reflexivity | eassumption]] | eapply ClightBigstep.exec_Sifthenelse with (b := false); [eassumption | eassumption | eapply IH with (m := postinc_stmt_size ks2); [simpl; lia | reflexivity | eassumption]]].
  - simpl in Hexec; eapply exec_loop_same_sim; [| | exact Hexec]; intros; [eapply IH with (m := postinc_stmt_size kl1); [subst; simpl; lia | reflexivity | eassumption] | eapply IH with (m := postinc_stmt_size kl2); [subst; simpl; lia | reflexivity | eassumption]].
  - simpl in Hexec |- *; inv Hexec; econstructor; [eassumption | eassumption |].
    assert (Hrel : ls_rel (fun b1 b2 => forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 b1 t0 l0' m0' o0 -> ClightBigstep.exec_stmt fe ge e l0 m0 b2 t0 l0' m0' o0)
      ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end) ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_postdec_clight b) :: go tl end) kcs))
      ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end) kcs))
      by (assert (Hsz : (postinc_cases_size kcs < postinc_stmt_size (KSSwitch kc kcs))%nat) by (rewrite postinc_stmt_size_switch; lia);
          generalize (postinc_stmt_size (KSSwitch kc kcs)) IH Hsz; clear; intros N IH Hsz; induction kcs as [|[k b] tl IHc]; simpl in *; [exact I | repeat split; [intros; eapply IH with (m := postinc_stmt_size b); [lia | reflexivity | eassumption] | apply IHc; lia]]).
    eapply seq_of_ls_exact_sim; [apply select_switch_rel; exact Hrel | eassumption].
  - simpl in Hexec; inv Hexec.
Qed.
Lemma val_of_bool_vint : forall b, exists n, Val.of_bool b = Vint n.
Proof. intros []; eexists; reflexivity. Qed.
Lemma is_bool_producing_i32s_eval_vint : forall ge eenv le m e v,
  is_bool_producing_i32s_clight e = true -> Clight.eval_expr ge eenv le m (to_clight_expr e) v ->
  clight_typeof e = BTint BI32 BSigned false /\ exists n, v = Vint n.
Proof. intros ge eenv le m e v Hb Hev; destruct e as [| | | | | | | |op a ty|op a b ty| | | |]; simpl in Hb; try discriminate.
  - destruct op; try discriminate; destruct ty as [|[] [] []| | | | | | |]; try discriminate; split; [reflexivity|].
    inv_eval Hev; lazymatch goal with Hu : Cop.sem_unary_operation _ _ _ _ = Some v |- _ => unfold Cop.sem_unary_operation, Cop.sem_notbool in Hu; destruct (Cop.bool_val _ _ _); inv Hu; apply val_of_bool_vint end.
  - destruct ty as [|[] [] []| | | | | | |]; try discriminate; destruct op; simpl in Hb; try discriminate; (split; [reflexivity|]);
    inv_eval Hev; lazymatch goal with Hbin : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some v |- _ =>
      unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.cmp_ptr, Cop.sem_binarith, option_map in Hbin;
      repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end; inv Hbin; apply val_of_bool_vint end.
Qed.
Lemma norm_tierc_bool_cast_clight_typeof : forall e, clight_typeof (norm_tierc_bool_cast_clight e) = clight_typeof e.
Proof. induction e; simpl; try reflexivity; destruct ty as [|[] [] []| | | | | | |]; try reflexivity; destruct (is_bool_producing_i32s_clight (norm_tierc_bool_cast_clight e)) eqn:Hb; [|reflexivity].
  destruct (norm_tierc_bool_cast_clight e) as [| | | | | | | |op a ty|op a b ty| | | |]; simpl in Hb; try discriminate;
    [destruct op; try discriminate; destruct ty as [|[] [] []| | | | | | |]; try discriminate; reflexivity | destruct ty as [|[] [] []| | | | | | |]; try discriminate; reflexivity].
Qed.

Lemma norm_tierc_bool_cast_clight_sound : forall ge eenv le m e,
  (forall v, Clight.eval_expr ge eenv le m (to_clight_expr (norm_tierc_bool_cast_clight e)) v -> Clight.eval_expr ge eenv le m (to_clight_expr e) v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_tierc_bool_cast_clight e)) loc ofs bf -> Clight.eval_lvalue ge eenv le m (to_clight_expr e) loc ofs bf).
Proof. intros ge eenv le m e; induction e; try (split; intros; assumption).
  - destruct IHe as [IHev _]; split; [intros v H; simpl in H |- *; inv H; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ => inv Hl; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; eassumption | exact Hd] end | intros loc ofs bf H; simpl in H |- *; inv H; eapply Clight.eval_Ederef; apply IHev; eassumption].
  - destruct IHe as [_ IHlv]; split; [intros v H; inv_addrof H; eapply Clight.eval_Eaddrof; apply IHlv; eassumption | intros loc ofs bf H; simpl in H; inv H].
  - destruct IHe as [IHev _]; split; [intros v H; simpl in H |- *; inv_eval H; eapply Clight.eval_Eunop; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_bool_cast_clight_typeof in *; eassumption] | intros loc ofs bf H; simpl in H; inv H].
  - destruct IHe1 as [IH1 _], IHe2 as [IH2 _]; split; [intros v H; simpl in H |- *; inv_eval H; eapply Clight.eval_Ebinop; [apply IH1; eassumption | apply IH2; eassumption | rewrite !to_clight_expr_typeof, !norm_tierc_bool_cast_clight_typeof in *; eassumption] | intros loc ofs bf H; simpl in H; inv H].
  - destruct IHe as [IHev _]; split.
    + intros v H; simpl in H; destruct ty as [|[] [] []| | | | | | |]; try (inv_eval H; eapply Clight.eval_Ecast; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_bool_cast_clight_typeof in *; eassumption]).
      destruct (is_bool_producing_i32s_clight (norm_tierc_bool_cast_clight e)) eqn:Hb; [|inv_eval H; eapply Clight.eval_Ecast; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_bool_cast_clight_typeof in *; eassumption]].
      destruct (is_bool_producing_i32s_eval_vint _ _ _ _ _ _ Hb H) as [Hty [n ->]]; eapply Clight.eval_Ecast; [apply IHev; exact H | rewrite to_clight_expr_typeof, <- norm_tierc_bool_cast_clight_typeof, Hty; reflexivity].
    + intros loc ofs bf H; simpl in H; destruct ty as [|[] [] []| | | | | | |]; try (inv H; fail); destruct (is_bool_producing_i32s_clight (norm_tierc_bool_cast_clight e)) eqn:Hb; [|inv H]; destruct (norm_tierc_bool_cast_clight e) as [| | | | | | | |op a ty|op a b ty| | | |]; simpl in Hb; try discriminate; inv H.
  - destruct IHe as [IHev _]; assert (Hlv : forall loc ofs bf, Clight.eval_lvalue ge eenv le m (to_clight_expr (KEField (norm_tierc_bool_cast_clight e) fid ty)) loc ofs bf -> Clight.eval_lvalue ge eenv le m (to_clight_expr (KEField e fid ty)) loc ofs bf)
      by (intros loc ofs bf H; simpl in H |- *; inv H; [eapply Clight.eval_Efield_struct | eapply Clight.eval_Efield_union]; first [apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_bool_cast_clight_typeof in *; eassumption | eassumption]);
      split; [intros v H; simpl in H |- *; inv H; eapply Clight.eval_Elvalue; [apply Hlv; eassumption | eassumption] | exact Hlv].
Qed.

Lemma norm_tierc_bool_cast_expr_stmt_clight_sound : forall fe ge eenv ret_ty s,
  stmt_ret_refines fe ge eenv ret_ty (to_clight_stmt (norm_tierc_bool_cast_expr_stmt_clight s)) (to_clight_stmt s).
Proof. intros fe ge eenv ret_ty s; induction s using clight_stmt_ind_full; cbn [norm_tierc_bool_cast_expr_stmt_clight to_clight_stmt]; try apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _)).
  - apply stmt_ret_refines_Sassign; [rewrite !to_clight_expr_typeof, norm_tierc_bool_cast_clight_typeof; reflexivity | intros le m loc ofs bf; apply norm_tierc_bool_cast_clight_sound | intros le m v [v1 [He Hc]]; exists v1; split; [apply norm_tierc_bool_cast_clight_sound; exact He | rewrite !to_clight_expr_typeof, !norm_tierc_bool_cast_clight_typeof in *; exact Hc]].
  - apply stmt_ret_refines_Sset; intros le m v; apply norm_tierc_bool_cast_clight_sound.
  - apply stmt_ret_refines_Scall; [rewrite !to_clight_expr_typeof, norm_tierc_bool_cast_clight_typeof; reflexivity | intros le m v; apply norm_tierc_bool_cast_clight_sound | intros le m tyargs tyres cconv vargs _ Hal; clear - Hal; revert tyargs vargs Hal; induction args as [|a tl IH]; intros tys vs H; simpl in H |- *; inv H; [constructor|]; econstructor; [apply norm_tierc_bool_cast_clight_sound; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_bool_cast_clight_typeof in *; eassumption | apply IH; eassumption]].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor; [apply norm_tierc_bool_cast_clight_sound; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_bool_cast_clight_typeof in *; eassumption | match goal with H2 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H2; constructor end].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor; [apply norm_tierc_bool_cast_clight_sound; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_bool_cast_clight_typeof in *; eassumption | match goal with H2 : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv H2; econstructor; [apply norm_tierc_bool_cast_clight_sound; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_bool_cast_clight_typeof in *; eassumption | match goal with H3 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H3; constructor end] end].
  - apply stmt_ret_refines_Sseq; [exact IHs1 | exact IHs2].
  - intros le m t le' m' out H Hok; inv H.
    lazymatch goal with Hev : Clight.eval_expr _ _ _ _ _ ?v1, Hbv : Cop.bool_val ?v1 _ m = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      assert (Hcond : exists vc, Clight.eval_expr ge eenv le m (to_clight_expr c) vc /\ Cop.bool_val vc (Clight.typeof (to_clight_expr c)) m = Some b);
      [ unfold strip_if_bool_cast_clight in Hev, Hbv; destruct (norm_tierc_bool_cast_clight c) as [| | | | | | | | | |inner tc| | |] eqn:Enc;
          try (exists v1; split; [apply norm_tierc_bool_cast_clight_sound; rewrite Enc; exact Hev | rewrite to_clight_expr_typeof, <- norm_tierc_bool_cast_clight_typeof, Enc; rewrite to_clight_expr_typeof in Hbv; exact Hbv]);
        destruct tc as [|[] [] []| | | | | | |]; try (exists v1; split; [apply norm_tierc_bool_cast_clight_sound; rewrite Enc; exact Hev | rewrite to_clight_expr_typeof, <- norm_tierc_bool_cast_clight_typeof, Enc; rewrite to_clight_expr_typeof in Hbv; exact Hbv]);
        destruct (is_bool_btype (clight_typeof inner)) eqn:Hb; [|exists v1; split; [apply norm_tierc_bool_cast_clight_sound; rewrite Enc; exact Hev | rewrite to_clight_expr_typeof, <- norm_tierc_bool_cast_clight_typeof, Enc; rewrite to_clight_expr_typeof in Hbv; exact Hbv]];
        destruct (clight_typeof inner) as [|[] [] []| | | | | | |] eqn:Hti; simpl in Hb; try discriminate; rewrite to_clight_expr_typeof, Hti in Hbv; simpl in Hbv; destruct v1; try discriminate;
        exists (Vint i); split; [apply norm_tierc_bool_cast_clight_sound; rewrite Enc; simpl; eapply Clight.eval_Ecast; [exact Hev | rewrite to_clight_expr_typeof, Hti; reflexivity] | rewrite to_clight_expr_typeof, <- norm_tierc_bool_cast_clight_typeof, Enc; exact Hbv] |];
      destruct Hcond as [vc [Hevc Hbvc]]; destruct b;
      [ destruct (IHs1 _ _ _ _ _ _ Hbr Hok) as [out2 [Hx2 Ho2]]; exists out2; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hevc | exact Hbvc | exact Hx2] | exact Ho2]
      | destruct (IHs2 _ _ _ _ _ _ Hbr Hok) as [out2 [Hx2 Ho2]]; exists out2; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hevc | exact Hbvc | exact Hx2] | exact Ho2] ] end.
  - apply stmt_ret_refines_Sloop; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sswitch; [rewrite !to_clight_expr_typeof, norm_tierc_bool_cast_clight_typeof; reflexivity | intros le m v; apply norm_tierc_bool_cast_clight_sound | stmt_switch_ind cases].
  - destruct oe as [re|]; [|apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _))]; apply stmt_ret_refines_Sreturn; intros le m v [v1 [He Hc]]; exists v1; split; [apply norm_tierc_bool_cast_clight_sound; exact He | rewrite !to_clight_expr_typeof, norm_tierc_bool_cast_clight_typeof in *; exact Hc].
  - apply stmt_ret_refines_Slabel.
Qed.
Lemma extract_sc_bool_rhs_eval : forall ge eenv le m e b v bv,
  extract_sc_bool_rhs e = Some b -> Clight.eval_expr ge eenv le m (to_clight_expr b) v ->
  Cop.bool_val v (Clight.typeof (to_clight_expr b)) m = Some bv ->
  exists vr, Clight.eval_expr ge eenv le m (to_clight_expr e) vr /\ Cop.bool_val vr (Tint I32 Signed noattr) m = Some bv.
Proof. intros ge eenv le m e b v bv Hext Hev Hbv; unfold extract_sc_bool_rhs in Hext.
  assert (Hplain : (is_bool_btype (clight_typeof b) || is_bool_producing_i32s_clight b) = true -> Cop.bool_val v (Tint I32 Signed noattr) m = Some bv)
    by (intro Hg; apply orb_true_iff in Hg as [Hb | Hp]; [destruct (clight_typeof b) as [|[] [] []| | | | | | |] eqn:Htb; simpl in Hb; try discriminate; rewrite to_clight_expr_typeof, Htb in Hbv; exact Hbv | destruct (is_bool_producing_i32s_eval_vint _ _ _ _ _ _ Hp Hev) as [Htb _]; rewrite to_clight_expr_typeof, Htb in Hbv; exact Hbv]).
  destruct e as [| | | | | | | | | |inner tc| | |];
    try (lazymatch goal with H : (if ?c then _ else _) = Some _ |- _ => destruct c eqn:Hg; [inv H; exists v; split; [exact Hev | apply Hplain; exact Hg] | discriminate] end).
  destruct tc as [|[] [] []| | | | | | |]; simpl in Hext; try discriminate.
  - destruct (clight_typeof inner) as [|sz sg []| | | | | | |] eqn:Htb; try discriminate; inv Hext.
    rewrite to_clight_expr_typeof, Htb in Hbv; destruct sz, sg; unfold Cop.bool_val in Hbv; simpl in Hbv; change Archi.ptr64 with true in Hbv; destruct v as [|n| | | |]; simpl in Hbv; try discriminate;
    (exists (Vint n); split; [simpl; eapply Clight.eval_Ecast; [exact Hev | rewrite to_clight_expr_typeof, Htb; unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity] | exact Hbv]).
  - inv Hext; exists (Val.of_bool bv); split; [simpl; eapply Clight.eval_Ecast; [exact Hev | change (to_attr false) with noattr; apply sem_cast_to_bool_of_bool_val; exact Hbv] | destruct bv; reflexivity].
Qed.
Lemma rewrite_tierc_bool_sc_pair_no_read : forall s1 s2 tid m,
  rewrite_tierc_bool_sc_pair s1 s2 = Some (tid, m) -> sc_stmt_reads_id tid m = false.
Proof. intros s1 s2 tid m H; unfold rewrite_tierc_bool_sc_pair in H.
  destruct s1 as [| | | | | | |a s1t s1f| | | | | | | |]; try discriminate; destruct s1t as [| |t1 e1| | | | | | | | | | | | |]; try discriminate; destruct s1f as [| |t2 e2| | | | | | | | | | | | |]; try discriminate; destruct s2 as [| | | | | | |cond brt brf| | | | | | | |]; try discriminate; destruct (extract_if_temp_cond cond) as [[t3 neg]|]; [|discriminate].
  destruct (Z.gtb t1 0 && Z.eqb t1 t2 && Z.eqb t1 t3 && negb (sc_expr_reads_id (pos_of_z t1) a) && negb (sc_stmt_reads_id (pos_of_z t1) (if neg then brf else brt)) && negb (sc_stmt_reads_id (pos_of_z t1) (if neg then brt else brf))) eqn:Hg; [|discriminate].
  repeat rewrite andb_true_iff in Hg; destruct Hg as [[[[[_ _] _] Hna] Hnst] Hnsf]; apply negb_true_iff in Hna; apply negb_true_iff in Hnst; apply negb_true_iff in Hnsf.
  destruct (extract_sc_const01 e1) as [[|]|], (extract_sc_bool_rhs e2) as [b|];
    try (destruct (negb (sc_expr_reads_id (pos_of_z t1) b)) eqn:Hnb; [|discriminate]; inv H; apply negb_true_iff in Hnb; simpl; rewrite Hna, Hnb, Hnst, Hnsf; reflexivity);
    destruct (extract_sc_bool_rhs e1) as [b1|], (extract_sc_const01 e2) as [[|]|]; try discriminate;
    (destruct (negb (sc_expr_reads_id (pos_of_z t1) b1)) eqn:Hnb; [|discriminate]); inv H; apply negb_true_iff in Hnb; simpl; rewrite Hna, Hnb, Hnst, Hnsf; reflexivity.
Qed.
Lemma rewrite_tierc_bool_sc_pair_sound : forall fe ge eenv s1 s2 tid merged le1 le2 m tr le2' m' out (P : ident -> Prop),
  rewrite_tierc_bool_sc_pair s1 s2 = Some (tid, merged) -> (forall id, sc_stmt_reads_id id merged = true -> P id) ->
  ~ P tid -> te_agree_on P le1 le2 -> ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt merged) tr le2' m' out ->
  exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2'.
Proof. intros fe ge eenv s1 s2 tid merged le1 le2 m tr le2' m' out P Hrw Hread HnotP Hag Hexec; unfold rewrite_tierc_bool_sc_pair in Hrw.
  destruct s1 as [| | | | | | |a s1t s1f| | | | | | | |]; try discriminate; destruct s1t as [| |t1 e1| | | | | | | | | | | | |]; try discriminate; destruct s1f as [| |t2 e2| | | | | | | | | | | | |]; try discriminate; destruct s2 as [| | | | | | |cond brt brf| | | | | | | |]; try discriminate; destruct (extract_if_temp_cond cond) as [[t3 neg]|] eqn:Hic; [|discriminate].
  destruct (Z.gtb t1 0 && Z.eqb t1 t2 && Z.eqb t1 t3 && negb (sc_expr_reads_id (pos_of_z t1) a) && negb (sc_stmt_reads_id (pos_of_z t1) (if neg then brf else brt)) && negb (sc_stmt_reads_id (pos_of_z t1) (if neg then brt else brf))) eqn:Hg; [|discriminate].
  repeat rewrite andb_true_iff in Hg; destruct Hg as [[[[[_ Ht2] Ht3] _] _] _]; apply Z.eqb_eq in Ht2; apply Z.eqb_eq in Ht3; subst t2 t3.
  assert (Hcond_eval : forall le0 v bv, Maps.PTree.get (pos_of_z t1) le0 = Some v -> Cop.bool_val v (Tint I32 Signed noattr) m = Some bv ->
    exists vc, Clight.eval_expr ge eenv le0 m (to_clight_expr cond) vc /\ Cop.bool_val vc (Clight.typeof (to_clight_expr cond)) m = Some (if neg then negb bv else bv))
    by (intros le0 v bv Hget Hbv; unfold extract_if_temp_cond in Hic; destruct cond as [| | | | |tc tyc| | |op ci tyu| | | | |]; try discriminate;
        [ destruct tyc as [|[] [] []| | | | | | |]; try discriminate; inv Hic; exists v; split; [apply Clight.eval_Etempvar; exact Hget | simpl; change (to_attr false) with noattr; exact Hbv]
        | destruct op; try discriminate; destruct ci as [| | | | |tc tyc| | | | | | | |]; try discriminate; destruct tyc as [|[] [] []| | | | | | |]; try discriminate; destruct tyu as [|[] [] []| | | | | | |]; try discriminate; inv Hic;
          exists (Val.of_bool (negb bv)); split; [simpl; eapply Clight.eval_Eunop; [apply Clight.eval_Etempvar; exact Hget | unfold Cop.sem_unary_operation, Cop.sem_notbool; simpl; change (to_attr false) with noattr; rewrite Hbv; reflexivity] | destruct bv; reflexivity] ]).
  assert (Hc01 : forall e b0, extract_sc_const01 e = Some b0 -> exists vr, Clight.eval_expr ge eenv le1 m (to_clight_expr e) vr /\ Cop.bool_val vr (Tint I32 Signed noattr) m = Some b0)
    by (intros e b0 H0; unfold extract_sc_const01 in H0; destruct e as [v ty| | | | | | | | | | | | |]; try discriminate; destruct ty as [|[] [] []| | | | | | |]; try discriminate;
        destruct (Z.eqb v 0) eqn:E0; [apply Z.eqb_eq in E0; subst v; inv H0; exists (Vint Int.zero); split; [constructor | reflexivity]|];
        destruct (Z.eqb v 1) eqn:E1; [|discriminate]; apply Z.eqb_eq in E1; subst v; inv H0; exists (Vint Int.one); split; [constructor | reflexivity]).
  assert (Htid : tid = pos_of_z t1)
    by (destruct (extract_sc_const01 e1) as [[|]|], (extract_sc_bool_rhs e2) as [b|]; try (destruct (negb (sc_expr_reads_id (pos_of_z t1) b)); inv Hrw; reflexivity);
        destruct (extract_sc_bool_rhs e1) as [b1|], (extract_sc_const01 e2) as [[|]|]; try discriminate; destruct (negb (sc_expr_reads_id (pos_of_z t1) b1)); inv Hrw; reflexivity); subst tid.
  set (st := if neg then brf else brt); set (sf := if neg then brt else brf).
  assert (Hrun_pair : forall va ba vr bv,
    Clight.eval_expr ge eenv le1 m (to_clight_expr a) va -> Cop.bool_val va (Clight.typeof (to_clight_expr a)) m = Some ba ->
    Clight.eval_expr ge eenv le1 m (to_clight_expr (if ba then e1 else e2)) vr -> Cop.bool_val vr (Tint I32 Signed noattr) m = Some bv ->
    (forall id, sc_stmt_reads_id id (if bv then st else sf) = true -> P id) ->
    ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt (if bv then st else sf)) tr le2' m' out ->
    exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq (KSIf a (KSSet t1 e1) (KSSet t1 e2)) (KSIf cond brt brf))) tr le1' m' out /\ te_agree_on P le1' le2').
  { intros va ba vr bv Heva Hbva Hevr Hbv Hrd Hbr; set (le1m := Maps.PTree.set (pos_of_z t1) vr le1).
    assert (Hagm : te_agree_on P le1m le2) by (intros id Hid; unfold le1m; rewrite Maps.PTree.gso; [apply Hag, Hid | intro Heq; subst; contradiction]).
    destruct (Hcond_eval le1m vr bv (Maps.PTree.gss _ _ _) Hbv) as [vc [Hevc Hbvc]].
    destruct (te_agree_sim_refl fe ge eenv (if bv then st else sf) P le1m le2 m tr le2' m' out Hrd Hagm Hbr) as [le1' [Hx Hag']].
    exists le1'; split; [|exact Hag']; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1;
      [ simpl; eapply ClightBigstep.exec_Sifthenelse; [exact Heva | exact Hbva | destruct ba; eapply ClightBigstep.exec_Sset; exact Hevr]
      | simpl; eapply ClightBigstep.exec_Sifthenelse; [exact Hevc | exact Hbvc | unfold st, sf in Hx; destruct neg, bv; simpl in *; exact Hx] ]. }
  assert (Hcb : forall (c1 : bool) b, extract_sc_const01 e1 = Some c1 -> extract_sc_bool_rhs e2 = Some b -> merged = KSIf a (if c1 then st else sf) (KSIf b st sf) ->
    exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq (KSIf a (KSSet t1 e1) (KSSet t1 e2)) (KSIf cond brt brf))) tr le1' m' out /\ te_agree_on P le1' le2').
  { intros c1 b He1 He2 ->; simpl in Hexec; inv Hexec; lazymatch goal with Ha : Clight.eval_expr _ _ le2 m (to_clight_expr a) ?va, Hbva : Cop.bool_val ?va _ m = Some ?ba, Hbr : ClightBigstep.exec_stmt _ _ _ le2 m _ tr le2' m' out |- _ =>
      assert (Heva : Clight.eval_expr ge eenv le1 m (to_clight_expr a) va) by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Ha | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl; rewrite Hid; reflexivity]);
      destruct ba;
      [ destruct (Hc01 e1 c1 He1) as [vr [Hevr Hbv]]; eapply (Hrun_pair va true vr c1 Heva Hbva Hevr Hbv); [intros id Hid; apply Hread; simpl; destruct c1; rewrite Hid, orb_true_r; reflexivity | exact Hbr]
      | simpl in Hbr; inv Hbr; lazymatch goal with Hb_ev : Clight.eval_expr _ _ le2 m (to_clight_expr b) ?vb, Hbvb : Cop.bool_val ?vb _ m = Some ?bb, Hbr2 : ClightBigstep.exec_stmt _ _ _ le2 m _ tr le2' m' out |- _ =>
          assert (Hevb : Clight.eval_expr ge eenv le1 m (to_clight_expr b) vb) by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hb_ev | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl; rewrite Hid, !orb_true_r; reflexivity]);
          destruct (extract_sc_bool_rhs_eval ge eenv le1 m e2 b vb bb He2 Hevb Hbvb) as [vr [Hevr Hbv]];
          eapply (Hrun_pair va false vr bb Heva Hbva Hevr Hbv); [intros id Hid; apply Hread; simpl; destruct bb; rewrite Hid, !orb_true_r; reflexivity | destruct bb; exact Hbr2] end ] end. }
  assert (Hbc : forall b (c2 : bool), extract_sc_bool_rhs e1 = Some b -> extract_sc_const01 e2 = Some c2 -> merged = KSIf a (KSIf b st sf) (if c2 then st else sf) ->
    exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq (KSIf a (KSSet t1 e1) (KSSet t1 e2)) (KSIf cond brt brf))) tr le1' m' out /\ te_agree_on P le1' le2').
  { intros b c2 He1 He2 ->; simpl in Hexec; inv Hexec; lazymatch goal with Ha : Clight.eval_expr _ _ le2 m (to_clight_expr a) ?va, Hbva : Cop.bool_val ?va _ m = Some ?ba, Hbr : ClightBigstep.exec_stmt _ _ _ le2 m _ tr le2' m' out |- _ =>
      assert (Heva : Clight.eval_expr ge eenv le1 m (to_clight_expr a) va) by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Ha | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl; rewrite Hid; reflexivity]);
      destruct ba;
      [ simpl in Hbr; inv Hbr; lazymatch goal with Hb_ev : Clight.eval_expr _ _ le2 m (to_clight_expr b) ?vb, Hbvb : Cop.bool_val ?vb _ m = Some ?bb, Hbr2 : ClightBigstep.exec_stmt _ _ _ le2 m _ tr le2' m' out |- _ =>
          assert (Hevb : Clight.eval_expr ge eenv le1 m (to_clight_expr b) vb) by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hb_ev | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl; rewrite Hid, !orb_true_r; reflexivity]);
          destruct (extract_sc_bool_rhs_eval ge eenv le1 m e1 b vb bb He1 Hevb Hbvb) as [vr [Hevr Hbv]];
          eapply (Hrun_pair va true vr bb Heva Hbva Hevr Hbv); [intros id Hid; apply Hread; simpl; destruct bb; rewrite Hid, !orb_true_r; reflexivity | destruct bb; exact Hbr2] end
      | destruct (Hc01 e2 c2 He2) as [vr [Hevr Hbv]]; eapply (Hrun_pair va false vr c2 Heva Hbva Hevr Hbv); [intros id Hid; apply Hread; simpl; destruct c2; rewrite Hid, !orb_true_r; reflexivity | exact Hbr] ] end. }
  destruct (extract_sc_const01 e1) as [[|]|] eqn:He1, (extract_sc_bool_rhs e2) as [b|] eqn:He2;
    try (destruct (negb (sc_expr_reads_id (pos_of_z t1) b)); [inv Hrw; eapply Hcb; [reflexivity | reflexivity | unfold st, sf; reflexivity] | discriminate]);
    destruct (extract_sc_bool_rhs e1) as [b1|] eqn:He1b, (extract_sc_const01 e2) as [[|]|] eqn:He2c; try discriminate;
    (destruct (negb (sc_expr_reads_id (pos_of_z t1) b1)); [inv Hrw; eapply Hbc; [reflexivity | reflexivity | unfold st, sf; reflexivity] | discriminate]).
Qed.

Lemma norm_tierc_bool_sc_clight_sound : forall fe ge eenv s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (norm_tierc_bool_sc_clight s)) tr le' m' out ->
  exists le1', ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le1' m' out.
Proof. intros fe ge eenv s le m tr le' m' out Hx; unfold norm_tierc_bool_sc_clight in Hx.
  apply (proj2 (norm_reassoc_clight_sound fe ge eenv _ le m tr le' m' out)) in Hx.
  destruct (tierc_dead_pair_fst_sound fe ge eenv rewrite_tierc_bool_sc_pair _ le m tr le' m' out rewrite_tierc_bool_sc_pair_no_read (rewrite_tierc_bool_sc_pair_sound fe ge eenv) Hx) as [l1 H1].
  apply (proj2 (norm_reassoc_clight_sound fe ge eenv _ le m tr l1 m' out)) in H1.
  destruct (tierc_dead_pair_fst_sound fe ge eenv rewrite_tierc_bool_sc_pair _ le m tr l1 m' out rewrite_tierc_bool_sc_pair_no_read (rewrite_tierc_bool_sc_pair_sound fe ge eenv) H1) as [l2 H2].
  exists l2; apply (proj2 (norm_reassoc_clight_sound fe ge eenv s le m tr l2 m' out)); exact H2.
Qed.

Lemma norm_tierc_bool_cast_stmt_clight_sound : forall fe ge eenv ret_ty s le m tr le' m' out vres,
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (norm_tierc_bool_cast_stmt_clight s)) tr le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype ret_ty) vres m' ->
  exists le1' out', ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le1' m' out' /\ ClightBigstep.outcome_result_value out' (to_ctype ret_ty) vres m'.
Proof. intros fe ge eenv ret_ty s le m tr le' m' out vres Hx Hres; unfold norm_tierc_bool_cast_stmt_clight in Hx.
  destruct (stmt_ret_refines_to_result _ _ _ _ _ _ _ _ _ _ _ _ _ (norm_tierc_bool_cast_expr_stmt_clight_sound fe ge eenv ret_ty _) Hx Hres) as [out' [H1 Hres']].
  destruct (norm_tierc_bool_sc_clight_sound fe ge eenv s le m tr le' m' out' H1) as [le1' H2]; exists le1', out'; split; [exact H2 | exact Hres'].
Qed.

(* === 6. Soundness of bit-exact IEEE-754 negated zero float fold === *)

Lemma float64_neg_zero_bitexact :
  Floats.Float.neg (Floats.Float.of_bits (Int64.repr 0)) = Floats.Float.of_bits (Int64.repr f64_neg_zero_bits).
Proof. rewrite (float_neg_of_bits_xor 0 ltac:(lia)); reflexivity. Qed.

Lemma float32_neg_zero_bitexact :
  Floats.Float32.neg (Floats.Float32.of_bits (Int.repr 0)) = Floats.Float32.of_bits (Int.repr f32_neg_zero_bits).
Proof. rewrite (float32_neg_of_bits_xor 0 ltac:(lia)); reflexivity. Qed.

Lemma cop_sem_neg_zero_f64 : forall v,
  Cop.sem_neg (Vfloat (Floats.Float.of_bits (Int64.repr 0))) (Ctypes.Tfloat Ctypes.F64 (to_attr v)) =
  Some (Vfloat (Floats.Float.of_bits (Int64.repr f64_neg_zero_bits))).
Proof. intro v; unfold Cop.sem_neg; simpl; f_equal; f_equal; apply float64_neg_zero_bitexact. Qed.

Lemma cop_sem_neg_zero_f32 : forall v,
  Cop.sem_neg (Vsingle (Floats.Float32.of_bits (Int.repr 0))) (Ctypes.Tfloat Ctypes.F32 (to_attr v)) =
  Some (Vsingle (Floats.Float32.of_bits (Int.repr f32_neg_zero_bits))).
Proof. intro v; unfold Cop.sem_neg; simpl; f_equal; f_equal; apply float32_neg_zero_bitexact. Qed.
Lemma norm_tierc_neg_zero_clight_typeof : forall e, clight_typeof (norm_tierc_neg_zero_clight e) = clight_typeof e.
Proof. induction e; simpl; try reflexivity; unfold norm_neg_zero_one_clight; destruct op; try reflexivity;
    destruct (norm_tierc_neg_zero_clight e) as [| |b t0|b t0| | | | | | | | | |]; try reflexivity;
    destruct t0 as [| | |[] v0| | | | |]; try reflexivity; destruct ty as [| | |[] v'| | | | |]; try reflexivity; destruct (Z.eqb b 0); reflexivity.
Qed.

Lemma norm_tierc_neg_zero_clight_sound : forall ge eenv le m e,
  (forall v, Clight.eval_expr ge eenv le m (to_clight_expr e) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (norm_tierc_neg_zero_clight e)) v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge eenv le m (to_clight_expr e) loc ofs bf <-> Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_tierc_neg_zero_clight e)) loc ofs bf).
Proof. intros ge eenv le m e; induction e; try (split; [intro; tauto | intros; tauto]).
  - destruct IHe as [IHev _]; deref_iff IHev.
  - destruct IHe as [_ IHlv]; addrof_iff IHlv.
  - destruct IHe as [IHev _]; split.
    + intro v; assert (Hstep : Clight.eval_expr ge eenv le m (to_clight_expr (KEUnop op e ty)) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (KEUnop op (norm_tierc_neg_zero_clight e) ty)) v)
        by (split; intro H; inv_eval H; eapply Clight.eval_Eunop; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_neg_zero_clight_typeof in *; eassumption | apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_neg_zero_clight_typeof in *; eassumption]).
      rewrite Hstep; simpl; unfold norm_neg_zero_one_clight; destruct op; try tauto;
        destruct (norm_tierc_neg_zero_clight e) as [| |b ty0|b ty0| | | | | | | | | |]; try tauto; destruct ty0 as [| | |[] v0| | | | |]; try tauto; destruct ty as [| | |[] v'| | | | |]; try tauto; destruct (Z.eqb b 0) eqn:Hb; try tauto; apply Z.eqb_eq in Hb; subst b; split; intro H; inv_eval H;
        [ lazymatch goal with He : Clight.eval_expr _ _ _ _ (Clight.Econst_single _ _) ?vx, Hu : Cop.sem_unary_operation _ ?vx _ m = Some v |- _ => inv_eval He; unfold Cop.sem_unary_operation in Hu; simpl in Hu; rewrite cop_sem_neg_zero_f32 in Hu; inv Hu; constructor end
        | eapply Clight.eval_Eunop; [constructor | unfold Cop.sem_unary_operation; simpl; apply cop_sem_neg_zero_f32]
        | lazymatch goal with He : Clight.eval_expr _ _ _ _ (Clight.Econst_float _ _) ?vx, Hu : Cop.sem_unary_operation _ ?vx _ m = Some v |- _ => inv_eval He; unfold Cop.sem_unary_operation in Hu; simpl in Hu; rewrite cop_sem_neg_zero_f64 in Hu; inv Hu; constructor end
        | eapply Clight.eval_Eunop; [constructor | unfold Cop.sem_unary_operation; simpl; apply cop_sem_neg_zero_f64] ].
    + intros loc ofs bf; simpl; unfold norm_neg_zero_one_clight; split; intro H; [inv H|]; destruct op; try (inv H; fail); destruct (norm_tierc_neg_zero_clight e); try (inv H; fail); destruct ty; try (inv H; fail);
        repeat match goal with H0 : Clight.eval_lvalue _ _ _ _ (to_clight_expr (match ?x with _ => _ end)) _ _ _ |- _ => destruct x end;
        repeat match goal with H0 : Clight.eval_lvalue _ _ _ _ (to_clight_expr (if ?x then _ else _)) _ _ _ |- _ => destruct x end; inv H.
  - destruct IHe1 as [IH1 _], IHe2 as [IH2 _]; split; [intro v; split; intro H; inv_eval H; eapply Clight.eval_Ebinop; [apply IH1; eassumption | apply IH2; eassumption | rewrite !to_clight_expr_typeof, !norm_tierc_neg_zero_clight_typeof in *; eassumption | apply IH1; eassumption | apply IH2; eassumption | rewrite !to_clight_expr_typeof, !norm_tierc_neg_zero_clight_typeof in *; eassumption] | intros loc ofs bf; simpl; split; intro H; inv H].
  - destruct IHe as [IHev _]; split; [intro v; split; intro H; inv_eval H; eapply Clight.eval_Ecast; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_neg_zero_clight_typeof in *; eassumption | apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_neg_zero_clight_typeof in *; eassumption] | intros loc ofs bf; simpl; split; intro H; inv H].
  - destruct IHe as [IHev _]; field_eq_iff IHev to_clight_expr_typeof norm_tierc_neg_zero_clight_typeof.
Qed.

Lemma norm_tierc_neg_zero_stmt_clight_sound : forall fe ge eenv ret_ty s,
  stmt_ret_refines fe ge eenv ret_ty (to_clight_stmt (norm_tierc_neg_zero_stmt_clight s)) (to_clight_stmt s).
Proof. intros fe ge eenv ret_ty s; induction s using clight_stmt_ind_full; cbn [norm_tierc_neg_zero_stmt_clight to_clight_stmt]; try apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _)).
  - apply stmt_ret_refines_Sassign; [rewrite !to_clight_expr_typeof, norm_tierc_neg_zero_clight_typeof; reflexivity | intros le m loc ofs bf; use_bwd_lv norm_tierc_neg_zero_clight_sound | intros le m v [v1 [He Hc]]; exists v1; split; [use_bwd norm_tierc_neg_zero_clight_sound; exact He | rewrite !to_clight_expr_typeof, !norm_tierc_neg_zero_clight_typeof in *; exact Hc]].
  - apply stmt_ret_refines_Sset; intros le m v; use_bwd norm_tierc_neg_zero_clight_sound.
  - apply stmt_ret_refines_Scall; [rewrite !to_clight_expr_typeof, norm_tierc_neg_zero_clight_typeof; reflexivity | intros le m v; use_bwd norm_tierc_neg_zero_clight_sound | intros le m tyargs tyres cconv vargs _ Hal; clear - Hal; revert tyargs vargs Hal; induction args as [|a tl IH]; intros tys vs H; simpl in H |- *; inv H; [constructor|]; econstructor; [use_bwd norm_tierc_neg_zero_clight_sound; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_neg_zero_clight_typeof in *; eassumption | apply IH; eassumption]].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor; [use_bwd norm_tierc_neg_zero_clight_sound; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_neg_zero_clight_typeof in *; eassumption | match goal with H2 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H2; constructor end].
  - apply stmt_ret_refines_Sbuiltin; intros le m vargs H; inv H; econstructor; [use_bwd norm_tierc_neg_zero_clight_sound; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_neg_zero_clight_typeof in *; eassumption | match goal with H2 : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv H2; econstructor; [use_bwd norm_tierc_neg_zero_clight_sound; eassumption | rewrite !to_clight_expr_typeof, norm_tierc_neg_zero_clight_typeof in *; eassumption | match goal with H3 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H3; constructor end] end].
  - apply stmt_ret_refines_Sseq; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sif; [rewrite !to_clight_expr_typeof, norm_tierc_neg_zero_clight_typeof; reflexivity | intros le m v; use_bwd norm_tierc_neg_zero_clight_sound | exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sloop; [exact IHs1 | exact IHs2].
  - apply stmt_ret_refines_Sswitch; [rewrite !to_clight_expr_typeof, norm_tierc_neg_zero_clight_typeof; reflexivity | intros le m v; use_bwd norm_tierc_neg_zero_clight_sound | stmt_switch_ind cases].
  - destruct oe as [re|]; [|apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _))]; apply stmt_ret_refines_Sreturn; intros le m v [v1 [He Hc]]; exists v1; split; [use_bwd norm_tierc_neg_zero_clight_sound; exact He | rewrite !to_clight_expr_typeof, norm_tierc_neg_zero_clight_typeof in *; exact Hc].
  - apply stmt_ret_refines_Slabel.
Qed.

(* === 7. Composed Tier C top-level soundness & negative/guardrail theorems === *)

Lemma norm_tierc_expr_cil_sound : forall ge eenv le m e v,
  Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v ->
  Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_tierc_expr_cil e)) v.
Proof. intros ge eenv le m e v H; unfold norm_tierc_expr_cil.
  apply norm_tierc_arr_add0_cil_sound; use_fwd norm_tierc_narrow_neg_cil_sound; use_fwd norm_tierc_vol_temp_cil_sound; exact H.
Qed.

Lemma norm_tierc_expr_clight_sound : forall ge eenv le m e v,
  Clight.eval_expr ge eenv le m (to_clight_expr (norm_tierc_expr_clight e)) v ->
  Clight.eval_expr ge eenv le m (to_clight_expr e) v.
Proof. intros ge eenv le m e v H; unfold norm_tierc_expr_clight in H.
  use_bwd norm_tierc_neg_zero_clight_sound; use_bwd norm_tierc_vol_temp_clight_sound;
  use_bwd norm_tierc_narrow_neg_clight_sound; apply norm_tierc_bool_cast_clight_sound; exact H.
Qed.

Theorem norm_tierc_stmt_expr_cil_sound : forall fe ge eenv ret_ty s le m tr le' m' out vres,
  ClightBigstep.exec_stmt fe ge eenv le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype ret_ty) vres m' ->
  exists out', ClightBigstep.exec_stmt fe ge eenv le m (cil_to_clight_stmt (norm_tierc_stmt_expr_cil ret_ty s)) tr le' m' out' /\
               ClightBigstep.outcome_result_value out' (to_ctype ret_ty) vres m'.
Proof. intros fe ge eenv ret_ty s le m tr le' m' out vres Hx Hres; unfold norm_tierc_stmt_expr_cil.
  destruct (stmt_ret_refines_to_result _ _ _ _ _ _ _ _ _ _ _ _ _ (norm_tierc_vol_temp_stmt_cil_sound fe ge eenv ret_ty s) Hx Hres) as [o1 [H1 Hr1]].
  destruct (stmt_ret_refines_to_result _ _ _ _ _ _ _ _ _ _ _ _ _ (norm_tierc_narrow_neg_stmt_cil_sound fe ge eenv ret_ty _) H1 Hr1) as [o2 [H2 Hr2]].
  destruct (stmt_ret_refines_to_result _ _ _ _ _ _ _ _ _ _ _ _ _ (norm_tierc_arr_add0_stmt_cil_sound fe ge eenv ret_ty _) H2 Hr2) as [o3 [H3 Hr3]].
  destruct (stmt_ret_refines_to_result _ _ _ _ _ _ _ _ _ _ _ _ _ (norm_tierc_bool_assign_cil_sound fe ge eenv ret_ty _) H3 Hr3) as [o4 [H4 Hr4]].
  apply (proj1 (norm_reassoc_cil_sound fe ge eenv _ le m tr le' m' o4)) in H4; exists o4; split; [exact H4 | exact Hr4].
Qed.

Theorem norm_tierc_stmt_expr_clight_sound : forall fe ge eenv ret_ty s le m tr le' m' out vres,
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (norm_tierc_stmt_expr_clight ret_ty s)) tr le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype ret_ty) vres m' ->
  exists le'' out'', ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le'' m' out'' /\
                     ClightBigstep.outcome_result_value out'' (to_ctype ret_ty) vres m'.
Proof. intros fe ge eenv ret_ty s le m tr le' m' out vres Hx Hres; unfold norm_tierc_stmt_expr_clight in Hx.
  apply (proj2 (norm_reassoc_clight_sound fe ge eenv _ le m tr le' m' out)) in Hx.
  apply norm_tierb_const_if_clight_sound in Hx; apply norm_tierc_postdec_clight_sound in Hx.
  destruct (norm_tierc_bool_cast_stmt_clight_sound fe ge eenv ret_ty _ le m tr le' m' out vres Hx Hres) as [l1 [o1 [H1 Hr1]]].
  destruct (stmt_ret_refines_to_result _ _ _ _ _ _ _ _ _ _ _ _ _ (norm_tierc_narrow_neg_stmt_clight_sound fe ge eenv ret_ty _) H1 Hr1) as [o2 [H2 Hr2]].
  destruct (stmt_ret_refines_to_result _ _ _ _ _ _ _ _ _ _ _ _ _ (norm_tierc_vol_temp_stmt_clight_sound fe ge eenv ret_ty _) H2 Hr2) as [o3 [H3 Hr3]].
  destruct (norm_tierc_vstore_inline_clight_sound fe ge eenv _ le m tr l1 m' o3 H3) as [l4 H4].
  destruct (stmt_ret_refines_to_result _ _ _ _ _ _ _ _ _ _ _ _ _ (norm_tierc_neg_zero_stmt_clight_sound fe ge eenv ret_ty s) H4 Hr3) as [o5 [H5 Hr5]].
  exists l4, o5; split; [exact H5 | exact Hr5].
Qed.

(* === 8. Negative & guardrail theorems (fail-closed soundness boundaries) === *)

(* Guardrail 1: Volatile memory lvalues (CEDeref, CEVar, KEVar, KEDeref) and
   pointer pointees *(vol T) are NEVER stripped of volatile; dropping volatile
   on memory lvalues is rejected by validate_expr with VolatileMismatch 1. *)
Theorem guardrail_vol_mem_lval_preserved :
  let vol_u32 := BTint BI32 BUnsigned true in let nv_u32 := BTint BI32 BUnsigned false in
  let ptr_vol_u32 := BTpointer vol_u32 false in
  let ce_var := CEVar 1 vol_u32 in let ce_deref := CEDeref (CEVar 2 ptr_vol_u32) vol_u32 in
  let ke_var := KEVar 1 vol_u32 in let ke_deref := KEDeref (KEVar 2 ptr_vol_u32) vol_u32 in
  let ke_var_drop := KEVar 1 nv_u32 in let ke_deref_drop := KEDeref (KEVar 2 ptr_vol_u32) nv_u32 in
  let ke_temp_ptr_vol := KETemp 10 (BTpointer vol_u32 true) in
  norm_tierc_expr_cil ce_var = ce_var /\ norm_tierc_expr_cil ce_deref = ce_deref /\
  norm_tierc_expr_clight ke_var = ke_var /\ norm_tierc_expr_clight ke_deref = ke_deref /\
  norm_tierc_expr_clight ke_temp_ptr_vol = KETemp 10 (BTpointer vol_u32 false) /\
  validate_expr nil (norm_tierc_expr_cil ce_var) (norm_tierc_expr_clight ke_var_drop) = VErr (VolatileMismatch 1) /\
  validate_expr nil (norm_tierc_expr_cil ce_deref) (norm_tierc_expr_clight ke_deref_drop) = VErr (VolatileMismatch 1).
Proof. repeat split; reflexivity. Qed.

(* Guardrail 2: CSVolatileLoad / CSVolatileStore / KSVolatileLoad / KSVolatileStore keep their volatile type. *)
Theorem guardrail_vload_vstore_ty_preserved :
  let vol_u32 := BTint BI32 BUnsigned true in let p_u32 := BTpointer vol_u32 false in
  let cs_vl := CSVolatileLoad 5 (CEVar 1 p_u32) vol_u32 in
  let cs_vs := CSVolatileStore (CEVar 1 p_u32) (CEConstInt 7 (BTint BI32 BUnsigned false)) vol_u32 in
  let ks_vl := KSVolatileLoad 5 (KEVar 1 p_u32) vol_u32 in
  let ks_vs := KSVolatileStore (KEVar 1 p_u32) (KEConstInt 7 (BTint BI32 BUnsigned false)) vol_u32 in
  norm_tierc_stmt_expr_cil BTvoid cs_vl = cs_vl /\ norm_tierc_stmt_expr_cil BTvoid cs_vs = cs_vs /\
  norm_tierc_stmt_expr_clight BTvoid ks_vl = ks_vl /\ norm_tierc_stmt_expr_clight BTvoid ks_vs = ks_vs.
Proof. repeat split; reflexivity. Qed.

(* Guardrail 3: Non-_Bool assignments do NOT strip `!= 0`. *)
Theorem guardrail_nonbool_assign_ne0_preserved :
  let s32 := BTint BI32 BSigned false in
  let cs := CSAssign (CLVar 1 s32) (CEBinop BNe (CEVar 2 s32) (CEConstInt 0 s32) s32) in
  let ks := KSAssign (KEVar 1 s32) (KEVar 2 s32) in
  norm_tierc_bool_assign_cil cs = cs /\ norm_tierc_stmt_expr_cil BTvoid cs = cs /\
  validate_stmt nil (norm_tierc_stmt_expr_cil BTvoid cs) (norm_tierc_stmt_expr_clight BTvoid ks) = VErr (TypeOrSignednessMismatch 8).
Proof. repeat split; reflexivity. Qed.

(* Guardrail 4: Signed vs unsigned narrow negation is never conflated. *)
Theorem guardrail_narrow_neg_signedness_distinct :
  let u16 := BTint BI16 BUnsigned false in let s16 := BTint BI16 BSigned false in let s32 := BTint BI32 BSigned false in
  let ke_u16 := KEUnop BNeg (KEVar 1 u16) u16 in
  let ce_s16 := CEUnop BNeg (CECast (CEVar 1 s16) s32) s32 in
  let ke_u16_s32 := KEUnop BNeg (KEVar 1 u16) s32 in
  norm_tierc_narrow_neg_clight ke_u16 = ke_u16 /\
  validate_expr nil (norm_tierc_expr_cil ce_s16) (norm_tierc_expr_clight ke_u16_s32) = VErr (TypeOrSignednessMismatch 1).
Proof. repeat split; reflexivity. Qed.

(* Guardrail 5: +0.0 vs -0.0 and 1-ULP float64/float32 differences are NEVER conflated. *)
Theorem guardrail_float_zero_and_1ulp_distinct :
  let f64 := BTfloat BF64 false in let f32 := BTfloat BF32 false in
  Floats.Float.of_bits (Int64.repr 0) <> Floats.Float.of_bits (Int64.repr f64_neg_zero_bits) /\
  Floats.Float32.of_bits (Int.repr 0) <> Floats.Float32.of_bits (Int.repr f32_neg_zero_bits) /\
  norm_tierc_neg_zero_clight (KEConstFloat64 0 f64) = KEConstFloat64 0 f64 /\
  norm_tierc_neg_zero_clight (KEUnop BNeg (KEConstFloat64 0 f64) f64) = KEConstFloat64 f64_neg_zero_bits f64 /\
  validate_expr nil (CEConstFloat64 0 f64) (norm_tierc_expr_clight (KEUnop BNeg (KEConstFloat64 0 f64) f64)) = VErr (FloatLiteralMismatch 2) /\
  validate_expr nil (CEConstFloat64 4841369599423283200 f64) (norm_tierc_expr_clight (KEConstFloat64 4841369599423283201 f64)) = VErr (FloatLiteralMismatch 2) /\
  validate_expr nil (CEConstFloat32 1065353216 f32) (norm_tierc_expr_clight (KEConstFloat32 1065353217 f32)) = VErr (FloatLiteralMismatch 1).
Proof.
  repeat split; try reflexivity;
    [ intro H; apply (f_equal Floats.Float.to_bits) in H; rewrite !Floats.Float.to_of_bits in H; apply (f_equal Int64.unsigned) in H; cbv in H; discriminate
    | intro H; apply (f_equal Floats.Float32.to_bits) in H; rewrite !Floats.Float32.to_of_bits in H; apply (f_equal Int.unsigned) in H; cbv in H; discriminate ].
Qed.
