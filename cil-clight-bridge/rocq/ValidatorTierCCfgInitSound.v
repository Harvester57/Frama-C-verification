(** * ValidatorTierCCfgInitSound: CompCert 3.18 soundness and fail-closed
      negative-witness theorems for CilClightTierCCfgInit:
      1. Array-to-pointer decay compatibility (`btype_compat_arr_decay`) &
         CIL `__retres` array-decay inlining (`norm_tierc_cil_arr_retres`),
      2. Single-use Clight `KSSet` forward-inlining across `KSSeq` & pure
         chained-assign prefix (`norm_tierc_clight_set_inline`),
      3. CIL `CSLabel` (`Clight.find_label` + `Clight.step1`) and exhaustive
         `CSSwitch` `__retres` inlining (`norm_tierc_cil_label_retres`,
         `norm_tierc_cil_switch_retres`),
      4. Break-free infinite-loop dead trailing statement elimination
         (`norm_tierc_dead_after_inf_loop_cil`,
          `norm_tierc_dead_after_inf_loop_clight`),
      5. FreeRTOS `configASSERT` dead total scalar `KSIf` elimination
         (`norm_tierc_dead_total_if_clight`), unconditionally sound
         deref-preserving guard alignment (`norm_tierc_dead_sc_guard_clight`,
         `norm_tierc_safe_const_if_cil`),
      6. Unreferenced static helper allowance
         (`validate_unreferenced_cil_only_static`,
          `validate_unreferenced_clight_only_static`),
      7. Composed Tier C CFG soundness theorems (`norm_tierc_cfg_cil_sound`,
         `norm_tierc_cfg_clight_uncond_sound`, `norm_tierc_cfg_clight_sound`).

    Directly imports upstream coq-compcert.3.18 with zero manual mirrors,
    zero Admitted, and zero custom axioms. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit
  CilClightNormalize CilClightStmtNorm CilClightTierBPolish2.
From CilClightBridge Require Export CilClightTierCCfgInit.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.
Ltac inv_eval H :=
  inv H;
  try match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end.

(* ========================================================================= *)
(* 1. Soundness for norm_tierc_clight_set_inline                             *)
(*    (Array-decay & dead-after-infinite-loop soundness are re-exported      *)
(*     above from CilClightTierCCfgInit.)                                    *)
(* ========================================================================= *)

Definition clight_te_sim fe ge e (s' s : clight_stmt) (P : ident -> Prop) : Prop :=
  forall le1 le2 m tr le1' m' out,
    ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt s') tr le1' m' out ->
    te_agree_on (fun id => sc_stmt_reads_id id s' = true \/ P id) le1 le2 ->
    exists le2', ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt s) tr le2' m' out /\ te_agree_on P le1' le2'.

Lemma clight_te_sim_id : forall fe ge e s P, clight_te_sim fe ge e s s P.
Proof.
  intros fe ge e s P le1 le2 m tr le1' m' out Hx Hag.
  destruct (exec_stmt_te_agree fe ge e s le1 le2 m tr le1' m' out Hx
              (fun id => sc_stmt_reads_id id s = true \/ P id) (fun id Hid => or_introl Hid) Hag) as [le2' [H2 Hag2]].
  exists le2'; split; [exact H2 | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp].
Qed.

Lemma clight_te_sim_seq : forall fe ge e s1 s1' s2 s2' P,
  clight_te_sim fe ge e s1' s1 (fun id => sc_stmt_reads_id id s2' = true \/ P id) ->
  clight_te_sim fe ge e s2' s2 P ->
  clight_te_sim fe ge e (KSSeq s1' s2') (KSSeq s1 s2) P.
Proof.
  intros fe ge e s1 s1' s2 s2' P H1 H2 le1 le2 m tr le1' m' out Hx Hag.
  assert (Hag1 : te_agree_on (fun id => sc_stmt_reads_id id s1' = true \/ (sc_stmt_reads_id id s2' = true \/ P id)) le1 le2)
    by (eapply te_agree_on_mono; [|exact Hag]; intros id [Ha|[Hb|Hp]];
        [left; simpl; rewrite Ha; reflexivity | left; simpl; rewrite Hb, orb_true_r; reflexivity | right; exact Hp]).
  simpl in Hx; inv Hx.
  - lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s1') _ _ _ ClightBigstep.Out_normal, Hb : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s2') _ _ _ _ |- _ =>
      destruct (H1 _ _ _ _ _ _ _ Ha Hag1) as [le2m [Hs1 Hagm]];
      destruct (H2 _ _ _ _ _ _ _ Hb Hagm) as [le2' [Hs2 Hag2]];
      exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2] end.
  - lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s1') _ _ _ _ |- _ =>
      destruct (H1 _ _ _ _ _ _ _ Ha Hag1) as [le2' [Hs1 Hagm]];
      exists le2'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | eapply te_agree_on_mono; [|exact Hagm]; intros id Hp; right; exact Hp] end.
Qed.

Lemma clight_te_sim_if : forall fe ge e c s1 s1' s2 s2' P,
  clight_te_sim fe ge e s1' s1 P -> clight_te_sim fe ge e s2' s2 P ->
  clight_te_sim fe ge e (KSIf c s1' s2') (KSIf c s1 s2) P.
Proof.
  intros fe ge e c s1 s1' s2 s2' P H1 H2 le1 le2 m tr le1' m' out Hx Hag; simpl in Hx; inv Hx.
  lazymatch goal with Hc : Clight.eval_expr _ _ _ _ _ ?v, Hbv : Cop.bool_val ?v _ _ = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    assert (Hc2 : Clight.eval_expr ge e le2 m (to_clight_expr c) v)
      by (eapply (proj1 (eval_expr_te_agree ge e m le1 le2)); [exact Hc | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
    destruct b;
    [destruct (H1 _ _ _ _ _ _ _ Hbr (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_l _ _ (orb_r _ _ Hr)) | or_intror Hp => or_intror Hp end) Hag)) as [le2' [Ha Haga]];
     exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption | exact Haga]
    |destruct (H2 _ _ _ _ _ _ _ Hbr (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_r _ _ Hr) | or_intror Hp => or_intror Hp end) Hag)) as [le2' [Hb Hagb]];
     exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption | exact Hagb]] end.
Qed.

Lemma clight_te_sim_loop : forall fe ge e s1 s1' s2 s2' P,
  clight_te_sim fe ge e s1' s1 (fun id => sc_stmt_reads_id id s1' = true \/ sc_stmt_reads_id id s2' = true \/ P id) ->
  clight_te_sim fe ge e s2' s2 (fun id => sc_stmt_reads_id id s1' = true \/ sc_stmt_reads_id id s2' = true \/ P id) ->
  clight_te_sim fe ge e (KSLoop s1' s2') (KSLoop s1 s2) P.
Proof.
  intros fe ge e s1 s1' s2 s2' P H1 H2 le1 le2 m tr le1' m' out Hx Hag.
  set (Ploop := fun id : ident => sc_stmt_reads_id id s1' = true \/ sc_stmt_reads_id id s2' = true \/ P id).
  assert (Hag0 : te_agree_on Ploop le1 le2)
    by (eapply te_agree_on_mono; [|exact Hag]; intros id [Ha|[Hb|Hp]]; [left; cbn [sc_stmt_reads_id]; rewrite Ha; reflexivity | left; cbn [sc_stmt_reads_id]; rewrite Hb, orb_true_r; reflexivity | right; exact Hp]).
  destruct (exec_Sloop_te_sim fe ge e Ploop (to_clight_stmt s1') (to_clight_stmt s1) (to_clight_stmt s2') (to_clight_stmt s2)
              (fun leA leB m0 t0 leA' m0' out0 Hs HagL => H1 _ _ _ _ _ _ _ Hs (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl Hr | or_intror Hp => Hp end) HagL))
              (fun leA leB m0 t0 leA' m0' out0 Hs HagL => H2 _ _ _ _ _ _ _ Hs (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_intror (or_introl Hr) | or_intror Hp => Hp end) HagL))
              le1 le2 m tr le1' m' out Hx Hag0) as [le2' [Hlp Hag2]].
  exists le2'; split; [exact Hlp | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; right; exact Hp].
Qed.

Lemma clight_te_sim_switch : forall fe ge e (f : clight_stmt -> clight_stmt) c cases P,
  let cs' := (fix go l := match l with nil => nil | (k, b) :: tl => (k, f b) :: go tl end) cases in
  clight_cases_all (fun b => clight_te_sim fe ge e (f b) b (fun id => sc_cases_reads_id id cs' = true \/ P id)) cases ->
  clight_te_sim fe ge e (KSSwitch c cs') (KSSwitch c cases) P.
Proof.
  intros fe ge e f c cases P cs' Hca le1 le2 m tr le1' m' out Hx Hag.
  set (Psw := fun id : ident => sc_cases_reads_id id cs' = true \/ P id).
  simpl in Hx; inv Hx; lazymatch goal with
  | Hc : Clight.eval_expr _ _ _ _ _ ?v, Hsa : Cop.sem_switch_arg ?v _ = Some ?n, Hsw0 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ?out0 |- _ =>
    assert (Hc2 : Clight.eval_expr ge e le2 m (to_clight_expr c) v)
      by (eapply (proj1 (eval_expr_te_agree ge e m le1 le2)); [exact Hc | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
    assert (HagP : te_agree_on Psw le1 le2)
      by (eapply te_agree_on_mono; [|exact Hag]; intros id [Hr|Hp]; [left; rewrite sc_stmt_reads_id_switch; rewrite Hr, orb_true_r; reflexivity | right; exact Hp]);
    assert (Hgen : forall l, clight_cases_all (fun b => clight_te_sim fe ge e (f b) b Psw) l ->
      (forall id, sc_cases_reads_id id ((fix go l0 := match l0 with nil => nil | (k, b) :: tl => (k, f b) :: go tl end) l) = true -> Psw id) ->
      ls_rel (fun b1 b2 => forall leA leB m0 tr0 leA' m0' out1, ClightBigstep.exec_stmt fe ge e leA m0 b1 tr0 leA' m0' out1 -> te_agree_on Psw leA leB -> exists leB', ClightBigstep.exec_stmt fe ge e leB m0 b2 tr0 leB' m0' out1 /\ te_agree_on Psw leA' leB')
        ((fix to_ls l0 := match l0 with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end) ((fix go l0 := match l0 with nil => nil | (k, b) :: tl => (k, f b) :: go tl end) l))
        ((fix to_ls l0 := match l0 with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end) l))
      by (clear; induction l as [|[k b] tl IHl]; intros Hall Hsub; simpl in *; [exact I | destruct Hall as [Hb Htl]; repeat split;
          [intros leA leB m0 tr0 leA' m0' out1 Hs HagA; apply (Hb leA leB m0 tr0 leA' m0' out1 Hs); eapply te_agree_on_mono; [|exact HagA]; intros id [Hr|Hp]; [apply Hsub; rewrite Hr; reflexivity | exact Hp]
          |apply IHl; [exact Htl | intros id Hid; apply Hsub; rewrite Hid, orb_true_r; reflexivity]]]);
    destruct (seq_of_ls_te_sim fe ge e Psw _ _ (select_switch_rel _ _ _ n (Hgen cases Hca (fun id Hid => or_introl Hid))) _ _ _ _ _ _ _ Hsw0 HagP) as [le2' [Hsw2 Hag2]];
    exists le2'; split; [econstructor; [exact Hc2 | exact Hsa | exact Hsw2] | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp] end.
Qed.

Lemma clight_cases_all_mono : forall (A B : clight_stmt -> Prop) l,
  (forall s, A s -> B s) -> clight_cases_all A l -> clight_cases_all B l.
Proof.
  intros A B l Hm; induction l as [|[k b] tl IH]; simpl; [exact (fun H => H) | intros [Ha Htl]; split; [apply Hm; exact Ha | apply IH; exact Htl]].
Qed.

Lemma sc_cases_reads_id_map_sub : forall (f : clight_stmt -> clight_stmt) cs id,
  (forall b, sc_stmt_reads_id id (f b) = true -> sc_stmt_reads_id id b = true) ->
  sc_cases_reads_id id ((fix go l := match l with nil => nil | (k, b) :: tl => (k, f b) :: go tl end) cs) = true ->
  sc_cases_reads_id id cs = true.
Proof.
  intros f cs id Hsub; induction cs as [|[k b] tl IH]; simpl; [discriminate|].
  intro H; apply orb_true_iff in H as [Hb|Htl]; [rewrite (Hsub b Hb); reflexivity | rewrite (IH Htl), orb_true_r; reflexivity].
Qed.

Lemma is_pure_inline_sub_not_lvalue : forall ge e le m sub loc ofs bf,
  is_pure_inline_sub_clight sub = true ->
  ~ Clight.eval_lvalue ge e le m (to_clight_expr sub) loc ofs bf.
Proof.
  intros ge e le m sub loc ofs bf Hp Hlv.
  destruct sub; simpl in Hp; try discriminate; inv Hlv.
Qed.

Lemma bool_val_nonptr_mem_indep : forall v t m1 m2,
  is_nonptr_scalar_nv t = true ->
  Cop.bool_val v (to_ctype t) m1 = Cop.bool_val v (to_ctype t) m2.
Proof.
  intros v t m1 m2 H; destruct t as [|[] [] []|[] []|[] []| | | | |]; simpl in H; try discriminate; reflexivity.
Qed.

Lemma sem_cast_mem_indep : forall v tsrc tdst m1 m2,
  (match tdst with BTint BIBool _ _ => is_nonptr_scalar_nv tsrc = true | _ => True end) ->
  Cop.sem_cast v (to_ctype tsrc) (to_ctype tdst) m1 =
  Cop.sem_cast v (to_ctype tsrc) (to_ctype tdst) m2.
Proof.
  intros v tsrc tdst m1 m2 H; unfold Cop.sem_cast.
  destruct (Cop.classify_cast (to_ctype tsrc) (to_ctype tdst)) eqn:E; try reflexivity;
    destruct tdst as [|[] ? ?| |[] ?| | | | |];
    destruct tsrc as [|[] [] ?|? ?|[] ?| | | | |];
    simpl in E, H; discriminate.
Qed.

Lemma sem_cast_nonbool_mem_indep : forall v t1 t2 m1 m2,
  (match t2 with Tint IBool _ _ => False | _ => True end) ->
  Cop.sem_cast v t1 t2 m1 = Cop.sem_cast v t1 t2 m2.
Proof.
  intros v t1 t2 m1 m2 H; unfold Cop.sem_cast.
  destruct (Cop.classify_cast t1 t2) eqn:E; try reflexivity;
    destruct t2 as [|[] ? ?| |[] ?| | | | |]; try contradiction;
    destruct t1 as [|[] ? ?| |[] ?| | | | |]; simpl in E; discriminate.
Qed.

Lemma sem_binarith_mem_indep : forall fi fl ff fs v1 t1 v2 t2 m1 m2,
  Cop.sem_binarith fi fl ff fs v1 t1 v2 t2 m1 =
  Cop.sem_binarith fi fl ff fs v1 t1 v2 t2 m2.
Proof.
  intros fi fl ff fs v1 t1 v2 t2 m1 m2; unfold Cop.sem_binarith.
  destruct (Cop.classify_binarith t1 t2); try reflexivity;
    erewrite (sem_cast_nonbool_mem_indep v1 t1 _ m1 m2),
             (sem_cast_nonbool_mem_indep v2 t2 _ m1 m2); try exact I; reflexivity.
Qed.

Lemma is_pure_inline_sub_mem_indep : forall ge e le m1 m2 sub rv,
  is_pure_inline_sub_clight sub = true ->
  Clight.eval_expr ge e le m1 (to_clight_expr sub) rv ->
  Clight.eval_expr ge e le m2 (to_clight_expr sub) rv.
Proof.
  intros ge e le m1 m2 sub; induction sub; intros rv Hp Hev; simpl in Hp; try discriminate;
    try (inv_eval Hev; constructor; assumption; fail).
  - destruct sub; try discriminate; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
      lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end;
      [eapply Clight.eval_Eaddrof; eapply Clight.eval_Evar_local; eassumption
      |eapply Clight.eval_Eaddrof; eapply Clight.eval_Evar_global; eassumption].
  - inv_eval Hev; repeat rewrite andb_true_iff in Hp; destruct Hp as [[_ Hpa] Hop].
    lazymatch goal with
    | Ha : Clight.eval_expr _ _ _ m1 _ ?v1, Hun : Cop.sem_unary_operation _ ?v1 _ m1 = Some _ |- _ =>
      eapply Clight.eval_Eunop; [apply IHsub; [exact Hpa | exact Ha] |];
      destruct op; simpl in *; try exact Hun;
      unfold Cop.sem_notbool in *; rewrite to_clight_expr_typeof in *;
      rewrite (bool_val_nonptr_mem_indep v1 _ m2 m1 Hop); exact Hun
    end.
  - inv_eval Hev; repeat rewrite andb_true_iff in Hp; destruct Hp as [[[_ Hp1] Hp2] Hop].
    lazymatch goal with
    | Ha : Clight.eval_expr _ _ _ m1 (to_clight_expr sub1) ?v1,
      Hb : Clight.eval_expr _ _ _ m1 (to_clight_expr sub2) ?v2,
      Hbin : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ m1 = Some _ |- _ =>
      eapply Clight.eval_Ebinop; [apply IHsub1; [exact Hp1 | exact Ha] | apply IHsub2; [exact Hp2 | exact Hb] |];
      rewrite !to_clight_expr_typeof in *;
      destruct op; simpl in *; try discriminate;
        try (unfold Cop.sem_add in *; destruct (Cop.classify_add _ _); try exact Hbin; rewrite sem_binarith_mem_indep with (m2 := m1); exact Hbin);
        try (unfold Cop.sem_sub in *; destruct (Cop.classify_sub _ _); try exact Hbin; rewrite sem_binarith_mem_indep with (m2 := m1); exact Hbin);
        try (unfold Cop.sem_mul, Cop.sem_and, Cop.sem_or, Cop.sem_xor in *; rewrite sem_binarith_mem_indep with (m2 := m1); exact Hbin);
        apply andb_true_iff in Hop as [Hna Hnb];
        unfold Cop.sem_cmp in *;
        destruct (clight_typeof sub1) as [|[] [] []| |[] []| | | | |]; simpl in Hna; try discriminate;
        destruct (clight_typeof sub2) as [|[] [] []| |[] []| | | | |]; simpl in Hnb; try discriminate;
        simpl in Hbin |- *; rewrite sem_binarith_mem_indep with (m2 := m1); exact Hbin
    end.
  - inv_eval Hev; repeat rewrite andb_true_iff in Hp; destruct Hp as [[_ Hpa] Hc].
    lazymatch goal with
    | Ha : Clight.eval_expr _ _ _ m1 _ ?v1, Hca : Cop.sem_cast ?v1 _ _ m1 = Some _ |- _ =>
      eapply Clight.eval_Ecast; [apply IHsub; [exact Hpa | exact Ha] |];
      rewrite to_clight_expr_typeof in *;
      rewrite sem_cast_mem_indep with (m2 := m1); [exact Hca|];
      destruct ty as [|[] ? ?| | | | | | |]; simpl in Hc; try exact I; exact Hc
    end.
Qed.

Lemma is_pure_inline_sub_det : forall ge e le m1 m2 sub rv1 rv2,
  is_pure_inline_sub_clight sub = true ->
  Clight.eval_expr ge e le m1 (to_clight_expr sub) rv1 ->
  Clight.eval_expr ge e le m2 (to_clight_expr sub) rv2 ->
  rv1 = rv2.
Proof.
  intros ge e le m1 m2 sub rv1 rv2 Hp H1 H2.
  pose proof (is_pure_inline_sub_mem_indep ge e le m2 m1 sub rv2 Hp H2) as H2'; clear H2 m2; revert rv1 rv2 H1 H2'.
  induction sub; intros rv1 rv2 H1 H2; simpl in Hp; try discriminate; try (inv_eval H1; inv_eval H2; congruence; fail).
  - destruct sub; try discriminate; inv H1; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
      inv H2; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
      repeat match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end; congruence.
  - inv_eval H1; inv_eval H2; repeat rewrite andb_true_iff in Hp; destruct Hp as [[_ Hpa] _];
      match goal with Ha : Clight.eval_expr _ _ _ _ (to_clight_expr sub) _, Hb : Clight.eval_expr _ _ _ _ (to_clight_expr sub) _ |- _ => pose proof (IHsub Hpa _ _ Ha Hb) as ->; congruence end.
  - inv_eval H1; inv_eval H2; repeat rewrite andb_true_iff in Hp; destruct Hp as [[[_ Hp1] Hp2] _];
      match goal with Ha1 : Clight.eval_expr _ _ _ _ (to_clight_expr sub1) _, Ha2 : Clight.eval_expr _ _ _ _ (to_clight_expr sub1) _, Hb1 : Clight.eval_expr _ _ _ _ (to_clight_expr sub2) _, Hb2 : Clight.eval_expr _ _ _ _ (to_clight_expr sub2) _ |- _ =>
        pose proof (IHsub1 Hp1 _ _ Ha1 Ha2) as ->; pose proof (IHsub2 Hp2 _ _ Hb1 Hb2) as ->; congruence end.
  - inv_eval H1; inv_eval H2; repeat rewrite andb_true_iff in Hp; destruct Hp as [[_ Hpa] _];
      match goal with Ha : Clight.eval_expr _ _ _ _ (to_clight_expr sub) _, Hb : Clight.eval_expr _ _ _ _ (to_clight_expr sub) _ |- _ => pose proof (IHsub Hpa _ _ Ha Hb) as ->; congruence end.
Qed.

Lemma eval_expr_set_unused_kid : forall ge eenv le m kid v_sub e rv,
  count_ktemp_expr kid e = 0%nat ->
  Clight.eval_expr ge eenv le m (to_clight_expr e) rv ->
  Clight.eval_expr ge eenv (Maps.PTree.set (pos_of_z kid) v_sub le) m (to_clight_expr e) rv.
Proof.
  intros ge eenv le m kid v_sub e rv Hc Hev; eapply (proj1 (eval_expr_te_agree ge eenv m le _));
    [exact Hev | reflexivity | intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; pose proof (proj1 (count_ktemp_expr_zero_reads kid e) Hc); congruence]].
Qed.

Lemma eval_lvalue_set_unused_kid : forall ge eenv le m kid v_sub e loc ofs bf,
  count_ktemp_expr kid e = 0%nat ->
  Clight.eval_lvalue ge eenv le m (to_clight_expr e) loc ofs bf ->
  Clight.eval_lvalue ge eenv (Maps.PTree.set (pos_of_z kid) v_sub le) m (to_clight_expr e) loc ofs bf.
Proof.
  intros ge eenv le m kid v_sub e loc ofs bf Hc Hlv; eapply (proj2 (eval_expr_te_agree ge eenv m le _));
    [exact Hlv | reflexivity | intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; pose proof (proj1 (count_ktemp_expr_zero_reads kid e) Hc); congruence]].
Qed.

Lemma eval_exprlist_set_unused_kid : forall ge eenv le m kid v_sub es tys vs,
  count_ktemp_expr_list kid es = 0%nat ->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr es) tys vs ->
  Clight.eval_exprlist ge eenv (Maps.PTree.set (pos_of_z kid) v_sub le) m (map to_clight_expr es) tys vs.
Proof.
  intros ge eenv le m kid v_sub es tys vs Hc Hel; eapply eval_exprlist_te_agree;
    [exact Hel | intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; pose proof (proj1 (count_ktemp_expr_list_zero_reads kid es) Hc); congruence]].
Qed.

Lemma eval_expr_subst_ktemp_extract : forall ge eenv le m kid sub e,
  is_pure_inline_sub_clight sub = true ->
  count_ktemp_expr kid e = 1%nat ->
  ktemp_all_typed kid (clight_typeof sub) e = true ->
  (forall rv,
     Clight.eval_expr ge eenv le m (to_clight_expr (subst_ktemp_expr kid sub e)) rv ->
     exists v_sub,
       Clight.eval_expr ge eenv le m (to_clight_expr sub) v_sub /\
       Clight.eval_expr ge eenv (Maps.PTree.set (pos_of_z kid) v_sub le) m (to_clight_expr e) rv) /\
  (forall loc ofs bf,
     Clight.eval_lvalue ge eenv le m (to_clight_expr (subst_ktemp_expr kid sub e)) loc ofs bf ->
     exists v_sub,
       Clight.eval_expr ge eenv le m (to_clight_expr sub) v_sub /\
       Clight.eval_lvalue ge eenv (Maps.PTree.set (pos_of_z kid) v_sub le) m (to_clight_expr e) loc ofs bf).
Proof.
  intros ge eenv le m kid sub; induction e; simpl; intros Hp Hcnt Hty; try discriminate.
  - destruct (Pos.eqb (pos_of_z tid) (pos_of_z kid)) eqn:Eid; [|discriminate].
    rewrite Hty; simpl; apply Pos.eqb_eq in Eid; apply btype_eqb_eq in Hty; subst ty.
    split.
    + intros rv Hev; exists rv; split; [exact Hev | constructor; rewrite Eid, Maps.PTree.gss; reflexivity].
    + intros loc ofs bf Hlv; exfalso; eapply is_pure_inline_sub_not_lvalue; eassumption.
  - destruct (IHe Hp Hcnt Hty) as [IHr _]; split.
    + intros rv Hev; inv Hev; lazymatch goal with
      | Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hdr : Clight.deref_loc _ _ _ _ _ _ |- _ =>
        inv Hlv; lazymatch goal with Ha : Clight.eval_expr _ _ _ _ _ _ |- _ =>
          destruct (IHr _ Ha) as [v_sub [Hsub Ha']];
          exists v_sub; split; [exact Hsub | eapply Clight.eval_Elvalue; [constructor; exact Ha' | exact Hdr]] end end.
    + intros loc ofs bf Hlv; inv Hlv; lazymatch goal with Ha : Clight.eval_expr _ _ _ _ _ _ |- _ =>
        destruct (IHr _ Ha) as [v_sub [Hsub Ha']];
        exists v_sub; split; [exact Hsub | constructor; exact Ha'] end.
  - destruct (IHe Hp Hcnt Hty) as [_ IHl]; split; [|intros loc ofs bf Hlv; inv Hlv].
    intros rv Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
      lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      destruct (IHl _ _ _ Hlv) as [v_sub [Hsub Ha']];
      exists v_sub; split; [exact Hsub | constructor; exact Ha'] end.
  - destruct (IHe Hp Hcnt Hty) as [IHr _]; split; [|intros loc ofs bf Hlv; inv Hlv].
    intros rv Hev; inv_eval Hev; lazymatch goal with
    | Ha : Clight.eval_expr _ _ _ _ _ _, Hun : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ =>
      destruct (IHr _ Ha) as [v_sub [Hsub Ha']];
      rewrite to_clight_expr_typeof, subst_ktemp_expr_typeof in Hun;
      exists v_sub; split; [exact Hsub | eapply Clight.eval_Eunop; [exact Ha' | rewrite to_clight_expr_typeof; exact Hun]] end.
  - apply andb_true_iff in Hty as [Hty1 Hty2]; split; [|intros loc ofs bf Hlv; inv Hlv].
    intros rv Hev; inv_eval Hev; lazymatch goal with
    | Ha : Clight.eval_expr _ _ _ _ (to_clight_expr (subst_ktemp_expr kid sub e1)) ?v1,
      Hb : Clight.eval_expr _ _ _ _ (to_clight_expr (subst_ktemp_expr kid sub e2)) ?v2,
      Hbin : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some _ |- _ =>
      rewrite !to_clight_expr_typeof, !subst_ktemp_expr_typeof in Hbin;
      destruct (Nat.eq_dec (count_ktemp_expr kid e1) 1) as [Hc1 | Hnc1];
      [ assert (Hc2 : count_ktemp_expr kid e2 = 0%nat) by lia; rewrite (count_ktemp_expr_zero_subst kid sub e2 Hc2) in Hb;
        destruct (proj1 (IHe1 Hp Hc1 Hty1) _ Ha) as [v_sub [Hsub Ha']];
        exists v_sub; split; [exact Hsub | eapply Clight.eval_Ebinop; [exact Ha' | exact (eval_expr_set_unused_kid _ _ _ _ _ v_sub _ _ Hc2 Hb) | rewrite !to_clight_expr_typeof; exact Hbin]]
      | assert (Hc1 : count_ktemp_expr kid e1 = 0%nat) by lia; assert (Hc2 : count_ktemp_expr kid e2 = 1%nat) by lia;
        rewrite (count_ktemp_expr_zero_subst kid sub e1 Hc1) in Ha;
        destruct (proj1 (IHe2 Hp Hc2 Hty2) _ Hb) as [v_sub [Hsub Hb']];
        exists v_sub; split; [exact Hsub | eapply Clight.eval_Ebinop; [exact (eval_expr_set_unused_kid _ _ _ _ _ v_sub _ _ Hc1 Ha) | exact Hb' | rewrite !to_clight_expr_typeof; exact Hbin]] ] end.
  - destruct (IHe Hp Hcnt Hty) as [IHr _]; split; [|intros loc ofs bf Hlv; inv Hlv].
    intros rv Hev; inv_eval Hev; lazymatch goal with
    | Ha : Clight.eval_expr _ _ _ _ _ _, Hca : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
      destruct (IHr _ Ha) as [v_sub [Hsub Ha']];
      rewrite to_clight_expr_typeof, subst_ktemp_expr_typeof in Hca;
      exists v_sub; split; [exact Hsub | eapply Clight.eval_Ecast; [exact Ha' | rewrite to_clight_expr_typeof; exact Hca]] end.
  - destruct (IHe Hp Hcnt Hty) as [IHr _]; split.
    + intros rv Hev; inv Hev; lazymatch goal with
      | Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hdr : Clight.deref_loc _ _ _ _ _ _ |- _ =>
        inv Hlv; lazymatch goal with
        | Ha : Clight.eval_expr _ _ _ _ _ _, Htye : Clight.typeof _ = _ |- _ =>
          rewrite to_clight_expr_typeof, subst_ktemp_expr_typeof in Htye;
          destruct (IHr _ Ha) as [v_sub [Hsub Ha']];
          exists v_sub; split; [exact Hsub | eapply Clight.eval_Elvalue; [|exact Hdr];
            (eapply Clight.eval_Efield_struct; [exact Ha' | rewrite to_clight_expr_typeof; exact Htye | eassumption | eassumption]) ||
            (eapply Clight.eval_Efield_union; [exact Ha' | rewrite to_clight_expr_typeof; exact Htye | eassumption | eassumption])] end end.
    + intros loc ofs bf Hlv; inv Hlv; lazymatch goal with
      | Ha : Clight.eval_expr _ _ _ _ _ _, Htye : Clight.typeof _ = _ |- _ =>
        rewrite to_clight_expr_typeof, subst_ktemp_expr_typeof in Htye;
        destruct (IHr _ Ha) as [v_sub [Hsub Ha']];
        exists v_sub; split; [exact Hsub |
          (eapply Clight.eval_Efield_struct; [exact Ha' | rewrite to_clight_expr_typeof; exact Htye | eassumption | eassumption]) ||
          (eapply Clight.eval_Efield_union; [exact Ha' | rewrite to_clight_expr_typeof; exact Htye | eassumption | eassumption])] end.
Qed.

Lemma eval_exprlist_subst_ktemp_extract : forall ge eenv le m kid sub es tys vs,
  is_pure_inline_sub_clight sub = true ->
  count_ktemp_expr_list kid es = 1%nat ->
  ktemp_all_typed_list kid (clight_typeof sub) es = true ->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr (map (subst_ktemp_expr kid sub) es)) tys vs ->
  exists v_sub,
    Clight.eval_expr ge eenv le m (to_clight_expr sub) v_sub /\
    Clight.eval_exprlist ge eenv (Maps.PTree.set (pos_of_z kid) v_sub le) m (map to_clight_expr es) tys vs.
Proof.
  intros ge eenv le m kid sub; induction es as [|e tl IH]; simpl; intros tys vs Hp Hcnt Hty Hel; [discriminate|].
  apply andb_true_iff in Hty as [Htye Htytl]; inv Hel.
  lazymatch goal with
  | He0 : Clight.eval_expr _ _ _ _ (to_clight_expr (subst_ktemp_expr kid sub e)) ?v1,
    Hca : Cop.sem_cast ?v1 _ _ _ = Some _,
    Htl0 : Clight.eval_exprlist _ _ _ _ _ ?tyargs ?vargs |- _ =>
    rewrite to_clight_expr_typeof, subst_ktemp_expr_typeof in Hca;
    destruct (Nat.eq_dec (count_ktemp_expr kid e) 1) as [Hc1 | Hnc1];
    [ assert (Hctl : count_ktemp_expr_list kid tl = 0%nat) by lia; rewrite (count_ktemp_expr_list_zero_subst kid sub tl Hctl) in Htl0;
      destruct (proj1 (eval_expr_subst_ktemp_extract ge eenv le m kid sub e Hp Hc1 Htye) _ He0) as [v_sub [Hsub He]];
      exists v_sub; split; [exact Hsub | econstructor; [exact He | rewrite to_clight_expr_typeof; exact Hca | exact (eval_exprlist_set_unused_kid _ _ _ _ _ v_sub _ _ _ Hctl Htl0)]]
    | assert (Hc1 : count_ktemp_expr kid e = 0%nat) by lia; assert (Hctl : count_ktemp_expr_list kid tl = 1%nat) by lia;
      rewrite (count_ktemp_expr_zero_subst kid sub e Hc1) in He0;
      destruct (IH _ _ Hp Hctl Htytl Htl0) as [v_sub [Hsub Htl]];
      exists v_sub; split; [exact Hsub | econstructor; [exact (eval_expr_set_unused_kid _ _ _ _ _ v_sub _ _ Hc1 He0) | rewrite to_clight_expr_typeof; exact Hca | exact Htl]] ] end.
Qed.

Lemma can_inline_ktemp_into_stmt_sound : forall fe ge e kid sub s1 le m tr le' m' out,
  can_inline_ktemp_into_stmt kid sub s1 = true ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (subst_ktemp_stmt kid sub s1)) tr le' m' out ->
  exists le_orig',
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq (KSSet kid sub) s1)) tr le_orig' m' out /\
    te_agree_on (fun id => id <> pos_of_z kid) le' le_orig'.
Proof.
  intros fe ge e kid sub s1 le m tr le' m' out Hcan Hx.
  unfold can_inline_ktemp_into_stmt in Hcan.
  repeat rewrite andb_true_iff in Hcan; destruct Hcan as [[[[[Hpos Hp] Hnrsub] Hnw_kid] Hnw_sub] Hs1].
  destruct s1; try discriminate.
  - repeat rewrite andb_true_iff in Hs1; destruct Hs1 as [[[Hcnt Htyl] Htyr] _].
    apply Nat.eqb_eq in Hcnt; simpl in Hx; inv Hx.
    lazymatch goal with
    | Hlv0 : Clight.eval_lvalue _ _ ?le0 _ (to_clight_expr (subst_ktemp_expr kid sub lhs)) ?loc ?ofs ?bf,
      Hrv0 : Clight.eval_expr _ _ ?le0 _ (to_clight_expr (subst_ktemp_expr kid sub rhs)) ?v2,
      Hca : Cop.sem_cast ?v2 _ _ _ = Some _,
      Has : Clight.assign_loc _ _ _ ?loc ?ofs ?bf _ _ |- _ =>
      rewrite to_clight_expr_typeof, subst_ktemp_expr_typeof in Hca;
      rewrite to_clight_expr_typeof, subst_ktemp_expr_typeof in Hca;
      rewrite to_clight_expr_typeof, subst_ktemp_expr_typeof in Has;
      destruct (Nat.eq_dec (count_ktemp_expr kid lhs) 1) as [Hcl | Hncl];
      [ assert (Hcr : count_ktemp_expr kid rhs = 0%nat) by lia; rewrite (count_ktemp_expr_zero_subst kid sub rhs Hcr) in Hrv0;
        destruct (proj2 (eval_expr_subst_ktemp_extract ge e le0 m kid sub lhs Hp Hcl Htyl) _ _ _ Hlv0) as [v_sub [Hsub Hlv]];
        exists (Maps.PTree.set (pos_of_z kid) v_sub le0); split;
        [simpl; rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hsub | eapply ClightBigstep.exec_Sassign; [exact Hlv | exact (eval_expr_set_unused_kid _ _ _ _ _ v_sub _ _ Hcr Hrv0) | rewrite !to_clight_expr_typeof; exact Hca | rewrite to_clight_expr_typeof; exact Has]]
        |intros id Hid; rewrite Maps.PTree.gso by exact Hid; reflexivity]
      | assert (Hcl : count_ktemp_expr kid lhs = 0%nat) by lia; assert (Hcr : count_ktemp_expr kid rhs = 1%nat) by lia;
        rewrite (count_ktemp_expr_zero_subst kid sub lhs Hcl) in Hlv0;
        destruct (proj1 (eval_expr_subst_ktemp_extract ge e le0 m kid sub rhs Hp Hcr Htyr) _ Hrv0) as [v_sub [Hsub Hrv]];
        exists (Maps.PTree.set (pos_of_z kid) v_sub le0); split;
        [simpl; rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hsub | eapply ClightBigstep.exec_Sassign; [exact (eval_lvalue_set_unused_kid _ _ _ _ _ v_sub _ _ _ _ Hcl Hlv0) | exact Hrv | rewrite !to_clight_expr_typeof; exact Hca | rewrite to_clight_expr_typeof; exact Has]]
        |intros id Hid; rewrite Maps.PTree.gso by exact Hid; reflexivity] ] end.
  - apply andb_true_iff in Hs1 as [Hcnt Htyr]; apply Nat.eqb_eq in Hcnt; simpl in Hx; inv Hx.
    lazymatch goal with Hrv0 : Clight.eval_expr _ _ _ ?m0 _ ?v |- _ =>
      destruct (proj1 (eval_expr_subst_ktemp_extract ge e le m0 kid sub rhs Hp Hcnt Htyr) _ Hrv0) as [v_sub [Hsub Hrv]];
      exists (Maps.PTree.set (pos_of_z tid) v (Maps.PTree.set (pos_of_z kid) v_sub le)); split;
      [simpl; rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hsub | eapply ClightBigstep.exec_Sset; exact Hrv]
      |apply te_agree_on_set_same; intros id Hid; rewrite Maps.PTree.gso by exact Hid; reflexivity] end.
  - repeat rewrite andb_true_iff in Hs1; destruct Hs1 as [[Hcnt Htyf] Htya]; apply Nat.eqb_eq in Hcnt.
    simpl in Hx; inv Hx; lazymatch goal with
    | Hcf0 : Cop.classify_fun _ = _,
      Hfn0 : Clight.eval_expr _ _ _ _ (to_clight_expr (subst_ktemp_expr kid sub fn_expr)) ?vf,
      Hargs0 : Clight.eval_exprlist _ _ _ _ _ ?tyargs ?vargs,
      Hff : Genv.find_funct _ ?vf = Some ?fd,
      Htf : Clight.type_of_fundef ?fd = _,
      Hec : ClightBigstep.eval_funcall _ _ _ ?fd ?vargs _ _ ?vres |- _ =>
      rewrite to_clight_expr_typeof, subst_ktemp_expr_typeof in Hcf0;
      destruct (Nat.eq_dec (count_ktemp_expr kid fn_expr) 1) as [Hcf | Hncf];
      [ assert (Hca : count_ktemp_expr_list kid args = 0%nat) by lia; rewrite (count_ktemp_expr_list_zero_subst kid sub args Hca) in Hargs0;
        destruct (proj1 (eval_expr_subst_ktemp_extract ge e le m kid sub fn_expr Hp Hcf Htyf) _ Hfn0) as [v_sub [Hsub Hfn]];
        exists (Clight.set_opttemp (option_map pos_of_z ret) vres (Maps.PTree.set (pos_of_z kid) v_sub le)); split;
        [simpl; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hsub | eapply ClightBigstep.exec_Scall; [rewrite to_clight_expr_typeof; exact Hcf0 | exact Hfn | exact (eval_exprlist_set_unused_kid _ _ _ _ _ v_sub _ _ _ Hca Hargs0) | exact Hff | exact Htf | exact Hec]]
        |destruct ret; simpl; [apply te_agree_on_set_same|]; intros id Hid; rewrite Maps.PTree.gso by exact Hid; reflexivity]
      | assert (Hcf : count_ktemp_expr kid fn_expr = 0%nat) by lia; assert (Hca : count_ktemp_expr_list kid args = 1%nat) by lia;
        rewrite (count_ktemp_expr_zero_subst kid sub fn_expr Hcf) in Hfn0;
        destruct (eval_exprlist_subst_ktemp_extract ge e le m kid sub args tyargs vargs Hp Hca Htya Hargs0) as [v_sub [Hsub Hargs]];
        exists (Clight.set_opttemp (option_map pos_of_z ret) vres (Maps.PTree.set (pos_of_z kid) v_sub le)); split;
        [simpl; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hsub | eapply ClightBigstep.exec_Scall; [rewrite to_clight_expr_typeof; exact Hcf0 | exact (eval_expr_set_unused_kid _ _ _ _ _ v_sub _ _ Hcf Hfn0) | exact Hargs | exact Hff | exact Htf | exact Hec]]
        |destruct ret; simpl; [apply te_agree_on_set_same|]; intros id Hid; rewrite Maps.PTree.gso by exact Hid; reflexivity] ] end.
  - apply andb_true_iff in Hs1 as [Hcnt Htya]; apply Nat.eqb_eq in Hcnt; simpl in Hx; inv Hx.
    lazymatch goal with Hel : Clight.eval_exprlist _ _ _ _ _ _ _, Hext : Events.external_call _ _ _ _ _ ?vres _ |- _ =>
      inv Hel; lazymatch goal with
      | Ha0 : Clight.eval_expr _ _ _ _ _ _, Hca : Cop.sem_cast _ _ _ _ = Some _, Hnil : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ =>
        inv Hnil; rewrite to_clight_expr_typeof, subst_ktemp_expr_typeof in Hca;
        destruct (proj1 (eval_expr_subst_ktemp_extract ge e le m kid sub addr Hp Hcnt Htya) _ Ha0) as [v_sub [Hsub Ha]];
        exists (Clight.set_opttemp (Some (pos_of_z ret)) vres (Maps.PTree.set (pos_of_z kid) v_sub le)); split;
        [cbn [to_clight_stmt]; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1;
          [eapply ClightBigstep.exec_Sset; exact Hsub | eapply ClightBigstep.exec_Sbuiltin; [econstructor; [exact Ha | rewrite to_clight_expr_typeof; exact Hca | constructor] | exact Hext]]
        |simpl; apply te_agree_on_set_same; intros id Hid; rewrite Maps.PTree.gso by exact Hid; reflexivity] end end.
  - repeat rewrite andb_true_iff in Hs1; destruct Hs1 as [[Hcnt Htya] Htyr]; apply Nat.eqb_eq in Hcnt; simpl in Hx; inv Hx.
    lazymatch goal with Hel0 : Clight.eval_exprlist _ _ ?le0 _ _ _ _, Hext : Events.external_call _ _ _ _ _ ?vres _ |- _ =>
      assert (Hcnt_l : count_ktemp_expr_list kid [addr; rhs] = 1%nat) by (simpl; lia);
      assert (Hty_l : ktemp_all_typed_list kid (clight_typeof sub) [addr; rhs] = true) by (simpl; rewrite Htya, Htyr; reflexivity);
      destruct (eval_exprlist_subst_ktemp_extract ge e le0 m kid sub [addr; rhs] _ _ Hp Hcnt_l Hty_l Hel0) as [v_sub [Hsub Hel]];
      exists (Maps.PTree.set (pos_of_z kid) v_sub le0); split;
      [simpl; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1;
        [eapply ClightBigstep.exec_Sset; exact Hsub | change (Maps.PTree.set (pos_of_z kid) v_sub le0) with (Clight.set_opttemp None vres (Maps.PTree.set (pos_of_z kid) v_sub le0)); eapply ClightBigstep.exec_Sbuiltin; [exact Hel | exact Hext]]
      |intros id Hid; rewrite Maps.PTree.gso by exact Hid; reflexivity] end.
  - repeat rewrite andb_true_iff in Hs1; destruct Hs1 as [[[Hcnt Htyc] Hnt] Hnf].
    apply Nat.eqb_eq in Hcnt; apply negb_true_iff in Hnt; apply negb_true_iff in Hnf.
    simpl in Hx; inv Hx; lazymatch goal with
    | Hc0 : Clight.eval_expr _ _ _ _ _ ?vc, Hbv : Cop.bool_val ?vc _ _ = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      rewrite to_clight_expr_typeof, subst_ktemp_expr_typeof in Hbv;
      destruct (proj1 (eval_expr_subst_ktemp_extract ge e le m kid sub cond Hp Hcnt Htyc) _ Hc0) as [v_sub [Hsub Hc]];
      destruct b;
      [ destruct (exec_stmt_te_agree fe ge e s1_1 le (Maps.PTree.set (pos_of_z kid) v_sub le) m tr le' m' out Hbr
                    (fun id => id <> pos_of_z kid)
                    (fun id Hid Heq => match eq_ind id (fun x => sc_stmt_reads_id x s1_1 = true) Hid (pos_of_z kid) Heq with Hq => eq_ind true (fun b0 => if b0 then True else False) I false (eq_trans (eq_sym Hq) Hnt) end)
                    (fun id Hid => eq_sym (Maps.PTree.gso _ _ Hid))) as [le2' [Hb2 Hag2]];
        exists le2'; split; [simpl; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hsub | eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hc | rewrite to_clight_expr_typeof; exact Hbv | exact Hb2]] | exact Hag2]
      | destruct (exec_stmt_te_agree fe ge e s1_2 le (Maps.PTree.set (pos_of_z kid) v_sub le) m tr le' m' out Hbr
                    (fun id => id <> pos_of_z kid)
                    (fun id Hid Heq => match eq_ind id (fun x => sc_stmt_reads_id x s1_2 = true) Hid (pos_of_z kid) Heq with Hq => eq_ind true (fun b0 => if b0 then True else False) I false (eq_trans (eq_sym Hq) Hnf) end)
                    (fun id Hid => eq_sym (Maps.PTree.gso _ _ Hid))) as [le2' [Hb2 Hag2]];
        exists le2'; split; [simpl; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hsub | eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hc | rewrite to_clight_expr_typeof; exact Hbv | exact Hb2]] | exact Hag2] ] end.
  - repeat rewrite andb_true_iff in Hs1; destruct Hs1 as [[Hcnt Htyc] Hncs].
    apply Nat.eqb_eq in Hcnt; apply negb_true_iff in Hncs; simpl in Hx; inv Hx.
    lazymatch goal with
    | Hc0 : Clight.eval_expr _ _ _ _ _ ?vc, Hsa : Cop.sem_switch_arg ?vc _ = Some ?n, Hsw0 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ?out0 |- _ =>
      rewrite to_clight_expr_typeof, subst_ktemp_expr_typeof in Hsa;
      destruct (proj1 (eval_expr_subst_ktemp_extract ge e le m kid sub cond Hp Hcnt Htyc) _ Hc0) as [v_sub [Hsub Hc]];
      assert (Hsim : exists le2',
        ClightBigstep.exec_stmt fe ge e (Maps.PTree.set (pos_of_z kid) v_sub le) m
          (Clight.seq_of_labeled_statement (Clight.select_switch n ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end) cases)))
          tr le2' m' out0 /\ te_agree_on (fun id => id <> pos_of_z kid) le' le2')
        by (eapply seq_of_ls_te_sim; [apply select_switch_rel | exact Hsw0 | intros id Hid; symmetry; apply Maps.PTree.gso; exact Hid];
            clear - Hncs; induction cases as [|[k b] tl IH]; simpl in *; [exact I|];
            apply orb_false_iff in Hncs as [Hb Htl]; repeat split; [|apply IH; exact Htl];
            intros le1 le2 m0 tr0 le1' m0' out1 Hx1 Hag1; eapply exec_stmt_te_agree; [exact Hx1 | intros id Hid Heq; subst; congruence | exact Hag1]);
      destruct Hsim as [le2' [Hsw2 Hag2]];
      exists le2'; split; [simpl; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hsub | eapply ClightBigstep.exec_Sswitch; [exact Hc | rewrite to_clight_expr_typeof; exact Hsa | exact Hsw2]] | exact Hag2] end.
  - destruct e0 as [re|]; [|discriminate].
    apply andb_true_iff in Hs1 as [Hcnt Htye]; apply Nat.eqb_eq in Hcnt; simpl in Hx; inv Hx.
    lazymatch goal with Hre0 : Clight.eval_expr _ _ ?le0 ?m0 _ _ |- _ =>
      destruct (proj1 (eval_expr_subst_ktemp_extract ge e le0 m0 kid sub re Hp Hcnt Htye) _ Hre0) as [v_sub [Hsub Hre]];
      exists (Maps.PTree.set (pos_of_z kid) v_sub le0); split;
      [simpl; rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
        [eapply ClightBigstep.exec_Sset; exact Hsub | rewrite !to_clight_expr_typeof, subst_ktemp_expr_typeof; rewrite <- to_clight_expr_typeof; eapply ClightBigstep.exec_Sreturn_some; exact Hre]
      |intros id Hid; rewrite Maps.PTree.gso by exact Hid; reflexivity] end.
Qed.

Lemma inline_ktemp_assign_prefix_sound : forall fe ge e kid sub rest collapsed le m tr le' m' out,
  inline_ktemp_assign_prefix kid sub rest = Some collapsed ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt collapsed) tr le' m' out ->
  exists le_orig',
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq (KSSet kid sub) rest)) tr le_orig' m' out /\
    te_agree_on (fun id => id <> pos_of_z kid) le' le_orig'.
Proof.
  intros fe ge e kid sub rest; induction rest as [|lv rhs| | | | |r1 _ r2 IHr2|c t _ f _| | | | | | | |];
    intros collapsed le m tr le' m' out Hpr Hx; simpl in Hpr; try discriminate.
  - destruct (can_inline_ktemp_into_stmt kid sub (KSAssign lv rhs)) eqn:Hcan; [|discriminate]; inv Hpr; eapply can_inline_ktemp_into_stmt_sound; eassumption.
  - destruct r1 as [|lv rhs| | | | | |c t f| | | | | | | |]; try discriminate.
    + destruct (can_inline_ktemp_into_stmt kid sub (KSAssign lv rhs)) eqn:Hcan; [|discriminate].
      assert (Hp : is_pure_inline_sub_clight sub = true)
        by (unfold can_inline_ktemp_into_stmt in Hcan; repeat rewrite andb_true_iff in Hcan; tauto).
      assert (Hhead : forall r2x,
        ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq (subst_ktemp_stmt kid sub (KSAssign lv rhs)) r2x)) tr le' m' out ->
        (forall m1 t2 v1, Clight.eval_expr ge e le m (to_clight_expr sub) v1 ->
           ClightBigstep.exec_stmt fe ge e le m1 (to_clight_stmt r2x) t2 le' m' out ->
           exists le_orig', ClightBigstep.exec_stmt fe ge e (Maps.PTree.set (pos_of_z kid) v1 le) m1 (to_clight_stmt r2) t2 le_orig' m' out /\
                            te_agree_on (fun id => id <> pos_of_z kid) le' le_orig') ->
        exists le_orig', ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq (KSSet kid sub) (KSSeq (KSAssign lv rhs) r2))) tr le_orig' m' out /\
                         te_agree_on (fun id => id <> pos_of_z kid) le' le_orig').
      { intros r2x H0 Htail; unfold subst_ktemp_stmt in H0; simpl in H0; inv H0;
          [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
        lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) ?t1 ?le1 ?m1 ClightBigstep.Out_normal, Hb : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (to_clight_stmt r2x) ?t2 _ _ _ |- _ =>
          assert (le1 = le) by (inv Ha; reflexivity); subst le1;
          destruct (can_inline_ktemp_into_stmt_sound fe ge e kid sub (KSAssign lv rhs) le m t1 le m1 ClightBigstep.Out_normal Hcan Ha) as [le_a [Hseq_a _]]; clear Ha;
          simpl in Hseq_a; inv Hseq_a; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end];
          lazymatch goal with Hset1 : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sset _ _) _ _ _ _, Has1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Hset1; inv Has1 end;
          lazymatch goal with Hsub1 : Clight.eval_expr _ _ le _ (to_clight_expr sub) ?v1, Hb0 : ClightBigstep.exec_stmt _ _ _ le ?m2 (to_clight_stmt r2x) ?t2 _ _ _ |- _ =>
            destruct (Htail m2 t2 v1 Hsub1 Hb0) as [le_orig' [Hr2 Hag2]]; exists le_orig'; split; [|exact Hag2];
            simpl; repeat rewrite E0_left; rewrite <- (E0_left t2); eapply ClightBigstep.exec_Sseq_1;
            [eapply ClightBigstep.exec_Sset; exact Hsub1
            |rewrite <- (E0_left t2); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sassign; eassumption | exact Hr2]] end end. }
      destruct (inline_ktemp_assign_prefix kid sub r2) as [r2'|] eqn:Hsub.
      * inv Hpr; eapply Hhead; [exact Hx | intros m1 t2 v1 Hsub1 Hb].
        destruct (IHr2 r2' le m1 t2 le' m' out eq_refl Hb) as [le_orig' [Hseq_r2 Hag2]]; simpl in Hseq_r2; inv Hseq_r2; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
        lazymatch goal with Hset2 : ClightBigstep.exec_stmt _ _ _ le m1 (Clight.Sset _ _) _ _ _ _, Hr2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt r2) _ _ _ _ |- _ => inv Hset2 end; lazymatch goal with Hsub2 : Clight.eval_expr _ _ le ?m2 (to_clight_expr sub) ?v2, Hr2 : ClightBigstep.exec_stmt _ _ _ _ ?m2 (to_clight_stmt r2) _ _ _ _ |- _ =>
          assert (v1 = v2) by (eapply is_pure_inline_sub_det; [exact Hp | exact Hsub1 | exact Hsub2]); subst v2; exists le_orig'; split; [rewrite E0_left; exact Hr2 | exact Hag2] end.
      * destruct (negb (sc_stmt_reads_id (pos_of_z kid) r2)) eqn:Hnr; [|discriminate]; inv Hpr; apply negb_true_iff in Hnr; eapply Hhead; [exact Hx | intros m1 t2 v1 _ Hb]; eapply exec_stmt_te_agree; [exact Hb | intros id Hid Heq; subst; congruence | intros id Hid; symmetry; apply Maps.PTree.gso; exact Hid].
    + destruct (can_inline_ktemp_into_stmt kid sub (KSIf c t f) && negb (sc_stmt_reads_id (pos_of_z kid) r2)) eqn:Hg; [|discriminate]; apply andb_true_iff in Hg as [Hcan Hnr]; apply negb_true_iff in Hnr; inv Hpr; cbn [to_clight_stmt] in Hx; inv Hx.
      * lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) ?t0 ?le0 ?m1 ClightBigstep.Out_normal, H2 : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1 (to_clight_stmt r2) ?t3 _ _ _ |- _ =>
          destruct (can_inline_ktemp_into_stmt_sound fe ge e kid sub (KSIf c t f) le m t0 le0 m1 ClightBigstep.Out_normal Hcan H1) as [le_m [Hseq1 Hag1]]; simpl in Hseq1; inv Hseq1; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end];
          lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Ht1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
            destruct (exec_stmt_te_agree fe ge e r2 le0 le_m m1 t3 le' m' out H2 (fun id => id <> pos_of_z kid) (fun id Hid Heq => match eq_ind id (fun x => sc_stmt_reads_id x r2 = true) Hid (pos_of_z kid) Heq with Hq => eq_ind true (fun b => if b then True else False) I false (eq_trans (eq_sym Hq) Hnr) end) Hag1) as [le_orig' [Ht2 Hag2]];
            exists le_orig'; split; [simpl; rewrite Eapp_assoc; eapply ClightBigstep.exec_Sseq_1; [exact Hset | eapply ClightBigstep.exec_Sseq_1; [exact Ht1 | exact Ht2]] | exact Hag2] end end.
      * lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _, Hno : out <> ClightBigstep.Out_normal |- _ =>
          destruct (can_inline_ktemp_into_stmt_sound fe ge e kid sub (KSIf c t f) le m tr le' m' out Hcan H1) as [le_orig' [Hseq1 Hag1]]; simpl in Hseq1; inv Hseq1; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end];
          lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Ht1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
            exists le_orig'; split; [simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hset | eapply ClightBigstep.exec_Sseq_2; [exact Ht1 | exact Hno]] | exact Hag1] end end.
  - destruct (can_inline_ktemp_into_stmt kid sub (KSIf c t f)) eqn:Hcan; [|discriminate]; inv Hpr; eapply can_inline_ktemp_into_stmt_sound; eassumption.
Qed.

Lemma norm_tierc_clight_set_inline_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierc_clight_set_inline_aux after s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros after P Hna;
    cbn [norm_tierc_clight_set_inline_aux]; try apply clight_te_sim_id.
  - assert (Hseq_gen :
      let b' := norm_tierc_clight_set_inline_aux after s2 in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      clight_te_sim fe ge e (KSSeq (norm_tierc_clight_set_inline_aux la s1) b') (KSSeq s1 s2) P)
      by (intros b' la; apply clight_te_sim_seq; [apply IHs1; intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha]; [congruence | exact (Hna id Ha Hp)] | apply IHs2; exact Hna]).
    destruct s1 as [| |kid sub| | | | | | | | | | | | |]; try exact Hseq_gen.
    intros le1 le2 m tr le1' m' out Hx Hag.
    assert (Hcol_ok : forall col,
      ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt col) tr le1' m' out ->
      te_agree_on (fun id => sc_stmt_reads_id id col = true \/ P id) le1 le2 ->
      (forall le2a, ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt col) tr le2a m' out ->
         exists le2b, ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSSeq (KSSet kid sub) (norm_tierc_clight_set_inline_aux after s2))) tr le2b m' out /\ te_agree_on P le2a le2b) ->
      exists le2', ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSSeq (KSSet kid sub) s2)) tr le2' m' out /\ te_agree_on P le1' le2').
    { intros col Hc HagC Hlift.
      destruct (clight_te_sim_id fe ge e col P _ _ _ _ _ _ _ Hc HagC) as [le2a [Hc2 HagA]].
      destruct (Hlift le2a Hc2) as [le2b [Hseq HagB]].
      simpl in Hseq; inv Hseq; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hr : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (norm_tierc_clight_set_inline_aux after s2)) _ _ _ _ |- _ =>
        inv Hset; lazymatch goal with Hev : Clight.eval_expr _ _ _ ?m0 _ ?v |- _ =>
          destruct (IHs2 after P Hna _ _ m0 _ le2b m' out Hr (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]];
          exists le2'; split; [cbn [to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hev | exact Hs2]
                              |eapply te_agree_on_trans; [exact HagA | eapply te_agree_on_trans; eassumption]] end end. }
    cbv zeta in Hx, Hag; destruct (negb (after (pos_of_z kid))) eqn:Hna_kid;
      [|eapply Hcol_ok; [exact Hx | exact Hag | intros le2a Hc2; exists le2a; split; [exact Hc2 | apply te_agree_on_refl]]].
    apply negb_true_iff in Hna_kid; assert (HnotP : ~ P (pos_of_z kid)) by (exact (Hna _ Hna_kid)).
    destruct (inline_ktemp_assign_prefix kid sub (norm_tierc_clight_set_inline_aux after s2)) as [col|] eqn:Hpr.
    + eapply Hcol_ok; [exact Hx | exact Hag | intros le2a Hc2].
      destruct (inline_ktemp_assign_prefix_sound fe ge e kid sub _ col le2 m tr le2a m' out Hpr Hc2) as [le2b [Hseq HagB]].
      exists le2b; split; [exact Hseq | eapply te_agree_on_mono; [|exact HagB]; intros id Hp Heq; subst; contradiction].
    + destruct (norm_tierc_clight_set_inline_aux after s2) as [| | | | | |t1 t2| | | | | | | | |] eqn:Er;
        try (match type of Er with _ = ?t0 => destruct (can_inline_ktemp_into_stmt kid sub t0) eqn:Hcan;
             [eapply Hcol_ok; [exact Hx | exact Hag | intros le2a Hc2];
              destruct (can_inline_ktemp_into_stmt_sound fe ge e kid sub t0 le2 m tr le2a m' out Hcan Hc2) as [le2b [Hseq HagB]];
              exists le2b; split; [exact Hseq | eapply te_agree_on_mono; [|exact HagB]; intros id Hp Heq; subst; contradiction]
             |eapply Hcol_ok; [exact Hx | exact Hag | intros le2a Hc2; exists le2a; split; [exact Hc2 | apply te_agree_on_refl]]] end).
      destruct (can_inline_ktemp_into_stmt kid sub t1 && negb (sc_stmt_reads_id (pos_of_z kid) t2)) eqn:Hg;
        [|eapply Hcol_ok; [exact Hx | exact Hag | intros le2a Hc2; exists le2a; split; [exact Hc2 | apply te_agree_on_refl]]].
      apply andb_true_iff in Hg as [Hcan Hnr]; apply negb_true_iff in Hnr.
      eapply Hcol_ok; [exact Hx | exact Hag | intros le2a Hc2; simpl in Hc2; inv Hc2].
      * lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (subst_ktemp_stmt kid sub t1)) ?t0 ?le0 ?m1 ClightBigstep.Out_normal, H2 : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1 (to_clight_stmt t2) ?t3 _ _ _ |- _ =>
          destruct (can_inline_ktemp_into_stmt_sound fe ge e kid sub t1 le2 m t0 le0 m1 ClightBigstep.Out_normal Hcan H1) as [le_m [Hseq1 Hag1]];
          simpl in Hseq1; inv Hseq1; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end];
          lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Ht1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt t1) _ _ _ _ |- _ =>
            destruct (exec_stmt_te_agree fe ge e t2 le0 le_m m1 t3 le2a m' out H2 (fun id => id <> pos_of_z kid) (fun id Hid Heq => match eq_ind id (fun x => sc_stmt_reads_id x t2 = true) Hid (pos_of_z kid) Heq with Hq => eq_ind true (fun b => if b then True else False) I false (eq_trans (eq_sym Hq) Hnr) end) Hag1) as [le2b [Ht2 Hag2]];
            exists le2b; split; [simpl; rewrite Eapp_assoc; eapply ClightBigstep.exec_Sseq_1; [exact Hset | eapply ClightBigstep.exec_Sseq_1; [exact Ht1 | exact Ht2]]
                                |eapply te_agree_on_mono; [|exact Hag2]; intros id Hp Heq; subst; contradiction] end end.
      * lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (subst_ktemp_stmt kid sub t1)) _ _ _ _, Hno : out <> ClightBigstep.Out_normal |- _ =>
          destruct (can_inline_ktemp_into_stmt_sound fe ge e kid sub t1 le2 m tr le2a m' out Hcan H1) as [le2b [Hseq1 Hag1]];
          simpl in Hseq1; inv Hseq1; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end];
          lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Ht1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt t1) _ _ _ _ |- _ =>
            exists le2b; split; [simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hset | eapply ClightBigstep.exec_Sseq_2; [exact Ht1 | exact Hno]]
                                |eapply te_agree_on_mono; [|exact Hag1]; intros id Hp Heq; subst; contradiction] end end.
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2]; exact Hna.
  - set (la := fun id : ident => sc_stmt_reads_id id s1 || sc_stmt_reads_id id s2 || after id);
    assert (Hna_la : forall id, la id = false -> ~ (sc_stmt_reads_id id (norm_tierc_clight_set_inline_aux la s1) = true \/ sc_stmt_reads_id id (norm_tierc_clight_set_inline_aux la s2) = true \/ P id))
      by (intros id Hf [H1|[H2|Hp]]; unfold la in Hf; apply orb_false_iff in Hf as [H12 Ha]; apply orb_false_iff in H12 as [Hs1 Hs2];
          [pose proof (norm_tierc_clight_set_inline_aux_reads_sub s1 la id H1); congruence | pose proof (norm_tierc_clight_set_inline_aux_reads_sub s2 la id H2); congruence | exact (Hna id Ha Hp)]);
    apply clight_te_sim_loop; [apply IHs1 | apply IHs2]; exact Hna_la.
  - set (la := fun id : ident => sc_cases_reads_id id cases || after id);
    assert (Hna_la : forall id, la id = false -> ~ (sc_cases_reads_id id ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_clight_set_inline_aux la b) :: go tl end) cases) = true \/ P id))
      by (intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hcs Ha];
          [pose proof (sc_cases_reads_id_map_sub _ cases id (fun b => norm_tierc_clight_set_inline_aux_reads_sub b la id) Hr); congruence | exact (Hna id Ha Hp)]);
    eapply clight_te_sim_switch; match goal with Hca : clight_cases_all _ cases |- _ => eapply clight_cases_all_mono; [|exact Hca]; intros b Hb; apply Hb; exact Hna_la end.
  - intros le1 le2 m tr le1' m' out Hx; inv Hx.
Qed.

Lemma norm_tierc_clight_set_inline_fuel_sound : forall fuel fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc_clight_set_inline_fuel fuel s)) tr le' m' out ->
  exists le_orig', ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig' m' out.
Proof.
  induction fuel as [|n IH]; intros fe ge e s le m tr le' m' out Hx; simpl in Hx; [exists le'; exact Hx|].
  destruct (IH fe ge e _ le m tr le' m' out Hx) as [le1 H1].
  destruct (norm_tierc_clight_set_inline_aux_sound fe ge e s (fun _ => false) (fun _ => False) (fun _ _ H => H) le le m tr le1 m' out H1 (te_agree_on_refl _ _)) as [le2 [H2 _]]; exists le2; exact H2.
Qed.

Lemma norm_tierc_clight_set_inline_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc_clight_set_inline s)) tr le' m' out ->
  exists le_orig', ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig' m' out.
Proof.
  intros; eapply norm_tierc_clight_set_inline_fuel_sound; eassumption.
Qed.

(* ========================================================================= *)
(* 2. Soundness for CSLabel / CSSwitch __retres inlining                     *)
(* ========================================================================= *)

Lemma norm_tierc_cil_label_retres_find_label_step : forall lbl l r e ty,
  r > 0 -> btype_compat_arr_decay ty (cil_typeof e) = true -> btype_volatile ty = false ->
  (lbl <> pos_of_z l -> forall k,
     Clight.find_label lbl (cil_to_clight_stmt (CSSeq (CSLabel l (CSSetTemp r e)) (CSReturn (Some (CETemp r ty))))) k = None /\
     Clight.find_label lbl (cil_to_clight_stmt (CSLabel l (CSReturn (Some e)))) k = None) /\
  (lbl = pos_of_z l -> forall k,
     let kret := Clight.Kseq (Clight.Sreturn (Some (Clight.Etempvar (pos_of_z r) (to_ctype ty)))) k in
     Clight.find_label lbl (cil_to_clight_stmt (CSSeq (CSLabel l (CSSetTemp r e)) (CSReturn (Some (CETemp r ty))))) k =
       Some (Clight.Sset (pos_of_z r) (cil_to_clight_expr e), kret) /\
     Clight.find_label lbl (cil_to_clight_stmt (CSLabel l (CSReturn (Some e)))) k =
       Some (Clight.Sreturn (Some (cil_to_clight_expr e)), k) /\
     forall ge f eenv le m m' v vres,
       Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v ->
       Cop.sem_cast v (to_ctype ty) (Clight.fn_return f) m = Some vres ->
       Mem.free_list m (Clight.blocks_of_env ge eenv) = Some m' ->
       Clight.step1 ge (Clight.State f (Clight.Sset (pos_of_z r) (cil_to_clight_expr e)) kret eenv le m) E0
                       (Clight.State f Clight.Sskip kret eenv (Maps.PTree.set (pos_of_z r) v le) m) /\
       Clight.step1 ge (Clight.State f Clight.Sskip kret eenv (Maps.PTree.set (pos_of_z r) v le) m) E0
                       (Clight.State f (Clight.Sreturn (Some (Clight.Etempvar (pos_of_z r) (to_ctype ty)))) k eenv (Maps.PTree.set (pos_of_z r) v le) m) /\
       Clight.step1 ge (Clight.State f (Clight.Sreturn (Some (Clight.Etempvar (pos_of_z r) (to_ctype ty)))) k eenv (Maps.PTree.set (pos_of_z r) v le) m) E0
                       (Clight.Returnstate vres (Clight.call_cont k) m') /\
       Clight.step1 ge (Clight.State f (Clight.Sreturn (Some (cil_to_clight_expr e))) k eenv le m) E0
                       (Clight.Returnstate vres (Clight.call_cont k) m')).
Proof.
  intros lbl l r e ty Hr Hdec Hnv; split; intro Hlbl; intro k.
  - simpl; destruct (AST.ident_eq lbl (pos_of_z l)); [contradiction | split; reflexivity].
  - simpl; destruct (AST.ident_eq lbl (pos_of_z l)); [|contradiction].
    split; [reflexivity | split; [reflexivity | intros ge f eenv le m m' v vres Hev Hca Hfr; repeat split]].
    + eapply Clight.step_set; exact Hev.
    + apply Clight.step_skip_seq.
    + eapply Clight.step_return_1; [constructor; rewrite Maps.PTree.gss; reflexivity | exact Hca | exact Hfr].
    + eapply Clight.step_return_1;
        [exact Hev | rewrite cil_to_clight_expr_typeof, <- (btype_compat_arr_decay_sem_cast _ _ _ _ _ Hdec); exact Hca | exact Hfr].
Qed.

Lemma norm_tierc_cil_label_retres_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc_cil_label_retres s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc_cil_label_retres] in *; try exact Hx.
  - assert (Hgen : ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSSeq s1 s2)) tr le' m' out ->
      ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSSeq (norm_tierc_cil_label_retres s1) (norm_tierc_cil_label_retres s2))) tr le' m' out)
      by (intro H0; simpl in H0; inv H0; [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption | eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]]).
    destruct s1 as [| | | | | | | | | | | | | | | |l s1a]; try (apply Hgen; exact Hx).
    simpl in Hx; inv Hx; lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Slabel _ _) _ _ _ _ |- _ => inv H end.
  - simpl in Hx; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx; inv Hx; econstructor; [eassumption | eassumption|].
    eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.

Lemma rewrite_switch_arm_retres_sound : forall fe ge e r ty b b' le m tr le' m' out,
  rewrite_switch_arm_retres r ty b = Some b' ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt b) tr le' m' out ->
  out <> ClightBigstep.Out_normal /\
  (out = ClightBigstep.Out_break ->
   exists v t_e le2',
     Maps.PTree.get (pos_of_z r) le' = Some v /\
     arr_ptr_ty_compat (to_ctype ty) (to_ctype t_e) /\
     ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt b') tr le2' m'
       (ClightBigstep.Out_return (Some (v, to_ctype t_e)))) /\
  (out <> ClightBigstep.Out_break ->
   ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt b') tr le' m' out).
Proof.
  intros fe ge e r ty b; induction b; intros b' le m tr le' m' out Hrw Hx;
    simpl in Hrw; try discriminate.
  - (* CSSeq *)
    assert (Hgen : forall a0 c0,
      (forall c0' l m0 t l' m0' o, rewrite_switch_arm_retres r ty c0 = Some c0' ->
         ClightBigstep.exec_stmt fe ge e l m0 (cil_to_clight_stmt c0) t l' m0' o ->
         o <> ClightBigstep.Out_normal /\
         (o = ClightBigstep.Out_break -> exists v t_e le2', Maps.PTree.get (pos_of_z r) l' = Some v /\ arr_ptr_ty_compat (to_ctype ty) (to_ctype t_e) /\ ClightBigstep.exec_stmt fe ge e l m0 (cil_to_clight_stmt c0') t le2' m0' (ClightBigstep.Out_return (Some (v, to_ctype t_e)))) /\
         (o <> ClightBigstep.Out_break -> ClightBigstep.exec_stmt fe ge e l m0 (cil_to_clight_stmt c0') t l' m0' o)) ->
      negb (cil_stmt_has_break a0) = true ->
      (match rewrite_switch_arm_retres r ty c0 with Some c0' => Some (CSSeq a0 c0') | None => None end) = Some b' ->
      ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSSeq a0 c0)) tr le' m' out ->
      out <> ClightBigstep.Out_normal /\
      (out = ClightBigstep.Out_break -> exists v t_e le2', Maps.PTree.get (pos_of_z r) le' = Some v /\ arr_ptr_ty_compat (to_ctype ty) (to_ctype t_e) /\ ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt b') tr le2' m' (ClightBigstep.Out_return (Some (v, to_ctype t_e)))) /\
      (out <> ClightBigstep.Out_break -> ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt b') tr le' m' out)).
    { intros a0 c0 IHc0 Hnb Hrwb Hx0; apply negb_true_iff in Hnb.
      destruct (rewrite_switch_arm_retres r ty c0) as [c0'|] eqn:Er2; [|discriminate]; inv Hrwb.
      simpl in Hx0; inv Hx0.
      - lazymatch goal with
        | Ha : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt a0) _ _ _ ClightBigstep.Out_normal,
          Hb : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt c0) _ _ _ _ |- _ =>
          destruct (IHc0 c0' _ _ _ _ _ _ eq_refl Hb) as [Hnn [Hbr Hnbr]];
          repeat split; [exact Hnn| |];
          [intro Hq; destruct (Hbr Hq) as [v [t_e [le2' [Hg [Hac Hx2]]]]]; exists v, t_e, le2'; repeat split; try assumption; eapply ClightBigstep.exec_Sseq_1; eassumption
          |intro Hq; eapply ClightBigstep.exec_Sseq_1; [exact Ha | apply Hnbr; exact Hq]] end.
      - lazymatch goal with
        | Ha : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt a0) _ _ _ _, Hno : out <> ClightBigstep.Out_normal |- _ =>
          pose proof (cil_stmt_no_break_sound _ _ _ _ _ _ _ _ _ _ Hnb Ha) as Hnbr;
          repeat split; [exact Hno | intro Hq; contradiction | intros _; eapply ClightBigstep.exec_Sseq_2; eassumption] end. }
    destruct b1 as [| |r1 e1| | | | | | | | | | | | | |];
      try (destruct (negb (cil_stmt_has_break _)) eqn:Hnb; [|discriminate]; exact (Hgen _ _ IHb2 Hnb Hrw Hx)).
    destruct b2; try (destruct (negb (cil_stmt_has_break (CSSetTemp r1 e1))) eqn:Hnb; [|discriminate]; exact (Hgen _ _ IHb2 Hnb Hrw Hx)).
    destruct (Z.eqb r1 r && btype_compat_arr_decay ty (cil_typeof e1) && negb (btype_volatile ty)) eqn:Hg; [|discriminate].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[Hr Hdec] _]; apply Z.eqb_eq in Hr; subst r1; inv Hrw.
    simpl in Hx; inv Hx; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with
    | Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _,
      Hbr : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sbreak _ _ _ _ |- _ =>
      inv Hset; inv Hbr; lazymatch goal with Hev : Clight.eval_expr _ _ _ _ _ ?v |- _ =>
        repeat split; try discriminate; [|intro Hq; exfalso; apply Hq; reflexivity];
        intros _; exists v, (cil_typeof e1), le; repeat split;
        [rewrite Maps.PTree.gss; reflexivity
        |apply btype_compat_arr_decay_compat; exact Hdec
        |rewrite E0_left, <- cil_to_clight_expr_typeof; eapply ClightBigstep.exec_Sreturn_some; exact Hev] end end.
  - (* CSIf *)
    destruct (rewrite_switch_arm_retres r ty b1) as [t'|] eqn:Et; [|discriminate].
    destruct (rewrite_switch_arm_retres r ty b2) as [f'|] eqn:Ef; [|discriminate]; inv Hrw.
    simpl in Hx; inv Hx; lazymatch goal with
    | Hc : Clight.eval_expr _ _ _ _ _ ?v, Hbv : Cop.bool_val ?v _ _ = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct b;
      [ destruct (IHb1 t' _ _ _ _ _ _ eq_refl Hbr) as [Hnn [Hbr0 Hnbr]]; repeat split; [exact Hnn| |];
        [intro Hq; destruct (Hbr0 Hq) as [v0 [t_e [le2' [Hg [Hac Hx1]]]]]; exists v0, t_e, le2'; repeat split; try assumption; eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption
        |intro Hq; eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hc | exact Hbv | apply Hnbr; exact Hq]]
      | destruct (IHb2 f' _ _ _ _ _ _ eq_refl Hbr) as [Hnn [Hbr0 Hnbr]]; repeat split; [exact Hnn| |];
        [intro Hq; destruct (Hbr0 Hq) as [v0 [t_e [le2' [Hg [Hac Hx2]]]]]; exists v0, t_e, le2'; repeat split; try assumption; eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption
        |intro Hq; eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hc | exact Hbv | apply Hnbr; exact Hq]] ] end.
  - (* CSReturn *)
    inv Hrw; destruct e0; simpl in Hx; inv Hx; repeat split; try discriminate; intros _;
      (eapply ClightBigstep.exec_Sreturn_some; eassumption) || apply ClightBigstep.exec_Sreturn_none.
Qed.

Lemma select_switch_has_default_nonempty : forall n cs,
  cil_cases_has_default cs = true ->
  exists k b tl,
    Clight.select_switch n (cil_to_clight_ls cs) = Clight.LScons k (cil_to_clight_stmt b) tl /\
    In (k, b) cs.
Proof.
  intros n cs Hdef; unfold Clight.select_switch.
  assert (Hsc : forall l sl,
    Clight.select_switch_case n (cil_to_clight_ls l) = Some sl ->
    exists k b tl, sl = Clight.LScons k (cil_to_clight_stmt b) tl /\ In (k, b) l).
  { induction l as [|[k b] tl IH]; simpl; intros sl H; [discriminate|].
    destruct k as [z|].
    - destruct (zeq z n) as [->|Hne]; [inv H; exists (Some n), b, (cil_to_clight_ls tl); split; [reflexivity | left; reflexivity]|].
      destruct (IH sl H) as [k0 [b0 [tl0 [Heq Hin]]]]; exists k0, b0, tl0; split; [exact Heq | right; exact Hin].
    - destruct (IH sl H) as [k0 [b0 [tl0 [Heq Hin]]]]; exists k0, b0, tl0; split; [exact Heq | right; exact Hin]. }
  assert (Hsd : forall l,
    cil_cases_has_default l = true ->
    exists k b tl, Clight.select_switch_default (cil_to_clight_ls l) = Clight.LScons k (cil_to_clight_stmt b) tl /\ In (k, b) l).
  { induction l as [|[k b] tl IH]; simpl; intro H; [discriminate|].
    destruct k as [z|].
    - destruct (IH H) as [k0 [b0 [tl0 [Heq Hin]]]]; exists k0, b0, tl0; split; [exact Heq | right; exact Hin].
    - exists None, b, (cil_to_clight_ls tl); split; [reflexivity | left; reflexivity]. }
  destruct (Clight.select_switch_case n (cil_to_clight_ls cs)) as [sl|] eqn:Esc;
    [apply Hsc; exact Esc | apply Hsd; exact Hdef].
Qed.

Lemma cil_to_clight_ls_eq : forall cs,
  (fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) cs =
  cil_to_clight_ls cs.
Proof. induction cs as [|[k b] tl IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma rewrite_switch_cases_retres_rel : forall r ty cs cs',
  rewrite_switch_cases_retres r ty cs = Some cs' ->
  ls_rel (fun s1 s2 => exists b1 b2, s1 = cil_to_clight_stmt b1 /\ s2 = cil_to_clight_stmt b2 /\
            rewrite_switch_arm_retres r ty b1 = Some b2)
         (cil_to_clight_ls cs) (cil_to_clight_ls cs').
Proof.
  intros r ty; induction cs as [|[k b] tl IH]; simpl; intros cs' H; [inv H; exact I|].
  destruct (rewrite_switch_arm_retres r ty b) as [b'|] eqn:Eb; [|discriminate].
  destruct (rewrite_switch_cases_retres r ty tl) as [tl'|] eqn:Etl; [|discriminate]; inv H.
  simpl; repeat split; [exists b, b'; repeat split; exact Eb | apply IH; reflexivity].
Qed.

Lemma norm_tierc_cil_switch_retres_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc_cil_switch_retres s)) tr le'' m' out'' /\
    arr_sim_post le' le'' out out''.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc_cil_switch_retres] in *;
    try (exists le', out; split; [exact Hx | apply arr_sim_post_refl]).
  - assert (Hsw_push : forall cond cs' cs'' r ty le0 m0 tr0 le0' m0' out0,
      cil_cases_has_default cs' = true ->
      rewrite_switch_cases_retres r ty cs' = Some cs'' ->
      ClightBigstep.exec_stmt fe ge e le0 m0
        (cil_to_clight_stmt (CSSeq (CSSwitch cond cs') (CSReturn (Some (CETemp r ty))))) tr0 le0' m0' out0 ->
      exists le'' out'', ClightBigstep.exec_stmt fe ge e le0 m0 (cil_to_clight_stmt (CSSwitch cond cs'')) tr0 le'' m0' out'' /\ arr_sim_post le0' le'' out0 out'').
    { intros cond cs' cs'' r ty le0 m0 tr0 le0' m0' out0 Hdef Hrw Hseq.
      simpl in Hseq; rewrite cil_to_clight_ls_eq in Hseq.
      pose proof (rewrite_switch_cases_retres_rel r ty cs' cs'' Hrw) as Hrel.
      assert (Hsel_ex : forall n l1 m1 t1 l1' m1' o1,
        ClightBigstep.exec_stmt fe ge e l1 m1 (Clight.seq_of_labeled_statement (Clight.select_switch n (cil_to_clight_ls cs'))) t1 l1' m1' o1 ->
        exists b1_ b2_ k2 tl2',
          Clight.select_switch n (cil_to_clight_ls cs'') = Clight.LScons k2 (cil_to_clight_stmt b2_) tl2' /\
          rewrite_switch_arm_retres r ty b1_ = Some b2_ /\
          ClightBigstep.exec_stmt fe ge e l1 m1 (cil_to_clight_stmt b1_) t1 l1' m1' o1 /\
          o1 <> ClightBigstep.Out_normal).
      { intros n l1 m1 t1 l1' m1' o1 Hsl.
        destruct (select_switch_has_default_nonempty n cs' Hdef) as [k [b1 [tl1 [Hsel _]]]].
        pose proof (select_switch_rel _ _ _ n Hrel) as Hrel_n; rewrite Hsel in Hrel_n.
        destruct (Clight.select_switch n (cil_to_clight_ls cs'')) as [|k2 s2' tl2'] eqn:Hsel2; [contradiction|].
        destruct Hrel_n as [<- [[b1_ [b2_ [Hb1 [Hb2 Hrw_b]]]] _]]; subst s2'.
        rewrite Hsel in Hsl; simpl in Hsl; rewrite Hb1 in Hsl; inv Hsl;
          [lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt b1_) _ _ _ ClightBigstep.Out_normal |- _ =>
             destruct (rewrite_switch_arm_retres_sound fe ge e r ty b1_ b2_ _ _ _ _ _ _ Hrw_b Ha) as [Hnn _]; exfalso; exact (Hnn eq_refl) end
          |exists b1_, b2_, k, tl2'; repeat split; assumption]. }
      inv Hseq.
      - lazymatch goal with Hsw : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sswitch _ _) _ _ _ ClightBigstep.Out_normal, Hrt : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn _) _ _ _ _ |- _ =>
          inv Hsw; lazymatch goal with Hc : Clight.eval_expr _ _ _ _ (cil_to_clight_expr cond) ?vc, Hsa : Cop.sem_switch_arg ?vc _ = Some ?n, Hsl : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement (Clight.select_switch ?n _)) _ _ _ ?out1 |- _ =>
            destruct (Hsel_ex n _ _ _ _ _ _ Hsl) as [b1_ [b2_ [k2 [tl2' [Hsel2 [Hrw_b [Ha Hnn]]]]]]];
            destruct (rewrite_switch_arm_retres_sound fe ge e r ty b1_ b2_ _ _ _ _ _ out1 Hrw_b Ha) as [_ [Hbr _]];
            destruct out1; simpl in *; try discriminate; try contradiction;
            destruct (Hbr eq_refl) as [v_r [t_e [le2' [Hget [Hac Hx2]]]]];
            inv Hrt; lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) _ |- _ => inv_eval Hev; rewrite Hget in *; lazymatch goal with Hq : Some v_r = Some _ |- _ => injection Hq as <- end end;
            exists le2', (ClightBigstep.Out_return (Some (v_r, to_ctype t_e))); repeat split; try discriminate;
            [rewrite E0_right; simpl; rewrite cil_to_clight_ls_eq;
             change (ClightBigstep.Out_return (Some (v_r, to_ctype t_e))) with (ClightBigstep.outcome_switch (ClightBigstep.Out_return (Some (v_r, to_ctype t_e))));
             eapply ClightBigstep.exec_Sswitch; [exact Hc | exact Hsa | rewrite Hsel2; simpl; eapply ClightBigstep.exec_Sseq_2; [exact Hx2 | discriminate]]
            |right; exists v_r, (to_ctype ty), (to_ctype t_e); repeat split; exact Hac] end end.
      - lazymatch goal with Hsw : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sswitch _ _) _ _ _ _, Hno : _ <> ClightBigstep.Out_normal |- _ =>
          inv Hsw; lazymatch goal with Hc : Clight.eval_expr _ _ _ _ (cil_to_clight_expr cond) ?vc, Hsa : Cop.sem_switch_arg ?vc _ = Some ?n, Hsl : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement (Clight.select_switch ?n _)) _ _ _ ?out1 |- _ =>
            destruct (Hsel_ex n _ _ _ _ _ _ Hsl) as [b1_ [b2_ [k2 [tl2' [Hsel2 [Hrw_b [Ha Hnn]]]]]]];
            destruct (rewrite_switch_arm_retres_sound fe ge e r ty b1_ b2_ _ _ _ _ _ out1 Hrw_b Ha) as [_ [_ Hnbr]];
            assert (Hno_br : out1 <> ClightBigstep.Out_break) by (intro Hq; subst; simpl in Hno; contradiction);
            exists le0', (ClightBigstep.outcome_switch out1); split; [|apply arr_sim_post_refl];
            simpl; rewrite cil_to_clight_ls_eq; eapply ClightBigstep.exec_Sswitch;
            [exact Hc | exact Hsa | rewrite Hsel2; simpl; eapply ClightBigstep.exec_Sseq_2; [exact (Hnbr Hno_br) | exact Hnn]] end end. }
    destruct s1 as [| | | | | | | | |cond cs| | | | | | |]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
    destruct s2 as [| | | | | |s2a s2b| | | | | |oe| | | |]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
    + destruct s2a as [| | | | | | | | | | | |oe| | | |]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
      destruct oe as [re|]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
      destruct re as [| | | | |r ty| | | | | | | | | | |]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
      destruct (Z.gtb r 0 && negb (btype_volatile ty) && cil_cases_has_default ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_cil_switch_retres b) :: go tl end) cs) && negb (cil_stmt_has_label (norm_tierc_cil_switch_retres s2b))) eqn:Hg;
        [|eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]].
      repeat rewrite andb_true_iff in Hg; destruct Hg as [[[_ _] Hdef] _].
      destruct (rewrite_switch_cases_retres r ty ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_cil_switch_retres b) :: go tl end) cs)) as [cs''|] eqn:Hrw;
        [|eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]].
      destruct (exec_Sseq_arr_sim fe ge e _ _ _ _ le m tr le' m' out IHs1 IHs2 Hx) as [le2 [o2 [H2 Hp2]]].
      assert (H2' : ClightBigstep.exec_stmt fe ge e le m
        (cil_to_clight_stmt (CSSeq (CSSwitch cond ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_cil_switch_retres b) :: go tl end) cs)) (CSReturn (Some (CETemp r ty))))) tr le2 m' o2)
        by (simpl in H2 |- *; inv H2; [lazymatch goal with Hsw : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sswitch _ _) _ _ _ ClightBigstep.Out_normal, Hsq : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence (Clight.Sreturn _) _) _ _ _ _ |- _ =>
              inv Hsq; [lazymatch goal with Hrt : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn _) _ _ _ ClightBigstep.Out_normal |- _ => inv Hrt end
                       |lazymatch goal with Hrt : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn _) _ _ _ _ |- _ => eapply ClightBigstep.exec_Sseq_1; [exact Hsw | exact Hrt] end] end
            |eapply ClightBigstep.exec_Sseq_2; eassumption]).
      destruct (Hsw_push cond _ cs'' r ty le m tr le2 m' o2 Hdef Hrw H2') as [le3 [o3 [H3 Hp3]]].
      exists le3, o3; split; [exact H3 | eapply arr_sim_post_trans; eassumption].
    + destruct oe as [re|]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
      destruct re as [| | | | |r ty| | | | | | | | | | |]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
      destruct (Z.gtb r 0 && negb (btype_volatile ty) && cil_cases_has_default ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_cil_switch_retres b) :: go tl end) cs)) eqn:Hg;
        [|eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]].
      repeat rewrite andb_true_iff in Hg; destruct Hg as [[_ _] Hdef].
      destruct (rewrite_switch_cases_retres r ty ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_cil_switch_retres b) :: go tl end) cs)) as [cs''|] eqn:Hrw;
        [|eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]].
      destruct (exec_Sseq_arr_sim fe ge e _ _ _ _ le m tr le' m' out IHs1 IHs2 Hx) as [le2 [o2 [H2 Hp2]]].
      destruct (Hsw_push cond _ cs'' r ty le m tr le2 m' o2 Hdef Hrw H2) as [le3 [o3 [H3 Hp3]]].
      exists le3, o3; split; [exact H3 | eapply arr_sim_post_trans; eassumption].
  - simpl in Hx; inv Hx; destruct b;
      [lazymatch goal with Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ _ _ _ |- _ =>
         destruct (IHs1 _ _ _ _ _ _ Hbr) as [le2 [o2 [H1 Hp]]]; exists le2, o2; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption | exact Hp] end
      |lazymatch goal with Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s2) _ _ _ _ |- _ =>
         destruct (IHs2 _ _ _ _ _ _ Hbr) as [le2 [o2 [H2 Hp]]]; exists le2, o2; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption | exact Hp] end].
  - eapply exec_Sloop_arr_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - eapply exec_Sswitch_arr_sim; [eassumption | exact Hx].
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 3. FreeRTOS configASSERT dead total KSIf & deref-preserving guard proofs  *)
(* ========================================================================= *)

Definition wt_int_val (ty : btype) (v : val) : Prop :=
  match ty with
  | BTint _ _ false => exists i, v = Vint i
  | BTlong _ false => exists i, v = Vlong i
  | _ => False
  end.

Fixpoint clight_expr_env_ok (ge : Clight.genv) (e : Clight.env)
  (le : Clight.temp_env) (m : mem) (ex : clight_expr) : Prop :=
  match ex with
  | KETemp id ty => exists v, Maps.PTree.get (pos_of_z id) le = Some v /\ wt_int_val ty v
  | KEVar id ty => exists v, Clight.eval_expr ge e le m (Clight.Evar (pos_of_z id) (to_ctype ty)) v /\ wt_int_val ty v
  | KECast a _ | KEUnop _ a _ => clight_expr_env_ok ge e le m a
  | KEBinop _ a b _ => clight_expr_env_ok ge e le m a /\ clight_expr_env_ok ge e le m b
  | _ => True
  end.

Fixpoint dead_if_expr_in (ex : clight_expr) (s : clight_stmt) : Prop :=
  match s with
  | KSIf c (KSSet _ e1) (KSSet _ e2) => ex = c \/ ex = e1 \/ ex = e2
  | KSSeq a b | KSLoop a b | KSIf _ a b => dead_if_expr_in ex a \/ dead_if_expr_in ex b
  | KSSwitch _ cs =>
      (fix go l := match l with nil => False | (_, b) :: tl => dead_if_expr_in ex b \/ go tl end) cs
  | KSLabel _ b => dead_if_expr_in ex b
  | _ => False
  end.

Lemma bool_val_wt_int : forall ty v m,
  wt_int_val ty v -> exists b, Cop.bool_val v (to_ctype ty) m = Some b.
Proof.
  intros ty v m H; destruct ty as [|[] [] []|[] []| | | | | |]; simpl in H; try contradiction;
    destruct H as [i ->]; eexists; reflexivity.
Qed.

Lemma sem_cast_wt_int : forall ta td v m,
  is_int_or_long_nv ta = true -> is_int_or_long_nv td = true -> wt_int_val ta v ->
  exists v', Cop.sem_cast v (to_ctype ta) (to_ctype td) m = Some v' /\ wt_int_val td v'.
Proof.
  intros ta td v m Ha Hd Hv;
    destruct ta as [|[] [] []|[] []| | | | | |]; simpl in Ha; try discriminate;
    destruct td as [|[] [] []|[] []| | | | | |]; simpl in Hd; try discriminate;
    destruct Hv as [i ->]; unfold Cop.sem_cast; simpl; (eexists; split; [reflexivity | eexists; reflexivity]).
Qed.

Lemma val_of_bool_vint : forall b, exists i, Val.of_bool b = Vint i.
Proof. intros []; eexists; reflexivity. Qed.

Lemma sem_unop_wt_int : forall op ta ty v m,
  is_int_or_long_nv ta = true -> unop_int_result_ok op ta ty = true -> wt_int_val ta v ->
  exists v', Cop.sem_unary_operation (to_clight_unop op) v (to_ctype ta) m = Some v' /\ wt_int_val ty v'.
Proof.
  intros op ta ty v m Ha Hres Hv; destruct op; simpl in *; try discriminate.
  - destruct ty as [|[] [] []| | | | | | |]; simpl in Hres; try discriminate.
    destruct (bool_val_wt_int ta v m Hv) as [b Hb]; unfold Cop.sem_notbool; rewrite Hb; simpl.
    eexists; split; [reflexivity | apply val_of_bool_vint].
  - destruct ta as [|[] [] []|[] []| | | | | |]; simpl in Ha, Hres; try discriminate;
      destruct ty as [|[] [] []|[] []| | | | | |]; simpl in Hres; try discriminate;
      destruct Hv as [i ->]; unfold Cop.sem_notint; simpl; (eexists; split; [reflexivity | eexists; reflexivity]).
  - destruct ta as [|[] [] []|[] []| | | | | |]; simpl in Ha, Hres; try discriminate;
      destruct ty as [|[] [] []|[] []| | | | | |]; simpl in Hres; try discriminate;
      destruct Hv as [i ->]; unfold Cop.sem_neg; simpl; (eexists; split; [reflexivity | eexists; reflexivity]).
Qed.

Lemma sem_binarith_wt_int : forall fi fl ff fs ta tb v1 v2 m,
  (forall sg i1 i2, exists r, fi sg i1 i2 = Some r) ->
  (forall sg i1 i2, exists r, fl sg i1 i2 = Some r) ->
  is_int_or_long_nv ta = true -> is_int_or_long_nv tb = true ->
  wt_int_val ta v1 -> wt_int_val tb v2 ->
  exists v', Cop.sem_binarith fi fl ff fs v1 (to_ctype ta) v2 (to_ctype tb) m = Some v' /\
    match ta, tb with
    | BTint _ _ false, BTint _ _ false => exists sg i1 i2, fi sg i1 i2 = Some v'
    | _, _ => exists sg i1 i2, fl sg i1 i2 = Some v'
    end.
Proof.
  intros fi fl ff fs ta tb v1 v2 m Hfi Hfl Ha Hb Hv1 Hv2.
  assert (Hcl : match ta, tb with
    | BTint _ _ false, BTint _ _ false => exists sg, Cop.classify_binarith (to_ctype ta) (to_ctype tb) = Cop.bin_case_i (to_signedness sg)
    | _, _ => exists sg, Cop.classify_binarith (to_ctype ta) (to_ctype tb) = Cop.bin_case_l (to_signedness sg)
    end)
    by (destruct ta as [|[] [] []|[] []| | | | | |], tb as [|[] [] []|[] []| | | | | |];
        simpl in Ha, Hb; try discriminate; (exists BSigned; reflexivity) || (exists BUnsigned; reflexivity)).
  unfold Cop.sem_binarith;
    destruct ta as [|sza sga []|sga []| | | | | |]; simpl in Ha; try discriminate;
    destruct tb as [|szb sgb []|sgb []| | | | | |]; simpl in Hb; try discriminate;
    destruct Hcl as [sg Hcl]; rewrite Hcl; simpl;
    [ destruct (sem_cast_wt_int (BTint sza sga false) (BTint BI32 sg false) v1 m eq_refl eq_refl Hv1) as [? [Hc1 [n1 ->]]];
      destruct (sem_cast_wt_int (BTint szb sgb false) (BTint BI32 sg false) v2 m eq_refl eq_refl Hv2) as [? [Hc2 [n2 ->]]];
      cbn [to_ctype to_intsize] in Hc1, Hc2; unfold to_attr, noattr in Hc1, Hc2 |- *; rewrite Hc1, Hc2; destruct (Hfi (to_signedness sg) n1 n2) as [r Hr]; exists r; split; [exact Hr | exists (to_signedness sg), n1, n2; exact Hr]
    | match type of Hv1 with wt_int_val ?t1 _ => destruct (sem_cast_wt_int t1 (BTlong sg false) v1 m eq_refl eq_refl Hv1) as [? [Hc1 [n1 ->]]] end;
      match type of Hv2 with wt_int_val ?t2 _ => destruct (sem_cast_wt_int t2 (BTlong sg false) v2 m eq_refl eq_refl Hv2) as [? [Hc2 [n2 ->]]] end;
      cbn [to_ctype to_intsize] in Hc1, Hc2; unfold to_attr, noattr in Hc1, Hc2 |- *; rewrite Hc1, Hc2; destruct (Hfl (to_signedness sg) n1 n2) as [r Hr]; exists r; split; [exact Hr | exists (to_signedness sg), n1, n2; exact Hr].. ].
Qed.

Lemma sem_cmp_wt_int : forall c ta tb ty v1 v2 m,
  is_int_or_long_nv ta = true -> is_int_or_long_nv tb = true -> is_i32s_btype ty = true ->
  wt_int_val ta v1 -> wt_int_val tb v2 ->
  exists v', Cop.sem_cmp c v1 (to_ctype ta) v2 (to_ctype tb) m = Some v' /\ wt_int_val ty v'.
Proof.
  intros c ta tb ty v1 v2 m Ha Hb Hty Hv1 Hv2.
  destruct ty as [|[] [] []| | | | | | |]; simpl in Hty; try discriminate.
  unfold Cop.sem_cmp.
  assert (Hcl : Cop.classify_cmp (to_ctype ta) (to_ctype tb) = Cop.cmp_default)
    by (destruct ta as [|[] [] []|[] []| | | | | |]; destruct tb as [|[] [] []|[] []| | | | | |]; simpl in Ha, Hb; try discriminate; reflexivity).
  rewrite Hcl.
  destruct (sem_binarith_wt_int
              (fun sg n1 n2 => Some (Val.of_bool (match sg with Signed => Int.cmp c n1 n2 | Unsigned => Int.cmpu c n1 n2 end)))
              (fun sg n1 n2 => Some (Val.of_bool (match sg with Signed => Int64.cmp c n1 n2 | Unsigned => Int64.cmpu c n1 n2 end)))
              (fun n1 n2 => Some (Val.of_bool (Float.cmp c n1 n2)))
              (fun n1 n2 => Some (Val.of_bool (Float32.cmp c n1 n2)))
              ta tb v1 v2 m
              (fun sg a b => ex_intro _ _ eq_refl) (fun sg a b => ex_intro _ _ eq_refl)
              Ha Hb Hv1 Hv2) as [v' [He Hw]].
  exists v'; split; [exact He|].
  destruct ta as [|[] [] []|[] []| | | | | |], tb as [|[] [] []|[] []| | | | | |];
    simpl in Ha, Hb, Hw; try discriminate; destruct Hw as [sg [i1 [i2 Hq]]]; inv Hq; apply val_of_bool_vint.
Qed.

Lemma sem_binop_wt_int : forall ge op ta tb ty v1 v2 m,
  is_total_int_binop op = true -> is_int_or_long_nv ta = true -> is_int_or_long_nv tb = true ->
  binop_int_result_ok op ta tb ty = true -> wt_int_val ta v1 -> wt_int_val tb v2 ->
  exists v', Cop.sem_binary_operation ge (to_clight_binop op) v1 (to_ctype ta) v2 (to_ctype tb) m = Some v' /\ wt_int_val ty v'.
Proof.
  intros ge op ta tb ty v1 v2 m Hop Ha Hb Hres Hv1 Hv2.
  assert (Hfin : forall fi fl ff fs,
    (forall sg i1 i2, exists i, fi sg i1 i2 = Some (Vint i)) ->
    (forall sg i1 i2, exists i, fl sg i1 i2 = Some (Vlong i)) ->
    binop_int_result_ok BAdd ta tb ty = true ->
    exists v', Cop.sem_binarith fi fl ff fs v1 (to_ctype ta) v2 (to_ctype tb) m = Some v' /\ wt_int_val ty v').
  { intros fi fl ff fs Hfi Hfl Hty.
    destruct (sem_binarith_wt_int fi fl ff fs ta tb v1 v2 m
                (fun sg a b => match Hfi sg a b with ex_intro _ i Hi => ex_intro _ (Vint i) Hi end)
                (fun sg a b => match Hfl sg a b with ex_intro _ i Hi => ex_intro _ (Vlong i) Hi end)
                Ha Hb Hv1 Hv2) as [v' [He Hw]].
    exists v'; split; [exact He|].
    destruct ta as [|[] [] []|[] []| | | | | |], tb as [|[] [] []|[] []| | | | | |];
      simpl in Ha, Hb, Hty, Hw; try discriminate;
      destruct ty as [|[] [] []|[] []| | | | | |]; simpl in Hty; try discriminate;
      destruct Hw as [sg [i1 [i2 Hq]]];
      try (destruct (Hfi sg i1 i2) as [i Hi]; rewrite Hi in Hq; inv Hq; eexists; reflexivity);
      destruct (Hfl sg i1 i2) as [i Hi]; rewrite Hi in Hq; inv Hq; eexists; reflexivity. }
  destruct op; simpl in Hop, Hres |- *; try discriminate; try (apply sem_cmp_wt_int; assumption);
    unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_and, Cop.sem_or, Cop.sem_xor;
    try (assert (Hcl : Cop.classify_add (to_ctype ta) (to_ctype tb) = Cop.add_default)
           by (destruct ta as [|[] [] []|[] []| | | | | |], tb as [|[] [] []|[] []| | | | | |]; simpl in Ha, Hb; try discriminate; reflexivity); rewrite Hcl);
    try (assert (Hcl : Cop.classify_sub (to_ctype ta) (to_ctype tb) = Cop.sub_default)
           by (destruct ta as [|[] [] []|[] []| | | | | |], tb as [|[] [] []|[] []| | | | | |]; simpl in Ha, Hb; try discriminate; reflexivity); rewrite Hcl);
    (apply Hfin; [intros; eexists; reflexivity | intros; eexists; reflexivity | exact Hres]).
Qed.

Lemma total_scalar_clight_expr_eval : forall ge e le m ex,
  is_total_scalar_clight_expr ex = true ->
  clight_expr_env_ok ge e le m ex ->
  exists v, Clight.eval_expr ge e le m (to_clight_expr ex) v /\ wt_int_val (clight_typeof ex) v.
Proof.
  intros ge e le m ex; induction ex; simpl; intros Htot Henv; try discriminate.
  - destruct ty as [|sz sg []| | | | | | |]; try discriminate; eexists; split; [constructor | eexists; reflexivity].
  - destruct ty as [| |sg []| | | | | |]; try discriminate; eexists; split; [constructor | eexists; reflexivity].
  - exact Henv.
  - destruct Henv as [v [Hg Hw]]; exists v; split; [constructor; exact Hg | exact Hw].
  - repeat rewrite andb_true_iff in Htot; destruct Htot as [[Ha Hres] Hta].
    destruct (IHex Hta Henv) as [va [Heva Hwa]].
    destruct (sem_unop_wt_int op (clight_typeof ex) ty va m Ha Hres Hwa) as [v' [Hun Hw']].
    exists v'; split; [eapply Clight.eval_Eunop; [exact Heva | rewrite to_clight_expr_typeof; exact Hun] | exact Hw'].
  - repeat rewrite andb_true_iff in Htot; destruct Htot as [[[[[Hop Ha] Hb] Hres] Hta] Htb]; destruct Henv as [He1 He2].
    destruct (IHex1 Hta He1) as [v1 [Hev1 Hw1]]; destruct (IHex2 Htb He2) as [v2 [Hev2 Hw2]].
    destruct (sem_binop_wt_int ge op (clight_typeof ex1) (clight_typeof ex2) ty v1 v2 m Hop Ha Hb Hres Hw1 Hw2) as [v' [Hbin Hw']].
    exists v'; split; [eapply Clight.eval_Ebinop; [exact Hev1 | exact Hev2 | rewrite !to_clight_expr_typeof; exact Hbin] | exact Hw'].
  - repeat rewrite andb_true_iff in Htot; destruct Htot as [[Hd Ha] Hta].
    destruct (IHex Hta Henv) as [va [Heva Hwa]].
    destruct (sem_cast_wt_int (clight_typeof ex) ty va m Ha Hd Hwa) as [v' [Hca Hw']].
    exists v'; split; [eapply Clight.eval_Ecast; [exact Heva | rewrite to_clight_expr_typeof; exact Hca] | exact Hw'].
Qed.

Lemma norm_tierc_dead_total_if_clight_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  (forall le0 m0 ex, dead_if_expr_in ex s -> clight_expr_env_ok ge e le0 m0 ex) ->
  clight_te_sim fe ge e (norm_tierc_dead_total_if_clight_aux after s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros after P Hna Hwt;
    cbn [norm_tierc_dead_total_if_clight_aux]; try apply clight_te_sim_id.
  - set (b' := norm_tierc_dead_total_if_clight_aux after s2); set (la := fun id => sc_stmt_reads_id id b' || after id).
    assert (Hseq : clight_te_sim fe ge e (KSSeq (norm_tierc_dead_total_if_clight_aux la s1) b') (KSSeq s1 s2) P)
      by (apply clight_te_sim_seq;
          [apply IHs1; [intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha]; [congruence | exact (Hna id Ha Hp)] | intros l m0 ex H; apply Hwt; left; exact H]
          |apply IHs2; [exact Hna | intros l m0 ex H; apply Hwt; right; exact H]]).
    destruct (norm_tierc_dead_total_if_clight_aux la s1) eqn:Ea; [|exact Hseq..].
    intros le1 le2 m tr le1' m' out Hx Hag; apply Hseq with (le1 := le1);
      [simpl; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1; [apply ClightBigstep.exec_Sskip | exact Hx] | exact Hag].
  - destruct s1 as [| |t1 e1| | | | | | | | | | | | |], s2 as [| |t2 e2| | | | | | | | | | | | |];
      try (apply clight_te_sim_if; [apply IHs1; [exact Hna | intros l m0 ex H; apply Hwt; left; exact H] | apply IHs2; [exact Hna | intros l m0 ex H; apply Hwt; right; exact H]]).
    destruct (is_dead_total_if_clight after (KSIf c (KSSet t1 e1) (KSSet t2 e2))) eqn:Hd; [|apply clight_te_sim_id].
    unfold is_dead_total_if_clight in Hd; repeat rewrite andb_true_iff in Hd; destruct Hd as [[[[[_ Ht] Hna_t] Htc] Hte1] Hte2].
    apply Z.eqb_eq in Ht; subst t2; apply negb_true_iff in Hna_t.
    intros le1 le2 m tr le1' m' out Hx Hag; simpl in Hx; inv Hx.
    destruct (total_scalar_clight_expr_eval ge e le2 m' c Htc (Hwt le2 m' c (or_introl eq_refl))) as [vc [Hvc Hwc]].
    destruct (bool_val_wt_int _ _ m' Hwc) as [b Hb]; destruct b;
      [destruct (total_scalar_clight_expr_eval ge e le2 m' e1 Hte1 (Hwt le2 m' e1 (or_intror (or_introl eq_refl)))) as [v1 [Hv1 _]];
       exists (Maps.PTree.set (pos_of_z t1) v1 le2); split;
         [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hvc | rewrite to_clight_expr_typeof; exact Hb | eapply ClightBigstep.exec_Sset; exact Hv1]
         |intros id Hp; rewrite Maps.PTree.gso; [apply Hag; right; exact Hp | intro Heq; subst; exact (Hna _ Hna_t Hp)]]
      |destruct (total_scalar_clight_expr_eval ge e le2 m' e2 Hte2 (Hwt le2 m' e2 (or_intror (or_intror eq_refl)))) as [v2 [Hv2 _]];
       exists (Maps.PTree.set (pos_of_z t1) v2 le2); split;
         [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hvc | rewrite to_clight_expr_typeof; exact Hb | eapply ClightBigstep.exec_Sset; exact Hv2]
         |intros id Hp; rewrite Maps.PTree.gso; [apply Hag; right; exact Hp | intro Heq; subst; exact (Hna _ Hna_t Hp)]]].
  - set (la := fun id : ident => sc_stmt_reads_id id s1 || sc_stmt_reads_id id s2 || after id);
    assert (Hna_la : forall id, la id = false -> ~ (sc_stmt_reads_id id (norm_tierc_dead_total_if_clight_aux la s1) = true \/ sc_stmt_reads_id id (norm_tierc_dead_total_if_clight_aux la s2) = true \/ P id))
      by (intros id Hf [H1|[H2|Hp]]; unfold la in Hf; apply orb_false_iff in Hf as [H12 Ha]; apply orb_false_iff in H12 as [Hs1 Hs2];
          [pose proof (norm_tierc_dead_total_if_clight_aux_reads_sub s1 la id H1); congruence | pose proof (norm_tierc_dead_total_if_clight_aux_reads_sub s2 la id H2); congruence | exact (Hna id Ha Hp)]);
    apply clight_te_sim_loop;
      [apply IHs1; [exact Hna_la | intros l m0 ex H; apply Hwt; left; exact H]
      |apply IHs2; [exact Hna_la | intros l m0 ex H; apply Hwt; right; exact H]].
  - set (la := fun id : ident => sc_cases_reads_id id cases || after id);
    set (Psw := fun id : ident => sc_cases_reads_id id ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_dead_total_if_clight_aux la b) :: go tl end) cases) = true \/ P id);
    assert (Hna_la : forall id, la id = false -> ~ Psw id)
      by (intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hcs Ha];
          [pose proof (sc_cases_reads_id_map_sub _ cases id (fun b => norm_tierc_dead_total_if_clight_aux_reads_sub b la id) Hr); congruence | exact (Hna id Ha Hp)]);
    eapply clight_te_sim_switch; fold Psw; clearbody Psw la; lazymatch goal with Hca : clight_cases_all _ cases |- _ =>
      clear - Hca Hwt Hna_la; revert Hwt; induction cases as [|[k b] tl IHc]; intros Hwt; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; split; [apply Hb; [exact Hna_la | intros l m0 ex H; apply Hwt; left; exact H] | apply IHc; [exact Htl | intros l m0 ex H; apply Hwt; right; exact H]] end.
  - intros le1 le2 m tr le1' m' out Hx; inv Hx.
Qed.

Lemma norm_tierc_dead_total_if_clight_sound : forall fe ge e s le m tr le' m' out,
  (forall le0 m0 ex, dead_if_expr_in ex s -> clight_expr_env_ok ge e le0 m0 ex) ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc_dead_total_if_clight s)) tr le' m' out ->
  exists le_orig', ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig' m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hwt Hx.
  destruct (norm_tierc_dead_total_if_clight_aux_sound fe ge e s (fun _ => false) (fun _ => False) (fun _ _ H => H) Hwt le le m tr le' m' out Hx (te_agree_on_refl _ _)) as [le2 [H2 _]]; exists le2; exact H2.
Qed.

(* Unconditional deref-preserving alignment for FreeRTOS queue.c *)
Lemma bool_val_implies_sem_cast_bool : forall v ty m b,
  Cop.bool_val v ty m = Some b ->
  exists vb, Cop.sem_cast v ty (Tint IBool Unsigned noattr) m = Some vb.
Proof.
  intros v ty m b Hb; unfold Cop.bool_val, Cop.sem_cast, Cop.classify_bool, Ctypes.typeconv, Cop.classify_cast in *.
  destruct ty; try (destruct i); try (destruct f); destruct Archi.ptr64; simpl in *;
    try (destruct (intsize_eq IBool IBool); [|contradiction]);
    simpl in *; try discriminate;
    destruct v; simpl in *; try discriminate;
    try (eexists; reflexivity);
    match type of Hb with
    | context [Mem.weak_valid_pointer m ?blk ?ofs] =>
        destruct (Mem.weak_valid_pointer m blk ofs); [eexists; reflexivity | discriminate]
    end.
Qed.

Lemma rewrite_dead_sc_guard_if_sound : forall fe ge e after c t1 e1 t2 e2 le1 le2 m tr le1' m' out (P : ident -> Prop),
  (forall id, after id = false -> ~ P id) ->
  ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (rewrite_dead_sc_guard_if after (KSIf c (KSSet t1 e1) (KSSet t2 e2)))) tr le1' m' out ->
  te_agree_on (fun id => sc_stmt_reads_id id (rewrite_dead_sc_guard_if after (KSIf c (KSSet t1 e1) (KSSet t2 e2))) = true \/ P id) le1 le2 ->
  exists le2', ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSIf c (KSSet t1 e1) (KSSet t2 e2))) tr le2' m' out /\ te_agree_on P le1' le2'.
Proof.
  intros fe ge e after c t1 e1 t2 e2 le1 le2 m tr le1' m' out P Hna Hx Hag.
  assert (Hkeep : ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (KSIf c (KSSet t1 e1) (KSSet t2 e2))) tr le1' m' out ->
    te_agree_on (fun id => sc_stmt_reads_id id (KSIf c (KSSet t1 e1) (KSSet t2 e2)) = true \/ P id) le1 le2 ->
    exists le2', ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSIf c (KSSet t1 e1) (KSSet t2 e2))) tr le2' m' out /\ te_agree_on P le1' le2')
    by (intros H0 Hag0; destruct (exec_stmt_te_agree fe ge e (KSIf c (KSSet t1 e1) (KSSet t2 e2)) le1 le2 m tr le1' m' out H0 (fun id => sc_stmt_reads_id id (KSIf c (KSSet t1 e1) (KSSet t2 e2)) = true \/ P id) (fun id Hid => or_introl Hid) Hag0) as [le2' [H2 Hag2]]; exists le2'; split; [exact H2 | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp]).
  assert (Hcast_br : forall a0,
    ClightBigstep.exec_stmt fe ge e le1 m (Clight.Sifthenelse (to_clight_expr a0) Clight.Sskip Clight.Sskip) tr le1' m' out ->
    te_agree_on (fun id => sc_expr_reads_id id a0 = true \/ P id) le1 le2 ->
    after (pos_of_z t1) = false ->
    exists le2', ClightBigstep.exec_stmt fe ge e le2 m (Clight.Sset (pos_of_z t1) (Clight.Ecast (to_clight_expr a0) (Tint IBool Unsigned noattr))) tr le2' m' out /\ te_agree_on P le1' le2').
  { intros a0 Hbr HagA Hnat; inv Hbr; lazymatch goal with Hb : Clight.eval_expr _ _ _ _ _ ?vb, Hbb : Cop.bool_val ?vb _ _ = Some ?bb, Hsk : ClightBigstep.exec_stmt _ _ _ _ _ (if ?bb then Clight.Sskip else Clight.Sskip) _ _ _ _ |- _ =>
      destruct bb; (inv Hsk; assert (Hb2 : Clight.eval_expr ge e le2 m' (to_clight_expr a0) vb)
        by (eapply (proj1 (eval_expr_te_agree ge e m' le1' le2)); [exact Hb | reflexivity | intros id Hid; apply HagA; left; exact Hid]);
      destruct (bool_val_implies_sem_cast_bool vb _ m' _ Hbb) as [vres Hca];
      exists (Maps.PTree.set (pos_of_z t1) vres le2); split;
        [eapply ClightBigstep.exec_Sset; eapply Clight.eval_Ecast; [exact Hb2 | exact Hca]
        |intros id Hp; rewrite Maps.PTree.gso; [apply HagA; right; exact Hp | intro Heq; subst; exact (Hna _ Hnat Hp)]]) end. }
  unfold rewrite_dead_sc_guard_if in Hx, Hag.
  destruct e1 as [z1 ty1| | | | | | | | | |a1 ty1| | |], e2 as [z2 ty2| | | | | | | | | |a2 ty2| | |]; try (apply Hkeep; assumption).
  - destruct (Z.gtb t1 0 && Z.eqb t1 t2 && negb (after (pos_of_z t1)) && Z.eqb z1 1 && is_i32s_btype ty1 && is_bool_btype ty2) eqn:Hg; [|apply Hkeep; assumption].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[[[[_ Ht] Hnat] _] Hty] Htb]; apply Z.eqb_eq in Ht; subst t2; apply negb_true_iff in Hnat;
      destruct ty1 as [|[] [] []| | | | | | |]; simpl in Hty; try discriminate; destruct ty2 as [|[] [] []| | | | | | |]; simpl in Htb; try discriminate.
    simpl in Hx; inv Hx; lazymatch goal with Hc : Clight.eval_expr _ _ _ _ _ ?va, Hba : Cop.bool_val ?va _ _ = Some ?ba, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      assert (Hc2 : Clight.eval_expr ge e le2 m (to_clight_expr c) va) by (eapply (proj1 (eval_expr_te_agree ge e m le1 le2)); [exact Hc | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
      destruct ba;
      [inv Hbr; exists (Maps.PTree.set (pos_of_z t1) (Vint (Int.repr z1)) le2); split;
        [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hc2 | exact Hba | eapply ClightBigstep.exec_Sset; apply Clight.eval_Econst_int]
        |intros id Hp; rewrite Maps.PTree.gso; [apply Hag; right; exact Hp | intro Heq; subst; exact (Hna _ Hnat Hp)]]
      |destruct (Hcast_br a2 Hbr (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_r _ _ (orb_l _ _ (orb_l _ _ Hr))) | or_intror Hp => or_intror Hp end) Hag) Hnat) as [le2' [Hset Hag2]];
       exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hc2 | exact Hba | exact Hset] | exact Hag2]] end.
  - destruct (Z.gtb t1 0 && Z.eqb t1 t2 && negb (after (pos_of_z t1)) && is_bool_btype ty1 && Z.eqb z2 0 && is_i32s_btype ty2) eqn:Hg; [|apply Hkeep; assumption].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[[[[_ Ht] Hnat] Htb] _] Hty]; apply Z.eqb_eq in Ht; subst t2; apply negb_true_iff in Hnat;
      destruct ty1 as [|[] [] []| | | | | | |]; simpl in Htb; try discriminate; destruct ty2 as [|[] [] []| | | | | | |]; simpl in Hty; try discriminate.
    simpl in Hx; inv Hx; lazymatch goal with Hc : Clight.eval_expr _ _ _ _ _ ?va, Hba : Cop.bool_val ?va _ _ = Some ?ba, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      assert (Hc2 : Clight.eval_expr ge e le2 m (to_clight_expr c) va) by (eapply (proj1 (eval_expr_te_agree ge e m le1 le2)); [exact Hc | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
      destruct ba;
      [destruct (Hcast_br a1 Hbr (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_l _ _ (orb_r _ _ (orb_l _ _ (orb_l _ _ Hr)))) | or_intror Hp => or_intror Hp end) Hag) Hnat) as [le2' [Hset Hag2]];
       exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hc2 | exact Hba | exact Hset] | exact Hag2]
      |inv Hbr; exists (Maps.PTree.set (pos_of_z t1) (Vint (Int.repr z2)) le2); split;
        [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hc2 | exact Hba | eapply ClightBigstep.exec_Sset; apply Clight.eval_Econst_int]
        |intros id Hp; rewrite Maps.PTree.gso; [apply Hag; right; exact Hp | intro Heq; subst; exact (Hna _ Hnat Hp)]]] end.
Qed.

Lemma norm_tierc_dead_sc_guard_clight_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierc_dead_sc_guard_clight_aux after s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros after P Hna;
    cbn [norm_tierc_dead_sc_guard_clight_aux]; try apply clight_te_sim_id.
  - set (b' := norm_tierc_dead_sc_guard_clight_aux after s2); set (la := fun id => sc_stmt_reads_id id b' || after id).
    apply clight_te_sim_seq;
      [apply IHs1; intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha]; [congruence | exact (Hna id Ha Hp)]
      |apply IHs2; exact Hna].
  - destruct s1 as [| |t1 e1| | | | | | | | | | | | |], s2 as [| |t2 e2| | | | | | | | | | | | |];
      try (apply clight_te_sim_if; [apply IHs1 | apply IHs2]; exact Hna).
    intros le1 le2 m tr le1' m' out Hx Hag; eapply rewrite_dead_sc_guard_if_sound; eassumption.
  - set (la := fun id : ident => sc_stmt_reads_id id s1 || sc_stmt_reads_id id s2 || after id);
    assert (Hna_la : forall id, la id = false -> ~ (sc_stmt_reads_id id (norm_tierc_dead_sc_guard_clight_aux la s1) = true \/ sc_stmt_reads_id id (norm_tierc_dead_sc_guard_clight_aux la s2) = true \/ P id))
      by (intros id Hf [H1|[H2|Hp]]; unfold la in Hf; apply orb_false_iff in Hf as [H12 Ha]; apply orb_false_iff in H12 as [Hs1 Hs2];
          [pose proof (norm_tierc_dead_sc_guard_clight_aux_reads_sub s1 la id H1); congruence | pose proof (norm_tierc_dead_sc_guard_clight_aux_reads_sub s2 la id H2); congruence | exact (Hna id Ha Hp)]);
    apply clight_te_sim_loop; [apply IHs1 | apply IHs2]; exact Hna_la.
  - set (la := fun id : ident => sc_cases_reads_id id cases || after id);
    assert (Hna_la : forall id, la id = false -> ~ (sc_cases_reads_id id ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_dead_sc_guard_clight_aux la b) :: go tl end) cases) = true \/ P id))
      by (intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hcs Ha];
          [pose proof (sc_cases_reads_id_map_sub _ cases id (fun b => norm_tierc_dead_sc_guard_clight_aux_reads_sub b la id) Hr); congruence | exact (Hna id Ha Hp)]);
    eapply clight_te_sim_switch; match goal with Hca : clight_cases_all _ cases |- _ => eapply clight_cases_all_mono; [|exact Hca]; intros b Hb; apply Hb; exact Hna_la end.
  - intros le1 le2 m tr le1' m' out Hx; inv Hx.
Qed.

Lemma norm_tierc_dead_sc_guard_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc_dead_sc_guard_clight s)) tr le' m' out ->
  exists le_orig', ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig' m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierc_dead_sc_guard_clight_aux_sound fe ge e s (fun _ => false) (fun _ => False) (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _)) as [le2 [H2 _]]; exists le2; exact H2.
Qed.

Lemma norm_tierc_safe_const_if_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc_safe_const_if_cil s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc_safe_const_if_cil] in *; try exact Hx.
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx; inv Hx; lazymatch goal with
    | Hc : Clight.eval_expr _ _ _ _ (cil_to_clight_expr c) ?v, Hbv : Cop.bool_val ?v _ _ = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (const_if_cil_branch c) as [[|]|] eqn:Ec;
      [pose proof (const_if_cil_branch_sound _ _ _ _ _ _ _ _ Ec Hc Hbv) as ->; apply IHs1; exact Hbr
      |pose proof (const_if_cil_branch_sound _ _ _ _ _ _ _ _ Ec Hc Hbv) as ->; apply IHs2; exact Hbr
      |assert (Hbr' : ClightBigstep.exec_stmt fe ge e le m (if b then cil_to_clight_stmt (norm_tierc_safe_const_if_cil s1) else cil_to_clight_stmt (norm_tierc_safe_const_if_cil s2)) tr le' m' out)
         by (destruct b; [apply IHs1 | apply IHs2]; exact Hbr);
       assert (Hnot : forall c0 t' f',
         c = CEUnop BNotbool c0 (BTint BI32 BSigned false) ->
         ClightBigstep.exec_stmt fe ge e le m (if b then cil_to_clight_stmt t' else cil_to_clight_stmt f') tr le' m' out ->
         ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSIf c0 f' t')) tr le' m' out)
         by (intros c0 t' f' -> Hbf; inv_eval Hc; lazymatch goal with Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr c0) ?v0, Hun : Cop.sem_unary_operation Cop.Onotbool ?v0 _ _ = Some _ |- _ =>
               unfold Cop.sem_unary_operation, Cop.sem_notbool in Hun; destruct (Cop.bool_val v0 _ m) as [b0|] eqn:Hb0; [|discriminate]; inv Hun;
               destruct b0; (simpl in Hbv; inv Hbv; eapply ClightBigstep.exec_Sifthenelse; [exact Ha | exact Hb0 | exact Hbf]) end);
       assert (Hmk : forall t' f',
         ClightBigstep.exec_stmt fe ge e le m (if b then cil_to_clight_stmt t' else cil_to_clight_stmt f') tr le' m' out ->
         ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (match c with CEUnop BNotbool c0 (BTint BI32 BSigned false) => CSIf c0 f' t' | _ => CSIf c t' f' end)) tr le' m' out)
         by (intros t' f' Hbf; destruct c as [| | | | | | | |[] c0 [|[] [] []| | | | | | |]| | | | | | | |];
             try (eapply Hnot; [reflexivity | exact Hbf]);
             (eapply ClightBigstep.exec_Sifthenelse; [exact Hc | exact Hbv | exact Hbf]));
       unfold mk_safe_if_notbool_cil;
       destruct (norm_tierc_safe_const_if_cil s1) eqn:Es1; [|apply Hmk; exact Hbr'..];
       destruct (norm_tierc_safe_const_if_cil s2) eqn:Es2; [|apply Hmk; exact Hbr'..];
       destruct (negb (cil_expr_has_deref c)); [destruct b; exact Hbr' | apply Hmk; exact Hbr']] end.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx; inv Hx; econstructor; [eassumption | eassumption|].
    eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ cases |- _ =>
      clear - Hca; induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 6. Soundness for unreferenced static helper function allowance            *)
(* ========================================================================= *)

Definition genv_agree_except (f_id : Z) (ge1 ge2 : Clight.genv) : Prop :=
  Clight.genv_cenv ge1 = Clight.genv_cenv ge2 /\
  (forall id, id <> pos_of_z f_id -> Genv.find_symbol ge1 id = Genv.find_symbol ge2 id).

Fixpoint clight_c_expr_refs_sym (sym : ident) (a : Clight.expr) : bool :=
  match a with
  | Clight.Evar id _ => Pos.eqb id sym
  | Clight.Ederef a1 _ | Clight.Eaddrof a1 _ | Clight.Eunop _ a1 _
  | Clight.Ecast a1 _ | Clight.Efield a1 _ _ => clight_c_expr_refs_sym sym a1
  | Clight.Ebinop _ a1 a2 _ => clight_c_expr_refs_sym sym a1 || clight_c_expr_refs_sym sym a2
  | _ => false
  end.

Lemma cil_to_clight_expr_refs_sym : forall f_id e,
  cil_expr_refs_sym f_id e = false ->
  clight_c_expr_refs_sym (pos_of_z f_id) (cil_to_clight_expr e) = false.
Proof.
  intros f_id; induction e; simpl; intro H; try reflexivity; try exact H; try (apply IHe; exact H).
  apply orb_false_iff in H as [H1 H2]; rewrite IHe1, IHe2 by assumption; reflexivity.
Qed.

Lemma cil_lval_to_expr_refs_sym : forall f_id lv,
  cil_lval_refs_sym f_id lv = false ->
  cil_expr_refs_sym f_id (cil_lval_to_expr lv) = false.
Proof.
  intros f_id; induction lv; simpl; intro H; try exact H; apply IHlv; exact H.
Qed.

Lemma to_clight_expr_refs_sym : forall f_id e,
  clight_expr_refs_sym f_id e = false ->
  clight_c_expr_refs_sym (pos_of_z f_id) (to_clight_expr e) = false.
Proof.
  intros f_id; induction e; simpl; intro H; try reflexivity; try exact H; try (apply IHe; exact H).
  apply orb_false_iff in H as [H1 H2]; rewrite IHe1, IHe2 by assumption; reflexivity.
Qed.

Lemma clight_eval_unreferenced_sym_agree : forall f_id ge1 ge2 eenv le m,
  genv_agree_except f_id ge1 ge2 ->
  (forall a v, Clight.eval_expr ge1 eenv le m a v ->
     clight_c_expr_refs_sym (pos_of_z f_id) a = false -> Clight.eval_expr ge2 eenv le m a v) /\
  (forall a loc ofs bf, Clight.eval_lvalue ge1 eenv le m a loc ofs bf ->
     clight_c_expr_refs_sym (pos_of_z f_id) a = false -> Clight.eval_lvalue ge2 eenv le m a loc ofs bf).
Proof.
  intros f_id ge1 ge2 eenv le m [Hcenv Hsym].
  apply Clight.eval_expr_lvalue_ind; intros; simpl in *;
    try (econstructor; eauto; fail).
  - lazymatch goal with Hor : (_ || _)%bool = false |- _ => apply orb_false_iff in Hor as [? ?] end;
    eapply Clight.eval_Ebinop; [eauto | eauto | rewrite <- Hcenv; eassumption].
  - rewrite Hcenv; apply Clight.eval_Esizeof.
  - rewrite Hcenv; apply Clight.eval_Ealignof.
  - eapply Clight.eval_Evar_global; [eassumption|].
    lazymatch goal with Hfs : Genv.find_symbol _ ?id0 = Some _, Hnr : Pos.eqb ?id0 _ = false |- _ =>
      rewrite <- Hsym; [exact Hfs | intro Heq; rewrite Heq, Pos.eqb_refl in Hnr; discriminate] end.
  - eapply Clight.eval_Efield_struct; [eauto | eassumption | rewrite <- Hcenv; eassumption | rewrite <- Hcenv; eassumption].
  - eapply Clight.eval_Efield_union; [eauto | eassumption | rewrite <- Hcenv; eassumption | rewrite <- Hcenv; eassumption].
Qed.

Lemma init_list_unreferenced_sym_agree : forall f_id ge1 ge2 m b ofs l,
  genv_agree_except f_id ge1 ge2 ->
  init_list_refs_sym f_id l = false ->
  Genv.store_init_data_list ge1 m b ofs (to_init_data_list l) =
  Genv.store_init_data_list ge2 m b ofs (to_init_data_list l).
Proof.
  intros f_id ge1 ge2 m b ofs l [_ Hsym]; revert m ofs; induction l as [|d tl IH]; intros m0 ofs0 Hnr; simpl in *; [reflexivity|].
  apply orb_false_iff in Hnr as [Hd Htl].
  assert (Hone : Genv.store_init_data ge1 m0 b ofs0 (to_init_data d) = Genv.store_init_data ge2 m0 b ofs0 (to_init_data d)).
  { destruct d; simpl in *; try reflexivity.
    rewrite <- Hsym; [reflexivity | intro Heq; rewrite Heq, Pos.eqb_refl in Hd; discriminate]. }
  rewrite Hone; destruct (Genv.store_init_data ge2 m0 b ofs0 (to_init_data d)); [apply IH; exact Htl | reflexivity].
Qed.

Lemma validate_unreferenced_static_common : forall (A : Type) (refs : Z -> A -> bool) f_id main_id public_ids fns globals ge1 ge2,
  Z.gtb f_id 0 && negb (Pos.eqb (pos_of_z f_id) (pos_of_z main_id)) &&
  negb (existsb (fun pid => Pos.eqb (pos_of_z pid) (pos_of_z f_id)) public_ids) &&
  forallb (fun f => negb (refs f_id f)) fns && negb (globals_ref_sym f_id globals) = true ->
  genv_agree_except f_id ge1 ge2 ->
  f_id > 0 /\ pos_of_z f_id <> pos_of_z main_id /\ ~ In (pos_of_z f_id) (map pos_of_z public_ids) /\
  (forall f, In f fns -> refs f_id f = false) /\
  (forall g, In g globals -> forall m b ofs,
     Genv.store_init_data_list ge1 m b ofs (to_init_data_list (gv_init g)) =
     Genv.store_init_data_list ge2 m b ofs (to_init_data_list (gv_init g))).
Proof.
  intros A refs f_id main_id public_ids fns globals ge1 ge2 Hv Hag; unfold globals_ref_sym in Hv.
  repeat rewrite andb_true_iff in Hv; destruct Hv as [[[[Hpos Hnm] Hnpub] Hfns] Hgs].
  apply Z.gtb_lt in Hpos; apply negb_true_iff in Hnm, Hnpub, Hgs; repeat split; [lia| | | |].
  - intro Heq; rewrite Heq, Pos.eqb_refl in Hnm; discriminate.
  - intro Hin; apply in_map_iff in Hin as [pid [Hp Hin]];
      assert (Hex : existsb (fun pid0 => Pos.eqb (pos_of_z pid0) (pos_of_z f_id)) public_ids = true)
        by (apply existsb_exists; exists pid; split; [exact Hin | rewrite Hp; apply Pos.eqb_refl]); congruence.
  - intros f Hin; rewrite forallb_forall in Hfns; pose proof (Hfns f Hin) as Hc; apply negb_true_iff in Hc; exact Hc.
  - intros g Hin m b ofs; eapply init_list_unreferenced_sym_agree; [exact Hag|];
      destruct (init_list_refs_sym f_id (gv_init g)) eqn:Eg; [|reflexivity];
      assert (Hex : existsb (fun g0 => init_list_refs_sym f_id (gv_init g0)) globals = true)
        by (apply existsb_exists; exists g; split; assumption); congruence.
Qed.

Theorem validate_unreferenced_cil_only_static_sound :
  forall f_id main_id public_ids validated_fns globals ge1 ge2,
  validate_unreferenced_cil_only_static f_id main_id public_ids validated_fns globals = true ->
  genv_agree_except f_id ge1 ge2 ->
  f_id > 0 /\ pos_of_z f_id <> pos_of_z main_id /\ ~ In (pos_of_z f_id) (map pos_of_z public_ids) /\
  (forall cf, In cf validated_fns -> cil_stmt_refs_sym f_id (cf_body cf) = false) /\
  (forall g, In g globals -> forall m b ofs,
     Genv.store_init_data_list ge1 m b ofs (to_init_data_list (gv_init g)) =
     Genv.store_init_data_list ge2 m b ofs (to_init_data_list (gv_init g))) /\
  (forall eenv le m e v, cil_expr_refs_sym f_id e = false ->
     Clight.eval_expr ge1 eenv le m (cil_to_clight_expr e) v ->
     Clight.eval_expr ge2 eenv le m (cil_to_clight_expr e) v).
Proof.
  intros f_id main_id public_ids validated_fns globals ge1 ge2 Hv Hag.
  destruct (validate_unreferenced_static_common _ (fun fid f => cil_stmt_refs_sym fid (cf_body f)) _ _ _ _ _ _ _ Hv Hag) as [H1 [H2 [H3 [H4 H5]]]].
  repeat split; try assumption; intros eenv le m e v Hnr Hev;
    eapply (proj1 (clight_eval_unreferenced_sym_agree f_id ge1 ge2 eenv le m Hag)); [exact Hev | apply cil_to_clight_expr_refs_sym; exact Hnr].
Qed.

Theorem validate_unreferenced_clight_only_static_sound :
  forall f_id main_id public_ids validated_fns globals ge1 ge2,
  validate_unreferenced_clight_only_static f_id main_id public_ids validated_fns globals = true ->
  genv_agree_except f_id ge1 ge2 ->
  f_id > 0 /\ pos_of_z f_id <> pos_of_z main_id /\ ~ In (pos_of_z f_id) (map pos_of_z public_ids) /\
  (forall kf, In kf validated_fns -> clight_stmt_refs_sym f_id (kf_body kf) = false) /\
  (forall g, In g globals -> forall m b ofs,
     Genv.store_init_data_list ge1 m b ofs (to_init_data_list (gv_init g)) =
     Genv.store_init_data_list ge2 m b ofs (to_init_data_list (gv_init g))) /\
  (forall eenv le m e v, clight_expr_refs_sym f_id e = false ->
     Clight.eval_expr ge1 eenv le m (to_clight_expr e) v ->
     Clight.eval_expr ge2 eenv le m (to_clight_expr e) v).
Proof.
  intros f_id main_id public_ids validated_fns globals ge1 ge2 Hv Hag.
  destruct (validate_unreferenced_static_common _ (fun fid f => clight_stmt_refs_sym fid (kf_body f)) _ _ _ _ _ _ _ Hv Hag) as [H1 [H2 [H3 [H4 H5]]]].
  repeat split; try assumption; intros eenv le m e v Hnr Hev;
    eapply (proj1 (clight_eval_unreferenced_sym_agree f_id ge1 ge2 eenv le m Hag)); [exact Hev | apply to_clight_expr_refs_sym; exact Hnr].
Qed.

(* ========================================================================= *)
(* 7. Composed Tier C CFG normalization soundness theorems                   *)
(* ========================================================================= *)

Theorem norm_tierc_cfg_cil_sound : forall fe ge e s le m tr le' m' out ty vres,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.outcome_result_value out ty vres m' ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc_cfg_cil s)) tr le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' ty vres m'.
Proof.
  intros fe ge e s le m tr le' m' out ty vres Hx Hres; unfold norm_tierc_cfg_cil.
  apply (proj1 (norm_reassoc_cil_sound fe ge e s le m tr le' m' out)) in Hx.
  destruct (norm_tierc_cil_arr_retres_sound _ _ _ _ _ _ _ _ _ _ Hx) as [le1 [o1 [H1 [_ [_ [_ Ho1]]]]]].
  apply norm_tierc_cil_label_retres_sound in H1.
  destruct (norm_tierc_cil_switch_retres_sound _ _ _ _ _ _ _ _ _ _ H1) as [le2 [o2 [H2 [_ [_ [_ Ho2]]]]]].
  apply norm_tierc_dead_after_inf_loop_cil_sound in H2.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m tr le2 m' o2)) in H2.
  exists le2, o2; split; [exact H2|].
  eapply (proj1 (outcome_arr_equiv_result_value out o2 ty vres m' (outcome_arr_equiv_trans _ _ _ Ho1 Ho2))); exact Hres.
Qed.

Lemma norm_tierc_cfg_clight_uncond_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc_cfg_clight_uncond s)) tr le' m' out ->
  exists le_orig', ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig' m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx; unfold norm_tierc_cfg_clight_uncond in Hx.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr le' m' out)) in Hx.
  destruct (norm_tierc_dead_sc_guard_clight_sound _ _ _ _ _ _ _ _ _ _ Hx) as [le1 H1].
  apply norm_tierc_dead_after_inf_loop_clight_sound in H1.
  destruct (norm_tierc_clight_set_inline_sound _ _ _ _ _ _ _ _ _ _ H1) as [le2 H2].
  exists le2; apply (proj2 (norm_reassoc_clight_sound fe ge e s le m tr le2 m' out)); exact H2.
Qed.

Theorem norm_tierc_cfg_clight_sound : forall fe ge e s le m tr le' m' out,
  (forall le0 m0 ex,
     dead_if_expr_in ex (norm_tierc_dead_after_inf_loop_clight (norm_tierc_clight_set_inline (norm_reassoc_clight s))) ->
     clight_expr_env_ok ge e le0 m0 ex) ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc_cfg_clight s)) tr le' m' out ->
  exists le_orig', ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig' m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hwt Hx; unfold norm_tierc_cfg_clight in Hx.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr le' m' out)) in Hx.
  destruct (norm_tierc_dead_sc_guard_clight_sound _ _ _ _ _ _ _ _ _ _ Hx) as [le1 H1].
  destruct (norm_tierc_dead_total_if_clight_sound _ _ _ _ _ _ _ _ _ _ Hwt H1) as [le2 H2].
  apply norm_tierc_dead_after_inf_loop_clight_sound in H2.
  destruct (norm_tierc_clight_set_inline_sound _ _ _ _ _ _ _ _ _ _ H2) as [le3 H3].
  exists le3; apply (proj2 (norm_reassoc_clight_sound fe ge e s le m tr le3 m' out)); exact H3.
Qed.
