(** * RichClightBridge: headline soundness theorems of [RichEngine_core].

    Every theorem of this file is stated against the upstream CompCert
    3.18 semantics: [Clight.eval_expr], [Clight.eval_lvalue],
    [ClightBigstep.exec_stmt], [ClightBigstep.eval_funcall] and
    [ClightBigstep.bigstep_program_terminates], with the function entry
    of Clight 2 ([Clight.function_entry2]: parameters are temporaries).

    The big-step theorems speak about terminating executions: the result
    of the analysis contains the final memory and the returned value of
    every terminating execution.  Section 1b proves progress ("no alarm
    implies defined") for division/modulo, shifts, memory loads, and
    memory stores. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Globalenvs Events Errors.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From IvalVerified Require IvalSpec.
From OctagonsVerified Require OctTypes.
From ModelVerified Require Import ModelTypes.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalCompCertBridge.
From EngineVerified Require Import EngineTypes AlarmsetSpec EvalExprs.
From EngineVerified Require TransferStmt EngineApi ClightBridge.
From RichEngineVerified Require Import RichMemTypes RichOffsetmap RichModel OctProduct
  RichEval RichTransfer RichEngineApi.

Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation acv := CvalTypes.cval.
Local Abbreviation wfc := (CvalTypes.wf_cval engine_sc).
Local Abbreviation gcv := CvalTypes.gamma_cval.
Local Abbreviation gcc := (CvalCompCertBridge.gamma_cc_val engine_bm).

(** ========================================================================= *)
(** Section 1: Expressions and lvalues                                        *)
(** ========================================================================= *)

Theorem rich_eval_expr_sound : forall ge ax site tm mem oc e le m a v,
  wf_actx ax -> wf_temps tm -> wf_rm mem -> OctTypes.wf_oct oc ->
  ctx_ok ge ax e -> gamma_temps tm le -> gamma_rm mem m -> goct oc le ->
  Clight.eval_expr ge e le m a v ->
  rvs (sg_of_type (typeof a)) (fst (fst (rev_expr ax site tm mem oc a)))
    (snd (fst (rev_expr ax site tm mem oc a))) v.
Proof.
  intros ge ax site tm mem oc e le m a v Wax Wt Wm Woc Hctx Gt Gm Goc Ev. unfold rvs.
  exact (rev_expr_sound ge ax site tm mem oc e le m a v Wax Wt Wm Woc Hctx Gt Gm Goc Ev).
Qed.

(** A value whose definedness flag is set is not [Vundef]. *)
Theorem rich_eval_expr_defined : forall ge ax site tm mem oc e le m a v,
  wf_actx ax -> wf_temps tm -> wf_rm mem -> OctTypes.wf_oct oc ->
  ctx_ok ge ax e -> gamma_temps tm le -> gamma_rm mem m -> goct oc le ->
  Clight.eval_expr ge e le m a v ->
  snd (fst (rev_expr ax site tm mem oc a)) = true -> v <> Vundef.
Proof.
  intros ge ax site tm mem oc e le m a v Wax Wt Wm Woc Hctx Gt Gm Goc Ev D.
  pose proof (rev_expr_sound ge ax site tm mem oc e le m a v Wax Wt Wm Woc Hctx Gt Gm Goc Ev) as S.
  rewrite D in S. intros ->. exact S.
Qed.

Theorem rich_eval_lvalue_sound : forall ge ax site tm mem oc e le m a b o bf,
  wf_actx ax -> wf_temps tm -> wf_rm mem -> OctTypes.wf_oct oc ->
  ctx_ok ge ax e -> gamma_temps tm le -> gamma_rm mem m -> goct oc le ->
  Clight.eval_lvalue ge e le m a b o bf ->
  gcv (fst (rev_lval ax site tm mem oc a)) (CvalTypes.CCPtr (Z.pos b) (Ptrofs.unsigned o)).
Proof.
  intros ge ax site tm mem oc e le m a b o bf Wax Wt Wm Woc Hctx Gt Gm Goc Ev.
  exact (proj1 (rev_lval_sound ge ax site tm mem oc e le m a b o bf Wax Wt Wm Woc Hctx Gt Gm Goc Ev)).
Qed.

(** ========================================================================= *)
(** Section 1b: Progress (no alarm implies defined)                           *)
(** ========================================================================= *)

Lemma rcb_cast_def : forall v t1 t2 m v',
  Cop.sem_cast v t1 t2 m = Some v' -> v' <> Vundef -> v <> Vundef.
Proof.
  intros v t1 t2 m v' H Hd E. subst v. apply Hd.
  eapply EvalExprs.sem_cast_undef. exact H.
Qed.

Lemma rcb_binop_alarm_true : forall ge ax site tm mem oc e le m op a1 a2 ty v1 v2 k,
  wf_actx ax -> wf_temps tm -> wf_rm mem -> OctTypes.wf_oct oc ->
  ctx_ok ge ax e -> gamma_temps tm le -> gamma_rm mem m -> goct oc le ->
  Clight.eval_expr ge e le m a1 v1 -> Clight.eval_expr ge e le m a2 v2 ->
  as_find k (snd (rev_expr ax site tm mem oc (Ebinop op a1 a2 ty))) = STTrue ->
  as_find k
    (EvalExprs.binop_alarms site op (typeof a1) (typeof a2)
       (fst (fst (rev ax site tm mem oc a1)))
       (fst (fst (rev ax site tm mem oc a2)))) = STTrue.
Proof.
  intros ge ax site tm mem oc e le m op a1 a2 ty v1 v2 k
    Wax Wt Wm Woc Hctx Gt Gm Goc Hev1 Hev2 H.
  destruct (rev_sound ge ax site tm mem oc e le m Wax Wt Wm Woc Hctx Gt Gm Goc) as [S _].
  destruct (S _ _ Hev1) as [_ W1].
  destruct (S _ _ Hev2) as [_ W2].
  unfold rev_expr in H. cbn [snd] in H.
  apply TransferStmt.ts_guard_alarms_true in H.
  cbn [rev snd] in H.
  apply EvalExprs.al_merge_true in H;
    [| apply EvalExprs.al_merge_wf; assumption | apply EvalExprs.binop_alarms_wf].
  exact (proj2 H).
Qed.

(** Division and modulo (32-bit and 64-bit): when every alarm returned for
    [a1 op a2] is [STTrue], the CompCert operation is defined. *)
Theorem rich_eval_expr_no_alarm_progress_div :
  forall ge ax site tm mem oc e le m op a1 a2 ty v1 v2,
    wf_actx ax -> wf_temps tm -> wf_rm mem -> OctTypes.wf_oct oc ->
    ctx_ok ge ax e -> gamma_temps tm le -> gamma_rm mem m -> goct oc le ->
    op = Odiv \/ op = Omod ->
    Clight.eval_expr ge e le m a1 v1 -> Clight.eval_expr ge e le m a2 v2 ->
    ((exists sg n1 n2,
        classify_binarith (typeof a1) (typeof a2) = bin_case_i sg /\
        sem_cast v1 (typeof a1) (Tint I32 sg noattr) m = Some (Vint n1) /\
        sem_cast v2 (typeof a2) (Tint I32 sg noattr) m = Some (Vint n2)) \/
     (exists sg n1 n2,
        classify_binarith (typeof a1) (typeof a2) = bin_case_l sg /\
        sem_cast v1 (typeof a1) (Tlong sg noattr) m = Some (Vlong n1) /\
        sem_cast v2 (typeof a2) (Tlong sg noattr) m = Some (Vlong n2))) ->
    AlarmsetSpec.as_only_true (snd (rev_expr ax site tm mem oc (Ebinop op a1 a2 ty))) = true ->
    exists v, Clight.eval_expr ge e le m (Ebinop op a1 a2 ty) v.
Proof.
  intros ge ax site tm mem oc e le m op a1 a2 ty v1 v2
    Wax Wt Wm Woc Hctx Gt Gm Goc Hop Hev1 Hev2 Hcase Hal.
  assert (Hk : forall k,
            as_find k
              (EvalExprs.binop_alarms site op (typeof a1) (typeof a2)
                 (fst (fst (rev ax site tm mem oc a1)))
                 (fst (fst (rev ax site tm mem oc a2)))) = STTrue).
  { intros k. eapply rcb_binop_alarm_true; try eassumption.
    apply AlarmsetSpec.as_only_true_find. exact Hal. }
  destruct (rev_sound ge ax site tm mem oc e le m Wax Wt Wm Woc Hctx Gt Gm Goc) as [S _].
  destruct (S _ _ Hev1) as [R1 _].
  destruct (S _ _ Hev2) as [R2 _].
  assert (Hsem : exists v,
            sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = Some v).
  { destruct Hcase as [(sg & n1 & n2 & Hc & C1 & C2) | (sg & n1 & n2 & Hc & C1 & C2)].
    - assert (D1 : v1 <> Vundef) by (eapply rcb_cast_def; [exact C1 | discriminate]).
      assert (D2 : v2 <> Vundef) by (eapply rcb_cast_def; [exact C2 | discriminate]).
      exact (EvalExprs.ev_progress_div_int ge site op (typeof a1) (typeof a2) _ _ v1 v2 m
               sg n1 n2 Hop (proj1 R1) (proj1 R2)
               (EvalExprs.rsound_strong _ _ _ _ R1 D1)
               (EvalExprs.rsound_strong _ _ _ _ R2 D2) Hc C1 C2 (Hk _) (Hk _)).
    - assert (D1 : v1 <> Vundef) by (eapply rcb_cast_def; [exact C1 | discriminate]).
      assert (D2 : v2 <> Vundef) by (eapply rcb_cast_def; [exact C2 | discriminate]).
      exact (EvalExprs.ev_progress_div_long ge site op (typeof a1) (typeof a2) _ _ v1 v2 m
               sg n1 n2 Hop (proj1 R1) (proj1 R2)
               (EvalExprs.rsound_strong _ _ _ _ R1 D1)
               (EvalExprs.rsound_strong _ _ _ _ R2 D2) Hc C1 C2 (Hk _) (Hk _)). }
  destruct Hsem as [v Hv]. exists v. eapply eval_Ebinop; eassumption.
Qed.

(** Shifts (32-bit and 64-bit): when every alarm returned for [a1 op a2] is
    [STTrue], the CompCert shift is defined. *)
Theorem rich_eval_expr_no_alarm_progress_shift :
  forall ge ax site tm mem oc e le m op a1 a2 ty v1 v2,
    wf_actx ax -> wf_temps tm -> wf_rm mem -> OctTypes.wf_oct oc ->
    ctx_ok ge ax e -> gamma_temps tm le -> gamma_rm mem m -> goct oc le ->
    op = Oshl \/ op = Oshr ->
    Clight.eval_expr ge e le m a1 v1 -> Clight.eval_expr ge e le m a2 v2 ->
    ((exists sg i1 i2,
        classify_shift (typeof a1) (typeof a2) = shift_case_ii sg /\
        v1 = Vint i1 /\ v2 = Vint i2) \/
     (exists sg i1 i2,
        classify_shift (typeof a1) (typeof a2) = shift_case_ll sg /\
        v1 = Vlong i1 /\ v2 = Vlong i2)) ->
    AlarmsetSpec.as_only_true (snd (rev_expr ax site tm mem oc (Ebinop op a1 a2 ty))) = true ->
    exists v, Clight.eval_expr ge e le m (Ebinop op a1 a2 ty) v.
Proof.
  intros ge ax site tm mem oc e le m op a1 a2 ty v1 v2
    Wax Wt Wm Woc Hctx Gt Gm Goc Hop Hev1 Hev2 Hcase Hal.
  assert (Hk : forall k,
            as_find k
              (EvalExprs.binop_alarms site op (typeof a1) (typeof a2)
                 (fst (fst (rev ax site tm mem oc a1)))
                 (fst (fst (rev ax site tm mem oc a2)))) = STTrue).
  { intros k. eapply rcb_binop_alarm_true; try eassumption.
    apply AlarmsetSpec.as_only_true_find. exact Hal. }
  destruct (rev_sound ge ax site tm mem oc e le m Wax Wt Wm Woc Hctx Gt Gm Goc) as [S _].
  destruct (S _ _ Hev2) as [R2 _].
  assert (Hsem : exists v,
            sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = Some v).
  { destruct Hcase as [(sg & i1 & i2 & Hc & E1 & E2) | (sg & i1 & i2 & Hc & E1 & E2)];
      subst v1 v2.
    - exact (EvalExprs.ev_progress_shift_int ge site op (typeof a1) (typeof a2) _ _ i1 i2 m
               sg Hop (proj1 R2)
               (EvalExprs.rsound_strong _ _ _ _ R2 ltac:(discriminate)) Hc (Hk _)).
    - exact (EvalExprs.ev_progress_shift_long ge site op (typeof a1) (typeof a2) _ _ i1 i2 m
               sg Hop (proj1 R2)
               (EvalExprs.rsound_strong _ _ _ _ R2 ltac:(discriminate)) Hc (Hk _)). }
  destruct Hsem as [v Hv]. exists v. eapply eval_Ebinop; eassumption.
Qed.

(** Memory loads (any [By_value chunk]): when every alarm returned for [*a1]
    is [STTrue] and [a1] evaluates to an aligned non-wrapping pointer, the
    CompCert load is defined and [*a1] evaluates. *)
Theorem rich_eval_expr_no_alarm_progress_load :
  forall ge ax site tm mem oc e le m a1 ty blk ofs chunk,
    wf_actx ax -> wf_temps tm -> wf_rm mem -> OctTypes.wf_oct oc ->
    ctx_ok ge ax e -> gamma_temps tm le -> gamma_rm mem m -> goct oc le ->
    Clight.eval_expr ge e le m a1 (Vptr blk ofs) ->
    access_mode ty = By_value chunk ->
    (align_chunk chunk | Ptrofs.unsigned ofs) ->
    Ptrofs.unsigned ofs + size_chunk chunk <= Ptrofs.modulus ->
    AlarmsetSpec.as_only_true (snd (rev_expr ax site tm mem oc (Ederef a1 ty))) = true ->
    exists v, Clight.eval_expr ge e le m (Ederef a1 ty) v.
Proof.
  intros ge ax site tm mem oc e le m a1 ty blk ofs chunk
    Wax Wt Wm Woc Hctx Gt Gm Goc Hev Hacc Hal Hno Hot.
  destruct (rev_sound ge ax site tm mem oc e le m Wax Wt Wm Woc Hctx Gt Gm Goc) as [S _].
  destruct (S _ _ Hev) as [R1 W1].
  pose proof (AlarmsetSpec.as_only_true_find _ (alarm_key AKMemoryAccess site) Hot) as H.
  unfold rev_expr in H. cbn [snd] in H.
  apply TransferStmt.ts_guard_alarms_true in H.
  cbn [rev] in H. unfold rread in H. rewrite Hacc in H. cbn [snd] in H.
  apply EvalExprs.al_merge_true in H;
    [| exact W1
     | apply EvalExprs.al_merge_wf; [apply EvalExprs.al1_wf | apply EvalExprs.al_merge_wf; apply EvalExprs.al1_wf]].
  destruct H as [_ H].
  apply EvalExprs.al_merge_true in H;
    [| apply EvalExprs.al1_wf | apply EvalExprs.al_merge_wf; apply EvalExprs.al1_wf].
  destruct H as [H _].
  rewrite EvalExprs.al1_find in H.
  destruct (rm_access_ok (size_chunk chunk) (fst (fst (rev ax site tm mem oc a1))) mem) eqn:Hok;
    [| discriminate H].
  pose proof (EvalExprs.rsound_strong _ _ _ _ R1 ltac:(discriminate)) as Gp.
  pose proof (rm_access_ok_sound (size_chunk chunk) _ mem m blk (Ptrofs.unsigned ofs)
                (proj1 R1) Gm Gp Hok) as Hrp.
  assert (Hva : Mem.valid_access m chunk blk (Ptrofs.unsigned ofs) Readable).
  { split; [| exact Hal].
    intros q Hq. eapply Mem.perm_implies; [apply Hrp; exact Hq | constructor]. }
  destruct (Mem.valid_access_load m chunk blk (Ptrofs.unsigned ofs) Hva) as [v Hv].
  exists v. eapply eval_Elvalue.
  - apply eval_Ederef. exact Hev.
  - eapply deref_loc_value; [exact Hacc |].
    unfold Mem.loadv.
    destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus) as [_ | Hc];
      [exact Hv | contradiction].
Qed.

(** Memory stores (any [By_value chunk]): when the store [AKMemoryAccess]
    alarm at [site + 1] in [rt_stmt cx ch site (Sassign a1 a2) st] is
    [STTrue] and [a1] evaluates to an aligned non-wrapping location, the
    access is valid for writing and [Mem.storev] is defined (and [assign_loc]
    holds when [bf = Full]). *)
Theorem rich_exec_assign_no_alarm_progress :
  forall ge cx ch site a1 a2 st e le m blk ofs bf chunk,
    wf_actx (rc_ax cx) -> wf_rst st -> ctx_ok ge (rc_ax cx) e ->
    gamma_rst st le m ->
    Clight.eval_lvalue ge e le m a1 blk ofs bf ->
    access_mode (typeof a1) = By_value chunk ->
    (align_chunk chunk | Ptrofs.unsigned ofs) ->
    Ptrofs.unsigned ofs + size_chunk chunk <= Ptrofs.modulus ->
    as_find (alarm_key AKMemoryAccess (site + 1))
      (ro_al (rt_stmt cx ch site (Sassign a1 a2) st)) = STTrue ->
    Mem.valid_access m chunk blk (Ptrofs.unsigned ofs) Writable /\
    forall v, exists m',
      Mem.storev chunk m (Vptr blk ofs) v = Some m' /\
      (bf = Full -> assign_loc ge (typeof a1) m blk ofs bf v m').
Proof.
  intros ge cx ch site a1 a2 st e le m blk ofs bf chunk
    Wax Wst Hctx G Hlv Hacc Hal Hno H.
  destruct st as [| tm mem oc]; [contradiction |].
  destruct Wst as (Wt & Wm & Woc). destruct G as (Gt & Gm & Goc).
  cbn [rt_stmt out_norm ro_al rt_assign snd] in H.
  destruct (rev_lval_wf (rc_ax cx) site tm mem oc a1) as [Wp Wal1].
  destruct (rev_expr_wf (rc_ax cx) site tm mem oc a2) as [_ Wal2].
  apply EvalExprs.al_merge_true in H;
    [| exact Wal1 | apply EvalExprs.al_merge_wf; [exact Wal2 | apply EvalExprs.al1_wf]].
  destruct H as [_ H].
  apply EvalExprs.al_merge_true in H; [| exact Wal2 | apply EvalExprs.al1_wf].
  destruct H as [_ H].
  rewrite EvalExprs.al1_find, Hacc in H.
  destruct (rm_access_ok (size_chunk chunk) (fst (rev_lval (rc_ax cx) site tm mem oc a1)) mem) eqn:Hok;
    [| discriminate H].
  destruct (rev_lval_sound ge (rc_ax cx) site tm mem oc e le m a1 blk ofs bf
              Wax Wt Wm Woc Hctx Gt Gm Goc Hlv) as [Gp _].
  pose proof (rm_access_ok_sound (size_chunk chunk) _ mem m blk (Ptrofs.unsigned ofs)
                Wp Gm Gp Hok) as Hrp.
  assert (Hva : Mem.valid_access m chunk blk (Ptrofs.unsigned ofs) Writable)
    by (split; [exact Hrp | exact Hal]).
  split; [exact Hva |].
  intros v.
  destruct (Mem.valid_access_store m chunk blk (Ptrofs.unsigned ofs) v Hva) as [m' Hm'].
  assert (Hsv : Mem.storev chunk m (Vptr blk ofs) v = Some m').
  { cbn [Mem.storev].
    destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus) as [_ | Hc];
      [exact Hm' | contradiction]. }
  exists m'. split; [exact Hsv |].
  intros ->. eapply assign_loc_value; eassumption.
Qed.

(** The same store progress theorem with [as_only_true] on the statement alarms. *)
Theorem rich_exec_assign_only_true_progress :
  forall ge cx ch site a1 a2 st e le m blk ofs bf chunk,
    wf_actx (rc_ax cx) -> wf_rst st -> ctx_ok ge (rc_ax cx) e ->
    gamma_rst st le m ->
    Clight.eval_lvalue ge e le m a1 blk ofs bf ->
    access_mode (typeof a1) = By_value chunk ->
    (align_chunk chunk | Ptrofs.unsigned ofs) ->
    Ptrofs.unsigned ofs + size_chunk chunk <= Ptrofs.modulus ->
    AlarmsetSpec.as_only_true (ro_al (rt_stmt cx ch site (Sassign a1 a2) st)) = true ->
    Mem.valid_access m chunk blk (Ptrofs.unsigned ofs) Writable /\
    forall v, exists m',
      Mem.storev chunk m (Vptr blk ofs) v = Some m' /\
      (bf = Full -> assign_loc ge (typeof a1) m blk ofs bf v m').
Proof.
  intros ge cx ch site a1 a2 st e le m blk ofs bf chunk
    Wax Wst Hctx G Hlv Hacc Hal Hno Hot.
  eapply rich_exec_assign_no_alarm_progress; try eassumption.
  apply AlarmsetSpec.as_only_true_find. exact Hot.
Qed.

(** ========================================================================= *)
(** Section 2: Statements                                                     *)
(** ========================================================================= *)

Theorem rich_exec_stmt_sound : forall ge cx ch s site st e le m t le' m' out,
  wf_actx (rc_ax cx) -> ch_wf ch -> ch_sound ge ch ->
  funcs_ok ge (cf_funcs (rc_cfg cx)) -> wf_rst st ->
  ctx_ok ge (rc_ax cx) e -> noshadow (cf_funcs (rc_cfg cx)) e ->
  ClightBigstep.exec_stmt function_entry2 ge e le m s t le' m' out ->
  gamma_rst st le m ->
  out_ok (rc_ret cx) (rt_stmt cx ch site s st) le' m' out.
Proof.
  intros ge cx ch s site st e le m t le' m' out Wax Cw Cs Fo W Hc Hn Ex G.
  destruct (rt_stmt_ok ge cx ch Wax Cw s site st W) as [_ S].
  exact (S Cs Fo e le m t le' m' out Hc Hn Ex G).
Qed.

Theorem rich_exec_stmt_wf : forall cx ch s site st,
  wf_actx (rc_ax cx) -> ch_wf ch -> wf_rst st -> wf_rout (rt_stmt cx ch site s st).
Proof.
  intros cx ch s site st Wax Cw W.
  exact (proj1 (rt_stmt_ok dummy_ge cx ch Wax Cw s site st W)).
Qed.

(** ========================================================================= *)
(** Section 3: Function calls and whole programs                              *)
(** ========================================================================= *)

(** The fuel-bounded interprocedural analysis against [eval_funcall]. *)
Theorem rich_eval_funcall_sound : forall ge cfg n f avs mem m vargs t m' vres,
  cfg_ok ge cfg -> wf_rm mem -> gamma_rm mem m ->
  args_ok (type_of_params (fn_params f)) avs vargs ->
  ClightBigstep.eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
  gamma_rm (fst (fst (rt_fun cfg n f avs mem))) m' /\
  rvs (sg_of_type (fn_return f)) (fst (snd (fst (rt_fun cfg n f avs mem))))
    (snd (snd (fst (rt_fun cfg n f avs mem)))) vres.
Proof.
  intros ge cfg n f avs mem m vargs t m' vres Hc W G Ha Ev.
  exact (rt_fun_sound ge cfg n Hc f avs mem m vargs t m' vres W G Ha Ev).
Qed.

(** Integer arguments within their declared intervals satisfy [args_ok]. *)
Fixpoint ints_in (tys : list type) (args : list (Z * Z)) (vs : list val) : Prop :=
  match tys, args, vs with
  | [], [], [] => True
  | ty :: tys', a :: args', Vint i :: vs' =>
      fst a <= (if sg_of_type ty then Int.signed i else Int.unsigned i) <= snd a /\
      ints_in tys' args' vs'
  | _, _, _ => False
  end.

Theorem rich_args_ok : forall tys args vs,
  ints_in tys args vs -> args_ok tys (rich_args args) vs.
Proof.
  induction tys as [| ty tys IH]; intros [| a args] [| v vs] H; cbn [ints_in] in H;
    try contradiction; cbn [rich_args map args_ok fst snd]; [exact I|].
  destruct v as [| i | | | |]; try contradiction. destruct H as [H1 H2].
  split; [|split; [|apply IH; exact H2]].
  - unfold EngineApi.api_cv_range. apply TransferStmt.ts_guard_cval_wf.
  - unfold rvs. apply ClightBridge.cb_cv_range_int. exact H1.
Qed.

(** Analysis of one function of a program denoted by [rp], from a memory
    whose next block is the one that follows the global definitions. *)
Theorem rich_analyze_sound : forall rq rp p fid args f m vargs t m' vres,
  rich_program_of rp p ->
  fe_find (Z.to_pos fid) (rich_funcs rp) = Some f ->
  Mem.nextblock m = rich_next (rich_funcs rp) ->
  args_ok (type_of_params (fn_params f)) (rich_args args) vargs ->
  ClightBigstep.eval_funcall function_entry2 (globalenv p) m (Internal f) vargs t m' vres ->
  gamma_rm (fst (fst (rich_analyze rq rp fid args))) m' /\
  rvs (sg_of_type (fn_return f)) (rich_ret_cval (rich_analyze rq rp fid args))
    (rich_ret_defined (rich_analyze rq rp fid args)) vres.
Proof.
  intros rq rp p fid args f m vargs t m' vres Hp Hf Hnb Ha Ev.
  unfold rich_analyze, rich_ret_cval, rich_ret_defined.
  destruct (rich_cenv rp) as [ce|] eqn:Ce; [|apply fun_fallback_ok].
  destruct (norepet_b (map fst (rich_funcs rp))) eqn:Nr; [|apply fun_fallback_ok].
  rewrite Hf.
  apply (rt_fun_sound (globalenv p) _ _ (rich_cfg_ok rq rp ce p Hp Ce Nr) f _ _ m vargs t
           m' vres); [constructor | | exact Ha | exact Ev].
  split; [exact Hnb | intros b rb []].
Qed.

Lemma rich_init_next : forall rp p m0,
  rich_program_of rp p -> Genv.init_mem p = Some m0 ->
  Mem.nextblock m0 = rich_next (rich_funcs rp).
Proof.
  intros rp p m0 (_ & Hd & _) Hi.
  rewrite <- (Genv.init_mem_genv_next p Hi). unfold Genv.globalenv.
  rewrite Genv.genv_next_add_globals. cbn [AST.prog_defs program_of_program].
  rewrite Hd. cbn [Genv.genv_next Genv.empty_genv]. apply rich_next_advance.
Qed.

(** Whole programs: the exit code of every terminating execution belongs
    to the result of the analysis of [main]. *)
Theorem rich_main_sound : forall rq rp p t r,
  rich_program_of rp p ->
  ClightBigstep.bigstep_program_terminates function_entry2 p t r ->
  gcc true (rich_ret_cval (rich_main rq rp)) (Vint r) /\
  rich_no_return (rich_main rq rp) = false.
Proof.
  intros rq rp p t r Hp H.
  inversion H as [b f m0 m1 t0 r0 ge0 Him Hs Hfp Hty Hev]; subst.
  assert (K : gamma_rm (fst (fst (rich_main rq rp))) m1 /\
              rvs true (rich_ret_cval (rich_main rq rp))
                (rich_ret_defined (rich_main rq rp)) (Vint r)).
  { unfold rich_main.
    destruct (fe_find (Z.to_pos (rp_main rp)) (rich_funcs rp)) as [f'|] eqn:Ff.
    2:{ unfold rich_analyze, rich_ret_cval, rich_ret_defined. rewrite Ff.
        destruct (rich_cenv rp); [destruct (norepet_b _)|]; apply fun_fallback_ok. }
    destruct (norepet_b (map fst (rich_funcs rp))) eqn:Nr.
    2:{ unfold rich_analyze, rich_ret_cval, rich_ret_defined. rewrite Nr.
        destruct (rich_cenv rp); apply fun_fallback_ok. }
    destruct (rich_funcs_ok rp p Hp Nr _ _ Ff) as (b' & Hs' & Hfp').
    pose proof Hp as (_ & _ & Hm). subst ge0. rewrite Hm in Hs.
    assert (b' = b) by congruence. subst b'.
    assert (f = Internal f') by congruence. subst f.
    cbn [type_of_fundef] in Hty. unfold type_of_function in Hty.
    injection Hty as E1 E2 E3.
    pose proof (rich_analyze_sound rq rp p (rp_main rp) [] f' m0 [] t m1 (Vint r) Hp Ff
                  (rich_init_next rp p m0 Hp Him)) as S.
    rewrite E1, E2 in S. exact (S I Hev). }
  destruct K as [Gm Gv]. split.
  - unfold rvs in Gv. destruct (rich_ret_defined (rich_main rq rp)); [exact Gv|].
    destruct Gv as [X | X]; [discriminate X | exact X].
  - unfold rich_no_return. destruct (fst (fst (rich_main rq rp))); [contradiction| |];
      reflexivity.
Qed.

(** The same statement on the observable summary: the reported bounds
    contain the exit code. *)
Theorem rich_main_obs_sound : forall rq rp p t r,
  rich_program_of rp p ->
  ClightBigstep.bigstep_program_terminates function_entry2 p t r ->
  EngineApi.ob_kind (rich_ret_obs true (rich_main rq rp)) <> EngineApi.VKBottom /\
  (EngineApi.ob_kind (rich_ret_obs true (rich_main rq rp)) = EngineApi.VKInt ->
   IvalSpec.bound_le (EngineApi.ob_lo (rich_ret_obs true (rich_main rq rp))) (Int.signed r) /\
   IvalSpec.bound_ge (EngineApi.ob_hi (rich_ret_obs true (rich_main rq rp))) (Int.signed r)).
Proof.
  intros rq rp p t r Hp H.
  destruct (rich_main_sound rq rp p t r Hp H) as [G Hn].
  exact (rich_ret_obs_int_sound true (rich_main rq rp) r Hn G).
Qed.
