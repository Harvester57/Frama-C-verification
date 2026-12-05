(** * ClightBridge: end-to-end theorems against upstream CompCert Clight

    The headline results of [EngineVerified], stated for the concrete
    evaluator [EvalExprs.engine_eval_ops] directly against upstream CompCert
    3.18 [Clight.eval_expr], [Clight.eval_lvalue], [Cop.sem_cast],
    [Cop.bool_val] and [ClightBigstep.exec_stmt] (zero manual mirrors):

    - Section 1: expression, lvalue, cast and condition soundness, and
      definedness;
    - Section 2: progress ("no alarm implies defined") for division, modulo,
      shifts and 32-bit loads (the progress theorem for stores is in
      Section 5);
    - Section 3: statement soundness for every [Clight.statement] and its
      per-outcome corollaries;
    - Section 4: the loop invariant contains every loop-head state of
      [Sloop], for any number of concrete iterations;
    - Section 5: alarm accounting ([ts_as_join] is [AlarmsetSpec.as_union])
      and the Zero-Alarm Safety Corollary;
    - Section 6: concretization of the plain-data initial states of
      [EngineApi] and a non-vacuity witness with a real CompCert memory.

    What the alarm theorems claim (and do not claim).  [ClightBigstep]
    derivations exist only for terminating executions without undefined
    behaviour, so statement-level theorems are containment results.  The
    zero-alarm premise adds: (1) the analysis did not use the top fallback
    of an unsupported statement ([Scall], [Sbuiltin], [Sswitch], [Sgoto]) on
    any abstractly reachable path, (2) every expression evaluated by the
    analysis returned an all-[STTrue] alarm set, hence (3) every value
    assigned, stored or returned is defined, and (4) the progress theorems
    of Section 2 apply to the guarded operations.  It does NOT exclude the
    top loop invariant of an exhausted fixpoint fuel (a loop whose body
    raises no alarm from [abs_top] keeps an empty alarm set; such a body
    performs no assignment, since every assignment from a top memory raises
    the write alarm).  Writes are covered: an assignment raises the
    [AKMemoryAccess] alarm of its site unless its target is surely valid
    for writing ([TransferStmt.ts_write_status]), and
    [exec_assign_clight_no_alarm_progress] (Section 5) turns the absence of
    that alarm into a defined [Mem.storev]. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From OffsetmapVerified Require Import OffsetmapCompCertBridge.
From CvalueVerified Require CvalTypes CvalApi CvalSpec CvalCompCertBridge.
From ModelVerified Require Import ModelTypes.
From ModelVerified Require ModelCompCertBridge LmapModel LmapBitwise LocationsSpec.
From OffsetmapVerified Require TrOffset VOrUninit.
From IvalVerified Require IvalSpec.
From CvalueVerified Require IvalUnified.
From EngineVerified Require Import EngineTypes TransferStmt.
From EngineVerified Require AlarmsetSpec EvalExprs EngineApi.

Import ListNotations.
Open Scope Z_scope.

Local Abbreviation eops := EvalExprs.engine_eval_ops.
Local Abbreviation gops := (ts_guard_ops EvalExprs.engine_eval_ops).
Local Abbreviation gcc := (CvalCompCertBridge.gamma_cc_val engine_bm).
Local Abbreviation only_true := AlarmsetSpec.as_only_true.

(** ========================================================================= *)
(** Section 1: Expressions, lvalues, casts and conditions                     *)
(** ========================================================================= *)

(** Soundness of the abstract evaluation against [Clight.eval_expr]: the
    concrete value is [Vundef] (the content of an uninitialized temporary
    or memory cell, which Clight reads and copies without getting stuck) or
    belongs to the CompCert concretization of the abstract result, read at
    the signedness of the type of the expression. *)
Theorem eval_expr_clight_sound : forall ge ax site st e le m a v,
  wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
  gamma_state ax st (mk_conc e le m) ->
  Clight.eval_expr ge e le m a v ->
  CvalTypes.wf_cval engine_sc (fst (ev_expr eops ax site a st)) /\
  wf_alarmset (snd (ev_expr eops ax site a st)) /\
  (v = Vundef \/
   CvalCompCertBridge.gamma_cc_val engine_bm (sg_of_type (typeof a))
     (fst (ev_expr eops ax site a st)) v).
Proof. exact EvalExprs.engine_ev_expr_sound. Qed.

(** Definedness: when the [AKInitialization] alarm of the site is [STTrue],
    the value is not [Vundef]. *)
Theorem eval_expr_clight_defined : forall ge ax site st e le m a v,
  wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
  gamma_state ax st (mk_conc e le m) ->
  Clight.eval_expr ge e le m a v ->
  as_find (alarm_key AKInitialization site) (snd (ev_expr eops ax site a st)) = STTrue ->
  v <> Vundef.
Proof. exact EvalExprs.engine_ev_expr_defined. Qed.

Theorem eval_expr_clight_sound_defined : forall ge ax site st e le m a v,
  wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
  gamma_state ax st (mk_conc e le m) ->
  Clight.eval_expr ge e le m a v ->
  as_find (alarm_key AKInitialization site) (snd (ev_expr eops ax site a st)) = STTrue ->
  CvalCompCertBridge.gamma_cc_val engine_bm (sg_of_type (typeof a))
    (fst (ev_expr eops ax site a st)) v.
Proof.
  intros ge ax site st e le m a v Wax Wst Hctx G Hev Hal.
  destruct (eval_expr_clight_sound ge ax site st e le m a v Wax Wst Hctx G Hev)
    as (_ & _ & [Hu | Hg]); [| exact Hg].
  exfalso.
  exact (eval_expr_clight_defined ge ax site st e le m a v Wax Wst Hctx G Hev Hal Hu).
Qed.

(** Lvalues: the concrete location (block, byte offset) belongs to the
    abstract location (base [Z.pos blk], bit offset). *)
Theorem eval_lvalue_clight_sound : forall ge ax site st e le m a blk ofs bf,
  wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
  gamma_state ax st (mk_conc e le m) ->
  Clight.eval_lvalue ge e le m a blk ofs bf ->
  wf_loc (fst (ev_lvalue eops ax site a st)) /\
  wf_alarmset (snd (ev_lvalue eops ax site a st)) /\
  gamma_loc (fst (ev_lvalue eops ax site a st)) (Z.pos blk) (8 * Ptrofs.unsigned ofs).
Proof. exact EvalExprs.engine_ev_lvalue_sound. Qed.

(** Casts against [Cop.sem_cast]. *)
Theorem sem_cast_clight_sound : forall ax site t1 t2 cv v v' m,
  wf_actx ax -> CvalTypes.wf_cval engine_sc cv ->
  (v = Vundef \/ CvalCompCertBridge.gamma_cc_val engine_bm (sg_of_type t1) cv v) ->
  Cop.sem_cast v t1 t2 m = Some v' ->
  CvalTypes.wf_cval engine_sc (fst (ev_cast eops ax site t1 t2 cv)) /\
  wf_alarmset (snd (ev_cast eops ax site t1 t2 cv)) /\
  (v' = Vundef \/
   CvalCompCertBridge.gamma_cc_val engine_bm (sg_of_type t2)
     (fst (ev_cast eops ax site t1 t2 cv)) v').
Proof. exact EvalExprs.engine_ev_cast_sound. Qed.

(** Backward reduction against [Cop.bool_val]: the state reduced by the
    truth value of the condition still contains the concrete state. *)
Theorem bool_val_clight_reduce_sound : forall ge ax st e le m a v b,
  wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
  gamma_state ax st (mk_conc e le m) ->
  Clight.eval_expr ge e le m a v ->
  Cop.bool_val v (typeof a) m = Some b ->
  wf_state ax (ev_reduce eops ax b a st) /\
  gamma_state ax (ev_reduce eops ax b a st) (mk_conc e le m).
Proof. exact EvalExprs.engine_ev_reduce_sound. Qed.

(** ========================================================================= *)
(** Section 2: Progress (no alarm implies defined)                            *)
(** ========================================================================= *)

Lemma cb_res_ok : forall ge ax site tm mem al e le m a v,
  wf_actx ax -> wf_state ax (ASState tm mem al) -> ctx_ok ge ax e ->
  gamma_state ax (ASState tm mem al) (mk_conc e le m) ->
  Clight.eval_expr ge e le m a v ->
  EvalExprs.res_ok (sg_of_type (typeof a)) (EvalExprs.ev_i ax site tm mem a) v.
Proof.
  intros ge ax site tm mem al e le m a v Wax (Wt & Wm & _) Hctx (Gt & Gm) Hev.
  exact (proj1 (EvalExprs.ev_i_sound ge ax site tm mem e le m Wax Wt Wm Hctx Gt Gm) a v Hev).
Qed.

Lemma cb_cast_def : forall v t1 t2 m v',
  Cop.sem_cast v t1 t2 m = Some v' -> v' <> Vundef -> v <> Vundef.
Proof.
  intros v t1 t2 m v' H Hd E. subst v. apply Hd.
  eapply EvalExprs.sem_cast_undef. exact H.
Qed.

(** The alarms of a binary operation are part of the alarms returned for
    the whole expression. *)
Lemma cb_binop_alarm_true : forall ge ax site tm mem al e le m op a1 a2 ty v1 v2 k,
  wf_actx ax -> wf_state ax (ASState tm mem al) -> ctx_ok ge ax e ->
  gamma_state ax (ASState tm mem al) (mk_conc e le m) ->
  Clight.eval_expr ge e le m a1 v1 -> Clight.eval_expr ge e le m a2 v2 ->
  as_find k (snd (ev_expr eops ax site (Ebinop op a1 a2 ty) (ASState tm mem al))) = STTrue ->
  as_find k
    (EvalExprs.binop_alarms site op (typeof a1) (typeof a2)
       (fst (ev_expr eops ax site a1 (ASState tm mem al)))
       (fst (ev_expr eops ax site a2 (ASState tm mem al)))) = STTrue.
Proof.
  intros ge ax site tm mem al e le m op a1 a2 ty v1 v2 k Wax Wst Hctx G Hev1 Hev2 H.
  destruct (cb_res_ok ge ax site tm mem al e le m a1 v1 Wax Wst Hctx G Hev1) as [_ W1].
  destruct (cb_res_ok ge ax site tm mem al e le m a2 v2 Wax Wst Hctx G Hev2) as [_ W2].
  cbn [ev_expr EvalExprs.engine_eval_ops EvalExprs.engine_ev_expr fst snd] in *.
  cbn [EvalExprs.ev_i fst snd] in H.
  apply EvalExprs.al_merge_true in H;
    [| apply EvalExprs.al1_wf
     | apply EvalExprs.al_merge_wf;
       [apply EvalExprs.al_merge_wf; assumption | apply EvalExprs.binop_alarms_wf]].
  destruct H as [_ H].
  apply EvalExprs.al_merge_true in H;
    [| apply EvalExprs.al_merge_wf; assumption | apply EvalExprs.binop_alarms_wf].
  exact (proj2 H).
Qed.

(** Division and modulo.  When every alarm returned for [a1 op a2] is
    [STTrue] and the operands evaluate to integers of the arithmetic type
    selected by [Cop.classify_binarith] (32-bit or 64-bit), the CompCert
    operation is defined: the expression evaluates.  (The alarms say
    nothing about operands that are [Vundef] or pointers; the cast premises
    exclude them.) *)
Theorem eval_expr_clight_no_alarm_progress_div :
  forall ge ax site st e le m op a1 a2 ty v1 v2,
    wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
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
    AlarmsetSpec.as_only_true (snd (ev_expr eops ax site (Ebinop op a1 a2 ty) st)) = true ->
    exists v, Clight.eval_expr ge e le m (Ebinop op a1 a2 ty) v.
Proof.
  intros ge ax site st e le m op a1 a2 ty v1 v2 Wax Wst Hctx G Hop Hev1 Hev2 Hcase Hal.
  destruct st as [| tm mem al]; [contradiction |].
  assert (Hk : forall k,
            as_find k
              (EvalExprs.binop_alarms site op (typeof a1) (typeof a2)
                 (fst (ev_expr eops ax site a1 (ASState tm mem al)))
                 (fst (ev_expr eops ax site a2 (ASState tm mem al)))) = STTrue).
  { intros k. eapply cb_binop_alarm_true; try eassumption.
    apply AlarmsetSpec.as_only_true_find. exact Hal. }
  destruct (cb_res_ok ge ax site tm mem al e le m a1 v1 Wax Wst Hctx G Hev1) as [R1 _].
  destruct (cb_res_ok ge ax site tm mem al e le m a2 v2 Wax Wst Hctx G Hev2) as [R2 _].
  cbn [ev_expr EvalExprs.engine_eval_ops EvalExprs.engine_ev_expr fst snd] in Hk.
  assert (Hsem : exists v,
            sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = Some v).
  { destruct Hcase as [(sg & n1 & n2 & Hc & C1 & C2) | (sg & n1 & n2 & Hc & C1 & C2)].
    - assert (D1 : v1 <> Vundef) by (eapply cb_cast_def; [exact C1 | discriminate]).
      assert (D2 : v2 <> Vundef) by (eapply cb_cast_def; [exact C2 | discriminate]).
      exact (EvalExprs.ev_progress_div_int ge site op (typeof a1) (typeof a2) _ _ v1 v2 m
               sg n1 n2 Hop (proj1 R1) (proj1 R2)
               (EvalExprs.rsound_strong _ _ _ _ R1 D1)
               (EvalExprs.rsound_strong _ _ _ _ R2 D2) Hc C1 C2 (Hk _) (Hk _)).
    - assert (D1 : v1 <> Vundef) by (eapply cb_cast_def; [exact C1 | discriminate]).
      assert (D2 : v2 <> Vundef) by (eapply cb_cast_def; [exact C2 | discriminate]).
      exact (EvalExprs.ev_progress_div_long ge site op (typeof a1) (typeof a2) _ _ v1 v2 m
               sg n1 n2 Hop (proj1 R1) (proj1 R2)
               (EvalExprs.rsound_strong _ _ _ _ R1 D1)
               (EvalExprs.rsound_strong _ _ _ _ R2 D2) Hc C1 C2 (Hk _) (Hk _)). }
  destruct Hsem as [v Hv]. exists v. eapply eval_Ebinop; eassumption.
Qed.

(** Shifts whose two operands have the same width (the [shift_case_ii] and
    [shift_case_ll] cases of [Cop.classify_shift]). *)
Theorem eval_expr_clight_no_alarm_progress_shift :
  forall ge ax site st e le m op a1 a2 ty v1 v2,
    wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    op = Oshl \/ op = Oshr ->
    Clight.eval_expr ge e le m a1 v1 -> Clight.eval_expr ge e le m a2 v2 ->
    ((exists sg i1 i2,
        classify_shift (typeof a1) (typeof a2) = shift_case_ii sg /\
        v1 = Vint i1 /\ v2 = Vint i2) \/
     (exists sg i1 i2,
        classify_shift (typeof a1) (typeof a2) = shift_case_ll sg /\
        v1 = Vlong i1 /\ v2 = Vlong i2)) ->
    AlarmsetSpec.as_only_true (snd (ev_expr eops ax site (Ebinop op a1 a2 ty) st)) = true ->
    exists v, Clight.eval_expr ge e le m (Ebinop op a1 a2 ty) v.
Proof.
  intros ge ax site st e le m op a1 a2 ty v1 v2 Wax Wst Hctx G Hop Hev1 Hev2 Hcase Hal.
  destruct st as [| tm mem al]; [contradiction |].
  assert (Hk : forall k,
            as_find k
              (EvalExprs.binop_alarms site op (typeof a1) (typeof a2)
                 (fst (ev_expr eops ax site a1 (ASState tm mem al)))
                 (fst (ev_expr eops ax site a2 (ASState tm mem al)))) = STTrue).
  { intros k. eapply cb_binop_alarm_true; try eassumption.
    apply AlarmsetSpec.as_only_true_find. exact Hal. }
  destruct (cb_res_ok ge ax site tm mem al e le m a2 v2 Wax Wst Hctx G Hev2) as [R2 _].
  cbn [ev_expr EvalExprs.engine_eval_ops EvalExprs.engine_ev_expr fst snd] in Hk.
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

(** Loads of 32-bit integers.  When every alarm returned for [*a1] is
    [STTrue], the abstract memory is not [MTop] (the top memory describes
    memories that do not match the base environment), and [a1] evaluates
    to an aligned pointer into a valid block whose 4-byte range does not
    wrap around the address space (the side condition of CompCert's
    [Mem.loadv]), the load is defined: the dereference evaluates. *)
Theorem eval_expr_clight_no_alarm_progress_read_int32 :
  forall ge ax site st e le m a1 ty blk ofs,
    wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    as_mem st <> MTop ->
    Clight.eval_expr ge e le m a1 (Vptr blk ofs) ->
    Mem.valid_block m blk ->
    access_mode ty = By_value Mint32 ->
    (align_chunk Mint32 | Ptrofs.unsigned ofs) ->
    Ptrofs.unsigned ofs + size_chunk Mint32 <= Ptrofs.modulus ->
    AlarmsetSpec.as_only_true (snd (ev_expr eops ax site (Ederef a1 ty) st)) = true ->
    exists v, Clight.eval_expr ge e le m (Ederef a1 ty) v.
Proof.
  intros ge ax site st e le m a1 ty blk ofs Wax Wst Hctx G Hnt Hev Hvb Hacc Hal Hno Hot.
  destruct st as [| tm mem al]; [contradiction |].
  destruct (cb_res_ok ge ax site tm mem al e le m a1 _ Wax Wst Hctx G Hev) as [R1 W1].
  pose proof (AlarmsetSpec.as_only_true_find _ (alarm_key AKMemoryAccess site) Hot) as H.
  cbn [ev_expr EvalExprs.engine_eval_ops EvalExprs.engine_ev_expr fst snd] in H.
  assert (Wrd : wf_alarmset
            (snd (EvalExprs.ev_i ax site tm mem (Ederef a1 ty)))).
  { cbn [EvalExprs.ev_i]. unfold EvalExprs.ev_read. rewrite Hacc.
    cbn [EvalExprs.chunk_info snd].
    apply EvalExprs.al_merge_wf; [exact W1 | apply EvalExprs.al1_wf]. }
  apply EvalExprs.al_merge_true in H; [| apply EvalExprs.al1_wf | exact Wrd].
  destruct H as [_ H]. cbn [EvalExprs.ev_i] in H.
  destruct G as [_ Gm]. cbn [as_mem] in Hnt. cbn [cc_mem] in Gm.
  assert (Hcs : exists cs,
            ModelCompCertBridge.match_env (ax_menv ax) m cs /\ live_all m cs).
  { unfold gamma_mem in Gm. destruct mem as [| | mm]; [| congruence |];
      destruct Gm as (cs & _ & Me & Hl & _); exists cs; split; assumption. }
  destruct Hcs as (cs & Me & Hl).
  assert (Hlive : cs_live cs (Z.pos blk) = true)
    by (apply Hl; [lia | exact Hvb]).
  pose proof (EvalExprs.rsound_strong _ _ _ _ R1 ltac:(discriminate)) as Gp.
  destruct (EvalExprs.ev_progress_read_int32 ax site mem ty _ _ m blk
              (Ptrofs.unsigned ofs) cs Hacc (proj1 R1) W1 Gp Me Hlive Hal H) as [v Hv].
  exists v. eapply eval_Elvalue.
  - apply eval_Ederef. exact Hev.
  - eapply deref_loc_value; [exact Hacc |].
    unfold Mem.loadv.
    destruct (zle (Ptrofs.unsigned ofs + size_chunk Mint32) Ptrofs.modulus) as [_ | Hc];
      [exact Hv | contradiction].
Qed.

(** ========================================================================= *)
(** Section 3: Statements                                                     *)
(** ========================================================================= *)

(** Statement soundness against upstream [ClightBigstep.exec_stmt], for
    every [Clight.statement] ([Scall], [Sbuiltin], [Sswitch] and [Sgoto]
    are covered by the sound top fallback) and every [function_entry]
    relation [fe]: every terminating execution without undefined
    behaviour, started in a state described by [st], ends in a state
    described by the channel of its outcome. *)
Theorem exec_stmt_clight_sound :
  forall fe ge ax hints wfuel nfuel s st e le m t le' m' out,
    wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    gamma_out ax (analyze_stmt eops ax hints wfuel nfuel s st) out (mk_conc e le' m').
Proof.
  intros fe ge ax hints wfuel nfuel s st e le m t le' m' out Wax Hctx Wst G Hex.
  eapply analyze_stmt_sound; try eassumption.
  exact EvalExprs.engine_eval_ops_sound.
Qed.

(** The same at an arbitrary alarm site. *)
Theorem exec_stmt_clight_transfer_sound :
  forall fe ge ax hints wfuel nfuel site s st e le m t le' m' out,
    wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    gamma_out ax (transfer_stmt eops ax hints wfuel nfuel site s st) out
      (mk_conc e le' m').
Proof.
  intros fe ge ax hints wfuel nfuel site s st e le m t le' m' out Wax Hctx Wst G Hex.
  eapply transfer_stmt_exec_sound; try eassumption.
  exact EvalExprs.engine_eval_ops_sound.
Qed.

Theorem exec_stmt_clight_normal_sound :
  forall fe ge ax hints wfuel nfuel s st e le m t le' m',
    wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' Out_normal ->
    gamma_state ax (ao_normal (analyze_stmt eops ax hints wfuel nfuel s st))
      (mk_conc e le' m').
Proof.
  intros fe ge ax hints wfuel nfuel s st e le m t le' m' Wax Hctx Wst G Hex.
  exact (exec_stmt_clight_sound fe ge ax hints wfuel nfuel s st e le m t le' m'
           Out_normal Wax Hctx Wst G Hex).
Qed.

Theorem exec_stmt_clight_break_sound :
  forall fe ge ax hints wfuel nfuel s st e le m t le' m',
    wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' Out_break ->
    gamma_state ax (ao_break (analyze_stmt eops ax hints wfuel nfuel s st))
      (mk_conc e le' m').
Proof.
  intros fe ge ax hints wfuel nfuel s st e le m t le' m' Wax Hctx Wst G Hex.
  exact (exec_stmt_clight_sound fe ge ax hints wfuel nfuel s st e le m t le' m'
           Out_break Wax Hctx Wst G Hex).
Qed.

Theorem exec_stmt_clight_continue_sound :
  forall fe ge ax hints wfuel nfuel s st e le m t le' m',
    wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' Out_continue ->
    gamma_state ax (ao_continue (analyze_stmt eops ax hints wfuel nfuel s st))
      (mk_conc e le' m').
Proof.
  intros fe ge ax hints wfuel nfuel s st e le m t le' m' Wax Hctx Wst G Hex.
  exact (exec_stmt_clight_sound fe ge ax hints wfuel nfuel s st e le m t le' m'
           Out_continue Wax Hctx Wst G Hex).
Qed.

Theorem exec_stmt_clight_return_sound :
  forall fe ge ax hints wfuel nfuel s st e le m t le' m' ov,
    wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' (Out_return ov) ->
    gamma_state ax (ao_return (analyze_stmt eops ax hints wfuel nfuel s st))
      (mk_conc e le' m').
Proof.
  intros fe ge ax hints wfuel nfuel s st e le m t le' m' ov Wax Hctx Wst G Hex.
  exact (exec_stmt_clight_sound fe ge ax hints wfuel nfuel s st e le m t le' m'
           (Out_return ov) Wax Hctx Wst G Hex).
Qed.

(** A bottom channel is unreachable: no execution ends with that outcome. *)
Theorem exec_stmt_clight_bottom_unreachable :
  forall fe ge ax hints wfuel nfuel s st e le m t le' m' out,
    wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    out_channel (analyze_stmt eops ax hints wfuel nfuel s st) out = ASBottom ->
    ~ ClightBigstep.exec_stmt fe ge e le m s t le' m' out.
Proof.
  intros fe ge ax hints wfuel nfuel s st e le m t le' m' out Wax Hctx Wst G Hb Hex.
  pose proof (exec_stmt_clight_sound fe ge ax hints wfuel nfuel s st e le m t le' m'
                out Wax Hctx Wst G Hex) as Go.
  unfold gamma_out in Go. rewrite Hb in Go. exact Go.
Qed.

(** ========================================================================= *)
(** Section 4: Loop iterations                                                *)
(** ========================================================================= *)

(** One concrete iteration of [Sloop s1 s2] from loop head to loop head, as
    in [ClightBigstep.exec_Sloop_loop]: [s1] ends normally or by
    [continue], then [s2] ends normally.  The local environment is
    unchanged. *)
Definition sloop_iter
  (fe : genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop)
  (ge : genv) (s1 s2 : statement)
  (c c' : conc_state) : Prop :=
  cc_env c' = cc_env c /\
  exists t1 le1 m1 out1 t2,
    ClightBigstep.exec_stmt fe ge (cc_env c) (cc_temps c) (cc_mem c) s1 t1 le1 m1 out1 /\
    out_normal_or_continue out1 /\
    ClightBigstep.exec_stmt fe ge (cc_env c) le1 m1 s2 t2 (cc_temps c') (cc_mem c')
      Out_normal.

(** Inductive prefixpoint soundness for Clight loops: for any number [n]
    of concrete iterations from a state described by the loop entry state,
    the loop-head state belongs to the invariant computed by the engine
    for that loop ([ts_loop_inv], built on [fixpoint_loop]). *)
Theorem sloop_iterations_clight_sound :
  forall fe ge ax hints wfuel nfuel site s1 s2 tm mem al n c c',
    wf_actx ax -> wf_state ax (ASState tm mem al) ->
    ctx_ok ge ax (cc_env c) ->
    gamma_state ax (ASState tm mem al) c ->
    ts_iter (sloop_iter fe ge s1 s2) n c c' ->
    let T1 := transfer_stmt eops ax hints wfuel nfuel (2 * site) s1 in
    let T2 := transfer_stmt eops ax hints wfuel nfuel (2 * site + 1) s2 in
    cc_env c' = cc_env c /\
    gamma_state ax (ts_loop_inv ax hints wfuel nfuel T1 T2 (ASState tm mem al)) c'.
Proof.
  intros fe ge ax hints wfuel nfuel site s1 s2 tm mem al n c c' Wax Wst Hctx G Hit T1 T2.
  pose proof (transfer_Sloop_unfold eops ax hints wfuel nfuel site s1 s2 tm mem al
                Wax Wst) as U.
  cbv zeta in U. fold T1 T2 in U.
  destruct U as (Winv & Wmid & Hinit & Hmid & Hclosed & _ & _).
  induction Hit as [c | n c c' c'' Hit IH Hstep].
  - split; [reflexivity | apply Hinit; exact G].
  - destruct (IH Hctx G) as [He Gi].
    destruct Hstep as (He' & t1 & le1 & m1 & out1 & t2 & X1 & Hnc & X2).
    split; [congruence |].
    destruct c' as [e' le' m']. destruct c'' as [e'' le'' m''].
    cbn [cc_env cc_temps cc_mem] in *. subst e''.
    assert (Hctx' : ctx_ok ge ax e') by (rewrite He; exact Hctx).
    pose proof (transfer_stmt_exec_sound eops fe ge ax hints wfuel nfuel (2 * site) s1 _
                  e' le' m' t1 le1 m1 out1 EvalExprs.engine_eval_ops_sound Wax Hctx'
                  Winv Gi X1) as Go1.
    pose proof (Hmid out1 _ Hnc Go1) as Gm.
    pose proof (transfer_stmt_exec_sound eops fe ge ax hints wfuel nfuel (2 * site + 1) s2 _
                  e' le1 m1 t2 le'' m'' Out_normal EvalExprs.engine_eval_ops_sound Wax
                  Hctx' Wmid Gm X2) as Go2.
    apply Hclosed. exact Go2.
Qed.

(** ========================================================================= *)
(** Section 5: Alarm accounting and the Zero-Alarm Safety Corollary           *)
(** ========================================================================= *)

(** The join used by [TransferStmt] to accumulate alarms is
    [AlarmsetSpec.as_union] ([Alarmset.union]) on canonical sets. *)
Theorem ts_as_join_union : forall a b,
  wf_alarmset a -> wf_alarmset b -> ts_as_join a b = AlarmsetSpec.as_union a b.
Proof.
  intros a b Wa Wb. apply AlarmsetSpec.as_ext.
  - apply ts_as_join_wf; assumption.
  - apply AlarmsetSpec.as_union_wf; assumption.
  - intros k. rewrite ts_as_join_find by assumption.
    rewrite AlarmsetSpec.as_union_find by assumption.
    destruct (as_find k a), (as_find k b); reflexivity.
Qed.

Theorem ts_as_join_union_find : forall a b k,
  wf_alarmset a -> wf_alarmset b ->
  as_find k (ts_as_join a b) = as_find k (AlarmsetSpec.as_union a b).
Proof. intros a b k Wa Wb. rewrite ts_as_join_union by assumption. reflexivity. Qed.

Lemma cb_only_true_join : forall a b,
  wf_alarmset a -> wf_alarmset b ->
  only_true (ts_as_join a b) = true -> only_true a = true /\ only_true b = true.
Proof.
  intros a b Wa Wb H.
  assert (Hk : forall k, as_find k a = STTrue /\ as_find k b = STTrue).
  { intros k. pose proof (AlarmsetSpec.as_only_true_find _ k H) as Hf.
    rewrite ts_as_join_find in Hf by assumption.
    destruct (as_find k a), (as_find k b); split; try reflexivity; discriminate Hf. }
  split; apply AlarmsetSpec.as_only_true_complete; try assumption; intros k; apply Hk.
Qed.

(** [alarm_free site s st]: every part of the analysis of [s] from [st]
    returned an all-[STTrue] alarm set, and no unsupported statement was
    analyzed from a non-bottom state.  The states are those the analysis
    itself feeds to the sub-statements. *)
Fixpoint alarm_free (ax : actx) (hints : list Z) (wfuel nfuel : nat) (site : Z)
  (s : statement) (st : abs_state) {struct s} : Prop :=
  match st with
  | ASBottom => True
  | ASState _ _ _ =>
      match s with
      | Sskip => True
      | Sassign a1 a2 =>
          only_true (snd (ev_lvalue gops ax site a1 st)) = true /\
          only_true (snd (ev_expr gops ax site a2 st)) = true /\
          only_true
            (snd (ev_cast gops ax site (typeof a2) (typeof a1)
                    (fst (ev_expr gops ax site a2 st)))) = true /\
          ts_write_status ax a1 (fst (ev_lvalue gops ax site a1 st)) (as_mem st) = STTrue
      | Sset _ a => only_true (snd (ev_expr gops ax site a st)) = true
      | Ssequence s1 s2 =>
          alarm_free ax hints wfuel nfuel (2 * site) s1 st /\
          alarm_free ax hints wfuel nfuel (2 * site + 1) s2
            (ao_normal (transfer_stmt eops ax hints wfuel nfuel (2 * site) s1 st))
      | Sifthenelse a s1 s2 =>
          only_true (snd (ev_expr gops ax site a st)) = true /\
          alarm_free ax hints wfuel nfuel (2 * site) s1
            (ts_branch_state eops ax site a true st) /\
          alarm_free ax hints wfuel nfuel (2 * site + 1) s2
            (ts_branch_state eops ax site a false st)
      | Sloop s1 s2 =>
          alarm_free ax hints wfuel nfuel (2 * site) s1
            (ts_loop_inv ax hints wfuel nfuel
               (transfer_stmt eops ax hints wfuel nfuel (2 * site) s1)
               (transfer_stmt eops ax hints wfuel nfuel (2 * site + 1) s2) st) /\
          alarm_free ax hints wfuel nfuel (2 * site + 1) s2
            (ts_loop_mid ax (transfer_stmt eops ax hints wfuel nfuel (2 * site) s1)
               (ts_loop_inv ax hints wfuel nfuel
                  (transfer_stmt eops ax hints wfuel nfuel (2 * site) s1)
                  (transfer_stmt eops ax hints wfuel nfuel (2 * site + 1) s2) st))
      | Sbreak => True
      | Scontinue => True
      | Sreturn None => True
      | Sreturn (Some a) => only_true (snd (ev_expr gops ax site a st)) = true
      | Slabel _ s1 => alarm_free ax hints wfuel nfuel (2 * site) s1 st
      | Scall _ _ _ => False
      | Sbuiltin _ _ _ _ => False
      | Sswitch _ _ => False
      | Sgoto _ => False
      end
  end.

(** Inversion of an all-[STTrue] accumulated alarm set over the structure
    of the analysis. *)
Theorem transfer_stmt_only_true_alarm_free : forall ax hints wfuel nfuel,
  wf_actx ax ->
  forall s site st,
    wf_state ax st ->
    AlarmsetSpec.as_only_true
      (ao_alarms (transfer_stmt eops ax hints wfuel nfuel site s st)) = true ->
    alarm_free ax hints wfuel nfuel site s st.
Proof.
  intros ax hints wfuel nfuel Wax.
  pose proof (ts_guard_ops_wf eops) as Hgw.
  destruct Hgw as (Hwe & Hwl & Hwc & Hwr).
  assert (HT : forall s site x, wf_state ax x ->
            wf_out ax (transfer_stmt eops ax hints wfuel nfuel site s x))
    by (intros s site x Wx; apply transfer_stmt_wf; assumption).
  induction s as [ | a1 a2 | id a | optid a al0 | optid ef tyl al0
                 | s1 IHs1 s2 IHs2 | a s1 IHs1 s2 IHs2 | s1 IHs1 s2 IHs2
                 | | | o | a ls | l s IHs | l ];
    intros site st Wst H; destruct st as [| tm mem al]; try exact I;
    unfold transfer_stmt in H; cbn [transfer_stmt_g] in H.
  - (* Sassign *)
    unfold ts_assign, out_normal in H. cbn [ao_alarms] in H. cbv zeta in H.
    destruct (Hwe ax site a2 _ Wax Wst) as [W1 W2].
    destruct (Hwl ax site a1 _ Wax Wst) as [_ W4].
    destruct (Hwc ax site (typeof a2) (typeof a1) _ Wax W1) as [_ W6].
    apply cb_only_true_join in H;
      [| exact W4
       | apply ts_as_join_wf; [exact W2 |];
         apply ts_as_join_wf; [exact W6 | apply ts_alarm1_wf]].
    destruct H as [H1 H]. apply cb_only_true_join in H;
      [| exact W2 | apply ts_as_join_wf; [exact W6 | apply ts_alarm1_wf]].
    destruct H as [H2 H]. apply cb_only_true_join in H;
      [| exact W6 | apply ts_alarm1_wf].
    destruct H as [H3 H4].
    pose proof (AlarmsetSpec.as_only_true_find _ (alarm_key AKMemoryAccess site) H4) as H5.
    rewrite ts_alarm1_find in H5.
    cbn [alarm_free as_mem]. split; [exact H1 |]. split; [exact H2 |].
    split; [exact H3 | exact H5].
  - (* Sset *)
    unfold ts_set, out_normal in H. cbn [ao_alarms] in H. cbv zeta in H. exact H.
  - (* Scall *) simpl in H. discriminate H.
  - (* Sbuiltin *) simpl in H. discriminate H.
  - (* Ssequence *)
    cbn [ts_seq ao_alarms] in H.
    pose proof (HT s1 (2 * site) _ Wst) as Wo1.
    pose proof (HT s2 (2 * site + 1) _ (proj1 Wo1)) as Wo2.
    apply cb_only_true_join in H;
      [| exact (proj2 (proj2 (proj2 (proj2 Wo1))))
       | exact (proj2 (proj2 (proj2 (proj2 Wo2))))].
    destruct H as [H1 H2]. cbn [alarm_free]. split.
    + apply IHs1; [exact Wst | exact H1].
    + apply IHs2; [exact (proj1 Wo1) | exact H2].
  - (* Sifthenelse *)
    unfold ts_if, ts_add_alarms in H. cbn [ao_alarms out_join] in H.
    destruct (Hwe ax site a _ Wax Wst) as [_ Wa].
    assert (Wb : forall b, wf_state ax (ts_branch_state eops ax site a b (ASState tm mem al))).
    { intros b. unfold ts_branch_state.
      apply st_add_alarms_wf; [exact Wa | apply Hwr; assumption]. }
    pose proof (HT s1 (2 * site) _ (Wb true)) as Wo1.
    pose proof (HT s2 (2 * site + 1) _ (Wb false)) as Wo2.
    apply cb_only_true_join in H;
      [| exact Wa
       | apply ts_as_join_wf;
         [exact (proj2 (proj2 (proj2 (proj2 Wo1))))
         | exact (proj2 (proj2 (proj2 (proj2 Wo2))))]].
    destruct H as [H0 H]. apply cb_only_true_join in H;
      [| exact (proj2 (proj2 (proj2 (proj2 Wo1))))
       | exact (proj2 (proj2 (proj2 (proj2 Wo2))))].
    destruct H as [H1 H2]. cbn [alarm_free]. split; [exact H0 |]. split.
    + apply IHs1; [exact (Wb true) | exact H1].
    + apply IHs2; [exact (Wb false) | exact H2].
  - (* Sloop *)
    unfold ts_loop, ts_loop_exit in H. cbn [ao_alarms] in H.
    set (T1 := transfer_stmt eops ax hints wfuel nfuel (2 * site) s1) in *.
    set (T2 := transfer_stmt eops ax hints wfuel nfuel (2 * site + 1) s2) in *.
    assert (H1w : forall x, wf_state ax x -> wf_out ax (T1 x)) by (intros x Wx; apply HT; exact Wx).
    assert (H2w : forall x, wf_state ax x -> wf_out ax (T2 x)) by (intros x Wx; apply HT; exact Wx).
    destruct (ts_loop_inv_props ax hints wfuel nfuel T1 T2 _ H1w H2w Wst) as (Winv & _ & _).
    pose proof (ts_loop_mid_wf ax T1 _ H1w Winv) as Wmid.
    pose proof (H1w _ Winv) as Wo1. pose proof (H2w _ Wmid) as Wo2.
    apply cb_only_true_join in H;
      [| exact (proj2 (proj2 (proj2 (proj2 Wo1))))
       | exact (proj2 (proj2 (proj2 (proj2 Wo2))))].
    destruct H as [Ha Hb]. cbn [alarm_free]. fold T1 T2. split.
    + apply IHs1; [exact Winv | exact Ha].
    + apply IHs2; [exact Wmid | exact Hb].
  - (* Sreturn *)
    destruct o as [a |]; [| exact I].
    unfold ts_return in H. cbn [ao_alarms] in H. exact H.
  - (* Sswitch *) simpl in H. discriminate H.
  - (* Slabel *) cbn [alarm_free]. apply IHs; [exact Wst | exact H].
  - (* Sgoto *) simpl in H. discriminate H.
Qed.

(** An all-[STTrue] alarm set returned by the guarded evaluator means that
    the evaluator itself returned [STTrue] for every alarm. *)
Lemma cb_guard_expr_true : forall ax site a st k,
  only_true (snd (ev_expr gops ax site a st)) = true ->
  as_find k (snd (ev_expr eops ax site a st)) = STTrue.
Proof.
  intros ax site a st k H. apply ts_guard_alarms_true.
  exact (AlarmsetSpec.as_only_true_find _ k H).
Qed.

(** Under the zero-alarm premise, an assignment to a temporary assigns a
    defined value, described by the abstract result. *)
Theorem alarm_free_Sset_defined : forall ge ax hints wfuel nfuel site id a st e le m v,
  wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
  gamma_state ax st (mk_conc e le m) ->
  alarm_free ax hints wfuel nfuel site (Sset id a) st ->
  Clight.eval_expr ge e le m a v ->
  v <> Vundef /\
  CvalCompCertBridge.gamma_cc_val engine_bm (sg_of_type (typeof a))
    (fst (ev_expr eops ax site a st)) v /\
  forall k, as_find k (snd (ev_expr eops ax site a st)) = STTrue.
Proof.
  intros ge ax hints wfuel nfuel site id a st e le m v Wax Wst Hctx G Haf Hev.
  destruct st as [| tm mem al]; [contradiction |]. cbn [alarm_free] in Haf.
  pose proof (cb_guard_expr_true ax site a _ (alarm_key AKInitialization site) Haf) as Hi.
  split; [| split].
  - exact (eval_expr_clight_defined ge ax site _ e le m a v Wax Wst Hctx G Hev Hi).
  - exact (eval_expr_clight_sound_defined ge ax site _ e le m a v Wax Wst Hctx G Hev Hi).
  - intros k. exact (cb_guard_expr_true ax site a _ k Haf).
Qed.

(** Under the zero-alarm premise, the right-hand side of a memory
    assignment is defined, and so is the stored (cast) value; the lvalue
    evaluation raised no alarm and the target is surely valid for writing
    (see [exec_assign_clight_no_alarm_progress] for the CompCert
    consequence). *)
Theorem alarm_free_Sassign_defined :
  forall ge ax hints wfuel nfuel site a1 a2 st e le m v2 v,
    wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    alarm_free ax hints wfuel nfuel site (Sassign a1 a2) st ->
    Clight.eval_expr ge e le m a2 v2 ->
    sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
    v2 <> Vundef /\
    CvalCompCertBridge.gamma_cc_val engine_bm (sg_of_type (typeof a2))
      (fst (ev_expr eops ax site a2 st)) v2 /\
    (forall k, as_find k (snd (ev_expr eops ax site a2 st)) = STTrue) /\
    (forall k, as_find k (snd (ev_lvalue eops ax site a1 st)) = STTrue) /\
    ts_write_status ax a1 (fst (ev_lvalue gops ax site a1 st)) (as_mem st) = STTrue.
Proof.
  intros ge ax hints wfuel nfuel site a1 a2 st e le m v2 v Wax Wst Hctx G Haf Hev Hc.
  destruct st as [| tm mem al]; [contradiction |]. cbn [alarm_free] in Haf.
  destruct Haf as (Hl & He & _ & Hw).
  pose proof (cb_guard_expr_true ax site a2 _ (alarm_key AKInitialization site) He) as Hi.
  split; [| split; [| split; [| split; [| exact Hw]]]].
  - exact (eval_expr_clight_defined ge ax site _ e le m a2 v2 Wax Wst Hctx G Hev Hi).
  - exact (eval_expr_clight_sound_defined ge ax site _ e le m a2 v2 Wax Wst Hctx G Hev Hi).
  - intros k. exact (cb_guard_expr_true ax site a2 _ k He).
  - intros k. apply ts_guard_alarms_true.
    exact (AlarmsetSpec.as_only_true_find _ k Hl).
Qed.

(** Stores.  When the [AKMemoryAccess] alarm of the site is [STTrue] in
    the alarms accumulated by the analysis of [a1 = a2] (in particular
    when they are all [STTrue]), the type of [a1] is stored by value with
    chunk [chunk] (any chunk: integers of every width, pointers, floats),
    and [a1] evaluates to an aligned location in a valid block whose range
    does not wrap around the address space (the side condition of
    CompCert's [Mem.storev]), then the abstract memory is not [MTop], the
    lvalue is not a bitfield, the access is valid for writing and the
    store of every value is defined: [assign_loc] holds.  Alignment and
    block validity are not tracked by the memory model and are premises,
    as for loads. *)
Theorem exec_assign_clight_no_alarm_progress :
  forall ge ax hints wfuel nfuel site a1 a2 st e le m blk ofs bf chunk,
    wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Clight.eval_lvalue ge e le m a1 blk ofs bf ->
    Mem.valid_block m blk ->
    access_mode (typeof a1) = By_value chunk ->
    (align_chunk chunk | Ptrofs.unsigned ofs) ->
    Ptrofs.unsigned ofs + size_chunk chunk <= Ptrofs.modulus ->
    as_find (alarm_key AKMemoryAccess site)
      (ao_alarms (transfer_stmt eops ax hints wfuel nfuel site (Sassign a1 a2) st))
    = STTrue ->
    as_mem st <> MTop /\
    bf = Full /\
    Mem.valid_access m chunk blk (Ptrofs.unsigned ofs) Writable /\
    forall v, exists m',
      Mem.storev chunk m (Vptr blk ofs) v = Some m' /\
      assign_loc ge (typeof a1) m blk ofs bf v m'.
Proof.
  intros ge ax hints wfuel nfuel site a1 a2 st e le m blk ofs bf chunk
    Wax Wst Hctx G Hlv Hvb Hacc Hal Hno H.
  destruct st as [| tm mem al]; [contradiction |].
  unfold transfer_stmt in H. cbn [transfer_stmt_g] in H.
  apply ts_assign_write_alarm_true in H;
    [| apply ts_guard_ops_wf | exact Wax | exact Wst].
  destruct (ts_guard_ops_sound eops EvalExprs.engine_eval_ops_sound)
    as (_ & Hls & _).
  destruct (Hls ge ax site _ e le m a1 blk ofs bf Wax Wst Hctx G Hlv) as (Wl & _ & Gl).
  destruct G as [_ Gm]. cbn [cc_mem] in Gm.
  destruct (ts_write_status_valid ax a1 _ mem m blk (Ptrofs.unsigned ofs) chunk
              Wl Gm Gl Hvb Hacc Hal H) as (Hnt & Hfull & VA).
  rewrite (proj1 Hctx) in Hfull.
  pose proof (ts_lvalue_full_sound _ _ _ _ _ _ _ _ Hlv Hfull) as Hbf. subst bf.
  split; [exact Hnt |]. split; [reflexivity |]. split; [exact VA |].
  intros v.
  destruct (Mem.valid_access_store m chunk blk (Ptrofs.unsigned ofs) v VA) as [m' Hm'].
  assert (Hsv : Mem.storev chunk m (Vptr blk ofs) v = Some m').
  { cbn [Mem.storev].
    destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus) as [_ | Hc];
      [exact Hm' | contradiction]. }
  exists m'. split; [exact Hsv |].
  eapply assign_loc_value; eassumption.
Qed.

(** The same with the zero-alarm premise in the [as_only_true] form. *)
Theorem exec_assign_clight_only_true_progress :
  forall ge ax hints wfuel nfuel site a1 a2 st e le m blk ofs bf chunk,
    wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Clight.eval_lvalue ge e le m a1 blk ofs bf ->
    Mem.valid_block m blk ->
    access_mode (typeof a1) = By_value chunk ->
    (align_chunk chunk | Ptrofs.unsigned ofs) ->
    Ptrofs.unsigned ofs + size_chunk chunk <= Ptrofs.modulus ->
    AlarmsetSpec.as_only_true
      (ao_alarms (transfer_stmt eops ax hints wfuel nfuel site (Sassign a1 a2) st))
    = true ->
    forall v, exists m',
      Mem.storev chunk m (Vptr blk ofs) v = Some m' /\
      assign_loc ge (typeof a1) m blk ofs bf v m'.
Proof.
  intros ge ax hints wfuel nfuel site a1 a2 st e le m blk ofs bf chunk
    Wax Wst Hctx G Hlv Hvb Hacc Hal Hno H.
  exact (proj2 (proj2 (proj2
           (exec_assign_clight_no_alarm_progress ge ax hints wfuel nfuel site a1 a2 st
              e le m blk ofs bf chunk Wax Wst Hctx G Hlv Hvb Hacc Hal Hno
              (AlarmsetSpec.as_only_true_find _ _ H))))).
Qed.

(** Under the zero-alarm premise, no unsupported statement is analyzed
    from a state that describes a concrete state. *)
Theorem alarm_free_supported : forall ax hints wfuel nfuel site s st c,
  gamma_state ax st c ->
  alarm_free ax hints wfuel nfuel site s st ->
  match s with
  | Scall _ _ _ | Sbuiltin _ _ _ _ | Sswitch _ _ | Sgoto _ => False
  | _ => True
  end.
Proof.
  intros ax hints wfuel nfuel site s st c G Haf.
  destruct st as [| tm mem al]; [contradiction |].
  destruct s; try exact I; exact Haf.
Qed.

(** Zero-Alarm Safety Corollary.  When the alarms accumulated by the
    analysis of [s] are all [STTrue], every terminating Clight execution
    from a state described by [st] ends in the abstract post-state of its
    outcome channel (containment, which holds without the premise), and
    the analysis is alarm-free in depth ([alarm_free]): no unsupported
    statement was analyzed, and every evaluated expression returned
    [STTrue] for every alarm (see [alarm_free_Sset_defined],
    [alarm_free_Sassign_defined] and the progress theorems of Section 2
    for the concrete consequences). *)
Theorem analyze_stmt_zero_alarm_safe :
  forall fe ge ax hints wfuel nfuel s st e le m t le' m' out,
    wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    AlarmsetSpec.as_only_true
      (ao_alarms (analyze_stmt eops ax hints wfuel nfuel s st)) = true ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    gamma_out ax (analyze_stmt eops ax hints wfuel nfuel s st) out (mk_conc e le' m') /\
    alarm_free ax hints wfuel nfuel 1 s st /\
    match s with
    | Scall _ _ _ | Sbuiltin _ _ _ _ | Sswitch _ _ | Sgoto _ => False
    | _ => True
    end.
Proof.
  intros fe ge ax hints wfuel nfuel s st e le m t le' m' out Wax Hctx Wst G Hal Hex.
  assert (Haf : alarm_free ax hints wfuel nfuel 1 s st)
    by (apply transfer_stmt_only_true_alarm_free; assumption).
  split; [| split].
  - exact (exec_stmt_clight_sound fe ge ax hints wfuel nfuel s st e le m t le' m' out
             Wax Hctx Wst G Hex).
  - exact Haf.
  - exact (alarm_free_supported ax hints wfuel nfuel 1 s st _ G Haf).
Qed.

(** The same with the premise in the [as_none] form. *)
Theorem analyze_stmt_zero_alarm_safe_none :
  forall fe ge ax hints wfuel nfuel s st e le m t le' m' out,
    wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    ao_alarms (analyze_stmt eops ax hints wfuel nfuel s st) = AlarmsetSpec.as_none ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    gamma_out ax (analyze_stmt eops ax hints wfuel nfuel s st) out (mk_conc e le' m') /\
    alarm_free ax hints wfuel nfuel 1 s st /\
    match s with
    | Scall _ _ _ | Sbuiltin _ _ _ _ | Sswitch _ _ | Sgoto _ => False
    | _ => True
    end.
Proof.
  intros fe ge ax hints wfuel nfuel s st e le m t le' m' out Wax Hctx Wst G Hal Hex.
  eapply analyze_stmt_zero_alarm_safe; try eassumption.
  rewrite Hal. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 6: Initial states and non-vacuity                                 *)
(** ========================================================================= *)

(** The value of an initial temporary lies in its declared interval, read
    at its declared signedness. *)
Definition temp_in_range (t : EngineApi.api_temp) (v : val) : Prop :=
  match v with
  | Vint i =>
      EngineApi.tp_lo t
      <= (if EngineApi.tp_signed t then Int.signed i else Int.unsigned i)
      <= EngineApi.tp_hi t
  | Vlong l =>
      EngineApi.tp_lo t
      <= (if EngineApi.tp_signed t then Int64.signed l else Int64.unsigned l)
      <= EngineApi.tp_hi t
  | _ => False
  end.

(** Every declared temporary that is bound in the concrete temporary
    environment holds a value of its interval. *)
Definition init_temps_ok (temps : list EngineApi.api_temp) (le : Clight.temp_env) : Prop :=
  forall t v,
    In t temps -> 0 < EngineApi.tp_id t ->
    le ! (Z.to_pos (EngineApi.tp_id t)) = Some v -> temp_in_range t v.

(** The permissions of every valid block agree with the declared size and
    read-only status of its base (the [ModelCompCertBridge.match_env]
    relation, stated on the CompCert memory alone). *)
Definition init_perms_ok (env : model_env) (M : Mem.mem) : Prop :=
  forall b, 0 < b -> Mem.valid_block M (Z.to_pos b) -> forall q,
    (Mem.perm M (Z.to_pos b) q Cur Readable ->
     TrOffset.valid_access (env_validity env b) (8 * q) 8) /\
    (Mem.perm M (Z.to_pos b) q Cur Writable -> bi_read_only (env b) = false) /\
    (LocationsSpec.surely_valid env AKRead 8 b (8 * q) ->
     Mem.perm M (Z.to_pos b) q Cur Readable) /\
    (LocationsSpec.surely_valid env AKWrite 8 b (8 * q) ->
     Mem.perm M (Z.to_pos b) q Cur Writable).

(** Every declared variable of positive size is a valid block of a whole
    number of bytes whose contents are those of a fresh allocation. *)
Definition init_vars_fresh (vars : list EngineApi.api_var) (M : Mem.mem) : Prop :=
  forall b v,
    0 < b -> am_find b (EngineApi.eng_base_table vars) = Some v ->
    1 <= EngineApi.av_size v ->
    Mem.valid_block M (Z.to_pos b) /\
    (exists n, 0 <= n /\ EngineApi.av_size v = 8 * n) /\
    PMap.get (Z.to_pos b) (Mem.mem_contents M) = ZMap.init Undef.

(** The concrete state of the memory model canonically associated with a
    CompCert memory. *)
Definition cs_of_mem (M : Mem.mem) : cstate :=
  mk_cstate
    (fun b => Z.ltb 0 b && proj_sumbool (plt (Z.to_pos b) (Mem.nextblock M)))
    (fun b => mem_of_contents cc_le (PMap.get (Z.to_pos b) (Mem.mem_contents M))).

Lemma cb_cs_of_mem_live : forall M b,
  cs_live (cs_of_mem M) b = true <-> 0 < b /\ Mem.valid_block M (Z.to_pos b).
Proof.
  intros M b. unfold cs_of_mem, Mem.valid_block. cbn [cs_live].
  rewrite andb_true_iff, Z.ltb_lt.
  destruct (plt (Z.to_pos b) (Mem.nextblock M)) as [H | H]; cbn [proj_sumbool].
  - split; intros [H1 _]; split; auto.
  - split; intros [_ H2]; [discriminate H2 | contradiction].
Qed.

Lemma cb_cv_range_int : forall (sg : bool) lo hi i,
  lo <= (if sg then Int.signed i else Int.unsigned i) <= hi ->
  gcc sg (EngineApi.api_cv_range lo hi) (Vint i).
Proof.
  intros sg lo hi i H. unfold EngineApi.api_cv_range, ts_guard_cval.
  destruct (ts_wf_cval_b _).
  - cbn [CvalCompCertBridge.gamma_cc_val]. unfold CvalApi.api_cv_inject_ival.
    apply CvalSpec.cv_inject_ival_sound_int.
    apply IvalUnified.iv_inject_range_sound;
      unfold IvalSpec.bound_le, IvalSpec.bound_ge; lia.
  - cbn [CvalCompCertBridge.gamma_cc_val]. apply CvalSpec.cv_top_sound; exact I.
Qed.

Lemma cb_cv_range_long : forall (sg : bool) lo hi l,
  lo <= (if sg then Int64.signed l else Int64.unsigned l) <= hi ->
  gcc sg (EngineApi.api_cv_range lo hi) (Vlong l).
Proof.
  intros sg lo hi l H. unfold EngineApi.api_cv_range, ts_guard_cval.
  destruct (ts_wf_cval_b _).
  - cbn [CvalCompCertBridge.gamma_cc_val]. unfold CvalApi.api_cv_inject_ival.
    apply CvalSpec.cv_inject_ival_sound_int.
    apply IvalUnified.iv_inject_range_sound;
      unfold IvalSpec.bound_le, IvalSpec.bound_ge; lia.
  - cbn [CvalCompCertBridge.gamma_cc_val]. apply CvalSpec.cv_top_sound; exact I.
Qed.

Lemma cb_init_temps_sorted : forall temps, sorted_keys (EngineApi.eng_init_temps temps).
Proof.
  induction temps as [| t r IH]; cbn [EngineApi.eng_init_temps].
  - exact I.
  - destruct (Z.ltb 0 (EngineApi.tp_id t)); [apply am_add_sorted |]; exact IH.
Qed.

Lemma cb_init_temps_find : forall temps k tv,
  am_find k (EngineApi.eng_init_temps temps) = Some tv ->
  exists t,
    In t temps /\ 0 < EngineApi.tp_id t /\ EngineApi.tp_id t = k /\
    tv = mk_tval (EngineApi.tp_signed t)
           (EngineApi.api_cv_range (EngineApi.tp_lo t) (EngineApi.tp_hi t)).
Proof.
  induction temps as [| t r IH]; intros k tv H; cbn [EngineApi.eng_init_temps] in H.
  - discriminate H.
  - destruct (Z.ltb_spec 0 (EngineApi.tp_id t)) as [Hp | Hp].
    + rewrite am_find_add in H by apply cb_init_temps_sorted.
      destruct (Z.eqb_spec (EngineApi.tp_id t) k) as [E | E].
      * exists t. inversion H; subst. repeat split; auto. left; reflexivity.
      * destruct (IH k tv H) as (t' & Hin & R). exists t'.
        split; [right; exact Hin | exact R].
    + destruct (IH k tv H) as (t' & Hin & R). exists t'.
      split; [right; exact Hin | exact R].
Qed.

Lemma cb_init_temps_gamma : forall temps le,
  init_temps_ok temps le -> gamma_temps (EngineApi.api_init_temps temps) le.
Proof.
  intros temps le Hok id tv v Hf Hle.
  destruct (cb_init_temps_find temps _ tv Hf) as (t & Hin & Hp & Hid & ->).
  assert (Hr : temp_in_range t v).
  { apply Hok; [exact Hin | exact Hp |]. rewrite Hid. exact Hle. }
  unfold gamma_tval. cbn [tv_signed tv_val]. unfold temp_in_range in Hr.
  destruct v; try contradiction.
  - apply cb_cv_range_int. exact Hr.
  - apply cb_cv_range_long. exact Hr.
Qed.

(** Concretization of the plain-data initial state: the concrete
    temporaries are in their declared intervals and the concrete memory is
    described by the initial abstract memory. *)
Theorem api_init_state_gamma : forall cfg temps cells e le M,
  init_temps_ok temps le ->
  gamma_mem (EngineApi.api_menv (EngineApi.ac_vars cfg))
    (EngineApi.api_init_mem cfg cells) M ->
  gamma_state (EngineApi.api_actx cfg) (EngineApi.api_init_state cfg temps cells)
    (mk_conc e le M).
Proof.
  intros cfg temps cells e le M Ht Hm. unfold EngineApi.api_init_state.
  apply EngineApi.api_sanitize_sound. split.
  - cbn [cc_temps]. apply cb_init_temps_gamma. exact Ht.
  - exact Hm.
Qed.

(** The initial abstract memory without cells describes every CompCert
    memory whose declared variables are freshly allocated blocks with the
    declared permissions. *)
Theorem api_init_mem_fresh_gamma : forall cfg M,
  init_perms_ok (EngineApi.api_menv (EngineApi.ac_vars cfg)) M ->
  init_vars_fresh (EngineApi.ac_vars cfg) M ->
  gamma_mem (EngineApi.api_menv (EngineApi.ac_vars cfg))
    (EngineApi.api_init_mem cfg []) M.
Proof.
  intros cfg M Hp Hf. unfold EngineApi.api_init_mem.
  cbn [EngineApi.eng_init_mem gamma_mem].
  exists (cs_of_mem M). split; [| split; [| split]].
  - split.
    + intros b Hb Hl. apply cb_cs_of_mem_live in Hl. exact (proj2 Hl).
    + intros b Hb p. reflexivity.
  - intros b Hb Hl q. apply cb_cs_of_mem_live in Hl. exact (Hp b Hb (proj2 Hl) q).
  - intros b Hb Hv. apply cb_cs_of_mem_live. split; assumption.
  - intros b Hb. unfold gamma_base, find_or_default, default_offsetmap. cbn [am_find].
    specialize (Hf b). unfold EngineApi.api_menv.
    destruct (Z.eqb_spec b 0) as [E | E]; [exact I |].
    destruct (am_find b (EngineApi.eng_base_table (EngineApi.ac_vars cfg))) as [v |];
      cbn [bi_validity bi_kind]; [| exact I].
    destruct (Z.leb_spec 1 (EngineApi.av_size v)) as [Hs | Hs]; [| exact I].
    destruct (Hf v ltac:(lia) eq_refl Hs) as (Hval & (n & Hn & Hsz) & Hc).
    split.
    + intros _. apply cb_cs_of_mem_live. split; [lia | exact Hval].
    + intros _. cbn [TrOffset.size_from_validity].
      replace (EngineApi.av_size v - 1 + 1) with (8 * n) by lia.
      replace (0 <=? 8 * n) with true by (symmetry; apply Z.leb_le; lia).
      eexists. split; [reflexivity |].
      replace (default_value (if EngineApi.av_global v then BKGlobal else BKLocal))
        with VOrUninit.vou_uninitialized by (destruct (EngineApi.av_global v); reflexivity).
      unfold cs_of_mem. cbn [cs_mem]. rewrite Hc.
      apply compcert_empty_contents_sound. exact Hn.
Qed.

(** Initial state without cells, hypotheses on the CompCert memory only. *)
Theorem api_init_state_gamma_fresh : forall cfg temps e le M,
  init_temps_ok temps le ->
  init_perms_ok (EngineApi.api_menv (EngineApi.ac_vars cfg)) M ->
  init_vars_fresh (EngineApi.ac_vars cfg) M ->
  gamma_state (EngineApi.api_actx cfg) (EngineApi.api_init_state cfg temps [])
    (mk_conc e le M).
Proof.
  intros cfg temps e le M Ht Hp Hf. apply api_init_state_gamma; [exact Ht |].
  apply api_init_mem_fresh_gamma; assumption.
Qed.

Lemma cb_gamma_mem_intro : forall env st M cs,
  ModelCompCertBridge.match_cstate M cs ->
  ModelCompCertBridge.match_env env M cs ->
  live_all M cs -> gamma_model env cc_le st cs -> gamma_mem env st M.
Proof.
  intros env st M cs H1 H2 H3 H4.
  destruct st; cbn [gamma_mem]; try exact I; exists cs; auto.
Qed.

Lemma cb_init_mem_wf : forall env cells, wf_model env (EngineApi.eng_init_mem env cells).
Proof.
  intros env. induction cells as [| c r IH]; cbn [EngineApi.eng_init_mem].
  - split; [exact I | constructor].
  - apply LmapModel.m_add_binding_wf; [exact IH | apply ts_guard_loc_wf |].
    eapply CvalOffsetmapBridge.vou_of_cval_wf. apply ts_guard_cval_wf.
Qed.

Lemma cb_cell_loc_guard : forall b o n,
  0 <= b -> 0 <= n ->
  ts_guard_loc (mk_loc (ABMap [(b, BitVal.ival_in_singleton o)]) (SValue n))
  = mk_loc (ABMap [(b, BitVal.ival_in_singleton o)]) (SValue n).
Proof.
  intros b o n Hb Hn. unfold ts_guard_loc.
  assert (E : ts_wf_loc_b (mk_loc (ABMap [(b, BitVal.ival_in_singleton o)]) (SValue n))
              = true).
  { unfold ts_wf_loc_b, ts_wf_addr_b, BitVal.ival_in_singleton.
    cbn [loc_addr loc_size map fst snd ts_sorted_b forallb ts_wf_ival_in_b].
    repeat (apply andb_true_iff; split); try reflexivity;
      try (apply Z.leb_le; lia); apply Z.eqb_eq; apply Z.mod_1_r. }
  rewrite E. reflexivity.
Qed.

(** One initial cell is one CompCert store of an integer of its interval:
    when the initial abstract memory of [cells] describes [M] (and is not
    the top memory), the initial abstract memory of [c :: cells] describes
    the memory after storing, at the cell, an integer of the interval of
    [c].  Iterating this theorem from [api_init_mem_fresh_gamma] gives the
    concretization of any list of cells of 8, 16 or 32 bits. *)
Theorem api_init_mem_store_gamma : forall cfg cells c M M' blk ofs chunk i,
  (chunk = Mbool \/ chunk = Mint8signed \/ chunk = Mint8unsigned \/
   chunk = Mint16signed \/ chunk = Mint16unsigned \/ chunk = Mint32) ->
  EngineApi.ce_base c = Z.pos blk ->
  EngineApi.ce_offset c = 8 * ofs ->
  EngineApi.ce_size c = size_chunk_bits chunk ->
  EngineApi.ce_lo c <= Int.unsigned i <= EngineApi.ce_hi c ->
  EngineApi.api_init_mem cfg cells <> MTop ->
  gamma_mem (EngineApi.api_menv (EngineApi.ac_vars cfg))
    (EngineApi.api_init_mem cfg cells) M ->
  Mem.store chunk M blk ofs (Vint i) = Some M' ->
  gamma_mem (EngineApi.api_menv (EngineApi.ac_vars cfg))
    (EngineApi.api_init_mem cfg (c :: cells)) M'.
Proof.
  intros cfg cells c M M' blk ofs chunk i Hch Hb Ho Hs Hr Hnt G Hst.
  unfold EngineApi.api_init_mem in *. cbn [EngineApi.eng_init_mem].
  pose proof (cb_init_mem_wf (EngineApi.api_menv (EngineApi.ac_vars cfg)) cells) as Wm.
  pose proof (size_chunk_bits_pos chunk) as Hpos.
  rewrite cb_cell_loc_guard by lia.
  assert (Hex : exists cs,
            ModelCompCertBridge.match_cstate M cs /\
            ModelCompCertBridge.match_env (EngineApi.api_menv (EngineApi.ac_vars cfg)) M cs /\
            live_all M cs /\
            gamma_model (EngineApi.api_menv (EngineApi.ac_vars cfg)) cc_le
              (EngineApi.eng_init_mem (EngineApi.api_menv (EngineApi.ac_vars cfg)) cells) cs).
  { destruct (EngineApi.eng_init_mem (EngineApi.api_menv (EngineApi.ac_vars cfg)) cells);
      [exact G | congruence | exact G]. }
  destruct Hex as (cs & Hmc & Hme & Hla & Hg).
  assert (Hvalid : Mem.valid_block M blk).
  { eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies;
      [eapply Mem.store_valid_access_3; exact Hst | constructor]. }
  assert (Hlive : cs_live cs (Z.pos blk) = true) by (apply Hla; [lia | exact Hvalid]).
  assert (Wl : wf_loc (mk_loc (ABMap [(EngineApi.ce_base c,
                                      BitVal.ival_in_singleton (EngineApi.ce_offset c))])
                         (SValue (EngineApi.ce_size c)))).
  { rewrite <- cb_cell_loc_guard by lia. apply ts_guard_loc_wf. }
  assert (Wv : VOrUninit.wf_vou
                 (CvalOffsetmapBridge.vou_of_cval
                    (EngineApi.api_cv_range (EngineApi.ce_lo c) (EngineApi.ce_hi c)))).
  { eapply CvalOffsetmapBridge.vou_of_cval_wf. apply ts_guard_cval_wf. }
  assert (Hgl : gamma_loc (mk_loc (ABMap [(EngineApi.ce_base c,
                                          BitVal.ival_in_singleton (EngineApi.ce_offset c))])
                             (SValue (EngineApi.ce_size c))) (Z.pos blk) (8 * ofs)).
  { unfold gamma_loc. cbn [loc_addr gamma_addr].
    exists (BitVal.ival_in_singleton (EngineApi.ce_offset c)). split.
    - rewrite Hb. cbn [am_find]. rewrite Z.eqb_refl. reflexivity.
    - rewrite Ho. unfold BitVal.ival_in_singleton, BitVal.gamma_ival_in.
      repeat split; try (cbn; lia). apply Z.mod_1_r. }
  assert (Hvv : VOrUninit.gamma_vou_val
                  (CvalOffsetmapBridge.vou_of_cval
                     (EngineApi.api_cv_range (EngineApi.ce_lo c) (EngineApi.ce_hi c)))
                  (VOrUninit.CV_int (Int.unsigned i))).
  { eapply CvalOffsetmapBridge.vou_of_cval_sound_int; [apply ts_guard_cval_wf |].
    exact (cb_cv_range_int false _ _ i Hr). }
  destruct (ModelCompCertBridge.compcert_store_m_add_binding_sound
              (EngineApi.api_menv (EngineApi.ac_vars cfg)) true _ _ _ cs M M'
              (Z.pos blk) ofs chunk i Hch (EngineApi.eng_menv_wf _) Wm Wl Wv Hg Hmc Hme
              ltac:(lia) Hlive Hgl (f_equal SValue Hs) Hvv Hst)
    as (_ & Hmc' & Hme' & Hg').
  eapply cb_gamma_mem_intro; [exact Hmc' | exact Hme' | | exact Hg'].
  intros b Hb0 Hv. cbn [cs_write cs_set_mem cs_live]. apply Hla; [exact Hb0 |].
  eapply Mem.store_valid_block_2; eassumption.
Qed.

(** Non-vacuity witness: one declared 32-bit [int] variable (identifier
    [1], base [1]) and one temporary (identifier [2]) of the interval
    [[0, 10]]. *)
Definition ex_var : EngineApi.api_var := EngineApi.mk_api_var 1 1 32 false false.
Definition ex_cfg : EngineApi.api_config := EngineApi.mk_api_config [] 8 2 [ex_var].
Definition ex_temps : list EngineApi.api_temp := [EngineApi.mk_api_temp 2 true 0 10].
Definition ex_state : abs_state := EngineApi.api_init_state ex_cfg ex_temps [].

Lemma ex_state_shape :
  ex_state = ASState (EngineApi.api_init_temps ex_temps) (MMap []) (ASJust []).
Proof. vm_compute. reflexivity. Qed.

(** A real CompCert state belongs to the concretization of the non-top
    initial state [ex_state]: the memory is [Mem.alloc Mem.empty 0 4] (the
    block of the variable is block [1]), the variable environment binds the
    variable to that block and the temporary holds [7].  The static context
    agrees with every global environment without composites. *)
Local Transparent Mem.alloc.

Theorem gamma_state_inhabited_example : forall ge M blk,
  Mem.alloc Mem.empty 0 4 = (M, blk) ->
  genv_cenv ge = PTree.empty composite ->
  let e := PTree.set 1%positive (blk, Tint I32 Signed noattr) Clight.empty_env in
  let le := PTree.set 2%positive (Vint (Int.repr 7)) (PTree.empty val) in
  blk = 1%positive /\
  as_mem ex_state = MMap [] /\
  ctx_ok ge (EngineApi.api_actx ex_cfg) e /\
  gamma_state (EngineApi.api_actx ex_cfg) ex_state (mk_conc e le M).
Proof.
  intros ge M blk Hal Hce e le.
  assert (Hc : PMap.get blk (Mem.mem_contents M) = ZMap.init Undef).
  { pose proof Hal as H'. unfold Mem.alloc in H'. injection H' as HM HB.
    rewrite <- HM, <- HB. cbn [Mem.mem_contents]. apply PMap.gss. }
  assert (Hblk : blk = 1%positive).
  { rewrite (Mem.alloc_result _ _ _ _ _ Hal). apply Mem.nextblock_empty. }
  assert (Hnb : Mem.nextblock M = 2%positive).
  { rewrite (Mem.nextblock_alloc _ _ _ _ _ Hal), Mem.nextblock_empty. reflexivity. }
  subst blk.
  split; [reflexivity |]. split; [rewrite ex_state_shape; reflexivity |]. split.
  - split; [cbn [EngineApi.api_actx ax_cenv]; symmetry; exact Hce |].
    intros id b l Hf Hd.
    change (ax_vars (EngineApi.api_actx ex_cfg)) with [(1, 1)] in Hf.
    apply LmapBitwise.am_find_some_In in Hf. destruct Hf as [Hf | []].
    injection Hf as Hid Hb. subst b. subst id. unfold e in Hd.
    rewrite PTree.gss in Hd. destruct Hd as [[ty Hd] | [Hd _]].
    + injection Hd as Hl _. subst l. reflexivity.
    + discriminate Hd.
  - unfold ex_state. apply api_init_state_gamma_fresh.
    + intros t v [<- | []] _ Hle. cbn [EngineApi.tp_id] in Hle.
      change (Z.to_pos 2) with 2%positive in Hle. unfold le in Hle.
      rewrite PTree.gss in Hle. injection Hle as <-.
      cbn [temp_in_range EngineApi.tp_signed EngineApi.tp_lo EngineApi.tp_hi].
      rewrite Int.signed_repr by (vm_compute; split; discriminate). lia.
    + intros b Hb Hv q.
      assert (Eb : b = 1).
      { unfold Mem.valid_block, Plt in Hv. rewrite Hnb in Hv.
        assert (Z.to_pos b = 1%positive) by lia.
        rewrite <- (Z2Pos.id b Hb). congruence. }
      subst b.
      pose (cs0 := mk_cstate (fun _ => false)
                     (fun _ => mem_of_contents cc_le (ZMap.init Undef))).
      assert (Hme : ModelCompCertBridge.match_env
                      (EngineApi.api_menv (EngineApi.ac_vars ex_cfg)) M
                      (ModelCompCertBridge.cs_alloc cc_le cs0 (Z.pos 1))).
      { apply ModelCompCertBridge.compcert_alloc_match_env with (M := Mem.empty) (n := 4).
        - lia.
        - apply EngineApi.eng_menv_wf.
        - intros b' _ Hl. discriminate Hl.
        - reflexivity.
        - reflexivity.
        - exact Hal. }
      exact (Hme 1 ltac:(lia) eq_refl q).
    + intros b v Hb Hf Hs.
      change (EngineApi.eng_base_table (EngineApi.ac_vars ex_cfg)) with [(1, ex_var)] in Hf.
      apply LmapBitwise.am_find_some_In in Hf. destruct Hf as [Hf | []].
      injection Hf as Hb1 Hv1. subst b. subst v.
      change (Z.to_pos 1) with 1%positive. split; [| split].
      * unfold Mem.valid_block, Plt. rewrite Hnb. lia.
      * exists 4. split; [lia | reflexivity].
      * exact Hc.
Qed.
