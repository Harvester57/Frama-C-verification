(** * PartitionCompCertBridge: end-to-end CompCert 3.18 Clight soundness theorems
    for [PartitioningVerified].

    Connects [PartitionTypes], [PartitionStore], [WtoIterator], [LoopUnroll],
    and [PartitionApi] directly to upstream CompCert 3.18 [Clight.eval_expr],
    [Clight.eval_lvalue], [Cop.sem_cast], [Cop.bool_val], and
    [ClightBigstep.exec_stmt] (zero manual CompCert mirrors):

    - Section 1: Lifting [EngineVerified.EngineTypes.gamma_state] to
      partitioned [pstore] and [pflow] ([gamma_pstore_clight],
      [gamma_pflow_clight]) and Clight soundness of all partitioning
      operations ([slevel], [split], [merge], [merge_after_loop], [join],
      [widen], [ration], [tag_return]);
    - Section 2: ClightBigstep [Sloop] execution decomposition and
      loop-unrolling soundness ([exec_loop_unroll_clight_sound],
      [exec_loop_auto_unroll_clight_sound]);
    - Section 3: Partitioned statement execution soundness against
      [ClightBigstep.exec_stmt] ([exec_stmt_partitioned_sound] and per-outcome
      and plain-data API corollaries);
    - Section 4: Bourdoncle WTO loop-head invariant soundness
      ([wto_loop_head_clight_sound]) and the Zero-Alarm Safety Corollary
      ([partitioned_zero_alarm_safety], plus progress corollaries);
    - Section 5: Concrete non-vacuity witness with a real CompCert
      [Mem.empty] / [Mem.alloc] memory showing an alarm-free concrete loop
      with exact partitioned post-states. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From OffsetmapVerified Require Import OffsetmapCompCertBridge.
From CvalueVerified Require CvalTypes CvalApi CvalSpec CvalCompCertBridge.
From ModelVerified Require Import ModelTypes.
From ModelVerified Require ModelCompCertBridge LmapBitwise.
From EngineVerified Require Import EngineTypes TransferStmt.
From EngineVerified Require AlarmsetSpec EvalExprs EngineApi ClightBridge.
From PartitioningVerified Require Import PartitionTypes PartitionStore WtoIterator
  LoopUnroll PartitionApi.

Import ListNotations.
Open Scope Z_scope.

Local Abbreviation eops := EngineApi.eng_ops.
Local Abbreviation gops := (ts_guard_ops EngineApi.eng_ops).
Local Abbreviation only_true := AlarmsetSpec.as_only_true.

(** ========================================================================= *)
(** Section 1: Partitioned Clight concretization and operation soundness      *)
(** ========================================================================= *)

Definition gamma_pstore_clight (ax : actx) (ps : pstore)
  (e : Clight.env) (le : Clight.temp_env) (m : Mem.mem) : Prop :=
  gamma_pstore ax ps (mk_conc e le m).

Definition gamma_pflow_clight (ax : actx) (pf : pflow)
  (e : Clight.env) (le : Clight.temp_env) (m : Mem.mem) : Prop :=
  gamma_pflow ax pf (mk_conc e le m).

Definition gamma_pout_clight (ax : actx) (po : pout)
  (out : ClightBigstep.outcome)
  (e : Clight.env) (le : Clight.temp_env) (m : Mem.mem) : Prop :=
  gamma_pout ax po out (mk_conc e le m).

Theorem gamma_pstore_clight_intro : forall ax ps k st e le m,
  In (k, st) (ps_buckets ps) ->
  gamma_state ax st (mk_conc e le m) ->
  gamma_pstore_clight ax ps e le m.
Proof.
  intros ax ps k st e le m Hin G.
  exists k, st. split; assumption.
Qed.

Theorem gamma_pflow_clight_intro : forall ax pf k st e le m,
  In (k, st) (pf_buckets pf) ->
  gamma_state ax st (mk_conc e le m) ->
  gamma_pflow_clight ax pf e le m.
Proof.
  intros ax pf k st e le m Hin G.
  exists k, st. split; assumption.
Qed.

Theorem gamma_pstore_clight_collapse : forall ax ps e le m,
  wf_pstore ax ps ->
  gamma_pstore_clight ax ps e le m ->
  gamma_state ax (pstore_collapse ax ps) (mk_conc e le m).
Proof.
  intros ax ps e le m Wps G.
  apply pstore_collapse_sound; assumption.
Qed.

Theorem gamma_pflow_clight_collapse : forall ax pf e le m,
  wf_pflow ax pf ->
  gamma_pflow_clight ax pf e le m ->
  gamma_state ax (pflow_collapse ax pf) (mk_conc e le m).
Proof.
  intros ax pf e le m Wpf G.
  apply pflow_collapse_sound; assumption.
Qed.

Theorem pstore_slevel_clight_sound : forall ax budget ps e le m,
  wf_pstore ax ps ->
  gamma_pstore_clight ax ps e le m ->
  gamma_pstore_clight ax (pstore_enforce_slevel ax budget ps) e le m.
Proof.
  intros ax budget ps e le m Wps G.
  apply pstore_enforce_slevel_sound; assumption.
Qed.

Theorem pflow_slevel_clight_sound : forall ax budget pf e le m,
  wf_pflow ax pf ->
  gamma_pflow_clight ax pf e le m ->
  gamma_pflow_clight ax (pflow_enforce_slevel ax budget pf) e le m.
Proof.
  intros ax budget pf e le m Wpf G.
  apply pflow_enforce_slevel_sound; assumption.
Qed.

Theorem pflow_split_branch_clight_sound : forall ax hsz b pf e le m,
  wf_pflow ax pf ->
  gamma_pflow_clight ax pf e le m ->
  gamma_pflow_clight ax (pflow_split_branch ax hsz b pf) e le m.
Proof.
  intros ax hsz b pf e le m Wpf G.
  apply pflow_split_branch_sound; assumption.
Qed.

Theorem pflow_branch_split_clight_sound : forall ge ax hsz site a pf e le m v b,
  wf_actx ax -> ctx_ok ge ax e -> wf_pflow ax pf ->
  gamma_pflow_clight ax pf e le m ->
  Clight.eval_expr ge e le m a v ->
  Cop.bool_val v (typeof a) m = Some b ->
  let res := pflow_branch_split gops ax hsz site a pf in
  gamma_pflow_clight ax (if b then fst (fst res) else snd (fst res)) e le m.
Proof.
  intros ge ax hsz site a pf e le m v b Wax Hctx Wpf G Hev Hb.
  eapply pflow_branch_split_sound; try eassumption.
  - apply ts_guard_ops_wf.
  - apply ts_guard_ops_sound. exact EngineApi.eng_ops_sound.
Qed.

Theorem pflow_merge_split_clight_sound : forall ax sid pf e le m,
  wf_pflow ax pf ->
  gamma_pflow_clight ax pf e le m ->
  gamma_pflow_clight ax (pflow_merge_split ax sid pf) e le m.
Proof.
  intros ax sid pf e le m Wpf G.
  apply pflow_merge_split_sound; assumption.
Qed.

Theorem pflow_merge_all_clight_sound : forall ax pf e le m,
  wf_pflow ax pf ->
  gamma_pflow_clight ax pf e le m ->
  gamma_pflow_clight ax (pflow_merge_all ax pf) e le m.
Proof.
  intros ax pf e le m Wpf G.
  apply pflow_merge_all_sound; assumption.
Qed.

Theorem pflow_merge_after_loop_clight_sound : forall ax lid pf e le m,
  wf_pflow ax pf ->
  gamma_pflow_clight ax pf e le m ->
  gamma_pflow_clight ax (pflow_merge_after_loop ax lid pf) e le m.
Proof.
  intros ax lid pf e le m Wpf G.
  apply pflow_merge_after_loop_sound; assumption.
Qed.

Theorem pstore_join_clight_sound : forall ax p1 p2 e le m,
  wf_pstore ax p1 -> wf_pstore ax p2 ->
  gamma_pstore_clight ax p1 e le m \/ gamma_pstore_clight ax p2 e le m ->
  gamma_pstore_clight ax (pstore_join ax p1 p2) e le m.
Proof.
  intros ax p1 p2 e le m W1 W2 G.
  apply pstore_join_sound; assumption.
Qed.

Theorem pflow_union_clight_sound : forall ax f1 f2 e le m,
  wf_pflow ax f1 -> wf_pflow ax f2 ->
  gamma_pflow_clight ax f1 e le m \/ gamma_pflow_clight ax f2 e le m ->
  gamma_pflow_clight ax (pflow_union ax f1 f2) e le m.
Proof.
  intros ax f1 f2 e le m W1 W2 G.
  apply pflow_union_sound; assumption.
Qed.

Theorem pstore_widen_clight_sound : forall ax hints p1 p2 e le m,
  wf_pstore ax p1 -> wf_pstore ax p2 ->
  gamma_pstore_clight ax p1 e le m \/ gamma_pstore_clight ax p2 e le m ->
  gamma_pstore_clight ax (pstore_widen ax hints p1 p2) e le m.
Proof.
  intros ax hints p1 p2 e le m W1 W2 G.
  apply pstore_widen_sound; assumption.
Qed.

Theorem pflow_widen_clight_sound : forall ax hints f1 f2 e le m,
  wf_pflow ax f1 -> wf_pflow ax f2 ->
  gamma_pflow_clight ax f1 e le m \/ gamma_pflow_clight ax f2 e le m ->
  gamma_pflow_clight ax (pflow_widen ax hints f1 f2) e le m.
Proof.
  intros ax hints f1 f2 e le m W1 W2 G.
  apply pflow_widen_sound; assumption.
Qed.

Theorem pflow_ration_clight_sound : forall ax budget pf e le m,
  wf_pflow ax pf ->
  gamma_pflow_clight ax pf e le m ->
  gamma_pflow_clight ax (pflow_ration ax budget pf) e le m.
Proof.
  intros ax budget pf e le m Wpf G.
  apply pflow_ration_sound; assumption.
Qed.

Theorem pflow_tag_return_clight_sound : forall ax mode ret_fn pf e le m,
  wf_pflow ax pf ->
  gamma_pflow_clight ax pf e le m ->
  gamma_pflow_clight ax (pflow_tag_return ax mode ret_fn pf) e le m.
Proof.
  intros ax mode ret_fn pf e le m Wpf G.
  apply pflow_tag_return_sound; assumption.
Qed.

Theorem flow_to_store_clight_sound : forall ax budget pf ps e le m,
  wf_pflow ax pf -> wf_pstore ax ps ->
  gamma_pflow_clight ax pf e le m \/ gamma_pstore_clight ax ps e le m ->
  gamma_pstore_clight ax (flow_to_store ax budget pf ps) e le m.
Proof.
  intros ax budget pf ps e le m Wpf Wps G.
  apply flow_to_store_sound; assumption.
Qed.

(** ========================================================================= *)
(** Section 2: ClightBigstep Sloop decomposition & loop-unrolling soundness   *)
(** ========================================================================= *)

(** One exiting iteration of [Sloop s1 s2] producing [Out_break] or
    [Out_return v] (either [s1] exits directly or [s1] finishes normally /
    continues and [s2] exits). *)
Definition sloop_exit_step
  (fe : genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop)
  (ge : genv) (s1 s2 : statement)
  (c c' : conc_state) (out : ClightBigstep.outcome) : Prop :=
  cc_env c' = cc_env c /\
  ((exists t,
      ClightBigstep.exec_stmt fe ge (cc_env c) (cc_temps c) (cc_mem c) s1 t
        (cc_temps c') (cc_mem c') out) \/
   (exists t1 le1 m1 out1 t2,
      ClightBigstep.exec_stmt fe ge (cc_env c) (cc_temps c) (cc_mem c) s1 t1
        le1 m1 out1 /\
      out_normal_or_continue out1 /\
      ClightBigstep.exec_stmt fe ge (cc_env c) le1 m1 s2 t2
        (cc_temps c') (cc_mem c') out)).

Lemma ts_iter_cons : forall R n a b c,
  R a b -> ts_iter R n b c -> ts_iter R (S n) a c.
Proof.
  intros R n a b c Hab Hbc.
  induction Hbc as [x | m x y z Hxy IH Hyz].
  - eapply ts_iter_S; [apply ts_iter_O | exact Hab].
  - eapply ts_iter_S; [apply IH; exact Hab | exact Hyz].
Qed.

Lemma sloop_iter_env : forall fe ge s1 s2 n c c',
  ts_iter (ClightBridge.sloop_iter fe ge s1 s2) n c c' ->
  cc_env c' = cc_env c.
Proof.
  intros fe ge s1 s2 n c c' Hit.
  induction Hit as [x | m x y z _ IH [He _]]; [reflexivity | congruence].
Qed.

Lemma sloop_iter_lift_env : forall fe ge s1 s2 e n a b,
  cc_env a = e ->
  ts_iter (ClightBridge.sloop_iter fe ge s1 s2) n a b ->
  ts_iter (fun x y => cc_env x = e /\ ClightBridge.sloop_iter fe ge s1 s2 x y) n a b.
Proof.
  intros fe ge s1 s2 e n a b Ha Hit.
  induction Hit as [x | k x y z Hxy IH Hyz]; [constructor |].
  eapply ts_iter_S; [exact (IH Ha) |].
  split; [rewrite (sloop_iter_env _ _ _ _ _ _ _ Hxy); exact Ha | exact Hyz].
Qed.

(** Every terminating [ClightBigstep.exec_stmt] derivation of [Sloop s1 s2]
    decomposes into [n] back-edge iterations [ClightBridge.sloop_iter]
    followed by one [sloop_exit_step] yielding [Out_break] (mapped to
    [Out_normal] of the loop) or [Out_return v]. *)
Lemma exec_Sloop_decompose : forall fe ge e le m s1 s2 t le' m' loop_out,
  ClightBigstep.exec_stmt fe ge e le m (Sloop s1 s2) t le' m' loop_out ->
  exists n c_mid out,
    (out = Out_break \/ exists v, out = Out_return v) /\
    loop_out = (match out with Out_break => Out_normal | _ => out end) /\
    ts_iter (ClightBridge.sloop_iter fe ge s1 s2) n (mk_conc e le m) c_mid /\
    sloop_exit_step fe ge s1 s2 c_mid (mk_conc e le' m') out.
Proof.
  intros fe ge e le m s1 s2 t le' m' loop_out Hex.
  remember (Sloop s1 s2) as s eqn:Es.
  induction Hex; try discriminate; inversion Es; subst.
  - (* exec_Sloop_stop1 *)
    exists 0%nat, (mk_conc e le m), out'.
    match goal with H : out_break_or_return _ _ |- _ => inversion H; subst end.
    + repeat split; [left; reflexivity | constructor | left; exists t; exact Hex].
    + repeat split; [right; exists ov; reflexivity | constructor | left; exists t; exact Hex].
  - (* exec_Sloop_stop2 *)
    exists 0%nat, (mk_conc e le m), out2.
    match goal with H : out_break_or_return _ _ |- _ => inversion H; subst end.
    + repeat split; [left; reflexivity | constructor | right; exists t1, le1, m1, out1, t2; auto].
    + repeat split; [right; exists ov; reflexivity | constructor | right; exists t1, le1, m1, out1, t2; auto].
  - (* exec_Sloop_loop *)
    destruct (IHHex3 eq_refl) as (n & c_mid & out' & Hbr & Hout & Hit & Hexit).
    exists (S n), c_mid, out'.
    split; [exact Hbr |]. split; [exact Hout |]. split; [| exact Hexit].
    eapply ts_iter_cons; [| exact Hit].
    split; [reflexivity |]. exists t1, le1, m1, out1, t2. auto.
Qed.

(** Abstract single-iteration body matching [PartitionApi.ptransfer_stmt_g]
    for [Sloop s1 s2]. *)
Definition sloop_iter_body (ax : actx) (pol : part_policy)
  (T1 T2 : pflow -> pout) (f : pflow) : pout :=
  let o1 := T1 f in
  let cont1 :=
    pflow_enforce_slevel ax (pp_slevel pol)
      (pflow_union ax (po_normal o1) (po_continue o1)) in
  let o2 := T2 cont1 in
  mk_pout
    (pflow_union ax (po_normal o2) (po_continue o2))
    (pflow_union ax (po_break o1) (po_break o2))
    pflow_empty
    (pflow_union ax (po_return o1) (po_return o2))
    (ts_as_join (po_alarms o1) (po_alarms o2)).

Lemma sloop_iter_body_wf : forall ax pol T1 T2,
  (forall f, wf_pflow ax f -> wf_pout ax (T1 f)) ->
  (forall f, wf_pflow ax f -> wf_pout ax (T2 f)) ->
  forall f, wf_pflow ax f -> wf_pout ax (sloop_iter_body ax pol T1 T2 f).
Proof.
  intros ax pol T1 T2 W1 W2 f Wf. unfold sloop_iter_body.
  destruct (W1 f Wf) as (N1 & B1 & C1 & R1 & A1).
  assert (Wc : wf_pflow ax (pflow_enforce_slevel ax (pp_slevel pol)
                              (pflow_union ax (po_normal (T1 f)) (po_continue (T1 f)))))
    by (apply pflow_enforce_slevel_wf; apply pflow_union_wf; assumption).
  destruct (W2 _ Wc) as (N2 & B2 & C2 & R2 & A2).
  split; [apply pflow_union_wf; assumption |].
  split; [apply pflow_union_wf; assumption |].
  split; [apply pflow_empty_wf |].
  split; [apply pflow_union_wf; assumption |].
  apply ts_as_join_wf; assumption.
Qed.

Lemma sloop_iter_body_next_sound : forall fe ge ax pol T1 T2 s1 s2 e,
  ctx_ok ge ax e ->
  (forall f, wf_pflow ax f -> wf_pout ax (T1 f)) ->
  (forall f, wf_pflow ax f -> wf_pout ax (T2 f)) ->
  (forall f e0 le0 m0 t0 le1 m1 out1,
     ctx_ok ge ax e0 -> wf_pflow ax f -> gamma_pflow_clight ax f e0 le0 m0 ->
     ClightBigstep.exec_stmt fe ge e0 le0 m0 s1 t0 le1 m1 out1 ->
     gamma_pout_clight ax (T1 f) out1 e0 le1 m1) ->
  (forall f e0 le0 m0 t0 le1 m1 out1,
     ctx_ok ge ax e0 -> wf_pflow ax f -> gamma_pflow_clight ax f e0 le0 m0 ->
     ClightBigstep.exec_stmt fe ge e0 le0 m0 s2 t0 le1 m1 out1 ->
     gamma_pout_clight ax (T2 f) out1 e0 le1 m1) ->
  forall f a b,
    cc_env a = e ->
    wf_pflow ax f -> gamma_pflow ax f a ->
    ClightBridge.sloop_iter fe ge s1 s2 a b ->
    gamma_pflow ax (po_normal (sloop_iter_body ax pol T1 T2 f)) b.
Proof.
  intros fe ge ax pol T1 T2 s1 s2 e Hctx W1 W2 S1 S2 f [ea lea ma] [eb leb mb]
    He Wf Ga (Heb & t1 & le1 & m1 & out1 & t2 & X1 & Hnc & X2).
  cbn [cc_env cc_temps cc_mem] in *. subst ea eb.
  destruct (W1 f Wf) as (N1 & B1 & C1 & R1 & A1).
  set (cont1 := pflow_enforce_slevel ax (pp_slevel pol)
                  (pflow_union ax (po_normal (T1 f)) (po_continue (T1 f)))).
  assert (Wcont1 : wf_pflow ax cont1)
    by (unfold cont1; apply pflow_enforce_slevel_wf; apply pflow_union_wf; assumption).
  destruct (W2 cont1 Wcont1) as (N2 & B2 & C2 & R2 & A2).
  assert (Gcont1 : gamma_pflow_clight ax cont1 e le1 m1).
  { unfold cont1. apply pflow_enforce_slevel_sound; [apply pflow_union_wf; assumption |].
    pose proof (S1 f e lea ma t1 le1 m1 out1 Hctx Wf Ga X1) as Go1.
    unfold gamma_pout_clight, gamma_pout in Go1.
    inversion Hnc; subst; cbn [pout_channel] in Go1;
      apply pflow_union_sound; [exact N1 | exact C1 | left; exact Go1
                                | exact N1 | exact C1 | right; exact Go1]. }
  pose proof (S2 cont1 e le1 m1 t2 leb mb Out_normal Hctx Wcont1 Gcont1 X2) as Go2.
  unfold sloop_iter_body. cbn [po_normal]. fold cont1.
  apply pflow_union_sound; [exact N2 | exact C2 | left; exact Go2].
Qed.

Lemma sloop_iter_body_exit_sound : forall fe ge ax pol T1 T2 s1 s2 e,
  ctx_ok ge ax e ->
  (forall f, wf_pflow ax f -> wf_pout ax (T1 f)) ->
  (forall f, wf_pflow ax f -> wf_pout ax (T2 f)) ->
  (forall f e0 le0 m0 t0 le1 m1 out1,
     ctx_ok ge ax e0 -> wf_pflow ax f -> gamma_pflow_clight ax f e0 le0 m0 ->
     ClightBigstep.exec_stmt fe ge e0 le0 m0 s1 t0 le1 m1 out1 ->
     gamma_pout_clight ax (T1 f) out1 e0 le1 m1) ->
  (forall f e0 le0 m0 t0 le1 m1 out1,
     ctx_ok ge ax e0 -> wf_pflow ax f -> gamma_pflow_clight ax f e0 le0 m0 ->
     ClightBigstep.exec_stmt fe ge e0 le0 m0 s2 t0 le1 m1 out1 ->
     gamma_pout_clight ax (T2 f) out1 e0 le1 m1) ->
  forall f a b out,
    cc_env a = e ->
    wf_pflow ax f -> gamma_pflow ax f a ->
    sloop_exit_step fe ge s1 s2 a b out ->
    (out = Out_break \/ exists v, out = Out_return v) ->
    gamma_pout ax (sloop_iter_body ax pol T1 T2 f) out b.
Proof.
  intros fe ge ax pol T1 T2 s1 s2 e Hctx W1 W2 S1 S2 f [ea lea ma] [eb leb mb] out
    He Wf Ga [Heb Hcase] Hbr.
  cbn [cc_env cc_temps cc_mem] in *. subst ea eb.
  destruct (W1 f Wf) as (N1 & B1 & C1 & R1 & A1).
  set (cont1 := pflow_enforce_slevel ax (pp_slevel pol)
                  (pflow_union ax (po_normal (T1 f)) (po_continue (T1 f)))).
  assert (Wcont1 : wf_pflow ax cont1)
    by (unfold cont1; apply pflow_enforce_slevel_wf; apply pflow_union_wf; assumption).
  destruct (W2 cont1 Wcont1) as (N2 & B2 & C2 & R2 & A2).
  destruct Hcase as [[t X1] | (t1 & le1 & m1 & out1 & t2 & X1 & Hnc & X2)].
  - pose proof (S1 f e lea ma t leb mb out Hctx Wf Ga X1) as Go1.
    unfold sloop_iter_body, gamma_pout, gamma_pout_clight in *. fold cont1.
    destruct Hbr as [-> | [v ->]]; cbn [pout_channel po_break po_return] in *.
    + apply pflow_union_sound; [exact B1 | exact B2 | left; exact Go1].
    + apply pflow_union_sound; [exact R1 | exact R2 | left; exact Go1].
  - assert (Gcont1 : gamma_pflow_clight ax cont1 e le1 m1).
    { unfold cont1. apply pflow_enforce_slevel_sound; [apply pflow_union_wf; assumption |].
      pose proof (S1 f e lea ma t1 le1 m1 out1 Hctx Wf Ga X1) as Go1.
      unfold gamma_pout_clight, gamma_pout in Go1.
      inversion Hnc; subst; cbn [pout_channel] in Go1;
        apply pflow_union_sound; [exact N1 | exact C1 | left; exact Go1
                                  | exact N1 | exact C1 | right; exact Go1]. }
    pose proof (S2 cont1 e le1 m1 t2 leb mb out Hctx Wcont1 Gcont1 X2) as Go2.
    unfold sloop_iter_body, gamma_pout, gamma_pout_clight in *. fold cont1.
    destruct Hbr as [-> | [v ->]]; cbn [pout_channel po_break po_return] in *.
    + apply pflow_union_sound; [exact B1 | exact B2 | right; exact Go2].
    + apply pflow_union_sound; [exact R1 | exact R2 | right; exact Go2].
Qed.

(** Loop-unrolling soundness theorem against upstream CompCert
    [ClightBigstep.exec_stmt] for [Sloop s1 s2]: unrolling [unroll_k]
    iterations followed by the Bourdoncle WTO post-fixpoint residual loop
    (and optional [merge_after_loop]) soundly over-approximates every
    concrete [ClightBigstep] execution of [Sloop s1 s2], including early
    [Sbreak] / [Sreturn] exits and [Scontinue]. *)
Theorem exec_loop_unroll_clight_sound :
  forall fe ge ax pol loop_id unroll_k dyn_hints T1 T2 s1 s2 pf e le m t le' m' out,
    ctx_ok ge ax e -> wf_pflow ax pf ->
    (forall f, wf_pflow ax f -> wf_pout ax (T1 f)) ->
    (forall f, wf_pflow ax f -> wf_pout ax (T2 f)) ->
    (forall f e0 le0 m0 t0 le1 m1 out1,
       ctx_ok ge ax e0 -> wf_pflow ax f -> gamma_pflow_clight ax f e0 le0 m0 ->
       ClightBigstep.exec_stmt fe ge e0 le0 m0 s1 t0 le1 m1 out1 ->
       gamma_pout_clight ax (T1 f) out1 e0 le1 m1) ->
    (forall f e0 le0 m0 t0 le1 m1 out1,
       ctx_ok ge ax e0 -> wf_pflow ax f -> gamma_pflow_clight ax f e0 le0 m0 ->
       ClightBigstep.exec_stmt fe ge e0 le0 m0 s2 t0 le1 m1 out1 ->
       gamma_pout_clight ax (T2 f) out1 e0 le1 m1) ->
    gamma_pflow_clight ax pf e le m ->
    ClightBigstep.exec_stmt fe ge e le m (Sloop s1 s2) t le' m' out ->
    gamma_pout_clight ax
      (unroll_loop_abstract ax pol loop_id unroll_k dyn_hints
         (sloop_iter_body ax pol T1 T2) pf)
      out e le' m'.
Proof.
  intros fe ge ax pol loop_id unroll_k dyn_hints T1 T2 s1 s2 pf e le m t le' m' out
    Hctx Wpf W1 W2 S1 S2 Gpf Hex.
  destruct (exec_Sloop_decompose fe ge e le m s1 s2 t le' m' out Hex)
    as (n & c_mid & out_inner & Hbr & Hout & Hit & Hexit).
  subst out.
  set (R_next := fun a b => cc_env a = e /\ ClightBridge.sloop_iter fe ge s1 s2 a b).
  set (R_exit := fun a b o =>
                   cc_env a = e /\
                   (o = Out_break \/ exists v, o = Out_return v) /\
                   sloop_exit_step fe ge s1 s2 a b o).
  assert (Hit' : ts_iter R_next n (mk_conc e le m) c_mid)
    by (apply sloop_iter_lift_env; [reflexivity | exact Hit]).
  assert (Hexit' : R_exit c_mid (mk_conc e le' m') out_inner).
  { split; [exact (sloop_iter_env _ _ _ _ _ _ _ Hit) |].
    split; [exact Hbr | exact Hexit]. }
  eapply (unroll_loop_abstract_sound ax pol loop_id unroll_k dyn_hints
            (sloop_iter_body ax pol T1 T2) R_next R_exit pf n
            (mk_conc e le m) (mk_conc e le' m') out_inner).
  - apply sloop_iter_body_wf; assumption.
  - intros f a b Wf Ga [Hea Hstep].
    eapply sloop_iter_body_next_sound; eassumption.
  - intros f a b o Wf Ga (Hea & Ho & Hx).
    eapply sloop_iter_body_exit_sound; eassumption.
  - exact Wpf.
  - exact Gpf.
  - exists c_mid. split; assumption.
  - exact Hbr.
Qed.

(** Corollary connecting [auto_loop_unroll] safety preconditions with Clight
    [Sloop] unrolling soundness. *)
Theorem exec_loop_auto_unroll_clight_sound :
  forall fe ge ax pol loop_id spec limit k dyn_hints T1 T2 s1 s2 pf e le m t le' m' out,
    auto_loop_unroll spec limit = UDUnroll k ->
    ctx_ok ge ax e -> wf_pflow ax pf ->
    (forall f, wf_pflow ax f -> wf_pout ax (T1 f)) ->
    (forall f, wf_pflow ax f -> wf_pout ax (T2 f)) ->
    (forall f e0 le0 m0 t0 le1 m1 out1,
       ctx_ok ge ax e0 -> wf_pflow ax f -> gamma_pflow_clight ax f e0 le0 m0 ->
       ClightBigstep.exec_stmt fe ge e0 le0 m0 s1 t0 le1 m1 out1 ->
       gamma_pout_clight ax (T1 f) out1 e0 le1 m1) ->
    (forall f e0 le0 m0 t0 le1 m1 out1,
       ctx_ok ge ax e0 -> wf_pflow ax f -> gamma_pflow_clight ax f e0 le0 m0 ->
       ClightBigstep.exec_stmt fe ge e0 le0 m0 s2 t0 le1 m1 out1 ->
       gamma_pout_clight ax (T2 f) out1 e0 le1 m1) ->
    gamma_pflow_clight ax pf e le m ->
    ClightBigstep.exec_stmt fe ge e le m (Sloop s1 s2) t le' m' out ->
    (k <= limit)%nat /\
    lbs_is_volatile spec = false /\
    lbs_may_alias spec = false /\
    lbs_inner_modified spec = false /\
    gamma_pout_clight ax
      (unroll_loop_abstract ax pol loop_id k dyn_hints
         (sloop_iter_body ax pol T1 T2) pf)
      out e le' m'.
Proof.
  intros fe ge ax pol loop_id spec limit k dyn_hints T1 T2 s1 s2 pf e le m t le' m' out
    Hauto Hctx Wpf W1 W2 S1 S2 Gpf Hex.
  destruct (auto_loop_unroll_safe spec limit k Hauto)
    as (Hlim & Hvol & Hal & Hinn & _).
  repeat split; try assumption.
  eapply exec_loop_unroll_clight_sound; eassumption.
Qed.

(** ========================================================================= *)
(** Section 3: Partitioned statement execution soundness against Clight       *)
(** ========================================================================= *)

Lemma ptransfer_stmt_g_sound : forall ops fe ge ax pol,
  eval_ops_sound ops -> eval_ops_wf ops -> wf_actx ax ->
  forall s site pf e le m t le' m' out,
    ctx_ok ge ax e -> wf_pflow ax pf ->
    gamma_pflow_clight ax pf e le m ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    gamma_pout_clight ax (ptransfer_stmt_g ops ax pol site s pf) out e le' m'.
Proof.
  intros ops fe ge ax pol Hs Hwf Wax.
  induction s as [ | a1 a2 | id a | optid a al0 | optid ef tyl al0
                 | s1 IHs1 s2 IHs2 | a s1 IHs1 s2 IHs2 | s1 IHs1 s2 IHs2
                 | | | o | a ls | l s IHs | l ];
    intros site pf e le m t le' m' out Hctx Wpf Gpf Hex;
    cbn [ptransfer_stmt_g];
    try apply pout_top_sound.
  - (* Sskip *)
    inversion Hex; subst. exact Gpf.
  - (* Sassign *)
    inversion Hex; subst.
    eapply pflow_transfer_sound; [intros st Wst; apply ts_assign_wf; assumption
                                  | | exact Wpf | exact Gpf].
    intros st Wst Gst. unfold gamma_out. cbn [out_channel].
    eapply ts_assign_sound; eassumption.
  - (* Sset *)
    inversion Hex; subst.
    eapply pflow_transfer_sound; [intros st Wst; apply ts_set_wf; assumption
                                  | | exact Wpf | exact Gpf].
    intros st Wst Gst. unfold gamma_out. cbn [out_channel].
    eapply ts_set_sound; eassumption.
  - (* Ssequence *)
    pose proof (ptransfer_stmt_g_wf ops ax pol (2 * site) s1 pf Hwf Wax Wpf) as Wo1.
    destruct Wo1 as (N1 & B1 & C1 & R1 & A1).
    assert (Wn1 : wf_pflow ax (pflow_enforce_slevel ax (pp_slevel pol)
                                 (po_normal (ptransfer_stmt_g ops ax pol (2 * site) s1 pf))))
      by (apply pflow_enforce_slevel_wf; exact N1).
    pose proof (ptransfer_stmt_g_wf ops ax pol (2 * site + 1) s2 _ Hwf Wax Wn1) as Wo2.
    destruct Wo2 as (N2 & B2 & C2 & R2 & A2).
    inversion Hex; subst.
    + (* s1 normal, then s2 *)
      match goal with
      | X1 : exec_stmt _ _ _ _ _ s1 _ ?l1 ?m1 Out_normal,
        X2 : exec_stmt _ _ _ ?l1 ?m1 s2 _ _ _ _ |- _ =>
          pose proof (IHs1 (2 * site) pf e le m _ l1 m1 Out_normal Hctx Wpf Gpf X1) as G1;
          assert (Gn1 : gamma_pflow_clight ax
                          (pflow_enforce_slevel ax (pp_slevel pol)
                             (po_normal (ptransfer_stmt_g ops ax pol (2 * site) s1 pf)))
                          e l1 m1)
            by (apply pflow_enforce_slevel_sound; [exact N1 | exact G1]);
          pose proof (IHs2 (2 * site + 1) _ e l1 m1 _ le' m' out Hctx Wn1 Gn1 X2) as G2
      end.
      unfold gamma_pout_clight, gamma_pout in *.
      destruct out; cbn [pout_channel po_normal po_break po_continue po_return] in *;
        try exact G2; apply pflow_union_sound; try assumption; right; exact G2.
    + (* s1 abnormal *)
      match goal with
      | X1 : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
          pose proof (IHs1 (2 * site) pf e le m t le' m' out Hctx Wpf Gpf X1) as G1
      end.
      unfold gamma_pout_clight, gamma_pout in *.
      destruct out; cbn [pout_channel po_normal po_break po_continue po_return] in *;
        try congruence; apply pflow_union_sound; try assumption; left; exact G1.
  - (* Sifthenelse *)
    inversion Hex; subst.
    destruct (pflow_branch_split_wf ops ax (pp_history_size pol) site a pf Hwf Wax Wpf)
      as (Wt & Wf & _).
    set (sp := pflow_branch_split ops ax (pp_history_size pol) site a pf) in *.
    set (pf_t := pflow_enforce_slevel ax (pp_slevel pol) (fst (fst sp))).
    set (pf_f := pflow_enforce_slevel ax (pp_slevel pol) (snd (fst sp))).
    assert (Wpt : wf_pflow ax pf_t) by (unfold pf_t; apply pflow_enforce_slevel_wf; exact Wt).
    assert (Wpf' : wf_pflow ax pf_f) by (unfold pf_f; apply pflow_enforce_slevel_wf; exact Wf).
    pose proof (ptransfer_stmt_g_wf ops ax pol (2 * site) s1 pf_t Hwf Wax Wpt) as Wo1.
    pose proof (ptransfer_stmt_g_wf ops ax pol (2 * site + 1) s2 pf_f Hwf Wax Wpf') as Wo2.
    pose proof (pout_join_wf ax _ _ Wo1 Wo2) as Wj.
    match goal with
    | Hev : eval_expr _ _ _ _ _ ?v1, Hb : bool_val ?v1 _ _ = Some ?b |- _ =>
        pose proof (pflow_branch_split_sound ops ge ax (pp_history_size pol) site a pf
                      e le m v1 b Hwf Hs Wax Hctx Wpf Gpf Hev Hb) as Gbr;
        fold sp in Gbr;
        destruct b
    end.
    + assert (Gt : gamma_pflow_clight ax pf_t e le m)
        by (unfold pf_t; apply pflow_enforce_slevel_sound; [exact Wt | exact Gbr]).
      match goal with
      | X1 : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
          pose proof (IHs1 (2 * site) pf_t e le m t le' m' out Hctx Wpt Gt X1) as Go1
      end.
      pose proof (pout_join_sound ax _ _ out (mk_conc e le' m') Wo1 Wo2 (or_introl Go1)) as Gj.
      unfold gamma_pout_clight, gamma_pout in *.
      destruct out; cbn [pout_channel po_normal po_break po_continue po_return] in *;
        try exact Gj.
      apply pflow_enforce_slevel_sound; [exact (proj1 Wj) | exact Gj].
    + assert (Gf : gamma_pflow_clight ax pf_f e le m)
        by (unfold pf_f; apply pflow_enforce_slevel_sound; [exact Wf | exact Gbr]).
      match goal with
      | X2 : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ =>
          pose proof (IHs2 (2 * site + 1) pf_f e le m t le' m' out Hctx Wpf' Gf X2) as Go2
      end.
      pose proof (pout_join_sound ax _ _ out (mk_conc e le' m') Wo1 Wo2 (or_intror Go2)) as Gj.
      unfold gamma_pout_clight, gamma_pout in *.
      destruct out; cbn [pout_channel po_normal po_break po_continue po_return] in *;
        try exact Gj.
      apply pflow_enforce_slevel_sound; [exact (proj1 Wj) | exact Gj].
  - (* Sloop *)
    eapply (exec_loop_unroll_clight_sound fe ge ax pol site
              (pp_auto_unroll_limit pol) pflow_extract_hints
              (ptransfer_stmt_g ops ax pol (2 * site) s1)
              (ptransfer_stmt_g ops ax pol (2 * site + 1) s2)
              s1 s2 pf e le m t le' m' out); try eassumption.
    + intros f Wf. apply ptransfer_stmt_g_wf; assumption.
    + intros f Wf. apply ptransfer_stmt_g_wf; assumption.
    + intros f e0 le0 m0 t0 le1 m1 out1 Hc Wf Gf Hx.
      eapply IHs1; eassumption.
    + intros f e0 le0 m0 t0 le1 m1 out1 Hc Wf Gf Hx.
      eapply IHs2; eassumption.
  - (* Sbreak *)
    inversion Hex; subst. exact Gpf.
  - (* Scontinue *)
    inversion Hex; subst. exact Gpf.
  - (* Sreturn *)
    destruct o as [a |]; inversion Hex; subst.
    + (* Sreturn (Some a) *)
      assert (Ho : wf_pout ax (pflow_transfer ax (ts_return ops ax site a) pf)).
      { apply pflow_transfer_wf; [intros st Wst; apply ts_return_wf; assumption | exact Wpf]. }
      unfold gamma_pout_clight, gamma_pout. cbn [pout_channel po_return].
      apply pflow_tag_return_sound; [exact (proj1 (proj2 (proj2 (proj2 Ho)))) |].
      eapply (pflow_transfer_sound ax (ts_return ops ax site a) pf (Out_return None)
                (mk_conc e le' m') (mk_conc e le' m'));
        [intros st Wst; apply ts_return_wf; assumption | | exact Wpf | exact Gpf].
      intros st Wst Gst. destruct st as [| tm mem al]; [contradiction |].
      unfold ts_return, gamma_out. cbn [out_channel ao_return].
      rewrite gamma_state_add_alarms. exact Gst.
    + (* Sreturn None *)
      unfold gamma_pout_clight, gamma_pout. cbn [pout_channel pout_return po_return].
      apply pflow_tag_return_sound; assumption.
  - (* Slabel *)
    inversion Hex.
Qed.

(** Headline partitioned statement transfer soundness at any alarm site. *)
Theorem exec_stmt_partitioned_transfer_sound :
  forall fe ge ax pol site s pf e le m t le' m' out,
    wf_actx ax -> ctx_ok ge ax e -> wf_pflow ax pf ->
    gamma_pflow_clight ax pf e le m ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    gamma_pout_clight ax (ptransfer_stmt eops ax pol site s pf) out e le' m'.
Proof.
  intros fe ge ax pol site s pf e le m t le' m' out Wax Hctx Wpf Gpf Hex.
  unfold ptransfer_stmt.
  eapply ptransfer_stmt_g_sound; try eassumption.
  - apply ts_guard_ops_sound. exact EngineApi.eng_ops_sound.
  - apply ts_guard_ops_wf.
Qed.

(** Headline partitioned statement analysis soundness against upstream CompCert
    [ClightBigstep.exec_stmt]. *)
Theorem exec_stmt_partitioned_sound :
  forall fe ge ax pol s pf e le m t le' m' out,
    wf_actx ax -> ctx_ok ge ax e -> wf_pflow ax pf ->
    gamma_pflow_clight ax pf e le m ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    gamma_pout_clight ax (panalyze_stmt ax pol s pf) out e le' m'.
Proof.
  intros fe ge ax pol s pf e le m t le' m' out Wax Hctx Wpf Gpf Hex.
  eapply exec_stmt_partitioned_transfer_sound; eassumption.
Qed.

Theorem exec_stmt_partitioned_normal_sound :
  forall fe ge ax pol s pf e le m t le' m',
    wf_actx ax -> ctx_ok ge ax e -> wf_pflow ax pf ->
    gamma_pflow_clight ax pf e le m ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' Out_normal ->
    gamma_pflow_clight ax (po_normal (panalyze_stmt ax pol s pf)) e le' m'.
Proof.
  intros fe ge ax pol s pf e le m t le' m' Wax Hctx Wpf Gpf Hex.
  exact (exec_stmt_partitioned_sound fe ge ax pol s pf e le m t le' m'
           Out_normal Wax Hctx Wpf Gpf Hex).
Qed.

Theorem exec_stmt_partitioned_break_sound :
  forall fe ge ax pol s pf e le m t le' m',
    wf_actx ax -> ctx_ok ge ax e -> wf_pflow ax pf ->
    gamma_pflow_clight ax pf e le m ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' Out_break ->
    gamma_pflow_clight ax (po_break (panalyze_stmt ax pol s pf)) e le' m'.
Proof.
  intros fe ge ax pol s pf e le m t le' m' Wax Hctx Wpf Gpf Hex.
  exact (exec_stmt_partitioned_sound fe ge ax pol s pf e le m t le' m'
           Out_break Wax Hctx Wpf Gpf Hex).
Qed.

Theorem exec_stmt_partitioned_continue_sound :
  forall fe ge ax pol s pf e le m t le' m',
    wf_actx ax -> ctx_ok ge ax e -> wf_pflow ax pf ->
    gamma_pflow_clight ax pf e le m ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' Out_continue ->
    gamma_pflow_clight ax (po_continue (panalyze_stmt ax pol s pf)) e le' m'.
Proof.
  intros fe ge ax pol s pf e le m t le' m' Wax Hctx Wpf Gpf Hex.
  exact (exec_stmt_partitioned_sound fe ge ax pol s pf e le m t le' m'
           Out_continue Wax Hctx Wpf Gpf Hex).
Qed.

Theorem exec_stmt_partitioned_return_sound :
  forall fe ge ax pol s pf e le m t le' m' ov,
    wf_actx ax -> ctx_ok ge ax e -> wf_pflow ax pf ->
    gamma_pflow_clight ax pf e le m ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' (Out_return ov) ->
    gamma_pflow_clight ax (po_return (panalyze_stmt ax pol s pf)) e le' m'.
Proof.
  intros fe ge ax pol s pf e le m t le' m' ov Wax Hctx Wpf Gpf Hex.
  exact (exec_stmt_partitioned_sound fe ge ax pol s pf e le m t le' m'
           (Out_return ov) Wax Hctx Wpf Gpf Hex).
Qed.

Theorem exec_stmt_partitioned_bottom_unreachable :
  forall fe ge ax pol s pf e le m t le' m' out,
    wf_actx ax -> ctx_ok ge ax e -> wf_pflow ax pf ->
    gamma_pflow_clight ax pf e le m ->
    pflow_is_empty (pout_channel (panalyze_stmt ax pol s pf) out) = true ->
    ~ ClightBigstep.exec_stmt fe ge e le m s t le' m' out.
Proof.
  intros fe ge ax pol s pf e le m t le' m' out Wax Hctx Wpf Gpf Hemp Hex.
  pose proof (exec_stmt_partitioned_sound fe ge ax pol s pf e le m t le' m' out
                Wax Hctx Wpf Gpf Hex) as Go.
  exact (pflow_is_empty_no_gamma _ _ _ Hemp Go).
Qed.

(** Plain-data [api_p_analyze] soundness against upstream CompCert
    [ClightBigstep.exec_stmt] (no well-formedness premises needed:
    [api_p_actx] and [api_p_sanitize_flow] guarantee well-formedness). *)
Theorem api_p_analyze_clight_sound :
  forall fe ge cfg s pf e le m t le' m' out,
    ctx_ok ge (api_p_actx cfg) e ->
    gamma_pflow_clight (api_p_actx cfg) pf e le m ->
    ClightBigstep.exec_stmt fe ge e le m (EngineApi.mini_stmt_to_clight s)
      t le' m' out ->
    gamma_pout_clight (api_p_actx cfg) (api_p_analyze cfg s pf) out e le' m'.
Proof.
  intros fe ge cfg s pf e le m t le' m' out Hctx Gpf Hex.
  unfold api_p_analyze, api_p_transfer_stmt.
  eapply exec_stmt_partitioned_transfer_sound; try eassumption.
  - apply api_p_actx_wf.
  - apply pflow_sanitize_wf.
  - apply pflow_sanitize_sound. exact Gpf.
Qed.

(** ========================================================================= *)
(** Section 4: Bourdoncle WTO loop-head invariant & Zero-Alarm Safety         *)
(** ========================================================================= *)

(** Bourdoncle WTO loop-head invariant soundness directly against upstream
    CompCert [ClightBigstep]: for any number [n] of concrete iterations of
    [Sloop s1 s2] from a state in [pf], the concrete loop-head state belongs
    to the partitioned WTO post-fixpoint invariant. *)
Theorem wto_loop_head_clight_sound :
  forall fe ge ax pol site dyn_hints s1 s2 pf e le m n c',
    wf_actx ax -> ctx_ok ge ax e -> wf_pflow ax pf ->
    gamma_pflow_clight ax pf e le m ->
    ts_iter (ClightBridge.sloop_iter fe ge s1 s2) n (mk_conc e le m) c' ->
    let T1 := ptransfer_stmt eops ax pol (2 * site) s1 in
    let T2 := ptransfer_stmt eops ax pol (2 * site + 1) s2 in
    let inv :=
      wto_fixpoint_flow ax (pp_slevel pol) (pp_widen pol) dyn_hints
        (fun f => po_normal (sloop_iter_body ax pol T1 T2 f)) pf in
    cc_env c' = e /\ gamma_pflow ax inv c'.
Proof.
  intros fe ge ax pol site dyn_hints s1 s2 pf e le m n c' Wax Hctx Wpf Gpf Hit T1 T2 inv.
  split; [exact (sloop_iter_env _ _ _ _ _ _ _ Hit) |].
  set (R_next := fun a b => cc_env a = e /\ ClightBridge.sloop_iter fe ge s1 s2 a b).
  assert (Hit' : ts_iter R_next n (mk_conc e le m) c')
    by (apply sloop_iter_lift_env; [reflexivity | exact Hit]).
  unfold inv.
  eapply wto_fixpoint_iter_sound; [exact Wpf | | | exact Gpf | exact Hit'].
  - intros f Wf.
    exact (proj1 (sloop_iter_body_wf ax pol T1 T2
                    (fun x Wx => ptransfer_stmt_wf eops ax pol (2 * site) s1 x Wax Wx)
                    (fun x Wx => ptransfer_stmt_wf eops ax pol (2 * site + 1) s2 x Wax Wx)
                    f Wf)).
  - intros f a b Wf Ga [Hea Hstep].
    eapply sloop_iter_body_next_sound; try eassumption.
    + intros x Wx. apply ptransfer_stmt_wf; assumption.
    + intros x Wx. apply ptransfer_stmt_wf; assumption.
    + intros x e0 le0 m0 t0 le1 m1 out1 Hc Wx Gx Hx.
      eapply exec_stmt_partitioned_transfer_sound; eassumption.
    + intros x e0 le0 m0 t0 le1 m1 out1 Hc Wx Gx Hx.
      eapply exec_stmt_partitioned_transfer_sound; eassumption.
Qed.

(** Alarm-set inversion helpers for the Zero-Alarm Safety Corollary. *)

Lemma pcb_only_true_join : forall a b,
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

Lemma pcb_pm_transfer_out_only_true : forall ax tr m,
  (forall st, wf_state ax st -> wf_out ax (tr st)) ->
  Forall (fun kv => snd kv <> ASBottom /\ wf_state ax (snd kv)) m ->
  only_true (po_alarms (pm_transfer_out ax tr m)) = true ->
  Forall (fun kv => only_true (ao_alarms (tr (snd kv))) = true) m.
Proof.
  intros ax tr m Hwf Hf. induction m as [| [k st] r IH]; intro H; [constructor |].
  inversion Hf as [| ? ? [_ Wst] Hfr]; subst.
  cbn [pm_transfer_out po_alarms] in H.
  pose proof (Hwf st Wst) as Wo.
  pose proof (pm_transfer_out_wf ax tr r Hwf Hfr) as Wr.
  apply pcb_only_true_join in H;
    [| exact (proj2 (proj2 (proj2 (proj2 Wo))))
     | exact (proj2 (proj2 (proj2 (proj2 Wr))))].
  constructor; [exact (proj1 H) | apply IH; [exact Hfr | exact (proj2 H)]].
Qed.

Lemma pcb_pflow_transfer_only_true : forall ax tr pf,
  (forall st, wf_state ax st -> wf_out ax (tr st)) ->
  wf_pflow ax pf ->
  only_true (po_alarms (pflow_transfer ax tr pf)) = true ->
  Forall (fun kv => only_true (ao_alarms (tr (snd kv))) = true) (pf_buckets pf).
Proof.
  intros ax tr pf Hwf [[_ Hf] Wa] H.
  unfold pflow_transfer in H. cbn [po_alarms] in H.
  pose proof (pm_transfer_out_wf ax tr (pf_buckets pf) Hwf Hf) as Wr.
  apply pcb_only_true_join in H;
    [| exact Wa | exact (proj2 (proj2 (proj2 (proj2 Wr))))].
  eapply pcb_pm_transfer_out_only_true; [exact Hwf | exact Hf | exact (proj2 H)].
Qed.

Lemma pcb_pm_branch_split_only_true : forall ops ax hsz site a m,
  eval_ops_wf ops -> wf_actx ax ->
  Forall (fun kv => snd kv <> ASBottom /\ wf_state ax (snd kv)) m ->
  only_true (snd (pm_branch_split ops ax hsz site a m)) = true ->
  Forall (fun kv => only_true (snd (ev_expr ops ax site a (snd kv))) = true) m.
Proof.
  intros ops ax hsz site a m Hwf Wax Hf.
  induction m as [| [k st] r IH]; intro H; [constructor |].
  inversion Hf as [| ? ? [_ Wst] Hfr]; subst.
  cbn [pm_branch_split snd] in H.
  destruct (proj1 Hwf ax site a st Wax Wst) as [_ Wale].
  destruct (pm_branch_split_wf ops ax hsz site a r Hwf Wax Hfr)
    as (_ & _ & Walr).
  apply pcb_only_true_join in H; [| exact Wale | exact Walr].
  constructor; [exact (proj1 H) | apply IH; [exact Hfr | exact (proj2 H)]].
Qed.

Lemma pcb_pflow_branch_split_only_true : forall ops ax hsz site a pf,
  eval_ops_wf ops -> wf_actx ax -> wf_pflow ax pf ->
  only_true (snd (pflow_branch_split ops ax hsz site a pf)) = true ->
  Forall (fun kv => only_true (snd (ev_expr ops ax site a (snd kv))) = true)
    (pf_buckets pf).
Proof.
  intros ops ax hsz site a pf Hwf Wax [[_ Hf] Wa] H.
  unfold pflow_branch_split in H. cbn [snd] in H.
  destruct (pm_branch_split_wf ops ax hsz site a (pf_buckets pf) Hwf Wax Hf)
    as (_ & _ & Walr).
  apply pcb_only_true_join in H; [| exact Wa | exact Walr].
  eapply pcb_pm_branch_split_only_true; [exact Hwf | exact Wax | exact Hf | exact (proj2 H)].
Qed.

(** Alarm-free predicate over the [k] unrolled loop iterations. *)
Fixpoint unroll_prefix_alarm_free (ax : actx) (slevel : nat) (loop_id : Z)
  (iter_body : pflow -> pout) (P : pflow -> Prop) (k : nat) (cur : pflow) : Prop :=
  match k with
  | O => True
  | S k' =>
      if pflow_is_empty cur then True
      else
        P cur /\
        let o := iter_body cur in
        let back :=
          pflow_enforce_slevel ax slevel
            (pflow_incr_loop ax loop_id (po_normal o)) in
        unroll_prefix_alarm_free ax slevel loop_id iter_body P k' back
  end.

Lemma unroll_prefix_only_true_alarm_free :
  forall ax slevel loop_id iter_body (P : pflow -> Prop) k cur,
    (forall f, wf_pflow ax f -> wf_pout ax (iter_body f)) ->
    (forall f, wf_pflow ax f -> only_true (po_alarms (iter_body f)) = true -> P f) ->
    wf_pflow ax cur ->
    only_true (ur_alarms (unroll_prefix ax slevel loop_id iter_body k cur)) = true ->
    unroll_prefix_alarm_free ax slevel loop_id iter_body P k cur.
Proof.
  intros ax slevel loop_id iter_body P k.
  induction k as [| k' IH]; intros cur Hwf HP Wcur H; cbn [unroll_prefix_alarm_free];
    [exact I |].
  cbn [unroll_prefix ur_alarms] in H.
  destruct (pflow_is_empty cur); [exact I |].
  destruct (Hwf cur Wcur) as (Wn & _ & _ & _ & Wa).
  set (back := pflow_enforce_slevel ax slevel
                 (pflow_incr_loop ax loop_id (po_normal (iter_body cur)))) in *.
  assert (Wback : wf_pflow ax back)
    by (unfold back; apply pflow_enforce_slevel_wf; apply pflow_remap_wf; exact Wn).
  destruct (unroll_prefix_wf ax slevel loop_id iter_body k' back Hwf Wback)
    as (_ & _ & _ & Wral).
  apply pcb_only_true_join in H;
    [| exact (proj2 Wcur) | apply ts_as_join_wf; assumption].
  destruct H as [_ H].
  apply pcb_only_true_join in H; [| exact Wa | exact Wral].
  split; [apply HP; [exact Wcur | exact (proj1 H)] |].
  apply IH; [exact Hwf | exact HP | exact Wback | exact (proj2 H)].
Qed.

(** Deep alarm-freedom of a partitioned statement analysis: every bucket
    evaluated at every reachable statement (across branches, sequences,
    unrolled loop iterations, and any non-empty WTO residual loop-head
    invariant) returned an all-[STTrue] alarm set, no unsupported statement
    was reached, and the WTO residual iterator did not fall back to
    [pflow_top]. *)
Fixpoint palarm_free (ax : actx) (pol : part_policy) (site : Z)
  (s : statement) (pf : pflow) {struct s} : Prop :=
  match s with
  | Sskip => True
  | Sassign a1 a2 =>
      Forall (fun kv =>
        only_true (snd (ev_lvalue gops ax site a1 (snd kv))) = true /\
        only_true (snd (ev_expr gops ax site a2 (snd kv))) = true /\
        only_true
          (snd (ev_cast gops ax site (typeof a2) (typeof a1)
                  (fst (ev_expr gops ax site a2 (snd kv))))) = true /\
        ts_write_status ax a1 (fst (ev_lvalue gops ax site a1 (snd kv)))
          (as_mem (snd kv)) = STTrue)
        (pf_buckets pf)
  | Sset _ a =>
      Forall (fun kv =>
        only_true (snd (ev_expr gops ax site a (snd kv))) = true)
        (pf_buckets pf)
  | Ssequence s1 s2 =>
      palarm_free ax pol (2 * site) s1 pf /\
      palarm_free ax pol (2 * site + 1) s2
        (pflow_enforce_slevel ax (pp_slevel pol)
           (po_normal (ptransfer_stmt eops ax pol (2 * site) s1 pf)))
  | Sifthenelse a s1 s2 =>
      let sp := pflow_branch_split gops ax (pp_history_size pol) site a pf in
      Forall (fun kv =>
        only_true (snd (ev_expr gops ax site a (snd kv))) = true)
        (pf_buckets pf) /\
      palarm_free ax pol (2 * site) s1
        (pflow_enforce_slevel ax (pp_slevel pol) (fst (fst sp))) /\
      palarm_free ax pol (2 * site + 1) s2
        (pflow_enforce_slevel ax (pp_slevel pol) (snd (fst sp)))
  | Sloop s1 s2 =>
      let T1 := ptransfer_stmt eops ax pol (2 * site) s1 in
      let T2 := ptransfer_stmt eops ax pol (2 * site + 1) s2 in
      let iter_body := sloop_iter_body ax pol T1 T2 in
      let P_iter (f : pflow) : Prop :=
        palarm_free ax pol (2 * site) s1 f /\
        palarm_free ax pol (2 * site + 1) s2
          (pflow_enforce_slevel ax (pp_slevel pol)
             (pflow_union ax (po_normal (T1 f)) (po_continue (T1 f)))) in
      let entered :=
        pflow_enforce_slevel ax (pp_slevel pol)
          (pflow_enter_loop ax site (Z.of_nat (pp_auto_unroll_limit pol)) pf) in
      let ur :=
        unroll_prefix ax (pp_slevel pol) site iter_body
          (pp_auto_unroll_limit pol) entered in
      let inv :=
        if pflow_is_empty (ur_residual ur) then pflow_empty
        else wto_fixpoint_flow ax (pp_slevel pol) (pp_widen pol)
               pflow_extract_hints (fun f => po_normal (iter_body f))
               (ur_residual ur) in
      unroll_prefix_alarm_free ax (pp_slevel pol) site iter_body P_iter
        (pp_auto_unroll_limit pol) entered /\
      (pflow_is_empty inv = false -> inv <> pflow_top /\ P_iter inv)
  | Sbreak => True
  | Scontinue => True
  | Sreturn None => True
  | Sreturn (Some a) =>
      Forall (fun kv =>
        only_true (snd (ev_expr gops ax site a (snd kv))) = true)
        (pf_buckets pf)
  | Slabel _ s1 => palarm_free ax pol site s1 pf
  | Scall _ _ _ => False
  | Sbuiltin _ _ _ _ => False
  | Sswitch _ _ => False
  | Sgoto _ => False
  end.

Lemma pcb_assign_bucket_only_true : forall ax site a1 a2 st,
  wf_actx ax -> st <> ASBottom -> wf_state ax st ->
  only_true (ao_alarms (ts_assign gops ax site a1 a2 st)) = true ->
  only_true (snd (ev_lvalue gops ax site a1 st)) = true /\
  only_true (snd (ev_expr gops ax site a2 st)) = true /\
  only_true (snd (ev_cast gops ax site (typeof a2) (typeof a1)
                    (fst (ev_expr gops ax site a2 st)))) = true /\
  ts_write_status ax a1 (fst (ev_lvalue gops ax site a1 st)) (as_mem st) = STTrue.
Proof.
  intros ax site a1 a2 st Wax Hnb Wst H.
  destruct st as [| tm mem al]; [contradiction |].
  pose proof (ts_guard_ops_wf eops) as (Hwe & Hwl & Hwc & _).
  destruct (Hwe ax site a2 _ Wax Wst) as [W1 W2].
  destruct (Hwl ax site a1 _ Wax Wst) as [_ W4].
  destruct (Hwc ax site (typeof a2) (typeof a1) _ Wax W1) as [_ W6].
  unfold ts_assign, out_normal in H. cbn [ao_alarms] in H. cbv zeta in H.
  apply pcb_only_true_join in H;
    [| exact W4
     | apply ts_as_join_wf; [exact W2 |];
       apply ts_as_join_wf; [exact W6 | apply ts_alarm1_wf]].
  destruct H as [H1 H].
  apply pcb_only_true_join in H;
    [| exact W2 | apply ts_as_join_wf; [exact W6 | apply ts_alarm1_wf]].
  destruct H as [H2 H].
  apply pcb_only_true_join in H; [| exact W6 | apply ts_alarm1_wf].
  destruct H as [H3 H4].
  pose proof (AlarmsetSpec.as_only_true_find _ (alarm_key AKMemoryAccess site) H4) as H5.
  rewrite ts_alarm1_find in H5.
  repeat split; assumption.
Qed.

Theorem ptransfer_stmt_only_true_alarm_free : forall ax pol,
  wf_actx ax ->
  forall s site pf,
    wf_pflow ax pf ->
    only_true (po_alarms (ptransfer_stmt eops ax pol site s pf)) = true ->
    palarm_free ax pol site s pf.
Proof.
  intros ax pol Wax.
  pose proof (ts_guard_ops_wf eops) as Hgw.
  induction s as [ | a1 a2 | id a | optid a al0 | optid ef tyl al0
                 | s1 IHs1 s2 IHs2 | a s1 IHs1 s2 IHs2 | s1 IHs1 s2 IHs2
                 | | | o | a ls | l s IHs | l ];
    intros site pf Wpf H; unfold ptransfer_stmt in H;
    cbn [ptransfer_stmt_g] in H; cbn [palarm_free];
    try exact I; try discriminate H.
  - (* Sassign *)
    pose proof (pcb_pflow_transfer_only_true ax (ts_assign gops ax site a1 a2) pf
                  (fun st Wst => ts_assign_wf gops ax site a1 a2 st Hgw Wax Wst)
                  Wpf H) as Hal.
    destruct Wpf as [[_ Hf] _].
    clear H.
    induction (pf_buckets pf) as [| [k st] r IH]; [constructor |].
    inversion Hf as [| ? ? [Hnb Wst] Hfr]; subst.
    inversion Hal as [| ? ? Hst Htr]; subst.
    constructor; [apply pcb_assign_bucket_only_true; assumption | apply IH; assumption].
  - (* Sset *)
    pose proof (pcb_pflow_transfer_only_true ax (ts_set gops ax site id a) pf
                  (fun st Wst => ts_set_wf gops ax site id a st Hgw Wax Wst)
                  Wpf H) as Hal.
    destruct Wpf as [[_ Hf] _].
    clear H.
    induction (pf_buckets pf) as [| [k st] r IH]; [constructor |].
    inversion Hf as [| ? ? [Hnb Wst] Hfr]; subst.
    inversion Hal as [| ? ? Hst Htr]; subst.
    constructor; [| apply IH; assumption].
    destruct st as [| tm mem al]; [contradiction |].
    unfold ts_set, out_normal in Hst. cbn [ao_alarms] in Hst. exact Hst.
  - (* Ssequence *)
    cbn [po_alarms] in H.
    pose proof (ptransfer_stmt_wf eops ax pol (2 * site) s1 pf Wax Wpf) as Wo1.
    assert (Wn1 : wf_pflow ax (pflow_enforce_slevel ax (pp_slevel pol)
                                 (po_normal (ptransfer_stmt eops ax pol (2 * site) s1 pf))))
      by (apply pflow_enforce_slevel_wf; exact (proj1 Wo1)).
    pose proof (ptransfer_stmt_wf eops ax pol (2 * site + 1) s2 _ Wax Wn1) as Wo2.
    unfold ptransfer_stmt in Wo1, Wn1, Wo2.
    apply pcb_only_true_join in H;
      [| exact (proj2 (proj2 (proj2 (proj2 Wo1))))
       | exact (proj2 (proj2 (proj2 (proj2 Wo2))))].
    split; [apply IHs1; [exact Wpf | exact (proj1 H)]
           | apply IHs2; [exact Wn1 | exact (proj2 H)]].
  - (* Sifthenelse *)
    cbn [po_alarms pout_join] in H.
    destruct (pflow_branch_split_wf gops ax (pp_history_size pol) site a pf Hgw Wax Wpf)
      as (Wt & Wf & Walc).
    set (sp := pflow_branch_split gops ax (pp_history_size pol) site a pf) in *.
    assert (Wpt : wf_pflow ax (pflow_enforce_slevel ax (pp_slevel pol) (fst (fst sp))))
      by (apply pflow_enforce_slevel_wf; exact Wt).
    assert (Wpf' : wf_pflow ax (pflow_enforce_slevel ax (pp_slevel pol) (snd (fst sp))))
      by (apply pflow_enforce_slevel_wf; exact Wf).
    pose proof (ptransfer_stmt_wf eops ax pol (2 * site) s1 _ Wax Wpt) as Wo1.
    pose proof (ptransfer_stmt_wf eops ax pol (2 * site + 1) s2 _ Wax Wpf') as Wo2.
    unfold ptransfer_stmt in Wo1, Wo2.
    apply pcb_only_true_join in H;
      [| exact Walc
       | apply ts_as_join_wf;
         [exact (proj2 (proj2 (proj2 (proj2 Wo1))))
         | exact (proj2 (proj2 (proj2 (proj2 Wo2))))]].
    destruct H as [Hc Hj].
    apply pcb_only_true_join in Hj;
      [| exact (proj2 (proj2 (proj2 (proj2 Wo1))))
       | exact (proj2 (proj2 (proj2 (proj2 Wo2))))].
    split; [apply (pcb_pflow_branch_split_only_true gops ax (pp_history_size pol) site a pf Hgw Wax Wpf Hc) |].
    split; [apply IHs1; [exact Wpt | exact (proj1 Hj)]
           | apply IHs2; [exact Wpf' | exact (proj2 Hj)]].
  - (* Sloop *)
    set (T1 := ptransfer_stmt eops ax pol (2 * site) s1) in *.
    set (T2 := ptransfer_stmt eops ax pol (2 * site + 1) s2) in *.
    set (iter_body := sloop_iter_body ax pol T1 T2) in *.
    assert (HT1 : forall f, wf_pflow ax f -> wf_pout ax (T1 f))
      by (intros f Wf; apply ptransfer_stmt_wf; assumption).
    assert (HT2 : forall f, wf_pflow ax f -> wf_pout ax (T2 f))
      by (intros f Wf; apply ptransfer_stmt_wf; assumption).
    assert (Hbody_wf : forall f, wf_pflow ax f -> wf_pout ax (iter_body f))
      by (apply sloop_iter_body_wf; assumption).
    assert (HP : forall f, wf_pflow ax f ->
                   only_true (po_alarms (iter_body f)) = true ->
                   palarm_free ax pol (2 * site) s1 f /\
                   palarm_free ax pol (2 * site + 1) s2
                     (pflow_enforce_slevel ax (pp_slevel pol)
                        (pflow_union ax (po_normal (T1 f)) (po_continue (T1 f))))).
    { intros f Wf Hal. unfold iter_body, sloop_iter_body in Hal. cbn [po_alarms] in Hal.
      pose proof (HT1 f Wf) as Wo1.
      assert (Wc : wf_pflow ax (pflow_enforce_slevel ax (pp_slevel pol)
                                  (pflow_union ax (po_normal (T1 f)) (po_continue (T1 f)))))
        by (apply pflow_enforce_slevel_wf; apply pflow_union_wf;
            [exact (proj1 Wo1) | exact (proj1 (proj2 (proj2 Wo1)))]).
      pose proof (HT2 _ Wc) as Wo2.
      apply pcb_only_true_join in Hal;
        [| exact (proj2 (proj2 (proj2 (proj2 Wo1))))
         | exact (proj2 (proj2 (proj2 (proj2 Wo2))))].
      split; [apply IHs1; [exact Wf | exact (proj1 Hal)]
             | apply IHs2; [exact Wc | exact (proj2 Hal)]]. }
    change (only_true
      (po_alarms (unroll_loop_abstract ax pol site (pp_auto_unroll_limit pol)
                    pflow_extract_hints iter_body pf)) = true) in H.
    unfold unroll_loop_abstract in H. cbn [po_alarms] in H.
    set (entered := pflow_enforce_slevel ax (pp_slevel pol)
                      (pflow_enter_loop ax site (Z.of_nat (pp_auto_unroll_limit pol)) pf)) in *.
    assert (Wenter : wf_pflow ax entered)
      by (unfold entered; apply pflow_enforce_slevel_wf; apply pflow_remap_wf; exact Wpf).
    set (ur := unroll_prefix ax (pp_slevel pol) site iter_body
                 (pp_auto_unroll_limit pol) entered) in *.
    destruct (unroll_prefix_wf ax (pp_slevel pol) site iter_body
                (pp_auto_unroll_limit pol) entered Hbody_wf Wenter)
      as (Wres & _ & _ & Wural).
    set (inv := if pflow_is_empty (ur_residual ur) then pflow_empty
                else wto_fixpoint_flow ax (pp_slevel pol) (pp_widen pol)
                       pflow_extract_hints (fun f => po_normal (iter_body f))
                       (ur_residual ur)) in *.
    assert (Winv : wf_pflow ax inv).
    { unfold inv. destruct (pflow_is_empty (ur_residual ur)); [apply pflow_empty_wf |].
      apply wto_fixpoint_wf; [exact Wres | intros f Wf; exact (proj1 (Hbody_wf f Wf))]. }
    assert (Wrout : wf_pout ax (if pflow_is_empty inv then pout_bottom else iter_body inv)).
    { destruct (pflow_is_empty inv); [apply pout_bottom_wf | apply Hbody_wf; exact Winv]. }
    apply pcb_only_true_join in H;
      [| exact Wural
       | apply ts_as_join_wf; [exact (proj2 Winv) | exact (proj2 (proj2 (proj2 (proj2 Wrout))))]].
    destruct H as [Hur Hrest].
    apply pcb_only_true_join in Hrest;
      [| exact (proj2 Winv) | exact (proj2 (proj2 (proj2 (proj2 Wrout))))].
    destruct Hrest as [Hinval Hroutal].
    split.
    + eapply unroll_prefix_only_true_alarm_free; [exact Hbody_wf | exact HP | exact Wenter | exact Hur].
    + intros Hne. rewrite Hne in Hroutal. split.
      * intro Etop. rewrite Etop in Hinval. discriminate Hinval.
      * apply HP; [exact Winv | exact Hroutal].
  - (* Sreturn *)
    destruct o as [a |]; [| exact I].
    cbn [po_alarms] in H.
    pose proof (pcb_pflow_transfer_only_true ax (ts_return gops ax site a) pf
                  (fun st Wst => ts_return_wf gops ax site a st Hgw Wax Wst)
                  Wpf H) as Hal.
    destruct Wpf as [[_ Hf] _].
    clear H.
    induction (pf_buckets pf) as [| [k st] r IH]; [constructor |].
    inversion Hf as [| ? ? [Hnb Wst] Hfr]; subst.
    inversion Hal as [| ? ? Hst Htr]; subst.
    constructor; [| apply IH; assumption].
    destruct st as [| tm mem al]; [contradiction |].
    unfold ts_return in Hst. cbn [ao_alarms] in Hst. exact Hst.
  - (* Slabel *)
    apply IHs; assumption.
Qed.

(** Zero-Alarm Safety Corollary for [PartitioningVerified] directly over
    upstream CompCert [ClightBigstep]: when [po_alarms] of [panalyze_stmt]
    contains only [STTrue] statuses, every terminating concrete Clight
    execution ends in [gamma_pout_clight], the analysis is alarm-free in
    depth ([palarm_free]) across all buckets, branches, unrolled iterations,
    and WTO invariants, and the statement is in the supported Clight
    fragment. *)
Lemma panalyze_stmt_only_true_alarm_free : forall ax pol s pf,
  wf_actx ax -> wf_pflow ax pf ->
  only_true (po_alarms (panalyze_stmt ax pol s pf)) = true ->
  palarm_free ax pol 1 s pf.
Proof.
  intros ax pol s pf Wax Wpf H.
  apply ptransfer_stmt_only_true_alarm_free; assumption.
Qed.

Theorem partitioned_zero_alarm_safety :
  forall fe ge ax pol s pf e le m t le' m' out,
    wf_actx ax -> ctx_ok ge ax e -> wf_pflow ax pf ->
    gamma_pflow_clight ax pf e le m ->
    only_true (po_alarms (panalyze_stmt ax pol s pf)) = true ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    gamma_pout_clight ax (panalyze_stmt ax pol s pf) out e le' m' /\
    palarm_free ax pol 1 s pf /\
    match s with
    | Scall _ _ _ | Sbuiltin _ _ _ _ | Sswitch _ _ | Sgoto _ => False
    | _ => True
    end.
Proof.
  intros fe ge ax pol s pf e le m t le' m' out Wax Hctx Wpf Gpf Hal Hex.
  assert (Haf : palarm_free ax pol 1 s pf)
    by (apply ptransfer_stmt_only_true_alarm_free; assumption).
  split; [| split].
  - eapply exec_stmt_partitioned_sound; eassumption.
  - exact Haf.
  - destruct s; try exact I; exact Haf.
Qed.

Theorem partitioned_zero_alarm_safety_none :
  forall fe ge ax pol s pf e le m t le' m' out,
    wf_actx ax -> ctx_ok ge ax e -> wf_pflow ax pf ->
    gamma_pflow_clight ax pf e le m ->
    po_alarms (panalyze_stmt ax pol s pf) = AlarmsetSpec.as_none ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    gamma_pout_clight ax (panalyze_stmt ax pol s pf) out e le' m' /\
    palarm_free ax pol 1 s pf /\
    match s with
    | Scall _ _ _ | Sbuiltin _ _ _ _ | Sswitch _ _ | Sgoto _ => False
    | _ => True
    end.
Proof.
  intros fe ge ax pol s pf e le m t le' m' out Wax Hctx Wpf Gpf Hal Hex.
  eapply partitioned_zero_alarm_safety; try eassumption.
  rewrite Hal. reflexivity.
Qed.

(** Concrete progress under zero-alarm partitioned [Sset]: the evaluated
    right-hand side is defined ([v <> Vundef]). *)
Theorem partitioned_Sset_no_alarm_defined :
  forall ge ax pol site id a pf e le m v,
    wf_actx ax -> ctx_ok ge ax e -> wf_pflow ax pf ->
    gamma_pflow_clight ax pf e le m ->
    palarm_free ax pol site (Sset id a) pf ->
    Clight.eval_expr ge e le m a v ->
    v <> Vundef.
Proof.
  intros ge ax pol site id a pf e le m v Wax Hctx [[_ Hf] _] (k & st & Hin & Gst) Haf Hev.
  cbn [palarm_free] in Haf.
  rewrite Forall_forall in Hf, Haf.
  destruct (Hf (k, st) Hin) as [_ Wst].
  specialize (Haf (k, st) Hin). cbn [snd] in Haf, Wst.
  eapply ClightBridge.eval_expr_clight_defined; try eassumption.
  apply ts_guard_alarms_true.
  exact (AlarmsetSpec.as_only_true_find _ (alarm_key AKInitialization site) Haf).
Qed.

(** Concrete store progress under zero-alarm partitioned [Sassign]: for any
    aligned non-wrapping target in a valid block, [Mem.storev] is defined
    and [assign_loc] holds. *)
Theorem partitioned_Sassign_no_alarm_progress :
  forall ge ax pol site a1 a2 pf e le m blk ofs bf chunk,
    wf_actx ax -> ctx_ok ge ax e -> wf_pflow ax pf ->
    gamma_pflow_clight ax pf e le m ->
    Clight.eval_lvalue ge e le m a1 blk ofs bf ->
    Mem.valid_block m blk ->
    access_mode (typeof a1) = By_value chunk ->
    (align_chunk chunk | Ptrofs.unsigned ofs) ->
    Ptrofs.unsigned ofs + size_chunk chunk <= Ptrofs.modulus ->
    palarm_free ax pol site (Sassign a1 a2) pf ->
    forall v, exists m',
      Mem.storev chunk m (Vptr blk ofs) v = Some m' /\
      assign_loc ge (typeof a1) m blk ofs bf v m'.
Proof.
  intros ge ax pol site a1 a2 pf e le m blk ofs bf chunk
    Wax Hctx [[_ Hf] _] (k & st & Hin & Gst) Hlv Hvb Hacc Hali Hno Haf.
  cbn [palarm_free] in Haf.
  rewrite Forall_forall in Hf, Haf.
  destruct (Hf (k, st) Hin) as [Hnb Wst].
  destruct (Haf (k, st) Hin) as (_ & _ & _ & Hws).
  cbn [snd] in Hnb, Wst, Hws.
  destruct st as [| tm mem al]; [contradiction |].
  destruct (ts_guard_ops_sound eops EngineApi.eng_ops_sound) as (_ & Hls & _).
  destruct (Hls ge ax site _ e le m a1 blk ofs bf Wax Wst Hctx Gst Hlv) as (Wl & _ & Gl).
  destruct Gst as [_ Gm]. cbn [cc_mem] in Gm.
  destruct (ts_write_status_valid ax a1 _ mem m blk (Ptrofs.unsigned ofs) chunk
              Wl Gm Gl Hvb Hacc Hali Hws) as (_ & Hfull & VA).
  rewrite (proj1 Hctx) in Hfull.
  pose proof (ts_lvalue_full_sound _ _ _ _ _ _ _ _ Hlv Hfull) as Hbf. subst bf.
  intros v.
  destruct (Mem.valid_access_store m chunk blk (Ptrofs.unsigned ofs) v VA) as [m' Hm'].
  assert (Hsv : Mem.storev chunk m (Vptr blk ofs) v = Some m').
  { cbn [Mem.storev].
    destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus) as [_ | Hc];
      [exact Hm' | contradiction]. }
  exists m'. split; [exact Hsv |].
  eapply assign_loc_value; eassumption.
Qed.

(** ========================================================================= *)
(** Section 5: Concrete non-vacuity witness with real CompCert memory         *)
(** ========================================================================= *)

(** Concrete witness program:
      int x;            (* var 1, base 1, 32-bit local in real CompCert Mem *)
      int i = 0;        (* temp 2 *)
      int acc = 0;      (* temp 3 *)
      while (i < 3) {
        acc = acc + i;
        i = i + 1;
      }
    Analyzed under [witness_cfg] ([slevel = 4], [auto_unroll_limit = 4],
    [merge_after_loop = true], [widen_delay = 2], [widen_period = 1],
    [nfuel = 0] for kernel [vm_compute] reduction) and under
    [witness_wto_cfg] ([auto_unroll_limit = 1], exercising Bourdoncle WTO
    widening with hint [3]). *)
Definition witness_var : EngineApi.api_var :=
  EngineApi.mk_api_var 1 1 32 false false.

Definition witness_eng_cfg : EngineApi.api_config :=
  EngineApi.mk_api_config [3] 8 0 [witness_var].

Definition witness_cfg : api_part_config :=
  mk_api_part_config witness_eng_cfg 4 true 4 4 SRAuto 2 1.

Definition witness_wto_cfg : api_part_config :=
  mk_api_part_config witness_eng_cfg 4 true 4 1 SRAuto 2 1.

Definition witness_temps : list EngineApi.api_temp :=
  [EngineApi.mk_api_temp 2 true 0 0; EngineApi.mk_api_temp 3 true 0 0].

Definition witness_init_flow : pflow :=
  api_p_init_flow witness_cfg witness_temps [].

Definition witness_loop_mini : EngineApi.mini_stmt :=
  EngineApi.MSwhile
    (EngineApi.MEbinop EngineApi.MBlt
       (EngineApi.MEtemp 2 EngineApi.MI32)
       (EngineApi.MEint 3 EngineApi.MI32)
       EngineApi.MI32)
    (EngineApi.MSseq
       (EngineApi.MSset 3
          (EngineApi.MEbinop EngineApi.MBadd
             (EngineApi.MEtemp 3 EngineApi.MI32)
             (EngineApi.MEtemp 2 EngineApi.MI32)
             EngineApi.MI32))
       (EngineApi.MSset 2
          (EngineApi.MEbinop EngineApi.MBadd
             (EngineApi.MEtemp 2 EngineApi.MI32)
             (EngineApi.MEint 1 EngineApi.MI32)
             EngineApi.MI32))).

Definition witness_loop_clight : statement :=
  EngineApi.mini_stmt_to_clight witness_loop_mini.

Lemma witness_result_zero_alarms :
  only_true
    (po_alarms
       (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_cfg)
          witness_loop_clight witness_init_flow)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma witness_result_exact_i :
  api_p_obs_flow_temp witness_cfg
    (po_normal
       (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_cfg)
          witness_loop_clight witness_init_flow)) 2 =
  EngineApi.mk_api_obs EngineApi.VKInt (Some 3) (Some 3) true true.
Proof. vm_compute. reflexivity. Qed.

Lemma witness_result_exact_acc :
  api_p_obs_flow_temp witness_cfg
    (po_normal
       (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_cfg)
          witness_loop_clight witness_init_flow)) 3 =
  EngineApi.mk_api_obs EngineApi.VKInt (Some 3) (Some 3) true true.
Proof. vm_compute. reflexivity. Qed.

Lemma witness_result_single_bucket :
  pflow_card
    (po_normal
       (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_cfg)
          witness_loop_clight witness_init_flow)) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma witness_wto_result_zero_alarms :
  only_true
    (po_alarms
       (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_wto_cfg)
          witness_loop_clight witness_init_flow)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma witness_wto_result_exact_i :
  api_p_obs_flow_temp witness_wto_cfg
    (po_normal
       (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_wto_cfg)
          witness_loop_clight witness_init_flow)) 2 =
  EngineApi.mk_api_obs EngineApi.VKInt (Some 3) (Some 3) true true.
Proof. vm_compute. reflexivity. Qed.

(** Real CompCert [Mem.empty] / [Mem.alloc] non-vacuity witness:
    allocating block [1] of size 4 bytes from [Mem.empty], binding local [x]
    to block [1] and temporaries [i = 0, acc = 0] yields a concrete Clight
    state inside [gamma_pflow_clight] of [witness_init_flow]; [panalyze_stmt]
    proves the concrete loop alarm-free ([palarm_free]), preserves exact final
    values [i = 3, acc = 3] under auto-unroll and [i = 3] under WTO residual
    widening, and over-approximates every concrete [ClightBigstep.exec_stmt]
    execution of the loop. *)
Local Transparent Mem.alloc.

Theorem partitioned_clight_loop_nonvacuity_witness :
  forall fe ge M blk,
    Mem.alloc Mem.empty 0 4 = (M, blk) ->
    genv_cenv ge = PTree.empty composite ->
    let e := PTree.set 1%positive (blk, Tint I32 Signed noattr) Clight.empty_env in
    let le :=
      PTree.set 2%positive (Vint (Int.repr 0))
        (PTree.set 3%positive (Vint (Int.repr 0)) (PTree.empty val)) in
    blk = 1%positive /\
    ctx_ok ge (api_p_actx witness_cfg) e /\
    gamma_pflow_clight (api_p_actx witness_cfg) witness_init_flow e le M /\
    only_true
      (po_alarms
         (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_cfg)
            witness_loop_clight witness_init_flow)) = true /\
    palarm_free (api_p_actx witness_cfg) (api_p_policy witness_cfg) 1
      witness_loop_clight witness_init_flow /\
    api_p_obs_flow_temp witness_cfg
      (po_normal
         (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_cfg)
            witness_loop_clight witness_init_flow)) 2 =
      EngineApi.mk_api_obs EngineApi.VKInt (Some 3) (Some 3) true true /\
    api_p_obs_flow_temp witness_cfg
      (po_normal
         (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_cfg)
            witness_loop_clight witness_init_flow)) 3 =
      EngineApi.mk_api_obs EngineApi.VKInt (Some 3) (Some 3) true true /\
    pflow_card
      (po_normal
         (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_cfg)
            witness_loop_clight witness_init_flow)) = 1%nat /\
    only_true
      (po_alarms
         (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_wto_cfg)
            witness_loop_clight witness_init_flow)) = true /\
    api_p_obs_flow_temp witness_wto_cfg
      (po_normal
         (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_wto_cfg)
            witness_loop_clight witness_init_flow)) 2 =
      EngineApi.mk_api_obs EngineApi.VKInt (Some 3) (Some 3) true true /\
    (forall t le' M' out,
       ClightBigstep.exec_stmt fe ge e le M witness_loop_clight t le' M' out ->
       gamma_pout_clight (api_p_actx witness_cfg)
         (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_cfg)
            witness_loop_clight witness_init_flow) out e le' M' /\
       gamma_pout_clight (api_p_actx witness_cfg)
         (panalyze_stmt (api_p_actx witness_cfg) (api_p_policy witness_wto_cfg)
            witness_loop_clight witness_init_flow) out e le' M').
Proof.
  intros fe ge M blk Hal Hce e le.
  assert (Hc : PMap.get blk (Mem.mem_contents M) = ZMap.init Undef).
  { pose proof Hal as H'. unfold Mem.alloc in H'. injection H' as HM HB.
    rewrite <- HM, <- HB. cbn [Mem.mem_contents]. apply PMap.gss. }
  assert (Hblk : blk = 1%positive).
  { rewrite (Mem.alloc_result _ _ _ _ _ Hal). apply Mem.nextblock_empty. }
  assert (Hnb : Mem.nextblock M = 2%positive).
  { rewrite (Mem.nextblock_alloc _ _ _ _ _ Hal), Mem.nextblock_empty. reflexivity. }
  subst blk.
  assert (Hctx : ctx_ok ge (api_p_actx witness_cfg) e).
  { split; [cbn [api_p_actx EngineApi.api_actx ax_cenv]; symmetry; exact Hce |].
    intros id b l Hf Hd.
    change (ax_vars (api_p_actx witness_cfg)) with [(1, 1)] in Hf.
    apply LmapBitwise.am_find_some_In in Hf. destruct Hf as [Hf | []].
    injection Hf as Hid Hb. subst b id. unfold e in Hd.
    rewrite PTree.gss in Hd. destruct Hd as [[ty Hd] | [Hd _]].
    - injection Hd as Hl _. subst l. reflexivity.
    - discriminate Hd. }
  assert (Ginit : gamma_pflow_clight (api_p_actx witness_cfg) witness_init_flow e le M).
  { unfold gamma_pflow_clight, witness_init_flow, api_p_init_flow.
    apply pflow_singleton_sound.
    apply ClightBridge.api_init_state_gamma_fresh.
    - intros t v [<- | [<- | []]] _ Hle; cbn [EngineApi.tp_id] in Hle.
      + change (Z.to_pos 2) with 2%positive in Hle. unfold le in Hle.
        rewrite PTree.gss in Hle. injection Hle as <-.
        cbn [ClightBridge.temp_in_range EngineApi.tp_signed EngineApi.tp_lo EngineApi.tp_hi].
        rewrite Int.signed_repr by (vm_compute; split; discriminate). lia.
      + change (Z.to_pos 3) with 3%positive in Hle. unfold le in Hle.
        rewrite PTree.gso in Hle by discriminate.
        rewrite PTree.gss in Hle. injection Hle as <-.
        cbn [ClightBridge.temp_in_range EngineApi.tp_signed EngineApi.tp_lo EngineApi.tp_hi].
        rewrite Int.signed_repr by (vm_compute; split; discriminate). lia.
    - intros b Hb Hv q.
      assert (Eb : b = 1).
      { unfold Mem.valid_block, Plt in Hv. rewrite Hnb in Hv.
        assert (Z.to_pos b = 1%positive) by lia.
        rewrite <- (Z2Pos.id b Hb). congruence. }
      subst b.
      pose (cs0 := mk_cstate (fun _ => false)
                     (fun _ => mem_of_contents cc_le (ZMap.init Undef))).
      assert (Hme : ModelCompCertBridge.match_env
                      (EngineApi.api_menv (EngineApi.ac_vars witness_eng_cfg)) M
                      (ModelCompCertBridge.cs_alloc cc_le cs0 (Z.pos 1))).
      { apply ModelCompCertBridge.compcert_alloc_match_env with (M := Mem.empty) (n := 4).
        - lia.
        - apply EngineApi.eng_menv_wf.
        - intros b' _ Hl. discriminate Hl.
        - reflexivity.
        - reflexivity.
        - exact Hal. }
      exact (Hme 1 ltac:(lia) eq_refl q).
    - intros b v Hb Hf Hs.
      change (EngineApi.eng_base_table (EngineApi.ac_vars witness_eng_cfg))
        with [(1, witness_var)] in Hf.
      apply LmapBitwise.am_find_some_In in Hf. destruct Hf as [Hf | []].
      injection Hf as Hb1 Hv1. subst b v.
      change (Z.to_pos 1) with 1%positive. split; [| split].
      + unfold Mem.valid_block, Plt. rewrite Hnb. lia.
      + exists 4. split; [lia | reflexivity].
      + exact Hc. }
  assert (Haf : palarm_free (api_p_actx witness_cfg) (api_p_policy witness_cfg) 1
                  witness_loop_clight witness_init_flow).
  { apply panalyze_stmt_only_true_alarm_free.
    - apply api_p_actx_wf.
    - apply api_p_init_flow_wf.
    - exact witness_result_zero_alarms. }
  split; [reflexivity |].
  split; [exact Hctx |].
  split; [exact Ginit |].
  split; [exact witness_result_zero_alarms |].
  split; [exact Haf |].
  split; [exact witness_result_exact_i |].
  split; [exact witness_result_exact_acc |].
  split; [exact witness_result_single_bucket |].
  split; [exact witness_wto_result_zero_alarms |].
  split; [exact witness_wto_result_exact_i |].
  intros t le' M' out Hex. split.
  - eapply exec_stmt_partitioned_sound;
      [apply api_p_actx_wf | exact Hctx | apply api_p_init_flow_wf | exact Ginit | exact Hex].
  - eapply exec_stmt_partitioned_sound;
      [apply api_p_actx_wf | exact Hctx | apply api_p_init_flow_wf | exact Ginit | exact Hex].
Qed.
