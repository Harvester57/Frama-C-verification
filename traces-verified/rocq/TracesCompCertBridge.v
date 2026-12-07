(** * TracesCompCertBridge: Direct Upstream CompCert 3.18 Clight Bridge.

    Imports upstream CompCert 3.18 directly ([compcert.lib.*],
    [compcert.common.*], [compcert.cfrontend.*]) with zero manual CompCert
    mirrors, bridging [ClightBigstep.exec_stmt] and [ClightBigstep.eval_funcall]
    to [TracesVerified.{TracesTypes,TracesGraph,TracesDomain,TracesApi}].

    Contents:
    1. Clight labeling map ([clight_trace_env]) and instrumented big-step
       Clight execution-trace relations ([exec_stmt_tr], [exec_sloop_tr],
       [eval_funcall_tr]) with exact projection and completeness equivalence
       theorems to upstream [ClightBigstep.exec_stmt] and [eval_funcall].
    2. Outcome-indexed trace soundness framework and statement soundness for
       [Sskip], [Sbreak], [Scontinue], [Sreturn], [Sset], [Sassign],
       [Sbuiltin], [Ssequence], and [Sifthenelse] (true branch, false branch,
       and abstract branch join).
    3. [Sloop] soundness over arbitrary finite iterations + loop exit,
       bridging [traces_enter_loop], [traces_widen] ([LUnrollLoop] to
       [LOpenLoop]), [traces_incr_loop_counter], [LOpenLoop] cycle closure,
       and [traces_leave_loop].
    4. [Scall] and [eval_funcall] soundness for internal calls, external
       (declared-only) calls, arbitrary-depth recursive calls, and
       [Mem_exec] [traces_filter]/[traces_reuse] replay.
    5. Concrete end-to-end worked Clight examples (branch join, arbitrary-
       iteration widened [Sloop], and [Scall] + [Mem_exec] replay). *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From ModelVerified Require Import ModelTypes.
From TracesVerified Require Import TracesTypes TracesGraph TracesDomain TracesApi.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Clight Labeling Map and Instrumented Concrete Trace Semantics  *)
(** ========================================================================= *)

Record clight_trace_env : Type := mk_clight_trace_env {
  cte_stmt_id : statement -> Z;
  cte_expr_id : expr -> Z;
  cte_type_id : type -> Z;
  cte_ident_id : ident -> Z;
  cte_func_id : fundef -> Z;
}.

Fixpoint clight_call_args (cte : clight_trace_env)
  (params : list (ident * type)) (al : list expr) : list call_arg :=
  match params, al with
  | (id, ty) :: ps, a :: rest =>
      (cte_ident_id cte id, cte_type_id cte ty, cte_expr_id cte a)
      :: clight_call_args cte ps rest
  | _, _ => []
  end.

Definition clight_ext_call_args (cte : clight_trace_env)
  (al : list expr) : list call_arg :=
  map (fun a => (0, cte_type_id cte (typeof a), cte_expr_id cte a)) al.

Definition clight_local_vars (cte : clight_trace_env) (f : function) : list Z :=
  map (fun '(id, _) => cte_ident_id cte id) (fn_vars f).

Definition clight_opt_ident (cte : clight_trace_env)
  (optid : option ident) : option Z :=
  match optid with
  | Some id => Some (cte_ident_id cte id)
  | None => None
  end.

Definition scall_wrap_trace (cte : clight_trace_env)
  (optid : option ident) (a : expr) (al : list expr) (f : fundef)
  (tr_body : concrete_trace) : concrete_trace :=
  match f with
  | Internal fn =>
      start_call_def_events
        (cte_stmt_id cte (Scall optid a al))
        (cte_func_id cte (Internal fn))
        (clight_call_args cte (fn_params fn) al) ++
      tr_body ++ [EvMsg msg_finalize_call]
  | External ef targs tres cconv =>
      start_call_decl_events
        (cte_func_id cte (External ef targs tres cconv))
        (clight_ext_call_args cte al)
        (clight_opt_ident cte optid) ++
      tr_body
  end.

(** Instrumented big-step Clight semantics recording concrete [TracesTypes]
    execution traces directly along upstream [ClightBigstep] transitions.
    [exec_sloop_tr] records the inner iteration sequence of [Sloop s1 s2],
    while [exec_tr_Sloop] wraps the full loop execution once with
    [EvMsg msg_enter_loop] and [EvMsg msg_leave_loop]. *)
Inductive exec_stmt_tr
  (fe : genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop)
  (ge : genv) (cte : clight_trace_env)
  : env -> temp_env -> mem -> statement -> trace ->
    temp_env -> mem -> outcome -> concrete_trace -> Prop :=
| exec_tr_Sskip : forall e le m,
    exec_stmt_tr fe ge cte e le m Sskip
      E0 le m Out_normal []
| exec_tr_Sassign : forall e le m a1 a2 loc ofs bf v2 v m',
    eval_lvalue ge e le m a1 loc ofs bf ->
    eval_expr ge e le m a2 v2 ->
    sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
    assign_loc ge (typeof a1) m loc ofs bf v m' ->
    exec_stmt_tr fe ge cte e le m (Sassign a1 a2)
      E0 le m' Out_normal
      [EvAssign (cte_stmt_id cte (Sassign a1 a2))
                (cte_expr_id cte a1)
                (cte_type_id cte (typeof a1))
                (cte_expr_id cte a2)]
| exec_tr_Sset : forall e le m id a v,
    eval_expr ge e le m a v ->
    exec_stmt_tr fe ge cte e le m (Sset id a)
      E0 (PTree.set id v le) m Out_normal
      [EvAssign (cte_stmt_id cte (Sset id a))
                (cte_ident_id cte id)
                (cte_type_id cte (typeof a))
                (cte_expr_id cte a)]
| exec_tr_Scall : forall e le m optid a al tyargs tyres cconv vf vargs f t m' vres tr_call,
    classify_fun (typeof a) = fun_case_f tyargs tyres cconv ->
    eval_expr ge e le m a vf ->
    eval_exprlist ge e le m al tyargs vargs ->
    Genv.find_funct ge vf = Some f ->
    type_of_fundef f = Tfunction tyargs tyres cconv ->
    eval_funcall_tr fe ge cte m f vargs t m' vres tr_call ->
    exec_stmt_tr fe ge cte e le m (Scall optid a al)
      t (set_opttemp optid vres le) m' Out_normal
      (scall_wrap_trace cte optid a al f tr_call)
| exec_tr_Sbuiltin : forall e le m optid ef al tyargs vargs t m' vres,
    eval_exprlist ge e le m al tyargs vargs ->
    external_call ef ge vargs m t vres m' ->
    exec_stmt_tr fe ge cte e le m (Sbuiltin optid ef tyargs al)
      t (set_opttemp optid vres le) m' Out_normal
      [EvMsg msg_builtin]
| exec_tr_Sseq_1 : forall e le m s1 s2 t1 le1 m1 t2 le2 m2 out tr1 tr2,
    exec_stmt_tr fe ge cte e le m s1 t1 le1 m1 Out_normal tr1 ->
    exec_stmt_tr fe ge cte e le1 m1 s2 t2 le2 m2 out tr2 ->
    exec_stmt_tr fe ge cte e le m (Ssequence s1 s2)
      (t1 ** t2) le2 m2 out (tr1 ++ tr2)
| exec_tr_Sseq_2 : forall e le m s1 s2 t1 le1 m1 out tr1,
    exec_stmt_tr fe ge cte e le m s1 t1 le1 m1 out tr1 ->
    out <> Out_normal ->
    exec_stmt_tr fe ge cte e le m (Ssequence s1 s2)
      t1 le1 m1 out tr1
| exec_tr_Sifthenelse : forall e le m a s1 s2 v1 b t le' m' out tr_br,
    eval_expr ge e le m a v1 ->
    bool_val v1 (typeof a) m = Some b ->
    exec_stmt_tr fe ge cte e le m (if b then s1 else s2) t le' m' out tr_br ->
    exec_stmt_tr fe ge cte e le m (Sifthenelse a s1 s2)
      t le' m' out
      (EvAssume (cte_stmt_id cte (Sifthenelse a s1 s2)) (cte_expr_id cte a) b :: tr_br)
| exec_tr_Sreturn_none : forall e le m,
    exec_stmt_tr fe ge cte e le m (Sreturn None)
      E0 le m (Out_return None) []
| exec_tr_Sreturn_some : forall e le m a v,
    eval_expr ge e le m a v ->
    exec_stmt_tr fe ge cte e le m (Sreturn (Some a))
      E0 le m (Out_return (Some (v, typeof a))) []
| exec_tr_Sbreak : forall e le m,
    exec_stmt_tr fe ge cte e le m Sbreak
      E0 le m Out_break []
| exec_tr_Scontinue : forall e le m,
    exec_stmt_tr fe ge cte e le m Scontinue
      E0 le m Out_continue []
| exec_tr_Sloop : forall e le m s1 s2 t le' m' out tr_loop,
    exec_sloop_tr fe ge cte e le m s1 s2 t le' m' out tr_loop ->
    exec_stmt_tr fe ge cte e le m (Sloop s1 s2)
      t le' m' out
      ([EvMsg msg_enter_loop] ++ tr_loop ++ [EvMsg msg_leave_loop])
| exec_tr_Sswitch : forall e le m a t v n sl le1 m1 out tr_sw,
    eval_expr ge e le m a v ->
    sem_switch_arg v (typeof a) = Some n ->
    exec_stmt_tr fe ge cte e le m (seq_of_labeled_statement (select_switch n sl))
      t le1 m1 out tr_sw ->
    exec_stmt_tr fe ge cte e le m (Sswitch a sl)
      t le1 m1 (outcome_switch out)
      (EvAssume (cte_stmt_id cte (Sswitch a sl)) n true :: tr_sw)

with exec_sloop_tr
  (fe : genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop)
  (ge : genv) (cte : clight_trace_env)
  : env -> temp_env -> mem -> statement -> statement -> trace ->
    temp_env -> mem -> outcome -> concrete_trace -> Prop :=
| exec_sloop_tr_stop1 : forall e le m s1 s2 t le' m' out' out tr1,
    exec_stmt_tr fe ge cte e le m s1 t le' m' out' tr1 ->
    out_break_or_return out' out ->
    exec_sloop_tr fe ge cte e le m s1 s2 t le' m' out tr1
| exec_sloop_tr_stop2 : forall e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out tr1 tr2,
    exec_stmt_tr fe ge cte e le m s1 t1 le1 m1 out1 tr1 ->
    out_normal_or_continue out1 ->
    exec_stmt_tr fe ge cte e le1 m1 s2 t2 le2 m2 out2 tr2 ->
    out_break_or_return out2 out ->
    exec_sloop_tr fe ge cte e le m s1 s2 (t1 ** t2) le2 m2 out (tr1 ++ tr2)
| exec_sloop_tr_loop : forall e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out tr1 tr2 tr3,
    exec_stmt_tr fe ge cte e le m s1 t1 le1 m1 out1 tr1 ->
    out_normal_or_continue out1 ->
    exec_stmt_tr fe ge cte e le1 m1 s2 t2 le2 m2 Out_normal tr2 ->
    exec_sloop_tr fe ge cte e le2 m2 s1 s2 t3 le3 m3 out tr3 ->
    exec_sloop_tr fe ge cte e le m s1 s2 (t1 ** t2 ** t3) le3 m3 out (tr1 ++ tr2 ++ tr3)

with eval_funcall_tr
  (fe : genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop)
  (ge : genv) (cte : clight_trace_env)
  : mem -> fundef -> list val -> trace -> mem -> val -> concrete_trace -> Prop :=
| eval_funcall_tr_internal : forall m f vargs t e le1 le2 m1 m2 out vres m3 tr_body,
    fe ge f vargs m e le1 m1 ->
    exec_stmt_tr fe ge cte e le1 m1 (fn_body f) t le2 m2 out tr_body ->
    outcome_result_value out (fn_return f) vres m2 ->
    Mem.free_list m2 (blocks_of_env ge e) = Some m3 ->
    eval_funcall_tr fe ge cte m (Internal f) vargs t m3 vres
      ([EvEnterScope (cte_func_id cte (Internal f)) (clight_local_vars cte f)] ++
       tr_body ++
       [EvLeaveScope (cte_func_id cte (Internal f)) (clight_local_vars cte f)])
| eval_funcall_tr_external : forall m ef targs tres cconv vargs t vres m',
    external_call ef ge vargs m t vres m' ->
    eval_funcall_tr fe ge cte m (External ef targs tres cconv) vargs t m' vres [].

Scheme exec_stmt_tr_ind2 := Minimality for exec_stmt_tr Sort Prop
  with exec_sloop_tr_ind2 := Minimality for exec_sloop_tr Sort Prop
  with eval_funcall_tr_ind2 := Minimality for eval_funcall_tr Sort Prop.

Combined Scheme exec_tr_mut_ind from
  exec_stmt_tr_ind2, exec_sloop_tr_ind2, eval_funcall_tr_ind2.

(** Exact projection from instrumented execution to upstream [ClightBigstep]. *)
Lemma exec_tr_implies_clight_mut : forall fe ge cte,
  (forall e le m s t le' m' out tr,
     exec_stmt_tr fe ge cte e le m s t le' m' out tr ->
     exec_stmt fe ge e le m s t le' m' out) /\
  (forall e le m s1 s2 t le' m' out tr,
     exec_sloop_tr fe ge cte e le m s1 s2 t le' m' out tr ->
     exec_stmt fe ge e le m (Sloop s1 s2) t le' m' out) /\
  (forall m fd vargs t m' vres tr,
     eval_funcall_tr fe ge cte m fd vargs t m' vres tr ->
     eval_funcall fe ge m fd vargs t m' vres).
Proof.
  intros fe ge cte.
  apply exec_tr_mut_ind; intros;
    try (econstructor; eassumption);
    try assumption.
Qed.

Theorem exec_stmt_tr_implies_exec_stmt : forall fe ge cte e le m s t le' m' out tr,
  exec_stmt_tr fe ge cte e le m s t le' m' out tr ->
  exec_stmt fe ge e le m s t le' m' out.
Proof.
  intros fe ge cte. exact (proj1 (exec_tr_implies_clight_mut fe ge cte)).
Qed.

Theorem exec_sloop_tr_implies_exec_stmt : forall fe ge cte e le m s1 s2 t le' m' out tr,
  exec_sloop_tr fe ge cte e le m s1 s2 t le' m' out tr ->
  exec_stmt fe ge e le m (Sloop s1 s2) t le' m' out.
Proof.
  intros fe ge cte. exact (proj1 (proj2 (exec_tr_implies_clight_mut fe ge cte))).
Qed.

Theorem eval_funcall_tr_implies_eval_funcall : forall fe ge cte m fd vargs t m' vres tr,
  eval_funcall_tr fe ge cte m fd vargs t m' vres tr ->
  eval_funcall fe ge m fd vargs t m' vres.
Proof.
  intros fe ge cte. exact (proj2 (proj2 (exec_tr_implies_clight_mut fe ge cte))).
Qed.

(** Exact completeness: every upstream [ClightBigstep] execution admits an
    instrumented concrete trace. *)
Lemma clight_implies_exists_tr_mut : forall fe ge cte,
  (forall e le m s t le' m' out,
     exec_stmt fe ge e le m s t le' m' out ->
     exists tr, exec_stmt_tr fe ge cte e le m s t le' m' out tr) /\
  (forall m fd vargs t m' vres,
     eval_funcall fe ge m fd vargs t m' vres ->
     exists tr, eval_funcall_tr fe ge cte m fd vargs t m' vres tr).
Proof.
  intros fe ge cte.
  apply exec_stmt_funcall_ind; intros.
  - exists []. constructor.
  - eexists. eapply exec_tr_Sassign; eassumption.
  - eexists. eapply exec_tr_Sset; eassumption.
  - destruct H5 as [tr_c Htrc]. eexists. eapply exec_tr_Scall; eassumption.
  - eexists. eapply exec_tr_Sbuiltin; eassumption.
  - destruct H0 as [tr1 Htr1], H2 as [tr2 Htr2]. eexists. eapply exec_tr_Sseq_1; eassumption.
  - destruct H0 as [tr1 Htr1]. eexists. eapply exec_tr_Sseq_2; eassumption.
  - destruct H2 as [tr_b Htrb]. eexists. eapply exec_tr_Sifthenelse; eassumption.
  - exists []. constructor.
  - exists []. econstructor; eassumption.
  - exists []. constructor.
  - exists []. constructor.
  - destruct H0 as [tr1 Htr1]. eexists. eapply exec_tr_Sloop.
    eapply exec_sloop_tr_stop1; eassumption.
  - destruct H0 as [tr1 Htr1], H3 as [tr2 Htr2]. eexists. eapply exec_tr_Sloop.
    eapply exec_sloop_tr_stop2; eassumption.
  - destruct H0 as [tr1 Htr1], H3 as [tr2 Htr2], H5 as [tr3 Htr3].
    inversion Htr3 as [ | | | | | | | | | | | | ? ? ? ? ? ? ? ? ? tr_inner Hsl | ]; subst.
    eexists. eapply exec_tr_Sloop.
    eapply exec_sloop_tr_loop; eassumption.
  - destruct H2 as [tr_s Htrs]. eexists. eapply exec_tr_Sswitch; eassumption.
  - destruct H1 as [tr_b Htrb]. eexists. eapply eval_funcall_tr_internal; eassumption.
  - exists []. eapply eval_funcall_tr_external; eassumption.
Qed.

Theorem exec_stmt_implies_exists_tr : forall fe ge cte e le m s t le' m' out,
  exec_stmt fe ge e le m s t le' m' out ->
  exists tr, exec_stmt_tr fe ge cte e le m s t le' m' out tr.
Proof.
  intros fe ge cte. exact (proj1 (clight_implies_exists_tr_mut fe ge cte)).
Qed.

Theorem eval_funcall_implies_exists_tr : forall fe ge cte m fd vargs t m' vres,
  eval_funcall fe ge m fd vargs t m' vres ->
  exists tr, eval_funcall_tr fe ge cte m fd vargs t m' vres tr.
Proof.
  intros fe ge cte. exact (proj2 (clight_implies_exists_tr_mut fe ge cte)).
Qed.

(** ========================================================================= *)
(** Section 2: Hoare-Style Trace Soundness and Core Clight Statements         *)
(** ========================================================================= *)

Definition clight_trace_out_gamma
    (post_norm post_cont post_brk post_ret : trace_state)
    (out : outcome) (tr : concrete_trace) : Prop :=
  match out with
  | Out_normal => gamma_trace post_norm tr
  | Out_continue => gamma_trace post_cont tr
  | Out_break => gamma_trace post_brk tr
  | Out_return _ => gamma_trace post_ret tr
  end.

Definition clight_stmt_trace_sound
    (fe : genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop)
    (ge : genv) (cte : clight_trace_env) (e : env) (s : statement)
    (pre post_norm post_cont post_brk post_ret : trace_state) : Prop :=
  forall le m t le' m' out tr_pre tr_s,
    gamma_trace pre tr_pre ->
    exec_stmt_tr fe ge cte e le m s t le' m' out tr_s ->
    clight_trace_out_gamma post_norm post_cont post_brk post_ret out (tr_pre ++ tr_s).

(** Consequence / weakening rule via [traces_is_included]. *)
Theorem bridge_stmt_weaken : forall fe ge cte e s
    pre pre' pn pn' pc pc' pb pb' pr pr',
  traces_is_included pre' pre = true ->
  traces_is_included pn pn' = true ->
  traces_is_included pc pc' = true ->
  traces_is_included pb pb' = true ->
  traces_is_included pr pr' = true ->
  clight_stmt_trace_sound fe ge cte e s pre pn pc pb pr ->
  clight_stmt_trace_sound fe ge cte e s pre' pn' pc' pb' pr'.
Proof.
  intros fe ge cte e s pre pre' pn pn' pc pc' pb pb' pr pr'
         Hpre Hpn Hpc Hpb Hpr Hs le m t le' m' out tr_pre tr_s Hg Hex.
  pose proof (traces_is_included_sound _ _ _ Hpre Hg) as Hg0.
  pose proof (Hs _ _ _ _ _ _ _ _ Hg0 Hex) as Ho.
  destruct out; simpl in *;
    eapply traces_is_included_sound; eassumption.
Qed.

(** *** [Sskip], [Sbreak], [Scontinue], [Sreturn] *)

Theorem bridge_stmt_sskip : forall fe ge cte e pre pc pb pr,
  clight_stmt_trace_sound fe ge cte e Sskip pre pre pc pb pr.
Proof.
  intros fe ge cte e pre pc pb pr le m t le' m' out tr_pre tr_s Hg Hex.
  inversion Hex; subst. simpl. rewrite app_nil_r. exact Hg.
Qed.

Theorem bridge_stmt_sbreak : forall fe ge cte e pre pn pc pr,
  clight_stmt_trace_sound fe ge cte e Sbreak pre pn pc pre pr.
Proof.
  intros fe ge cte e pre pn pc pr le m t le' m' out tr_pre tr_s Hg Hex.
  inversion Hex; subst. simpl. rewrite app_nil_r. exact Hg.
Qed.

Theorem bridge_stmt_scontinue : forall fe ge cte e pre pn pb pr,
  clight_stmt_trace_sound fe ge cte e Scontinue pre pn pre pb pr.
Proof.
  intros fe ge cte e pre pn pb pr le m t le' m' out tr_pre tr_s Hg Hex.
  inversion Hex; subst. simpl. rewrite app_nil_r. exact Hg.
Qed.

Theorem bridge_stmt_sreturn_none : forall fe ge cte e pre pn pc pb,
  clight_stmt_trace_sound fe ge cte e (Sreturn None) pre pn pc pb pre.
Proof.
  intros fe ge cte e pre pn pc pb le m t le' m' out tr_pre tr_s Hg Hex.
  inversion Hex; subst. simpl. rewrite app_nil_r. exact Hg.
Qed.

Theorem bridge_stmt_sreturn_some : forall fe ge cte e a pre pn pc pb,
  clight_stmt_trace_sound fe ge cte e (Sreturn (Some a)) pre pn pc pb pre.
Proof.
  intros fe ge cte e a pre pn pc pb le m t le' m' out tr_pre tr_s Hg Hex.
  inversion Hex; subst. simpl. rewrite app_nil_r. exact Hg.
Qed.

(** *** [Sset], [Sassign], [Sbuiltin] *)

Theorem bridge_stmt_sset : forall fe ge cte e id a pre pc pb pr,
  is_declared_call pre = false ->
  clight_stmt_trace_sound fe ge cte e (Sset id a)
    pre
    (traces_assign (cte_stmt_id cte (Sset id a))
                   (cte_ident_id cte id)
                   (cte_type_id cte (typeof a))
                   (cte_expr_id cte a)
                   pre)
    pc pb pr.
Proof.
  intros fe ge cte e id a pre pc pb pr Hdecl le m t le' m' out tr_pre tr_s Hg Hex.
  inversion Hex; subst. simpl.
  apply traces_assign_sound; assumption.
Qed.

Theorem bridge_stmt_sassign : forall fe ge cte e a1 a2 pre pc pb pr,
  is_declared_call pre = false ->
  clight_stmt_trace_sound fe ge cte e (Sassign a1 a2)
    pre
    (traces_assign (cte_stmt_id cte (Sassign a1 a2))
                   (cte_expr_id cte a1)
                   (cte_type_id cte (typeof a1))
                   (cte_expr_id cte a2)
                   pre)
    pc pb pr.
Proof.
  intros fe ge cte e a1 a2 pre pc pb pr Hdecl le m t le' m' out tr_pre tr_s Hg Hex.
  inversion Hex; subst. simpl.
  apply traces_assign_sound; assumption.
Qed.

Theorem bridge_stmt_sbuiltin : forall fe ge cte e optid ef tyargs al pre pc pb pr,
  is_declared_call pre = false ->
  clight_stmt_trace_sound fe ge cte e (Sbuiltin optid ef tyargs al)
    pre (traces_builtin pre) pc pb pr.
Proof.
  intros fe ge cte e optid ef tyargs al pre pc pb pr Hdecl le m t le' m' out tr_pre tr_s Hg Hex.
  inversion Hex; subst. simpl.
  apply traces_builtin_sound; assumption.
Qed.

(** *** [Ssequence] *)

Theorem bridge_stmt_ssequence : forall fe ge cte e s1 s2
    pre mid pn pc1 pb1 pr1 pc2 pb2 pr2,
  clight_stmt_trace_sound fe ge cte e s1 pre mid pc1 pb1 pr1 ->
  clight_stmt_trace_sound fe ge cte e s2 mid pn pc2 pb2 pr2 ->
  clight_stmt_trace_sound fe ge cte e (Ssequence s1 s2)
    pre pn
    (traces_join pc1 pc2)
    (traces_join pb1 pb2)
    (traces_join pr1 pr2).
Proof.
  intros fe ge cte e s1 s2 pre mid pn pc1 pb1 pr1 pc2 pb2 pr2
         Hs1 Hs2 le m t le' m' out tr_pre tr_s Hg Hex.
  inversion Hex as [ | | | | |
                     ? ? ? ? ? t1 le1 m1 t2 le2 m2 out2 tr1 tr2 H1 H2
                   | ? ? ? ? ? t1 le1 m1 out1 tr1 H1 Hne | | | | | | | ]; subst.
  - pose proof (Hs1 _ _ _ _ _ _ _ _ Hg H1) as Hmid. simpl in Hmid.
    rewrite app_assoc.
    pose proof (Hs2 _ _ _ _ _ _ _ _ Hmid H2) as Ho2.
    destruct out; simpl in *;
      try exact Ho2;
      apply traces_join_sound_r; exact Ho2.
  - pose proof (Hs1 _ _ _ _ _ _ _ _ Hg H1) as Ho1.
    destruct out; simpl in *;
      try contradiction;
      apply traces_join_sound_l; exact Ho1.
Qed.

(** *** [Sifthenelse]: true branch, false branch, and joined post-state *)

Theorem bridge_stmt_sifthenelse_true : forall fe ge cte e a s1 s2
    pre pn_t pc_t pb_t pr_t le m v1 t le' m' out tr_pre tr_s,
  is_declared_call pre = false ->
  gamma_trace pre tr_pre ->
  eval_expr ge e le m a v1 ->
  bool_val v1 (typeof a) m = Some true ->
  clight_stmt_trace_sound fe ge cte e s1
    (traces_assume (cte_stmt_id cte (Sifthenelse a s1 s2)) (cte_expr_id cte a) true pre)
    pn_t pc_t pb_t pr_t ->
  exec_stmt_tr fe ge cte e le m s1 t le' m' out tr_s ->
  clight_trace_out_gamma pn_t pc_t pb_t pr_t out
    (tr_pre ++ (EvAssume (cte_stmt_id cte (Sifthenelse a s1 s2)) (cte_expr_id cte a) true :: tr_s)).
Proof.
  intros fe ge cte e a s1 s2 pre pn_t pc_t pb_t pr_t
         le m v1 t le' m' out tr_pre tr_s Hdecl Hg _ _ Hs1 Hex1.
  replace (tr_pre ++ EvAssume (cte_stmt_id cte (Sifthenelse a s1 s2)) (cte_expr_id cte a) true :: tr_s)
    with ((tr_pre ++ [EvAssume (cte_stmt_id cte (Sifthenelse a s1 s2)) (cte_expr_id cte a) true]) ++ tr_s)
    by (rewrite <- app_assoc; reflexivity).
  eapply Hs1; [apply traces_assume_sound; assumption | exact Hex1].
Qed.

Theorem bridge_stmt_sifthenelse_false : forall fe ge cte e a s1 s2
    pre pn_f pc_f pb_f pr_f le m v1 t le' m' out tr_pre tr_s,
  is_declared_call pre = false ->
  gamma_trace pre tr_pre ->
  eval_expr ge e le m a v1 ->
  bool_val v1 (typeof a) m = Some false ->
  clight_stmt_trace_sound fe ge cte e s2
    (traces_assume (cte_stmt_id cte (Sifthenelse a s1 s2)) (cte_expr_id cte a) false pre)
    pn_f pc_f pb_f pr_f ->
  exec_stmt_tr fe ge cte e le m s2 t le' m' out tr_s ->
  clight_trace_out_gamma pn_f pc_f pb_f pr_f out
    (tr_pre ++ (EvAssume (cte_stmt_id cte (Sifthenelse a s1 s2)) (cte_expr_id cte a) false :: tr_s)).
Proof.
  intros fe ge cte e a s1 s2 pre pn_f pc_f pb_f pr_f
         le m v1 t le' m' out tr_pre tr_s Hdecl Hg _ _ Hs2 Hex2.
  replace (tr_pre ++ EvAssume (cte_stmt_id cte (Sifthenelse a s1 s2)) (cte_expr_id cte a) false :: tr_s)
    with ((tr_pre ++ [EvAssume (cte_stmt_id cte (Sifthenelse a s1 s2)) (cte_expr_id cte a) false]) ++ tr_s)
    by (rewrite <- app_assoc; reflexivity).
  eapply Hs2; [apply traces_assume_sound; assumption | exact Hex2].
Qed.

Theorem bridge_stmt_sifthenelse_join : forall fe ge cte e a s1 s2
    pre pn_t pc_t pb_t pr_t pn_f pc_f pb_f pr_f,
  is_declared_call pre = false ->
  clight_stmt_trace_sound fe ge cte e s1
    (traces_assume (cte_stmt_id cte (Sifthenelse a s1 s2)) (cte_expr_id cte a) true pre)
    pn_t pc_t pb_t pr_t ->
  clight_stmt_trace_sound fe ge cte e s2
    (traces_assume (cte_stmt_id cte (Sifthenelse a s1 s2)) (cte_expr_id cte a) false pre)
    pn_f pc_f pb_f pr_f ->
  clight_stmt_trace_sound fe ge cte e (Sifthenelse a s1 s2)
    pre
    (traces_join pn_t pn_f)
    (traces_join pc_t pc_f)
    (traces_join pb_t pb_f)
    (traces_join pr_t pr_f).
Proof.
  intros fe ge cte e a s1 s2 pre pn_t pc_t pb_t pr_t pn_f pc_f pb_f pr_f
         Hdecl Hs1 Hs2 le m t le' m' out tr_pre tr_s Hg Hex.
  inversion Hex as [ | | | | | | | ? ? ? ? ? ? v1 b ? ? ? ? tr_br Hev Hbv Hbr | | | | | | ]; subst.
  destruct b.
  - pose proof (bridge_stmt_sifthenelse_true fe ge cte e a s1 s2
                  pre pn_t pc_t pb_t pr_t le m v1 t le' m' out tr_pre tr_br
                  Hdecl Hg Hev Hbv Hs1 Hbr) as Ht.
    destruct out; simpl in *; apply traces_join_sound_l; exact Ht.
  - pose proof (bridge_stmt_sifthenelse_false fe ge cte e a s1 s2
                  pre pn_f pc_f pb_f pr_f le m v1 t le' m' out tr_pre tr_br
                  Hdecl Hg Hev Hbv Hs2 Hbr) as Hf.
    destruct out; simpl in *; apply traces_join_sound_r; exact Hf.
Qed.

(** ========================================================================= *)
(** Section 3: [Sloop] Soundness, Widening/Unroll & [LOpenLoop] Cycle Closure *)
(** ========================================================================= *)

Lemma bridge_sloop_iters_ind : forall fe ge cte e s1 s2
    inv mid s_back s_brk s_ret sid unroll_mode,
  clight_stmt_trace_sound fe ge cte e s1 inv mid mid s_brk s_ret ->
  clight_stmt_trace_sound fe ge cte e s2 mid s_back s_back s_brk s_ret ->
  traces_is_included
    (traces_widen unroll_mode sid inv (traces_incr_loop_counter sid s_back))
    inv = true ->
  forall le m t le' m' out tr_loop,
    exec_sloop_tr fe ge cte e le m s1 s2 t le' m' out tr_loop ->
    forall tr_pre,
      gamma_trace inv tr_pre ->
      clight_trace_out_gamma s_brk s_brk s_brk s_ret out (tr_pre ++ tr_loop).
Proof.
  intros fe ge cte e s1 s2 inv mid s_back s_brk s_ret sid unroll_mode
         Hs1 Hs2 Hclose le m t le' m' out tr_loop Hsl.
  remember s1 as s1' eqn:Es1.
  remember s2 as s2' eqn:Es2.
  induction Hsl; intros tr_pre Hinv; subst.
  - (* exec_sloop_tr_stop1 *)
    pose proof (Hs1 _ _ _ _ _ _ _ _ Hinv H) as Ho1.
    inversion H0; subst; exact Ho1.
  - (* exec_sloop_tr_stop2 *)
    pose proof (Hs1 _ _ _ _ _ _ _ _ Hinv H) as Ho1.
    assert (Hmid : gamma_trace mid (tr_pre ++ tr1)).
    { inversion H0; subst; exact Ho1. }
    rewrite app_assoc.
    pose proof (Hs2 _ _ _ _ _ _ _ _ Hmid H1) as Ho2.
    inversion H2; subst; exact Ho2.
  - (* exec_sloop_tr_loop *)
    pose proof (Hs1 _ _ _ _ _ _ _ _ Hinv H) as Ho1.
    assert (Hmid : gamma_trace mid (tr_pre ++ tr1)).
    { inversion H0; subst; exact Ho1. }
    pose proof (Hs2 _ _ _ _ _ _ _ _ Hmid H1) as Hbk. simpl in Hbk.
    assert (Hinv' : gamma_trace inv ((tr_pre ++ tr1) ++ tr2)).
    { eapply traces_is_included_sound; [exact Hclose|].
      apply traces_widen_sound_r.
      apply traces_incr_loop_counter_sound.
      exact Hbk. }
    rewrite !app_assoc.
    exact (IHHsl eq_refl Hs1 eq_refl Hs2 _ Hinv').
Qed.

Lemma exec_sloop_tr_outcome : forall fe ge cte e le m s1 s2 t le' m' out tr_loop,
  exec_sloop_tr fe ge cte e le m s1 s2 t le' m' out tr_loop ->
  out = Out_normal \/ exists ov, out = Out_return ov.
Proof.
  intros fe ge cte e le m s1 s2 t le' m' out tr_loop Hsl.
  induction Hsl.
  - inversion H0; subst; [left; reflexivity | right; eexists; reflexivity].
  - inversion H2; subst; [left; reflexivity | right; eexists; reflexivity].
  - exact IHHsl.
Qed.

(** End-to-end [Sloop] soundness bridging [traces_enter_loop],
    [traces_incr_loop_counter], [traces_widen], [traces_is_included], and
    [traces_leave_loop] over arbitrary finite concrete Clight iterations. *)
Theorem bridge_stmt_sloop_sound : forall fe ge cte e s1 s2
    unroll_mode pre inv mid s_back s_brk s_ret pc pb,
  let sid := cte_stmt_id cte (Sloop s1 s2) in
  is_declared_call pre = false ->
  is_declared_call s_brk = false ->
  is_declared_call s_ret = false ->
  traces_is_included (traces_enter_loop unroll_mode sid pre) inv = true ->
  clight_stmt_trace_sound fe ge cte e s1 inv mid mid s_brk s_ret ->
  clight_stmt_trace_sound fe ge cte e s2 mid s_back s_back s_brk s_ret ->
  traces_is_included
    (traces_widen unroll_mode sid inv (traces_incr_loop_counter sid s_back))
    inv = true ->
  clight_stmt_trace_sound fe ge cte e (Sloop s1 s2)
    pre
    (traces_leave_loop sid s_brk)
    pc pb
    (traces_leave_loop sid s_ret).
Proof.
  intros fe ge cte e s1 s2 unroll_mode pre inv mid s_back s_brk s_ret pc pb
         sid Hdecl_pre Hdecl_brk Hdecl_ret Hent Hs1 Hs2 Hclose
         le m t le' m' out tr_pre tr_s Hg Hex.
  inversion Hex as [ | | | | | | | | | | | | ? ? ? ? ? ? ? ? ? tr_loop Hsl | ]; subst.
  assert (Hinv : gamma_trace inv (tr_pre ++ [EvMsg msg_enter_loop])).
  { eapply traces_is_included_sound; [exact Hent|].
    apply traces_enter_loop_sound; assumption. }
  pose proof (bridge_sloop_iters_ind fe ge cte e s1 s2
                inv mid s_back s_brk s_ret sid unroll_mode
                Hs1 Hs2 Hclose _ _ _ _ _ _ _ Hsl _ Hinv) as Hexit.
  replace (tr_pre ++ [EvMsg msg_enter_loop] ++ tr_loop ++ [EvMsg msg_leave_loop])
    with (((tr_pre ++ [EvMsg msg_enter_loop]) ++ tr_loop) ++ [EvMsg msg_leave_loop])
    by (rewrite !app_assoc; reflexivity).
  destruct (exec_sloop_tr_outcome _ _ _ _ _ _ _ _ _ _ _ _ _ Hsl) as [Hout | [ov Hout]];
    subst out; simpl in *.
  - apply traces_leave_loop_sound; assumption.
  - apply traces_leave_loop_sound; assumption.
Qed.

(** Explicit [UnrollLoop] -> [traces_widen] -> [OpenLoop] soundness theorem:
    entering a loop in [unroll_mode = true] and widening to [inv] via
    [traces_widen true sid] soundly over-approximates every finite concrete
    Clight [Sloop] execution. *)
Theorem bridge_sloop_unroll_then_widen_sound : forall fe ge cte e s1 s2
    pre s_unroll inv mid s_back s_brk s_ret pc pb,
  let sid := cte_stmt_id cte (Sloop s1 s2) in
  let s_ent := traces_enter_loop true sid pre in
  is_declared_call pre = false ->
  is_declared_call s_brk = false ->
  is_declared_call s_ret = false ->
  traces_is_included (traces_widen true sid s_ent s_unroll) inv = true ->
  clight_stmt_trace_sound fe ge cte e s1 inv mid mid s_brk s_ret ->
  clight_stmt_trace_sound fe ge cte e s2 mid s_back s_back s_brk s_ret ->
  traces_is_included
    (traces_widen true sid inv (traces_incr_loop_counter sid s_back))
    inv = true ->
  clight_stmt_trace_sound fe ge cte e (Sloop s1 s2)
    pre
    (traces_leave_loop sid s_brk)
    pc pb
    (traces_leave_loop sid s_ret).
Proof.
  intros fe ge cte e s1 s2 pre s_unroll inv mid s_back s_brk s_ret pc pb
         sid s_ent Hdecl_pre Hdecl_brk Hdecl_ret Hwid Hs1 Hs2 Hclose
         le m t le' m' out tr_pre tr_s Hg Hex.
  inversion Hex as [ | | | | | | | | | | | | ? ? ? ? ? ? ? ? ? tr_loop Hsl | ]; subst.
  assert (Hinv : gamma_trace inv (tr_pre ++ [EvMsg msg_enter_loop])).
  { eapply traces_is_included_sound; [exact Hwid|].
    apply traces_widen_sound_l.
    apply traces_enter_loop_sound; assumption. }
  pose proof (bridge_sloop_iters_ind fe ge cte e s1 s2
                inv mid s_back s_brk s_ret sid true
                Hs1 Hs2 Hclose _ _ _ _ _ _ _ Hsl _ Hinv) as Hexit.
  replace (tr_pre ++ [EvMsg msg_enter_loop] ++ tr_loop ++ [EvMsg msg_leave_loop])
    with (((tr_pre ++ [EvMsg msg_enter_loop]) ++ tr_loop) ++ [EvMsg msg_leave_loop])
    by (rewrite !app_assoc; reflexivity).
  destruct (exec_sloop_tr_outcome _ _ _ _ _ _ _ _ _ _ _ _ _ Hsl) as [Hout | [ov Hout]];
    subst out; simpl in *.
  - apply traces_leave_loop_sound; assumption.
  - apply traces_leave_loop_sound; assumption.
Qed.

(** Direct [LOpenLoop] cycle-closure theorem:
    if a single Clight loop iteration [(s1; s2)] always traces a cycle in
    [last] from [s_node] back to [s_node], and every exiting execution
    traces a path in [g_exit] from [s_node] to [c_exit], then ANY finite
    number of iterations (0, 1, 2, ...) of [Sloop s1 s2] is accepted by
    [traces_leave_loop] on that finite [LOpenLoop] state. *)
Lemma bridge_open_loop_iters_path : forall fe ge cte e s1 s2
    s_node last c_exit g_exit,
  (forall le m t1 le1 m1 out1 t2 le2 m2 tr1 tr2,
     exec_stmt_tr fe ge cte e le m s1 t1 le1 m1 out1 tr1 ->
     out_normal_or_continue out1 ->
     exec_stmt_tr fe ge cte e le1 m1 s2 t2 le2 m2 Out_normal tr2 ->
     graph_path last s_node s_node (tr1 ++ tr2)) ->
  (forall le m t1 le1 m1 out1 out tr1,
     exec_stmt_tr fe ge cte e le m s1 t1 le1 m1 out1 tr1 ->
     out_break_or_return out1 out ->
     graph_path g_exit s_node c_exit tr1) ->
  (forall le m t1 le1 m1 out1 t2 le2 m2 out2 out tr1 tr2,
     exec_stmt_tr fe ge cte e le m s1 t1 le1 m1 out1 tr1 ->
     out_normal_or_continue out1 ->
     exec_stmt_tr fe ge cte e le1 m1 s2 t2 le2 m2 out2 tr2 ->
     out_break_or_return out2 out ->
     graph_path g_exit s_node c_exit (tr1 ++ tr2)) ->
  forall le m t le' m' out tr_loop,
    exec_sloop_tr fe ge cte e le m s1 s2 t le' m' out tr_loop ->
    exists tr_cyc tr_ex,
      tr_loop = tr_cyc ++ tr_ex /\
      graph_path last s_node s_node tr_cyc /\
      graph_path g_exit s_node c_exit tr_ex.
Proof.
  intros fe ge cte e s1 s2 s_node last c_exit g_exit Hiter Hstop1 Hstop2
         le m t le' m' out tr_loop Hsl.
  remember s1 as s1' eqn:Es1.
  remember s2 as s2' eqn:Es2.
  induction Hsl; subst.
  - exists [], tr1. repeat split; [apply GP_Refl | eapply Hstop1; eassumption].
  - exists [], (tr1 ++ tr2). repeat split; [apply GP_Refl | eapply Hstop2; eassumption].
  - destruct (IHHsl eq_refl eq_refl Hiter Hstop1 Hstop2) as [tr_cyc [tr_ex [Heq [Hcyc Hex]]]].
    exists ((tr1 ++ tr2) ++ tr_cyc), tr_ex. repeat split.
    + rewrite Heq, !app_assoc. reflexivity.
    + eapply graph_path_app; [eapply Hiter; eassumption | exact Hcyc].
    + exact Hex.
Qed.

Theorem bridge_sloop_open_loop_cycle_sound : forall fe ge cte e s1 s2
    start s_node last c_exit g_exit outer nxt globs formals
    le m t le' m' out tr_pre tr_s,
  let sid := cte_stmt_id cte (Sloop s1 s2) in
  let st_exit :=
    TsGraph (mk_trace_record start
               (LOpenLoop sid s_node last c_exit g_exit outer)
               nxt false globs formals) in
  gamma_loops start outer (tr_pre ++ [EvMsg msg_enter_loop]) ->
  (forall le0 m0 t1 le1 m1 out1 t2 le2 m2 tr1 tr2,
     exec_stmt_tr fe ge cte e le0 m0 s1 t1 le1 m1 out1 tr1 ->
     out_normal_or_continue out1 ->
     exec_stmt_tr fe ge cte e le1 m1 s2 t2 le2 m2 Out_normal tr2 ->
     graph_path last s_node s_node (tr1 ++ tr2)) ->
  (forall le0 m0 t1 le1 m1 out1 out0 tr1,
     exec_stmt_tr fe ge cte e le0 m0 s1 t1 le1 m1 out1 tr1 ->
     out_break_or_return out1 out0 ->
     graph_path g_exit s_node c_exit tr1) ->
  (forall le0 m0 t1 le1 m1 out1 t2 le2 m2 out2 out0 tr1 tr2,
     exec_stmt_tr fe ge cte e le0 m0 s1 t1 le1 m1 out1 tr1 ->
     out_normal_or_continue out1 ->
     exec_stmt_tr fe ge cte e le1 m1 s2 t2 le2 m2 out2 tr2 ->
     out_break_or_return out2 out0 ->
     graph_path g_exit s_node c_exit (tr1 ++ tr2)) ->
  exec_stmt_tr fe ge cte e le m (Sloop s1 s2) t le' m' out tr_s ->
  gamma_trace (traces_leave_loop sid st_exit) (tr_pre ++ tr_s).
Proof.
  intros fe ge cte e s1 s2 start s_node last c_exit g_exit outer nxt globs formals
         le m t le' m' out tr_pre tr_s sid st_exit Hout Hiter Hstop1 Hstop2 Hex.
  inversion Hex as [ | | | | | | | | | | | | ? ? ? ? ? ? ? ? ? tr_loop Hsl | ]; subst.
  destruct (bridge_open_loop_iters_path fe ge cte e s1 s2 s_node last c_exit g_exit
              Hiter Hstop1 Hstop2 _ _ _ _ _ _ _ Hsl)
    as [tr_cyc [tr_ex [Heq [Hcyc Hexit]]]].
  replace (tr_pre ++ [EvMsg msg_enter_loop] ++ tr_loop ++ [EvMsg msg_leave_loop])
    with (((tr_pre ++ [EvMsg msg_enter_loop]) ++ tr_cyc ++ tr_ex) ++ [EvMsg msg_leave_loop])
    by (rewrite Heq, !app_assoc; reflexivity).
  apply traces_leave_loop_sound; [reflexivity|].
  simpl.
  exists (tr_pre ++ [EvMsg msg_enter_loop]), tr_cyc, tr_ex.
  repeat split; assumption.
Qed.

(** ========================================================================= *)
(** Section 4: [Scall], [eval_funcall], Recursion, and [Mem_exec] Replay      *)
(** ========================================================================= *)

(** Internal function body execution: bridges [traces_enter_scope (SkLocal kf)],
    [fn_body f], and [traces_leave_scope kf] against [eval_funcall_tr]. *)
Theorem bridge_eval_funcall_internal_sound : forall fe ge cte f
    pre post_body m vargs t m' vres tr_pre tr_call,
  let kf := cte_func_id cte (Internal f) in
  let lvars := clight_local_vars cte f in
  let body_pre := traces_enter_scope (SkLocal kf) lvars pre in
  is_declared_call pre = false ->
  is_declared_call post_body = false ->
  gamma_trace pre tr_pre ->
  (forall e,
     clight_stmt_trace_sound fe ge cte e (fn_body f)
       body_pre post_body post_body post_body post_body) ->
  eval_funcall_tr fe ge cte m (Internal f) vargs t m' vres tr_call ->
  gamma_trace (traces_leave_scope kf lvars post_body) (tr_pre ++ tr_call).
Proof.
  intros fe ge cte f pre post_body m vargs t m' vres tr_pre tr_call
         kf lvars body_pre Hdecl_pre Hdecl_post Hg Hbody Hfc.
  inversion Hfc as [? ? ? ? e le1 le2 m1 m2 out ? ? tr_body Hfe Hex Hres Hfl | ]; subst.
  assert (Hent : gamma_trace body_pre (tr_pre ++ [EvEnterScope kf lvars])).
  { apply traces_enter_scope_local_sound; assumption. }
  pose proof (Hbody e _ _ _ _ _ _ _ _ Hent Hex) as Hpost.
  assert (Hpb : gamma_trace post_body ((tr_pre ++ [EvEnterScope kf lvars]) ++ tr_body)).
  { destruct out; exact Hpost. }
  fold kf lvars.
  replace (tr_pre ++ [EvEnterScope kf lvars] ++ tr_body ++ [EvLeaveScope kf lvars])
    with (((tr_pre ++ [EvEnterScope kf lvars]) ++ tr_body) ++ [EvLeaveScope kf lvars])
    by (rewrite !app_assoc; reflexivity).
  apply traces_leave_scope_sound; assumption.
Qed.

(** Interprocedural [Scall] resolving to a defined [Internal fn]:
    bridges [traces_start_call true], [eval_funcall_tr], and
    [traces_finalize_call]. *)
Theorem bridge_scall_internal_sound : forall fe ge cte e optid a al fn
    is_rec pre post_body le m t le' m' out tr_pre tr_s,
  let ki := cte_stmt_id cte (Scall optid a al) in
  let kf := cte_func_id cte (Internal fn) in
  let cargs := clight_call_args cte (fn_params fn) al in
  let ret := clight_opt_ident cte optid in
  let call_pre := traces_start_call true kf ki cargs ret is_rec pre in
  is_declared_call pre = false ->
  is_declared_call post_body = false ->
  gamma_trace pre tr_pre ->
  (forall vf, eval_expr ge e le m a vf -> Genv.find_funct ge vf = Some (Internal fn)) ->
  (forall vargs m0 t0 m1 vres tr_c tr0,
     gamma_trace call_pre tr0 ->
     eval_funcall_tr fe ge cte m0 (Internal fn) vargs t0 m1 vres tr_c ->
     gamma_trace post_body (tr0 ++ tr_c)) ->
  exec_stmt_tr fe ge cte e le m (Scall optid a al) t le' m' out tr_s ->
  out = Out_normal /\
  gamma_trace (traces_finalize_call kf is_rec pre post_body) (tr_pre ++ tr_s).
Proof.
  intros fe ge cte e optid a al fn is_rec pre post_body
         le m t le' m' out tr_pre tr_s ki kf cargs ret call_pre
         Hdecl_pre Hdecl_post Hg Hfn Hcallee Hex.
  inversion Hex as [ | | | ? ? ? ? ? ? tyargs tyres cconv vf vargs f ? ? vres tr_call
                       Hcf Heva Heval Hfind Hty Hfc | | | | | | | | | | ]; subst.
  pose proof (Hfn vf Heva) as Hfind_fn.
  assert (Hf : f = Internal fn) by congruence. subst f.
  split; [reflexivity|].
  unfold scall_wrap_trace.
  fold ki kf cargs.
  assert (Hstart : gamma_trace call_pre (tr_pre ++ start_call_def_events ki kf cargs)).
  { apply traces_start_call_def_sound; assumption. }
  pose proof (Hcallee _ _ _ _ _ _ _ Hstart Hfc) as Hbody.
  replace (tr_pre ++ start_call_def_events ki kf cargs ++ tr_call ++ [EvMsg msg_finalize_call])
    with (((tr_pre ++ start_call_def_events ki kf cargs) ++ tr_call) ++ [EvMsg msg_finalize_call])
    by (rewrite !app_assoc; reflexivity).
  apply traces_finalize_call_def_sound; assumption.
Qed.

(** External (declared-only) [Scall] resolving to [External ef ...]:
    bridges [traces_start_call false] (which sets [tr_call_declared = true])
    and [traces_finalize_call] (which clears it back to [false]). *)
Lemma traces_add_event_graph : forall ev r,
  exists r', traces_add_event ev (TsGraph r) = TsGraph r'.
Proof.
  intros ev r. unfold traces_add_event, traces_add_trans.
  destruct (tr_call_declared r); [eexists; reflexivity|].
  destruct (loops_add_trans (tr_next_id r) (TrEvent ev) (tr_current r)); eexists; reflexivity.
Qed.

Lemma traces_start_call_decl_is_declared : forall kf ki cargs ret is_rec r,
  is_declared_call (traces_start_call false kf ki cargs ret is_rec (TsGraph r)) = true.
Proof.
  intros kf ki cargs ret is_rec r.
  unfold traces_start_call.
  destruct ret as [v|].
  - destruct (traces_add_event_graph (EvEnterScope kf [v]) r) as [r1 Hr1].
    rewrite Hr1.
    destruct (traces_add_event_graph (EvCallDeclared kf (map (fun '(_, _, ex) => ex) cargs) (Some v)) r1)
      as [r2 Hr2].
    rewrite Hr2. reflexivity.
  - destruct (traces_add_event_graph (EvCallDeclared kf (map (fun '(_, _, ex) => ex) cargs) None) r)
      as [r1 Hr1].
    rewrite Hr1. reflexivity.
Qed.

Theorem bridge_scall_external_sound : forall fe ge cte e optid a al
    ef targs tres cconv pre le m t le' m' out tr_pre tr_s,
  let ki := cte_stmt_id cte (Scall optid a al) in
  let kf := cte_func_id cte (External ef targs tres cconv) in
  let cargs := clight_ext_call_args cte al in
  let ret := clight_opt_ident cte optid in
  let call_pre := traces_start_call false kf ki cargs ret false pre in
  is_declared_call pre = false ->
  gamma_trace pre tr_pre ->
  (forall vf,
     eval_expr ge e le m a vf ->
     Genv.find_funct ge vf = Some (External ef targs tres cconv)) ->
  exec_stmt_tr fe ge cte e le m (Scall optid a al) t le' m' out tr_s ->
  out = Out_normal /\
  is_declared_call (traces_finalize_call kf false pre call_pre) = false /\
  gamma_trace (traces_finalize_call kf false pre call_pre) (tr_pre ++ tr_s).
Proof.
  intros fe ge cte e optid a al ef targs tres cconv pre
         le m t le' m' out tr_pre tr_s ki kf cargs ret call_pre
         Hdecl_pre Hg Hfn Hex.
  inversion Hex as [ | | | ? ? ? ? ? ? tyargs0 tyres0 cconv0 vf vargs f ? ? vres tr_call
                       Hcf Heva Heval Hfind Hty Hfc | | | | | | | | | | ]; subst.
  pose proof (Hfn vf Heva) as Hfind_ext.
  assert (Hf : f = External ef targs tres cconv) by congruence. subst f.
  inversion Hfc; subst.
  split; [reflexivity|].
  split; [apply traces_finalize_call_preserves_declared|].
  unfold scall_wrap_trace. rewrite app_nil_r.
  pose proof (traces_start_call_decl_sound kf ki cargs ret false pre tr_pre Hdecl_pre Hg) as Hst.
  destruct pre as [|r|]; simpl in *.
  - contradiction.
  - apply traces_finalize_call_decl_sound;
      [apply (traces_start_call_decl_is_declared kf ki cargs ret false r) | exact Hst].
  - unfold call_pre. destruct ret; exact I.
Qed.

(** Arbitrary finite-depth recursive call soundness over [eval_funcall_tr]:
    for any recursive Clight function [fn] whose body branches between a
    base case [s_base] and a recursive case [s_pre; Scall optid fn_e al; s_post]
    calling [Internal fn] recursively, mutual structural induction on
    [exec_stmt_tr]/[eval_funcall_tr] proves that EVERY finite recursion depth
    terminates inside [gamma_trace inv_ret]. *)
Lemma bridge_eval_funcall_recursive_mut : forall fe ge cte fn
    cond optid fn_e al s_pre s_post s_base
    inv_in body_pre mid_pre post_after_rec post_base body_post inv_ret,
  let kf := cte_func_id cte (Internal fn) in
  let ki := cte_stmt_id cte (Scall optid fn_e al) in
  let lvars := clight_local_vars cte fn in
  let cargs := clight_call_args cte (fn_params fn) al in
  let ret := clight_opt_ident cte optid in
  let s_call := Scall optid fn_e al in
  let s_seq2 := Ssequence s_call s_post in
  let s_seq1 := Ssequence s_pre s_seq2 in
  let s_if := Sifthenelse cond s_seq1 s_base in
  let sid_if := cte_stmt_id cte s_if in
  let eid_c := cte_expr_id cte cond in
  fn_body fn = s_if ->
  is_declared_call inv_in = false ->
  is_declared_call body_pre = false ->
  is_declared_call mid_pre = false ->
  is_declared_call inv_ret = false ->
  is_declared_call body_post = false ->
  traces_is_included (traces_enter_scope (SkLocal kf) lvars inv_in) body_pre = true ->
  (forall e,
     clight_stmt_trace_sound fe ge cte e s_pre
       (traces_assume sid_if eid_c true body_pre)
       mid_pre mid_pre mid_pre mid_pre) ->
  traces_is_included mid_pre body_post = true ->
  (forall e le m vf,
     eval_expr ge e le m fn_e vf ->
     Genv.find_funct ge vf = Some (Internal fn)) ->
  traces_is_included
    (traces_start_call true kf ki cargs ret true mid_pre)
    inv_in = true ->
  (forall e,
     clight_stmt_trace_sound fe ge cte e s_post
       (traces_finalize_call kf true mid_pre inv_ret)
       post_after_rec post_after_rec post_after_rec post_after_rec) ->
  (forall e,
     clight_stmt_trace_sound fe ge cte e s_base
       (traces_assume sid_if eid_c false body_pre)
       post_base post_base post_base post_base) ->
  traces_is_included (traces_join post_after_rec post_base) body_post = true ->
  traces_is_included (traces_leave_scope kf lvars body_post) inv_ret = true ->
  (forall e le m s t le' m' out tr,
     exec_stmt_tr fe ge cte e le m s t le' m' out tr ->
     (s = s_call ->
      forall tr_pre,
        gamma_trace mid_pre tr_pre ->
        gamma_trace (traces_finalize_call kf true mid_pre inv_ret) (tr_pre ++ tr)) /\
     (s = s_seq2 ->
      forall tr_pre,
        gamma_trace mid_pre tr_pre ->
        gamma_trace post_after_rec (tr_pre ++ tr)) /\
     (s = s_seq1 ->
      forall tr_pre,
        gamma_trace (traces_assume sid_if eid_c true body_pre) tr_pre ->
        gamma_trace body_post (tr_pre ++ tr)) /\
     (s = s_if ->
      forall tr_pre,
        gamma_trace body_pre tr_pre ->
        gamma_trace body_post (tr_pre ++ tr))) /\
  (forall e le m s1 s2 t le' m' out tr,
     exec_sloop_tr fe ge cte e le m s1 s2 t le' m' out tr -> True) /\
  (forall m fd vargs t m' vres tr,
     eval_funcall_tr fe ge cte m fd vargs t m' vres tr ->
     fd = Internal fn ->
     forall tr_pre,
       gamma_trace inv_in tr_pre ->
       gamma_trace inv_ret (tr_pre ++ tr)).
Proof.
  intros fe ge cte fn cond optid fn_e al s_pre s_post s_base
         inv_in body_pre mid_pre post_after_rec post_base body_post inv_ret
         kf ki lvars cargs ret s_call s_seq2 s_seq1 s_if sid_if eid_c
         Hbody Hdin Hdbp Hdmp Hdir Hdbpo
         Hent Hs_pre Hmid_bp Hfn_res Hrec_in Hs_post Hs_base Hjoin_bp Hleave_ret.
  apply exec_tr_mut_ind; intros;
    try (repeat split; intros; discriminate);
    try exact I.
  - (* exec_tr_Scall *)
    repeat split; intros Heq; try discriminate.
    inversion Heq; subst optid0 a al0. clear Heq.
    intros tr_pre Hmid.
    pose proof (Hfn_res e le m vf H0) as Hfind_fn.
    assert (Hf_eq : f = Internal fn) by congruence. subst f.
    assert (Hcall_in : gamma_trace inv_in
                         (tr_pre ++ start_call_def_events ki kf cargs)).
    { eapply traces_is_included_sound; [exact Hrec_in|].
      apply traces_start_call_def_sound; assumption. }
    pose proof (H5 eq_refl _ Hcall_in) as Hrec_done.
    unfold scall_wrap_trace.
    fold ki kf cargs.
    replace (tr_pre ++ start_call_def_events ki kf cargs ++ tr_call ++ [EvMsg msg_finalize_call])
      with (((tr_pre ++ start_call_def_events ki kf cargs) ++ tr_call) ++ [EvMsg msg_finalize_call])
      by (rewrite !app_assoc; reflexivity).
    apply traces_finalize_call_def_sound; assumption.
  - (* exec_tr_Sseq_1 *)
    destruct H0 as (H1_call & _ & _ & _).
    destruct H2 as (_ & H2_seq2 & _ & _).
    repeat split; intros Heq; try discriminate.
    + inversion Heq; subst s1 s2. clear Heq.
      intros tr_pre Hmid.
      pose proof (H1_call eq_refl tr_pre Hmid) as Hfin.
      pose proof (Hs_post e _ _ _ _ _ _ _ _ Hfin H1) as Hpa.
      rewrite app_assoc. destruct out; exact Hpa.
    + inversion Heq; subst s1 s2. clear Heq.
      intros tr_pre Hass.
      pose proof (Hs_pre e _ _ _ _ _ _ _ _ Hass H) as Hmid. simpl in Hmid.
      pose proof (H2_seq2 eq_refl _ Hmid) as Hpa.
      rewrite app_assoc.
      eapply traces_is_included_sound; [exact Hjoin_bp|].
      apply traces_join_sound_l. exact Hpa.
  - (* exec_tr_Sseq_2 *)
    repeat split; intros Heq; try discriminate.
    + inversion Heq; subst s1 s2. clear Heq.
      exfalso. inversion H; subst. apply H1. reflexivity.
    + inversion Heq; subst s1 s2. clear Heq.
      intros tr_pre Hass.
      pose proof (Hs_pre e _ _ _ _ _ _ _ _ Hass H) as Ho.
      assert (Hmid : gamma_trace mid_pre (tr_pre ++ tr1)).
      { destruct out; exact Ho. }
      eapply traces_is_included_sound; [exact Hmid_bp | exact Hmid].
  - (* exec_tr_Sifthenelse *)
    destruct H2 as (_ & _ & Hbr_seq1 & _).
    repeat split; intros Heq; try discriminate.
    inversion Heq; subst a s1 s2. clear Heq.
    intros tr_pre Hbp.
    fold s_if. fold sid_if eid_c.
    replace (tr_pre ++ EvAssume sid_if eid_c b :: tr_br)
      with ((tr_pre ++ [EvAssume sid_if eid_c b]) ++ tr_br)
      by (rewrite <- app_assoc; reflexivity).
    destruct b.
    + apply (Hbr_seq1 eq_refl).
      apply traces_assume_sound; assumption.
    + assert (Hass_f : gamma_trace (traces_assume sid_if eid_c false body_pre)
                         (tr_pre ++ [EvAssume sid_if eid_c false])).
      { apply traces_assume_sound; assumption. }
      pose proof (Hs_base e _ _ _ _ _ _ _ _ Hass_f H1) as Hpb.
      eapply traces_is_included_sound; [exact Hjoin_bp|].
      apply traces_join_sound_r. destruct out; exact Hpb.
  - (* eval_funcall_tr_internal *)
    destruct H1 as (_ & _ & _ & Hexec_if).
    inversion H4; subst f. clear H4.
    assert (Hbp : gamma_trace body_pre (tr_pre ++ [EvEnterScope kf lvars])).
    { eapply traces_is_included_sound; [exact Hent|].
      apply traces_enter_scope_local_sound; assumption. }
    pose proof (Hexec_if Hbody _ Hbp) as Hbp_post.
    fold kf lvars.
    replace (tr_pre ++ [EvEnterScope kf lvars] ++ tr_body ++ [EvLeaveScope kf lvars])
      with (((tr_pre ++ [EvEnterScope kf lvars]) ++ tr_body) ++ [EvLeaveScope kf lvars])
      by (rewrite !app_assoc; reflexivity).
    eapply traces_is_included_sound; [exact Hleave_ret|].
    apply traces_leave_scope_sound; assumption.
Qed.

Theorem bridge_eval_funcall_recursive_sound : forall fe ge cte fn
    cond optid fn_e al s_pre s_post s_base
    inv_in body_pre mid_pre post_after_rec post_base body_post inv_ret,
  let kf := cte_func_id cte (Internal fn) in
  let ki := cte_stmt_id cte (Scall optid fn_e al) in
  let lvars := clight_local_vars cte fn in
  let cargs := clight_call_args cte (fn_params fn) al in
  let ret := clight_opt_ident cte optid in
  let s_if := Sifthenelse cond
                (Ssequence s_pre (Ssequence (Scall optid fn_e al) s_post))
                s_base in
  let sid_if := cte_stmt_id cte s_if in
  let eid_c := cte_expr_id cte cond in
  fn_body fn = s_if ->
  is_declared_call inv_in = false ->
  is_declared_call body_pre = false ->
  is_declared_call mid_pre = false ->
  is_declared_call inv_ret = false ->
  is_declared_call body_post = false ->
  traces_is_included (traces_enter_scope (SkLocal kf) lvars inv_in) body_pre = true ->
  (forall e,
     clight_stmt_trace_sound fe ge cte e s_pre
       (traces_assume sid_if eid_c true body_pre)
       mid_pre mid_pre mid_pre mid_pre) ->
  traces_is_included mid_pre body_post = true ->
  (forall e le m vf,
     eval_expr ge e le m fn_e vf ->
     Genv.find_funct ge vf = Some (Internal fn)) ->
  traces_is_included
    (traces_start_call true kf ki cargs ret true mid_pre)
    inv_in = true ->
  (forall e,
     clight_stmt_trace_sound fe ge cte e s_post
       (traces_finalize_call kf true mid_pre inv_ret)
       post_after_rec post_after_rec post_after_rec post_after_rec) ->
  (forall e,
     clight_stmt_trace_sound fe ge cte e s_base
       (traces_assume sid_if eid_c false body_pre)
       post_base post_base post_base post_base) ->
  traces_is_included (traces_join post_after_rec post_base) body_post = true ->
  traces_is_included (traces_leave_scope kf lvars body_post) inv_ret = true ->
  forall m vargs t m' vres tr_fn tr_pre,
    gamma_trace inv_in tr_pre ->
    eval_funcall_tr fe ge cte m (Internal fn) vargs t m' vres tr_fn ->
    gamma_trace inv_ret (tr_pre ++ tr_fn).
Proof.
  intros fe ge cte fn cond optid fn_e al s_pre s_post s_base
         inv_in body_pre mid_pre post_after_rec post_base body_post inv_ret
         kf ki lvars cargs ret s_if sid_if eid_c
         Hbody Hdin Hdbp Hdmp Hdir Hdbpo
         Hent Hs_pre Hmid_bp Hfn_res Hrec_in Hs_post Hs_base Hjoin_bp Hleave_ret
         m vargs t m' vres tr_fn tr_pre Hg Hfc.
  pose proof (proj2 (proj2
    (bridge_eval_funcall_recursive_mut fe ge cte fn cond optid fn_e al s_pre s_post s_base
       inv_in body_pre mid_pre post_after_rec post_base body_post inv_ret
       Hbody Hdin Hdbp Hdmp Hdir Hdbpo
       Hent Hs_pre Hmid_bp Hfn_res Hrec_in Hs_post Hs_base Hjoin_bp Hleave_ret))) as Hrec.
  exact (Hrec m (Internal fn) vargs t m' vres tr_fn Hfc eq_refl tr_pre Hg).
Qed.

(** [Mem_exec] [traces_filter]/[traces_reuse] replay soundness for [eval_funcall_tr]:
    if an abstract call transfer [F] soundly over-approximates [eval_funcall_tr]
    for [fd] (preserving [TsTop] and [TsBottom]), a prior call [prev_in] cached
    [prev_out = F prev_in], and a new call [cur_in] matches [prev_in] under
    [traces_filter bases], then replaying [traces_reuse bases cur_in prev_out]
    soundly accepts every concrete execution trace of [fd] from [cur_in]. *)
Theorem bridge_memexec_call_replay_sound : forall fe ge cte fd
    bases cur_in prev_in prev_out (F : trace_state -> trace_state)
    m vargs t m' vres tr_pre tr_call,
  is_declared_call cur_in = false ->
  traces_filter bases cur_in = traces_filter bases prev_in ->
  prev_out = F prev_in ->
  F TsTop = TsTop ->
  F TsBottom = TsBottom ->
  (forall s m0 vargs0 t0 m1 vres0 tr0 tr_c,
     is_declared_call s = false ->
     gamma_trace s tr0 ->
     eval_funcall_tr fe ge cte m0 fd vargs0 t0 m1 vres0 tr_c ->
     gamma_trace (F s) (tr0 ++ tr_c)) ->
  gamma_trace cur_in tr_pre ->
  eval_funcall_tr fe ge cte m fd vargs t m' vres tr_call ->
  gamma_trace (traces_reuse bases cur_in prev_out) (tr_pre ++ tr_call).
Proof.
  intros fe ge cte fd bases cur_in prev_in prev_out F
         m vargs t m' vres tr_pre tr_call
         Hdecl Hfilt Hprev Htop Hbot Hsound Hg Hfc.
  eapply traces_reuse_sound;
    [exact Hfilt | exact Hprev | exact Htop | exact Hbot |].
  eapply Hsound; eassumption.
Qed.

(** Full [Scall] + [Mem_exec] [api_filter]/[api_reuse] replay soundness:
    wrapping [api_start_call], a cached [eval_funcall_tr] summary [F], and
    [api_finalize_call] under [api_reuse]. *)
Theorem bridge_memexec_scall_replay_sound : forall fe ge cte e optid a al fn
    bases is_rec cur_pre prev_pre prev_post (F : trace_state -> trace_state)
    le m t le' m' out tr_pre tr_s,
  let ki := cte_stmt_id cte (Scall optid a al) in
  let kf := cte_func_id cte (Internal fn) in
  let cargs := clight_call_args cte (fn_params fn) al in
  let ret := clight_opt_ident cte optid in
  let call_cur := api_start_call true kf ki cargs ret is_rec cur_pre in
  let call_prev := api_start_call true kf ki cargs ret is_rec prev_pre in
  is_declared_call cur_pre = false ->
  is_declared_call (api_reuse bases call_cur prev_post) = false ->
  api_filter bases call_cur = api_filter bases call_prev ->
  prev_post = F call_prev ->
  F TsTop = TsTop ->
  F TsBottom = TsBottom ->
  (forall vf, eval_expr ge e le m a vf -> Genv.find_funct ge vf = Some (Internal fn)) ->
  (forall s m0 vargs0 t0 m1 vres0 tr0 tr_c,
     is_declared_call s = false ->
     gamma_trace s tr0 ->
     eval_funcall_tr fe ge cte m0 (Internal fn) vargs0 t0 m1 vres0 tr_c ->
     gamma_trace (F s) (tr0 ++ tr_c)) ->
  gamma_trace cur_pre tr_pre ->
  exec_stmt_tr fe ge cte e le m (Scall optid a al) t le' m' out tr_s ->
  out = Out_normal /\
  gamma_trace
    (api_finalize_call kf is_rec cur_pre (api_reuse bases call_cur prev_post))
    (tr_pre ++ tr_s).
Proof.
  intros fe ge cte e optid a al fn bases is_rec cur_pre prev_pre prev_post F
         le m t le' m' out tr_pre tr_s ki kf cargs ret call_cur call_prev
         Hdecl_pre Hdecl_reuse Hfilt Hprev Htop Hbot Hfn Hsound Hg Hex.
  eapply bridge_scall_internal_sound;
    [exact Hdecl_pre | exact Hdecl_reuse | exact Hg | exact Hfn | | exact Hex].
  intros vargs m0 t0 m1 vres tr_c tr0 Htr0 Hfc.
  assert (Hdecl_call : is_declared_call call_cur = false).
  { apply traces_start_call_def_preserves_declared. exact Hdecl_pre. }
  eapply bridge_memexec_call_replay_sound;
    [exact Hdecl_call | exact Hfilt | exact Hprev | exact Htop | exact Hbot
    | exact Hsound | exact Htr0 | exact Hfc].
Qed.

(** ========================================================================= *)
(** Section 5: Concrete End-to-End Worked Clight Examples                     *)
(** ========================================================================= *)

Definition ex_i32 : type := Tint I32 Signed noattr.
Definition ex_id_x : ident := 1%positive.
Definition ex_id_y : ident := 2%positive.
Definition ex_id_i : ident := 3%positive.
Definition ex_id_f : ident := 4%positive.

Definition ex_e_x : expr := Etempvar ex_id_x ex_i32.
Definition ex_e_i : expr := Etempvar ex_id_i ex_i32.
Definition ex_e_0 : expr := Econst_int Int.zero ex_i32.
Definition ex_e_1 : expr := Econst_int Int.one ex_i32.
Definition ex_e_cond : expr := Ebinop Ogt ex_e_i ex_e_0 ex_i32.
Definition ex_e_dec : expr := Ebinop Osub ex_e_i ex_e_1 ex_i32.

Definition ex_stmt_branch : statement :=
  Sifthenelse ex_e_x (Sset ex_id_y ex_e_1) (Sset ex_id_y ex_e_0).

Definition ex_stmt_loop_body1 : statement :=
  Ssequence (Sifthenelse ex_e_cond Sskip Sbreak) (Sset ex_id_i ex_e_dec).

Definition ex_stmt_loop : statement :=
  Sloop ex_stmt_loop_body1 Sskip.

Definition ex_fn_copy : function := {|
  fn_return := Tvoid;
  fn_callconv := cc_default;
  fn_params := [(ex_id_x, ex_i32)];
  fn_vars := [];
  fn_temps := [(ex_id_y, ex_i32)];
  fn_body := Ssequence (Sset ex_id_y ex_e_x) (Sreturn None)
|}.

Definition ex_stmt_call : statement :=
  Scall None (Evar ex_id_f (Tfunction [ex_i32] Tvoid cc_default)) [ex_e_1].

Definition ex_cte : clight_trace_env := mk_clight_trace_env
  (fun s =>
     match s with
     | Sifthenelse _ (Sset _ _) (Sset _ _) => 10
     | Sset _ (Econst_int _ _) => 11
     | Sloop _ _ => 20
     | Sifthenelse _ Sskip Sbreak => 21
     | Sset _ (Ebinop Osub _ _ _) => 22
     | Scall _ _ _ => 30
     | Sset _ (Etempvar _ _) => 31
     | _ => 99
     end)
  (fun a =>
     match a with
     | Etempvar id _ => Z.pos id
     | Econst_int i _ => 100 + Int.unsigned i
     | Ebinop Ogt _ _ _ => 201
     | Ebinop Osub _ _ _ => 202
     | _ => 299
     end)
  (fun _ => 1)
  (fun id => Z.pos id)
  (fun _ => 40).

(** Example 1: Concrete Clight [Sifthenelse] branch-join soundness.
    Both true and false executions of [if (x) y = 1; else y = 0;] are
    accepted by [gamma_trace] of the concrete [TracesApi.api_join] post-state. *)
Theorem bridge_example_branch_join_sound : forall fe ge e le m t le' m' out tr,
  let post_t := api_assign 11 2 1 101 (api_assume 10 1 true api_empty) in
  let post_f := api_assign 11 2 1 100 (api_assume 10 1 false api_empty) in
  let post := api_join post_t post_f in
  exec_stmt_tr fe ge ex_cte e le m ex_stmt_branch t le' m' out tr ->
  out = Out_normal /\ gamma_trace post tr.
Proof.
  intros fe ge e le m t le' m' out tr post_t post_f post Hex.
  assert (Hsound :
    clight_stmt_trace_sound fe ge ex_cte e ex_stmt_branch
      api_empty post api_bottom api_bottom api_bottom).
  { unfold ex_stmt_branch, post, post_t, post_f.
    eapply bridge_stmt_weaken with
      (pre := api_empty)
      (pn := traces_join (api_assign 11 2 1 101 (api_assume 10 1 true api_empty))
                         (api_assign 11 2 1 100 (api_assume 10 1 false api_empty)))
      (pc := traces_join api_bottom api_bottom)
      (pb := traces_join api_bottom api_bottom)
      (pr := traces_join api_bottom api_bottom);
      try (apply traces_is_included_refl).
    - apply bridge_stmt_sifthenelse_join; [reflexivity| |].
      + apply bridge_stmt_sset. reflexivity.
      + apply bridge_stmt_sset. reflexivity. }
  pose proof (Hsound le m t le' m' out [] tr traces_empty_nil Hex) as Hg.
  inversion Hex as [ | | | | | | | ? ? ? ? ? ? v1 b ? ? ? ? tr_br Hev Hbv Hbr | | | | | | ]; subst.
  assert (Hout : out = Out_normal).
  { destruct b; inversion Hbr; reflexivity. }
  split; [exact Hout|].
  rewrite Hout in Hg. simpl in Hg. exact Hg.
Qed.

(** Example 2: Concrete Clight [Sloop] ([while (i > 0) { i = i - 1; }]) widened
    via [api_enter_loop true] -> [api_widen true] -> 1 abstract body iteration
    -> [api_incr_loop_counter] -> exit [api_assume] -> [api_leave_loop].
    Every concrete execution of [ex_stmt_loop] (0, 1, 2, ..., arbitrarily many
    iterations!) is contained in [gamma_trace] of that single finite post-state. *)
Definition ex_loop_s0 : trace_state := api_empty.
Definition ex_loop_s1 : trace_state := api_enter_loop true 20 ex_loop_s0.
Definition ex_loop_s2 : trace_state := api_widen true 20 ex_loop_s1 ex_loop_s1.
Definition ex_loop_s3 : trace_state :=
  api_assign 22 3 1 202 (api_assume 21 201 true ex_loop_s2).
Definition ex_loop_s4 : trace_state := api_incr_loop_counter 20 ex_loop_s3.
Definition ex_loop_s5 : trace_state := api_assume 21 201 false ex_loop_s4.
Definition ex_loop_post : trace_state := api_leave_loop 20 ex_loop_s5.

Theorem bridge_example_sloop_arbitrary_iters_sound : forall fe ge e le m t le' m' out tr,
  exec_stmt_tr fe ge ex_cte e le m ex_stmt_loop t le' m' out tr ->
  out = Out_normal /\ gamma_trace ex_loop_post tr.
Proof.
  intros fe ge e le m t le' m' out tr Hex.
  inversion Hex as [ | | | | | | | | | | | | ? ? ? ? ? ? ? ? ? tr_loop Hsl | ]; subst.
  assert (Hout : out = Out_normal).
  { clear Hex.
    remember ex_stmt_loop_body1 as s1 eqn:E1.
    remember Sskip as s2 eqn:E2.
    induction Hsl; subst.
    - inversion H as [ | | | | |
                       ? ? ? ? ? ta lea ma tb leb mb outb tra trb Ha Hb
                     | ? ? ? ? ? ta lea ma outa tra Ha Hnea | | | | | | | ]; subst.
      + inversion Hb; subst. inversion H0.
      + inversion Ha as [ | | | | | | | ? ? ? ? ? ? v1 b ? ? ? ? tr_br Hev Hbv Hbr | | | | | | ]; subst.
        destruct b; inversion Hbr; subst; [contradiction | inversion H0; reflexivity].
    - inversion H1; subst. inversion H2.
    - exact (IHHsl eq_refl eq_refl). }
  split; [exact Hout|].
  change ([EvMsg msg_enter_loop] ++ tr_loop ++ [EvMsg msg_leave_loop])
    with ([] ++ ([EvMsg msg_enter_loop] ++ tr_loop ++ [EvMsg msg_leave_loop])).
  assert (Hs5 :
    ex_loop_s5 =
    TsGraph (mk_trace_record 0
      (LOpenLoop 20 2
        [(4, TrEps, 2);
         (3, TrEvent (EvAssign 22 3 1 202), 4);
         (2, TrEvent (EvAssume 21 201 true), 3)]
        5
        [(2, TrEvent (EvAssume 21 201 false), 5)]
        (LBase 1 [(0, TrEvent (EvMsg msg_enter_loop), 1)]))
      6 false [] [])).
  { vm_compute. reflexivity. }
  unfold ex_loop_post, api_leave_loop. rewrite Hs5.
  eapply bridge_sloop_open_loop_cycle_sound with
    (fe := fe) (ge := ge) (cte := ex_cte) (e := e)
    (s1 := ex_stmt_loop_body1) (s2 := Sskip)
    (le := le) (m := m) (t := t) (le' := le') (m' := m') (out := out);
    [ | | | | exact Hex].
  - simpl. eapply GP_StepEvent; [left; reflexivity | apply GP_Refl].
  - (* Single body iteration trace: [EvAssume 21 201 true; EvAssign 22 3 1 202] *)
    intros le0 m0 t1 le1 m1 out1 t2 le2 m2 tr1 tr2 H1 Honc H2.
    inversion H2; subst. rewrite app_nil_r.
    inversion H1 as [ | | | | |
                      ? ? ? ? ? ta lea ma tb leb mb outb tra trb Ha Hb
                    | ? ? ? ? ? ta lea ma outa tra Ha Hnea | | | | | | | ]; subst.
    + inversion Ha as [ | | | | | | | ? ? ? ? ? ? v1 b ? ? ? ? tr_br Hev Hbv Hbr | | | | | | ]; subst.
      destruct b; [| inversion Hbr; subst].
      inversion Hbr; subst.
      inversion Hb; subst.
      simpl.
      eapply GP_StepEvent; [right; right; left; reflexivity|].
      eapply GP_StepEvent; [right; left; reflexivity|].
      eapply GP_StepEps; [left; reflexivity | apply GP_Refl].
    + inversion Ha as [ | | | | | | | ? ? ? ? ? ? v1 b ? ? ? ? tr_br Hev Hbv Hbr | | | | | | ]; subst.
      destruct b; inversion Hbr; subst; [contradiction | inversion Honc].
  - (* Exiting body trace (break): [EvAssume 21 201 false] *)
    intros le0 m0 t1 le1 m1 out1 out0 tr1 H1 Hobr.
    inversion H1 as [ | | | | |
                      ? ? ? ? ? ta lea ma tb leb mb outb tra trb Ha Hb
                    | ? ? ? ? ? ta lea ma outa tra Ha Hnea | | | | | | | ]; subst.
    + inversion Hb; subst. inversion Hobr.
    + inversion Ha as [ | | | | | | | ? ? ? ? ? ? v1 b ? ? ? ? tr_br Hev Hbv Hbr | | | | | | ]; subst.
      destruct b; [inversion Hbr; subst; contradiction|].
      inversion Hbr; subst. simpl.
      eapply GP_StepEvent; [left; reflexivity | apply GP_Refl].
  - (* s2 = Sskip never breaks or returns *)
    intros le0 m0 t1 le1 m1 out1 t2 le2 m2 out2 out0 tr1 tr2 _ _ H2 Hobr.
    inversion H2; subst. inversion Hobr.
Qed.

(** Example 3: Concrete Clight [Scall] + [Mem_exec] [api_filter]/[api_reuse]
    replay soundness on [ex_fn_copy]. *)
Definition ex_copy_transfer (s : trace_state) : trace_state :=
  match s with
  | TsBottom => TsBottom
  | TsTop => TsTop
  | TsGraph _ =>
      api_leave_scope 40 []
        (api_assign 31 2 1 1
           (api_enter_scope (api_sk_local 40) [] s))
  end.

Theorem bridge_example_scall_and_memexec_sound : forall fe ge e le m t le' m' out tr bases,
  (forall vf, eval_expr ge e le m (Evar ex_id_f (Tfunction [ex_i32] Tvoid cc_default)) vf ->
              Genv.find_funct ge vf = Some (Internal ex_fn_copy)) ->
  let call_in := api_start_call true 40 30 [(1, 1, 101)] None false api_empty in
  let cached_out := ex_copy_transfer call_in in
  let replayed_post :=
    api_finalize_call 40 false api_empty (api_reuse bases call_in cached_out) in
  exec_stmt_tr fe ge ex_cte e le m ex_stmt_call t le' m' out tr ->
  out = Out_normal /\ gamma_trace replayed_post tr.
Proof.
  intros fe ge e le m t le' m' out tr bases Hfn call_in cached_out replayed_post Hex.
  change tr with ([] ++ tr).
  unfold replayed_post, cached_out, call_in.
  unfold ex_stmt_call in Hex.
  eapply (bridge_memexec_scall_replay_sound fe ge ex_cte e None
            (Evar ex_id_f (Tfunction [ex_i32] Tvoid cc_default)) [ex_e_1]
            ex_fn_copy bases false api_empty api_empty
            (ex_copy_transfer (api_start_call true 40 30 [(1, 1, 101)] None false api_empty))
            ex_copy_transfer le m t le' m' out [] tr);
    try reflexivity; try exact Hfn; try exact traces_empty_nil; try exact Hex.
  intros s m0 vargs0 t0 m1 vres0 tr0 tr_c Hds Hg Hfc.
  destruct s as [|r|]; [contradiction | | exact I].
  inversion Hfc as [? ? ? ? e0 le1 le2 m_1 m_2 out0 ? ? tr_b Hfe Hexec Hres Hfl | ]; subst.
  simpl fn_body in Hexec.
  inversion Hexec as [ | | | | |
                       ? ? ? ? ? t1 le_a m_a t2 le_b m_b out_b tr1 tr2 H1 H2
                     | ? ? ? ? ? t1 le_a m_a out_a tr1 H1 Hne | | | | | | | ]; subst.
  - inversion H1; subst. inversion H2; subst.
    rewrite app_nil_r.
    replace (tr0 ++
             [EvEnterScope (cte_func_id ex_cte (Internal ex_fn_copy))
                (clight_local_vars ex_cte ex_fn_copy)] ++
             [EvAssign (cte_stmt_id ex_cte (Sset ex_id_y ex_e_x))
                (cte_ident_id ex_cte ex_id_y) (cte_type_id ex_cte (typeof ex_e_x))
                (cte_expr_id ex_cte ex_e_x)] ++
             [EvLeaveScope (cte_func_id ex_cte (Internal ex_fn_copy))
                (clight_local_vars ex_cte ex_fn_copy)])
      with (((tr0 ++ [EvEnterScope 40 []]) ++ [EvAssign 31 2 1 1]) ++ [EvLeaveScope 40 []])
      by (rewrite !app_assoc; reflexivity).
    unfold ex_copy_transfer.
    apply traces_leave_scope_sound.
    + unfold api_assign, traces_assign.
      rewrite traces_add_event_preserves_declared.
      apply traces_enter_scope_preserves_declared. exact Hds.
    + apply traces_assign_sound.
      * apply traces_enter_scope_preserves_declared. exact Hds.
      * apply traces_enter_scope_local_sound; [exact Hds | exact Hg].
  - exfalso. inversion H1; subst. apply Hne. reflexivity.
Qed.

