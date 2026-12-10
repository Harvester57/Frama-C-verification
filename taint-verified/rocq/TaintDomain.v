(** * TaintDomain: verified transfer functions of [Taint_core].

    Formalizes Frama-C 34.0~beta [TransferSingleTaint], [TransferMultiTaint],
    ACSL taint/untaint annotations, [logic_assign], interprocedural
    [start_call] / [finalize_call] / [enter_scope] / [leave_scope] (including
    the recursion fix for #33 and MemExec filter/reuse fixes for #34), plus
    faithful [_upstream] models for confirmed live defects. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone LmapBitwise.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptSet.
From TaintVerified Require Import TaintTypes TaintState.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Expression dependencies and taint evaluation                   *)
(** ========================================================================= *)

(** Mirrors [Deps.t] ([Eva_ast.PreciseDepsOf.deps_of_exp]):
    - [deps_data]: bits read directly to compute the expression value;
    - [deps_indirect]: bits read to compute addresses/indices (e.g. [p] in
      [*p] or [i] in [a[i]]). *)
Record deps : Type := mk_deps {
  deps_data : tzone;
  deps_indirect : tzone
}.

Definition wf_deps (d : deps) : Prop :=
  wf_tzone (deps_data d) /\ wf_tzone (deps_indirect d).

Definition deps_zone (d : deps) : tzone :=
  tz_join (deps_data d) (deps_indirect d).

Record eval_taint : Type := mk_eval_taint {
  et_data : bool;
  et_ctrl : bool
}.

(** Evaluate the data and control taint of an expression with dependencies [d]
    in single-taint state [st]:
    - [et_data]: [deps_data d] intersects [ts_data st];
    - [et_ctrl]: [deps_data d] intersects [ts_control st], OR [deps_indirect d]
      intersects either [ts_data st] or [ts_control st] (address/index taint
      always produces indirect taint on the dereferenced value). *)
Definition ts_eval_deps (st : single_taint_state) (d : deps) : eval_taint :=
  mk_eval_taint
    (tz_intersects (ts_data st) (deps_data d))
    (tz_intersects (ts_control st) (deps_data d) || ts_intersects st (deps_indirect d)).

Definition et_kind (et : eval_taint) : taint_kind :=
  if et_data et then Direct
  else if et_ctrl et then Indirect
  else Untainted.

Theorem ts_eval_deps_sound : forall Val env st d (m1 m2 : base_id -> Z -> Val) cd,
  wf_single st -> wf_deps d ->
  gamma_single_rel env st m1 m2 cd ->
  et_data (ts_eval_deps st d) = false ->
  et_ctrl (ts_eval_deps st d) = false ->
  (forall b p, 0 <= b -> in_range env b p ->
     (gamma_tzone (deps_data d) b p \/ gamma_tzone (deps_indirect d) b p) ->
     m1 b p = m2 b p).
Proof.
  intros Val env st d m1 m2 cd Hwf [Hddw Hdiw] [Hmem _] Hnd Hnc b p Hb Hr [Hdd | Hdi].
  - destruct Hwf as (Hd & Hc & _). apply Hmem; try assumption.
    + intros Hz. assert (Hi : tz_intersects (ts_data st) (deps_data d) = true)
        by (apply tz_intersects_sound; [exact Hd | exact Hddw | exists b, p; split; assumption]).
      simpl in Hnd. congruence.
    + intros Hz. assert (Hi : tz_intersects (ts_control st) (deps_data d) = true)
        by (apply tz_intersects_sound; [exact Hc | exact Hddw | exists b, p; split; assumption]).
      simpl in Hnc. rewrite Hi in Hnc. discriminate.
  - apply Hmem; try assumption.
    + intros Hz. pose proof (ts_intersects_sound _ _ _ _ Hwf Hdiw (or_introl Hz) Hdi) as Hi.
      simpl in Hnc. rewrite Hi, orb_true_r in Hnc. discriminate.
    + intros Hz. pose proof (ts_intersects_sound _ _ _ _ Hwf Hdiw (or_intror Hz) Hdi) as Hi.
      simpl in Hnc. rewrite Hi, orb_true_r in Hnc. discriminate.
Qed.

(** Indirect address/index dereference theorem: if any bit in [deps_indirect d]
    (such as pointer [p] in [*p] or index [i] in [a[i]]) is tainted in [st],
    then [et_ctrl (ts_eval_deps st d) = true]. *)
Theorem ts_eval_deps_indirect_taint : forall st d b p,
  wf_single st -> wf_deps d ->
  (gamma_tzone (ts_data st) b p \/ gamma_tzone (ts_control st) b p) ->
  gamma_tzone (deps_indirect d) b p ->
  et_ctrl (ts_eval_deps st d) = true.
Proof.
  intros st d b p Hwf [_ Hdiw] Ht Hi. simpl. apply orb_true_iff. right.
  eapply ts_intersects_sound; [exact Hwf | exact Hdiw | exact Ht | exact Hi].
Qed.

(** ========================================================================= *)
(** Section 2: Control-dependency filtering, [assume], and [assign]           *)
(** ========================================================================= *)

(** Postdominance predicate: [postdom cur_stmt assume_stmt = true] means every
    execution path from [assume_stmt] to function exit passes through
    [cur_stmt].  Keeping only statements NOT postdominated by [cur_stmt]
    mirrors [TransferSingleTaint.filter_active_tainted_assumes]
    ([taint_domain.ml:358-364]). *)
Definition ts_filter_assumes (postdom : stmt_id -> stmt_id -> bool)
  (cur_stmt : stmt_id) (st : single_taint_state) : single_taint_state :=
  mk_single_taint
    (ts_data st)
    (ts_control st)
    (ss_filter (fun s => negb (postdom cur_stmt s)) (ts_assumes st))
    (ts_tainted_call st).

Theorem ts_filter_assumes_wf : forall postdom cur_stmt st,
  wf_single st -> wf_single (ts_filter_assumes postdom cur_stmt st).
Proof.
  intros postdom cur_stmt st (Hd & Hc & Ha).
  split; [exact Hd | split; [exact Hc | apply ss_filter_wf; exact Ha]].
Qed.

(** Control-taint scoping theorem (covers loops and early exits such as
    [return]/[break]): if [cur_stmt] does NOT postdominate an active tainted
    assume [s] (or [ts_tainted_call st = true]), then [cur_stmt] remains in
    a tainted control scope after [ts_filter_assumes]. *)
Theorem ts_filter_assumes_active : forall postdom cur_stmt st,
  wf_single st ->
  (ts_tainted_call st = true \/
   exists s, ss_mem s (ts_assumes st) = true /\ postdom cur_stmt s = false) ->
  ts_is_in_tainted_scope (ts_filter_assumes postdom cur_stmt st) = true.
Proof.
  intros postdom cur_stmt st (_ & _ & Ha) [Htc | [s [Hs Hnp]]].
  - unfold ts_is_in_tainted_scope, ts_filter_assumes; simpl.
    rewrite Htc. reflexivity.
  - unfold ts_is_in_tainted_scope, ts_filter_assumes; simpl.
    apply orb_true_iff. right. apply negb_true_iff.
    apply (ss_nonempty_inhabited _ (ss_filter_wf _ _ Ha)).
    exists s. apply ss_filter_in; [exact Ha |].
    split; [rewrite Hnp; reflexivity | exact Hs].
Qed.

(** [assume]: records [cur_stmt] in [ts_assumes] whenever [exp_zone] is
    tainted and [ts_tainted_call st = false] ([taint_domain.ml:460-474]). *)
Definition ts_assume (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (exp_zone : tzone) (st : single_taint_state) : single_taint_state :=
  let st1 := ts_filter_assumes postdom cur_stmt st in
  let tainted := ts_intersects st1 exp_zone in
  if tainted && negb (ts_tainted_call st1) then
    mk_single_taint
      (ts_data st1)
      (ts_control st1)
      (ss_add cur_stmt (ts_assumes st1))
      (ts_tainted_call st1)
  else st1.

Theorem ts_assume_wf : forall postdom cur_stmt exp_zone st,
  wf_single st -> wf_single (ts_assume postdom cur_stmt exp_zone st).
Proof.
  intros postdom cur_stmt exp_zone st Hwf.
  unfold ts_assume.
  destruct (ts_filter_assumes_wf postdom cur_stmt st Hwf) as (Hd & Hc & Ha).
  destruct (ts_intersects (ts_filter_assumes postdom cur_stmt st) exp_zone &&
            negb (ts_tainted_call (ts_filter_assumes postdom cur_stmt st))).
  - split; [exact Hd | split; [exact Hc | apply ss_add_wf; exact Ha]].
  - repeat split; assumption.
Qed.

(** Soundness of [assume] / branch-condition control-taint propagation:
    if the branch condition reads [exp_zone] and the two executions either
    disagree on some valid bit of [exp_zone] or were already on a divergent
    control path (witnessed by a non-postdominated assume or [tainted_call]),
    then the post-state is in a tainted control scope and preserves memory
    non-interference. *)
Theorem ts_assume_sound : forall Val env postdom cur_stmt exp_zone st
  (m1 m2 : base_id -> Z -> Val) cd cd',
  wf_single st -> wf_tzone exp_zone ->
  gamma_single_rel env st m1 m2 cd ->
  (cd' = true ->
     (exists b p, 0 <= b /\ in_range env b p /\ gamma_tzone exp_zone b p /\ m1 b p <> m2 b p) \/
     ts_tainted_call st = true \/
     (exists s, ss_mem s (ts_assumes st) = true /\ postdom cur_stmt s = false)) ->
  gamma_single_rel env (ts_assume postdom cur_stmt exp_zone st) m1 m2 cd'.
Proof.
  intros Val env postdom cur_stmt exp_zone st m1 m2 cd cd' Hwf Hwez [Hmem _] Hcd'.
  unfold ts_assume.
  set (st1 := ts_filter_assumes postdom cur_stmt st).
  assert (Hwf1 : wf_single st1) by (apply ts_filter_assumes_wf; exact Hwf).
  assert (Hmem1 : forall b p, 0 <= b -> in_range env b p ->
                    ~ gamma_tzone (ts_data st1) b p ->
                    ~ gamma_tzone (ts_control st1) b p -> m1 b p = m2 b p) by exact Hmem.
  destruct (ts_intersects st1 exp_zone) eqn:Eint.
  - destruct (ts_tainted_call st1) eqn:Etc; simpl.
    + split; [exact Hmem1 |].
      intros _. unfold ts_is_in_tainted_scope. rewrite Etc. reflexivity.
    + split; [exact Hmem1 |].
      intros _. unfold ts_is_in_tainted_scope; simpl.
      apply negb_true_iff.
      apply (ss_nonempty_inhabited _ (ss_add_wf _ _ (proj2 (proj2 Hwf1)))).
      exists cur_stmt. apply ss_add_in; [exact (proj2 (proj2 Hwf1)) | left; reflexivity].
  - simpl. split; [exact Hmem1 |].
    intros Hc'. destruct (Hcd' Hc') as [(b & p & Hb & Hr & Hz & Hneq) | [Htc | Hact]].
    + exfalso.
      assert (Hnd : ~ gamma_tzone (ts_data st1) b p).
      { intros H. pose proof (ts_intersects_sound st1 exp_zone b p Hwf1 Hwez (or_introl H) Hz). congruence. }
      assert (Hnc : ~ gamma_tzone (ts_control st1) b p).
      { intros H. pose proof (ts_intersects_sound st1 exp_zone b p Hwf1 Hwez (or_intror H) Hz). congruence. }
      apply Hneq. apply Hmem1; assumption.
    + apply ts_filter_assumes_active; [exact Hwf | left; exact Htc].
    + apply ts_filter_assumes_active; [exact Hwf | right; exact Hact].
Qed.

(** Left-value dependency record for assignments ([taint_domain.ml:373-386]). *)
Record lval_info : Type := mk_lval_info {
  lv_data : tzone;
  lv_indirect : tzone;
  lv_is_singleton : bool
}.

Definition wf_lval_info (lv : lval_info) : Prop :=
  wf_tzone (lv_data lv) /\ wf_tzone (lv_indirect lv).

Definition ts_assign_aux (lv : lval_info) (exp_deps : deps)
  (st : single_taint_state) : single_taint_state :=
  let et := ts_eval_deps st exp_deps in
  let data_tainted := et_data et in
  let ctrl_tainted :=
    ts_is_in_tainted_scope st
    || ts_intersects st (lv_indirect lv)
    || et_ctrl et in
  ts_write data_tainted ctrl_tainted (lv_is_singleton lv) (lv_data lv) st.

Definition ts_assign (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (lv : lval_info) (exp_deps : deps) (st : single_taint_state) : single_taint_state :=
  let st1 := ts_filter_assumes postdom cur_stmt st in
  ts_assign_aux lv exp_deps st1.

(** Location-based assignment (handles imprecise locations, multi-base
    locations, weak bases, bitfields, and struct copies soundly via
    [LmapBitwise.lmb_loc_exact]). *)
Definition ts_assign_loc (env : model_env) (postdom : stmt_id -> stmt_id -> bool)
  (cur_stmt : stmt_id) (loc : location) (lv_ind : tzone) (exp_deps : deps)
  (st : single_taint_state) : single_taint_state :=
  let lv := mk_lval_info (zone_to_tzone (loc_zone loc)) lv_ind (lmb_loc_exact env loc) in
  ts_assign postdom cur_stmt lv exp_deps st.

Theorem ts_assign_aux_wf : forall lv exp_deps st,
  wf_single st -> wf_lval_info lv ->
  wf_single (ts_assign_aux lv exp_deps st).
Proof.
  intros lv exp_deps st Hwf [Hvd _]. unfold ts_assign_aux.
  apply ts_write_wf; assumption.
Qed.

Theorem ts_assign_wf : forall postdom cur_stmt lv exp_deps st,
  wf_single st -> wf_lval_info lv ->
  wf_single (ts_assign postdom cur_stmt lv exp_deps st).
Proof.
  intros postdom cur_stmt lv exp_deps st Hwf Hlv. unfold ts_assign.
  apply ts_assign_aux_wf; [apply ts_filter_assumes_wf; exact Hwf | exact Hlv].
Qed.

Theorem ts_assign_loc_wf : forall env postdom cur_stmt loc lv_ind exp_deps st,
  wf_single st -> wf_loc loc -> wf_tzone lv_ind ->
  wf_single (ts_assign_loc env postdom cur_stmt loc lv_ind exp_deps st).
Proof.
  intros env postdom cur_stmt loc lv_ind exp_deps st Hwf Hloc Hind.
  unfold ts_assign_loc. apply ts_assign_wf; [exact Hwf |].
  split; [apply zone_to_tzone_wf; apply loc_zone_wf; exact Hloc | exact Hind].
Qed.

(** Helper: if [ts_assign_aux] computes both [data_tainted = false] and
    [ctrl_tainted = false], then:
    - [ts_is_in_tainted_scope st = false] (so [cd = false]),
    - all bits of [lv_indirect], [deps_data], and [deps_indirect] agree. *)
Lemma ts_assign_aux_clean_deps : forall Val env lv exp_deps st (m1 m2 : base_id -> Z -> Val) cd,
  wf_single st -> wf_lval_info lv -> wf_deps exp_deps ->
  gamma_single_rel env st m1 m2 cd ->
  et_data (ts_eval_deps st exp_deps) = false ->
  (ts_is_in_tainted_scope st || ts_intersects st (lv_indirect lv) ||
   et_ctrl (ts_eval_deps st exp_deps)) = false ->
  cd = false /\
  (forall b p, 0 <= b -> in_range env b p ->
     (gamma_tzone (lv_indirect lv) b p \/
      gamma_tzone (deps_data exp_deps) b p \/
      gamma_tzone (deps_indirect exp_deps) b p) ->
     m1 b p = m2 b p).
Proof.
  intros Val env lv exp_deps st m1 m2 cd Hwf [_ Hvi] Hwd Hg Hdt Hct.
  apply orb_false_iff in Hct. destruct Hct as [Hct1 Hec].
  apply orb_false_iff in Hct1. destruct Hct1 as [Hsc Hli].
  split.
  - destruct cd; [| reflexivity].
    destruct Hg as [_ Hcd]. pose proof (Hcd eq_refl). congruence.
  - intros b p Hb Hr [H1 | [H2 | H3]].
    + destruct Hg as [Hmem _]. apply Hmem; try assumption; intros Hz.
      * pose proof (ts_intersects_sound st (lv_indirect lv) b p Hwf Hvi (or_introl Hz) H1). congruence.
      * pose proof (ts_intersects_sound st (lv_indirect lv) b p Hwf Hvi (or_intror Hz) H1). congruence.
    + eapply ts_eval_deps_sound; [exact Hwf | exact Hwd | exact Hg | exact Hdt | exact Hec | exact Hb | exact Hr | left; exact H2].
    + eapply ts_eval_deps_sound; [exact Hwf | exact Hwd | exact Hg | exact Hdt | exact Hec | exact Hb | exact Hr | right; exact H3].
Qed.

(** Soundness of strong assignment ([lv_is_singleton lv = true]):
    when both executions deterministically compute the same RHS value and same
    target whenever [cd = false] and all bits of [lv_indirect], [deps_data],
    [deps_indirect] agree, the post-state preserves relational non-interference. *)
Theorem ts_assign_aux_strong_sound : forall Val env lv exp_deps st
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  wf_single st -> wf_lval_info lv -> wf_deps exp_deps -> lv_is_singleton lv = true ->
  gamma_single_rel env st m1 m2 cd ->
  (forall b p, 0 <= b -> in_range env b p ->
     if tzone_memb (lv_data lv) b p then
       (cd = false ->
        (forall b' p', 0 <= b' -> in_range env b' p' ->
           (gamma_tzone (lv_indirect lv) b' p' \/
            gamma_tzone (deps_data exp_deps) b' p' \/
            gamma_tzone (deps_indirect exp_deps) b' p') ->
           m1 b' p' = m2 b' p') ->
        m1' b p = m2' b p)
     else
       m1' b p = m1 b p /\ m2' b p = m2 b p) ->
  gamma_single_rel env (ts_assign_aux lv exp_deps st) m1' m2' cd.
Proof.
  intros Val env lv exp_deps st m1 m2 m1' m2' cd Hwf Hlv Hwd Hsing Hg Hsem.
  unfold ts_assign_aux. rewrite Hsing.
  eapply ts_write_strong_sound; [exact Hwf | exact (proj1 Hlv) | exact Hg |].
  intros b p Hb Hr. specialize (Hsem b p Hb Hr).
  destruct (tzone_memb (lv_data lv) b p); [| exact Hsem].
  intros Hdt Hct.
  destruct (ts_assign_aux_clean_deps Val env lv exp_deps st m1 m2 cd Hwf Hlv Hwd Hg Hdt Hct) as [Hcd0 Hagree].
  exact (Hsem Hcd0 Hagree).
Qed.

(** Soundness of weak assignment ([lv_is_singleton lv = false]):
    covers imprecise locations, array writes [a[i] = e], pointer writes
    [*p = e], weak bases, and partial/bitfield updates. *)
Theorem ts_assign_aux_weak_sound : forall Val env lv exp_deps st
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  wf_single st -> wf_lval_info lv -> wf_deps exp_deps -> lv_is_singleton lv = false ->
  gamma_single_rel env st m1 m2 cd ->
  (forall b p, 0 <= b -> in_range env b p ->
     (m1' b p = m1 b p /\ m2' b p = m2 b p) \/
     (gamma_tzone (lv_data lv) b p /\
      (cd = false ->
       (forall b' p', 0 <= b' -> in_range env b' p' ->
          (gamma_tzone (lv_indirect lv) b' p' \/
           gamma_tzone (deps_data exp_deps) b' p' \/
           gamma_tzone (deps_indirect exp_deps) b' p') ->
          m1 b' p' = m2 b' p') ->
       m1' b p = m2' b p))) ->
  gamma_single_rel env (ts_assign_aux lv exp_deps st) m1' m2' cd.
Proof.
  intros Val env lv exp_deps st m1 m2 m1' m2' cd Hwf Hlv Hwd Hweak Hg Hsem.
  unfold ts_assign_aux. rewrite Hweak.
  eapply ts_write_weak_sound; [exact Hwf | exact (proj1 Hlv) | exact Hg |].
  intros b p Hb Hr. destruct (Hsem b p Hb Hr) as [Hsame | [Hin Hcl]]; [left; exact Hsame |].
  right. split; [exact Hin |]. intros Hdt Hct.
  destruct (ts_assign_aux_clean_deps Val env lv exp_deps st m1 m2 cd Hwf Hlv Hwd Hg Hdt Hct) as [Hcd0 Hagree].
  exact (Hcl Hcd0 Hagree).
Qed.

(** ========================================================================= *)
(** Section 3: Interprocedural transfers (calls and scopes)                   *)
(** ========================================================================= *)

(** [start_call] ([taint_domain.ml:476-488], fixed for GitHub #44):
    1. Filter active assumes at [call_stmt];
    2. Collapse current control scope OR tainted callee function-pointer tzone
       ([callee_zone]) into [tainted_call], and clear [assume_stmts] for the
       callee;
    3. Propagate taint from actual argument expressions to formal parameter
       zones. *)
Definition ts_start_call (postdom : stmt_id -> stmt_id -> bool) (call_stmt : stmt_id)
  (callee_zone : tzone) (args : list (tzone * deps))
  (st : single_taint_state) : single_taint_state :=
  let st1 := ts_filter_assumes postdom call_stmt st in
  let tc := ts_is_in_tainted_scope st1 || ts_intersects st1 callee_zone in
  let st2 := mk_single_taint (ts_data st1) (ts_control st1) ss_empty tc in
  fold_left
    (fun s arg =>
       ts_assign_aux (mk_lval_info (fst arg) tz_bottom true) (snd arg) s)
    args st2.

(** [finalize_call] ([taint_domain.ml:544-548]):
    Keep callee's updated [ts_data] and [ts_control], and restore caller's
    [ts_assumes] and [ts_tainted_call]. *)
Definition ts_finalize_call (pre post : single_taint_state) : single_taint_state :=
  mk_single_taint
    (ts_data post)
    (ts_control post)
    (ts_assumes pre)
    (ts_tainted_call pre).

Theorem ts_start_call_wf : forall postdom call_stmt callee_zone args st,
  wf_single st ->
  Forall (fun a => wf_tzone (fst a)) args ->
  wf_single (ts_start_call postdom call_stmt callee_zone args st).
Proof.
  intros postdom call_stmt callee_zone args st Hwf Hargs. unfold ts_start_call.
  set (st1 := ts_filter_assumes postdom call_stmt st).
  assert (Hwf2 : wf_single (mk_single_taint (ts_data st1) (ts_control st1) ss_empty
                              (ts_is_in_tainted_scope st1 || ts_intersects st1 callee_zone))).
  { destruct (ts_filter_assumes_wf postdom call_stmt st Hwf) as (Hd & Hc & _).
    split; [exact Hd | split; [exact Hc | apply ss_empty_wf]]. }
  revert Hwf2. generalize (mk_single_taint (ts_data st1) (ts_control st1) ss_empty
                              (ts_is_in_tainted_scope st1 || ts_intersects st1 callee_zone)).
  induction args as [| [fz fd] r IH]; intros s Hs; simpl; [exact Hs |].
  inversion Hargs; subst. apply IH; [exact H2 |].
  apply ts_assign_aux_wf; [exact Hs | split; [exact H1 | apply tz_bottom_wf]].
Qed.

(** Indirect callee soundness (fixes GitHub #44): if any valid bit of
    [callee_zone] differs between the two executions (so they may dispatch to
    different functions), [ts_start_call] sets [ts_tainted_call = true]. *)
Theorem ts_start_call_callee_taint_sound : forall Val env postdom call_stmt callee_zone args st
  (m1 m2 : base_id -> Z -> Val) cd b p,
  wf_single st -> wf_tzone callee_zone ->
  gamma_single_rel env st m1 m2 cd ->
  0 <= b -> in_range env b p ->
  gamma_tzone callee_zone b p ->
  m1 b p <> m2 b p ->
  ts_tainted_call (ts_start_call postdom call_stmt callee_zone args st) = true.
Proof.
  intros Val env postdom call_stmt callee_zone args st m1 m2 cd b p Hwf Hwcz [Hmem _] Hb Hr Hz Hneq.
  unfold ts_start_call.
  set (st1 := ts_filter_assumes postdom call_stmt st).
  assert (Hwf1 : wf_single st1) by (apply ts_filter_assumes_wf; exact Hwf).
  assert (Hint : ts_intersects st1 callee_zone = true).
  { destruct (ts_intersects st1 callee_zone) eqn:Ei; [reflexivity |].
    exfalso. apply Hneq. apply Hmem; try assumption; intros H.
    - pose proof (ts_intersects_sound st1 callee_zone b p Hwf1 Hwcz (or_introl H) Hz). congruence.
    - pose proof (ts_intersects_sound st1 callee_zone b p Hwf1 Hwcz (or_intror H) Hz). congruence. }
  rewrite Hint, orb_true_r.
  assert (Htc0 : ts_tainted_call (mk_single_taint (ts_data st1) (ts_control st1) ss_empty true) = true)
    by reflexivity.
  revert Htc0.
  generalize (mk_single_taint (ts_data st1) (ts_control st1) ss_empty true).
  induction args as [| [fz fd] r IH]; intros s Hs; simpl; [exact Hs |].
  apply IH. exact Hs.
Qed.

Theorem ts_finalize_call_wf : forall pre post,
  wf_single pre -> wf_single post -> wf_single (ts_finalize_call pre post).
Proof.
  intros pre post (_ & _ & Ha1) (Hd2 & Hc2 & _).
  split; [exact Hd2 | split; [exact Hc2 | exact Ha1]].
Qed.

Theorem ts_finalize_call_sound : forall Val env pre post (m1 m2 : base_id -> Z -> Val) cd,
  gamma_single_rel env post m1 m2 false ->
  (cd = true -> ts_is_in_tainted_scope pre = true) ->
  gamma_single_rel env (ts_finalize_call pre post) m1 m2 cd.
Proof.
  intros Val env pre post m1 m2 cd [Hmem _] Hcd.
  split; [exact Hmem | exact Hcd].
Qed.

(** ------------------------------------------------------------------------- *)
(** Section 3b: Verified recursive call handling (GH #33: all 4 witnesses)    *)
(** ------------------------------------------------------------------------- *)

(** Simultaneous bit-exact base renaming on a tzone:
    removes every source and destination base of [subst] from [z], then
    copies the exact bit intervals [tz_find src z] of each [(src, dst)] pair
    into [dst]. *)
Definition z_rename_bases (subst : list (base_id * base_id)) (z : tzone) : tzone :=
  let srcs := map fst subst in
  let dsts := map snd subst in
  let base_kept :=
    tz_filter_base (fun b => negb (base_in_list srcs b) && negb (base_in_list dsts b)) z in
  fold_left
    (fun acc p =>
       let '(src, dst) := p in
       if 0 <=? dst then tz_join acc (tz_inject dst (tz_find src z)) else acc)
    subst base_kept.

Lemma z_rename_bases_aux_wf : forall subst orig_z acc,
  wf_tzone orig_z -> wf_tzone acc ->
  wf_tzone (fold_left
    (fun a p =>
       let '(src, dst) := p in
       if 0 <=? dst then tz_join a (tz_inject dst (tz_find src orig_z)) else a)
    subst acc).
Proof.
  induction subst as [| [src dst] r IH]; intros orig_z acc Hwo Hwa; simpl; [exact Hwa |].
  apply IH; [exact Hwo |].
  destruct (Z.leb_spec 0 dst) as [Hd | _]; [| exact Hwa].
  apply tz_join_wf; [exact Hwa | apply tz_inject_wf; [exact Hd | exact (tz_find_wf src orig_z Hwo)]].
Qed.

Lemma z_rename_bases_wf : forall subst z,
  wf_tzone z -> wf_tzone (z_rename_bases subst z).
Proof.
  intros subst z Hwz. unfold z_rename_bases.
  apply z_rename_bases_aux_wf; [exact Hwz | apply tz_filter_base_wf; exact Hwz].
Qed.

Lemma z_rename_bases_aux_mono : forall subst orig_z acc b p,
  wf_tzone orig_z -> wf_tzone acc ->
  gamma_tzone acc b p ->
  gamma_tzone (fold_left
    (fun a q =>
       let '(src, dst) := q in
       if 0 <=? dst then tz_join a (tz_inject dst (tz_find src orig_z)) else a)
    subst acc) b p.
Proof.
  induction subst as [| [src dst] r IH]; intros orig_z acc b p Hwo Hwa Hg; simpl; [exact Hg |].
  destruct (Z.leb_spec 0 dst) as [Hd | _].
  - assert (Hwi : wf_tzone (tz_inject dst (tz_find src orig_z)))
      by (apply tz_inject_wf; [exact Hd | exact (tz_find_wf src orig_z Hwo)]).
    apply IH; [exact Hwo | apply tz_join_wf; assumption |].
    apply tz_join_sound; [exact Hwa | exact Hwi | left; exact Hg].
  - exact (IH orig_z acc b p Hwo Hwa Hg).
Qed.

Lemma z_rename_bases_aux_mapped : forall subst orig_z acc src dst p,
  wf_tzone orig_z -> wf_tzone acc ->
  In (src, dst) subst ->
  0 <= dst ->
  gamma_tzone orig_z src p ->
  gamma_tzone (fold_left
    (fun a q =>
       let '(s0, d0) := q in
       if 0 <=? d0 then tz_join a (tz_inject d0 (tz_find s0 orig_z)) else a)
    subst acc) dst p.
Proof.
  induction subst as [| [s0 d0] r IH]; intros orig_z acc src dst p Hwo Hwa Hin Hd Hg;
    simpl in *; [contradiction |].
  destruct Hin as [Heq | Hin].
  - inversion Heq; subst s0 d0.
    assert (Hleb : (0 <=? dst) = true) by (apply Z.leb_le; exact Hd).
    rewrite Hleb.
    assert (Hwi : wf_tzone (tz_inject dst (tz_find src orig_z)))
      by (apply tz_inject_wf; [exact Hd | exact (tz_find_wf src orig_z Hwo)]).
    apply z_rename_bases_aux_mono; [exact Hwo | apply tz_join_wf; assumption |].
    apply tz_join_sound; [exact Hwa | exact Hwi | right].
    apply tz_inject_iff. split; [reflexivity | exact (proj2 (tz_find_sound src orig_z p) Hg)].
  - destruct (Z.leb_spec 0 d0) as [Hd0 | _].
    + apply IH with (src := src); try assumption.
      apply tz_join_wf; [exact Hwa | apply tz_inject_wf; [exact Hd0 | exact (tz_find_wf s0 orig_z Hwo)]].
    + exact (IH orig_z acc src dst p Hwo Hwa Hin Hd Hg).
Qed.

Lemma z_rename_bases_kept : forall subst z b p,
  wf_tzone z ->
  ~ In b (map fst subst) ->
  ~ In b (map snd subst) ->
  gamma_tzone z b p ->
  gamma_tzone (z_rename_bases subst z) b p.
Proof.
  intros subst z b p Hwz Hns Hnd Hg. unfold z_rename_bases.
  apply z_rename_bases_aux_mono; [exact Hwz | apply tz_filter_base_wf; exact Hwz |].
  apply tz_filter_base_sound; [exact Hwz | | exact Hg].
  unfold base_in_list.
  assert (Ef : existsb (Z.eqb b) (map fst subst) = false) by (apply existsb_eqb_false; exact Hns).
  assert (Es : existsb (Z.eqb b) (map snd subst) = false) by (apply existsb_eqb_false; exact Hnd).
  rewrite Ef, Es. reflexivity.
Qed.

Lemma z_rename_bases_mapped : forall subst z src dst p,
  wf_tzone z ->
  In (src, dst) subst ->
  0 <= dst ->
  gamma_tzone z src p ->
  gamma_tzone (z_rename_bases subst z) dst p.
Proof.
  intros subst z src dst p Hwz Hin Hd Hg. unfold z_rename_bases.
  exact (z_rename_bases_aux_mapped subst z _ src dst p Hwz (tz_filter_base_wf _ _ Hwz) Hin Hd Hg).
Qed.

Definition ts_rename_bases (subst : list (base_id * base_id))
  (st : single_taint_state) : single_taint_state :=
  mk_single_taint
    (z_rename_bases subst (ts_data st))
    (z_rename_bases subst (ts_control st))
    (ts_assumes st)
    (ts_tainted_call st).

Theorem ts_rename_bases_wf : forall subst st,
  wf_single st -> wf_single (ts_rename_bases subst st).
Proof.
  intros subst st (Hd & Hc & Ha).
  split; [apply z_rename_bases_wf; exact Hd |].
  split; [apply z_rename_bases_wf; exact Hc | exact Ha].
Qed.

Theorem ts_rename_bases_sound : forall Val env subst st
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  wf_single st ->
  Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
  gamma_single_rel env st m1 m2 cd ->
  (forall src dst p, In (src, dst) subst -> in_range env dst p ->
     in_range env src p /\ m1' dst p = m1 src p /\ m2' dst p = m2 src p) ->
  (forall b p, 0 <= b -> in_range env b p ->
     In b (map fst subst) -> ~ In b (map snd subst) -> m1' b p = m2' b p) ->
  (forall b p, 0 <= b -> in_range env b p ->
     ~ In b (map fst subst) -> ~ In b (map snd subst) ->
     m1' b p = m1 b p /\ m2' b p = m2 b p) ->
  gamma_single_rel env (ts_rename_bases subst st) m1' m2' cd.
Proof.
  intros Val env subst st m1 m2 m1' m2' cd (Hd & Hc & Ha) Hsub [Hmem Hcd] Hmap Hsrc Hoth.
  split; [| exact Hcd].
  intros b p Hb Hr Hnd Hnc.
  destruct (existsb (Z.eqb b) (map snd subst)) eqn:Esnd.
  - apply existsb_eqb_iff in Esnd.
    apply in_map_iff in Esnd as [[src dst] [Heq Hin]]. simpl in Heq. subst dst.
    rewrite Forall_forall in Hsub. destruct (Hsub (src, b) Hin) as [Hsrc0 Hb0].
    destruct (Hmap src b p Hin Hr) as (Hr_src & E1 & E2).
    rewrite E1, E2.
    apply Hmem; [exact Hsrc0 | exact Hr_src | |].
    + intro Hz. apply Hnd. simpl.
      exact (z_rename_bases_mapped subst (ts_data st) src b p Hd Hin Hb0 Hz).
    + intro Hz. apply Hnc. simpl.
      exact (z_rename_bases_mapped subst (ts_control st) src b p Hc Hin Hb0 Hz).
  - apply existsb_eqb_false in Esnd.
    destruct (existsb (Z.eqb b) (map fst subst)) eqn:Efst.
    + apply existsb_eqb_iff in Efst. exact (Hsrc b p Hb Hr Efst Esnd).
    + apply existsb_eqb_false in Efst.
      destruct (Hoth b p Hb Hr Efst Esnd) as [E1 E2].
      rewrite E1, E2.
      apply Hmem; [exact Hb | exact Hr | |].
      * intro Hz. apply Hnd. simpl.
        exact (z_rename_bases_kept subst (ts_data st) b p Hd Efst Esnd Hz).
      * intro Hz. apply Hnc. simpl.
        exact (z_rename_bases_kept subst (ts_control st) b p Hc Efst Esnd Hz).
Qed.

(** Bind pre-evaluated argument taints simultaneously into the renamed
    callee state: each formal tzone is strongly written with the taint
    evaluated on the pre-rename caller state, avoiding both rename-indirection
    and sequential formal-clobbering (fixes GH #33 argument variants). *)
Definition ts_bind_evaled_args (tc : bool) (evaled : list (tzone * eval_taint))
  (st : single_taint_state) : single_taint_state :=
  fold_left
    (fun s item =>
       let '(fz, et) := item in
       ts_write (et_data et) (tc || et_ctrl et) true fz s)
    evaled st.

Lemma ts_bind_evaled_args_wf : forall tc evaled st,
  wf_single st ->
  Forall (fun a => wf_tzone (fst a)) evaled ->
  wf_single (ts_bind_evaled_args tc evaled st).
Proof.
  intros tc evaled. induction evaled as [| [fz et] r IH]; intros st Hwf Hfa; simpl; [exact Hwf |].
  inversion Hfa as [| ? ? Hfz Hr]; subst. simpl in Hfz.
  apply IH; [apply ts_write_wf; assumption | exact Hr].
Qed.

Lemma ts_bind_evaled_args_tainted_call : forall tc evaled st,
  ts_tainted_call (ts_bind_evaled_args tc evaled st) = ts_tainted_call st.
Proof.
  intros tc evaled. induction evaled as [| [fz et] r IH]; intro st; simpl; [reflexivity |].
  rewrite IH. reflexivity.
Qed.

Lemma ts_bind_evaled_args_assumes : forall tc evaled st,
  ts_assumes (ts_bind_evaled_args tc evaled st) = ts_assumes st.
Proof.
  intros tc evaled. induction evaled as [| [fz et] r IH]; intro st; simpl; [reflexivity |].
  rewrite IH. reflexivity.
Qed.

Lemma ts_bind_evaled_args_outside : forall tc evaled st b p,
  wf_single st ->
  Forall (fun a => wf_tzone (fst a)) evaled ->
  (forall fz et, In (fz, et) evaled -> ~ gamma_tzone fz b p) ->
  (gamma_tzone (ts_data st) b p -> gamma_tzone (ts_data (ts_bind_evaled_args tc evaled st)) b p) /\
  (gamma_tzone (ts_control st) b p -> gamma_tzone (ts_control (ts_bind_evaled_args tc evaled st)) b p).
Proof.
  intros tc evaled.
  induction evaled as [| [fz et] r IH]; intros st b p Hwf Hfa Hout; simpl; [tauto |].
  inversion Hfa as [| ? ? Hwfz Hfar]; subst. simpl in Hwfz.
  assert (Hnot0 : ~ gamma_tzone fz b p) by (apply (Hout fz et); left; reflexivity).
  assert (Hstep :
    (gamma_tzone (ts_data st) b p ->
     gamma_tzone (ts_data (ts_write (et_data et) (tc || et_ctrl et) true fz st)) b p) /\
    (gamma_tzone (ts_control st) b p ->
     gamma_tzone (ts_control (ts_write (et_data et) (tc || et_ctrl et) true fz st)) b p)).
  { destruct Hwf as (Hd & Hc & _). split; intro Hz.
    - unfold ts_write, ts_update_zone; simpl.
      destruct (et_data et);
        [apply tz_join_sound; [exact Hd | exact Hwfz | left; exact Hz]
        | apply tz_diff_sound; [exact Hd | exact Hwfz | exact Hz | exact Hnot0]].
    - unfold ts_write, ts_update_zone; simpl.
      destruct (tc || et_ctrl et);
        [apply tz_join_sound; [exact Hc | exact Hwfz | left; exact Hz]
        | apply tz_diff_sound; [exact Hc | exact Hwfz | exact Hz | exact Hnot0]]. }
  destruct (IH (ts_write (et_data et) (tc || et_ctrl et) true fz st) b p
              (ts_write_wf _ _ _ _ _ Hwf Hwfz) Hfar
              (fun fz' et' Hin => Hout fz' et' (or_intror Hin))) as [IHd IHc].
  split; intro Hz; [apply IHd, (proj1 Hstep), Hz | apply IHc, (proj2 Hstep), Hz].
Qed.

Lemma ts_bind_evaled_args_preserve_data : forall tc evaled st b p,
  wf_single st ->
  Forall (fun a => wf_tzone (fst a)) evaled ->
  gamma_tzone (ts_data st) b p ->
  (forall fz' et', In (fz', et') evaled -> gamma_tzone fz' b p -> et_data et' = true) ->
  gamma_tzone (ts_data (ts_bind_evaled_args tc evaled st)) b p.
Proof.
  intros tc evaled.
  induction evaled as [| [fz0 et0] r IH]; intros st b p Hwf Hfa Hz Hkeep; simpl; [exact Hz |].
  inversion Hfa as [| ? ? Hwfz0 Hfar]; subst. simpl in Hwfz0.
  apply IH; [apply ts_write_wf; assumption | exact Hfar | |].
  - destruct Hwf as (Hd & _ & _).
    unfold ts_write, ts_update_zone; simpl.
    destruct (tzone_memb fz0 b p) eqn:Em.
    + apply tzone_memb_spec in Em.
      rewrite (Hkeep fz0 et0 (or_introl eq_refl) Em).
      apply tz_join_sound; [exact Hd | exact Hwfz0 | right; exact Em].
    + assert (Hnot : ~ gamma_tzone fz0 b p) by (intro H; apply tzone_memb_spec in H; congruence).
      destruct (et_data et0);
        [apply tz_join_sound; [exact Hd | exact Hwfz0 | left; exact Hz]
        | apply tz_diff_sound; [exact Hd | exact Hwfz0 | exact Hz | exact Hnot]].
  - intros fz' et' Hin'. exact (Hkeep fz' et' (or_intror Hin')).
Qed.

Lemma ts_bind_evaled_args_preserve_ctrl : forall tc evaled st b p,
  wf_single st ->
  Forall (fun a => wf_tzone (fst a)) evaled ->
  gamma_tzone (ts_control st) b p ->
  (forall fz' et', In (fz', et') evaled -> gamma_tzone fz' b p -> (tc || et_ctrl et') = true) ->
  gamma_tzone (ts_control (ts_bind_evaled_args tc evaled st)) b p.
Proof.
  intros tc evaled.
  induction evaled as [| [fz0 et0] r IH]; intros st b p Hwf Hfa Hz Hkeep; simpl; [exact Hz |].
  inversion Hfa as [| ? ? Hwfz0 Hfar]; subst. simpl in Hwfz0.
  apply IH; [apply ts_write_wf; assumption | exact Hfar | |].
  - destruct Hwf as (_ & Hc & _).
    unfold ts_write, ts_update_zone; simpl.
    destruct (tzone_memb fz0 b p) eqn:Em.
    + apply tzone_memb_spec in Em.
      rewrite (Hkeep fz0 et0 (or_introl eq_refl) Em).
      apply tz_join_sound; [exact Hc | exact Hwfz0 | right; exact Em].
    + assert (Hnot : ~ gamma_tzone fz0 b p) by (intro H; apply tzone_memb_spec in H; congruence).
      destruct (tc || et_ctrl et0);
        [apply tz_join_sound; [exact Hc | exact Hwfz0 | left; exact Hz]
        | apply tz_diff_sound; [exact Hc | exact Hwfz0 | exact Hz | exact Hnot]].
  - intros fz' et' Hin'. exact (Hkeep fz' et' (or_intror Hin')).
Qed.

Lemma ts_bind_evaled_args_written : forall tc evaled st fz et b p,
  wf_single st ->
  Forall (fun a => wf_tzone (fst a)) evaled ->
  In (fz, et) evaled ->
  gamma_tzone fz b p ->
  (forall fz' et', In (fz', et') evaled -> gamma_tzone fz' b p -> et' = et) ->
  (et_data et = true -> gamma_tzone (ts_data (ts_bind_evaled_args tc evaled st)) b p) /\
  ((tc || et_ctrl et) = true -> gamma_tzone (ts_control (ts_bind_evaled_args tc evaled st)) b p).
Proof.
  intros tc evaled.
  induction evaled as [| [fz0 et0] r IH]; intros st fz et b p Hwf Hfa Hin Hgfz Huniq;
    simpl in *; [contradiction |].
  inversion Hfa as [| ? ? Hwfz0 Hfar]; subst. simpl in Hwfz0.
  destruct Hin as [Heq | Hin].
  - inversion Heq; subst fz0 et0.
    split; intro Hflag.
    + apply ts_bind_evaled_args_preserve_data; [apply ts_write_wf; assumption | exact Hfar | |].
      * destruct Hwf as (Hd & _ & _). unfold ts_write, ts_update_zone; simpl.
        rewrite Hflag. apply tz_join_sound; [exact Hd | exact Hwfz0 | right; exact Hgfz].
      * intros fz' et' Hin' Hg'. rewrite (Huniq fz' et' (or_intror Hin') Hg'). exact Hflag.
    + apply ts_bind_evaled_args_preserve_ctrl; [apply ts_write_wf; assumption | exact Hfar | |].
      * destruct Hwf as (_ & Hc & _). unfold ts_write, ts_update_zone; simpl.
        rewrite Hflag. apply tz_join_sound; [exact Hc | exact Hwfz0 | right; exact Hgfz].
      * intros fz' et' Hin' Hg'. rewrite (Huniq fz' et' (or_intror Hin') Hg'). exact Hflag.
  - apply (IH (ts_write (et_data et0) (tc || et_ctrl et0) true fz0 st) fz et b p
             (ts_write_wf _ _ _ _ _ Hwf Hwfz0) Hfar Hin Hgfz).
    intros fz' et' Hin' Hg'. exact (Huniq fz' et' (or_intror Hin') Hg').
Qed.

(** Verified recursive [start_call] (fixes GH #33 address-taken and argument
    variants, plus GH #44 indirect callee):
    1. Filter active assumes at [call_stmt] on the caller state [st];
    2. Evaluate [callee_zone] and ALL actual argument dependencies simultaneously
       on the pre-rename caller state [st1];
    3. Rename caller bases via [z_rename_bases subst] (pairs [(orig, copy)]);
    4. Bind the pre-evaluated argument taints onto the formal zones. *)
Definition ts_start_recursive_call (postdom : stmt_id -> stmt_id -> bool)
  (call_stmt : stmt_id) (callee_zone : tzone)
  (subst : list (base_id * base_id)) (args : list (tzone * deps))
  (st : single_taint_state) : single_taint_state :=
  let st1 := ts_filter_assumes postdom call_stmt st in
  let tc := ts_is_in_tainted_scope st1 || ts_intersects st1 callee_zone in
  let evaled := map (fun arg => (fst arg, ts_eval_deps st1 (snd arg))) args in
  let st2 :=
    mk_single_taint
      (z_rename_bases subst (ts_data st1))
      (z_rename_bases subst (ts_control st1))
      ss_empty
      tc in
  ts_bind_evaled_args tc evaled st2.

Theorem ts_start_recursive_call_wf : forall postdom call_stmt callee_zone subst args st,
  wf_single st ->
  Forall (fun a => wf_tzone (fst a)) args ->
  wf_single (ts_start_recursive_call postdom call_stmt callee_zone subst args st).
Proof.
  intros postdom call_stmt callee_zone subst args st Hwf Hargs.
  unfold ts_start_recursive_call.
  set (st1 := ts_filter_assumes postdom call_stmt st).
  destruct (ts_filter_assumes_wf postdom call_stmt st Hwf) as (Hd & Hc & _).
  apply ts_bind_evaled_args_wf.
  - split; [apply z_rename_bases_wf; exact Hd |].
    split; [apply z_rename_bases_wf; exact Hc | apply ss_empty_wf].
  - rewrite Forall_map. exact Hargs.
Qed.

Theorem ts_start_recursive_call_sound :
  forall Val env postdom call_stmt callee_zone subst args st
    (m1 m2 m1_ren m2_ren m1' m2' : base_id -> Z -> Val) cd cd',
    wf_single st ->
    wf_tzone callee_zone ->
    Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
    Forall (fun a => wf_tzone (fst a) /\ wf_deps (snd a)) args ->
    gamma_single_rel env st m1 m2 cd ->
    (forall src dst p, In (src, dst) subst -> in_range env dst p ->
       in_range env src p /\ m1_ren dst p = m1 src p /\ m2_ren dst p = m2 src p) ->
    (forall b p, 0 <= b -> in_range env b p ->
       In b (map fst subst) -> ~ In b (map snd subst) -> m1_ren b p = m2_ren b p) ->
    (forall b p, 0 <= b -> in_range env b p ->
       ~ In b (map fst subst) -> ~ In b (map snd subst) ->
       m1_ren b p = m1 b p /\ m2_ren b p = m2 b p) ->
    (cd' = true ->
       ts_tainted_call st = true \/
       (exists s, ss_mem s (ts_assumes st) = true /\ postdom call_stmt s = false) \/
       (exists b p, 0 <= b /\ in_range env b p /\ gamma_tzone callee_zone b p /\ m1 b p <> m2 b p)) ->
    (forall b p, 0 <= b -> in_range env b p ->
       ((forall fz d, In (fz, d) args -> ~ gamma_tzone fz b p) /\
        m1' b p = m1_ren b p /\ m2' b p = m2_ren b p) \/
       (exists fz d,
          In (fz, d) args /\
          gamma_tzone fz b p /\
          (forall fz' d', In (fz', d') args -> gamma_tzone fz' b p -> d' = d) /\
          (cd' = false ->
           (forall b' p', 0 <= b' -> in_range env b' p' ->
              (gamma_tzone (deps_data d) b' p' \/ gamma_tzone (deps_indirect d) b' p') ->
              m1 b' p' = m2 b' p') ->
           m1' b p = m2' b p))) ->
    gamma_single_rel env (ts_start_recursive_call postdom call_stmt callee_zone subst args st)
      m1' m2' cd'.
Proof.
  intros Val env postdom call_stmt callee_zone subst args st
    m1 m2 m1_ren m2_ren m1' m2' cd cd'
    Hwf Hwcz Hsub Hargs Hg Hrmap Hrsrc Hroth Hcd' Hsem.
  unfold ts_start_recursive_call.
  set (st1 := ts_filter_assumes postdom call_stmt st).
  set (tc := ts_is_in_tainted_scope st1 || ts_intersects st1 callee_zone).
  set (evaled := map (fun arg => (fst arg, ts_eval_deps st1 (snd arg))) args).
  set (st2 := mk_single_taint (z_rename_bases subst (ts_data st1))
                (z_rename_bases subst (ts_control st1)) ss_empty tc).
  assert (Hwf1 : wf_single st1) by (apply ts_filter_assumes_wf; exact Hwf).
  assert (Hwf2 : wf_single st2).
  { destruct Hwf1 as (Hd & Hc & _).
    split; [apply z_rename_bases_wf; exact Hd |].
    split; [apply z_rename_bases_wf; exact Hc | apply ss_empty_wf]. }
  assert (Hfa_ev : Forall (fun a => wf_tzone (fst a)) evaled).
  { unfold evaled. rewrite Forall_map.
    eapply Forall_impl; [| exact Hargs]. intros [fz d] [Hfz _]. exact Hfz. }
  assert (Htc_cd' : cd' = true -> tc = true).
  { intro Hc'. unfold tc.
    destruct (Hcd' Hc') as [Htc0 | [Hact | (b0 & p0 & Hb0 & Hr0 & Hcz0 & Hneq0)]].
    - apply orb_true_iff. left.
      exact (ts_filter_assumes_active postdom call_stmt st Hwf (or_introl Htc0)).
    - apply orb_true_iff. left.
      exact (ts_filter_assumes_active postdom call_stmt st Hwf (or_intror Hact)).
    - apply orb_true_iff. right.
      destruct (ts_intersects st1 callee_zone) eqn:Ei; [reflexivity |].
      exfalso. apply Hneq0. destruct Hg as [Hmem _]. apply Hmem; try assumption; intro Hz.
      + pose proof (ts_intersects_sound st1 callee_zone b0 p0 Hwf1 Hwcz (or_introl Hz) Hcz0). congruence.
      + pose proof (ts_intersects_sound st1 callee_zone b0 p0 Hwf1 Hwcz (or_intror Hz) Hcz0). congruence. }
  assert (Hg1 : gamma_single_rel env st1 m1 m2 false).
  { destruct Hg as [Hmem _]. split; [exact Hmem | discriminate]. }
  assert (Hg_ren : gamma_single_rel env (ts_rename_bases subst st1) m1_ren m2_ren false)
    by (eapply ts_rename_bases_sound; eassumption).
  split.
  - intros b p Hb Hr Hnd Hnc.
    destruct (Hsem b p Hb Hr) as [(Hout & E1 & E2) | (fz & d & Hin & Hgfz & Huniq & Hcl)].
    + rewrite E1, E2.
      assert (Hout_ev : forall fz' et', In (fz', et') evaled -> ~ gamma_tzone fz' b p).
      { intros fz' et' Hin_ev. unfold evaled in Hin_ev.
        apply in_map_iff in Hin_ev as [[fz0 d0] [Heq Hin0]]. simpl in Heq.
        inversion Heq; subst fz0. exact (Hout fz' d0 Hin0). }
      destruct (ts_bind_evaled_args_outside tc evaled st2 b p Hwf2 Hfa_ev Hout_ev) as [Hod Hoc].
      destruct Hg_ren as [Hmr _]. apply Hmr; try assumption.
      * intro Hz. apply Hnd. apply Hod. exact Hz.
      * intro Hz. apply Hnc. apply Hoc. exact Hz.
    + assert (Hin_ev : In (fz, ts_eval_deps st1 d) evaled).
      { unfold evaled. apply in_map_iff. exists (fz, d). split; [reflexivity | exact Hin]. }
      assert (Huniq_ev : forall fz' et', In (fz', et') evaled -> gamma_tzone fz' b p ->
                           et' = ts_eval_deps st1 d).
      { intros fz' et' Hin' Hg'. unfold evaled in Hin'.
        apply in_map_iff in Hin' as [[fz0 d0] [Heq Hin0]]. simpl in Heq.
        inversion Heq; subst fz0 et'.
        rewrite (Huniq fz' d0 Hin0 Hg'). reflexivity. }
      destruct (ts_bind_evaled_args_written tc evaled st2 fz (ts_eval_deps st1 d) b p
                  Hwf2 Hfa_ev Hin_ev Hgfz Huniq_ev) as [Hwd Hwc].
      assert (Hed : et_data (ts_eval_deps st1 d) = false).
      { destruct (et_data (ts_eval_deps st1 d)) eqn:E; [exfalso; apply Hnd, Hwd; reflexivity | reflexivity]. }
      assert (Htc_ec : (tc || et_ctrl (ts_eval_deps st1 d)) = false).
      { destruct (tc || et_ctrl (ts_eval_deps st1 d)) eqn:E; [exfalso; apply Hnc, Hwc; reflexivity | reflexivity]. }
      apply orb_false_iff in Htc_ec as [Htc_f Hec].
      assert (Hwd_d : wf_deps d).
      { rewrite Forall_forall in Hargs. exact (proj2 (Hargs (fz, d) Hin)). }
      apply Hcl.
      * destruct cd'; [pose proof (Htc_cd' eq_refl); congruence | reflexivity].
      * intros b' p' Hb' Hr' Hdep.
        exact (ts_eval_deps_sound Val env st1 d m1 m2 false Hwf1 Hwd_d Hg1 Hed Hec b' p' Hb' Hr' Hdep).
  - intro Hc'. unfold ts_is_in_tainted_scope.
    rewrite ts_bind_evaled_args_tainted_call. simpl.
    rewrite (Htc_cd' Hc'). reflexivity.
Qed.

(** Verified recursive [finalize_call] (fixes GH #33 withdrawal and
    address-taken variants):
    1. Rename copies back to caller originals in [post] via [ts_rename_bases];
    2. Restore caller's non-address-taken [withdrawal] variables from [pre]
       via [ts_reuse_memexec] + [ts_filter_memexec];
    3. Restore caller's [ts_assumes] and [ts_tainted_call] via [ts_finalize_call]. *)
Definition ts_finalize_recursive_call (subst : list (base_id * base_id))
  (withdrawal : list base_id) (pre post : single_taint_state) : single_taint_state :=
  let post1 := ts_rename_bases subst post in
  let post2 := ts_reuse_memexec withdrawal post1 (ts_filter_memexec withdrawal pre) in
  ts_finalize_call pre post2.

Theorem ts_finalize_recursive_call_wf : forall subst withdrawal pre post,
  wf_single pre -> wf_single post ->
  wf_single (ts_finalize_recursive_call subst withdrawal pre post).
Proof.
  intros subst withdrawal pre post Hpre Hpost.
  unfold ts_finalize_recursive_call.
  apply ts_finalize_call_wf; [exact Hpre |].
  apply ts_reuse_memexec_wf;
    [apply ts_rename_bases_wf; exact Hpost
    | apply ts_filter_memexec_wf; exact Hpre].
Qed.

Theorem ts_finalize_recursive_call_sound :
  forall Val env subst withdrawal pre post
    (m1_pre m2_pre m1_post m2_post m1_final m2_final : base_id -> Z -> Val) cd_pre cd_final,
    wf_single pre -> wf_single post ->
    Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
    gamma_single_rel env pre m1_pre m2_pre cd_pre ->
    gamma_single_rel env post m1_post m2_post false ->
    (cd_final = true -> ts_is_in_tainted_scope pre = true) ->
    (forall w p, 0 <= w -> in_range env w p -> In w withdrawal ->
       m1_final w p = m1_pre w p /\ m2_final w p = m2_pre w p) ->
    (forall c o p, In (c, o) subst -> ~ In o withdrawal -> in_range env o p ->
       in_range env c p /\ m1_final o p = m1_post c p /\ m2_final o p = m2_post c p) ->
    (forall b p, 0 <= b -> in_range env b p ->
       In b (map fst subst) -> ~ In b (map snd subst) -> ~ In b withdrawal ->
       m1_final b p = m2_final b p) ->
    (forall b p, 0 <= b -> in_range env b p ->
       ~ In b (map fst subst) -> ~ In b (map snd subst) -> ~ In b withdrawal ->
       m1_final b p = m1_post b p /\ m2_final b p = m2_post b p) ->
    gamma_single_rel env (ts_finalize_recursive_call subst withdrawal pre post)
      m1_final m2_final cd_final.
Proof.
  intros Val env subst withdrawal pre post
    m1_pre m2_pre m1_post m2_post m1_final m2_final cd_pre cd_final
    Hpre Hpost Hsub [Hmem_pre _] [Hmem_post _] Hcd Hw Hmap Hdead Hoth.
  unfold ts_finalize_recursive_call.
  apply ts_finalize_call_sound; [| exact Hcd].
  split; [| discriminate].
  set (post1 := ts_rename_bases subst post).
  assert (Hwf1 : wf_single post1) by (apply ts_rename_bases_wf; exact Hpost).
  destruct Hpre as (Hpd & Hpc & _), Hpost as (Hqd & Hqc & _).
  destruct Hwf1 as (H1d & H1c & _).
  assert (Hkd : wf_tzone (tz_filter_base (fun b => negb (base_in_list withdrawal b)) (ts_data post1)))
    by (apply tz_filter_base_wf; exact H1d).
  assert (Hkc : wf_tzone (tz_filter_base (fun b => negb (base_in_list withdrawal b)) (ts_control post1)))
    by (apply tz_filter_base_wf; exact H1c).
  assert (Hfd : wf_tzone (tz_filter_base (fun b => base_in_list withdrawal b) (ts_data pre)))
    by (apply tz_filter_base_wf; exact Hpd).
  assert (Hfc : wf_tzone (tz_filter_base (fun b => base_in_list withdrawal b) (ts_control pre)))
    by (apply tz_filter_base_wf; exact Hpc).
  intros b p Hb Hr Hnd Hnc.
  destruct (base_in_list withdrawal b) eqn:Ew.
  - assert (Hinw : In b withdrawal) by (apply existsb_eqb_iff; exact Ew).
    destruct (Hw b p Hb Hr Hinw) as [E1 E2]. rewrite E1, E2.
    apply Hmem_pre; try assumption; intro Hz.
    + apply Hnd. simpl. apply tz_join_sound; [exact Hkd | exact Hfd | right].
      apply tz_filter_base_sound; [exact Hpd | exact Ew | exact Hz].
    + apply Hnc. simpl. apply tz_join_sound; [exact Hkc | exact Hfc | right].
      apply tz_filter_base_sound; [exact Hpc | exact Ew | exact Hz].
  - assert (Hnw : ~ In b withdrawal) by (apply existsb_eqb_false; exact Ew).
    assert (Hnd1 : ~ gamma_tzone (ts_data post1) b p).
    { intro Hz. apply Hnd. simpl. apply tz_join_sound; [exact Hkd | exact Hfd | left].
      apply tz_filter_base_sound; [exact H1d | rewrite Ew; reflexivity | exact Hz]. }
    assert (Hnc1 : ~ gamma_tzone (ts_control post1) b p).
    { intro Hz. apply Hnc. simpl. apply tz_join_sound; [exact Hkc | exact Hfc | left].
      apply tz_filter_base_sound; [exact H1c | rewrite Ew; reflexivity | exact Hz]. }
    destruct (existsb (Z.eqb b) (map snd subst)) eqn:Esnd.
    + apply existsb_eqb_iff in Esnd.
      apply in_map_iff in Esnd as [[c o] [Heq Hin]]. simpl in Heq. subst o.
      rewrite Forall_forall in Hsub. destruct (Hsub (c, b) Hin) as [Hc0 Hb0].
      destruct (Hmap c b p Hin Hnw Hr) as (Hr_c & E1 & E2).
      rewrite E1, E2. apply Hmem_post; try assumption; intro Hz.
      * apply Hnd1. simpl. exact (z_rename_bases_mapped subst (ts_data post) c b p Hqd Hin Hb0 Hz).
      * apply Hnc1. simpl. exact (z_rename_bases_mapped subst (ts_control post) c b p Hqc Hin Hb0 Hz).
    + apply existsb_eqb_false in Esnd.
      destruct (existsb (Z.eqb b) (map fst subst)) eqn:Efst.
      * apply existsb_eqb_iff in Efst. exact (Hdead b p Hb Hr Efst Esnd Hnw).
      * apply existsb_eqb_false in Efst.
        destruct (Hoth b p Hb Hr Efst Esnd Hnw) as [E1 E2]. rewrite E1, E2.
        apply Hmem_post; try assumption; intro Hz.
        -- apply Hnd1. simpl. exact (z_rename_bases_kept subst (ts_data post) b p Hqd Efst Esnd Hz).
        -- apply Hnc1. simpl. exact (z_rename_bases_kept subst (ts_control post) b p Hqc Efst Esnd Hz).
Qed.

(** Generic Patricia merge helper with optional drops on all three branches. *)
Definition mt_merge_opt_hc {V : Type} (intern : ptree V -> ptree V)
  (fb : Z -> V -> V -> option V) (fl fr : Z -> V -> option V)
  (m1 m2 : ptree V) : ptree V :=
  pt_generic_merge_hc intern (fun _ _ => None)
    (pt_filter_map_hc intern fl) (pt_filter_map_hc intern fr) fb m1 m2.

Definition mt_merge_opt {V : Type}
  (fb : Z -> V -> V -> option V) (fl fr : Z -> V -> option V)
  (m1 m2 : ptree V) : ptree V :=
  mt_merge_opt_hc (fun x => x) fb fl fr m1 m2.

Lemma mt_merge_opt_hc_spec : forall {V : Type} (intern : ptree V -> ptree V)
  (fb : Z -> V -> V -> option V) (fl fr : Z -> V -> option V) (m1 m2 : ptree V),
  (forall x, intern x = x) -> wf_ptree m1 -> wf_ptree m2 ->
  wf_ptree (mt_merge_opt_hc intern fb fl fr m1 m2) /\
  forall k,
    pt_find k (mt_merge_opt_hc intern fb fl fr m1 m2) =
    match pt_find k m1, pt_find k m2 with
    | Some v1, Some v2 => fb k v1 v2
    | Some v1, None => fl k v1
    | None, Some v2 => fr k v2
    | None, None => None
    end.
Proof.
  intros V intern fb fl fr m1 m2 Hi H1 H2. unfold mt_merge_opt_hc.
  assert (Hres :
    wf_ptree (pt_generic_merge_hc intern (fun _ _ => None)
                (pt_filter_map_hc intern fl) (pt_filter_map_hc intern fr) fb m1 m2) /\
    forall k,
      pt_find k (pt_generic_merge_hc intern (fun _ _ => None)
                   (pt_filter_map_hc intern fl) (pt_filter_map_hc intern fr) fb m1 m2) =
      merge_spec fl fr fb k (pt_find k m1) (pt_find k m2)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
    - intros t Ht. exact (pt_filter_map_hc_wf_and_find intern fl t Hi Ht).
    - intros t Ht. exact (pt_filter_map_hc_wf_and_find intern fr t Hi Ht). }
  destruct Hres as [Hwf Hfind]. split; [exact Hwf |].
  intro k. rewrite Hfind. unfold merge_spec.
  destruct (pt_find k m1), (pt_find k m2); reflexivity.
Qed.

(** Multi-taint recursive [start_call] and [finalize_call]. *)
Definition mt_start_recursive_call (postdom : stmt_id -> stmt_id -> bool)
  (call_stmt : stmt_id) (callee_zone : tzone)
  (subst : list (base_id * base_id)) (args : list (tzone * deps))
  (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m =>
      MTMap (pt_map (fun ts => ts_start_recursive_call postdom call_stmt callee_zone subst args ts) m)
  end.

Definition mt_finalize_recursive_call (subst : list (base_id * base_id))
  (withdrawal : list base_id) (pre post : multi_taint_state) : multi_taint_state :=
  match pre, post with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m_pre, MTMap m_post =>
      MTMap (mt_merge_opt
               (fun _ s1 s2 =>
                  let s := ts_finalize_recursive_call subst withdrawal s1 s2 in
                  if ts_is_empty s then None else Some s)
               (fun _ s1 =>
                  let s := ts_finalize_recursive_call subst withdrawal s1 ts_empty in
                  if ts_is_empty s then None else Some s)
               (fun _ s2 =>
                  let s := ts_finalize_recursive_call subst withdrawal ts_empty s2 in
                  if ts_is_empty s then None else Some s)
               m_pre m_post)
  end.

Theorem mt_start_recursive_call_wf : forall postdom call_stmt callee_zone subst args st,
  wf_multi st ->
  Forall (fun a => wf_tzone (fst a)) args ->
  wf_multi (mt_start_recursive_call postdom call_stmt callee_zone subst args st).
Proof.
  intros postdom call_stmt callee_zone subst args [| m] Hwf Hargs; simpl; [exact I |].
  destruct Hwf as [Hm Hf].
  split; [apply wf_pt_map; exact Hm |].
  intros ns ts H. rewrite pt_find_map in H by exact Hm.
  destruct (pt_find ns m) as [s |] eqn:E; simpl in H; [| discriminate].
  inversion H; subst ts. destruct (Hf _ _ E) as [Hns Hws].
  split; [exact Hns | apply ts_start_recursive_call_wf; assumption].
Qed.

Theorem mt_finalize_recursive_call_wf : forall subst withdrawal pre post,
  wf_multi pre -> wf_multi post ->
  wf_multi (mt_finalize_recursive_call subst withdrawal pre post).
Proof.
  intros subst withdrawal [| m1] [| m2] H1 H2; simpl; try exact I.
  destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
  destruct (mt_merge_opt_hc_spec (fun x => x)
              (fun _ s1 s2 => let s := ts_finalize_recursive_call subst withdrawal s1 s2 in if ts_is_empty s then None else Some s)
              (fun _ s1 => let s := ts_finalize_recursive_call subst withdrawal s1 ts_empty in if ts_is_empty s then None else Some s)
              (fun _ s2 => let s := ts_finalize_recursive_call subst withdrawal ts_empty s2 in if ts_is_empty s then None else Some s)
              m1 m2 (fun _ => eq_refl) Hm1 Hm2) as [Hwf Hfind].
  split; [exact Hwf |].
  intros ns ts H. unfold mt_merge_opt in H. rewrite Hfind in H. cbv zeta in H.
  destruct (pt_find ns m1) as [s1 |] eqn:E1, (pt_find ns m2) as [s2 |] eqn:E2; try discriminate.
  - destruct (ts_is_empty (ts_finalize_recursive_call subst withdrawal s1 s2)); [discriminate |].
    inversion H; subst ts. destruct (Hf1 _ _ E1), (Hf2 _ _ E2).
    split; [assumption | apply ts_finalize_recursive_call_wf; assumption].
  - destruct (ts_is_empty (ts_finalize_recursive_call subst withdrawal s1 ts_empty)); [discriminate |].
    inversion H; subst ts. destruct (Hf1 _ _ E1).
    split; [assumption | apply ts_finalize_recursive_call_wf; [assumption | apply ts_empty_wf]].
  - destruct (ts_is_empty (ts_finalize_recursive_call subst withdrawal ts_empty s2)); [discriminate |].
    inversion H; subst ts. destruct (Hf2 _ _ E2).
    split; [assumption | apply ts_finalize_recursive_call_wf; [apply ts_empty_wf | assumption]].
Qed.

Lemma ts_is_empty_spec_eq : forall s,
  wf_single s ->
  ts_is_empty s = true ->
  (forall b p, ~ gamma_tzone (ts_data s) b p) /\
  (forall b p, ~ gamma_tzone (ts_control s) b p) /\
  ts_is_in_tainted_scope s = false.
Proof.
  intros [d c a tc] (Hd & Hc & Ha) He. unfold ts_is_empty in He; simpl in He.
  repeat (apply andb_true_iff in He as [He ?]).
  apply negb_true_iff in H. subst tc.
  split; [intros b p Hg; exact (tz_is_bottom_sound d He b p Hg) |].
  split; [intros b p Hg; exact (tz_is_bottom_sound c H1 b p Hg) |].
  unfold ts_is_in_tainted_scope; simpl. rewrite H0. reflexivity.
Qed.

Lemma gamma_single_rel_empty_of_is_empty : forall Val env s (m1 m2 : base_id -> Z -> Val) cd,
  wf_single s ->
  ts_is_empty s = true ->
  gamma_single_rel env s m1 m2 cd ->
  gamma_single_rel env ts_empty m1 m2 cd.
Proof.
  intros Val env s m1 m2 cd Hwf He [Hmem Hcd].
  destruct (ts_is_empty_spec_eq s Hwf He) as (Hd & Hc & Hsc).
  split.
  - intros b p Hb Hr _ _. apply Hmem; [exact Hb | exact Hr | apply Hd | apply Hc].
  - intro Hc'. pose proof (Hcd Hc'). congruence.
Qed.

Lemma z_rename_bases_bottom : forall subst,
  z_rename_bases subst tz_bottom = tz_bottom.
Proof.
  intro subst. unfold z_rename_bases; simpl.
  induction subst as [| [s d] r IH]; simpl; [reflexivity |].
  destruct (0 <=? d); exact IH.
Qed.

Lemma ts_start_recursive_call_empty : forall postdom call_stmt callee_zone subst args,
  ts_start_recursive_call postdom call_stmt callee_zone subst args ts_empty = ts_empty.
Proof.
  intros postdom call_stmt callee_zone subst args.
  unfold ts_start_recursive_call, ts_bind_evaled_args.
  assert (Hfilt : ts_filter_assumes postdom call_stmt ts_empty = ts_empty) by reflexivity.
  rewrite Hfilt.
  assert (Htc : (ts_is_in_tainted_scope ts_empty || ts_intersects ts_empty callee_zone) = false).
  { unfold ts_is_in_tainted_scope, ts_intersects; simpl.
    destruct callee_zone as [[| l] o | [| ? ? | ? ? ? ?]]; simpl; reflexivity. }
  rewrite Htc.
  change (ts_data ts_empty) with tz_bottom.
  change (ts_control ts_empty) with tz_bottom.
  rewrite z_rename_bases_bottom.
  change (mk_single_taint tz_bottom tz_bottom ss_empty false) with ts_empty.
  induction args as [| [fz d] r IH]; [reflexivity |].
  change (fold_left
            (fun (s : single_taint_state) (item : tzone * eval_taint) =>
               let (fz0, et) := item in ts_write (et_data et) (false || et_ctrl et) true fz0 s)
            (map (fun arg : tzone * deps => (fst arg, ts_eval_deps ts_empty (snd arg))) ((fz, d) :: r))
            ts_empty)
    with (fold_left
            (fun (s : single_taint_state) (item : tzone * eval_taint) =>
               let (fz0, et) := item in ts_write (et_data et) (false || et_ctrl et) true fz0 s)
            (map (fun arg : tzone * deps => (fst arg, ts_eval_deps ts_empty (snd arg))) r)
            (ts_write (et_data (ts_eval_deps ts_empty d)) (false || et_ctrl (ts_eval_deps ts_empty d)) true fz ts_empty)).
  assert (Hev : ts_eval_deps ts_empty d = mk_eval_taint false false).
  { unfold ts_eval_deps, ts_intersects; simpl.
    destruct (deps_data d) as [[| l1] o1 | [| ? ? | ? ? ? ?]],
             (deps_indirect d) as [[| l2] o2 | [| ? ? | ? ? ? ?]];
      reflexivity. }
  rewrite Hev; simpl.
  assert (Hw : ts_write false false true fz ts_empty = ts_empty).
  { unfold ts_write, ts_update_zone, ts_empty; simpl.
    destruct fz as [[| l] o | [| ? ? | ? ? ? ?]]; simpl; reflexivity. }
  rewrite Hw. exact IH.
Qed.

Theorem mt_start_recursive_call_sound :
  forall Val env ns postdom call_stmt callee_zone subst args st
    (m1 m2 m1_ren m2_ren m1' m2' : base_id -> Z -> Val) cd cd',
    wf_multi st ->
    wf_tzone callee_zone ->
    Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
    Forall (fun a => wf_tzone (fst a) /\ wf_deps (snd a)) args ->
    gamma_multi_rel env ns st m1 m2 cd ->
    (forall src dst p, In (src, dst) subst -> in_range env dst p ->
       in_range env src p /\ m1_ren dst p = m1 src p /\ m2_ren dst p = m2 src p) ->
    (forall b p, 0 <= b -> in_range env b p ->
       In b (map fst subst) -> ~ In b (map snd subst) -> m1_ren b p = m2_ren b p) ->
    (forall b p, 0 <= b -> in_range env b p ->
       ~ In b (map fst subst) -> ~ In b (map snd subst) ->
       m1_ren b p = m1 b p /\ m2_ren b p = m2 b p) ->
    (match st with
     | MTTop => True
     | MTMap m =>
         cd' = true ->
         ts_tainted_call (mt_find_or_empty ns m) = true \/
         (exists s, ss_mem s (ts_assumes (mt_find_or_empty ns m)) = true /\ postdom call_stmt s = false) \/
         (exists b p, 0 <= b /\ in_range env b p /\ gamma_tzone callee_zone b p /\ m1 b p <> m2 b p)
     end) ->
    (forall b p, 0 <= b -> in_range env b p ->
       ((forall fz d, In (fz, d) args -> ~ gamma_tzone fz b p) /\
        m1' b p = m1_ren b p /\ m2' b p = m2_ren b p) \/
       (exists fz d,
          In (fz, d) args /\
          gamma_tzone fz b p /\
          (forall fz' d', In (fz', d') args -> gamma_tzone fz' b p -> d' = d) /\
          (cd' = false ->
           (forall b' p', 0 <= b' -> in_range env b' p' ->
              (gamma_tzone (deps_data d) b' p' \/ gamma_tzone (deps_indirect d) b' p') ->
              m1 b' p' = m2 b' p') ->
           m1' b p = m2' b p))) ->
    gamma_multi_rel env ns (mt_start_recursive_call postdom call_stmt callee_zone subst args st)
      m1' m2' cd'.
Proof.
  intros Val env ns postdom call_stmt callee_zone subst args [| m]
    m1 m2 m1_ren m2_ren m1' m2' cd cd'
    Hwf Hwcz Hsub Hargs Hg Hrmap Hrsrc Hroth Hcd' Hsem; simpl in *; [exact I |].
  unfold mt_find_or_empty in *.
  rewrite pt_find_map by exact (proj1 Hwf).
  destruct (pt_find ns m) as [s |] eqn:E; simpl.
  - eapply ts_start_recursive_call_sound;
      [exact (proj2 (wf_multi_find _ _ _ Hwf E)) | exact Hwcz | exact Hsub | exact Hargs
      | exact Hg | exact Hrmap | exact Hrsrc | exact Hroth | exact Hcd' | exact Hsem].
  - rewrite <- (ts_start_recursive_call_empty postdom call_stmt callee_zone subst args).
    eapply ts_start_recursive_call_sound;
      [apply ts_empty_wf | exact Hwcz | exact Hsub | exact Hargs
      | exact Hg | exact Hrmap | exact Hrsrc | exact Hroth | exact Hcd' | exact Hsem].
Qed.

Theorem mt_finalize_recursive_call_sound :
  forall Val env ns subst withdrawal pre post
    (m1_pre m2_pre m1_post m2_post m1_final m2_final : base_id -> Z -> Val) cd_pre cd_final,
    wf_multi pre -> wf_multi post ->
    Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
    gamma_multi_rel env ns pre m1_pre m2_pre cd_pre ->
    gamma_multi_rel env ns post m1_post m2_post false ->
    (match pre with
     | MTTop => True
     | MTMap m_pre => cd_final = true -> ts_is_in_tainted_scope (mt_find_or_empty ns m_pre) = true
     end) ->
    (forall w p, 0 <= w -> in_range env w p -> In w withdrawal ->
       m1_final w p = m1_pre w p /\ m2_final w p = m2_pre w p) ->
    (forall c o p, In (c, o) subst -> ~ In o withdrawal -> in_range env o p ->
       in_range env c p /\ m1_final o p = m1_post c p /\ m2_final o p = m2_post c p) ->
    (forall b p, 0 <= b -> in_range env b p ->
       In b (map fst subst) -> ~ In b (map snd subst) -> ~ In b withdrawal ->
       m1_final b p = m2_final b p) ->
    (forall b p, 0 <= b -> in_range env b p ->
       ~ In b (map fst subst) -> ~ In b (map snd subst) -> ~ In b withdrawal ->
       m1_final b p = m1_post b p /\ m2_final b p = m2_post b p) ->
    gamma_multi_rel env ns (mt_finalize_recursive_call subst withdrawal pre post)
      m1_final m2_final cd_final.
Proof.
  intros Val env ns subst withdrawal [| m1] [| m2]
    m1_pre m2_pre m1_post m2_post m1_final m2_final cd_pre cd_final
    H1 H2 Hsub Hg1 Hg2 Hcd Hw Hmap Hdead Hoth; simpl in *; try exact I.
  unfold mt_find_or_empty, mt_merge_opt in *.
  destruct (mt_merge_opt_hc_spec (fun x => x)
              (fun _ s1 s2 => let s := ts_finalize_recursive_call subst withdrawal s1 s2 in if ts_is_empty s then None else Some s)
              (fun _ s1 => let s := ts_finalize_recursive_call subst withdrawal s1 ts_empty in if ts_is_empty s then None else Some s)
              (fun _ s2 => let s := ts_finalize_recursive_call subst withdrawal ts_empty s2 in if ts_is_empty s then None else Some s)
              m1 m2 (fun _ => eq_refl) (proj1 H1) (proj1 H2)) as [_ Hfind].
  rewrite Hfind. cbv zeta.
  destruct (pt_find ns m1) as [s1 |] eqn:E1, (pt_find ns m2) as [s2 |] eqn:E2.
  - assert (Hws1 : wf_single s1) by exact (proj2 (wf_multi_find _ _ _ H1 E1)).
    assert (Hws2 : wf_single s2) by exact (proj2 (wf_multi_find _ _ _ H2 E2)).
    pose proof (ts_finalize_recursive_call_sound Val env subst withdrawal s1 s2
                  m1_pre m2_pre m1_post m2_post m1_final m2_final cd_pre cd_final
                  Hws1 Hws2 Hsub Hg1 Hg2 Hcd Hw Hmap Hdead Hoth) as Hr.
    destruct (ts_is_empty (ts_finalize_recursive_call subst withdrawal s1 s2)) eqn:Ee; [| exact Hr].
    exact (gamma_single_rel_empty_of_is_empty Val env _ m1_final m2_final cd_final
             (ts_finalize_recursive_call_wf subst withdrawal s1 s2 Hws1 Hws2) Ee Hr).
  - assert (Hws1 : wf_single s1) by exact (proj2 (wf_multi_find _ _ _ H1 E1)).
    pose proof (ts_finalize_recursive_call_sound Val env subst withdrawal s1 ts_empty
                  m1_pre m2_pre m1_post m2_post m1_final m2_final cd_pre cd_final
                  Hws1 ts_empty_wf Hsub Hg1 Hg2 Hcd Hw Hmap Hdead Hoth) as Hr.
    destruct (ts_is_empty (ts_finalize_recursive_call subst withdrawal s1 ts_empty)) eqn:Ee; [| exact Hr].
    exact (gamma_single_rel_empty_of_is_empty Val env _ m1_final m2_final cd_final
             (ts_finalize_recursive_call_wf subst withdrawal s1 ts_empty Hws1 ts_empty_wf) Ee Hr).
  - assert (Hws2 : wf_single s2) by exact (proj2 (wf_multi_find _ _ _ H2 E2)).
    pose proof (ts_finalize_recursive_call_sound Val env subst withdrawal ts_empty s2
                  m1_pre m2_pre m1_post m2_post m1_final m2_final cd_pre cd_final
                  ts_empty_wf Hws2 Hsub Hg1 Hg2 Hcd Hw Hmap Hdead Hoth) as Hr.
    destruct (ts_is_empty (ts_finalize_recursive_call subst withdrawal ts_empty s2)) eqn:Ee; [| exact Hr].
    exact (gamma_single_rel_empty_of_is_empty Val env _ m1_final m2_final cd_final
             (ts_finalize_recursive_call_wf subst withdrawal ts_empty s2 ts_empty_wf Hws2) Ee Hr).
  - pose proof (ts_finalize_recursive_call_sound Val env subst withdrawal ts_empty ts_empty
                  m1_pre m2_pre m1_post m2_post m1_final m2_final cd_pre cd_final
                  ts_empty_wf ts_empty_wf Hsub Hg1 Hg2 Hcd Hw Hmap Hdead Hoth) as Hr.
    apply (gamma_single_rel_empty_of_is_empty Val env _ m1_final m2_final cd_final
             (ts_finalize_recursive_call_wf subst withdrawal ts_empty ts_empty ts_empty_wf ts_empty_wf));
      [| exact Hr].
    destruct (ts_is_empty (ts_finalize_recursive_call subst withdrawal ts_empty ts_empty)) eqn:Ee;
      [reflexivity |].
    exfalso. revert Ee.
    assert (He : ts_finalize_recursive_call subst withdrawal ts_empty ts_empty = ts_empty).
    { unfold ts_finalize_recursive_call, ts_rename_bases, ts_reuse_memexec,
             ts_filter_memexec, ts_remove_bases, ts_finalize_call, ts_empty; simpl.
      assert (Hren : z_rename_bases subst tz_bottom = tz_bottom).
      { unfold z_rename_bases; simpl.
        clear. induction subst as [| [s d] r IH]; simpl; [reflexivity |].
        destruct (0 <=? d); [| exact IH].
        exact IH. }
      rewrite Hren. reflexivity. }
    rewrite He. simpl. discriminate.
Qed.

(** Multi-taint [assign], [assume], [start_call], [finalize_call]. *)
Definition mt_assign (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (lv : lval_info) (exp_deps : deps) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (pt_map (fun ts => ts_assign postdom cur_stmt lv exp_deps ts) m)
  end.

Definition mt_assume (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (exp_zone : tzone) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (pt_map (fun ts => ts_assume postdom cur_stmt exp_zone ts) m)
  end.

Definition mt_start_call (postdom : stmt_id -> stmt_id -> bool) (call_stmt : stmt_id)
  (callee_zone : tzone) (args : list (tzone * deps))
  (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (pt_map (fun ts => ts_start_call postdom call_stmt callee_zone args ts) m)
  end.

Definition mt_finalize_call (pre post : multi_taint_state) : multi_taint_state :=
  match pre, post with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m_pre, MTMap m_post =>
      MTMap (mt_merge_opt
               (fun _ s1 s2 =>
                  let s := ts_finalize_call s1 s2 in
                  if ts_is_empty s then None else Some s)
               (fun _ s1 =>
                  let s := ts_finalize_call s1 ts_empty in
                  if ts_is_empty s then None else Some s)
               (fun _ s2 =>
                  let s := ts_finalize_call ts_empty s2 in
                  if ts_is_empty s then None else Some s)
               m_pre m_post)
  end.

Definition mt_enter_scope (secure_flow : bool) (private_zones : list tzone)
  (st : multi_taint_state) : multi_taint_state :=
  if negb secure_flow then st
  else
    match private_zones, st with
    | [], _ => st
    | _, MTTop => MTTop
    | _, MTMap m =>
        let priv_z := fold_left tz_join private_zones tz_bottom in
        let cur := mt_find_or_empty ns_private m in
        let cur' := mk_single_taint (tz_join (ts_data cur) priv_z)
                      (ts_control cur) (ts_assumes cur) (ts_tainted_call cur) in
        MTMap (pt_add ns_private cur' m)
    end.

Definition mt_leave_scope (is_recursive : bool) (vars : list base_id)
  (st : multi_taint_state) : multi_taint_state :=
  if is_recursive then st else mt_remove_bases vars st.

Theorem mt_leave_scope_wf : forall is_rec vars st,
  wf_multi st -> wf_multi (mt_leave_scope is_rec vars st).
Proof.
  intros [|] vars [| m] Hwf; simpl; try exact I; try exact Hwf.
  destruct Hwf as [Hm Hf].
  split; [apply wf_pt_map; exact Hm |].
  intros ns ts H. rewrite pt_find_map in H by exact Hm.
  destruct (pt_find ns m) as [s |] eqn:E; simpl in H; [| discriminate].
  inversion H; subst ts. destruct (Hf _ _ E) as [Hns Hws].
  split; [exact Hns | apply ts_remove_bases_wf; exact Hws].
Qed.

Theorem mt_leave_scope_recursive_sound : forall Val env ns vars st
  (m1 m2 : base_id -> Z -> Val) cd,
  gamma_multi_rel env ns st m1 m2 cd ->
  gamma_multi_rel env ns (mt_leave_scope true vars st) m1 m2 cd.
Proof. intros Val env ns vars st m1 m2 cd H. exact H. Qed.

Theorem mt_leave_scope_nonrec_sound : forall Val env ns vars st
  (m1 m2 : base_id -> Z -> Val) cd,
  wf_multi st ->
  gamma_multi_rel env ns st m1 m2 cd ->
  (forall b p, 0 <= b -> in_range env b p -> In b vars -> m1 b p = m2 b p) ->
  gamma_multi_rel env ns (mt_leave_scope false vars st) m1 m2 cd.
Proof.
  intros Val env ns vars [| m] m1 m2 cd Hwf Hg Hdead; simpl in *; [exact I |].
  unfold mt_find_or_empty in *. rewrite pt_find_map by exact (proj1 Hwf).
  destruct (pt_find ns m) as [ts |] eqn:E; simpl.
  - apply ts_remove_bases_sound; [exact (proj2 (wf_multi_find _ _ _ Hwf E)) | exact Hg | exact Hdead].
  - exact Hg.
Qed.

(** ========================================================================= *)
(** Section 4: ACSL taint/untaint annotations and [logic_assign]              *)
(** ========================================================================= *)

Inductive acsl_taint_kind : Type :=
| ATBoth
| ATDirect
| ATIndirect.

Definition ts_acsl_taint (kind : acsl_taint_kind) (over_z : tzone)
  (st : single_taint_state) : single_taint_state :=
  match kind with
  | ATBoth =>
      mk_single_taint (tz_join (ts_data st) over_z) (tz_join (ts_control st) over_z)
        (ts_assumes st) (ts_tainted_call st)
  | ATDirect =>
      mk_single_taint (tz_join (ts_data st) over_z) (ts_control st)
        (ts_assumes st) (ts_tainted_call st)
  | ATIndirect =>
      mk_single_taint (ts_data st) (tz_join (ts_control st) over_z)
        (ts_assumes st) (ts_tainted_call st)
  end.

Definition ts_acsl_untaint (kind : acsl_taint_kind) (under_z : tzone)
  (st : single_taint_state) : single_taint_state :=
  match kind with
  | ATBoth =>
      mk_single_taint (tz_diff (ts_data st) under_z) (tz_diff (ts_control st) under_z)
        (ts_assumes st) (ts_tainted_call st)
  | ATDirect =>
      mk_single_taint (tz_diff (ts_data st) under_z) (ts_control st)
        (ts_assumes st) (ts_tainted_call st)
  | ATIndirect =>
      mk_single_taint (ts_data st) (tz_diff (ts_control st) under_z)
        (ts_assumes st) (ts_tainted_call st)
  end.

(** Verified ACSL taint across namespaces: creates missing namespace entries
    (unlike upstream [reduce_by_taint_predicate] at [taint_domain.ml:1024]
    which only maps over existing keys) and uses [over_z] for soundness. *)
Definition mt_acsl_taint (namespaces : list taint_ns) (kind : acsl_taint_kind)
  (over_z : tzone) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m =>
      MTMap (fold_left
               (fun acc ns =>
                  if 0 <=? ns then
                    pt_add ns (ts_acsl_taint kind over_z (mt_find_or_empty ns acc)) acc
                  else acc)
               namespaces m)
  end.

Definition mt_acsl_untaint (namespaces : list taint_ns) (kind : acsl_taint_kind)
  (under_z : tzone) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m =>
      MTMap (pt_mapi
               (fun ns ts =>
                  if existsb (Z.eqb ns) namespaces then ts_acsl_untaint kind under_z ts
                  else ts) m)
  end.

(** Verified [logic_assign] for ACSL [assigns dst \from deps] (fixes GitHub
    #45 and #46):
    - Data taint propagates from [pre_st.ts_data] through [from_zones] to
      [cur_st.ts_data];
    - Control/indirect taint propagates to [cur_st.ts_control] whenever:
      (a) [cur_st] is in a tainted control scope ([ts_tainted_call] or
          non-empty [ts_assumes]) (#45),
      (b) [lhs_indirect] (e.g. array index or pointer of LHS target) is
          tainted in [pre_st] (#45), OR
      (c) any [from_zones] intersects [pre_st.ts_control] (#46: kept in
          [ts_control], NOT misclassified as [ts_data]). *)
Definition ts_logic_assign (from_zones : list tzone) (lhs_indirect dst_zone : tzone)
  (pre_st cur_st : single_taint_state) : single_taint_state :=
  let data_tainted := existsb (fun z => tz_intersects (ts_data pre_st) z) from_zones in
  let ctrl_tainted :=
    ts_is_in_tainted_scope cur_st
    || ts_intersects pre_st lhs_indirect
    || existsb (fun z => tz_intersects (ts_control pre_st) z) from_zones in
  mk_single_taint
    (if data_tainted then tz_join (ts_data cur_st) dst_zone else ts_data cur_st)
    (if ctrl_tainted then tz_join (ts_control cur_st) dst_zone else ts_control cur_st)
    (ts_assumes cur_st)
    (ts_tainted_call cur_st).

(** Multi-taint [logic_assign]: merges keys from BOTH [cur_st] and [pre_st]
    so a namespace present in [pre_st] is not silently dropped when absent from
    [cur_st]. *)
Definition mt_logic_assign (from_zones : list tzone) (lhs_indirect dst_zone : tzone)
  (pre_st cur_st : multi_taint_state) : multi_taint_state :=
  match pre_st, cur_st with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m_pre, MTMap m_cur =>
      MTMap (mt_merge_opt
               (fun _ s_cur s_pre =>
                  Some (ts_logic_assign from_zones lhs_indirect dst_zone s_pre s_cur))
               (fun _ s_cur =>
                  Some (ts_logic_assign from_zones lhs_indirect dst_zone ts_empty s_cur))
               (fun _ s_pre =>
                  let s := ts_logic_assign from_zones lhs_indirect dst_zone s_pre ts_empty in
                  if ts_is_empty s then None else Some s)
               m_cur m_pre)
  end.

(** Verified auto-taint for buffer-writing libc functions such as [fgets]
    (fixes GitHub #47): taints the full valid buffer extent [0 .. buf_bits - 1]
    (or all valid bits of the target base from [env]) rather than only
    [sizeof_pointed] of a char pointer (8 bits). *)
Definition ts_auto_taint_buf (env : model_env) (buf_base : base_id)
  (st : single_taint_state) : single_taint_state :=
  let buf_zone := tz_of_bases env [buf_base] in
  mk_single_taint
    (tz_join (ts_data st) buf_zone)
    (ts_control st)
    (ts_assumes st)
    (ts_tainted_call st).

Theorem ts_auto_taint_buf_wf : forall env buf_base st,
  wf_single st -> wf_single (ts_auto_taint_buf env buf_base st).
Proof.
  intros env buf_base st (Hd & Hc & Ha).
  split; [apply tz_join_wf; [exact Hd | apply tz_of_bases_wf] | split; assumption].
Qed.

Theorem ts_auto_taint_buf_covers : forall env buf_base st p sz,
  wf_single st -> 0 <= buf_base ->
  size_from_validity (bi_validity (env buf_base)) = Value sz ->
  0 <= p < sz ->
  gamma_tzone (ts_data (ts_auto_taint_buf env buf_base st)) buf_base p.
Proof.
  intros env buf_base st p sz (Hd & _ & _) Hb Hsz Hp. simpl.
  apply tz_join_sound; [exact Hd | apply tz_of_bases_wf | right].
  eapply tz_of_bases_covering; [left; reflexivity | exact Hb | exact Hsz | exact Hp].
Qed.

Theorem ts_acsl_taint_wf : forall kind over_z st,
  wf_single st -> wf_tzone over_z -> wf_single (ts_acsl_taint kind over_z st).
Proof.
  intros [] over_z st (Hd & Hc & Ha) Ho; simpl;
    repeat split; try assumption; apply tz_join_wf; assumption.
Qed.

(** Multi-taint auto-taint wrapper (fixes GH #47 across a list of target
    buffer bases in a given namespace [ns]): taints the full valid extent
    of every base in [buf_bases], falling back to [tz_top] if any base ID
    is negative. *)
Definition mt_auto_taint_buf (env : model_env) (ns : taint_ns)
  (buf_bases : list base_id) (st : multi_taint_state) : multi_taint_state :=
  let z :=
    if existsb (fun b => b <? 0) buf_bases then tz_top
    else tz_of_bases env buf_bases in
  mt_acsl_taint [ns] ATDirect z st.

Theorem mt_auto_taint_buf_wf : forall env ns buf_bases st,
  wf_multi st -> wf_multi (mt_auto_taint_buf env ns buf_bases st).
Proof.
  intros env ns buf_bases [| m] Hwf; simpl; [exact I |].
  unfold mt_auto_taint_buf; simpl.
  set (z := if existsb (fun b => b <? 0) buf_bases then tz_top else tz_of_bases env buf_bases).
  assert (Hwz : wf_tzone z) by (unfold z; destruct (existsb _ _); [apply tz_top_wf | apply tz_of_bases_wf]).
  destruct (Z.leb_spec 0 ns) as [Hns | _]; [| exact Hwf].
  destruct Hwf as [Hm Hf].
  split; [apply wf_pt_add; exact Hm |].
  intros k ts H. rewrite pt_find_add in H by exact Hm.
  destruct (Z.eqb_spec k ns) as [Ek | _].
  - subst k. inversion H; subst ts. split; [exact Hns |].
    destruct (wf_multi_find_or_empty m ns (conj Hm Hf)) as (Hd & Hc & Ha).
    split; [apply tz_join_wf; [exact Hd | exact Hwz] | split; assumption].
  - exact (Hf k ts H).
Qed.

Theorem mt_auto_taint_buf_covers : forall env ns buf_bases m b p sz,
  wf_multi (MTMap m) ->
  0 <= ns ->
  In b buf_bases ->
  0 <= b ->
  size_from_validity (bi_validity (env b)) = Value sz ->
  0 <= p < sz ->
  match mt_auto_taint_buf env ns buf_bases (MTMap m) with
  | MTTop => True
  | MTMap m' => gamma_tzone (ts_data (mt_find_or_empty ns m')) b p
  end.
Proof.
  intros env ns buf_bases m b p sz Hwf Hns Hin Hb Hsz Hp.
  unfold mt_auto_taint_buf; simpl.
  assert (Hleb : (0 <=? ns) = true) by (apply Z.leb_le; exact Hns).
  rewrite Hleb.
  unfold mt_find_or_empty. rewrite pt_find_add by exact (proj1 Hwf).
  rewrite Z.eqb_refl; simpl.
  set (z := if existsb (fun b0 => b0 <? 0) buf_bases then tz_top else tz_of_bases env buf_bases).
  assert (Hwz : wf_tzone z) by (unfold z; destruct (existsb _ _); [apply tz_top_wf | apply tz_of_bases_wf]).
  apply tz_join_sound;
    [exact (proj1 (wf_multi_find_or_empty m ns Hwf)) | exact Hwz | right].
  unfold z. destruct (existsb (fun b0 => b0 <? 0) buf_bases).
  - apply tz_top_full. exact Hb.
  - eapply tz_of_bases_covering; [exact Hin | exact Hb | exact Hsz | exact Hp].
Qed.

Theorem ts_acsl_untaint_wf : forall kind under_z st,
  wf_single st -> wf_tzone under_z -> wf_single (ts_acsl_untaint kind under_z st).
Proof.
  intros [] under_z st (Hd & Hc & Ha) Hu; simpl;
    repeat split; try assumption; apply tz_diff_wf; assumption.
Qed.

Theorem ts_acsl_taint_sound : forall Val env kind over_z st
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  wf_single st -> wf_tzone over_z ->
  gamma_single_rel env st m1 m2 cd ->
  (forall b p, 0 <= b -> in_range env b p ->
     ~ gamma_tzone over_z b p -> m1' b p = m1 b p /\ m2' b p = m2 b p) ->
  gamma_single_rel env (ts_acsl_taint kind over_z st) m1' m2' cd.
Proof.
  intros Val env kind over_z st m1 m2 m1' m2' cd (Hd & Hc & Ha) Ho [Hmem Hcd] Hframe.
  split; [| destruct kind; exact Hcd].
  intros b p Hb Hr Hnd Hnc.
  destruct (tzone_memb over_z b p) eqn:Em.
  - apply tzone_memb_spec in Em. destruct kind; simpl in *.
    + exfalso. apply Hnd. apply tz_join_sound; [exact Hd | exact Ho | right; exact Em].
    + exfalso. apply Hnd. apply tz_join_sound; [exact Hd | exact Ho | right; exact Em].
    + exfalso. apply Hnc. apply tz_join_sound; [exact Hc | exact Ho | right; exact Em].
  - assert (Hnot : ~ gamma_tzone over_z b p) by (intros H; apply tzone_memb_spec in H; congruence).
    destruct (Hframe b p Hb Hr Hnot) as [E1 E2]. rewrite E1, E2.
    apply Hmem; try assumption; intros H; destruct kind; simpl in *.
    + apply Hnd. apply tz_join_sound; [exact Hd | exact Ho | left; exact H].
    + apply Hnd. apply tz_join_sound; [exact Hd | exact Ho | left; exact H].
    + apply Hnd. exact H.
    + apply Hnc. apply tz_join_sound; [exact Hc | exact Ho | left; exact H].
    + apply Hnc. exact H.
    + apply Hnc. apply tz_join_sound; [exact Hc | exact Ho | left; exact H].
Qed.

Theorem ts_logic_assign_wf : forall from_zones lhs_indirect dst_zone pre_st cur_st,
  wf_single cur_st -> wf_tzone dst_zone ->
  wf_single (ts_logic_assign from_zones lhs_indirect dst_zone pre_st cur_st).
Proof.
  intros from_zones lhs_indirect dst_zone pre_st cur_st (Hd & Hc & Ha) Hz.
  unfold ts_logic_assign.
  split; [destruct (existsb _ from_zones); [apply tz_join_wf; assumption | exact Hd] |].
  split; [destruct (_ || _ || _); [apply tz_join_wf; assumption | exact Hc] | exact Ha].
Qed.

Theorem ts_logic_assign_sound : forall Val env from_zones lhs_indirect dst_zone pre_st cur_st
  (m1_pre m2_pre m1 m2 m1' m2' : base_id -> Z -> Val) cd_pre cd,
  wf_single pre_st -> wf_single cur_st ->
  Forall wf_tzone from_zones -> wf_tzone lhs_indirect -> wf_tzone dst_zone ->
  gamma_single_rel env pre_st m1_pre m2_pre cd_pre ->
  gamma_single_rel env cur_st m1 m2 cd ->
  (forall b p, 0 <= b -> in_range env b p ->
     (m1' b p = m1 b p /\ m2' b p = m2 b p) \/
     (gamma_tzone dst_zone b p /\
      (cd = false ->
       (forall b' p', 0 <= b' -> in_range env b' p' ->
          gamma_tzone lhs_indirect b' p' -> m1_pre b' p' = m2_pre b' p') ->
       (forall z b' p', In z from_zones -> 0 <= b' -> in_range env b' p' ->
          gamma_tzone z b' p' -> m1_pre b' p' = m2_pre b' p') ->
       m1' b p = m2' b p))) ->
  gamma_single_rel env (ts_logic_assign from_zones lhs_indirect dst_zone pre_st cur_st) m1' m2' cd.
Proof.
  intros Val env from_zones lhs_indirect dst_zone pre_st cur_st m1_pre m2_pre m1 m2 m1' m2' cd_pre cd
    Hwf_pre (Hd & Hc & Ha) Hwfrom Hwlhs Hdz [Hpre _] [Hcur Hcd] Hsem.
  unfold ts_logic_assign.
  set (dt := existsb (fun z => tz_intersects (ts_data pre_st) z) from_zones).
  set (ct := ts_is_in_tainted_scope cur_st || ts_intersects pre_st lhs_indirect ||
             existsb (fun z => tz_intersects (ts_control pre_st) z) from_zones).
  split; [| exact Hcd].
  intros b p Hb Hr Hnd Hnc.
  destruct (Hsem b p Hb Hr) as [[E1 E2] | [Hin Hcl]].
  - rewrite E1, E2. apply Hcur; try assumption.
    + intros H. apply Hnd. simpl.
      destruct dt; [apply tz_join_sound; [exact Hd | exact Hdz | left; exact H] | exact H].
    + intros H. apply Hnc. simpl.
      destruct ct; [apply tz_join_sound; [exact Hc | exact Hdz | left; exact H] | exact H].
  - destruct dt eqn:Edt.
    + exfalso. apply Hnd. simpl. apply tz_join_sound; [exact Hd | exact Hdz | right; exact Hin].
    + destruct ct eqn:Ect.
      * exfalso. apply Hnc. simpl. apply tz_join_sound; [exact Hc | exact Hdz | right; exact Hin].
      * unfold ct in Ect. apply orb_false_iff in Ect. destruct Ect as [Ect1 Ect_from].
        apply orb_false_iff in Ect1. destruct Ect1 as [Escope Elhs].
        apply Hcl.
        -- destruct cd; [pose proof (Hcd eq_refl); congruence | reflexivity].
        -- intros b' p' Hb' Hr' Hlhs'. apply Hpre; try assumption; intros Ht.
           ++ pose proof (ts_intersects_sound pre_st lhs_indirect b' p' Hwf_pre Hwlhs (or_introl Ht) Hlhs'). congruence.
           ++ pose proof (ts_intersects_sound pre_st lhs_indirect b' p' Hwf_pre Hwlhs (or_intror Ht) Hlhs'). congruence.
        -- intros z b' p' Hzin Hb' Hr' Hz'.
           rewrite Forall_forall in Hwfrom. pose proof (Hwfrom z Hzin) as Hwz.
           destruct Hwf_pre as (Hpd & Hpc & _).
           apply Hpre; try assumption; intros Ht.
           ++ assert (Htr : existsb (fun z0 => tz_intersects (ts_data pre_st) z0) from_zones = true).
              { apply existsb_exists. exists z. split; [exact Hzin |].
                apply tz_intersects_sound; [exact Hpd | exact Hwz | exists b', p'; split; assumption]. }
              unfold dt in Edt. congruence.
           ++ assert (Htr : existsb (fun z0 => tz_intersects (ts_control pre_st) z0) from_zones = true).
              { apply existsb_exists. exists z. split; [exact Hzin |].
                apply tz_intersects_sound; [exact Hpc | exact Hwz | exists b', p'; split; assumption]. }
              congruence.
Qed.

(** ========================================================================= *)
(** Section 5: Faithful upstream models of confirmed Frama-C 34.0~beta bugs   *)
(** ========================================================================= *)

(** #33: [taint_domain.ml:773-775]: [leave_scope] unconditionally removes
    [vars] even on recursive function exit, wiping taint from enclosing
    recursive frames. *)
Definition mt_leave_scope_upstream (vars : list base_id) (st : multi_taint_state)
  : multi_taint_state :=
  mt_remove_bases vars st.

(** #34: [taint_domain.ml:787-796]: [filter] restricts to C [Inout] bases and
    resets [assume_stmts = Stmt.Set.empty], dropping ACSL-tainted bases not in
    [Inout] outputs when MemExec reuses the cached summary. *)
Definition ts_filter_upstream (bases : list base_id) (st : single_taint_state)
  : single_taint_state :=
  let keep b := base_in_list bases b in
  mk_single_taint
    (tz_filter_base keep (ts_data st))
    (tz_filter_base keep (ts_control st))
    ss_empty
    (ts_tainted_call st).

(** #43: [taint_domain.ml:232-235]: [LatticeSingleTaint.is_included] compares
    only [locs_data] and [locs_control], ignoring [assume_stmts] and
    [tainted_call]. *)
Definition ts_is_included_upstream (t1 t2 : single_taint_state) : bool :=
  tz_is_included (ts_data t1) (ts_data t2) &&
  tz_is_included (ts_control t1) (ts_control t2).

(** #44: [taint_domain.ml:476-488]: [TransferSingleTaint.start_call] sets
    [tainted_call = is_in_tainted_scope state], ignoring whether the indirect
    callee function pointer is tainted. *)
Definition ts_start_call_upstream (postdom : stmt_id -> stmt_id -> bool) (call_stmt : stmt_id)
  (args : list (tzone * deps)) (st : single_taint_state) : single_taint_state :=
  ts_start_call postdom call_stmt tz_bottom args st.

(** #45 & #46: [taint_domain.ml:708-731]: [Domain.logic_assign_per_taint]
    checks only [exists_tainted_from pre_state deps] (ignoring
    [is_in_tainted_scope] and LHS indirect dependencies, #45) and writes
    [loc_zone] ONLY to [locs_data] even when the dependency was in
    [locs_control] (misclassifying indirect taint as direct, #46). *)
Definition ts_logic_assign_upstream (from_zones : list tzone) (dst_zone : tzone)
  (pre_st cur_st : single_taint_state) : single_taint_state :=
  if existsb (ts_intersects pre_st) from_zones then
    mk_single_taint (tz_join (ts_data cur_st) dst_zone)
      (ts_control cur_st) (ts_assumes cur_st) (ts_tainted_call cur_st)
  else cur_st.

(** #47: [taint_domain.ml:506-513, 552-589]: under [-eva-taint-auto],
    [arg_to_zone] uses [Bit_utils.sizeof_pointed] on a char pointer (8 bits),
    tainting only byte 0 ([0..7]) of a char buffer. *)
Definition ts_auto_taint_buf_upstream (buf_base : base_id)
  (st : single_taint_state) : single_taint_state :=
  let byte0 := tz_inject buf_base (IItvList [(0, 7)]) in
  mk_single_taint
    (tz_join (ts_data st) byte0)
    (ts_control st)
    (ts_assumes st)
    (ts_tainted_call st).

(** #48: [taint_domain.ml:417-436, 444-459]: under [-eva-slevel >= 2], Eva
    keeps the two traces of a one-sided tainted [if (secret)] partitioned
    across the post-dominator statement, popping [assume_stmts] on each trace
    separately before joining.  On the false trace [p] is untainted so
    [*p = 42] writes [x] as untainted; on the true trace [*p = 42] writes [y],
    leaving [x] untainted in both traces. *)
Definition ts_slevel_postdom_upstream (postdom : stmt_id -> stmt_id -> bool)
  (post_stmt : stmt_id) (lv_f lv_t : lval_info) (exp_deps : deps)
  (st_f st_t : single_taint_state) : single_taint_state :=
  ts_join
    (ts_assign postdom post_stmt lv_f exp_deps st_f)
    (ts_assign postdom post_stmt lv_t exp_deps st_t).

(** Verified fix for #48: merge partitioned taint states at the tainted-branch
    post-dominator BEFORE executing the post-dominator assignment with the
    joined target tzone (weak update when multiple targets are possible). *)
Definition ts_slevel_postdom_fixed (postdom : stmt_id -> stmt_id -> bool)
  (post_stmt : stmt_id) (lv_f lv_t : lval_info) (exp_deps : deps)
  (st_f st_t : single_taint_state) : single_taint_state :=
  let st_merged := ts_join st_f st_t in
  let lv_merged :=
    mk_lval_info
      (tz_join (lv_data lv_f) (lv_data lv_t))
      (tz_join (lv_indirect lv_f) (lv_indirect lv_t))
      false in
  ts_assign postdom post_stmt lv_merged exp_deps st_merged.
