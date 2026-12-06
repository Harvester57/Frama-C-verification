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
  deps_data : zone;
  deps_indirect : zone
}.

Definition wf_deps (d : deps) : Prop :=
  wf_zone (deps_data d) /\ wf_zone (deps_indirect d).

Definition deps_zone (d : deps) : zone :=
  z_join (deps_data d) (deps_indirect d).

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
    (z_intersects (ts_data st) (deps_data d))
    (z_intersects (ts_control st) (deps_data d) || ts_intersects st (deps_indirect d)).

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
     (gamma_zone (deps_data d) b p \/ gamma_zone (deps_indirect d) b p) ->
     m1 b p = m2 b p).
Proof.
  intros Val env st d m1 m2 cd Hwf [Hddw Hdiw] [Hmem _] Hnd Hnc b p Hb Hr [Hdd | Hdi].
  - destruct Hwf as (Hd & Hc & _). apply Hmem; try assumption.
    + intros Hz. assert (Hi : z_intersects (ts_data st) (deps_data d) = true)
        by (apply z_intersects_sound; [exact Hd | exact Hddw | exists b, p; split; assumption]).
      simpl in Hnd. congruence.
    + intros Hz. assert (Hi : z_intersects (ts_control st) (deps_data d) = true)
        by (apply z_intersects_sound; [exact Hc | exact Hddw | exists b, p; split; assumption]).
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
  (gamma_zone (ts_data st) b p \/ gamma_zone (ts_control st) b p) ->
  gamma_zone (deps_indirect d) b p ->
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
   exists s, In s (ts_assumes st) /\ postdom cur_stmt s = false) ->
  ts_is_in_tainted_scope (ts_filter_assumes postdom cur_stmt st) = true.
Proof.
  intros postdom cur_stmt st (_ & _ & Ha) [Htc | [s [Hs Hnp]]].
  - unfold ts_is_in_tainted_scope, ts_filter_assumes; simpl.
    rewrite Htc. reflexivity.
  - unfold ts_is_in_tainted_scope, ts_filter_assumes; simpl.
    apply orb_true_iff. right. apply negb_true_iff, ss_nonempty_inhabited.
    exists s. apply ss_filter_in; [exact Ha |].
    split; [rewrite Hnp; reflexivity | exact Hs].
Qed.

(** [assume]: records [cur_stmt] in [ts_assumes] whenever [exp_zone] is
    tainted and [ts_tainted_call st = false] ([taint_domain.ml:460-474]). *)
Definition ts_assume (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (exp_zone : zone) (st : single_taint_state) : single_taint_state :=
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
  wf_single st -> wf_zone exp_zone ->
  gamma_single_rel env st m1 m2 cd ->
  (cd' = true ->
     (exists b p, 0 <= b /\ in_range env b p /\ gamma_zone exp_zone b p /\ m1 b p <> m2 b p) \/
     ts_tainted_call st = true \/
     (exists s, In s (ts_assumes st) /\ postdom cur_stmt s = false)) ->
  gamma_single_rel env (ts_assume postdom cur_stmt exp_zone st) m1 m2 cd'.
Proof.
  intros Val env postdom cur_stmt exp_zone st m1 m2 cd cd' Hwf Hwez [Hmem _] Hcd'.
  unfold ts_assume.
  set (st1 := ts_filter_assumes postdom cur_stmt st).
  assert (Hwf1 : wf_single st1) by (apply ts_filter_assumes_wf; exact Hwf).
  assert (Hmem1 : forall b p, 0 <= b -> in_range env b p ->
                    ~ gamma_zone (ts_data st1) b p ->
                    ~ gamma_zone (ts_control st1) b p -> m1 b p = m2 b p) by exact Hmem.
  destruct (ts_intersects st1 exp_zone) eqn:Eint.
  - destruct (ts_tainted_call st1) eqn:Etc; simpl.
    + split; [exact Hmem1 |].
      intros _. unfold ts_is_in_tainted_scope. rewrite Etc. reflexivity.
    + split; [exact Hmem1 |].
      intros _. unfold ts_is_in_tainted_scope; simpl.
      apply negb_true_iff, ss_nonempty_inhabited.
      exists cur_stmt. apply ss_add_in; [exact (proj2 (proj2 Hwf1)) | left; reflexivity].
  - simpl. split; [exact Hmem1 |].
    intros Hc'. destruct (Hcd' Hc') as [(b & p & Hb & Hr & Hz & Hneq) | [Htc | Hact]].
    + exfalso.
      assert (Hnd : ~ gamma_zone (ts_data st1) b p).
      { intros H. pose proof (ts_intersects_sound st1 exp_zone b p Hwf1 Hwez (or_introl H) Hz). congruence. }
      assert (Hnc : ~ gamma_zone (ts_control st1) b p).
      { intros H. pose proof (ts_intersects_sound st1 exp_zone b p Hwf1 Hwez (or_intror H) Hz). congruence. }
      apply Hneq. apply Hmem1; assumption.
    + apply ts_filter_assumes_active; [exact Hwf | left; exact Htc].
    + apply ts_filter_assumes_active; [exact Hwf | right; exact Hact].
Qed.

(** Left-value dependency record for assignments ([taint_domain.ml:373-386]). *)
Record lval_info : Type := mk_lval_info {
  lv_data : zone;
  lv_indirect : zone;
  lv_is_singleton : bool
}.

Definition wf_lval_info (lv : lval_info) : Prop :=
  wf_zone (lv_data lv) /\ wf_zone (lv_indirect lv).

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
  (cur_stmt : stmt_id) (loc : location) (lv_ind : zone) (exp_deps : deps)
  (st : single_taint_state) : single_taint_state :=
  let lv := mk_lval_info (loc_zone loc) lv_ind (lmb_loc_exact env loc) in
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
  wf_single st -> wf_loc loc -> wf_zone lv_ind ->
  wf_single (ts_assign_loc env postdom cur_stmt loc lv_ind exp_deps st).
Proof.
  intros env postdom cur_stmt loc lv_ind exp_deps st Hwf Hloc Hind.
  unfold ts_assign_loc. apply ts_assign_wf; [exact Hwf |].
  split; [apply loc_zone_wf; exact Hloc | exact Hind].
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
     (gamma_zone (lv_indirect lv) b p \/
      gamma_zone (deps_data exp_deps) b p \/
      gamma_zone (deps_indirect exp_deps) b p) ->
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
     if zone_memb (lv_data lv) b p then
       (cd = false ->
        (forall b' p', 0 <= b' -> in_range env b' p' ->
           (gamma_zone (lv_indirect lv) b' p' \/
            gamma_zone (deps_data exp_deps) b' p' \/
            gamma_zone (deps_indirect exp_deps) b' p') ->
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
  destruct (zone_memb (lv_data lv) b p); [| exact Hsem].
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
     (gamma_zone (lv_data lv) b p /\
      (cd = false ->
       (forall b' p', 0 <= b' -> in_range env b' p' ->
          (gamma_zone (lv_indirect lv) b' p' \/
           gamma_zone (deps_data exp_deps) b' p' \/
           gamma_zone (deps_indirect exp_deps) b' p') ->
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
    2. Collapse current control scope OR tainted callee function-pointer zone
       ([callee_zone]) into [tainted_call], and clear [assume_stmts] for the
       callee;
    3. Propagate taint from actual argument expressions to formal parameter
       zones. *)
Definition ts_start_call (postdom : stmt_id -> stmt_id -> bool) (call_stmt : stmt_id)
  (callee_zone : zone) (args : list (zone * deps))
  (st : single_taint_state) : single_taint_state :=
  let st1 := ts_filter_assumes postdom call_stmt st in
  let tc := ts_is_in_tainted_scope st1 || ts_intersects st1 callee_zone in
  let st2 := mk_single_taint (ts_data st1) (ts_control st1) ss_empty tc in
  fold_left
    (fun s arg =>
       ts_assign_aux (mk_lval_info (fst arg) z_bottom true) (snd arg) s)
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
  Forall (fun a => wf_zone (fst a)) args ->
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
  apply ts_assign_aux_wf; [exact Hs | split; [exact H1 | apply z_bottom_wf]].
Qed.

(** Indirect callee soundness (fixes GitHub #44): if any valid bit of
    [callee_zone] differs between the two executions (so they may dispatch to
    different functions), [ts_start_call] sets [ts_tainted_call = true]. *)
Theorem ts_start_call_callee_taint_sound : forall Val env postdom call_stmt callee_zone args st
  (m1 m2 : base_id -> Z -> Val) cd b p,
  wf_single st -> wf_zone callee_zone ->
  gamma_single_rel env st m1 m2 cd ->
  0 <= b -> in_range env b p ->
  gamma_zone callee_zone b p ->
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

(** Multi-taint [assign], [assume], [start_call], [finalize_call]. *)
Definition mt_assign (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (lv : lval_info) (exp_deps : deps) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (am_map (fun _ ts => ts_assign postdom cur_stmt lv exp_deps ts) m)
  end.

Definition mt_assume (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (exp_zone : zone) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (am_map (fun _ ts => ts_assume postdom cur_stmt exp_zone ts) m)
  end.

Definition mt_start_call (postdom : stmt_id -> stmt_id -> bool) (call_stmt : stmt_id)
  (callee_zone : zone) (args : list (zone * deps))
  (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (am_map (fun _ ts => ts_start_call postdom call_stmt callee_zone args ts) m)
  end.

Definition mt_finalize_call (pre post : multi_taint_state) : multi_taint_state :=
  match pre, post with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m_pre, MTMap m_post =>
      MTMap (am_merge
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

(** [enter_scope]: in secure-flow mode, adds private-qualified variable zones
    to [ns_private]'s [ts_data] ([taint_domain.ml:745-761]). *)
Definition mt_enter_scope (secure_flow : bool) (private_zones : list zone)
  (st : multi_taint_state) : multi_taint_state :=
  if negb secure_flow then st
  else
    match private_zones, st with
    | [], _ => st
    | _, MTTop => MTTop
    | _, MTMap m =>
        let priv_z := fold_left z_join private_zones z_bottom in
        let cur := mt_find_or_empty ns_private m in
        let cur' := mk_single_taint (z_join (ts_data cur) priv_z)
                      (ts_control cur) (ts_assumes cur) (ts_tainted_call cur) in
        MTMap (am_add ns_private cur' m)
    end.

(** Verified [leave_scope] (fixes GitHub #33: recursive call [leave_scope]):
    when [is_recursive = true], an enclosing frame of the same function still
    holds live values in [vars], so removing their bases would unsoundly wipe
    the caller's taint! Only non-recursive [leave_scope] removes [vars]. *)
Definition mt_leave_scope (is_recursive : bool) (vars : list base_id)
  (st : multi_taint_state) : multi_taint_state :=
  if is_recursive then st else mt_remove_bases vars st.

Theorem mt_leave_scope_wf : forall is_rec vars st,
  wf_multi st -> wf_multi (mt_leave_scope is_rec vars st).
Proof.
  intros [|] vars [| m] Hwf; simpl; try exact I; try exact Hwf.
  apply wf_multi_iff in Hwf. destruct Hwf as [Hs Hf].
  apply wf_multi_iff. split; [apply am_map_sorted; exact Hs |].
  intros ns ts H. rewrite am_find_map in H by exact Hs.
  destruct (am_find ns m) as [s |] eqn:E; [| discriminate].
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
  unfold mt_find_or_empty in *. rewrite am_find_map by exact (proj1 Hwf).
  destruct (am_find ns m) as [ts |] eqn:E.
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

Definition ts_acsl_taint (kind : acsl_taint_kind) (over_z : zone)
  (st : single_taint_state) : single_taint_state :=
  match kind with
  | ATBoth =>
      mk_single_taint (z_join (ts_data st) over_z) (z_join (ts_control st) over_z)
        (ts_assumes st) (ts_tainted_call st)
  | ATDirect =>
      mk_single_taint (z_join (ts_data st) over_z) (ts_control st)
        (ts_assumes st) (ts_tainted_call st)
  | ATIndirect =>
      mk_single_taint (ts_data st) (z_join (ts_control st) over_z)
        (ts_assumes st) (ts_tainted_call st)
  end.

Definition ts_acsl_untaint (kind : acsl_taint_kind) (under_z : zone)
  (st : single_taint_state) : single_taint_state :=
  match kind with
  | ATBoth =>
      mk_single_taint (z_diff (ts_data st) under_z) (z_diff (ts_control st) under_z)
        (ts_assumes st) (ts_tainted_call st)
  | ATDirect =>
      mk_single_taint (z_diff (ts_data st) under_z) (ts_control st)
        (ts_assumes st) (ts_tainted_call st)
  | ATIndirect =>
      mk_single_taint (ts_data st) (z_diff (ts_control st) under_z)
        (ts_assumes st) (ts_tainted_call st)
  end.

(** Verified ACSL taint across namespaces: creates missing namespace entries
    (unlike upstream [reduce_by_taint_predicate] at [taint_domain.ml:1024]
    which only maps over existing keys) and uses [over_z] for soundness. *)
Definition mt_acsl_taint (namespaces : list taint_ns) (kind : acsl_taint_kind)
  (over_z : zone) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m =>
      MTMap (fold_left
               (fun acc ns =>
                  if 0 <=? ns then
                    am_add ns (ts_acsl_taint kind over_z (mt_find_or_empty ns acc)) acc
                  else acc)
               namespaces m)
  end.

Definition mt_acsl_untaint (namespaces : list taint_ns) (kind : acsl_taint_kind)
  (under_z : zone) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m =>
      MTMap (am_map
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
Definition ts_logic_assign (from_zones : list zone) (lhs_indirect dst_zone : zone)
  (pre_st cur_st : single_taint_state) : single_taint_state :=
  let data_tainted := existsb (fun z => z_intersects (ts_data pre_st) z) from_zones in
  let ctrl_tainted :=
    ts_is_in_tainted_scope cur_st
    || ts_intersects pre_st lhs_indirect
    || existsb (fun z => z_intersects (ts_control pre_st) z) from_zones in
  mk_single_taint
    (if data_tainted then z_join (ts_data cur_st) dst_zone else ts_data cur_st)
    (if ctrl_tainted then z_join (ts_control cur_st) dst_zone else ts_control cur_st)
    (ts_assumes cur_st)
    (ts_tainted_call cur_st).

(** Multi-taint [logic_assign]: merges keys from BOTH [cur_st] and [pre_st]
    so a namespace present in [pre_st] is not silently dropped when absent from
    [cur_st]. *)
Definition mt_logic_assign (from_zones : list zone) (lhs_indirect dst_zone : zone)
  (pre_st cur_st : multi_taint_state) : multi_taint_state :=
  match pre_st, cur_st with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m_pre, MTMap m_cur =>
      MTMap (am_merge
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
  let buf_zone := z_of_bases env [buf_base] in
  mk_single_taint
    (z_join (ts_data st) buf_zone)
    (ts_control st)
    (ts_assumes st)
    (ts_tainted_call st).

Theorem ts_auto_taint_buf_wf : forall env buf_base st,
  wf_single st -> wf_single (ts_auto_taint_buf env buf_base st).
Proof.
  intros env buf_base st (Hd & Hc & Ha).
  split; [apply z_join_wf; [exact Hd | apply z_of_bases_wf] | split; assumption].
Qed.

Theorem ts_auto_taint_buf_covers : forall env buf_base st p sz,
  wf_single st -> 0 <= buf_base ->
  size_from_validity (bi_validity (env buf_base)) = Value sz ->
  0 <= p < sz ->
  gamma_zone (ts_data (ts_auto_taint_buf env buf_base st)) buf_base p.
Proof.
  intros env buf_base st p sz (Hd & _ & _) Hb Hsz Hp. simpl.
  apply z_join_sound; [exact Hd | apply z_of_bases_wf | right].
  eapply z_of_bases_covering; [left; reflexivity | exact Hb | exact Hsz | exact Hp].
Qed.

Theorem ts_acsl_taint_wf : forall kind over_z st,
  wf_single st -> wf_zone over_z -> wf_single (ts_acsl_taint kind over_z st).
Proof.
  intros [] over_z st (Hd & Hc & Ha) Ho; simpl;
    repeat split; try assumption; apply z_join_wf; assumption.
Qed.

Theorem ts_acsl_untaint_wf : forall kind under_z st,
  wf_single st -> wf_zone under_z -> wf_single (ts_acsl_untaint kind under_z st).
Proof.
  intros [] under_z st (Hd & Hc & Ha) Hu; simpl;
    repeat split; try assumption; apply z_diff_wf; assumption.
Qed.

Theorem ts_acsl_taint_sound : forall Val env kind over_z st
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  wf_single st -> wf_zone over_z ->
  gamma_single_rel env st m1 m2 cd ->
  (forall b p, 0 <= b -> in_range env b p ->
     ~ gamma_zone over_z b p -> m1' b p = m1 b p /\ m2' b p = m2 b p) ->
  gamma_single_rel env (ts_acsl_taint kind over_z st) m1' m2' cd.
Proof.
  intros Val env kind over_z st m1 m2 m1' m2' cd (Hd & Hc & Ha) Ho [Hmem Hcd] Hframe.
  split; [| destruct kind; exact Hcd].
  intros b p Hb Hr Hnd Hnc.
  destruct (zone_memb over_z b p) eqn:Em.
  - apply zone_memb_spec in Em. destruct kind; simpl in *.
    + exfalso. apply Hnd. apply z_join_sound; [exact Hd | exact Ho | right; exact Em].
    + exfalso. apply Hnd. apply z_join_sound; [exact Hd | exact Ho | right; exact Em].
    + exfalso. apply Hnc. apply z_join_sound; [exact Hc | exact Ho | right; exact Em].
  - assert (Hnot : ~ gamma_zone over_z b p) by (intros H; apply zone_memb_spec in H; congruence).
    destruct (Hframe b p Hb Hr Hnot) as [E1 E2]. rewrite E1, E2.
    apply Hmem; try assumption; intros H; destruct kind; simpl in *.
    + apply Hnd. apply z_join_sound; [exact Hd | exact Ho | left; exact H].
    + apply Hnd. apply z_join_sound; [exact Hd | exact Ho | left; exact H].
    + apply Hnd. exact H.
    + apply Hnc. apply z_join_sound; [exact Hc | exact Ho | left; exact H].
    + apply Hnc. exact H.
    + apply Hnc. apply z_join_sound; [exact Hc | exact Ho | left; exact H].
Qed.

Theorem ts_logic_assign_wf : forall from_zones lhs_indirect dst_zone pre_st cur_st,
  wf_single cur_st -> wf_zone dst_zone ->
  wf_single (ts_logic_assign from_zones lhs_indirect dst_zone pre_st cur_st).
Proof.
  intros from_zones lhs_indirect dst_zone pre_st cur_st (Hd & Hc & Ha) Hz.
  unfold ts_logic_assign.
  split; [destruct (existsb _ from_zones); [apply z_join_wf; assumption | exact Hd] |].
  split; [destruct (_ || _ || _); [apply z_join_wf; assumption | exact Hc] | exact Ha].
Qed.

Theorem ts_logic_assign_sound : forall Val env from_zones lhs_indirect dst_zone pre_st cur_st
  (m1_pre m2_pre m1 m2 m1' m2' : base_id -> Z -> Val) cd_pre cd,
  wf_single pre_st -> wf_single cur_st ->
  Forall wf_zone from_zones -> wf_zone lhs_indirect -> wf_zone dst_zone ->
  gamma_single_rel env pre_st m1_pre m2_pre cd_pre ->
  gamma_single_rel env cur_st m1 m2 cd ->
  (forall b p, 0 <= b -> in_range env b p ->
     (m1' b p = m1 b p /\ m2' b p = m2 b p) \/
     (gamma_zone dst_zone b p /\
      (cd = false ->
       (forall b' p', 0 <= b' -> in_range env b' p' ->
          gamma_zone lhs_indirect b' p' -> m1_pre b' p' = m2_pre b' p') ->
       (forall z b' p', In z from_zones -> 0 <= b' -> in_range env b' p' ->
          gamma_zone z b' p' -> m1_pre b' p' = m2_pre b' p') ->
       m1' b p = m2' b p))) ->
  gamma_single_rel env (ts_logic_assign from_zones lhs_indirect dst_zone pre_st cur_st) m1' m2' cd.
Proof.
  intros Val env from_zones lhs_indirect dst_zone pre_st cur_st m1_pre m2_pre m1 m2 m1' m2' cd_pre cd
    Hwf_pre (Hd & Hc & Ha) Hwfrom Hwlhs Hdz [Hpre _] [Hcur Hcd] Hsem.
  unfold ts_logic_assign.
  set (dt := existsb (fun z => z_intersects (ts_data pre_st) z) from_zones).
  set (ct := ts_is_in_tainted_scope cur_st || ts_intersects pre_st lhs_indirect ||
             existsb (fun z => z_intersects (ts_control pre_st) z) from_zones).
  split; [| exact Hcd].
  intros b p Hb Hr Hnd Hnc.
  destruct (Hsem b p Hb Hr) as [[E1 E2] | [Hin Hcl]].
  - rewrite E1, E2. apply Hcur; try assumption.
    + intros H. apply Hnd. simpl.
      destruct dt; [apply z_join_sound; [exact Hd | exact Hdz | left; exact H] | exact H].
    + intros H. apply Hnc. simpl.
      destruct ct; [apply z_join_sound; [exact Hc | exact Hdz | left; exact H] | exact H].
  - destruct dt eqn:Edt.
    + exfalso. apply Hnd. simpl. apply z_join_sound; [exact Hd | exact Hdz | right; exact Hin].
    + destruct ct eqn:Ect.
      * exfalso. apply Hnc. simpl. apply z_join_sound; [exact Hc | exact Hdz | right; exact Hin].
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
           ++ assert (Htr : existsb (fun z0 => z_intersects (ts_data pre_st) z0) from_zones = true).
              { apply existsb_exists. exists z. split; [exact Hzin |].
                apply z_intersects_sound; [exact Hpd | exact Hwz | exists b', p'; split; assumption]. }
              unfold dt in Edt. congruence.
           ++ assert (Htr : existsb (fun z0 => z_intersects (ts_control pre_st) z0) from_zones = true).
              { apply existsb_exists. exists z. split; [exact Hzin |].
                apply z_intersects_sound; [exact Hpc | exact Hwz | exists b', p'; split; assumption]. }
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
    (z_filter_base keep (ts_data st))
    (z_filter_base keep (ts_control st))
    ss_empty
    (ts_tainted_call st).

(** #43: [taint_domain.ml:232-235]: [LatticeSingleTaint.is_included] compares
    only [locs_data] and [locs_control], ignoring [assume_stmts] and
    [tainted_call]. *)
Definition ts_is_included_upstream (t1 t2 : single_taint_state) : bool :=
  z_is_included (ts_data t1) (ts_data t2) &&
  z_is_included (ts_control t1) (ts_control t2).

(** #44: [taint_domain.ml:476-488]: [TransferSingleTaint.start_call] sets
    [tainted_call = is_in_tainted_scope state], ignoring whether the indirect
    callee function pointer is tainted. *)
Definition ts_start_call_upstream (postdom : stmt_id -> stmt_id -> bool) (call_stmt : stmt_id)
  (args : list (zone * deps)) (st : single_taint_state) : single_taint_state :=
  ts_start_call postdom call_stmt z_bottom args st.

(** #45 & #46: [taint_domain.ml:708-731]: [Domain.logic_assign_per_taint]
    checks only [exists_tainted_from pre_state deps] (ignoring
    [is_in_tainted_scope] and LHS indirect dependencies, #45) and writes
    [loc_zone] ONLY to [locs_data] even when the dependency was in
    [locs_control] (misclassifying indirect taint as direct, #46). *)
Definition ts_logic_assign_upstream (from_zones : list zone) (dst_zone : zone)
  (pre_st cur_st : single_taint_state) : single_taint_state :=
  if existsb (ts_intersects pre_st) from_zones then
    mk_single_taint (z_join (ts_data cur_st) dst_zone)
      (ts_control cur_st) (ts_assumes cur_st) (ts_tainted_call cur_st)
  else cur_st.

(** #47: [taint_domain.ml:506-513, 552-589]: under [-eva-taint-auto],
    [arg_to_zone] uses [Bit_utils.sizeof_pointed] on a char pointer (8 bits),
    tainting only byte 0 ([0..7]) of a char buffer. *)
Definition ts_auto_taint_buf_upstream (buf_base : base_id)
  (st : single_taint_state) : single_taint_state :=
  let byte0 := z_inject buf_base (IItvList [(0, 7)]) in
  mk_single_taint
    (z_join (ts_data st) byte0)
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
    joined target zone (weak update when multiple targets are possible). *)
Definition ts_slevel_postdom_fixed (postdom : stmt_id -> stmt_id -> bool)
  (post_stmt : stmt_id) (lv_f lv_t : lval_info) (exp_deps : deps)
  (st_f st_t : single_taint_state) : single_taint_state :=
  let st_merged := ts_join st_f st_t in
  let lv_merged :=
    mk_lval_info
      (z_join (lv_data lv_f) (lv_data lv_t))
      (z_join (lv_indirect lv_f) (lv_indirect lv_t))
      false in
  ts_assign postdom post_stmt lv_merged exp_deps st_merged.
