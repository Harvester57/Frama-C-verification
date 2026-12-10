(** * TaintCexp: Formally verified hash-consed transfers, ACSL taint predicate
    evaluator/reducer, secure-flow interference detection, logic-assign fold,
    auto-taint algebra, and engine-hook projection for [Taint_core].

    Moves all non-trivial semantic logic out of [verified_taint.ml] into
    machine-checked Rocq proofs:
    - Full [_hc] hash-consed transfer suite ([mt_assign_hc], [mt_assume_hc],
      [mt_start_call_hc], [mt_finalize_call_hc], [mt_start_recursive_call_hc],
      [mt_finalize_recursive_call_hc], [mt_enter_scope_hc], [mt_leave_scope_hc],
      [mt_acsl_taint_hc], [mt_acsl_untaint_hc], [mt_logic_assign_hc],
      [mt_auto_taint_buf_hc]) proved propositionally equal to the canonical
      [TaintDomain] operations under [wf_taint_hc_hooks].
    - [mt_all_assumes] / [mt_bindings]: representation-independent accessors
      for the engine drop-in overlay (#48) and pretty-printing.
    - [mt_assign_interference] / [mt_assume_interference]: verified secure-flow
      warning decisions eliminating duplicated boolean disjunctions in OCaml.
    - [mt_logic_assign_deps_hc]: verified fold of [logic_dep_item] entries (#45/#46).
    - [auto_target] / [join_auto_target] / [mt_apply_auto_taint_hc]: verified
      auto-taint target lattice and dispatch (#47).
    - [taint_pred] / [eval_taint_pred_hc] / [reduce_taint_pred_hc]: verified
      Kleene 3-valued ACSL [\tainted*] evaluator and reducer.

    Every theorem in this module is strictly axiom-free
    ([Closed under the global context]). *)

From Stdlib Require Import ZArith List Bool Lia.
From HptmapVerified Require Import
  HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptSet.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone LmapBitwise.
From TaintVerified Require Import TaintTypes TaintState TaintDomain TaintEngineHooks.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Hash-consed [_hc] single- and multi-taint transfer functions   *)
(** ========================================================================= *)

Definition ts_eval_deps_hc (h : taint_hc_hooks) (st : single_taint_state)
  (d : deps) : eval_taint :=
  mk_eval_taint
    (tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data st) (deps_data d))
    (tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_control st) (deps_data d) ||
     ts_intersects_hc h st (deps_indirect d)).

Definition ts_filter_assumes_hc (h : taint_hc_hooks)
  (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (st : single_taint_state) : single_taint_state :=
  mk_single_taint
    (ts_data st)
    (ts_control st)
    (ss_filter_hc (thc_intern_ss h) (fun s => negb (postdom cur_stmt s)) (ts_assumes st))
    (ts_tainted_call st).

Definition ts_assume_hc (h : taint_hc_hooks)
  (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (exp_zone : tzone) (st : single_taint_state) : single_taint_state :=
  let st1 := ts_filter_assumes_hc h postdom cur_stmt st in
  let tainted := ts_intersects_hc h st1 exp_zone in
  if tainted && negb (ts_tainted_call st1) then
    mk_single_taint
      (ts_data st1)
      (ts_control st1)
      (ss_add_hc (thc_intern_ss h) cur_stmt (ts_assumes st1))
      (ts_tainted_call st1)
  else st1.

Definition ts_assign_aux_hc (h : taint_hc_hooks) (lv : lval_info)
  (exp_deps : deps) (st : single_taint_state) : single_taint_state :=
  let et := ts_eval_deps_hc h st exp_deps in
  let data_tainted := et_data et in
  let ctrl_tainted :=
    ts_is_in_tainted_scope st ||
    ts_intersects_hc h st (lv_indirect lv) ||
    et_ctrl et in
  ts_write_hc h data_tainted ctrl_tainted (lv_is_singleton lv) (lv_data lv) st.

Definition ts_assign_hc (h : taint_hc_hooks)
  (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (lv : lval_info) (exp_deps : deps) (st : single_taint_state) : single_taint_state :=
  ts_assign_aux_hc h lv exp_deps (ts_filter_assumes_hc h postdom cur_stmt st).

Definition ts_start_call_hc (h : taint_hc_hooks)
  (postdom : stmt_id -> stmt_id -> bool) (call_stmt : stmt_id)
  (callee_zone : tzone) (args : list (tzone * deps))
  (st : single_taint_state) : single_taint_state :=
  let st1 := ts_filter_assumes_hc h postdom call_stmt st in
  let tc := ts_is_in_tainted_scope st1 || ts_intersects_hc h st1 callee_zone in
  let st2 := mk_single_taint (ts_data st1) (ts_control st1) ss_empty tc in
  fold_left
    (fun s arg =>
       ts_assign_aux_hc h (mk_lval_info (fst arg) tz_bottom true) (snd arg) s)
    args st2.

Definition z_rename_bases_hc (h : taint_hc_hooks)
  (subst : list (base_id * base_id)) (z : tzone) : tzone :=
  let ps := ps_of_list (map fst subst ++ map snd subst) in
  let base_kept := tz_remove_pset_hc (thc_intern_tz h) ps z in
  fold_left
    (fun acc p =>
       let '(src, dst) := p in
       if 0 <=? dst then
         tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) acc
           (tz_inject_hc (thc_intern_tz h) dst (tz_find src z))
       else acc)
    subst base_kept.

Definition ts_rename_bases_hc (h : taint_hc_hooks)
  (subst : list (base_id * base_id)) (st : single_taint_state) : single_taint_state :=
  mk_single_taint
    (z_rename_bases_hc h subst (ts_data st))
    (z_rename_bases_hc h subst (ts_control st))
    (ts_assumes st)
    (ts_tainted_call st).

Definition ts_bind_evaled_args_hc (h : taint_hc_hooks) (tc : bool)
  (evaled : list (tzone * eval_taint)) (st : single_taint_state) : single_taint_state :=
  fold_left
    (fun s item =>
       let '(fz, et) := item in
       ts_write_hc h (et_data et) (tc || et_ctrl et) true fz s)
    evaled st.

Definition ts_start_recursive_call_hc (h : taint_hc_hooks)
  (postdom : stmt_id -> stmt_id -> bool) (call_stmt : stmt_id)
  (callee_zone : tzone) (subst : list (base_id * base_id))
  (args : list (tzone * deps)) (st : single_taint_state) : single_taint_state :=
  let st1 := ts_filter_assumes_hc h postdom call_stmt st in
  let tc := ts_is_in_tainted_scope st1 || ts_intersects_hc h st1 callee_zone in
  let evaled := map (fun arg => (fst arg, ts_eval_deps_hc h st1 (snd arg))) args in
  let st2 :=
    mk_single_taint
      (z_rename_bases_hc h subst (ts_data st1))
      (z_rename_bases_hc h subst (ts_control st1))
      ss_empty
      tc in
  ts_bind_evaled_args_hc h tc evaled st2.

Definition ts_finalize_recursive_call_hc (h : taint_hc_hooks)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (pre post : single_taint_state) : single_taint_state :=
  let post1 := ts_rename_bases_hc h subst post in
  let post2 := ts_reuse_memexec_hc h withdrawal post1 (ts_filter_memexec_hc h withdrawal pre) in
  ts_finalize_call pre post2.

Definition ts_acsl_taint_hc (h : taint_hc_hooks) (kind : acsl_taint_kind)
  (over_z : tzone) (st : single_taint_state) : single_taint_state :=
  match kind with
  | ATBoth =>
      mk_single_taint
        (tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data st) over_z)
        (tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_control st) over_z)
        (ts_assumes st) (ts_tainted_call st)
  | ATDirect =>
      mk_single_taint
        (tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data st) over_z)
        (ts_control st) (ts_assumes st) (ts_tainted_call st)
  | ATIndirect =>
      mk_single_taint
        (ts_data st)
        (tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_control st) over_z)
        (ts_assumes st) (ts_tainted_call st)
  end.

Definition ts_acsl_untaint_hc (h : taint_hc_hooks) (kind : acsl_taint_kind)
  (under_z : tzone) (st : single_taint_state) : single_taint_state :=
  match kind with
  | ATBoth =>
      mk_single_taint
        (tz_diff_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data st) under_z)
        (tz_diff_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_control st) under_z)
        (ts_assumes st) (ts_tainted_call st)
  | ATDirect =>
      mk_single_taint
        (tz_diff_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data st) under_z)
        (ts_control st) (ts_assumes st) (ts_tainted_call st)
  | ATIndirect =>
      mk_single_taint
        (ts_data st)
        (tz_diff_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_control st) under_z)
        (ts_assumes st) (ts_tainted_call st)
  end.

Definition ts_logic_assign_hc (h : taint_hc_hooks)
  (from_zones : list tzone) (lhs_indirect dst_zone : tzone)
  (pre_st cur_st : single_taint_state) : single_taint_state :=
  let data_tainted :=
    existsb (fun z => tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data pre_st) z)
      from_zones in
  let ctrl_tainted :=
    ts_is_in_tainted_scope cur_st ||
    ts_intersects_hc h pre_st lhs_indirect ||
    existsb (fun z => tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_control pre_st) z)
      from_zones in
  mk_single_taint
    (if data_tainted then
       tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data cur_st) dst_zone
     else ts_data cur_st)
    (if ctrl_tainted then
       tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_control cur_st) dst_zone
     else ts_control cur_st)
    (ts_assumes cur_st)
    (ts_tainted_call cur_st).

Definition mt_assign_hc (h : taint_hc_hooks) (postdom : stmt_id -> stmt_id -> bool)
  (cur_stmt : stmt_id) (lv : lval_info) (exp_deps : deps)
  (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (pt_map_hc (thc_intern_mt h) (ts_assign_hc h postdom cur_stmt lv exp_deps) m)
  end.

Definition mt_assume_hc (h : taint_hc_hooks) (postdom : stmt_id -> stmt_id -> bool)
  (cur_stmt : stmt_id) (exp_zone : tzone) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (pt_map_hc (thc_intern_mt h) (ts_assume_hc h postdom cur_stmt exp_zone) m)
  end.

Definition mt_start_call_hc (h : taint_hc_hooks) (postdom : stmt_id -> stmt_id -> bool)
  (call_stmt : stmt_id) (callee_zone : tzone) (args : list (tzone * deps))
  (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m =>
      MTMap (pt_map_hc (thc_intern_mt h) (ts_start_call_hc h postdom call_stmt callee_zone args) m)
  end.

Definition mt_finalize_call_hc (h : taint_hc_hooks)
  (pre post : multi_taint_state) : multi_taint_state :=
  match pre, post with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m_pre, MTMap m_post =>
      MTMap (mt_merge_opt_hc (thc_intern_mt h)
               (fun _ s1 s2 => let s := ts_finalize_call s1 s2 in if ts_is_empty s then None else Some s)
               (fun _ s1 => let s := ts_finalize_call s1 ts_empty in if ts_is_empty s then None else Some s)
               (fun _ s2 => let s := ts_finalize_call ts_empty s2 in if ts_is_empty s then None else Some s)
               m_pre m_post)
  end.

Definition mt_start_recursive_call_hc (h : taint_hc_hooks)
  (postdom : stmt_id -> stmt_id -> bool) (call_stmt : stmt_id)
  (callee_zone : tzone) (subst : list (base_id * base_id))
  (args : list (tzone * deps)) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m =>
      MTMap (pt_map_hc (thc_intern_mt h)
               (ts_start_recursive_call_hc h postdom call_stmt callee_zone subst args) m)
  end.

Definition mt_finalize_recursive_call_hc (h : taint_hc_hooks)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (pre post : multi_taint_state) : multi_taint_state :=
  match pre, post with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m_pre, MTMap m_post =>
      MTMap (mt_merge_opt_hc (thc_intern_mt h)
               (fun _ s1 s2 =>
                  let s := ts_finalize_recursive_call_hc h subst withdrawal s1 s2 in
                  if ts_is_empty s then None else Some s)
               (fun _ s1 =>
                  let s := ts_finalize_recursive_call_hc h subst withdrawal s1 ts_empty in
                  if ts_is_empty s then None else Some s)
               (fun _ s2 =>
                  let s := ts_finalize_recursive_call_hc h subst withdrawal ts_empty s2 in
                  if ts_is_empty s then None else Some s)
               m_pre m_post)
  end.

Definition mt_enter_scope_hc (h : taint_hc_hooks) (secure_flow : bool)
  (private_zones : list tzone) (st : multi_taint_state) : multi_taint_state :=
  if negb secure_flow then st
  else
    match private_zones, st with
    | [], _ => st
    | _, MTTop => MTTop
    | _, MTMap m =>
        let priv_z :=
          fold_left (tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h))
            private_zones tz_bottom in
        let cur := mt_find_or_empty ns_private m in
        let cur' :=
          mk_single_taint
            (tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data cur) priv_z)
            (ts_control cur) (ts_assumes cur) (ts_tainted_call cur) in
        MTMap (pt_add_hc (thc_intern_mt h) ns_private cur' m)
    end.

Definition mt_leave_scope_hc (h : taint_hc_hooks) (is_recursive : bool)
  (vars : list base_id) (st : multi_taint_state) : multi_taint_state :=
  if is_recursive then st else mt_remove_bases_hc h vars st.

Definition mt_acsl_taint_hc (h : taint_hc_hooks) (namespaces : list taint_ns)
  (kind : acsl_taint_kind) (over_z : tzone) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m =>
      MTMap (fold_left
               (fun acc ns =>
                  if 0 <=? ns then
                    pt_add_hc (thc_intern_mt h) ns
                      (ts_acsl_taint_hc h kind over_z (mt_find_or_empty ns acc)) acc
                  else acc)
               namespaces m)
  end.

Definition mt_acsl_untaint_hc (h : taint_hc_hooks) (namespaces : list taint_ns)
  (kind : acsl_taint_kind) (under_z : tzone) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m =>
      MTMap (pt_mapi_hc (thc_intern_mt h)
               (fun ns ts =>
                  if existsb (Z.eqb ns) namespaces then ts_acsl_untaint_hc h kind under_z ts
                  else ts) m)
  end.

Definition mt_logic_assign_hc (h : taint_hc_hooks) (from_zones : list tzone)
  (lhs_indirect dst_zone : tzone) (pre_st cur_st : multi_taint_state) : multi_taint_state :=
  match pre_st, cur_st with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m_pre, MTMap m_cur =>
      MTMap (mt_merge_opt_hc (thc_intern_mt h)
               (fun _ s_cur s_pre =>
                  Some (ts_logic_assign_hc h from_zones lhs_indirect dst_zone s_pre s_cur))
               (fun _ s_cur =>
                  Some (ts_logic_assign_hc h from_zones lhs_indirect dst_zone ts_empty s_cur))
               (fun _ s_pre =>
                  let s := ts_logic_assign_hc h from_zones lhs_indirect dst_zone s_pre ts_empty in
                  if ts_is_empty s then None else Some s)
               m_cur m_pre)
  end.

Definition mt_auto_taint_buf_hc (h : taint_hc_hooks) (env : model_env)
  (ns : taint_ns) (buf_bases : list base_id) (st : multi_taint_state) : multi_taint_state :=
  let z :=
    if existsb (fun b => b <? 0) buf_bases then tz_top
    else tz_of_bases_hc (thc_intern_tz h) env buf_bases in
  mt_acsl_taint_hc h [ns] ATDirect z st.

(** ------------------------------------------------------------------------- *)
(** Propositional equivalence of every [_hc] transfer with canonical ops      *)
(** ------------------------------------------------------------------------- *)

Theorem ts_eval_deps_hc_eq : forall h st d,
  wf_taint_hc_hooks h -> wf_single st -> wf_deps d ->
  ts_eval_deps_hc h st d = ts_eval_deps st d.
Proof.
  intros h st d Hh Hst [Hd Hi].
  unfold ts_eval_deps_hc, ts_eval_deps.
  destruct Hst as (Hsd & Hsc & _), Hh as (Hiz & Hfz & Hvi & _).
  f_equal.
  - apply tz_intersects_hc_eq; assumption.
  - rewrite tz_intersects_hc_eq by assumption.
    unfold ts_intersects_hc, ts_intersects.
    rewrite !tz_intersects_hc_eq by assumption. reflexivity.
Qed.

Theorem ts_filter_assumes_hc_eq : forall h postdom cur st,
  wf_taint_hc_hooks h -> wf_single st ->
  ts_filter_assumes_hc h postdom cur st = ts_filter_assumes postdom cur st.
Proof.
  intros h postdom cur st (_ & _ & _ & His & _) (_ & _ & Ha).
  unfold ts_filter_assumes_hc, ts_filter_assumes.
  rewrite ss_filter_hc_eq by assumption. reflexivity.
Qed.

Theorem ts_assume_hc_eq : forall h postdom cur exp_zone st,
  wf_taint_hc_hooks h -> wf_single st -> wf_tzone exp_zone ->
  ts_assume_hc h postdom cur exp_zone st = ts_assume postdom cur exp_zone st.
Proof.
  intros h postdom cur exp_zone st Hh Hst Hwz.
  unfold ts_assume_hc, ts_assume.
  rewrite ts_filter_assumes_hc_eq by assumption.
  pose proof (ts_filter_assumes_wf postdom cur st Hst) as Hst1.
  rewrite ts_intersects_hc_eq by assumption.
  destruct (ts_intersects (ts_filter_assumes postdom cur st) exp_zone &&
            negb (ts_tainted_call (ts_filter_assumes postdom cur st))); [| reflexivity].
  destruct Hh as (_ & _ & _ & His & _).
  f_equal. apply ss_add_hc_eq; [exact His | exact (proj2 (proj2 Hst1))].
Qed.

Theorem ts_assign_aux_hc_eq : forall h lv exp_deps st,
  wf_taint_hc_hooks h -> wf_single st -> wf_lval_info lv -> wf_deps exp_deps ->
  ts_assign_aux_hc h lv exp_deps st = ts_assign_aux lv exp_deps st.
Proof.
  intros h lv exp_deps st Hh Hst [Hvd Hvi] Hwd.
  unfold ts_assign_aux_hc, ts_assign_aux.
  rewrite ts_eval_deps_hc_eq by assumption.
  rewrite ts_intersects_hc_eq by assumption.
  apply ts_write_hc_eq; assumption.
Qed.

Theorem ts_assign_hc_eq : forall h postdom cur lv exp_deps st,
  wf_taint_hc_hooks h -> wf_single st -> wf_lval_info lv -> wf_deps exp_deps ->
  ts_assign_hc h postdom cur lv exp_deps st = ts_assign postdom cur lv exp_deps st.
Proof.
  intros h postdom cur lv exp_deps st Hh Hst Hlv Hwd.
  unfold ts_assign_hc, ts_assign.
  rewrite ts_filter_assumes_hc_eq by assumption.
  apply ts_assign_aux_hc_eq; [exact Hh | apply ts_filter_assumes_wf; exact Hst | exact Hlv | exact Hwd].
Qed.

Theorem ts_start_call_hc_eq : forall h postdom call_stmt callee_zone args st,
  wf_taint_hc_hooks h -> wf_single st -> wf_tzone callee_zone ->
  Forall (fun a => wf_tzone (fst a) /\ wf_deps (snd a)) args ->
  ts_start_call_hc h postdom call_stmt callee_zone args st =
  ts_start_call postdom call_stmt callee_zone args st.
Proof.
  intros h postdom call_stmt callee_zone args st Hh Hst Hcz Hargs.
  unfold ts_start_call_hc, ts_start_call.
  rewrite ts_filter_assumes_hc_eq by assumption.
  pose proof (ts_filter_assumes_wf postdom call_stmt st Hst) as Hst1.
  rewrite ts_intersects_hc_eq by assumption.
  set (st1 := ts_filter_assumes postdom call_stmt st).
  set (tc := ts_is_in_tainted_scope st1 || ts_intersects st1 callee_zone).
  assert (Hwf2 : wf_single (mk_single_taint (ts_data st1) (ts_control st1) ss_empty tc)).
  { destruct Hst1 as (Hd & Hc & _). repeat split; [exact Hd | exact Hc | apply ss_empty_wf]. }
  revert Hwf2. generalize (mk_single_taint (ts_data st1) (ts_control st1) ss_empty tc).
  induction args as [| [fz d] r IH]; intros s Hws; simpl; [reflexivity |].
  inversion Hargs as [| ? ? [Hfz Hd] Hr]; subst.
  assert (Hlv : wf_lval_info (mk_lval_info fz tz_bottom true)) by (split; [exact Hfz | apply tz_bottom_wf]).
  rewrite ts_assign_aux_hc_eq by assumption.
  apply IH; [exact Hr | apply ts_assign_aux_wf; assumption].
Qed.

Theorem z_rename_bases_hc_eq : forall h subst z,
  wf_taint_hc_hooks h -> wf_tzone z ->
  z_rename_bases_hc h subst z = z_rename_bases subst z.
Proof.
  intros h subst z (Hiz & Hfz & Hvi & _) Hwz.
  unfold z_rename_bases_hc, z_rename_bases.
  assert (Hkept : tz_remove_pset_hc (thc_intern_tz h) (ps_of_list (map fst subst ++ map snd subst)) z =
                  tz_filter_base (fun b => negb (base_in_list (map fst subst) b) &&
                                           negb (base_in_list (map snd subst) b)) z).
  { rewrite tz_remove_pset_hc_eq by (assumption || apply wf_ps_of_list).
    apply tz_filter_base_ext; [exact Hwz |].
    intro b. rewrite ps_of_list_mem_iff.
    unfold base_in_list. rewrite existsb_app, negb_orb. reflexivity. }
  rewrite Hkept.
  set (acc0 := tz_filter_base (fun b => negb (base_in_list (map fst subst) b) &&
                                        negb (base_in_list (map snd subst) b)) z).
  assert (Hacc0 : wf_tzone acc0) by (apply tz_filter_base_wf; exact Hwz).
  clearbody acc0. revert acc0 Hacc0. generalize subst. intros l.
  induction l as [| [src dst] r IH]; intros acc Hacc; simpl; [reflexivity |].
  destruct (Z.leb_spec 0 dst) as [Hd | _]; [| apply IH; exact Hacc].
  rewrite tz_inject_hc_eq by exact Hiz.
  assert (Hwi : wf_tzone (tz_inject dst (tz_find src z)))
    by (apply tz_inject_wf; [exact Hd | exact (tz_find_wf src z Hwz)]).
  rewrite tz_join_hc_eq by assumption.
  apply IH. apply tz_join_wf; assumption.
Qed.

Theorem ts_rename_bases_hc_eq : forall h subst st,
  wf_taint_hc_hooks h -> wf_single st ->
  ts_rename_bases_hc h subst st = ts_rename_bases subst st.
Proof.
  intros h subst st Hh (Hd & Hc & _).
  unfold ts_rename_bases_hc, ts_rename_bases.
  f_equal; apply z_rename_bases_hc_eq; assumption.
Qed.

Theorem ts_start_recursive_call_hc_eq : forall h postdom call_stmt callee_zone subst args st,
  wf_taint_hc_hooks h -> wf_single st -> wf_tzone callee_zone ->
  Forall (fun a => wf_tzone (fst a) /\ wf_deps (snd a)) args ->
  ts_start_recursive_call_hc h postdom call_stmt callee_zone subst args st =
  ts_start_recursive_call postdom call_stmt callee_zone subst args st.
Proof.
  intros h postdom call_stmt callee_zone subst args st Hh Hst Hcz Hargs.
  unfold ts_start_recursive_call_hc, ts_start_recursive_call.
  rewrite ts_filter_assumes_hc_eq by assumption.
  pose proof (ts_filter_assumes_wf postdom call_stmt st Hst) as Hst1.
  rewrite ts_intersects_hc_eq by assumption.
  destruct Hst1 as (Hd1 & Hc1 & Ha1).
  rewrite !z_rename_bases_hc_eq by assumption.
  assert (Hev : map (fun arg => (fst arg, ts_eval_deps_hc h (ts_filter_assumes postdom call_stmt st) (snd arg))) args =
                map (fun arg => (fst arg, ts_eval_deps (ts_filter_assumes postdom call_stmt st) (snd arg))) args).
  { apply map_ext_in. intros [fz d] Hin. rewrite Forall_forall in Hargs.
    destruct (Hargs _ Hin) as [_ Hwd]. f_equal.
    apply ts_eval_deps_hc_eq; [exact Hh | repeat split; assumption | exact Hwd]. }
  rewrite Hev.
  set (ev := map (fun arg => (fst arg, ts_eval_deps (ts_filter_assumes postdom call_stmt st) (snd arg))) args).
  assert (Hfev : Forall (fun a => wf_tzone (fst a)) ev).
  { unfold ev. rewrite Forall_map. eapply Forall_impl; [| exact Hargs]. intros [fz d] [Hfz _]; exact Hfz. }
  set (tc := ts_is_in_tainted_scope (ts_filter_assumes postdom call_stmt st) ||
             ts_intersects (ts_filter_assumes postdom call_stmt st) callee_zone).
  set (st2 := mk_single_taint (z_rename_bases subst (ts_data (ts_filter_assumes postdom call_stmt st)))
                              (z_rename_bases subst (ts_control (ts_filter_assumes postdom call_stmt st)))
                              ss_empty tc).
  assert (Hwf2 : wf_single st2).
  { unfold st2. repeat split; [apply z_rename_bases_wf; exact Hd1 | apply z_rename_bases_wf; exact Hc1 | apply ss_empty_wf]. }
  clearbody ev tc st2. revert st2 Hwf2.
  induction ev as [| [fz et] r IH]; intros s Hws; simpl; [reflexivity |].
  inversion Hfev as [| ? ? Hfz Hr]; subst.
  rewrite ts_write_hc_eq by assumption.
  apply IH; [exact Hr | apply ts_write_wf; assumption].
Qed.

Theorem ts_finalize_recursive_call_hc_eq : forall h subst withdrawal pre post,
  wf_taint_hc_hooks h -> wf_single pre -> wf_single post ->
  ts_finalize_recursive_call_hc h subst withdrawal pre post =
  ts_finalize_recursive_call subst withdrawal pre post.
Proof.
  intros h subst withdrawal pre post Hh Hpre Hpost.
  unfold ts_finalize_recursive_call_hc, ts_finalize_recursive_call.
  rewrite ts_rename_bases_hc_eq by assumption.
  rewrite ts_filter_memexec_hc_eq by assumption.
  rewrite ts_reuse_memexec_hc_eq;
    [reflexivity | exact Hh | apply ts_rename_bases_wf; exact Hpost | apply ts_filter_memexec_wf; exact Hpre].
Qed.

Theorem ts_acsl_taint_hc_eq : forall h kind over_z st,
  wf_taint_hc_hooks h -> wf_single st -> wf_tzone over_z ->
  ts_acsl_taint_hc h kind over_z st = ts_acsl_taint kind over_z st.
Proof.
  intros h [] over_z st (Hiz & Hfz & Hvi & _) (Hd & Hc & _) Hoz;
    unfold ts_acsl_taint_hc, ts_acsl_taint; f_equal; apply tz_join_hc_eq; assumption.
Qed.

Theorem ts_acsl_untaint_hc_eq : forall h kind under_z st,
  wf_taint_hc_hooks h -> wf_single st -> wf_tzone under_z ->
  ts_acsl_untaint_hc h kind under_z st = ts_acsl_untaint kind under_z st.
Proof.
  intros h [] under_z st (Hiz & Hfz & Hvi & _) (Hd & Hc & _) Huz;
    unfold ts_acsl_untaint_hc, ts_acsl_untaint; f_equal; apply tz_diff_hc_eq; assumption.
Qed.

Theorem ts_logic_assign_hc_eq : forall h from_zones lhs_indirect dst_zone pre_st cur_st,
  wf_taint_hc_hooks h -> wf_single pre_st -> wf_single cur_st ->
  Forall wf_tzone from_zones -> wf_tzone lhs_indirect -> wf_tzone dst_zone ->
  ts_logic_assign_hc h from_zones lhs_indirect dst_zone pre_st cur_st =
  ts_logic_assign from_zones lhs_indirect dst_zone pre_st cur_st.
Proof.
  intros h from_zones lhs_indirect dst_zone pre_st cur_st Hh Hpre Hcur Hwfz Hlhs Hdst.
  unfold ts_logic_assign_hc, ts_logic_assign.
  assert (Hex_d : existsb (fun z => tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data pre_st) z) from_zones =
                  existsb (fun z => tz_intersects (ts_data pre_st) z) from_zones).
  { pose proof Hh as (_ & Hfz & Hvi & _).
    revert Hwfz. induction from_zones as [| z r IH]; intro Hwfz'; simpl; [reflexivity |].
    inversion Hwfz' as [| ? ? Hwz Hr]; subst.
    rewrite tz_intersects_hc_eq by (assumption || exact (proj1 Hpre)).
    rewrite (IH Hr). reflexivity. }
  assert (Hex_c : existsb (fun z => tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_control pre_st) z) from_zones =
                  existsb (fun z => tz_intersects (ts_control pre_st) z) from_zones).
  { clear Hex_d. pose proof Hh as (_ & Hfz & Hvi & _).
    revert Hwfz. induction from_zones as [| z r IH]; intro Hwfz'; simpl; [reflexivity |].
    inversion Hwfz' as [| ? ? Hwz Hr]; subst.
    rewrite tz_intersects_hc_eq by (assumption || exact (proj1 (proj2 Hpre))).
    rewrite (IH Hr). reflexivity. }
  rewrite Hex_d, Hex_c, ts_intersects_hc_eq by assumption.
  destruct Hh as (Hiz & Hfz & Hvi & _), Hcur as (Hcd & Hcc & _).
  rewrite !tz_join_hc_eq by assumption. reflexivity.
Qed.

Theorem mt_assign_hc_eq : forall h postdom cur lv exp_deps st,
  wf_taint_hc_hooks h -> wf_multi st -> wf_lval_info lv -> wf_deps exp_deps ->
  mt_assign_hc h postdom cur lv exp_deps st = mt_assign postdom cur lv exp_deps st.
Proof.
  intros h postdom cur lv exp_deps [| m] Hh Hwf Hlv Hwd; [reflexivity |].
  unfold mt_assign_hc, mt_assign. f_equal.
  destruct Hwf as [Hm Hf].
  assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
  apply wf_ptree_canonical; [apply wf_pt_map_hc; assumption | apply wf_pt_map; exact Hm |].
  intro k. rewrite pt_find_map_hc, pt_find_map by assumption.
  destruct (pt_find k m) as [s |] eqn:E; simpl; [| reflexivity].
  f_equal. apply ts_assign_hc_eq; [exact Hh | exact (proj2 (Hf k s E)) | exact Hlv | exact Hwd].
Qed.

Theorem mt_assume_hc_eq : forall h postdom cur exp_zone st,
  wf_taint_hc_hooks h -> wf_multi st -> wf_tzone exp_zone ->
  mt_assume_hc h postdom cur exp_zone st = mt_assume postdom cur exp_zone st.
Proof.
  intros h postdom cur exp_zone [| m] Hh Hwf Hwz; [reflexivity |].
  unfold mt_assume_hc, mt_assume. f_equal.
  destruct Hwf as [Hm Hf].
  assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
  apply wf_ptree_canonical; [apply wf_pt_map_hc; assumption | apply wf_pt_map; exact Hm |].
  intro k. rewrite pt_find_map_hc, pt_find_map by assumption.
  destruct (pt_find k m) as [s |] eqn:E; simpl; [| reflexivity].
  f_equal. apply ts_assume_hc_eq; [exact Hh | exact (proj2 (Hf k s E)) | exact Hwz].
Qed.

Theorem mt_start_call_hc_eq : forall h postdom call_stmt callee_zone args st,
  wf_taint_hc_hooks h -> wf_multi st -> wf_tzone callee_zone ->
  Forall (fun a => wf_tzone (fst a) /\ wf_deps (snd a)) args ->
  mt_start_call_hc h postdom call_stmt callee_zone args st =
  mt_start_call postdom call_stmt callee_zone args st.
Proof.
  intros h postdom call_stmt callee_zone args [| m] Hh Hwf Hcz Hargs; [reflexivity |].
  unfold mt_start_call_hc, mt_start_call. f_equal.
  destruct Hwf as [Hm Hf].
  assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
  apply wf_ptree_canonical; [apply wf_pt_map_hc; assumption | apply wf_pt_map; exact Hm |].
  intro k. rewrite pt_find_map_hc, pt_find_map by assumption.
  destruct (pt_find k m) as [s |] eqn:E; simpl; [| reflexivity].
  f_equal. apply ts_start_call_hc_eq; [exact Hh | exact (proj2 (Hf k s E)) | exact Hcz | exact Hargs].
Qed.

Theorem mt_finalize_call_hc_eq : forall h pre post,
  wf_taint_hc_hooks h -> wf_multi pre -> wf_multi post ->
  mt_finalize_call_hc h pre post = mt_finalize_call pre post.
Proof.
  intros h [| m1] [| m2] Hh H1 H2; try reflexivity.
  unfold mt_finalize_call_hc, mt_finalize_call, mt_merge_opt. f_equal.
  destruct H1 as [Hm1 _], H2 as [Hm2 _].
  assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
  destruct (mt_merge_opt_hc_spec (thc_intern_mt h)
              (fun _ s1 s2 => let s := ts_finalize_call s1 s2 in if ts_is_empty s then None else Some s)
              (fun _ s1 => let s := ts_finalize_call s1 ts_empty in if ts_is_empty s then None else Some s)
              (fun _ s2 => let s := ts_finalize_call ts_empty s2 in if ts_is_empty s then None else Some s)
              m1 m2 Him Hm1 Hm2) as [Hwa Hfa].
  destruct (mt_merge_opt_hc_spec (fun x => x)
              (fun _ s1 s2 => let s := ts_finalize_call s1 s2 in if ts_is_empty s then None else Some s)
              (fun _ s1 => let s := ts_finalize_call s1 ts_empty in if ts_is_empty s then None else Some s)
              (fun _ s2 => let s := ts_finalize_call ts_empty s2 in if ts_is_empty s then None else Some s)
              m1 m2 (fun _ => eq_refl) Hm1 Hm2) as [Hwb Hfb].
  apply wf_ptree_canonical; [exact Hwa | exact Hwb |].
  intro k. rewrite Hfa, Hfb. reflexivity.
Qed.

Theorem mt_start_recursive_call_hc_eq : forall h postdom call_stmt callee_zone subst args st,
  wf_taint_hc_hooks h -> wf_multi st -> wf_tzone callee_zone ->
  Forall (fun a => wf_tzone (fst a) /\ wf_deps (snd a)) args ->
  mt_start_recursive_call_hc h postdom call_stmt callee_zone subst args st =
  mt_start_recursive_call postdom call_stmt callee_zone subst args st.
Proof.
  intros h postdom call_stmt callee_zone subst args [| m] Hh Hwf Hcz Hargs; [reflexivity |].
  unfold mt_start_recursive_call_hc, mt_start_recursive_call. f_equal.
  destruct Hwf as [Hm Hf].
  assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
  apply wf_ptree_canonical; [apply wf_pt_map_hc; assumption | apply wf_pt_map; exact Hm |].
  intro k. rewrite pt_find_map_hc, pt_find_map by assumption.
  destruct (pt_find k m) as [s |] eqn:E; simpl; [| reflexivity].
  f_equal. apply ts_start_recursive_call_hc_eq; [exact Hh | exact (proj2 (Hf k s E)) | exact Hcz | exact Hargs].
Qed.

Theorem mt_finalize_recursive_call_hc_eq : forall h subst withdrawal pre post,
  wf_taint_hc_hooks h -> wf_multi pre -> wf_multi post ->
  mt_finalize_recursive_call_hc h subst withdrawal pre post =
  mt_finalize_recursive_call subst withdrawal pre post.
Proof.
  intros h subst withdrawal [| m1] [| m2] Hh H1 H2; try reflexivity.
  unfold mt_finalize_recursive_call_hc, mt_finalize_recursive_call, mt_merge_opt. f_equal.
  destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
  assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
  destruct (mt_merge_opt_hc_spec (thc_intern_mt h)
              (fun _ s1 s2 => let s := ts_finalize_recursive_call_hc h subst withdrawal s1 s2 in if ts_is_empty s then None else Some s)
              (fun _ s1 => let s := ts_finalize_recursive_call_hc h subst withdrawal s1 ts_empty in if ts_is_empty s then None else Some s)
              (fun _ s2 => let s := ts_finalize_recursive_call_hc h subst withdrawal ts_empty s2 in if ts_is_empty s then None else Some s)
              m1 m2 Him Hm1 Hm2) as [Hwa Hfa].
  destruct (mt_merge_opt_hc_spec (fun x => x)
              (fun _ s1 s2 => let s := ts_finalize_recursive_call subst withdrawal s1 s2 in if ts_is_empty s then None else Some s)
              (fun _ s1 => let s := ts_finalize_recursive_call subst withdrawal s1 ts_empty in if ts_is_empty s then None else Some s)
              (fun _ s2 => let s := ts_finalize_recursive_call subst withdrawal ts_empty s2 in if ts_is_empty s then None else Some s)
              m1 m2 (fun _ => eq_refl) Hm1 Hm2) as [Hwb Hfb].
  apply wf_ptree_canonical; [exact Hwa | exact Hwb |].
  intro k. rewrite Hfa, Hfb.
  destruct (pt_find k m1) as [s1 |] eqn:E1, (pt_find k m2) as [s2 |] eqn:E2; try reflexivity.
  - rewrite ts_finalize_recursive_call_hc_eq by (exact Hh || exact (proj2 (Hf1 _ _ E1)) || exact (proj2 (Hf2 _ _ E2))). reflexivity.
  - rewrite ts_finalize_recursive_call_hc_eq by (exact Hh || exact (proj2 (Hf1 _ _ E1)) || exact ts_empty_wf). reflexivity.
  - rewrite ts_finalize_recursive_call_hc_eq by (exact Hh || exact ts_empty_wf || exact (proj2 (Hf2 _ _ E2))). reflexivity.
Qed.

Theorem mt_acsl_taint_hc_eq : forall h namespaces kind over_z st,
  wf_taint_hc_hooks h -> wf_multi st -> wf_tzone over_z ->
  mt_acsl_taint_hc h namespaces kind over_z st = mt_acsl_taint namespaces kind over_z st.
Proof.
  intros h namespaces kind over_z [| m] Hh Hwf Hoz; [reflexivity |].
  unfold mt_acsl_taint_hc, mt_acsl_taint. f_equal.
  assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
  revert m Hwf.
  induction namespaces as [| ns r IH]; intros m Hwf; simpl; [reflexivity |].
  destruct (Z.leb_spec 0 ns) as [Hns | _]; [| apply IH; exact Hwf].
  assert (Heq_cur : ts_acsl_taint_hc h kind over_z (mt_find_or_empty ns m) =
                    ts_acsl_taint kind over_z (mt_find_or_empty ns m)).
  { apply ts_acsl_taint_hc_eq; [exact Hh | apply wf_multi_find_or_empty; exact Hwf | exact Hoz]. }
  rewrite Heq_cur.
  assert (Heq_m : pt_add_hc (thc_intern_mt h) ns (ts_acsl_taint kind over_z (mt_find_or_empty ns m)) m =
                  pt_add ns (ts_acsl_taint kind over_z (mt_find_or_empty ns m)) m).
  { apply wf_ptree_canonical; [apply wf_pt_add_hc; [exact Him | exact (proj1 Hwf)]
                              | apply wf_pt_add; exact (proj1 Hwf) |].
    intro k. rewrite pt_find_add_hc, pt_find_add by (assumption || exact (proj1 Hwf)). reflexivity. }
  rewrite Heq_m. apply IH.
  split; [apply wf_pt_add; exact (proj1 Hwf) |].
  intros k ts Hk. rewrite pt_find_add in Hk by exact (proj1 Hwf).
  destruct (Z.eqb_spec k ns) as [-> | _].
  - inversion Hk; subst ts. split; [exact Hns |].
    apply ts_acsl_taint_wf; [apply wf_multi_find_or_empty; exact Hwf | exact Hoz].
  - exact (proj2 Hwf k ts Hk).
Qed.

Theorem mt_acsl_untaint_hc_eq : forall h namespaces kind under_z st,
  wf_taint_hc_hooks h -> wf_multi st -> wf_tzone under_z ->
  mt_acsl_untaint_hc h namespaces kind under_z st = mt_acsl_untaint namespaces kind under_z st.
Proof.
  intros h namespaces kind under_z [| m] Hh Hwf Huz; [reflexivity |].
  unfold mt_acsl_untaint_hc, mt_acsl_untaint. f_equal.
  destruct Hwf as [Hm Hf].
  assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
  apply wf_ptree_canonical; [apply wf_pt_mapi_hc; assumption | apply wf_pt_mapi; exact Hm |].
  intro k. rewrite pt_find_mapi_hc, pt_find_mapi by assumption.
  destruct (pt_find k m) as [s |] eqn:E; simpl; [| reflexivity].
  destruct (existsb (Z.eqb k) namespaces); [| reflexivity].
  f_equal. apply ts_acsl_untaint_hc_eq; [exact Hh | exact (proj2 (Hf k s E)) | exact Huz].
Qed.

Theorem mt_logic_assign_hc_eq : forall h from_zones lhs_indirect dst_zone pre_st cur_st,
  wf_taint_hc_hooks h -> wf_multi pre_st -> wf_multi cur_st ->
  Forall wf_tzone from_zones -> wf_tzone lhs_indirect -> wf_tzone dst_zone ->
  mt_logic_assign_hc h from_zones lhs_indirect dst_zone pre_st cur_st =
  mt_logic_assign from_zones lhs_indirect dst_zone pre_st cur_st.
Proof.
  intros h from_zones lhs_indirect dst_zone [| m_pre] [| m_cur] Hh Hpre Hcur Hwfz Hlhs Hdst;
    try reflexivity.
  unfold mt_logic_assign_hc, mt_logic_assign, mt_merge_opt. f_equal.
  destruct Hpre as [Hmp Hfp], Hcur as [Hmc Hfc].
  assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
  destruct (mt_merge_opt_hc_spec (thc_intern_mt h)
              (fun _ s_cur s_pre => Some (ts_logic_assign_hc h from_zones lhs_indirect dst_zone s_pre s_cur))
              (fun _ s_cur => Some (ts_logic_assign_hc h from_zones lhs_indirect dst_zone ts_empty s_cur))
              (fun _ s_pre => let s := ts_logic_assign_hc h from_zones lhs_indirect dst_zone s_pre ts_empty in if ts_is_empty s then None else Some s)
              m_cur m_pre Him Hmc Hmp) as [Hwa Hfa].
  destruct (mt_merge_opt_hc_spec (fun x => x)
              (fun _ s_cur s_pre => Some (ts_logic_assign from_zones lhs_indirect dst_zone s_pre s_cur))
              (fun _ s_cur => Some (ts_logic_assign from_zones lhs_indirect dst_zone ts_empty s_cur))
              (fun _ s_pre => let s := ts_logic_assign from_zones lhs_indirect dst_zone s_pre ts_empty in if ts_is_empty s then None else Some s)
              m_cur m_pre (fun _ => eq_refl) Hmc Hmp) as [Hwb Hfb].
  apply wf_ptree_canonical; [exact Hwa | exact Hwb |].
  intro k. rewrite Hfa, Hfb.
  destruct (pt_find k m_cur) as [sc |] eqn:Ec, (pt_find k m_pre) as [sp |] eqn:Ep; try reflexivity.
  - f_equal. apply ts_logic_assign_hc_eq;
      [exact Hh | exact (proj2 (Hfp k sp Ep)) | exact (proj2 (Hfc k sc Ec)) | exact Hwfz | exact Hlhs | exact Hdst].
  - f_equal. apply ts_logic_assign_hc_eq;
      [exact Hh | exact ts_empty_wf | exact (proj2 (Hfc k sc Ec)) | exact Hwfz | exact Hlhs | exact Hdst].
  - rewrite ts_logic_assign_hc_eq by (exact Hh || exact (proj2 (Hfp k sp Ep)) || exact ts_empty_wf || assumption).
    reflexivity.
Qed.

Theorem mt_leave_scope_hc_eq : forall h is_rec vars st,
  wf_taint_hc_hooks h -> wf_multi st ->
  mt_leave_scope_hc h is_rec vars st = mt_leave_scope is_rec vars st.
Proof.
  intros h [|] vars st Hh Hwf; [reflexivity | apply mt_remove_bases_hc_eq; assumption].
Qed.

Theorem mt_auto_taint_buf_hc_eq : forall h env ns buf_bases st,
  wf_taint_hc_hooks h -> wf_multi st ->
  mt_auto_taint_buf_hc h env ns buf_bases st = mt_auto_taint_buf env ns buf_bases st.
Proof.
  intros h env ns buf_bases st Hh Hwf.
  unfold mt_auto_taint_buf_hc, mt_auto_taint_buf.
  destruct (existsb (fun b => b <? 0) buf_bases).
  - apply mt_acsl_taint_hc_eq; [exact Hh | exact Hwf | apply tz_top_wf].
  - destruct Hh as (Hiz & Hrest).
    rewrite tz_of_bases_hc_eq by exact Hiz.
    apply mt_acsl_taint_hc_eq; [split; [exact Hiz | exact Hrest] | exact Hwf | apply tz_of_bases_wf].
Qed.

(** ========================================================================= *)
(** Section 2: Representation-independent accessors & secure-flow warnings    *)
(** ========================================================================= *)

(** Active assume-statement lists across all namespaces (used by the #48
    engine drop-in overlay without exposing internal Patricia nodes). *)
Definition mt_all_assumes (st : multi_taint_state) : list (list stmt_id) :=
  match st with
  | MTTop => []
  | MTMap m => map (fun kv => ss_elements (ts_assumes (snd kv))) (pt_to_list m)
  end.

Definition mt_bindings (st : multi_taint_state) : option (list (taint_ns * single_taint_state)) :=
  match st with
  | MTTop => None
  | MTMap m => Some (pt_to_list m)
  end.

Definition mt_find_ns (ns : taint_ns) (st : multi_taint_state) : single_taint_state :=
  match st with
  | MTTop => ts_top
  | MTMap m => mt_find_or_empty ns m
  end.

(** Secure-flow interference flags for an assignment into a public zone
    [pub_z]: returns [(data_interference, ctrl_interference)] in [ns_private],
    mirroring [ts_assign_aux] exactly. *)
Definition mt_assign_interference_hc (h : taint_hc_hooks)
  (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (pub_z : tzone) (lv : lval_info) (exp_deps : deps)
  (st : multi_taint_state) : bool * bool :=
  if tz_is_bottom pub_z then (false, false)
  else
    let priv := ts_filter_assumes_hc h postdom cur_stmt (mt_find_ns ns_private st) in
    let et := ts_eval_deps_hc h priv exp_deps in
    let data_tainted := et_data et in
    let ctrl_tainted :=
      ts_is_in_tainted_scope priv ||
      ts_intersects_hc h priv (lv_indirect lv) ||
      et_ctrl et in
    (data_tainted, ctrl_tainted).

Definition mt_assume_interference_hc (h : taint_hc_hooks)
  (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (exp_zone : tzone) (st : multi_taint_state) : bool :=
  let priv := ts_filter_assumes_hc h postdom cur_stmt (mt_find_ns ns_private st) in
  ts_intersects_hc h priv exp_zone.

Theorem mt_assign_interference_sound : forall h postdom cur pub_z lv exp_deps st,
  wf_taint_hc_hooks h -> wf_multi st -> wf_lval_info lv -> wf_deps exp_deps ->
  tz_is_bottom pub_z = false ->
  let priv := ts_filter_assumes postdom cur (mt_find_ns ns_private st) in
  let et := ts_eval_deps priv exp_deps in
  mt_assign_interference_hc h postdom cur pub_z lv exp_deps st =
  (et_data et, ts_is_in_tainted_scope priv || ts_intersects priv (lv_indirect lv) || et_ctrl et).
Proof.
  intros h postdom cur pub_z lv exp_deps st Hh Hst [Hvd Hvi] Hwd Hnb.
  unfold mt_assign_interference_hc. rewrite Hnb.
  assert (Hwp : wf_single (mt_find_ns ns_private st)).
  { destruct st; [apply ts_top_wf | apply wf_multi_find_or_empty; exact Hst]. }
  rewrite ts_filter_assumes_hc_eq by assumption.
  pose proof (ts_filter_assumes_wf postdom cur _ Hwp) as Hwp1.
  rewrite ts_eval_deps_hc_eq by assumption.
  rewrite ts_intersects_hc_eq by assumption.
  reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: Logic-assign dependency fold (#45/#46) & auto-taint algebra    *)
(** ========================================================================= *)

Inductive logic_dep_item : Type :=
| LDAddress
| LDDirect (z : tzone)
| LDIndirect (z : tzone).

Fixpoint collect_logic_deps_hc (h : taint_hc_hooks)
  (items : list logic_dep_item) (from_acc : list tzone) (ind_acc : tzone)
  : list tzone * tzone :=
  match items with
  | [] => (from_acc, ind_acc)
  | LDAddress :: rest => collect_logic_deps_hc h rest from_acc ind_acc
  | LDDirect z :: rest => collect_logic_deps_hc h rest (z :: from_acc) ind_acc
  | LDIndirect z :: rest =>
      collect_logic_deps_hc h rest from_acc
        (tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) ind_acc z)
  end.

Definition mt_logic_assign_deps_hc (h : taint_hc_hooks)
  (items : list logic_dep_item) (lhs_indirect_opt : option tzone)
  (dst_zone : tzone) (pre_st cur_st : multi_taint_state) : multi_taint_state :=
  let lhs_init := match lhs_indirect_opt with Some z => z | None => tz_bottom end in
  let '(from_zones, lhs_indirect) := collect_logic_deps_hc h items [] lhs_init in
  mt_logic_assign_hc h from_zones lhs_indirect dst_zone pre_st cur_st.

Lemma collect_logic_deps_wf : forall h items from_acc ind_acc,
  wf_taint_hc_hooks h ->
  Forall wf_tzone from_acc -> wf_tzone ind_acc ->
  Forall (fun it => match it with LDAddress => True | LDDirect z | LDIndirect z => wf_tzone z end) items ->
  let '(fz, iz) := collect_logic_deps_hc h items from_acc ind_acc in
  Forall wf_tzone fz /\ wf_tzone iz.
Proof.
  intros h items. induction items as [| it r IH]; intros fa ia Hh Hfa Hia Hitems; simpl.
  - split; assumption.
  - inversion Hitems as [| ? ? Hit Hr]; subst.
    destruct it as [| z | z].
    + apply IH; assumption.
    + apply IH; [exact Hh | constructor; assumption | exact Hia | exact Hr].
    + pose proof Hh as (Hiz & Hfz & Hvi & _).
      rewrite tz_join_hc_eq by assumption.
      apply IH; [exact Hh | exact Hfa | apply tz_join_wf; assumption | exact Hr].
Qed.

Theorem mt_logic_assign_deps_hc_wf : forall h items lhs_opt dst pre_st cur_st,
  wf_taint_hc_hooks h -> wf_multi pre_st -> wf_multi cur_st ->
  (match lhs_opt with Some z => wf_tzone z | None => True end) ->
  wf_tzone dst ->
  Forall (fun it => match it with LDAddress => True | LDDirect z | LDIndirect z => wf_tzone z end) items ->
  wf_multi (mt_logic_assign_deps_hc h items lhs_opt dst pre_st cur_st).
Proof.
  intros h items lhs_opt dst pre_st cur_st Hh Hpre Hcur Hlhs Hdst Hitems.
  unfold mt_logic_assign_deps_hc.
  set (lhs_init := match lhs_opt with Some z => z | None => tz_bottom end).
  assert (Hli : wf_tzone lhs_init) by (destruct lhs_opt; [exact Hlhs | apply tz_bottom_wf]).
  pose proof (collect_logic_deps_wf h items [] lhs_init Hh (Forall_nil _) Hli Hitems) as Hcol.
  destruct (collect_logic_deps_hc h items [] lhs_init) as [fz iz].
  destruct Hcol as [Hwfz Hwiz].
  rewrite mt_logic_assign_hc_eq by assumption.
  destruct pre_st as [| mp], cur_st as [| mc]; simpl; try exact I.
  destruct Hpre as [Hmp Hfp], Hcur as [Hmc Hfc].
  unfold mt_merge_opt.
  destruct (mt_merge_opt_hc_spec (fun x => x)
              (fun _ s_cur s_pre => Some (ts_logic_assign fz iz dst s_pre s_cur))
              (fun _ s_cur => Some (ts_logic_assign fz iz dst ts_empty s_cur))
              (fun _ s_pre => let s := ts_logic_assign fz iz dst s_pre ts_empty in if ts_is_empty s then None else Some s)
              mc mp (fun _ => eq_refl) Hmc Hmp) as [Hwf Hfind].
  split; [exact Hwf |].
  intros ns ts H. rewrite Hfind in H. cbv zeta in H.
  destruct (pt_find ns mc) as [sc |] eqn:Ec, (pt_find ns mp) as [sp |] eqn:Ep; try discriminate.
  - inversion H; subst ts. destruct (Hfc _ _ Ec). split; [assumption | apply ts_logic_assign_wf; assumption].
  - inversion H; subst ts. destruct (Hfc _ _ Ec). split; [assumption | apply ts_logic_assign_wf; assumption].
  - destruct (ts_is_empty (ts_logic_assign fz iz dst sp ts_empty)); [discriminate |].
    inversion H; subst ts. destruct (Hfp _ _ Ep).
    split; [assumption | apply ts_logic_assign_wf; [apply ts_empty_wf | exact Hdst]].
Qed.

(** Auto-taint target algebra (#47). *)
Inductive auto_target : Type :=
| AutoNone
| AutoTop
| AutoBases (bs : list base_id).

Definition join_auto_target (t1 t2 : auto_target) : auto_target :=
  match t1, t2 with
  | AutoNone, t | t, AutoNone => t
  | AutoTop, _ | _, AutoTop => AutoTop
  | AutoBases b1, AutoBases b2 => AutoBases (b1 ++ b2)
  end.

Definition mt_apply_auto_taint_hc (h : taint_hc_hooks) (env : model_env)
  (ns : taint_ns) (tgt : auto_target) (st : multi_taint_state) : multi_taint_state :=
  match tgt with
  | AutoNone => st
  | AutoTop => mt_acsl_taint_hc h [ns] ATDirect tz_top st
  | AutoBases bs => mt_auto_taint_buf_hc h env ns bs st
  end.

Theorem join_auto_target_assoc : forall t1 t2 t3,
  join_auto_target (join_auto_target t1 t2) t3 = join_auto_target t1 (join_auto_target t2 t3).
Proof.
  intros [| | b1] [| | b2] [| | b3]; simpl; try reflexivity.
  rewrite app_assoc. reflexivity.
Qed.

Theorem mt_apply_auto_taint_hc_wf : forall h env ns tgt st,
  wf_taint_hc_hooks h -> wf_multi st ->
  wf_multi (mt_apply_auto_taint_hc h env ns tgt st).
Proof.
  intros h env ns [| | bs] st Hh Hwf; simpl.
  - exact Hwf.
  - rewrite mt_acsl_taint_hc_eq by (assumption || apply tz_top_wf).
    destruct st as [| m]; [exact I |].
    simpl. destruct (Z.leb_spec 0 ns) as [Hns | _]; [| exact Hwf].
    destruct Hwf as [Hm Hf]. split; [apply wf_pt_add; exact Hm |].
    intros k ts Hk. rewrite pt_find_add in Hk by exact Hm.
    destruct (Z.eqb_spec k ns) as [-> | _].
    + inversion Hk; subst ts. split; [exact Hns |].
      exact (ts_acsl_taint_wf ATDirect tz_top _ (wf_multi_find_or_empty m ns (conj Hm Hf)) tz_top_wf).
    + exact (Hf k ts Hk).
  - rewrite mt_auto_taint_buf_hc_eq by assumption.
    apply mt_auto_taint_buf_wf. exact Hwf.
Qed.

(** ========================================================================= *)
(** Section 4: Verified ACSL [\tainted*] 3-valued predicate engine            *)
(** ========================================================================= *)

Inductive taint_truth : Type :=
| TTrue
| TFalse
| TUnknown.

Definition inv_taint_truth (t : taint_truth) : taint_truth :=
  match t with
  | TTrue => TFalse
  | TFalse => TTrue
  | TUnknown => TUnknown
  end.

Inductive taint_pred : Type :=
| TPTrue
| TPFalse
| TPUnknown
| TPNot (p : taint_pred)
| TPAnd (p1 p2 : taint_pred)
| TPOr (p1 p2 : taint_pred)
| TPLeaf (positive : bool) (namespaces : list taint_ns) (kind : acsl_taint_kind)
         (over_z under_z : tzone).

Definition eval_taint_leaf_hc (h : taint_hc_hooks) (st : multi_taint_state)
  (positive : bool) (namespaces : list taint_ns) (kind : acsl_taint_kind)
  (over_z : tzone) : taint_truth :=
  let raw :=
    match st with
    | MTTop => TUnknown
    | MTMap m =>
        let hits :=
          existsb
            (fun ns =>
               let ts := mt_find_or_empty ns m in
               match kind with
               | ATDirect => tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_data ts)
               | ATIndirect => tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_control ts)
               | ATBoth =>
                   tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_data ts) ||
                   tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_control ts)
               end)
            namespaces in
        if hits then TUnknown else TFalse
    end in
  if positive then raw else inv_taint_truth raw.

Fixpoint eval_taint_pred_hc (h : taint_hc_hooks) (st : multi_taint_state)
  (p : taint_pred) : taint_truth :=
  match p with
  | TPTrue => TTrue
  | TPFalse => TFalse
  | TPUnknown => TUnknown
  | TPNot p1 => inv_taint_truth (eval_taint_pred_hc h st p1)
  | TPAnd p1 p2 =>
      match eval_taint_pred_hc h st p1, eval_taint_pred_hc h st p2 with
      | TTrue, TTrue => TTrue
      | TFalse, _ | _, TFalse => TFalse
      | _, _ => TUnknown
      end
  | TPOr p1 p2 =>
      match eval_taint_pred_hc h st p1, eval_taint_pred_hc h st p2 with
      | TTrue, _ | _, TTrue => TTrue
      | TFalse, TFalse => TFalse
      | _, _ => TUnknown
      end
  | TPLeaf pos ns kind over_z _ => eval_taint_leaf_hc h st pos ns kind over_z
  end.

Fixpoint reduce_taint_pred_hc (h : taint_hc_hooks) (pos : bool)
  (p : taint_pred) (st : multi_taint_state) : multi_taint_state :=
  match pos, p with
  | true, TPAnd p1 p2 | false, TPOr p1 p2 =>
      reduce_taint_pred_hc h pos p2 (reduce_taint_pred_hc h pos p1 st)
  | true, TPOr p1 p2 | false, TPAnd p1 p2 =>
      mt_join_hc h (reduce_taint_pred_hc h pos p1 st) (reduce_taint_pred_hc h pos p2 st)
  | _, TPNot p1 =>
      reduce_taint_pred_hc h (negb pos) p1 st
  | _, TPLeaf leaf_pos ns kind over_z under_z =>
      let eff_pos := Bool.eqb pos leaf_pos in
      if eff_pos then mt_acsl_taint_hc h ns kind over_z st
      else mt_acsl_untaint_hc h ns kind under_z st
  | _, _ => st
  end.

Fixpoint wf_taint_pred (p : taint_pred) : Prop :=
  match p with
  | TPTrue | TPFalse | TPUnknown => True
  | TPNot p1 => wf_taint_pred p1
  | TPAnd p1 p2 | TPOr p1 p2 => wf_taint_pred p1 /\ wf_taint_pred p2
  | TPLeaf _ _ _ oz uz => wf_tzone oz /\ wf_tzone uz
  end.

Theorem eval_taint_leaf_sound : forall Val env h st ns namespaces kind over_z
  (m1 m2 : base_id -> Z -> Val) prov cd b p,
  wf_taint_hc_hooks h -> wf_multi st -> wf_tzone over_z ->
  In ns namespaces ->
  gamma_multi_prov env ns st m1 m2 prov cd ->
  0 <= b -> in_range env b p -> gamma_tzone over_z b p ->
  eval_taint_leaf_hc h st true namespaces kind over_z = TFalse ->
  match kind with
  | ATDirect => prov b p <> Direct
  | ATIndirect => prov b p = Indirect -> gamma_tzone (ts_data (mt_find_ns ns st)) b p
  | ATBoth => m1 b p = m2 b p
  end.
Proof.
  intros Val env h [| m] ns namespaces kind over_z m1 m2 prov cd b p
    Hh Hwf Hoz Hin Hg Hb Hr Hgz Heval; [discriminate |].
  unfold eval_taint_leaf_hc in Heval; simpl in Heval.
  match goal with
  | H : (if ?c then TUnknown else TFalse) = TFalse |- _ => destruct c eqn:Ehits; [discriminate |]
  end.
  assert (Hns_f :
    match kind with
    | ATDirect => tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_data (mt_find_or_empty ns m))
    | ATIndirect => tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_control (mt_find_or_empty ns m))
    | ATBoth =>
        tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_data (mt_find_or_empty ns m)) ||
        tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_control (mt_find_or_empty ns m))
    end = false).
  { destruct (match kind with
              | ATDirect => tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_data (mt_find_or_empty ns m))
              | ATIndirect => tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_control (mt_find_or_empty ns m))
              | ATBoth =>
                  tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_data (mt_find_or_empty ns m)) ||
                  tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_control (mt_find_or_empty ns m))
              end) eqn:E; [| reflexivity].
    exfalso. assert (Ht : existsb (fun n => match kind with
              | ATDirect => tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_data (mt_find_or_empty n m))
              | ATIndirect => tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_control (mt_find_or_empty n m))
              | ATBoth =>
                  tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_data (mt_find_or_empty n m)) ||
                  tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) over_z (ts_control (mt_find_or_empty n m))
              end) namespaces = true) by (apply existsb_exists; exists ns; split; assumption).
    congruence. }
  pose proof (wf_multi_find_or_empty m ns Hwf) as (Htd & Htc & _).
  destruct Hh as (_ & Hfz & Hvi & _).
  destruct Hg as (Hcons & Hprov & _). destruct (Hprov b p Hb Hr) as [Hpd Hpc].
  destruct kind.
  - apply orb_false_iff in Hns_f as [Hdf Hcf].
    rewrite tz_intersects_hc_eq in Hdf by assumption.
    rewrite tz_intersects_hc_eq in Hcf by assumption.
    destruct (prov b p) eqn:Ep.
    + apply Hcons; assumption.
    + exfalso. destruct (Hpc eq_refl) as [Hz | Hz].
      * pose proof (tz_intersects_sound _ _ Hoz Htd (ex_intro _ b (ex_intro _ p (conj Hgz Hz)))). congruence.
      * pose proof (tz_intersects_sound _ _ Hoz Htc (ex_intro _ b (ex_intro _ p (conj Hgz Hz)))). congruence.
    + exfalso. pose proof (Hpd eq_refl) as Hz.
      pose proof (tz_intersects_sound _ _ Hoz Htd (ex_intro _ b (ex_intro _ p (conj Hgz Hz)))). congruence.
  - rewrite tz_intersects_hc_eq in Hns_f by assumption.
    intro Ep. pose proof (Hpd Ep) as Hz.
    pose proof (tz_intersects_sound _ _ Hoz Htd (ex_intro _ b (ex_intro _ p (conj Hgz Hz)))). congruence.
  - rewrite tz_intersects_hc_eq in Hns_f by assumption.
    intro Ep. destruct (Hpc Ep) as [Hz | Hz]; [exact Hz |].
    exfalso. pose proof (tz_intersects_sound _ _ Hoz Htc (ex_intro _ b (ex_intro _ p (conj Hgz Hz)))). congruence.
Qed.

Theorem reduce_taint_pred_hc_wf : forall h p pos st,
  wf_taint_hc_hooks h -> wf_taint_pred p -> wf_multi st ->
  wf_multi (reduce_taint_pred_hc h pos p st).
Proof.
  intros h p.
  induction p as [| | | p1 IH1 | p1 IH1 p2 IH2 | p1 IH1 p2 IH2 | positive namespaces kind over_z under_z];
    intros pos st Hh Hp Hst; simpl in *; try (destruct pos; exact Hst).
  - destruct pos; apply IH1; assumption.
  - destruct Hp as [Hp1 Hp2]. destruct pos.
    + apply IH2; [exact Hh | exact Hp2 | apply IH1; assumption].
    + rewrite mt_join_hc_eq; [apply mt_join_wf; [apply IH1 | apply IH2]; assumption | exact Hh | apply IH1; assumption | apply IH2; assumption].
  - destruct Hp as [Hp1 Hp2]. destruct pos.
    + rewrite mt_join_hc_eq; [apply mt_join_wf; [apply IH1 | apply IH2]; assumption | exact Hh | apply IH1; assumption | apply IH2; assumption].
    + apply IH2; [exact Hh | exact Hp2 | apply IH1; assumption].
  - destruct Hp as [Hoz Huz].
    assert (Htaint : wf_multi (mt_acsl_taint_hc h namespaces kind over_z st)).
    { rewrite mt_acsl_taint_hc_eq by assumption.
      destruct st as [| m]; [exact I |].
      unfold mt_acsl_taint.
      assert (Hgen : forall l m0,
                wf_multi (MTMap m0) ->
                wf_multi (MTMap (fold_left (fun acc ns =>
                                               if 0 <=? ns then pt_add ns (ts_acsl_taint kind over_z (mt_find_or_empty ns acc)) acc
                                               else acc) l m0))).
      { induction l as [| n r IH]; intros m0 Hm0; simpl; [exact Hm0 |].
        destruct (Z.leb_spec 0 n) as [Hn | _]; [| apply IH; exact Hm0].
        apply IH. split; [apply wf_pt_add; exact (proj1 Hm0) |].
        intros k ts Hk. rewrite pt_find_add in Hk by exact (proj1 Hm0).
        destruct (Z.eqb_spec k n) as [-> | _].
        - inversion Hk; subst ts. split; [exact Hn |].
          apply ts_acsl_taint_wf; [apply wf_multi_find_or_empty; exact Hm0 | exact Hoz].
        - exact (proj2 Hm0 k ts Hk). }
      apply Hgen. exact Hst. }
    assert (Huntaint : wf_multi (mt_acsl_untaint_hc h namespaces kind under_z st)).
    { rewrite mt_acsl_untaint_hc_eq by assumption.
      destruct st as [| m]; [exact I |].
      destruct Hst as [Hm Hf]. split; [apply wf_pt_mapi; exact Hm |].
      intros k ts Hk. rewrite pt_find_mapi in Hk by exact Hm.
      destruct (pt_find k m) as [s |] eqn:E; simpl in Hk; [| discriminate].
      inversion Hk; subst ts. destruct (Hf k s E) as [Hns Hws].
      split; [exact Hns |].
      destruct (existsb (Z.eqb k) namespaces); [apply ts_acsl_untaint_wf; assumption | exact Hws]. }
    destruct pos, positive; simpl; assumption.
Qed.

(** ========================================================================= *)
(** Section 5: Core-zone construction with hash-consing                       *)
(** ========================================================================= *)

Definition tzone_of_map_hc (intern : ptree int_intervals -> ptree int_intervals)
  (entries : list (base_id * int_intervals)) : tzone :=
  TZMap (fold_left
           (fun acc kv =>
              if (0 <=? fst kv) && negb (itv_is_bottom (snd kv))
              then pt_add_hc intern (fst kv) (snd kv) acc
              else acc)
           entries pt_empty).

Theorem tzone_of_map_hc_wf : forall intern entries,
  (forall x, intern x = x) ->
  Forall (fun kv => wf_itvs (snd kv)) entries ->
  wf_tzone (tzone_of_map_hc intern entries).
Proof.
  intros intern entries Hi Hfa. unfold tzone_of_map_hc.
  assert (Hgen : forall l acc,
            wf_tzone (TZMap acc) ->
            Forall (fun kv => wf_itvs (snd kv)) l ->
            wf_tzone (TZMap (fold_left
                               (fun a kv =>
                                  if (0 <=? fst kv) && negb (itv_is_bottom (snd kv))
                                  then pt_add_hc intern (fst kv) (snd kv) a
                                  else a) l acc))).
  { induction l as [| [b s] r IH]; intros acc Hacc Hl; simpl; [exact Hacc |].
    inversion Hl as [| ? ? Hs Hr]; subst. simpl in Hs.
    destruct (Z.leb_spec 0 b) as [Hb | _]; simpl; [| apply IH; assumption].
    destruct (itv_is_bottom s) eqn:Eb; simpl; [apply IH; assumption |].
    apply IH; [| exact Hr].
    destruct Hacc as [Ha Hf]. split; [apply wf_pt_add_hc; assumption |].
    intros k v Hk. rewrite pt_find_add_hc in Hk by assumption.
    destruct (Z.eqb_spec k b) as [-> | _].
    - inversion Hk; subst v. repeat split; [exact Hb | exact Hs | destruct s; simpl in Eb; congruence].
    - exact (Hf k v Hk). }
  apply Hgen; [apply tz_bottom_wf | exact Hfa].
Qed.
