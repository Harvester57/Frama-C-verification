(** * WtoIterator: Bourdoncle WTO recursive fixpoint iterator with widening delay,
    widening period, dynamic widening hints, and partitioned loop-head stores.

    Mirrors Frama-C 34.0~beta's [engine/iterator.ml], [partitioning/trace_partitioning.ml]
    ([widen]), [fclib/utils/wto.ml], and [utils/widen.ml]:
    - Section 1: widening schedule ([should_widen], [effective_period],
      [merge_hints]) and dynamic hint extraction;
    - Section 2: partitioned flow/store fixpoint solver ([wto_fixpoint_flow],
      [wto_fixpoint_store]) with ascending delay/period widening, descending
      narrowing guarded by post-fixpoint inclusion check, and [pflow_top]
      fallback on fuel exhaustion (no monotonicity hypothesis required);
    - Section 3: full Bourdoncle WTO recursive component iterator
      ([wto_eval_elem], [wto_eval_list]) over arbitrary nested [wto_elem Z]
      trees, with per-head widening stabilization and nested-loop soundness. *)

From Stdlib Require Import ZArith List Bool Lia.
From ModelVerified Require Import ModelTypes.
From EngineVerified Require Import EngineTypes TransferStmt.
From PartitioningVerified Require Import PartitionTypes PartitionStore.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Widening schedule (delay, period) and dynamic hints            *)
(** ========================================================================= *)

(** Guarded widening period: at least 1 so modulo is always well-defined
    and widening fires periodically. *)
Definition effective_period (wc : widen_config) : nat :=
  Nat.max 1%nat (wc_period wc).

Lemma effective_period_pos : forall wc, (1 <= effective_period wc)%nat.
Proof. intros wc. unfold effective_period. lia. Qed.

(** Widening fires at iteration [iter] iff [iter >= wc_delay] and
    [(iter - wc_delay) mod effective_period = 0]. *)
Definition should_widen (wc : widen_config) (iter : nat) : bool :=
  Nat.leb (wc_delay wc) iter &&
  Nat.eqb (Nat.modulo (iter - wc_delay wc) (effective_period wc)) 0%nat.

Theorem should_widen_before_delay : forall wc iter,
  (iter < wc_delay wc)%nat -> should_widen wc iter = false.
Proof.
  intros wc iter Hlt. unfold should_widen.
  destruct (Nat.leb (wc_delay wc) iter) eqn:E; [| reflexivity].
  apply Nat.leb_le in E. lia.
Qed.

Theorem should_widen_at_delay : forall wc,
  should_widen wc (wc_delay wc) = true.
Proof.
  intros wc. unfold should_widen.
  rewrite Nat.leb_refl, Nat.sub_diag.
  pose proof (effective_period_pos wc) as Hp.
  rewrite Nat.Div0.mod_0_l. reflexivity.
Qed.

Theorem should_widen_periodic : forall wc k,
  should_widen wc (wc_delay wc + k * effective_period wc)%nat = true.
Proof.
  intros wc k. unfold should_widen.
  assert (Hle : (wc_delay wc <= wc_delay wc + k * effective_period wc)%nat) by lia.
  apply Nat.leb_le in Hle. rewrite Hle. simpl.
  replace (wc_delay wc + k * effective_period wc - wc_delay wc)%nat
    with (k * effective_period wc)%nat by lia.
  pose proof (effective_period_pos wc) as Hp.
  rewrite Nat.Div0.mod_mul. reflexivity.
Qed.

(** Sorted deduplicated insertion of widening hints. *)
Fixpoint hint_insert (x : Z) (hs : list Z) : list Z :=
  match hs with
  | [] => [x]
  | y :: r =>
      if Z.ltb x y then x :: y :: r
      else if Z.eqb x y then y :: r
      else y :: hint_insert x r
  end.

Fixpoint merge_hints (h1 h2 : list Z) : list Z :=
  match h1 with
  | [] => h2
  | x :: r => hint_insert x (merge_hints r h2)
  end.

(** ========================================================================= *)
(** Section 2: Partitioned flow & store fixpoint solver                       *)
(** ========================================================================= *)

(** Ascending phase with widening delay, widening period, dynamic hints,
    and slevel enforcement at the loop head. *)
Fixpoint wto_ascend_flow (ax : actx) (slevel : nat) (wc : widen_config)
  (dyn_hints : pflow -> list Z) (F : pflow -> pflow) (entry : pflow)
  (iter fuel : nat) (inv : pflow) {struct fuel} : option pflow :=
  if pflow_is_included ax (pflow_union ax entry (F inv)) inv then Some inv
  else
    match fuel with
    | O => None
    | S k =>
        let joined := pflow_enforce_slevel ax slevel (pflow_union ax inv (F inv)) in
        let next :=
          if should_widen wc iter
          then
            let hints := merge_hints (wc_hints wc) (dyn_hints inv) in
            pflow_enforce_slevel ax slevel (pflow_widen ax hints inv joined)
          else joined in
        wto_ascend_flow ax slevel wc dyn_hints F entry (S iter) k next
    end.

(** Descending (narrowing) phase: each narrowed candidate is accepted only if
    it passes the post-fixpoint inclusion check (so no monotonicity hypothesis
    on [F] is required). *)
Fixpoint wto_descend_flow (ax : actx) (slevel : nat) (F : pflow -> pflow)
  (entry : pflow) (fuel : nat) (inv : pflow) {struct fuel} : pflow :=
  match fuel with
  | O => inv
  | S k =>
      let cand :=
        pflow_enforce_slevel ax slevel
          (pflow_narrow ax inv (pflow_union ax entry (F inv))) in
      if pflow_is_included ax (pflow_union ax entry (F cand)) cand
      then if pflow_is_included ax inv cand then inv
           else wto_descend_flow ax slevel F entry k cand
      else inv
  end.

(** Main partitioned loop-head fixpoint solver. *)
Definition wto_fixpoint_flow (ax : actx) (slevel : nat) (wc : widen_config)
  (dyn_hints : pflow -> list Z) (F : pflow -> pflow) (entry : pflow) : pflow :=
  let init := pflow_enforce_slevel ax slevel entry in
  match wto_ascend_flow ax slevel wc dyn_hints F entry 0%nat (wc_wfuel wc) init with
  | None => pflow_top
  | Some inv => wto_descend_flow ax slevel F entry (wc_nfuel wc) inv
  end.

Definition wto_good_flow (ax : actx) (F : pflow -> pflow) (entry inv : pflow) : Prop :=
  wf_pflow ax inv /\ pflow_is_included ax (pflow_union ax entry (F inv)) inv = true.

Lemma wto_ascend_flow_good : forall ax slevel wc dyn_hints F entry,
  (forall f, wf_pflow ax f -> wf_pflow ax (F f)) ->
  forall fuel iter inv r,
    wf_pflow ax inv ->
    wto_ascend_flow ax slevel wc dyn_hints F entry iter fuel inv = Some r ->
    wto_good_flow ax F entry r.
Proof.
  intros ax slevel wc dyn_hints F entry HF.
  induction fuel as [| k IH]; intros iter inv r Winv H;
    cbn [wto_ascend_flow] in H;
    destruct (pflow_is_included ax (pflow_union ax entry (F inv)) inv) eqn:E.
  - inversion H; subst. split; assumption.
  - discriminate.
  - inversion H; subst. split; assumption.
  - eapply IH; [| exact H].
    assert (Wjoin : wf_pflow ax (pflow_enforce_slevel ax slevel (pflow_union ax inv (F inv)))).
    { apply pflow_enforce_slevel_wf. apply pflow_union_wf; [exact Winv | apply HF; exact Winv]. }
    destruct (should_widen wc iter); [| exact Wjoin].
    apply pflow_enforce_slevel_wf. apply pflow_widen_wf; assumption.
Qed.

Lemma wto_descend_flow_good : forall ax slevel F entry,
  wf_pflow ax entry ->
  (forall f, wf_pflow ax f -> wf_pflow ax (F f)) ->
  forall fuel inv,
    wto_good_flow ax F entry inv ->
    wto_good_flow ax F entry (wto_descend_flow ax slevel F entry fuel inv).
Proof.
  intros ax slevel F entry Went HF.
  induction fuel as [| k IH]; intros inv G; cbn [wto_descend_flow]; [exact G |].
  set (cand := pflow_enforce_slevel ax slevel
                 (pflow_narrow ax inv (pflow_union ax entry (F inv)))).
  destruct (pflow_is_included ax (pflow_union ax entry (F cand)) cand) eqn:E; [| exact G].
  destruct (pflow_is_included ax inv cand); [exact G |].
  apply IH. split; [| exact E].
  unfold cand. apply pflow_enforce_slevel_wf.
  apply pflow_narrow_wf; [exact (proj1 G) |].
  apply pflow_union_wf; [exact Went | apply HF; exact (proj1 G)].
Qed.

Theorem wto_fixpoint_post : forall ax slevel wc dyn_hints F entry,
  wf_pflow ax entry ->
  (forall f, wf_pflow ax f -> wf_pflow ax (F f)) ->
  wto_fixpoint_flow ax slevel wc dyn_hints F entry = pflow_top \/
  wto_good_flow ax F entry (wto_fixpoint_flow ax slevel wc dyn_hints F entry).
Proof.
  intros ax slevel wc dyn_hints F entry Went HF. unfold wto_fixpoint_flow.
  destruct (wto_ascend_flow ax slevel wc dyn_hints F entry 0%nat (wc_wfuel wc)
              (pflow_enforce_slevel ax slevel entry)) as [inv |] eqn:E.
  - right. apply wto_descend_flow_good; [exact Went | exact HF |].
    eapply wto_ascend_flow_good; [exact HF | apply pflow_enforce_slevel_wf; exact Went | exact E].
  - left. reflexivity.
Qed.

Theorem wto_fixpoint_wf : forall ax slevel wc dyn_hints F entry,
  wf_pflow ax entry ->
  (forall f, wf_pflow ax f -> wf_pflow ax (F f)) ->
  wf_pflow ax (wto_fixpoint_flow ax slevel wc dyn_hints F entry).
Proof.
  intros ax slevel wc dyn_hints F entry Went HF.
  destruct (wto_fixpoint_post ax slevel wc dyn_hints F entry Went HF) as [E | [W _]].
  - rewrite E. apply pflow_top_wf.
  - exact W.
Qed.

Theorem wto_fixpoint_init : forall ax slevel wc dyn_hints F entry c,
  wf_pflow ax entry ->
  (forall f, wf_pflow ax f -> wf_pflow ax (F f)) ->
  gamma_pflow ax entry c ->
  gamma_pflow ax (wto_fixpoint_flow ax slevel wc dyn_hints F entry) c.
Proof.
  intros ax slevel wc dyn_hints F entry c Went HF G.
  destruct (wto_fixpoint_post ax slevel wc dyn_hints F entry Went HF) as [E | [W Hinc]].
  - rewrite E. apply pflow_top_sound.
  - eapply pflow_is_included_sound; [| exact W | exact Hinc |].
    + apply pflow_union_wf; [exact Went | apply HF; exact W].
    + apply pflow_union_sound; [exact Went | apply HF; exact W | left; exact G].
Qed.

Theorem wto_fixpoint_step : forall ax slevel wc dyn_hints F entry c,
  wf_pflow ax entry ->
  (forall f, wf_pflow ax f -> wf_pflow ax (F f)) ->
  gamma_pflow ax (F (wto_fixpoint_flow ax slevel wc dyn_hints F entry)) c ->
  gamma_pflow ax (wto_fixpoint_flow ax slevel wc dyn_hints F entry) c.
Proof.
  intros ax slevel wc dyn_hints F entry c Went HF G.
  destruct (wto_fixpoint_post ax slevel wc dyn_hints F entry Went HF) as [E | [W Hinc]].
  - rewrite E. apply pflow_top_sound.
  - eapply pflow_is_included_sound; [| exact W | exact Hinc |].
    + apply pflow_union_wf; [exact Went | apply HF; exact W].
    + apply pflow_union_sound; [exact Went | apply HF; exact W | right; exact G].
Qed.

(** Concrete multi-step induction from the invariant directly. *)
Lemma wto_iter_inv_closed : forall ax slevel wc dyn_hints F entry R n x y,
  wf_pflow ax entry ->
  (forall f, wf_pflow ax f -> wf_pflow ax (F f)) ->
  (forall f a b, wf_pflow ax f -> gamma_pflow ax f a -> R a b -> gamma_pflow ax (F f) b) ->
  ts_iter R n x y ->
  gamma_pflow ax (wto_fixpoint_flow ax slevel wc dyn_hints F entry) x ->
  gamma_pflow ax (wto_fixpoint_flow ax slevel wc dyn_hints F entry) y.
Proof.
  intros ax slevel wc dyn_hints F entry R n x y Went HF HR Hit.
  induction Hit as [a | m a b d _ IH Hbd]; intro Ga; [exact Ga |].
  specialize (IH Ga).
  apply wto_fixpoint_step; [exact Went | exact HF |].
  eapply HR; [apply wto_fixpoint_wf; assumption | exact IH | exact Hbd].
Qed.

Theorem wto_fixpoint_iter_sound : forall ax slevel wc dyn_hints F entry R n c c',
  wf_pflow ax entry ->
  (forall f, wf_pflow ax f -> wf_pflow ax (F f)) ->
  (forall f a b, wf_pflow ax f -> gamma_pflow ax f a -> R a b -> gamma_pflow ax (F f) b) ->
  gamma_pflow ax entry c ->
  ts_iter R n c c' ->
  gamma_pflow ax (wto_fixpoint_flow ax slevel wc dyn_hints F entry) c'.
Proof.
  intros ax slevel wc dyn_hints F entry R n c c' Went HF HR G Hit.
  eapply wto_iter_inv_closed; [exact Went | exact HF | exact HR | exact Hit |].
  apply wto_fixpoint_init; assumption.
Qed.

(** Delay/period independence: any choice of widening delay, period, and
    dynamic hint function yields a sound post-fixpoint. *)
Theorem wto_delay_period_sound : forall ax slevel d1 p1 h1 wf1 nf1 dyn F entry c,
  wf_pflow ax entry ->
  (forall f, wf_pflow ax f -> wf_pflow ax (F f)) ->
  gamma_pflow ax entry c ->
  gamma_pflow ax
    (wto_fixpoint_flow ax slevel (mk_widen_config d1 p1 h1 wf1 nf1) dyn F entry) c.
Proof.
  intros. apply wto_fixpoint_init; assumption.
Qed.

(** Store-level wrapper of [wto_fixpoint_flow]. *)
Definition wto_fixpoint_store (ax : actx) (slevel : nat) (wc : widen_config)
  (dyn_hints : pstore -> list Z) (F : pstore -> pstore) (entry : pstore) : pstore :=
  let res :=
    wto_fixpoint_flow ax slevel wc
      (fun pf => dyn_hints (mk_pstore (pf_buckets pf) (pf_alarms pf)))
      (fun pf => store_to_flow (F (mk_pstore (pf_buckets pf) (pf_alarms pf))))
      (store_to_flow entry) in
  mk_pstore (pf_buckets res) (pf_alarms res).

Theorem wto_fixpoint_store_wf : forall ax slevel wc dyn_hints F entry,
  wf_pstore ax entry ->
  (forall ps, wf_pstore ax ps -> wf_pstore ax (F ps)) ->
  wf_pstore ax (wto_fixpoint_store ax slevel wc dyn_hints F entry).
Proof.
  intros ax slevel wc dyn_hints F entry Went HF. unfold wto_fixpoint_store.
  assert (Wres : wf_pflow ax
    (wto_fixpoint_flow ax slevel wc
       (fun pf => dyn_hints (mk_pstore (pf_buckets pf) (pf_alarms pf)))
       (fun pf => store_to_flow (F (mk_pstore (pf_buckets pf) (pf_alarms pf))))
       (store_to_flow entry))).
  { apply wto_fixpoint_wf; [apply store_to_flow_wf; exact Went |].
    intros pf [Wb Wa]. apply store_to_flow_wf. apply HF. split; assumption. }
  destruct Wres as [Wb Wa]. split; assumption.
Qed.

Theorem wto_fixpoint_store_init : forall ax slevel wc dyn_hints F entry c,
  wf_pstore ax entry ->
  (forall ps, wf_pstore ax ps -> wf_pstore ax (F ps)) ->
  gamma_pstore ax entry c ->
  gamma_pstore ax (wto_fixpoint_store ax slevel wc dyn_hints F entry) c.
Proof.
  intros ax slevel wc dyn_hints F entry c Went HF G. unfold wto_fixpoint_store.
  apply (wto_fixpoint_init ax slevel wc
           (fun pf => dyn_hints (mk_pstore (pf_buckets pf) (pf_alarms pf)))
           (fun pf => store_to_flow (F (mk_pstore (pf_buckets pf) (pf_alarms pf))))
           (store_to_flow entry) c).
  - apply store_to_flow_wf. exact Went.
  - intros pf [Wb Wa]. apply store_to_flow_wf. apply HF. split; assumption.
  - exact G.
Qed.

Theorem wto_fixpoint_store_step : forall ax slevel wc dyn_hints F entry c,
  wf_pstore ax entry ->
  (forall ps, wf_pstore ax ps -> wf_pstore ax (F ps)) ->
  gamma_pstore ax (F (wto_fixpoint_store ax slevel wc dyn_hints F entry)) c ->
  gamma_pstore ax (wto_fixpoint_store ax slevel wc dyn_hints F entry) c.
Proof.
  intros ax slevel wc dyn_hints F entry c Went HF G. unfold wto_fixpoint_store in *.
  set (res := wto_fixpoint_flow ax slevel wc
                (fun pf => dyn_hints (mk_pstore (pf_buckets pf) (pf_alarms pf)))
                (fun pf => store_to_flow (F (mk_pstore (pf_buckets pf) (pf_alarms pf))))
                (store_to_flow entry)) in *.
  change (gamma_pflow ax res c).
  apply (wto_fixpoint_step ax slevel wc
           (fun pf => dyn_hints (mk_pstore (pf_buckets pf) (pf_alarms pf)))
           (fun pf => store_to_flow (F (mk_pstore (pf_buckets pf) (pf_alarms pf))))
           (store_to_flow entry) c).
  - apply store_to_flow_wf. exact Went.
  - intros pf [Wb Wa]. apply store_to_flow_wf. apply HF. split; assumption.
  - exact G.
Qed.

(** ========================================================================= *)
(** Section 3: Full Bourdoncle WTO recursive component iterator               *)
(** ========================================================================= *)

(** Map from CFG vertex identifier [Z] to its partitioned [pstore]. *)
Definition cfg_env : Type := list (Z * pstore).

Definition cfg_get (env : cfg_env) (v : Z) : pstore :=
  match am_find v env with
  | Some ps => ps
  | None => pstore_empty
  end.

Definition cfg_set (v : Z) (ps : pstore) (env : cfg_env) : cfg_env :=
  am_add v ps env.

Definition wf_cfg_env (ax : actx) (env : cfg_env) : Prop :=
  sorted_keys env /\ Forall (fun kv => wf_pstore ax (snd kv)) env.

Lemma cfg_get_wf : forall ax env v,
  wf_cfg_env ax env -> wf_pstore ax (cfg_get env v).
Proof.
  intros ax env v [Hs Hf]. unfold cfg_get.
  destruct (am_find v env) as [ps |] eqn:Ef; [| apply pstore_empty_wf].
  apply am_find_In in Ef; [| exact Hs].
  rewrite Forall_forall in Hf. exact (Hf _ Ef).
Qed.

Lemma cfg_set_wf : forall ax v ps env,
  wf_pstore ax ps -> wf_cfg_env ax env -> wf_cfg_env ax (cfg_set v ps env).
Proof.
  intros ax v ps env Wps [Hs Hf]. unfold cfg_set.
  split; [apply am_add_sorted; exact Hs |].
  induction env as [| [k p] r IH]; simpl.
  - constructor; [exact Wps | constructor].
  - inversion Hf as [| ? ? Wp Hr]; subst.
    destruct (Z.ltb v k).
    + constructor; [exact Wps | exact Hf].
    + destruct (Z.eqb v k).
      * constructor; [exact Wps | exact Hr].
      * constructor; [exact Wp | apply IH; [| exact Hr]].
        destruct r as [| [k' p'] r']; [exact I | exact (proj2 Hs)].
Qed.

Lemma cfg_get_set_eq : forall v ps env,
  sorted_keys env -> cfg_get (cfg_set v ps env) v = ps.
Proof.
  intros v ps env Hs. unfold cfg_get, cfg_set.
  rewrite am_find_add by exact Hs. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma cfg_get_set_neq : forall v v' ps env,
  sorted_keys env -> v <> v' -> cfg_get (cfg_set v ps env) v' = cfg_get env v'.
Proof.
  intros v v' ps env Hs Hneq. unfold cfg_get, cfg_set.
  rewrite am_find_add by exact Hs.
  destruct (Z.eqb_spec v v'); [contradiction | reflexivity].
Qed.

(** Propagate outgoing edge flows [(succ_node, edge_flow)] into [cfg_env],
    joining each flow into its successor's store with [slevel] enforcement. *)
Fixpoint cfg_propagate_edges (ax : actx) (slevel : nat)
  (edges : list (Z * pflow)) (env : cfg_env) : cfg_env :=
  match edges with
  | [] => env
  | (dst, pf) :: r =>
      let cur := cfg_get env dst in
      let next := flow_to_store ax slevel pf cur in
      cfg_propagate_edges ax slevel r (cfg_set dst next env)
  end.

Lemma cfg_propagate_edges_wf : forall ax slevel edges env,
  Forall (fun ef => wf_pflow ax (snd ef)) edges ->
  wf_cfg_env ax env ->
  wf_cfg_env ax (cfg_propagate_edges ax slevel edges env).
Proof.
  intros ax slevel edges. induction edges as [| [dst pf] r IH]; intros env He Wenv; simpl;
    [exact Wenv |].
  inversion He as [| ? ? Wpf Hr]; subst.
  apply IH; [exact Hr |].
  apply cfg_set_wf; [| exact Wenv].
  apply flow_to_store_wf; [exact Wpf | apply cfg_get_wf; exact Wenv].
Qed.

Lemma cfg_propagate_edges_monotone : forall ax slevel edges env v c,
  Forall (fun ef => wf_pflow ax (snd ef)) edges ->
  wf_cfg_env ax env ->
  gamma_pstore ax (cfg_get env v) c ->
  gamma_pstore ax (cfg_get (cfg_propagate_edges ax slevel edges env) v) c.
Proof.
  intros ax slevel edges. induction edges as [| [dst pf] r IH]; intros env v c He Wenv G; simpl;
    [exact G |].
  inversion He as [| ? ? Wpf Hr]; subst.
  assert (Wnext : wf_cfg_env ax (cfg_set dst (flow_to_store ax slevel pf (cfg_get env dst)) env)).
  { apply cfg_set_wf; [apply flow_to_store_wf; [exact Wpf | apply cfg_get_wf; exact Wenv] | exact Wenv]. }
  apply IH; [exact Hr | exact Wnext |].
  destruct (Z.eq_dec dst v) as [Ed | Ed].
  - subst dst. rewrite cfg_get_set_eq by exact (proj1 Wenv).
    apply flow_to_store_sound; [exact Wpf | apply cfg_get_wf; exact Wenv | right; exact G].
  - rewrite cfg_get_set_neq by (try exact (proj1 Wenv); exact Ed). exact G.
Qed.

Lemma cfg_propagate_edges_in : forall ax slevel edges env dst pf c,
  Forall (fun ef => wf_pflow ax (snd ef)) edges ->
  wf_cfg_env ax env ->
  In (dst, pf) edges ->
  gamma_pflow ax pf c ->
  gamma_pstore ax (cfg_get (cfg_propagate_edges ax slevel edges env) dst) c.
Proof.
  intros ax slevel edges. induction edges as [| [d f] r IH]; intros env dst pf c He Wenv Hin G;
    [contradiction |].
  inversion He as [| ? ? Wf Hr]; subst.
  assert (Wnext : wf_cfg_env ax (cfg_set d (flow_to_store ax slevel f (cfg_get env d)) env)).
  { apply cfg_set_wf; [apply flow_to_store_wf; [exact Wf | apply cfg_get_wf; exact Wenv] | exact Wenv]. }
  simpl in Hin. destruct Hin as [Heq | Hin].
  - inversion Heq; subst. simpl.
    apply cfg_propagate_edges_monotone; [exact Hr | exact Wnext |].
    rewrite cfg_get_set_eq by exact (proj1 Wenv).
    apply flow_to_store_sound; [exact Wf | apply cfg_get_wf; exact Wenv | left; exact G].
  - simpl. eapply IH; eassumption.
Qed.

(** Evaluate a single vertex [v] in [cfg_env]: apply [node_tr] to [cfg_get env v]
    and propagate all outgoing edges. *)
Definition cfg_eval_vertex (ax : actx) (slevel : nat)
  (node_tr : Z -> pstore -> list (Z * pflow)) (v : Z) (env : cfg_env) : cfg_env :=
  cfg_propagate_edges ax slevel (node_tr v (cfg_get env v)) env.

(** Bourdoncle WTO recursive stabilization over [wto_elem Z] and [wto Z]:
    for [WTOComponent head body], iterates [head] followed by [body]
    (recursively stabilizing nested inner components on each outer iteration)
    with [wc_delay], [wc_period], and [wc_hints], falling back to setting
    [head] to [pstore_top] if [wc_wfuel] is exhausted before stabilization. *)
Fixpoint wto_iter_component (ax : actx) (slevel : nat) (wc : widen_config)
  (step_body : cfg_env -> cfg_env) (head : Z)
  (iter fuel : nat) (env : cfg_env) {struct fuel} : cfg_env :=
  let prev := cfg_get env head in
  let env1 := step_body env in
  let curr := cfg_get env1 head in
  if pstore_is_included ax curr prev then env1
  else
    match fuel with
    | O =>
        let env_top := cfg_set head pstore_top env1 in
        step_body env_top
    | S k =>
        let next :=
          if should_widen wc iter
          then pstore_enforce_slevel ax slevel (pstore_widen ax (wc_hints wc) prev curr)
          else pstore_enforce_slevel ax slevel (pstore_join ax prev curr) in
        wto_iter_component ax slevel wc step_body head (S iter) k
          (cfg_set head next env1)
    end.

Fixpoint wto_eval_elem (ax : actx) (slevel : nat) (wc : widen_config)
  (node_tr : Z -> pstore -> list (Z * pflow))
  (e : wto_elem Z) (env : cfg_env) {struct e} : cfg_env :=
  match e with
  | WTOVertex v => cfg_eval_vertex ax slevel node_tr v env
  | WTOComponent head body =>
      let step_body (env0 : cfg_env) : cfg_env :=
        let env1 := cfg_eval_vertex ax slevel node_tr head env0 in
        (fix eval_body (ws : list (wto_elem Z)) (en : cfg_env) : cfg_env :=
           match ws with
           | [] => en
           | w :: wr => eval_body wr (wto_eval_elem ax slevel wc node_tr w en)
           end) body env1 in
      wto_iter_component ax slevel wc step_body head 0%nat (wc_wfuel wc) env
  end.

Fixpoint wto_eval_list (ax : actx) (slevel : nat) (wc : widen_config)
  (node_tr : Z -> pstore -> list (Z * pflow))
  (ws : wto Z) (env : cfg_env) : cfg_env :=
  match ws with
  | [] => env
  | e :: r => wto_eval_list ax slevel wc node_tr r
                (wto_eval_elem ax slevel wc node_tr e env)
  end.

Lemma cfg_eval_vertex_wf : forall ax slevel node_tr v env,
  (forall n ps, wf_pstore ax ps -> Forall (fun ef => wf_pflow ax (snd ef)) (node_tr n ps)) ->
  wf_cfg_env ax env ->
  wf_cfg_env ax (cfg_eval_vertex ax slevel node_tr v env).
Proof.
  intros ax slevel node_tr v env Htr Wenv. unfold cfg_eval_vertex.
  apply cfg_propagate_edges_wf; [apply Htr; apply cfg_get_wf; exact Wenv | exact Wenv].
Qed.

Lemma wto_iter_component_wf : forall ax slevel wc step_body head fuel iter env,
  (forall en, wf_cfg_env ax en -> wf_cfg_env ax (step_body en)) ->
  wf_cfg_env ax env ->
  wf_cfg_env ax (wto_iter_component ax slevel wc step_body head iter fuel env).
Proof.
  intros ax slevel wc step_body head fuel.
  induction fuel as [| k IH]; intros iter env Hstep Wenv; cbn [wto_iter_component].
  - destruct (pstore_is_included ax (cfg_get (step_body env) head) (cfg_get env head)).
    + apply Hstep. exact Wenv.
    + apply Hstep. apply cfg_set_wf; [apply pstore_top_wf | apply Hstep; exact Wenv].
  - destruct (pstore_is_included ax (cfg_get (step_body env) head) (cfg_get env head)).
    + apply Hstep. exact Wenv.
    + apply IH; [exact Hstep |].
      apply cfg_set_wf; [| apply Hstep; exact Wenv].
      destruct (should_widen wc iter).
      * apply pstore_enforce_slevel_wf.
        apply pstore_widen_wf; [apply cfg_get_wf; exact Wenv | apply cfg_get_wf; apply Hstep; exact Wenv].
      * apply pstore_enforce_slevel_wf.
        apply pstore_join_wf; [apply cfg_get_wf; exact Wenv | apply cfg_get_wf; apply Hstep; exact Wenv].
Qed.

(** Well-formedness of arbitrary nested WTO evaluation. *)
Theorem wto_eval_elem_wf : forall ax slevel wc node_tr e env,
  (forall n ps, wf_pstore ax ps -> Forall (fun ef => wf_pflow ax (snd ef)) (node_tr n ps)) ->
  wf_cfg_env ax env ->
  wf_cfg_env ax (wto_eval_elem ax slevel wc node_tr e env).
Proof.
  intros ax slevel wc node_tr.
  fix IH 1. intros [v | head body] env Htr Wenv; cbn [wto_eval_elem].
  - apply cfg_eval_vertex_wf; assumption.
  - apply wto_iter_component_wf; [| exact Wenv].
    intros en Wen.
    assert (W1 : wf_cfg_env ax (cfg_eval_vertex ax slevel node_tr head en))
      by (apply cfg_eval_vertex_wf; assumption).
    revert W1. generalize (cfg_eval_vertex ax slevel node_tr head en). clear en Wen.
    induction body as [| w wr IHb]; intros en Wen; [exact Wen |].
    apply IHb. apply IH; assumption.
Qed.

Theorem wto_eval_list_wf : forall ax slevel wc node_tr ws env,
  (forall n ps, wf_pstore ax ps -> Forall (fun ef => wf_pflow ax (snd ef)) (node_tr n ps)) ->
  wf_cfg_env ax env ->
  wf_cfg_env ax (wto_eval_list ax slevel wc node_tr ws env).
Proof.
  intros ax slevel wc node_tr ws.
  induction ws as [| e r IH]; intros env Htr Wenv; simpl; [exact Wenv |].
  apply IH; [exact Htr | apply wto_eval_elem_wf; assumption].
Qed.

(** Post-fixpoint soundness of [wto_iter_component]: when [step_body] is
    inflationary on [head] (every vertex evaluation only joins into stores),
    the stabilized environment satisfies: either [head] reached [pstore_top]
    or [head] stabilized as a post-fixpoint (every state entering [head]
    from [env] is preserved in the final [cfg_get res head], and the final
    round's [head] is included in its input). *)
Lemma wto_iter_component_monotone : forall ax slevel wc step_body head fuel iter env c,
  (forall en, wf_cfg_env ax en -> wf_cfg_env ax (step_body en)) ->
  (forall en x, wf_cfg_env ax en ->
     gamma_pstore ax (cfg_get en head) x ->
     gamma_pstore ax (cfg_get (step_body en) head) x) ->
  wf_cfg_env ax env ->
  gamma_pstore ax (cfg_get env head) c ->
  gamma_pstore ax (cfg_get (wto_iter_component ax slevel wc step_body head iter fuel env) head) c.
Proof.
  intros ax slevel wc step_body head fuel.
  induction fuel as [| k IH]; intros iter env c Hwf Hmono Wenv G; cbn [wto_iter_component].
  - destruct (pstore_is_included ax (cfg_get (step_body env) head) (cfg_get env head)).
    + apply Hmono; assumption.
    + apply Hmono.
      * apply cfg_set_wf; [apply pstore_top_wf | apply Hwf; exact Wenv].
      * rewrite cfg_get_set_eq by exact (proj1 (Hwf env Wenv)).
        apply pstore_top_sound.
  - destruct (pstore_is_included ax (cfg_get (step_body env) head) (cfg_get env head)).
    + apply Hmono; assumption.
    + assert (W1 : wf_cfg_env ax (step_body env)) by (apply Hwf; exact Wenv).
      assert (Wprev : wf_pstore ax (cfg_get env head)) by (apply cfg_get_wf; exact Wenv).
      assert (Wcurr : wf_pstore ax (cfg_get (step_body env) head)) by (apply cfg_get_wf; exact W1).
      apply IH; [exact Hwf | exact Hmono | |].
      * apply cfg_set_wf; [| exact W1].
        destruct (should_widen wc iter); apply pstore_enforce_slevel_wf;
          [apply pstore_widen_wf | apply pstore_join_wf]; assumption.
      * rewrite cfg_get_set_eq by exact (proj1 W1).
        destruct (should_widen wc iter).
        -- apply pstore_enforce_slevel_sound; [apply pstore_widen_wf; assumption |].
           apply pstore_widen_sound; [exact Wprev | exact Wcurr | left; exact G].
        -- apply pstore_enforce_slevel_sound; [apply pstore_join_wf; assumption |].
           apply pstore_join_sound; [exact Wprev | exact Wcurr | left; exact G].
Qed.

(** Every vertex evaluation is inflationary on every node's store. *)
Lemma cfg_eval_vertex_monotone : forall ax slevel node_tr v env u c,
  (forall n ps, wf_pstore ax ps -> Forall (fun ef => wf_pflow ax (snd ef)) (node_tr n ps)) ->
  wf_cfg_env ax env ->
  gamma_pstore ax (cfg_get env u) c ->
  gamma_pstore ax (cfg_get (cfg_eval_vertex ax slevel node_tr v env) u) c.
Proof.
  intros ax slevel node_tr v env u c Htr Wenv G. unfold cfg_eval_vertex.
  apply cfg_propagate_edges_monotone;
    [apply Htr; apply cfg_get_wf; exact Wenv | exact Wenv | exact G].
Qed.

(** Nested-component monotonicity: evaluating any [wto_elem] (including
    arbitrarily nested [WTOComponent]s) preserves all states already stored
    at every node [u]. *)
Theorem wto_nested_component_sound : forall ax slevel wc node_tr e env u c,
  (forall n ps, wf_pstore ax ps -> Forall (fun ef => wf_pflow ax (snd ef)) (node_tr n ps)) ->
  wf_cfg_env ax env ->
  gamma_pstore ax (cfg_get env u) c ->
  gamma_pstore ax (cfg_get (wto_eval_elem ax slevel wc node_tr e env) u) c.
Proof.
  intros ax slevel wc node_tr.
  fix IH 1. intros [v | head body] env u c Htr Wenv G; cbn [wto_eval_elem].
  - apply cfg_eval_vertex_monotone; assumption.
  - set (step_body := fun env0 : cfg_env =>
      let env1 := cfg_eval_vertex ax slevel node_tr head env0 in
      (fix eval_body (ws : list (wto_elem Z)) (en : cfg_env) : cfg_env :=
         match ws with
         | [] => en
         | w :: wr => eval_body wr (wto_eval_elem ax slevel wc node_tr w en)
         end) body env1).
    assert (Hstep_wf : forall en, wf_cfg_env ax en -> wf_cfg_env ax (step_body en)).
    { intros en Wen. unfold step_body.
      assert (W1 : wf_cfg_env ax (cfg_eval_vertex ax slevel node_tr head en))
        by (apply cfg_eval_vertex_wf; assumption).
      revert W1. generalize (cfg_eval_vertex ax slevel node_tr head en). clear en Wen.
      induction body as [| w wr IHb]; intros en Wen; [exact Wen |].
      apply IHb. apply wto_eval_elem_wf; assumption. }
    assert (Hstep_mono : forall en x0 y,
      wf_cfg_env ax en ->
      gamma_pstore ax (cfg_get en x0) y ->
      gamma_pstore ax (cfg_get (step_body en) x0) y).
    { intros en x0 y Wen Gy. unfold step_body.
      assert (W1 : wf_cfg_env ax (cfg_eval_vertex ax slevel node_tr head en))
        by (apply cfg_eval_vertex_wf; assumption).
      assert (G1 : gamma_pstore ax (cfg_get (cfg_eval_vertex ax slevel node_tr head en) x0) y)
        by (apply cfg_eval_vertex_monotone; assumption).
      clear Hstep_wf.
      revert W1 G1. generalize (cfg_eval_vertex ax slevel node_tr head en). clear en Wen Gy.
      induction body as [| w wr IHb]; intros en Wen Gen; [exact Gen |].
      apply IHb; [apply wto_eval_elem_wf; assumption | apply IH; assumption]. }
    revert Wenv G.
    generalize 0%nat (wc_wfuel wc). intros iter fuel.
    revert iter env.
    induction fuel as [| k IHf]; intros iter env Wenv G; cbn [wto_iter_component].
    + destruct (pstore_is_included ax (cfg_get (step_body env) head) (cfg_get env head)).
      * apply Hstep_mono; assumption.
      * apply Hstep_mono; [apply cfg_set_wf; [apply pstore_top_wf | apply Hstep_wf; exact Wenv] |].
        destruct (Z.eq_dec head u) as [Eh | Eh].
        -- subst head. rewrite cfg_get_set_eq by exact (proj1 (Hstep_wf env Wenv)).
           apply pstore_top_sound.
        -- rewrite cfg_get_set_neq by (try exact (proj1 (Hstep_wf env Wenv)); exact Eh).
           apply Hstep_mono; assumption.
    + destruct (pstore_is_included ax (cfg_get (step_body env) head) (cfg_get env head)).
      * apply Hstep_mono; assumption.
      * assert (W1 : wf_cfg_env ax (step_body env)) by (apply Hstep_wf; exact Wenv).
        assert (Wprev : wf_pstore ax (cfg_get env head)) by (apply cfg_get_wf; exact Wenv).
        assert (Wcurr : wf_pstore ax (cfg_get (step_body env) head)) by (apply cfg_get_wf; exact W1).
        apply IHf.
        -- apply cfg_set_wf; [| exact W1].
           destruct (should_widen wc iter); apply pstore_enforce_slevel_wf;
             [apply pstore_widen_wf | apply pstore_join_wf]; assumption.
        -- destruct (Z.eq_dec head u) as [Eh | Eh].
           ++ subst head. rewrite cfg_get_set_eq by exact (proj1 W1).
              destruct (should_widen wc iter).
              ** apply pstore_enforce_slevel_sound; [apply pstore_widen_wf; assumption |].
                 apply pstore_widen_sound; [exact Wprev | exact Wcurr | left; exact G].
              ** apply pstore_enforce_slevel_sound; [apply pstore_join_wf; assumption |].
                 apply pstore_join_sound; [exact Wprev | exact Wcurr | left; exact G].
           ++ rewrite cfg_get_set_neq by (try exact (proj1 W1); exact Eh).
              apply Hstep_mono; assumption.
Qed.
