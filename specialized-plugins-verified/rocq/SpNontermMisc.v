From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From SpecializedPluginsVerified Require Import SpBase.
Import ListNotations.
Open Scope Z_scope.

(** * SpNontermMisc: Verified models for nonterm, volatile, security_slicing,
      and constant_propagation (Stage 46, defects SP-28..SP-36).

    Every definition is non-dependent and extractable to clean OCaml.
    Every Theorem/Corollary is closed with zero external axioms and complete proofs. *)

(** ======================================================================== *)
(** ** Part 0: Complete Graph Reachability Foundation (shared)               *)
(** ======================================================================== *)

Definition dg_edges_wf (g : dgraph) : Prop :=
  forall u v, In (u, v) (dg_edges g) ->
    z_mem u (dg_nodes g) = true /\ z_mem v (dg_nodes g) = true.

Inductive dg_path (g : dgraph) : Z -> Z -> Prop :=
  | DGP_Refl : forall u,
      z_mem u (dg_nodes g) = true ->
      dg_path g u u
  | DGP_Step : forall u v w,
      z_mem u (dg_nodes g) = true ->
      In (u, v) (dg_edges g) ->
      dg_path g v w ->
      dg_path g u w.

Inductive dg_path_plus (g : dgraph) : Z -> Z -> Prop :=
  | DGPP_Intro : forall u v w,
      z_mem u (dg_nodes g) = true ->
      In (u, v) (dg_edges g) ->
      dg_path g v w ->
      dg_path_plus g u w.

Lemma dg_path_end_in_nodes : forall g u v,
  dg_path g u v -> z_mem v (dg_nodes g) = true.
Proof.
  intros g u v H. induction H; assumption.
Qed.

Fixpoint count_missing (vis : zone) (ns : zone) : nat :=
  match ns with
  | [] => O
  | x :: tl =>
      if z_mem x vis then count_missing vis tl
      else S (count_missing vis tl)
  end.

Lemma count_missing_le_length : forall vis ns,
  (count_missing vis ns <= length ns)%nat.
Proof.
  intros vis ns. induction ns as [| y tl IH]; simpl; [lia |].
  destruct (z_mem y vis); lia.
Qed.

Lemma count_missing_zero_mem : forall vis ns x,
  count_missing vis ns = O ->
  z_mem x ns = true ->
  z_mem x vis = true.
Proof.
  intros vis ns x Hc Hx. induction ns as [| y tl IH]; simpl in *; [discriminate |].
  destruct (z_mem y vis) eqn:Hy; [| discriminate].
  rewrite orb_true_iff in Hx. destruct Hx as [Hxy | Htl].
  - apply Z.eqb_eq in Hxy. subst. exact Hy.
  - apply IH; assumption.
Qed.

Lemma count_missing_monotone : forall vis1 vis2 ns,
  z_subset vis1 vis2 = true ->
  (count_missing vis2 ns <= count_missing vis1 ns)%nat.
Proof.
  intros vis1 vis2 ns Hsub. rewrite z_subset_spec in Hsub.
  induction ns as [| y tl IH]; simpl; [lia |].
  destruct (z_mem y vis1) eqn:H1.
  - rewrite (Hsub y H1). exact IH.
  - destruct (z_mem y vis2); lia.
Qed.

Lemma count_missing_strict : forall vis1 vis2 ns x,
  z_subset vis1 vis2 = true ->
  z_mem x ns = true ->
  z_mem x vis1 = false ->
  z_mem x vis2 = true ->
  (count_missing vis2 ns < count_missing vis1 ns)%nat.
Proof.
  intros vis1 vis2 ns x Hsub.
  pose proof (count_missing_monotone vis1 vis2) as Hmono.
  induction ns as [| y tl IH]; intros Hx H1 H2; simpl in *; [discriminate |].
  rewrite orb_true_iff in Hx. destruct Hx as [Hxy | Htl].
  - apply Z.eqb_eq in Hxy. subst. rewrite H1, H2.
    specialize (Hmono tl Hsub). lia.
  - specialize (IH Htl H1 H2).
    destruct (z_mem y vis1) eqn:Hy1.
    + rewrite z_subset_spec in Hsub. rewrite (Hsub y Hy1). lia.
    + destruct (z_mem y vis2); lia.
Qed.

Lemma z_subset_false_ex : forall z1 z2,
  z_subset z1 z2 = false ->
  exists x, z_mem x z1 = true /\ z_mem x z2 = false.
Proof.
  intros z1 z2 H. induction z1 as [| y tl IH]; simpl in *; [discriminate |].
  destruct (z_mem y z2) eqn:Hy; simpl in *.
  - destruct (IH H) as [x [Hx1 Hx2]].
    exists x. rewrite Hx1, orb_true_r. split; [reflexivity | exact Hx2].
  - exists y. rewrite Z.eqb_refl. split; [reflexivity | exact Hy].
Qed.

Lemma dg_step_monotone : forall g z1 z2,
  z_subset z1 z2 = true ->
  z_subset (dg_step g z1) (dg_step g z2) = true.
Proof.
  intros g z1 z2 Hsub. rewrite z_subset_spec in *.
  intros v Hv. rewrite dg_step_mem in *.
  destruct Hv as [u [Hu He]]. exists u. split; [apply Hsub; exact Hu | exact He].
Qed.

Lemma dg_reach_fuel_fixpoint_stable : forall fuel g vis,
  z_subset (dg_step g vis) vis = true ->
  z_subset (dg_reach_fuel fuel g vis) vis = true.
Proof.
  induction fuel as [| n IH]; intros g vis Hfix; simpl.
  - apply z_subset_refl.
  - assert (Hsub1 : z_subset (z_union vis (dg_step g vis)) vis = true).
    { apply z_subset_union_lub; [apply z_subset_refl | exact Hfix]. }
    assert (Hfix' : z_subset (dg_step g (z_union vis (dg_step g vis)))
                             (z_union vis (dg_step g vis)) = true).
    { eapply z_subset_trans; [apply dg_step_monotone; exact Hsub1 |].
      eapply z_subset_trans; [exact Hfix | apply z_subset_union_l]. }
    eapply z_subset_trans; [apply IH; exact Hfix' | exact Hsub1].
Qed.

Lemma dg_reach_fuel_closed : forall fuel g vis,
  dg_edges_wf g ->
  (count_missing vis (dg_nodes g) <= fuel)%nat ->
  z_subset (dg_step g (dg_reach_fuel fuel g vis)) (dg_reach_fuel fuel g vis) = true.
Proof.
  induction fuel as [| n IH]; intros g vis Hwf Hc; simpl.
  - assert (Hc0 : count_missing vis (dg_nodes g) = O) by lia.
    rewrite z_subset_spec. intros v Hv. rewrite dg_step_mem in Hv.
    destruct Hv as [u [_ He]].
    eapply count_missing_zero_mem; [exact Hc0 | exact (proj2 (Hwf u v He))].
  - destruct (z_subset (dg_step g vis) vis) eqn:Hfix.
    + assert (Heq1 : z_subset (dg_reach_fuel (S n) g vis) vis = true)
        by (apply dg_reach_fuel_fixpoint_stable; exact Hfix).
      assert (Heq2 : z_subset vis (dg_reach_fuel (S n) g vis) = true)
        by (apply dg_reach_fuel_subset_init).
      simpl in Heq1, Heq2.
      eapply z_subset_trans; [apply dg_step_monotone; exact Heq1 |].
      eapply z_subset_trans; [exact Hfix | exact Heq2].
    + apply z_subset_false_ex in Hfix.
      destruct Hfix as [v [Hv_step Hv_vis]].
      rewrite dg_step_mem in Hv_step. destruct Hv_step as [u [Hu He]].
      assert (Hv_node : z_mem v (dg_nodes g) = true) by exact (proj2 (Hwf u v He)).
      assert (Hv_vis' : z_mem v (z_union vis (dg_step g vis)) = true).
      { rewrite z_mem_union, orb_true_iff, dg_step_mem.
        right. exists u. split; assumption. }
      assert (Hstrict : (count_missing (z_union vis (dg_step g vis)) (dg_nodes g) <
                         count_missing vis (dg_nodes g))%nat).
      { eapply count_missing_strict; [apply z_subset_union_l | exact Hv_node | exact Hv_vis | exact Hv_vis']. }
      apply IH; [exact Hwf | lia].
Qed.

Theorem dg_reach_closed : forall g roots u v,
  dg_edges_wf g ->
  z_mem u (dg_reach g roots) = true ->
  In (u, v) (dg_edges g) ->
  z_mem v (dg_reach g roots) = true.
Proof.
  intros g roots u v Hwf Hu He.
  unfold dg_reach in *.
  pose proof (dg_reach_fuel_closed (length (dg_nodes g)) g (z_inter roots (dg_nodes g)) Hwf
                (count_missing_le_length _ _)) as Hcl.
  rewrite z_subset_spec in Hcl. apply Hcl.
  rewrite dg_step_mem. exists u. split; assumption.
Qed.

Lemma dg_reach_closed_path : forall g roots u v,
  dg_edges_wf g ->
  dg_path g u v ->
  z_mem u (dg_reach g roots) = true ->
  z_mem v (dg_reach g roots) = true.
Proof.
  intros g roots u v Hwf Hpath. induction Hpath as [a Ha | a b c Ha Hab Hbc IH]; intro Hmem.
  - exact Hmem.
  - apply IH. eapply dg_reach_closed; [exact Hwf | exact Hmem | exact Hab].
Qed.

Theorem dg_reach_complete : forall g roots r v,
  dg_edges_wf g ->
  z_mem r roots = true ->
  dg_path g r v ->
  z_mem v (dg_reach g roots) = true.
Proof.
  intros g roots r v Hwf Hr Hpath.
  eapply dg_reach_closed_path; [exact Hwf | exact Hpath |].
  apply dg_reach_contains_roots; [exact Hr |].
  destruct Hpath; assumption.
Qed.

Lemma dg_reach_fuel_sound : forall fuel g vis v,
  dg_edges_wf g ->
  (forall x, z_mem x vis = true -> z_mem x (dg_nodes g) = true) ->
  z_mem v (dg_reach_fuel fuel g vis) = true ->
  exists r, z_mem r vis = true /\ dg_path g r v.
Proof.
  induction fuel as [| n IH]; intros g vis v Hwf Hvis Hv; simpl in *.
  - exists v. split; [exact Hv | apply DGP_Refl; apply Hvis; exact Hv].
  - assert (Hvis' : forall x, z_mem x (z_union vis (dg_step g vis)) = true ->
                              z_mem x (dg_nodes g) = true).
    { intros x Hx. rewrite z_mem_union, orb_true_iff in Hx.
      destruct Hx as [Hx | Hx].
      - apply Hvis. exact Hx.
      - rewrite dg_step_mem in Hx. destruct Hx as [u [_ He]].
        exact (proj2 (Hwf u x He)). }
    destruct (IH g (z_union vis (dg_step g vis)) v Hwf Hvis' Hv) as [r [Hr Hpath]].
    rewrite z_mem_union, orb_true_iff in Hr.
    destruct Hr as [Hr | Hr].
    + exists r. split; assumption.
    + rewrite dg_step_mem in Hr. destruct Hr as [u [Hu He]].
      exists u. split; [exact Hu |].
      eapply DGP_Step; [apply Hvis; exact Hu | exact He | exact Hpath].
Qed.

Theorem dg_reach_sound : forall g roots v,
  dg_edges_wf g ->
  z_mem v (dg_reach g roots) = true ->
  exists r, z_mem r roots = true /\ dg_path g r v.
Proof.
  intros g roots v Hwf Hv. unfold dg_reach in Hv.
  assert (Hvis : forall x, z_mem x (z_inter roots (dg_nodes g)) = true ->
                           z_mem x (dg_nodes g) = true).
  { intros x Hx. rewrite z_mem_inter, andb_true_iff in Hx. exact (proj2 Hx). }
  destruct (dg_reach_fuel_sound (length (dg_nodes g)) g (z_inter roots (dg_nodes g)) v Hwf Hvis Hv)
    as [r [Hr Hpath]].
  rewrite z_mem_inter, andb_true_iff in Hr.
  exists r. split; [exact (proj1 Hr) | exact Hpath].
Qed.

(** ======================================================================== *)
(** ** Part 1: nonterm Plugin (SP-28, SP-29)                                 *)
(** ======================================================================== *)

Inductive nt_stmt_kind : Type :=
  | NTLoop
  | NTGoto
  | NTRet
  | NTCall (spec_terminates_false : bool)
           (is_recursive : bool)
           (has_assigns : bool)
           (is_exit_fn : bool)
  | NTOther.

Record nt_node : Type := mkNTNode {
  ntn_id : stmt_id;
  ntn_kind : nt_stmt_kind;
  ntn_eva_before : bool;
  ntn_eva_after_empty : bool;
  ntn_has_ub_alarm : bool;
  ntn_syntactic_dead : bool;
}.

Record nt_cfg : Type := mkNTCfg {
  nt_nodes : list nt_node;
  nt_edges : list (stmt_id * stmt_id);
  nt_entry : stmt_id;
  nt_ret : stmt_id;
}.

Definition nt_node_ids (cfg : nt_cfg) : zone := map ntn_id (nt_nodes cfg).
Definition nt_graph (cfg : nt_cfg) : dgraph := mkDGraph (nt_node_ids cfg) (nt_edges cfg).
Definition nt_reach_from (cfg : nt_cfg) (u : stmt_id) : zone := dg_reach (nt_graph cfg) (z_singleton u).
Definition nt_reach_plus (cfg : nt_cfg) (u : stmt_id) : zone := dg_reach (nt_graph cfg) (dg_succs (nt_graph cfg) u).

Definition nt_node_is_exit_or_ub (n : nt_node) : bool :=
  ntn_has_ub_alarm n ||
  match ntn_kind n with
  | NTCall _ _ _ is_exit => is_exit
  | _ => false
  end.

Definition nt_no_ub_or_exit_in (cfg : nt_cfg) (z : zone) : bool :=
  forallb
    (fun n => if z_mem (ntn_id n) z then negb (nt_node_is_exit_or_ub n) else true)
    (nt_nodes cfg).

Definition nt_is_closed_cycle (cfg : nt_cfg) (u : stmt_id) : bool :=
  z_mem u (nt_reach_plus cfg u) &&
  negb (z_mem (nt_ret cfg) (nt_reach_from cfg u)) &&
  nt_no_ub_or_exit_in cfg (nt_reach_from cfg u).

(** SP-29: Call termination classification. *)

Inductive nt_call_outcome : Type := NTCTerminates | NTCNonTerm | NTCUbAlarm | NTCExitIgnored.

Definition nonterm_call_status
  (spec_terminates_false is_recursive has_assigns is_exit_fn
   eva_after_empty has_ub_alarm : bool) : nt_call_outcome :=
  if has_ub_alarm then NTCUbAlarm
  else if is_exit_fn then NTCExitIgnored
  else if spec_terminates_false || is_recursive || eva_after_empty then NTCNonTerm
  else NTCTerminates.

Definition nonterm_call_status_upstream
  (spec_terminates_false is_recursive has_assigns is_exit_fn
   eva_after_empty has_ub_alarm : bool) : nt_call_outcome :=
  if eva_after_empty then NTCNonTerm
  else if is_recursive && negb has_assigns then NTCNonTerm
  else NTCTerminates.

(** SP-28: Whole-CFG non-termination analysis. *)

Inductive nt_warning : Type :=
  | NTWarnCycle (s : stmt_id)
  | NTWarnCall (s : stmt_id)
  | NTWarnStmt (s : stmt_id)
  | NTWarnUnreachReturn (s : stmt_id)
  | NTWarnDeadStmt (s : stmt_id).

Definition nonterm_node_warns (cfg : nt_cfg) (n : nt_node) : list nt_warning :=
  if negb (ntn_eva_before n) then []
  else match ntn_kind n with
  | NTLoop | NTGoto =>
      if nt_is_closed_cycle cfg (ntn_id n) then [NTWarnCycle (ntn_id n)]
      else if ntn_eva_after_empty n && negb (ntn_has_ub_alarm n)
           then [NTWarnStmt (ntn_id n)]
           else []
  | NTCall stf is_rec has_asgn is_ex =>
      match nonterm_call_status stf is_rec has_asgn is_ex
              (ntn_eva_after_empty n) (ntn_has_ub_alarm n) with
      | NTCNonTerm => [NTWarnCall (ntn_id n)]
      | _ => []
      end
  | NTRet => []
  | NTOther =>
      if ntn_eva_after_empty n && negb (ntn_has_ub_alarm n)
      then [NTWarnStmt (ntn_id n)]
      else []
  end.

Definition nt_ret_reachable (cfg : nt_cfg) : bool :=
  existsb (fun n => Z.eqb (ntn_id n) (nt_ret cfg) && ntn_eva_before n)
          (nt_nodes cfg).

Definition nt_has_reachable_exit (cfg : nt_cfg) : bool :=
  existsb
    (fun n => ntn_eva_before n &&
              match ntn_kind n with
              | NTCall _ _ _ is_ex => is_ex
              | _ => false
              end)
    (nt_nodes cfg).

Definition nonterm_stmt_warns (cfg : nt_cfg) : list nt_warning :=
  flat_map (nonterm_node_warns cfg) (nt_nodes cfg).

Definition nonterm_unreach_ret_warns (cfg : nt_cfg) : list nt_warning :=
  let sw := nonterm_stmt_warns cfg in
  let only_exit :=
    nt_has_reachable_exit cfg &&
    match sw with [] => true | _ => false end in
  if negb (nt_ret_reachable cfg) && negb only_exit
  then [NTWarnUnreachReturn (nt_ret cfg)]
  else [].

Definition nonterm_dead_warns (cfg : nt_cfg) : list nt_warning :=
  flat_map
    (fun n => if ntn_syntactic_dead n then [NTWarnDeadStmt (ntn_id n)] else [])
    (nt_nodes cfg).

Definition nonterm_analyze (cfg : nt_cfg) (dead_code : bool) : list nt_warning :=
  nonterm_stmt_warns cfg ++
  nonterm_unreach_ret_warns cfg ++
  (if dead_code then nonterm_dead_warns cfg else []).

(** Upstream buggy mirror for SP-28: ignores Goto cycles and skips unreachable
    return checks whenever dead_code = true. *)

Definition nonterm_node_warns_upstream (cfg : nt_cfg) (n : nt_node) : list nt_warning :=
  if negb (ntn_eva_before n) then []
  else match ntn_kind n with
  | NTLoop =>
      if nt_is_closed_cycle cfg (ntn_id n) then [NTWarnCycle (ntn_id n)]
      else if ntn_eva_after_empty n then [NTWarnStmt (ntn_id n)]
      else []
  | NTGoto =>
      if ntn_eva_after_empty n then [NTWarnStmt (ntn_id n)] else []
  | NTCall stf is_rec has_asgn is_ex =>
      match nonterm_call_status_upstream stf is_rec has_asgn is_ex
              (ntn_eva_after_empty n) (ntn_has_ub_alarm n) with
      | NTCNonTerm => [NTWarnCall (ntn_id n)]
      | _ => []
      end
  | NTRet => []
  | NTOther =>
      if ntn_eva_after_empty n then [NTWarnStmt (ntn_id n)] else []
  end.

Definition nonterm_analyze_upstream (cfg : nt_cfg) (dead_code : bool) : list nt_warning :=
  let sw := flat_map (nonterm_node_warns_upstream cfg) (nt_nodes cfg) in
  if dead_code then
    sw ++ nonterm_dead_warns cfg
  else
    sw ++ (if negb (nt_ret_reachable cfg) &&
              match sw with [] => true | _ => false end
           then [NTWarnUnreachReturn (nt_ret cfg)]
           else []).

(** ** Soundness theorems for nonterm *)

Lemma nt_closed_cycle_implies_cycle_and_no_ret : forall cfg u,
  dg_edges_wf (nt_graph cfg) ->
  z_mem u (nt_node_ids cfg) = true ->
  nt_is_closed_cycle cfg u = true ->
  dg_path_plus (nt_graph cfg) u u /\ ~ dg_path (nt_graph cfg) u (nt_ret cfg).
Proof.
  intros cfg u Hwf Hu Hcl.
  unfold nt_is_closed_cycle in Hcl.
  rewrite !andb_true_iff, negb_true_iff in Hcl.
  destruct Hcl as [[Hcyc Hnoret] _].
  split.
  - unfold nt_reach_plus in Hcyc.
    destruct (dg_reach_sound (nt_graph cfg) (dg_succs (nt_graph cfg) u) u Hwf Hcyc)
      as [v [Hv Hpath]].
    rewrite dg_succs_mem in Hv.
    eapply DGPP_Intro; [exact Hu | exact Hv | exact Hpath].
  - intro Hret.
    assert (Hmem : z_mem (nt_ret cfg) (nt_reach_from cfg u) = true).
    { unfold nt_reach_from. eapply dg_reach_complete; [exact Hwf | | exact Hret].
      simpl. rewrite Z.eqb_refl. reflexivity. }
    rewrite Hmem in Hnoret. discriminate.
Qed.

Lemma nt_warn_cycle_origin : forall cfg dc s,
  In (NTWarnCycle s) (nonterm_analyze cfg dc) ->
  exists n, In n (nt_nodes cfg) /\
            ntn_id n = s /\
            ntn_eva_before n = true /\
            nt_is_closed_cycle cfg s = true.
Proof.
  intros cfg dc s Hin. unfold nonterm_analyze in Hin.
  rewrite !in_app_iff in Hin.
  destruct Hin as [Hsw | [Hur | Hdead]].
  - unfold nonterm_stmt_warns in Hsw. rewrite in_flat_map in Hsw.
    destruct Hsw as [n [Hn Hnw]]. unfold nonterm_node_warns in Hnw.
    destruct (ntn_eva_before n) eqn:Hbef; simpl in Hnw; [| contradiction].
    destruct (ntn_kind n); simpl in Hnw; try contradiction;
      try (destruct (nt_is_closed_cycle cfg (ntn_id n)) eqn:Hcl;
           [destruct Hnw as [Heq | []]; inversion Heq; subst; exists n; repeat split; assumption |
            destruct (ntn_eva_after_empty n && negb (ntn_has_ub_alarm n)); simpl in Hnw;
            [destruct Hnw as [Heq | []]; discriminate | contradiction]]).
    + destruct (nonterm_call_status _ _ _ _ _ _); simpl in Hnw; try contradiction;
        destruct Hnw as [Heq | []]; discriminate.
    + destruct (ntn_eva_after_empty n && negb (ntn_has_ub_alarm n)); simpl in Hnw;
        [destruct Hnw as [Heq | []]; discriminate | contradiction].
  - unfold nonterm_unreach_ret_warns in Hur.
    destruct (negb (nt_ret_reachable cfg) && _); simpl in Hur; [| contradiction].
    destruct Hur as [Heq | []]; discriminate.
  - destruct dc; [| contradiction].
    unfold nonterm_dead_warns in Hdead. rewrite in_flat_map in Hdead.
    destruct Hdead as [n [_ Hnd]].
    destruct (ntn_syntactic_dead n); simpl in Hnd; [| contradiction].
    destruct Hnd as [Heq | []]; discriminate.
Qed.

Theorem nonterm_dead_code_monotonic : forall cfg w,
  In w (nonterm_analyze cfg false) ->
  In w (nonterm_analyze cfg true).
Proof.
  intros cfg w Hin. unfold nonterm_analyze in *.
  rewrite !in_app_iff in *.
  destruct Hin as [H1 | [H2 | []]]; auto.
Qed.

Theorem nonterm_sound :
  (forall cfg dc s,
    dg_edges_wf (nt_graph cfg) ->
    In (NTWarnCycle s) (nonterm_analyze cfg dc) ->
    dg_path_plus (nt_graph cfg) s s /\ ~ dg_path (nt_graph cfg) s (nt_ret cfg)) /\
  (forall cfg dc n,
    In n (nt_nodes cfg) ->
    ntn_eva_before n = true ->
    (ntn_kind n = NTLoop \/ ntn_kind n = NTGoto) ->
    nt_is_closed_cycle cfg (ntn_id n) = true ->
    In (NTWarnCycle (ntn_id n)) (nonterm_analyze cfg dc)) /\
  (forall cfg w,
    In w (nonterm_analyze cfg false) ->
    In w (nonterm_analyze cfg true)) /\
  (forall stf is_rec has_asgn is_ex aft ub,
    (ub = true -> nonterm_call_status stf is_rec has_asgn is_ex aft ub = NTCUbAlarm) /\
    (ub = false -> is_ex = true ->
      nonterm_call_status stf is_rec has_asgn is_ex aft ub = NTCExitIgnored) /\
    (ub = false -> is_ex = false -> (stf = true \/ is_rec = true) ->
      nonterm_call_status stf is_rec has_asgn is_ex aft ub = NTCNonTerm)).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros cfg dc s Hwf Hin.
    destruct (nt_warn_cycle_origin cfg dc s Hin) as [n [Hn [Hid [_ Hcl]]]].
    assert (Hs_in : z_mem s (nt_node_ids cfg) = true).
    { rewrite z_mem_iff. unfold nt_node_ids. rewrite in_map_iff.
      exists n. split; [exact Hid | exact Hn]. }
    exact (nt_closed_cycle_implies_cycle_and_no_ret cfg s Hwf Hs_in Hcl).
  - intros cfg dc n Hn Hbef Hk Hcl.
    unfold nonterm_analyze. rewrite in_app_iff. left.
    unfold nonterm_stmt_warns. rewrite in_flat_map.
    exists n. split; [exact Hn |].
    unfold nonterm_node_warns. rewrite Hbef. simpl.
    destruct Hk as [Hk | Hk]; rewrite Hk, Hcl; left; reflexivity.
  - apply nonterm_dead_code_monotonic.
  - intros stf is_rec has_asgn is_ex aft ub.
    repeat match goal with |- _ /\ _ => split end.
    + intro Hub. subst. reflexivity.
    + intros Hub Hex. subst. reflexivity.
    + intros Hub Hex Hdiv. subst. unfold nonterm_call_status. simpl.
      destruct Hdiv as [H1 | H2]; subst; simpl;
        [reflexivity | rewrite orb_true_r; reflexivity].
Qed.

(** Concrete separation witnesses for SP-28 and SP-29. *)

Definition sp28_goto_cfg : nt_cfg :=
  mkNTCfg
    [ mkNTNode 0 NTOther true false false false;
      mkNTNode 1 NTGoto  true false false false;
      mkNTNode 2 NTRet   false false false false ]
    [ (0, 1); (1, 1) ]
    0 2.

Theorem sp28_witness_goto_and_dead_code :
  In (NTWarnCycle 1) (nonterm_analyze sp28_goto_cfg true) /\
  In (NTWarnUnreachReturn 2) (nonterm_analyze sp28_goto_cfg true) /\
  nonterm_analyze_upstream sp28_goto_cfg true = [].
Proof.
  vm_compute. repeat split; auto.
Qed.

Theorem sp29_witness_spec_rec_ub_exit :
  nonterm_call_status true false true false false false = NTCNonTerm /\
  nonterm_call_status_upstream true false true false false false = NTCTerminates /\
  nonterm_call_status false true true false false false = NTCNonTerm /\
  nonterm_call_status_upstream false true true false false false = NTCTerminates /\
  nonterm_call_status false false false false true true = NTCUbAlarm /\
  nonterm_call_status_upstream false false false false true true = NTCNonTerm /\
  nonterm_call_status false false false true true false = NTCExitIgnored /\
  nonterm_call_status_upstream false false false true true false = NTCNonTerm.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ======================================================================== *)
(** ** Part 2: volatile Plugin (SP-30, SP-31)                                *)
(** ======================================================================== *)

Inductive vpath : Type :=
  | VPVar (id : Z)
  | VPDeref (inner : vpath)
  | VPField (inner : vpath) (fld : Z)
  | VPIndex (inner : vpath) (idx : option Z).

Definition opt_Z_eqb (o1 o2 : option Z) : bool :=
  match o1, o2 with
  | None, None => true
  | Some a, Some b => Z.eqb a b
  | _, _ => false
  end.

Fixpoint vpath_eqb (p1 p2 : vpath) : bool :=
  match p1, p2 with
  | VPVar a, VPVar b => Z.eqb a b
  | VPDeref q1, VPDeref q2 => vpath_eqb q1 q2
  | VPField q1 f1, VPField q2 f2 => vpath_eqb q1 q2 && Z.eqb f1 f2
  | VPIndex q1 i1, VPIndex q2 i2 => vpath_eqb q1 q2 && opt_Z_eqb i1 i2
  | _, _ => false
  end.

Lemma opt_Z_eqb_eq : forall o1 o2, opt_Z_eqb o1 o2 = true <-> o1 = o2.
Proof.
  intros [a |] [b |]; simpl; try (split; congruence).
  rewrite Z.eqb_eq. split; congruence.
Qed.

Lemma vpath_eqb_eq : forall p1 p2, vpath_eqb p1 p2 = true <-> p1 = p2.
Proof.
  induction p1 as [a | q1 IH | q1 IH f1 | q1 IH i1];
    intros [b | q2 | q2 f2 | q2 i2]; simpl; try (split; congruence).
  - rewrite Z.eqb_eq. split; congruence.
  - rewrite IH. split; congruence.
  - rewrite andb_true_iff, IH, Z.eqb_eq. split; [intros [? ?]; congruence | intro H; inversion H; auto].
  - rewrite andb_true_iff, IH, opt_Z_eqb_eq. split; [intros [? ?]; congruence | intro H; inversion H; auto].
Qed.

Inductive vbase_type : Type :=
  | VBTInt
  | VBTUint
  | VBTPtr (pt_const : bool) (pt_vol : bool) (pt_base : vbase_type).

Fixpoint vbase_type_eqb (t1 t2 : vbase_type) : bool :=
  match t1, t2 with
  | VBTInt, VBTInt => true
  | VBTUint, VBTUint => true
  | VBTPtr c1 v1 b1, VBTPtr c2 v2 b2 =>
      Bool.eqb c1 c2 && Bool.eqb v1 v2 && vbase_type_eqb b1 b2
  | _, _ => false
  end.

Record vqual_type : Type := mkVQType {
  vqt_const : bool; vqt_vol : bool; vqt_base : vbase_type;
}.

Definition vol_type_compat (is_write : bool) (lv_ty hook_ty : vqual_type) : bool :=
  vqt_vol lv_ty &&
  vqt_vol hook_ty &&
  vbase_type_eqb (vqt_base lv_ty) (vqt_base hook_ty) &&
  (if is_write then negb (vqt_const lv_ty) else true).

Record vol_binding : Type := mkVolBinding {
  vb_path : vpath;
  vb_type : vqual_type;
  vb_read_hook : option fun_id;
  vb_write_hook : option fun_id;
}.

(** SP-30: Exact path + qualifier/type matching vs upstream path erasure. *)

Definition vol_match_lpath
  (is_write : bool) (lv_path : vpath) (lv_ty : vqual_type) (b : vol_binding) : bool :=
  vpath_eqb lv_path (vb_path b) &&
  vol_type_compat is_write lv_ty (vb_type b).

Fixpoint vol_norm_upstream (p : vpath) : vpath :=
  match p with
  | VPVar x => VPVar x
  | VPDeref q => vol_norm_upstream q
  | VPField q f => VPField (vol_norm_upstream q) f
  | VPIndex q _ => vol_norm_upstream q
  end.

Definition vol_match_lpath_upstream (lv_path : vpath) (b : vol_binding) : bool :=
  vpath_eqb (vol_norm_upstream lv_path) (vol_norm_upstream (vb_path b)).

Fixpoint vol_lookup_hook
  (is_write : bool) (lv_path : vpath) (lv_ty : vqual_type)
  (bs : list vol_binding) : option fun_id :=
  match bs with
  | [] => None
  | b :: tl =>
      if vol_match_lpath is_write lv_path lv_ty b then
        if is_write then vb_write_hook b else vb_read_hook b
      else vol_lookup_hook is_write lv_path lv_ty tl
  end.

Fixpoint vol_lookup_hook_upstream
  (is_write : bool) (lv_path : vpath)
  (bs : list vol_binding) : option fun_id :=
  match bs with
  | [] => None
  | b :: tl =>
      if vol_match_lpath_upstream lv_path b then
        if is_write then vb_write_hook b else vb_read_hook b
      else vol_lookup_hook_upstream is_write lv_path tl
  end.

(** SP-31: Instruction rewriter with Local_init, const volatile, bitfield guard,
    and call-pointer stub signature validation. *)

Record stub_sig : Type := mkStubSig {
  ss_first_is_fun_ptr : bool; ss_expected_arity : nat; ss_actual_args : nat;
}.

Definition stub_arity_wf (st : stub_sig) : bool :=
  ss_first_is_fun_ptr st && Nat.eqb (ss_expected_arity st) (S (ss_actual_args st)).

Inductive vol_instr : Type :=
  | VISet (lv : vpath) (ty : vqual_type) (is_bitfield : bool) (val : Z)
  | VIRead (lv : vpath) (ty : vqual_type) (is_bitfield : bool)
  | VILocalInitAssign (lv : vpath) (ty : vqual_type) (is_bitfield : bool) (val : Z)
  | VILocalInitCons (lv : vpath) (ty : vqual_type) (is_bitfield : bool) (callee : fun_id)
  | VICallPtr (st : stub_sig) (stub_id : fun_id).

Definition is_local_init (ins : vol_instr) : bool :=
  match ins with
  | VILocalInitAssign _ _ _ _ | VILocalInitCons _ _ _ _ => true
  | _ => false
  end.

Definition instr_is_bitfield (ins : vol_instr) : bool :=
  match ins with
  | VISet _ _ bf _ | VIRead _ _ bf | VILocalInitAssign _ _ bf _ | VILocalInitCons _ _ bf _ => bf
  | VICallPtr _ _ => false
  end.

Inductive vol_rewrite_res : Type :=
  | VRHookWrite (hook : fun_id) (lv : vpath) (ty : vqual_type) (val : Z)
  | VRHookRead (hook : fun_id) (lv : vpath) (ty : vqual_type)
  | VRHookConsWrite (callee : fun_id) (hook : fun_id) (lv : vpath) (ty : vqual_type)
  | VRStubCall (stub_id : fun_id) (arity : nat)
  | VRKeep (ins : vol_instr)
  | VRReject (code : Z)
  | VRCrash.

Definition vol_rewrite_instr (bs : list vol_binding) (ins : vol_instr) : vol_rewrite_res :=
  match ins with
  | VISet lv ty bf val =>
      if bf then VRReject 1
      else match vol_lookup_hook true lv ty bs with
           | Some h => VRHookWrite h lv ty val
           | None => VRKeep ins
           end
  | VIRead lv ty bf =>
      if bf then VRReject 1
      else match vol_lookup_hook false lv ty bs with
           | Some h => VRHookRead h lv ty
           | None => VRKeep ins
           end
  | VILocalInitAssign lv ty bf val =>
      if bf then VRReject 1
      else match vol_lookup_hook true lv ty bs with
           | Some h => VRHookWrite h lv ty val
           | None => VRKeep ins
           end
  | VILocalInitCons lv ty bf callee =>
      if bf then VRReject 1
      else match vol_lookup_hook true lv ty bs with
           | Some h => VRHookConsWrite callee h lv ty
           | None => VRKeep ins
           end
  | VICallPtr st sid =>
      if stub_arity_wf st then VRStubCall sid (ss_expected_arity st)
      else VRReject 2
  end.

Definition vol_rewrite_instr_upstream (bs : list vol_binding) (ins : vol_instr) : vol_rewrite_res :=
  match ins with
  | VISet lv ty bf val =>
      match vol_lookup_hook_upstream true lv bs with
      | Some h => if bf then VRCrash else VRHookWrite h lv ty val
      | None => VRKeep ins
      end
  | VIRead lv ty bf =>
      if vqt_const ty then VRKeep ins
      else match vol_lookup_hook_upstream false lv bs with
           | Some h => if bf then VRCrash else VRHookRead h lv ty
           | None => VRKeep ins
           end
  | VILocalInitAssign _ _ _ _ => VRKeep ins
  | VILocalInitCons _ _ _ _ => VRKeep ins
  | VICallPtr st sid =>
      if stub_arity_wf st then VRStubCall sid (ss_expected_arity st)
      else VRCrash
  end.

(** Concrete volatile event extraction for 1-to-1 hook preservation. *)

Inductive vol_event : Type :=
  | VEvWrite (lv : vpath) (val : Z)
  | VEvRead (lv : vpath)
  | VEvConsWrite (callee : fun_id) (lv : vpath)
  | VEvCallPtr (sid : fun_id).

Definition instr_vol_event (ins : vol_instr) : vol_event :=
  match ins with
  | VISet lv _ _ val => VEvWrite lv val
  | VIRead lv _ _ => VEvRead lv
  | VILocalInitAssign lv _ _ val => VEvWrite lv val
  | VILocalInitCons lv _ _ callee => VEvConsWrite callee lv
  | VICallPtr _ sid => VEvCallPtr sid
  end.

Definition rewrite_res_event (r : vol_rewrite_res) : option vol_event :=
  match r with
  | VRHookWrite _ lv _ val => Some (VEvWrite lv val)
  | VRHookRead _ lv _ => Some (VEvRead lv)
  | VRHookConsWrite callee _ lv _ => Some (VEvConsWrite callee lv)
  | VRStubCall sid _ => Some (VEvCallPtr sid)
  | VRKeep ins => Some (instr_vol_event ins)
  | VRReject _ | VRCrash => None
  end.

Definition instr_admissible (ins : vol_instr) : Prop :=
  match ins with
  | VISet _ _ bf _ | VIRead _ _ bf | VILocalInitAssign _ _ bf _ | VILocalInitCons _ _ bf _ =>
      bf = false
  | VICallPtr st _ => stub_arity_wf st = true
  end.

Lemma vol_lookup_hook_spec : forall is_write lv ty bs h,
  vol_lookup_hook is_write lv ty bs = Some h ->
  exists b, In b bs /\
            vb_path b = lv /\
            vol_type_compat is_write ty (vb_type b) = true /\
            (if is_write then vb_write_hook b else vb_read_hook b) = Some h.
Proof.
  intros is_write lv ty bs h. induction bs as [| b tl IH]; simpl; [discriminate |].
  destruct (vol_match_lpath is_write lv ty b) eqn:Hm.
  - intro Hh. unfold vol_match_lpath in Hm. rewrite andb_true_iff, vpath_eqb_eq in Hm.
    destruct Hm as [Hp Hty].
    exists b. repeat split; [left; reflexivity | symmetry; exact Hp | exact Hty | exact Hh].
  - intro Hh. destruct (IH Hh) as [b' [Hin [Hp [Hty Hhk]]]].
    exists b'. repeat split; [right; exact Hin | exact Hp | exact Hty | exact Hhk].
Qed.

Definition vol_res_wf (bs : list vol_binding) (ins : vol_instr) (r : vol_rewrite_res) : Prop :=
  r <> VRCrash /\
  match r with
  | VRHookWrite h lv ty _ =>
      instr_is_bitfield ins = false /\
      exists b, In b bs /\ vb_path b = lv /\ vol_type_compat true ty (vb_type b) = true /\
                vb_write_hook b = Some h
  | VRHookRead h lv ty =>
      instr_is_bitfield ins = false /\
      exists b, In b bs /\ vb_path b = lv /\ vol_type_compat false ty (vb_type b) = true /\
                vb_read_hook b = Some h
  | VRHookConsWrite _ h lv ty =>
      instr_is_bitfield ins = false /\
      exists b, In b bs /\ vb_path b = lv /\ vol_type_compat true ty (vb_type b) = true /\
                vb_write_hook b = Some h
  | VRStubCall _ ar =>
      exists st sid, ins = VICallPtr st sid /\ stub_arity_wf st = true /\ ss_expected_arity st = ar
  | VRKeep _ | VRReject _ => True
  | VRCrash => False
  end.

Theorem volatile_hook_sound :
  (forall bs ins, vol_rewrite_instr bs ins <> VRCrash) /\
  (forall bs ins, vol_res_wf bs ins (vol_rewrite_instr bs ins)) /\
  (forall bs prog,
    Forall instr_admissible prog ->
    map (fun ins => rewrite_res_event (vol_rewrite_instr bs ins)) prog =
    map (fun ins => Some (instr_vol_event ins)) prog).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros bs ins. destruct ins; simpl;
      try (destruct is_bitfield; [discriminate | destruct (vol_lookup_hook _ _ _ _); discriminate]).
    destruct (stub_arity_wf st); discriminate.
  - intros bs ins. destruct ins; simpl;
      try (destruct is_bitfield; [split; [discriminate | exact I] |];
           destruct (vol_lookup_hook _ lv ty bs) as [h |] eqn:Hl;
           [split; [discriminate | split; [reflexivity | eapply vol_lookup_hook_spec; exact Hl]] |
            split; [discriminate | exact I]]).
    destruct (stub_arity_wf st) eqn:Hwf; [| split; [discriminate | exact I]].
    split; [discriminate |]. exists st, stub_id. repeat split; assumption.
  - intros bs prog Hall. induction prog as [| ins tl IH]; [reflexivity |].
    inversion Hall as [| x l Hx Htl]; subst. simpl. f_equal; [| apply IH; exact Htl].
    destruct ins; simpl in *; subst;
      try (destruct (vol_lookup_hook _ lv ty bs); reflexivity).
    rewrite Hx. reflexivity.
Qed.

(** Concrete separation witnesses for SP-30 and SP-31. *)

Definition sp30_ty_vol_int : vqual_type := mkVQType false true VBTInt.
Definition sp30_ty_vol_ptr : vqual_type := mkVQType false true (VBTPtr false true VBTInt).
Definition sp30_ty_const_vol_int : vqual_type := mkVQType true true VBTInt.

Definition sp30_bind_deref : vol_binding :=
  mkVolBinding (VPDeref (VPVar 1)) sp30_ty_vol_int (Some 10) None.

Definition sp30_bind_arr0 : vol_binding :=
  mkVolBinding (VPIndex (VPVar 2) (Some 0)) sp30_ty_vol_int (Some 20) None.

Theorem sp30_witness_lpath_conflation :
  vol_match_lpath false (VPVar 1) sp30_ty_vol_ptr sp30_bind_deref = false /\
  vol_match_lpath_upstream (VPVar 1) sp30_bind_deref = true /\
  vol_match_lpath false (VPIndex (VPVar 2) (Some 1)) sp30_ty_vol_int sp30_bind_arr0 = false /\
  vol_match_lpath_upstream (VPIndex (VPVar 2) (Some 1)) sp30_bind_arr0 = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Definition sp31_bindings : list vol_binding :=
  [ mkVolBinding (VPVar 1) sp30_ty_vol_int (Some 10) (Some 11) ].

Theorem sp31_witness_init_const_bitfield_stub :
  (* VOL-4: Local_init AssignInit & ConsInit *)
  vol_rewrite_instr sp31_bindings (VILocalInitAssign (VPVar 1) sp30_ty_vol_int false 42) =
    VRHookWrite 11 (VPVar 1) sp30_ty_vol_int 42 /\
  vol_rewrite_instr_upstream sp31_bindings (VILocalInitAssign (VPVar 1) sp30_ty_vol_int false 42) =
    VRKeep (VILocalInitAssign (VPVar 1) sp30_ty_vol_int false 42) /\
  (* VOL-5: const volatile read *)
  vol_rewrite_instr sp31_bindings (VIRead (VPVar 1) sp30_ty_const_vol_int false) =
    VRHookRead 10 (VPVar 1) sp30_ty_const_vol_int /\
  vol_rewrite_instr_upstream sp31_bindings (VIRead (VPVar 1) sp30_ty_const_vol_int false) =
    VRKeep (VIRead (VPVar 1) sp30_ty_const_vol_int false) /\
  (* VOL-3: bitfield guard *)
  vol_rewrite_instr sp31_bindings (VISet (VPVar 1) sp30_ty_vol_int true 5) = VRReject 1 /\
  vol_rewrite_instr_upstream sp31_bindings (VISet (VPVar 1) sp30_ty_vol_int true 5) = VRCrash /\
  (* VOL-6 / VOL-7: malformed call-pointer stub *)
  vol_rewrite_instr sp31_bindings (VICallPtr (mkStubSig false 2 1) 99) = VRReject 2 /\
  vol_rewrite_instr_upstream sp31_bindings (VICallPtr (mkStubSig false 2 1) 99) = VRCrash /\
  vol_rewrite_instr sp31_bindings (VICallPtr (mkStubSig true 3 1) 99) = VRReject 2 /\
  vol_rewrite_instr_upstream sp31_bindings (VICallPtr (mkStubSig true 3 1) 99) = VRCrash.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ======================================================================== *)
(** ** Part 3: security_slicing Plugin (SP-32, SP-33)                        *)
(** ======================================================================== *)

Inductive ipdg_edge_kind : Type := EDData | EDAddr | EDCtrl | EDInCtrl.

Record ipdg_edge : Type := mkIPdgEdge {
  ie_src : stmt_id; ie_dst : stmt_id; ie_kind : ipdg_edge_kind;
}.

Inductive pdg_status : Type := PdgExact (edges : list ipdg_edge) | PdgTop | PdgBottom.

Record ipdg : Type := mkIPdg { ipdg_nodes : zone; ipdg_status : pdg_status }.

Definition ipdg_fwd_edges (es : list ipdg_edge) : list (Z * Z) :=
  map (fun e => (ie_src e, ie_dst e)) es.

Definition ipdg_bwd_edges (es : list ipdg_edge) : list (Z * Z) :=
  map (fun e => (ie_dst e, ie_src e)) es.

Definition ipdg_edge_kept_upstream (e : ipdg_edge) : bool :=
  match ie_kind e with
  | EDData | EDCtrl => true
  | EDAddr | EDInCtrl => false
  end.

(** SP-32: Verified backward and forward slicing across ALL 4 edge kinds. *)

Definition sec_slice_bwd (g : ipdg) (sinks : zone) : zone :=
  match ipdg_status g with
  | PdgExact es => dg_reach (mkDGraph (ipdg_nodes g) (ipdg_bwd_edges es)) sinks
  | PdgTop => ipdg_nodes g
  | PdgBottom => z_empty
  end.

Definition sec_slice_fwd (g : ipdg) (seeds : zone) : zone :=
  match ipdg_status g with
  | PdgExact es => dg_reach (mkDGraph (ipdg_nodes g) (ipdg_fwd_edges es)) seeds
  | PdgTop => ipdg_nodes g
  | PdgBottom => z_empty
  end.

Definition sec_slice_upstream (is_fwd : bool) (g : ipdg) (roots : zone) : zone :=
  match ipdg_status g with
  | PdgExact es =>
      let es' := filter ipdg_edge_kept_upstream es in
      let pairs := if is_fwd then ipdg_fwd_edges es' else ipdg_bwd_edges es' in
      dg_reach (mkDGraph (ipdg_nodes g) pairs) roots
  | PdgTop => z_empty
  | PdgBottom => z_empty
  end.

(** SP-33: Total handling of PdgTop (sound over-approximation, zero crash). *)

Inductive sec_top_res : Type := SecSlice (nodes : zone) | SecCrashTop.

Definition sec_handle_top (g : ipdg) (is_impact : bool) (seeds : zone) : sec_top_res :=
  let _ := is_impact in
  SecSlice (sec_slice_fwd g seeds).

Definition sec_handle_top_upstream (g : ipdg) (is_impact : bool) (seeds : zone) : sec_top_res :=
  match ipdg_status g with
  | PdgExact _ => SecSlice (sec_slice_upstream true g seeds)
  | PdgTop => if is_impact then SecCrashTop else SecSlice z_empty
  | PdgBottom => if is_impact then SecCrashTop else SecSlice z_empty
  end.

(** Semantic non-interference model for security_slicing. *)

Definition ipdg_wf (g : ipdg) : Prop :=
  match ipdg_status g with
  | PdgExact es =>
      forall e, In e es ->
        z_mem (ie_src e) (ipdg_nodes g) = true /\
        z_mem (ie_dst e) (ipdg_nodes g) = true
  | PdgTop | PdgBottom => True
  end.

Definition ipdg_sem_sound
  (g : ipdg) (node_sem : stmt_id -> store -> (stmt_id -> Z) -> Z) : Prop :=
  match ipdg_status g with
  | PdgExact es =>
      forall u s1 s2 prev1 prev2,
        z_mem u (ipdg_nodes g) = true ->
        s1 u = s2 u ->
        (forall e, In e es -> ie_dst e = u -> prev1 (ie_src e) = prev2 (ie_src e)) ->
        node_sem u s1 prev1 = node_sem u s2 prev2
  | PdgTop =>
      forall u s1 s2 prev1 prev2,
        z_mem u (ipdg_nodes g) = true ->
        agree_on (ipdg_nodes g) s1 s2 ->
        (forall p, z_mem p (ipdg_nodes g) = true -> prev1 p = prev2 p) ->
        node_sem u s1 prev1 = node_sem u s2 prev2
  | PdgBottom => True
  end.

Fixpoint sec_eval_steps
  (node_sem : stmt_id -> store -> (stmt_id -> Z) -> Z)
  (k : nat) (s0 : store) (u : stmt_id) : Z :=
  match k with
  | O => s0 u
  | S k' => node_sem u s0 (sec_eval_steps node_sem k' s0)
  end.

Lemma ipdg_bwd_edges_wf : forall ns es,
  (forall e, In e es -> z_mem (ie_src e) ns = true /\ z_mem (ie_dst e) ns = true) ->
  dg_edges_wf (mkDGraph ns (ipdg_bwd_edges es)).
Proof.
  intros ns es Hwf u v Hin. simpl in *.
  unfold ipdg_bwd_edges in Hin. rewrite in_map_iff in Hin.
  destruct Hin as [e [Heq Hin]]. inversion Heq; subst.
  destruct (Hwf e Hin) as [Hs Hd]. split; assumption.
Qed.

Lemma ipdg_fwd_edges_wf : forall ns es,
  (forall e, In e es -> z_mem (ie_src e) ns = true /\ z_mem (ie_dst e) ns = true) ->
  dg_edges_wf (mkDGraph ns (ipdg_fwd_edges es)).
Proof.
  intros ns es Hwf u v Hin. simpl in *.
  unfold ipdg_fwd_edges in Hin. rewrite in_map_iff in Hin.
  destruct Hin as [e [Heq Hin]]. inversion Heq; subst.
  apply Hwf. exact Hin.
Qed.

Theorem security_slicing_noninterference :
  forall g node_sem sink s1 s2 k,
    ipdg_wf g ->
    ipdg_sem_sound g node_sem ->
    ipdg_status g <> PdgBottom ->
    z_mem sink (ipdg_nodes g) = true ->
    agree_on (sec_slice_bwd g (z_singleton sink)) s1 s2 ->
    sec_eval_steps node_sem k s1 sink = sec_eval_steps node_sem k s2 sink.
Proof.
  intros [ns st] node_sem sink s1 s2 k Hwf Hsem Hnbot Hsink Hag.
  simpl in *.
  assert (Hinv : forall n u,
    z_mem u (sec_slice_bwd (mkIPdg ns st) (z_singleton sink)) = true ->
    sec_eval_steps node_sem n s1 u = sec_eval_steps node_sem n s2 u).
  { induction n as [| n' IH]; intros u Hu; simpl.
    - apply Hag. exact Hu.
    - destruct st as [es | |]; simpl in *.
      + assert (Hbwf : dg_edges_wf (mkDGraph ns (ipdg_bwd_edges es)))
          by (apply ipdg_bwd_edges_wf; exact Hwf).
        assert (Hun : z_mem u ns = true).
        { destruct (dg_reach_sound _ _ _ Hbwf Hu) as [r [_ Hpath]].
          exact (dg_path_end_in_nodes _ _ _ Hpath). }
        apply Hsem; [exact Hun | apply Hag; exact Hu |].
        intros e He Hdst. apply IH.
        eapply dg_reach_closed; [exact Hbwf | exact Hu |].
        simpl. unfold ipdg_bwd_edges. rewrite in_map_iff.
        exists e. subst. split; [reflexivity | exact He].
      + apply Hsem; [exact Hu | exact Hag |].
        intros p Hp. apply IH. exact Hp.
      + contradiction. }
  apply Hinv.
  destruct st as [es | |]; simpl in *.
  - apply dg_reach_contains_roots; [simpl; rewrite Z.eqb_refl; reflexivity | exact Hsink].
  - exact Hsink.
  - contradiction.
Qed.

Corollary security_slicing_secret_disjoint_noninterference :
  forall g node_sem sink secrets s1 s2 k,
    ipdg_wf g ->
    ipdg_sem_sound g node_sem ->
    ipdg_status g <> PdgBottom ->
    z_mem sink (ipdg_nodes g) = true ->
    (forall x, z_mem x secrets = false -> s1 x = s2 x) ->
    z_intersects secrets (sec_slice_bwd g (z_singleton sink)) = false ->
    sec_eval_steps node_sem k s1 sink = sec_eval_steps node_sem k s2 sink.
Proof.
  intros g node_sem sink secrets s1 s2 k Hwf Hsem Hnbot Hsink Hdiff Hdisj.
  eapply security_slicing_noninterference; eauto.
  intros x Hx. apply Hdiff.
  destruct (z_mem x secrets) eqn:Hxs; [| reflexivity].
  exfalso.
  assert (Hint : z_intersects secrets (sec_slice_bwd g (z_singleton sink)) = true).
  { rewrite z_intersects_spec. exists x. split; assumption. }
  rewrite Hint in Hdisj. discriminate.
Qed.

Theorem security_slicing_top_sound :
  (forall g is_impact seeds, sec_handle_top g is_impact seeds <> SecCrashTop) /\
  (forall g is_impact seeds,
    ipdg_status g = PdgTop ->
    sec_handle_top g is_impact seeds = SecSlice (ipdg_nodes g)) /\
  (forall ns es seeds u,
    (forall e, In e es -> z_mem (ie_src e) ns = true /\ z_mem (ie_dst e) ns = true) ->
    z_mem u (sec_slice_fwd (mkIPdg ns (PdgExact es)) seeds) = true ->
    z_mem u (sec_slice_fwd (mkIPdg ns PdgTop) seeds) = true).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros g is_impact seeds. unfold sec_handle_top. discriminate.
  - intros [ns st] is_impact seeds Htop. simpl in *. subst. reflexivity.
  - intros ns es seeds u Hwf Hu. simpl in *.
    apply ipdg_fwd_edges_wf in Hwf.
    destruct (dg_reach_sound _ _ _ Hwf Hu) as [r [_ Hpath]].
    exact (dg_path_end_in_nodes _ _ _ Hpath).
Qed.

(** Concrete separation witnesses for SP-32 and SP-33. *)

Definition sp32_addr_ipdg : ipdg :=
  mkIPdg [1; 2; 3]
    (PdgExact [ mkIPdgEdge 1 2 EDAddr; mkIPdgEdge 2 3 EDData ]).

Definition sp32_inctrl_ipdg : ipdg :=
  mkIPdg [1; 2; 3]
    (PdgExact [ mkIPdgEdge 1 2 EDInCtrl; mkIPdgEdge 2 3 EDCtrl ]).

Theorem sp32_witness_addr_and_inctrl :
  z_mem 1 (sec_slice_bwd sp32_addr_ipdg [3]) = true /\
  z_mem 1 (sec_slice_upstream false sp32_addr_ipdg [3]) = false /\
  z_mem 3 (sec_slice_fwd sp32_addr_ipdg [1]) = true /\
  z_mem 3 (sec_slice_upstream true sp32_addr_ipdg [1]) = false /\
  z_mem 1 (sec_slice_bwd sp32_inctrl_ipdg [3]) = true /\
  z_mem 1 (sec_slice_upstream false sp32_inctrl_ipdg [3]) = false /\
  z_mem 3 (sec_slice_fwd sp32_inctrl_ipdg [1]) = true /\
  z_mem 3 (sec_slice_upstream true sp32_inctrl_ipdg [1]) = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Definition sp33_top_ipdg : ipdg := mkIPdg [1; 2; 3] PdgTop.

Theorem sp33_witness_pdg_top :
  sec_handle_top sp33_top_ipdg true [1] = SecSlice [1; 2; 3] /\
  sec_handle_top_upstream sp33_top_ipdg true [1] = SecCrashTop /\
  sec_handle_top sp33_top_ipdg false [1] = SecSlice [1; 2; 3] /\
  sec_handle_top_upstream sp33_top_ipdg false [1] = SecSlice [].
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ======================================================================== *)
(** ** Part 4: constant_propagation Plugin (SP-34, SP-35, SP-36)             *)
(** ======================================================================== *)

Inductive cp_val : Type :=
  | CPInt (n : Z)
  | CPFloatBits (sig_bits : Z) (is_finite : bool)
  | CPPtr (is_heap : bool) (elem_sz : Z) (off : Z).

Definition cp_val_to_z (v : cp_val) : Z :=
  match v with CPInt n => n | CPFloatBits b _ => b | CPPtr _ _ off => off end.

Inductive cp_binop : Type := CPBAdd | CPBSub | CPBMul | CPBDiv.

Inductive cp_expr : Type :=
  | CPEConst (v : cp_val)
  | CPEVar (x : loc) (is_vol : bool)
  | CPEDeref (ptr : cp_expr) (ptr_is_vol : bool) (target_loc : loc)
  | CPEBinop (op : cp_binop) (e1 e2 : cp_expr).

Fixpoint cp_has_volatile (e : cp_expr) : bool :=
  match e with
  | CPEConst _ => false
  | CPEVar _ is_vol => is_vol
  | CPEDeref ptr ptr_is_vol _ => ptr_is_vol || cp_has_volatile ptr
  | CPEBinop _ e1 e2 => cp_has_volatile e1 || cp_has_volatile e2
  end.

Inductive cp_event : Type := CPEvVolRead (x : loc).

Fixpoint cp_eval (s : store) (env_vol : store) (e : cp_expr)
  : option (Z * list cp_event) :=
  match e with
  | CPEConst v => Some (cp_val_to_z v, [])
  | CPEVar x is_vol =>
      if is_vol then Some (env_vol x, [CPEvVolRead x])
      else Some (s x, [])
  | CPEDeref ptr ptr_is_vol tgt =>
      match cp_eval s env_vol ptr with
      | None => None
      | Some (_, tr) =>
          if ptr_is_vol then Some (env_vol tgt, tr ++ [CPEvVolRead tgt])
          else Some (s tgt, tr)
      end
  | CPEBinop op e1 e2 =>
      match cp_eval s env_vol e1, cp_eval s env_vol e2 with
      | Some (v1, tr1), Some (v2, tr2) =>
          match op with
          | CPBAdd => Some (v1 + v2, tr1 ++ tr2)
          | CPBSub => Some (v1 - v2, tr1 ++ tr2)
          | CPBMul => Some (v1 * v2, tr1 ++ tr2)
          | CPBDiv =>
              if Z.eqb v2 0 then None
              else Some (Z.quot v1 v2, tr1 ++ tr2)
          end
      | _, _ => None
      end
  end.

Lemma cp_eval_no_volatile_trace : forall s env_vol e v tr,
  cp_has_volatile e = false ->
  cp_eval s env_vol e = Some (v, tr) ->
  tr = [].
Proof.
  intros s env_vol e. induction e as [val | x is_vol | ptr IH ptr_vol tgt | op e1 IH1 e2 IH2];
    intros v tr Hnv Hev; simpl in *.
  - inversion Hev. reflexivity.
  - rewrite Hnv in Hev. inversion Hev. reflexivity.
  - rewrite orb_false_iff in Hnv. destruct Hnv as [Hpv Hptr].
    rewrite Hpv in Hev. destruct (cp_eval s env_vol ptr) as [[vp trp] |] eqn:Ep;
      [| discriminate].
    inversion Hev; subst. eapply IH; [exact Hptr | reflexivity].
  - rewrite orb_false_iff in Hnv. destruct Hnv as [Hv1 Hv2].
    destruct (cp_eval s env_vol e1) as [[v1 tr1] |] eqn:E1; [| discriminate].
    destruct (cp_eval s env_vol e2) as [[v2 tr2] |] eqn:E2; [| discriminate].
    assert (Ht1 : tr1 = []) by (eapply IH1; eauto).
    assert (Ht2 : tr2 = []) by (eapply IH2; eauto).
    subst. destruct op; simpl in Hev;
      try (inversion Hev; reflexivity).
    destruct (Z.eqb v2 0); [discriminate | inversion Hev; reflexivity].
Qed.

(** SP-34: Volatile-preserving constant folding vs upstream volatile erasure. *)

Definition cp_fold_expr (e : cp_expr) (eva_cand : option cp_val) : cp_expr :=
  if cp_has_volatile e then e
  else match eva_cand with
       | Some v => CPEConst v
       | None => e
       end.

Definition cp_fold_expr_upstream (e : cp_expr) (eva_cand : option cp_val) : cp_expr :=
  match eva_cand with
  | Some v => CPEConst v
  | None => e
  end.

(** SP-35: Bit-exact finite float literal formatting vs upstream 12-digit
    truncation and invalid inf emission. *)

Inductive cp_float_lit : Type :=
  CFLHexExact (bits : Z) | CFLDecTrunc (trunc_bits : Z) | CFLInvalidInf.

Definition cp_format_float (sig_bits : Z) (is_finite : bool) : option cp_float_lit :=
  if is_finite then Some (CFLHexExact sig_bits) else None.

Definition cp_format_float_upstream (sig_bits : Z) (is_finite : bool) : option cp_float_lit :=
  if is_finite then Some (CFLDecTrunc (Z.div sig_bits 8192))
  else Some CFLInvalidInf.

Definition cp_parse_float (lit : cp_float_lit) : option cp_val :=
  match lit with
  | CFLHexExact bits => Some (CPFloatBits bits true)
  | CFLDecTrunc tbits => Some (CPFloatBits (tbits * 8192) true)
  | CFLInvalidInf => None
  end.

(** SP-36: UB-alarm, heap-pointer, and zero-sized-type folding guards. *)

Inductive cp_guard_res : Type :=
  CPFoldVal (v : cp_val) | CPFoldPtrIndex (idx : Z) (rem : Z) | CPNoFold | CPCrashDivZero.

Definition cp_guard_fold (has_ub_alarm : bool) (cand : cp_val) : cp_guard_res :=
  if has_ub_alarm then CPNoFold
  else match cand with
       | CPInt n => CPFoldVal (CPInt n)
       | CPFloatBits b fin =>
           if fin then CPFoldVal (CPFloatBits b true) else CPNoFold
       | CPPtr is_heap elem_sz off =>
           if is_heap then CPNoFold
           else if Z.ltb 0 elem_sz then
             CPFoldPtrIndex (Z.div off elem_sz) (Z.modulo off elem_sz)
           else CPNoFold
       end.

Definition cp_guard_fold_upstream
  (has_ub_alarm : bool) (scf_logic : bool) (cand : cp_val) : cp_guard_res :=
  let _ := has_ub_alarm in
  match cand with
  | CPInt n => CPFoldVal (CPInt n)
  | CPFloatBits b fin => CPFoldVal (CPFloatBits b fin)
  | CPPtr is_heap elem_sz off =>
      if is_heap && negb scf_logic then CPNoFold
      else if Z.eqb elem_sz 0 then CPCrashDivZero
      else CPFoldPtrIndex (Z.div off elem_sz) (Z.modulo off elem_sz)
  end.

(** Unified verified constant-propagation folder combining SP-34..SP-36. *)

Definition cp_fold_verified
  (e : cp_expr) (has_ub_alarm : bool) (eva_cand : option cp_val) : cp_expr :=
  match eva_cand with
  | None => e
  | Some cand =>
      match cp_guard_fold has_ub_alarm cand with
      | CPFoldVal v => cp_fold_expr e (Some v)
      | _ => e
      end
  end.

(** Soundness of Eva's alarm-free singleton evaluation assumption. *)
Definition cp_eva_sound
  (s env_vol : store) (e : cp_expr) (has_ub_alarm : bool) (eva_cand : option cp_val) : Prop :=
  has_ub_alarm = false ->
  forall v, eva_cand = Some v ->
    exists tr, cp_eval s env_vol e = Some (cp_val_to_z v, tr).

Theorem constant_propagation_sound :
  (* 1. Preserves concrete value, volatile event trace, and UB faults *)
  (forall s env_vol e has_ub_alarm eva_cand,
    cp_eva_sound s env_vol e has_ub_alarm eva_cand ->
    cp_eval s env_vol (cp_fold_verified e has_ub_alarm eva_cand) =
    cp_eval s env_vol e) /\
  (* 2. IEEE-754 float bit roundtrip, injectivity, and non-finite rejection *)
  (forall b,
    exists lit, cp_format_float b true = Some lit /\
                cp_parse_float lit = Some (CPFloatBits b true)) /\
  (forall b1 b2,
    cp_format_float b1 true = cp_format_float b2 true -> b1 = b2) /\
  (forall b, cp_format_float b false = None) /\
  (* 3. UB alarm blocks folding *)
  (forall cand, cp_guard_fold true cand = CPNoFold) /\
  (* 4. Heap pointers never replaced by static globals *)
  (forall ub sz off, cp_guard_fold ub (CPPtr true sz off) = CPNoFold) /\
  (* 5. Total on zero-sized types and exact Euclidean division when folded *)
  (forall ub cand, cp_guard_fold ub cand <> CPCrashDivZero) /\
  (forall ub is_heap sz off q r,
    cp_guard_fold ub (CPPtr is_heap sz off) = CPFoldPtrIndex q r ->
    ub = false /\ is_heap = false /\ 0 < sz /\ off = sz * q + r /\ 0 <= r < sz).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros s env_vol e has_ub_alarm eva_cand Heva.
    unfold cp_fold_verified.
    destruct eva_cand as [cand |]; [| reflexivity].
    destruct has_ub_alarm; [reflexivity |].
    unfold cp_guard_fold.
    destruct cand as [n | b fin | is_heap sz off].
    + unfold cp_fold_expr. destruct (cp_has_volatile e) eqn:Hvol; [reflexivity |].
      destruct (Heva eq_refl (CPInt n) eq_refl) as [tr Htr].
      pose proof (cp_eval_no_volatile_trace s env_vol e n tr Hvol Htr) as Htr0.
      subst. simpl. symmetry. exact Htr.
    + destruct fin; [| reflexivity].
      unfold cp_fold_expr. destruct (cp_has_volatile e) eqn:Hvol; [reflexivity |].
      destruct (Heva eq_refl (CPFloatBits b true) eq_refl) as [tr Htr].
      pose proof (cp_eval_no_volatile_trace s env_vol e b tr Hvol Htr) as Htr0.
      subst. simpl. symmetry. exact Htr.
    + destruct is_heap; [reflexivity |].
      destruct (0 <? sz); reflexivity.
  - intro b. exists (CFLHexExact b). split; reflexivity.
  - intros b1 b2 Heq. simpl in Heq. inversion Heq. reflexivity.
  - intro b. reflexivity.
  - intro cand. reflexivity.
  - intros ub sz off. destruct ub; reflexivity.
  - intros ub cand. destruct ub; [discriminate |].
    destruct cand as [n | b fin | is_heap sz off]; simpl; try discriminate.
    + destruct fin; discriminate.
    + destruct is_heap; [discriminate | destruct (Z.ltb 0 sz); discriminate].
  - intros ub is_heap sz off q r Heq.
    unfold cp_guard_fold in Heq.
    destruct ub; [discriminate |].
    destruct is_heap; [discriminate |].
    destruct (Z.ltb 0 sz) eqn:Hsz; [| discriminate].
    apply Z.ltb_lt in Hsz. inversion Heq; subst.
    repeat split; try reflexivity; try lia.
    + apply Z.div_mod. lia.
    + destruct (Z.mod_pos_bound off sz Hsz). exact H.
    + destruct (Z.mod_pos_bound off sz Hsz). exact H0.
Qed.

(** Concrete separation witnesses for SP-34, SP-35, and SP-36. *)

Definition sp34_vol_mul_zero : cp_expr :=
  CPEBinop CPBMul (CPEVar 1 true) (CPEConst (CPInt 0)).

Definition sp34_vol_deref : cp_expr :=
  CPEDeref (CPEConst (CPInt 1)) true 1.

Theorem sp34_witness_volatile_fold :
  let s : store := fun _ => 5 in
  let ev : store := fun _ => 5 in
  cp_eval s ev (cp_fold_expr sp34_vol_mul_zero (Some (CPInt 0))) =
    Some (0, [CPEvVolRead 1]) /\
  cp_eval s ev (cp_fold_expr_upstream sp34_vol_mul_zero (Some (CPInt 0))) =
    Some (0, []) /\
  cp_eval s ev (cp_fold_expr sp34_vol_deref (Some (CPInt 5))) =
    Some (5, [CPEvVolRead 1]) /\
  cp_eval s ev (cp_fold_expr_upstream sp34_vol_deref (Some (CPInt 5))) =
    Some (5, []).
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem sp35_witness_float_prec_and_inf :
  (* Distinct 53-bit significands near 1/3 preserved by verified, collapsed by upstream *)
  cp_format_float 6004799503160661 true <> cp_format_float 6004799503160662 true /\
  cp_format_float_upstream 6004799503160661 true =
    cp_format_float_upstream 6004799503160662 true /\
  (* Non-finite +inf rejected by verified, emitted as invalid C by upstream *)
  cp_format_float 0 false = None /\
  cp_format_float_upstream 0 false = Some CFLInvalidInf /\
  cp_parse_float CFLInvalidInf = None.
Proof.
  repeat match goal with |- _ /\ _ => split end;
    [intro H; discriminate | vm_compute; reflexivity | reflexivity | reflexivity | reflexivity].
Qed.

Theorem sp36_witness_ub_heap_zst :
  (* CP-5: UB alarm blocks folding *)
  cp_guard_fold true (CPInt 10) = CPNoFold /\
  cp_guard_fold_upstream true false (CPInt 10) = CPFoldVal (CPInt 10) /\
  (* CP-6: Heap pointer never replaced under -scf-logic *)
  cp_guard_fold false (CPPtr true 4 0) = CPNoFold /\
  cp_guard_fold_upstream false true (CPPtr true 4 0) = CPFoldPtrIndex 0 0 /\
  (* CP-4: Zero-sized type guarded against Division_by_zero *)
  cp_guard_fold false (CPPtr false 0 0) = CPNoFold /\
  cp_guard_fold_upstream false false (CPPtr false 0 0) = CPCrashDivZero.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.
