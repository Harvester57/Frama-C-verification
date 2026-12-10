(** * WgCfgFrontier: Unstructured goto cycles, wpReached, and CFG constructors

    Formalization of Area 4 control-flow frontiers of Frama-C 35.0~~dev WP:
    - Section 1: Unstructured [goto] CFGs & variant-based [goto]-cycle
      termination ([cfgCalculus.ml], [CfgCompiler.ml]): generalizing beyond
      natural loops ([NonNaturalLoop]) via cut-point invariants and
      well-founded integer variants, plus [remove_dumb_gotos] soundness.
    - Section 2: Reachability / smoke-test classifier ([wpReached.ml]):
      verified [is_pred_const_fixed] vs upstream [Por] bug
      ([wpReached.ml:60-63]) and sound fixpoint reachability vs cyclic
      memo-DFS bug ([wpReached.ml:166-177]).
    - Section 3: [__attribute__((constructor))] functions with arbitrary
      control flow (branches, loops, indirect pointer writes, priority order)
      and global initializer retention soundness ([cfgInit.ml], [cfgWP.ml]).

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: Unstructured goto CFG & variant-based cycle termination        *)
(* ========================================================================= *)

Definition cstate := nat -> Z.

Definition cupd (st : cstate) (x : nat) (v : Z) : cstate :=
  fun y => if Nat.eqb x y then v else st y.

Inductive cexpr : Type :=
  | CEVar : nat -> cexpr
  | CECst : Z -> cexpr
  | CEAdd : cexpr -> cexpr -> cexpr
  | CESub : cexpr -> cexpr -> cexpr.

Inductive cpred : Type :=
  | CPTrue : cpred
  | CPFalse : cpred
  | CPEq : cexpr -> cexpr -> cpred
  | CPLe : cexpr -> cexpr -> cpred
  | CPLt : cexpr -> cexpr -> cpred
  | CPNot : cpred -> cpred
  | CPAnd : cpred -> cpred -> cpred
  | CPOr : cpred -> cpred -> cpred.

Fixpoint cexpr_eval (st : cstate) (e : cexpr) : Z :=
  match e with
  | CEVar x => st x
  | CECst z => z
  | CEAdd a b => cexpr_eval st a + cexpr_eval st b
  | CESub a b => cexpr_eval st a - cexpr_eval st b
  end.

Fixpoint cpred_eval (st : cstate) (p : cpred) : bool :=
  match p with
  | CPTrue => true
  | CPFalse => false
  | CPEq a b => Z.eqb (cexpr_eval st a) (cexpr_eval st b)
  | CPLe a b => Z.leb (cexpr_eval st a) (cexpr_eval st b)
  | CPLt a b => Z.ltb (cexpr_eval st a) (cexpr_eval st b)
  | CPNot q => negb (cpred_eval st q)
  | CPAnd p1 p2 => cpred_eval st p1 && cpred_eval st p2
  | CPOr p1 p2 => cpred_eval st p1 || cpred_eval st p2
  end.

(** Arbitrary-edge CFG instruction allowing unstructured [goto] cycles. *)
Inductive cinstr : Type :=
  | CIAssign : nat -> cexpr -> nat -> cinstr
  | CIAssert : cpred -> nat -> cinstr
  | CIGoto : nat -> cinstr
  | CIBranch : cpred -> nat -> nat -> cinstr
  | CIReturn : cexpr -> cinstr.

Definition cfg := nat -> cinstr.

Inductive cfg_step (g : cfg) : nat * cstate -> nat * cstate -> Prop :=
  | CSAssign : forall pc st x e nxt,
      g pc = CIAssign x e nxt ->
      cfg_step g (pc, st) (nxt, cupd st x (cexpr_eval st e))
  | CSAssertOk : forall pc st p nxt,
      g pc = CIAssert p nxt ->
      cpred_eval st p = true ->
      cfg_step g (pc, st) (nxt, st)
  | CSGoto : forall pc st nxt,
      g pc = CIGoto nxt ->
      cfg_step g (pc, st) (nxt, st)
  | CSBranchTrue : forall pc st c nt ne,
      g pc = CIBranch c nt ne ->
      cpred_eval st c = true ->
      cfg_step g (pc, st) (nt, st)
  | CSBranchFalse : forall pc st c nt ne,
      g pc = CIBranch c nt ne ->
      cpred_eval st c = false ->
      cfg_step g (pc, st) (ne, st).

Definition cfg_fails (g : cfg) (cfg_st : nat * cstate) : Prop :=
  let '(pc, st) := cfg_st in
  exists p nxt, g pc = CIAssert p nxt /\ cpred_eval st p = false.

Definition cfg_returns (g : cfg) (cfg_st : nat * cstate) (v : Z) : Prop :=
  let '(pc, st) := cfg_st in
  exists e, g pc = CIReturn e /\ cexpr_eval st e = v.

Inductive cfg_steps (g : cfg) : nat * cstate -> nat * cstate -> Prop :=
  | CStepsRefl : forall s, cfg_steps g s s
  | CStepsCons : forall s1 s2 s3, cfg_step g s1 s2 -> cfg_steps g s2 s3 -> cfg_steps g s1 s3.

(** Partial-correctness VCs over cut-point invariants [inv : nat -> cstate -> Prop]. *)
Definition cfg_vcs_partial (g : cfg) (inv : nat -> cstate -> Prop) (post : Z -> Prop) : Prop :=
  forall pc st, inv pc st ->
  match g pc with
  | CIAssign x e nxt => inv nxt (cupd st x (cexpr_eval st e))
  | CIAssert p nxt => cpred_eval st p = true /\ inv nxt st
  | CIGoto nxt => inv nxt st
  | CIBranch c nt ne =>
      (cpred_eval st c = true -> inv nt st) /\
      (cpred_eval st c = false -> inv ne st)
  | CIReturn e => post (cexpr_eval st e)
  end.

Lemma cfg_step_preserves_inv : forall g inv post pc st pc' st',
  cfg_vcs_partial g inv post ->
  inv pc st ->
  cfg_step g (pc, st) (pc', st') ->
  inv pc' st'.
Proof.
  intros g inv post pc st pc' st' Hvc Hi Hst.
  specialize (Hvc pc st Hi).
  inversion Hst as [????? Eg | ???? Eg Hp | ??? Eg | ????? Eg Hc | ????? Eg Hc]; subst;
    rewrite Eg in Hvc; try exact Hvc.
  - exact (proj2 Hvc).
  - exact (proj1 Hvc Hc).
  - exact (proj2 Hvc Hc).
Qed.

Lemma cfg_steps_preserves_inv : forall g inv post s1 s2,
  cfg_vcs_partial g inv post ->
  inv (fst s1) (snd s1) ->
  cfg_steps g s1 s2 ->
  inv (fst s2) (snd s2).
Proof.
  intros g inv post s1 s2 Hvc Hi Hst.
  induction Hst as [s | [pc1 st1] [pc2 st2] s3 H1 H2 IH]; [exact Hi|].
  apply IH. exact (cfg_step_preserves_inv g inv post pc1 st1 pc2 st2 Hvc Hi H1).
Qed.

Theorem goto_cfg_partial_sound : forall g inv post pc0 st0 pc st,
  cfg_vcs_partial g inv post ->
  inv pc0 st0 ->
  cfg_steps g (pc0, st0) (pc, st) ->
  ~ cfg_fails g (pc, st) /\ (forall v, cfg_returns g (pc, st) v -> post v).
Proof.
  intros g inv post pc0 st0 pc st Hvc Hi0 Hsteps.
  pose proof (cfg_steps_preserves_inv g inv post (pc0, st0) (pc, st) Hvc Hi0 Hsteps) as Hi.
  simpl in Hi. specialize (Hvc pc st Hi). split.
  - intros [p [nxt [Hg Hf]]]. rewrite Hg in Hvc. destruct Hvc as [Ht _]. congruence.
  - intros v [e [Hg Hv]]. rewrite Hg in Hvc. subst v. exact Hvc.
Qed.

(** Total-correctness variant VCs for arbitrary unstructured [goto] cycles:
    every step strictly decreases a non-negative integer measure [var]. *)
Definition cfg_vcs_variant (g : cfg) (inv : nat -> cstate -> Prop) (var : nat -> cstate -> Z) : Prop :=
  forall pc st, inv pc st ->
  0 <= var pc st /\
  match g pc with
  | CIAssign x e nxt => var nxt (cupd st x (cexpr_eval st e)) < var pc st
  | CIAssert _ nxt => var nxt st < var pc st
  | CIGoto nxt => var nxt st < var pc st
  | CIBranch c nt ne =>
      (cpred_eval st c = true -> var nt st < var pc st) /\
      (cpred_eval st c = false -> var ne st < var pc st)
  | CIReturn _ => True
  end.

Lemma goto_cycle_terminates_aux : forall g inv post var n pc st,
  cfg_vcs_partial g inv post ->
  cfg_vcs_variant g inv var ->
  inv pc st ->
  var pc st <= Z.of_nat n ->
  exists pc' st' v, cfg_steps g (pc, st) (pc', st') /\ cfg_returns g (pc', st') v /\ post v.
Proof.
  intros g inv post var n. induction n as [|n IH]; intros pc st Hvc Hvar Hi Hle.
  - pose proof (Hvc pc st Hi) as Hvc0.
    pose proof (Hvar pc st Hi) as [Hv0 Hvstep].
    destruct (g pc) eqn:Eg.
    + pose proof (proj1 (Hvar _ _ Hvc0)) as Hvn. lia.
    + destruct Hvc0 as [Hp Hi']. pose proof (proj1 (Hvar _ _ Hi')) as Hvn. lia.
    + pose proof (proj1 (Hvar _ _ Hvc0)) as Hvn. lia.
    + destruct (cpred_eval st c) eqn:Ec.
      * pose proof (proj1 (Hvar _ _ (proj1 Hvc0 eq_refl))) as Hvn.
        specialize (proj1 Hvstep eq_refl). lia.
      * pose proof (proj1 (Hvar _ _ (proj2 Hvc0 eq_refl))) as Hvn.
        specialize (proj2 Hvstep eq_refl). lia.
    + exists pc, st, (cexpr_eval st c). repeat split; [constructor | exists c; auto | exact Hvc0].
  - pose proof (Hvc pc st Hi) as Hvc0.
    pose proof (Hvar pc st Hi) as [Hv0 Hvstep].
    destruct (g pc) eqn:Eg.
    + destruct (IH n1 (cupd st n0 (cexpr_eval st c)) Hvc Hvar Hvc0 ltac:(lia)) as (pc' & st' & v & Hs & Hr & Hp).
      exists pc', st', v. repeat split; [econstructor; [eapply CSAssign; exact Eg | exact Hs] | exact Hr | exact Hp].
    + destruct Hvc0 as [Hok Hi'].
      destruct (IH n0 st Hvc Hvar Hi' ltac:(lia)) as (pc' & st' & v & Hs & Hr & Hp).
      exists pc', st', v. repeat split; [econstructor; [eapply CSAssertOk; [exact Eg | exact Hok] | exact Hs] | exact Hr | exact Hp].
    + destruct (IH n0 st Hvc Hvar Hvc0 ltac:(lia)) as (pc' & st' & v & Hs & Hr & Hp).
      exists pc', st', v. repeat split; [econstructor; [eapply CSGoto; exact Eg | exact Hs] | exact Hr | exact Hp].
    + destruct (cpred_eval st c) eqn:Ec.
      * specialize (proj1 Hvc0 eq_refl) as Hi'. specialize (proj1 Hvstep eq_refl) as Hdec.
        destruct (IH n0 st Hvc Hvar Hi' ltac:(lia)) as (pc' & st' & v & Hs & Hr & Hp).
        exists pc', st', v. repeat split; [econstructor; [eapply CSBranchTrue; [exact Eg | exact Ec] | exact Hs] | exact Hr | exact Hp].
      * specialize (proj2 Hvc0 eq_refl) as Hi'. specialize (proj2 Hvstep eq_refl) as Hdec.
        destruct (IH n1 st Hvc Hvar Hi' ltac:(lia)) as (pc' & st' & v & Hs & Hr & Hp).
        exists pc', st', v. repeat split; [econstructor; [eapply CSBranchFalse; [exact Eg | exact Ec] | exact Hs] | exact Hr | exact Hp].
    + exists pc, st, (cexpr_eval st c). repeat split; [constructor | exists c; auto | exact Hvc0].
Qed.

Theorem goto_cycle_terminates : forall g inv post var pc0 st0,
  cfg_vcs_partial g inv post ->
  cfg_vcs_variant g inv var ->
  inv pc0 st0 ->
  exists pc' st' v, cfg_steps g (pc0, st0) (pc', st') /\ cfg_returns g (pc', st') v /\ post v.
Proof.
  intros g inv post var pc0 st0 Hvc Hvar Hi0.
  pose proof (proj1 (Hvar pc0 st0 Hi0)) as Hnn.
  apply (goto_cycle_terminates_aux g inv post var (Z.to_nat (var pc0 st0)) pc0 st0 Hvc Hvar Hi0).
  lia.
Qed.

(** [CfgCompiler.remove_dumb_gotos] ([CfgCompiler.ml:632-745]):
    collapse chains of unconditional [CIGoto] trampolines safely. *)
Fixpoint resolve_goto (g : cfg) (fuel : nat) (pc : nat) : nat :=
  match fuel with
  | O => pc
  | S f =>
      match g pc with
      | CIGoto nxt => resolve_goto g f nxt
      | _ => pc
      end
  end.

Definition elim_dumb_gotos (g : cfg) (fuel : nat) : cfg :=
  fun pc =>
    match g pc with
    | CIAssign x e nxt => CIAssign x e (resolve_goto g fuel nxt)
    | CIAssert p nxt => CIAssert p (resolve_goto g fuel nxt)
    | CIGoto nxt => CIGoto (resolve_goto g fuel nxt)
    | CIBranch c nt ne => CIBranch c (resolve_goto g fuel nt) (resolve_goto g fuel ne)
    | CIReturn e => CIReturn e
    end.

Lemma resolve_goto_steps : forall g fuel pc st,
  cfg_steps g (pc, st) (resolve_goto g fuel pc, st).
Proof.
  intros g fuel. induction fuel as [|f IH]; intros pc st; simpl; [constructor|].
  destruct (g pc) eqn:Eg; try constructor.
  econstructor; [eapply CSGoto; exact Eg | apply IH].
Qed.

Lemma cfg_steps_trans : forall g s1 s2 s3,
  cfg_steps g s1 s2 -> cfg_steps g s2 s3 -> cfg_steps g s1 s3.
Proof.
  intros g s1 s2 s3 H1 H2. induction H1; [exact H2 | econstructor; eauto].
Qed.

Theorem elim_dumb_gotos_sound : forall g fuel s1 s2,
  cfg_steps (elim_dumb_gotos g fuel) s1 s2 ->
  cfg_steps g s1 s2.
Proof.
  intros g fuel s1 s2 H.
  induction H as [s | [pc1 st1] [pc2 st2] s3 Hst Hrest IH]; [constructor|].
  apply cfg_steps_trans with (s2 := (pc2, st2)); [|exact IH].
  inversion Hst as [????? H | ???? H H0 | ??? H | ????? H H0 | ????? H H0]; subst;
    unfold elim_dumb_gotos in H; destruct (g pc1) eqn:Eg; try discriminate;
    injection H; intros; subst.
  - econstructor; [eapply CSAssign; exact Eg | apply resolve_goto_steps].
  - econstructor; [eapply CSAssertOk; [exact Eg | exact H0] | apply resolve_goto_steps].
  - econstructor; [eapply CSGoto; exact Eg | apply resolve_goto_steps].
  - econstructor; [eapply CSBranchTrue; [exact Eg | exact H0] | apply resolve_goto_steps].
  - econstructor; [eapply CSBranchFalse; [exact Eg | exact H0] | apply resolve_goto_steps].
Qed.

(* ========================================================================= *)
(* Section 2: wpReached dead-code & reachability classifier (wpReached.ml)   *)
(* ========================================================================= *)

Inductive rpred : Type :=
  | RPTrue : rpred
  | RPFalse : rpred
  | RPAtom : nat -> rpred
  | RPNot : rpred -> rpred
  | RPAnd : rpred -> rpred -> rpred
  | RPOr : rpred -> rpred -> rpred
  | RPImp : rpred -> rpred -> rpred.

Fixpoint rpred_eval (val : nat -> bool) (p : rpred) : bool :=
  match p with
  | RPTrue => true
  | RPFalse => false
  | RPAtom a => val a
  | RPNot q => negb (rpred_eval val q)
  | RPAnd p1 p2 => rpred_eval val p1 && rpred_eval val p2
  | RPOr p1 p2 => rpred_eval val p1 || rpred_eval val p2
  | RPImp p1 p2 => negb (rpred_eval val p1) || rpred_eval val p2
  end.

(** Verified [is_predicate] ([wpReached.ml:48-68] fixed):
    For [RPOr p q], [cond = true] uses [||] and [cond = false] uses [&&]. *)
Fixpoint is_pred_const_fixed (cond : bool) (p : rpred) : bool :=
  match p with
  | RPFalse => negb cond
  | RPTrue => cond
  | RPAtom _ => false
  | RPNot q => is_pred_const_fixed (negb cond) q
  | RPAnd p1 p2 =>
      if cond then is_pred_const_fixed true p1 && is_pred_const_fixed true p2
      else is_pred_const_fixed false p1 || is_pred_const_fixed false p2
  | RPOr p1 p2 =>
      if cond then is_pred_const_fixed true p1 || is_pred_const_fixed true p2
      else is_pred_const_fixed false p1 && is_pred_const_fixed false p2
  | RPImp p1 p2 =>
      if cond then is_pred_const_fixed false p1 || is_pred_const_fixed true p2
      else is_pred_const_fixed true p1 && is_pred_const_fixed false p2
  end.

(** Faithful upstream model of [wpReached.ml:48-68]:
    Lines 60-63 copy-pasted [Pand]'s [&&] / [||] into [Por]!
    Refuted in [NegativeWitnesses.v]. *)
Fixpoint is_pred_const_upstream (cond : bool) (p : rpred) : bool :=
  match p with
  | RPFalse => negb cond
  | RPTrue => cond
  | RPAtom _ => false
  | RPNot q => is_pred_const_upstream (negb cond) q
  | RPAnd p1 p2 =>
      if cond then is_pred_const_upstream true p1 && is_pred_const_upstream true p2
      else is_pred_const_upstream false p1 || is_pred_const_upstream false p2
  | RPOr p1 p2 =>
      if cond then is_pred_const_upstream true p1 && is_pred_const_upstream true p2
      else is_pred_const_upstream false p1 || is_pred_const_upstream false p2
  | RPImp p1 p2 =>
      if cond then is_pred_const_upstream false p1 || is_pred_const_upstream true p2
      else is_pred_const_upstream true p1 && is_pred_const_upstream false p2
  end.

Theorem is_pred_const_fixed_sound : forall p cond val,
  is_pred_const_fixed cond p = true ->
  rpred_eval val p = cond.
Proof.
  induction p; intros cond val H; simpl in *.
  - destruct cond; [reflexivity | discriminate].
  - destruct cond; [discriminate | reflexivity].
  - discriminate.
  - rewrite (IHp (negb cond) val H). apply negb_involutive.
  - destruct cond.
    + apply andb_true_iff in H; destruct H as [H1 H2].
      rewrite (IHp1 true val H1), (IHp2 true val H2). reflexivity.
    + apply orb_true_iff in H; destruct H as [H1 | H2].
      * rewrite (IHp1 false val H1). reflexivity.
      * rewrite (IHp2 false val H2), andb_false_r. reflexivity.
  - destruct cond.
    + apply orb_true_iff in H; destruct H as [H1 | H2].
      * rewrite (IHp1 true val H1). reflexivity.
      * rewrite (IHp2 true val H2), orb_true_r. reflexivity.
    + apply andb_true_iff in H; destruct H as [H1 H2].
      rewrite (IHp1 false val H1), (IHp2 false val H2). reflexivity.
  - destruct cond.
    + apply orb_true_iff in H; destruct H as [H1 | H2].
      * rewrite (IHp1 false val H1). reflexivity.
      * rewrite (IHp2 true val H2), orb_true_r. reflexivity.
    + apply andb_true_iff in H; destruct H as [H1 H2].
      rewrite (IHp1 true val H1), (IHp2 false val H2). reflexivity.
Qed.

(** Sound forward reachability fixpoint (replaces cyclic memo-DFS in [wpReached.ml:166-177]). *)
Fixpoint reach_step (adj : nat -> list nat) (frontier : list nat) : list nat :=
  match frontier with
  | [] => []
  | u :: rest => u :: adj u ++ reach_step adj rest
  end.

Fixpoint compute_reachable_fixed (adj : nat -> list nat) (steps : nat) (entry : nat) : list nat :=
  match steps with
  | O => [entry]
  | S k => reach_step adj (compute_reachable_fixed adj k entry)
  end.

Inductive graph_path (adj : nat -> list nat) : nat -> nat -> nat -> Prop :=
  | GPZero : forall u, graph_path adj 0%nat u u
  | GPStep : forall k u v w,
      graph_path adj k u v -> In w (adj v) -> graph_path adj (S k) u w.

Lemma reach_step_mono : forall adj l u,
  In u l -> In u (reach_step adj l).
Proof.
  intros adj l u H. induction l as [|x xs IH]; simpl in *; [exact H|].
  destruct H as [<- | H]; [left; reflexivity | right; apply in_or_app; right; apply IH; exact H].
Qed.

Lemma reach_step_edge : forall adj l u v,
  In u l -> In v (adj u) -> In v (reach_step adj l).
Proof.
  intros adj l u v Hu Hv. induction l as [|x xs IH]; simpl in *; [contradiction|].
  destruct Hu as [<- | Hu].
  - right. apply in_or_app; left; exact Hv.
  - right. apply in_or_app; right; apply IH; exact Hu.
Qed.

Theorem compute_reachable_fixed_complete : forall adj k entry target,
  graph_path adj k entry target ->
  forall n, (k <= n)%nat ->
  In target (compute_reachable_fixed adj n entry).
Proof.
  intros adj k entry target Hp.
  induction Hp as [u | k u v w Hp IH Hedge]; intros n Hkn.
  - induction n as [|n IHn]; simpl; [left; reflexivity | apply reach_step_mono; apply IHn; lia].
  - destruct n as [|n]; [lia|]. simpl.
    apply reach_step_edge with (u := v); [apply IH; lia | exact Hedge].
Qed.

(* ========================================================================= *)
(* Section 3: __attribute__((constructor)) functions with control flow       *)
(* ========================================================================= *)

Inductive ctor_stmt : Type :=
  | CSkip : ctor_stmt
  | CWriteGlob : nat -> cexpr -> ctor_stmt
  | CWriteIndirect : ctor_stmt
  | CSeq : ctor_stmt -> ctor_stmt -> ctor_stmt
  | CIf : cpred -> ctor_stmt -> ctor_stmt -> ctor_stmt
  | CWhile : nat -> cpred -> ctor_stmt -> ctor_stmt.

(** Operational relation [ctor_exec is_const s st st'] for constructors with
    arbitrary branches, bounded loops, and arbitrary non-const indirect writes. *)
Inductive ctor_exec (is_const : nat -> bool) : ctor_stmt -> cstate -> cstate -> Prop :=
  | CESkip : forall st, ctor_exec is_const CSkip st st
  | CEWriteGlob : forall g e st,
      is_const g = false ->
      ctor_exec is_const (CWriteGlob g e) st (cupd st g (cexpr_eval st e))
  | CEWriteIndirect : forall st st',
      (forall g, is_const g = true -> st' g = st g) ->
      ctor_exec is_const CWriteIndirect st st'
  | CESeq : forall s1 s2 st1 st2 st3,
      ctor_exec is_const s1 st1 st2 ->
      ctor_exec is_const s2 st2 st3 ->
      ctor_exec is_const (CSeq s1 s2) st1 st3
  | CEIfTrue : forall c s1 s2 st st',
      cpred_eval st c = true ->
      ctor_exec is_const s1 st st' ->
      ctor_exec is_const (CIf c s1 s2) st st'
  | CEIfFalse : forall c s1 s2 st st',
      cpred_eval st c = false ->
      ctor_exec is_const s2 st st' ->
      ctor_exec is_const (CIf c s1 s2) st st'
  | CEWhileZero : forall c b st,
      ctor_exec is_const (CWhile 0%nat c b) st st
  | CEWhileFalse : forall k c b st,
      cpred_eval st c = false ->
      ctor_exec is_const (CWhile (S k) c b) st st
  | CEWhileTrue : forall k c b st1 st2 st3,
      cpred_eval st1 c = true ->
      ctor_exec is_const b st1 st2 ->
      ctor_exec is_const (CWhile k c b) st2 st3 ->
      ctor_exec is_const (CWhile (S k) c b) st1 st3.

Inductive ctors_exec (is_const : nat -> bool) : list (Z * ctor_stmt) -> cstate -> cstate -> Prop :=
  | CEsNil : forall st, ctors_exec is_const [] st st
  | CEsCons : forall prio s rest st1 st2 st3,
      ctor_exec is_const s st1 st2 ->
      ctors_exec is_const rest st2 st3 ->
      ctors_exec is_const ((prio, s) :: rest) st1 st3.

(** Static may-write analysis: returns [(may_write_unknown, explicit_globals)]. *)
Fixpoint ctor_may_write (s : ctor_stmt) : bool * list nat :=
  match s with
  | CSkip => (false, [])
  | CWriteGlob g _ => (false, [g])
  | CWriteIndirect => (true, [])
  | CSeq s1 s2 | CIf _ s1 s2 =>
      let '(u1, w1) := ctor_may_write s1 in
      let '(u2, w2) := ctor_may_write s2 in
      (u1 || u2, w1 ++ w2)
  | CWhile _ _ b => ctor_may_write b
  end.

Fixpoint ctors_may_write (cs : list (Z * ctor_stmt)) : bool * list nat :=
  match cs with
  | [] => (false, [])
  | (_, s) :: rest =>
      let '(u1, w1) := ctor_may_write s in
      let '(u2, w2) := ctors_may_write rest in
      (u1 || u2, w1 ++ w2)
  end.

Definition retained_inits_after_ctors
    (all_globs : list nat) (is_const : nat -> bool) (cs : list (Z * ctor_stmt)) : list nat :=
  let '(unk, written) := ctors_may_write cs in
  filter (fun g =>
    is_const g || (negb unk && negb (existsb (Nat.eqb g) written))) all_globs.

Lemma ctor_exec_preserves_unwritten : forall is_const s st st',
  ctor_exec is_const s st st' ->
  forall g,
    (is_const g = true \/ (fst (ctor_may_write s) = false /\ ~ In g (snd (ctor_may_write s)))) ->
    st' g = st g.
Proof.
  intros is_const s st st' Hexec.
  induction Hexec; intros g1 Hkeep; simpl in *.
  - reflexivity.
  - unfold cupd. destruct (Nat.eqb g g1) eqn:Eg; [|reflexivity].
    apply Nat.eqb_eq in Eg; subst g1.
    destruct Hkeep as [Hc | [_ Hnin]]; [congruence | exfalso; apply Hnin; left; reflexivity].
  - destruct Hkeep as [Hc | [Hu _]]; [apply H; exact Hc | discriminate].
  - destruct (ctor_may_write s1) as [u1 w1] eqn:E1.
    destruct (ctor_may_write s2) as [u2 w2] eqn:E2. simpl in Hkeep.
    assert (Hk1 : is_const g1 = true \/ (u1 = false /\ ~ In g1 w1)).
    { destruct Hkeep as [Hc | [Hu Hnin]]; [left; exact Hc|].
      apply orb_false_iff in Hu. right. split; [exact (proj1 Hu) | intro Hin; apply Hnin; apply in_or_app; left; exact Hin]. }
    assert (Hk2 : is_const g1 = true \/ (u2 = false /\ ~ In g1 w2)).
    { destruct Hkeep as [Hc | [Hu Hnin]]; [left; exact Hc|].
      apply orb_false_iff in Hu. right. split; [exact (proj2 Hu) | intro Hin; apply Hnin; apply in_or_app; right; exact Hin]. }
    rewrite (IHHexec2 g1 Hk2). exact (IHHexec1 g1 Hk1).
  - destruct (ctor_may_write s1) as [u1 w1] eqn:E1.
    destruct (ctor_may_write s2) as [u2 w2] eqn:E2. simpl in Hkeep.
    apply IHHexec.
    destruct Hkeep as [Hc | [Hu Hnin]]; [left; exact Hc|].
    apply orb_false_iff in Hu. right. split; [exact (proj1 Hu) | intro Hin; apply Hnin; apply in_or_app; left; exact Hin].
  - destruct (ctor_may_write s1) as [u1 w1] eqn:E1.
    destruct (ctor_may_write s2) as [u2 w2] eqn:E2. simpl in Hkeep.
    apply IHHexec.
    destruct Hkeep as [Hc | [Hu Hnin]]; [left; exact Hc|].
    apply orb_false_iff in Hu. right. split; [exact (proj2 Hu) | intro Hin; apply Hnin; apply in_or_app; right; exact Hin].
  - reflexivity.
  - reflexivity.
  - rewrite (IHHexec2 g1 Hkeep). exact (IHHexec1 g1 Hkeep).
Qed.

Lemma ctors_exec_preserves_unwritten : forall is_const cs st st',
  ctors_exec is_const cs st st' ->
  forall g,
    (is_const g = true \/ (fst (ctors_may_write cs) = false /\ ~ In g (snd (ctors_may_write cs)))) ->
    st' g = st g.
Proof.
  intros is_const cs st st' Hexec.
  induction Hexec; intros g Hkeep; [reflexivity|].
  simpl in Hkeep.
  destruct (ctor_may_write s) as [u1 w1] eqn:E1.
  destruct (ctors_may_write rest) as [u2 w2] eqn:E2. simpl in Hkeep.
  assert (Hk1 : is_const g = true \/ (u1 = false /\ ~ In g w1)).
  { destruct Hkeep as [Hc | [Hu Hnin]]; [left; exact Hc|].
    apply orb_false_iff in Hu. right. split; [exact (proj1 Hu) | intro Hin; apply Hnin; apply in_or_app; left; exact Hin]. }
  assert (Hk2 : is_const g = true \/ (u2 = false /\ ~ In g w2)).
  { destruct Hkeep as [Hc | [Hu Hnin]]; [left; exact Hc|].
    apply orb_false_iff in Hu. right. split; [exact (proj2 Hu) | intro Hin; apply Hnin; apply in_or_app; right; exact Hin]. }
  rewrite (IHHexec g Hk2).
  exact (ctor_exec_preserves_unwritten is_const s st1 st2 H g ltac:(rewrite E1; exact Hk1)).
Qed.

Theorem ctor_cfg_init_hyps_sound : forall all_globs is_const cs st0 st1 g,
  ctors_exec is_const cs st0 st1 ->
  In g (retained_inits_after_ctors all_globs is_const cs) ->
  st1 g = st0 g.
Proof.
  intros all_globs is_const cs st0 st1 g Hexec Hin.
  unfold retained_inits_after_ctors in Hin.
  destruct (ctors_may_write cs) as [unk written] eqn:Emw.
  apply filter_In in Hin. destruct Hin as [_ Hkeep].
  apply ctors_exec_preserves_unwritten with (is_const := is_const) (cs := cs); [exact Hexec|].
  rewrite Emw; simpl.
  apply orb_true_iff in Hkeep. destruct Hkeep as [Hc | Hrest]; [left; exact Hc|].
  apply andb_true_iff in Hrest. destruct Hrest as [Hunk Hnin].
  apply negb_true_iff in Hunk. apply negb_true_iff in Hnin.
  right. split; [exact Hunk|]. intro Hinw.
  assert (Hex : existsb (Nat.eqb g) written = true)
    by (apply existsb_exists; exists g; split; [exact Hinw | apply Nat.eqb_refl]).
  congruence.
Qed.
