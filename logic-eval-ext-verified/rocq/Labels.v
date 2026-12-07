(** * Labels: multi-label [\at(t, L)] and loop annotations.

    - Part 1: terms read the memory at a label among [Here], [Pre],
      [Old], [Post], [LoopEntry], [LoopCurrent], [Init] and the C labels
      of the function.  Eva keeps one abstract state per label it knows
      ([env_state] in eval_terms.ml); a label without a state evaluates to
      the top value (eval_terms.ml: [LoopEntry], [LoopCurrent] and C labels
      during the analysis), never to an error or to a reduction.
    - Part 2: [loop invariant] (eval_annots.ml / transfer_logic.ml): a
      status computed in an abstract state that over-approximates every
      iteration is a sound status for every iteration, [\at(_, LoopEntry)]
      included.
    - Part 3: [loop assigns]: the cells of the clause are forgotten, the
      others keep their value at the loop entry.

    Integer values are [IvalVerified] intervals with congruence. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require Import IvalSpec IvalArith IvalLattice.
From LogicEvalExtVerified Require Import ExtCommon.
Import ListNotations.
Open Scope Z_scope.

Local Abbreviation True := Logic.True (only parsing).
Local Abbreviation False := Logic.False (only parsing).

(** ========================================================================= *)
(** Part 1: terms under labels                                                *)
(** ========================================================================= *)

Inductive label : Type :=
| LHere
| LPre
| LOld
| LPost
| LLoopEntry
| LLoopCurrent
| LInit
| LC (n : nat).

Definition label_eqb (a b : label) : bool :=
  match a, b with
  | LHere, LHere | LPre, LPre | LOld, LOld | LPost, LPost
  | LLoopEntry, LLoopEntry | LLoopCurrent, LLoopCurrent | LInit, LInit => true
  | LC n, LC m => Nat.eqb n m
  | _, _ => false
  end.

Inductive term : Type :=
| TConst (z : Z)
| TCell (x : Z)
| TAdd (t1 t2 : term)
| TAt (l : label) (t : term).

(** Concrete memory: the integer of every cell. *)
Definition cmem : Type := Z -> Z.

(** Concrete environment: the memory at each label that exists at the
    program point ([None] for a label not yet reached). *)
Definition cenv : Type := label -> option cmem.

(** [here] is the label [Here]: [\at] changes it. *)
Fixpoint ceval (e : cenv) (here : label) (t : term) : option Z :=
  match t with
  | TConst z => Some z
  | TCell x => match e here with Some m => Some (m x) | None => None end
  | TAdd t1 t2 =>
      match ceval e here t1, ceval e here t2 with
      | Some a, Some b => Some (a + b)
      | _, _ => None
      end
  | TAt l t1 => ceval e l t1
  end.

Definition amem : Type := Z -> itv.
Definition aenv : Type := label -> option amem.

Definition wf_amem (a : amem) : Prop := forall x, wf (a x).
Definition gamma_mem (a : amem) (m : cmem) : Prop := forall x, gamma (a x) (m x).

(** An abstract environment is sound for a concrete one when every label
    it knows exists concretely, in a memory it over-approximates. *)
Definition gamma_env (a : aenv) (c : cenv) : Prop :=
  forall l am, a l = Some am -> wf_amem am /\ exists m, c l = Some m /\ gamma_mem am m.

(** [None] is the top value. *)
Fixpoint aeval (a : aenv) (here : label) (t : term) : option itv :=
  match t with
  | TConst z => Some (inject_singleton z)
  | TCell x => match a here with Some am => Some (am x) | None => None end
  | TAdd t1 t2 =>
      match aeval a here t1, aeval a here t2 with
      | Some i1, Some i2 => Some (add i1 i2)
      | _, _ => None
      end
  | TAt l t1 => aeval a l t1
  end.

Definition in_opt (o : option itv) (v : Z) : Prop :=
  match o with None => True | Some t => gamma t v end.

Definition wf_opt (o : option itv) : Prop :=
  match o with None => True | Some t => wf t end.

Theorem aeval_sound : forall a c t here v,
  gamma_env a c -> ceval c here t = Some v ->
  wf_opt (aeval a here t) /\ in_opt (aeval a here t) v.
Proof.
  intros a c t. induction t as [z | x | t1 IH1 t2 IH2 | l t IH]; intros here v Hg Hc; simpl in *.
  - inversion Hc; subst. split; [apply inject_singleton_wf | apply inject_singleton_sound; reflexivity].
  - destruct (a here) as [am |] eqn:Ea; [| split; exact I].
    destruct (Hg here am Ea) as [Hw [m [Hm Hgm]]].
    rewrite Hm in Hc. inversion Hc; subst. split; [apply Hw | apply Hgm].
  - destruct (ceval c here t1) as [v1 |] eqn:E1, (ceval c here t2) as [v2 |] eqn:E2; try discriminate.
    inversion Hc; subst.
    destruct (IH1 here v1 Hg E1) as [W1 G1], (IH2 here v2 Hg E2) as [W2 G2].
    destruct (aeval a here t1), (aeval a here t2); simpl in *; try (split; exact I).
    split; [apply add_wf; assumption | apply add_sound; assumption].
  - exact (IH l v Hg Hc).
Qed.

(** A label without a state gives the top value: the evaluation never
    reduces or rejects a state because of a missing label. *)
Theorem missing_label_top : forall a l t, a l = None -> aeval a l (TAt l (TCell t)) = None.
Proof. intros a l t H. simpl. rewrite H. reflexivity. Qed.

(** [Old] in a postcondition is the state of [Pre]: an environment built
    with the same abstract state at both labels keeps [aeval_sound]. *)
Definition post_env (pre post : amem) : aenv :=
  fun l => match l with
           | LPre | LOld => Some pre
           | LHere | LPost => Some post
           | _ => None
           end.

Definition post_cenv (pre post : cmem) : cenv :=
  fun l => match l with
           | LPre | LOld => Some pre
           | LHere | LPost => Some post
           | _ => None
           end.

Theorem post_env_sound : forall pre post mpre mpost,
  wf_amem pre -> wf_amem post -> gamma_mem pre mpre -> gamma_mem post mpost ->
  gamma_env (post_env pre post) (post_cenv mpre mpost).
Proof.
  intros pre post mpre mpost W1 W2 G1 G2 l am H.
  destruct l; simpl in H; try discriminate; inversion H; subst;
    (split; [assumption | eexists; split; [reflexivity | assumption]]).
Qed.

(** The relation [t1 <= t2] on intervals. *)
Definition a_le (o1 o2 : option itv) : status :=
  match o1, o2 with
  | Some t1, Some t2 =>
      match max t1, min t2 with
      | Some h1, Some l2 => if h1 <=? l2 then STrue else
          match min t1, max t2 with
          | Some l1, Some h2 => if h2 <? l1 then SFalse else SUnknown
          | _, _ => SUnknown
          end
      | _, _ =>
          match min t1, max t2 with
          | Some l1, Some h2 => if h2 <? l1 then SFalse else SUnknown
          | _, _ => SUnknown
          end
      end
  | _, _ => SUnknown
  end.

Theorem a_le_sound : forall o1 o2,
  status_sound (fun p => in_opt o1 (fst p) /\ in_opt o2 (snd p))
               (fun p => fst p <= snd p) (a_le o1 o2).
Proof.
  intros [[mn1 mx1 r1 m1] |] [[mn2 mx2 r2 m2] |]; simpl; auto.
  destruct mx1 as [h1 |], mn2 as [l2 |], mn1 as [l1 |], mx2 as [h2 |]; simpl; auto;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c eqn:? end);
    simpl; auto;
    repeat match goal with
           | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
           | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
           end;
    intros [x y] [[A1 [A2 _]] [B1 [B2 _]]]; unfold bound_le, bound_ge in *; simpl in *; lia.
Qed.

(** Status of [\at(t1, L1) <= \at(t2, L2)] at [Here]. *)
Definition eval_le_at (a : aenv) (t1 t2 : term) : status :=
  a_le (aeval a LHere t1) (aeval a LHere t2).

Theorem eval_le_at_sound : forall a t1 t2,
  status_sound (fun c => gamma_env a c /\
                         (exists v1 v2, ceval c LHere t1 = Some v1 /\ ceval c LHere t2 = Some v2))
               (fun c => exists v1 v2, ceval c LHere t1 = Some v1 /\ ceval c LHere t2 = Some v2 /\ v1 <= v2)
               (eval_le_at a t1 t2).
Proof.
  intros a t1 t2. unfold eval_le_at.
  pose proof (a_le_sound (aeval a LHere t1) (aeval a LHere t2)) as H.
  destruct (a_le _ _); simpl in *; auto.
  - intros c [Hg [v1 [v2 [E1 E2]]]].
    pose proof (aeval_sound a c t1 LHere v1 Hg E1) as [_ G1].
    pose proof (aeval_sound a c t2 LHere v2 Hg E2) as [_ G2].
    exists v1, v2. split; [exact E1 | split; [exact E2 | exact (H (v1, v2) (conj G1 G2))]].
  - intros c [Hg [v1 [v2 [E1 E2]]]] [w1 [w2 [F1 [F2 Hle]]]].
    rewrite E1 in F1. rewrite E2 in F2. inversion F1; inversion F2; subst.
    pose proof (aeval_sound a c t1 LHere w1 Hg E1) as [_ G1].
    pose proof (aeval_sound a c t2 LHere w2 Hg E2) as [_ G2].
    exact (H (w1, w2) (conj G1 G2) Hle).
Qed.

(** ========================================================================= *)
(** Part 2: loop invariants                                                   *)
(** ========================================================================= *)

(** States reached at the loop head from the entry state [s0], [step]
    being one iteration of the loop body. *)
Inductive reach {St : Type} (step : St -> St -> Prop) (s0 : St) : St -> Prop :=
| reach_entry : reach step s0 s0
| reach_step : forall s s', reach step s0 s -> step s s' -> reach step s0 s'.

(** A [loop invariant] that may mention [\at(_, LoopEntry)]: a predicate
    of the entry state and of the current state.  Established at entry
    and preserved by an iteration, it holds at every iteration. *)
Theorem loop_invariant_inductive : forall {St : Type} (step : St -> St -> Prop) (I : St -> St -> Prop) s0,
  I s0 s0 ->
  (forall s s', reach step s0 s -> I s0 s -> step s s' -> I s0 s') ->
  forall s, reach step s0 s -> I s0 s.
Proof.
  intros St step I s0 H0 Hstep s Hr. induction Hr as [| s s' Hr IH Hs].
  - exact H0.
  - exact (Hstep s s' Hr IH Hs).
Qed.

(** Eva checks the invariant in the abstract state of the loop head, a
    post-fixpoint of the iteration that contains the entry state.  A
    status computed in it is sound for every iteration. *)
Theorem loop_invariant_status_sound : forall {St : Type} (step : St -> St -> Prop) (G : St -> Prop) (I : St -> Prop) s0 st,
  G s0 -> (forall s s', G s -> step s s' -> G s') ->
  status_sound G I st ->
  status_sound (reach step s0) I st.
Proof.
  intros St step G I s0 st H0 Hstep Hst.
  apply status_sound_subset with (S := G); [| exact Hst].
  intros s Hr. induction Hr as [| s s' Hr IH Hs]; [exact H0 | exact (Hstep s s' IH Hs)].
Qed.

(** ========================================================================= *)
(** Part 3: loop assigns                                                      *)
(** ========================================================================= *)

Definition havoc (a : amem) (cells : list Z) : amem :=
  fun x => if existsb (Z.eqb x) cells then top else a x.

(** An iteration that only writes the cells of [loop assigns]. *)
Definition writes_only (cells : list Z) (m m' : cmem) : Prop :=
  forall x, ~ In x cells -> m' x = m x.

Theorem havoc_wf : forall a cells, wf_amem a -> wf_amem (havoc a cells).
Proof.
  intros a cells W x. unfold havoc. destruct (existsb _ _); [apply top_wf | apply W].
Qed.

Theorem loop_assigns_sound : forall (step : cmem -> cmem -> Prop) cells a m0,
  gamma_mem a m0 ->
  (forall m m', step m m' -> writes_only cells m m') ->
  forall m, reach step m0 m -> gamma_mem (havoc a cells) m.
Proof.
  intros step cells a m0 Hg Hw m Hr.
  assert (Heq : forall x, ~ In x cells -> m x = m0 x).
  { induction Hr as [| m1 m2 Hr IH Hs]; intros x Hx; [reflexivity |].
    rewrite (Hw m1 m2 Hs x Hx). exact (IH x Hx). }
  intro x. unfold havoc.
  destruct (existsb (Z.eqb x) cells) eqn:E; [apply top_sound |].
  assert (Hn : ~ In x cells).
  { intro Hin. assert (existsb (Z.eqb x) cells = true) by
      (apply existsb_exists; exists x; split; [exact Hin | apply Z.eqb_refl]). congruence. }
  rewrite (Heq x Hn). apply Hg.
Qed.
