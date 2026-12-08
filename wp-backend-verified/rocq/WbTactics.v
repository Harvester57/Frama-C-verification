(* WbTactics: the WP tacticals of Frama-C 35.0~~dev not covered by
   Stages 32 / 38, on the nested sequent model of WbSequent:
   - TacRewrite (Wp.TacRewrite.Left / Right), TacChoice (Wp.absurd,
     Wp.contrapose, Wp.choice), TacSplit on steps (branch, forall-if),
     TacCut, TacClear: the step-selection family, with the `_upstream`
     versions that accept a step nested in an If / Either branch;
   - TacBittest, TacBitwised (with the OCaml 63-bit `1 lsl k` masks of
     TacBitwised.ml:20), TacShift, TacModMask, TacArray.
   Every fixed tactic is proved model-locally sound; the upstream
   forall-if split is sound on a non-empty carrier but incomplete. *)

From Stdlib Require Import ZArith List Bool Lia.
From WpBackendVerified Require Import WbSequent.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Step-selection tactics: TacRewrite, TacChoice                        *)
(* ------------------------------------------------------------------ *)

(* ProofScript `clause-step`: the upstream lookup is Conditions.step_at
   (any depth); the fixed lookup only accepts top-level steps. *)
Definition lookup := seq -> nat -> option step.

(* TacRewrite.ml:15-55: from the equality a = b of the selected step,
   substitute a by b (Left) or b by a (Right) in the whole sequent. *)
Definition rewrite_core (lk : lookup) (dir : bool) (k : nat) : tactic :=
  fun sq =>
    match lk (fst sq) k with
    | Some (SHave (FEq a b)) =>
        if dir then Some [sequent_subst a b sq] else Some [sequent_subst b a sq]
    | _ => None
    end.

Definition tac_rewrite_upstream := rewrite_core q_at.
Definition tac_rewrite := rewrite_core q_top.

(* TacChoice.ml:55-66: Wp.absurd on a step replaces it by true and
   proves its negation. *)
Definition absurd_core (lk : lookup) (k : nat) : tactic :=
  fun sq =>
    match lk (fst sq) k with
    | Some (SHave p) => Some [(q_rep (fst sq) k (SHave FTrue), FNot p)]
    | _ => None
    end.

Definition tac_absurd_upstream := absurd_core q_at.
Definition tac_absurd := absurd_core q_top.

(* TacChoice.ml:84-93: Wp.contrapose swaps the step with the goal. *)
Definition contrapose_core (lk : lookup) (k : nat) : tactic :=
  fun sq =>
    match lk (fst sq) k with
    | Some (SHave p) => Some [(q_rep (fst sq) k (SHave (FNot (snd sq))), FNot p)]
    | _ => None
    end.

Definition tac_contrapose_upstream := contrapose_core q_at.
Definition tac_contrapose := contrapose_core q_top.

(* TacChoice.ml:47-53: Wp.absurd on the goal. *)
Definition tac_absurd_goal : tactic :=
  fun sq => Some [(q_ins (fst sq) (qsize (fst sq)) (SHave (FNot (snd sq))), FFalse)].

(* TacChoice.ml:25-33: Wp.choice keeps one side of a goal disjunction. *)
Definition tac_choice (left : bool) : tactic :=
  fun sq =>
    match snd sq with
    | FOr p q => Some [(fst sq, if left then p else q)]
    | _ => None
    end.

Lemma lookup_top_eval : forall dom m q k p,
  q_top q k = Some (SHave p) -> seq_eval dom m q = true -> feval dom m p = true.
Proof. intros. apply (q_top_eval dom m q k (SHave p)); assumption. Qed.

Lemma refutes_split : forall dom m hs g,
  refutes dom m (hs, g) = true <-> seq_eval dom m hs = true /\ feval dom m g = false.
Proof.
  intros. unfold refutes; simpl. rewrite andb_true_iff, negb_true_iff. tauto.
Qed.

Theorem tac_rewrite_local_sound : forall dir k, local_sound (tac_rewrite dir k).
Proof.
  intros dir k dom [hs g] subs m Ht Hr. unfold tac_rewrite, rewrite_core in Ht; simpl in Ht.
  destruct (q_top hs k) as [[p| |]|] eqn:E; try discriminate.
  destruct p; try discriminate.
  apply refutes_split in Hr. destruct Hr as [Hh Hg].
  pose proof (lookup_top_eval dom m hs k _ E Hh) as Hab. simpl in Hab.
  apply Z.eqb_eq in Hab.
  destruct dir; injection Ht; intros; subst.
  - exists (sequent_subst a b (hs, g)). split; [left; reflexivity|].
    rewrite sequent_subst_refutes by assumption. apply refutes_split. auto.
  - exists (sequent_subst b a (hs, g)). split; [left; reflexivity|].
    rewrite sequent_subst_refutes by (symmetry; assumption). apply refutes_split. auto.
Qed.

Theorem tac_absurd_local_sound : forall k, local_sound (tac_absurd k).
Proof.
  intros k dom [hs g] subs m Ht Hr. unfold tac_absurd, absurd_core in Ht; simpl in Ht.
  destruct (q_top hs k) as [[p| |]|] eqn:E; try discriminate.
  injection Ht; intros; subst.
  apply refutes_split in Hr. destruct Hr as [Hh Hg].
  eexists; split; [left; reflexivity|]. apply refutes_split. split.
  - apply q_rep_weaken; [intros; reflexivity|assumption].
  - simpl. rewrite (lookup_top_eval dom m hs k p E Hh). reflexivity.
Qed.

Theorem tac_contrapose_local_sound : forall k, local_sound (tac_contrapose k).
Proof.
  intros k dom [hs g] subs m Ht Hr. unfold tac_contrapose, contrapose_core in Ht; simpl in Ht.
  destruct (q_top hs k) as [[p| |]|] eqn:E; try discriminate.
  injection Ht; intros; subst.
  apply refutes_split in Hr. destruct Hr as [Hh Hg].
  eexists; split; [left; reflexivity|]. apply refutes_split. split.
  - apply q_rep_weaken; [intros; simpl; rewrite Hg; reflexivity|assumption].
  - simpl. rewrite (lookup_top_eval dom m hs k p E Hh). reflexivity.
Qed.

Theorem tac_absurd_goal_local_sound : local_sound tac_absurd_goal.
Proof.
  intros dom [hs g] subs m Ht Hr. unfold tac_absurd_goal in Ht; simpl in Ht.
  injection Ht; intros; subst.
  apply refutes_split in Hr. destruct Hr as [Hh Hg].
  eexists; split; [left; reflexivity|]. apply refutes_split. split; [|reflexivity].
  apply q_ins_weaken; [simpl; rewrite Hg; reflexivity|assumption].
Qed.

Theorem tac_choice_local_sound : forall left, local_sound (tac_choice left).
Proof.
  intros left dom [hs g] subs m Ht Hr. unfold tac_choice in Ht; simpl in Ht.
  destruct g; try discriminate. injection Ht; intros; subst.
  apply refutes_split in Hr. destruct Hr as [Hh Hg]. simpl in Hg.
  apply orb_false_iff in Hg. destruct Hg.
  eexists; split; [left; reflexivity|]. apply refutes_split.
  destruct left; auto.
Qed.

(* The fix is conservative: on a top-level step, the upstream and fixed
   tactics coincide. *)
Lemma q_top_some_at : forall q k x, q_top q k = Some x -> q_at q k = Some x.
Proof. exact q_top_at. Qed.

Theorem tac_rewrite_agrees_top : forall dir k hs g x,
  q_top hs k = Some x -> tac_rewrite_upstream dir k (hs, g) = tac_rewrite dir k (hs, g).
Proof.
  intros dir k hs g x E. unfold tac_rewrite_upstream, tac_rewrite, rewrite_core; simpl.
  rewrite E, (q_top_at hs k x E). reflexivity.
Qed.

Theorem tac_absurd_agrees_top : forall k hs g x,
  q_top hs k = Some x -> tac_absurd_upstream k (hs, g) = tac_absurd k (hs, g).
Proof.
  intros k hs g x E. unfold tac_absurd_upstream, tac_absurd, absurd_core; simpl.
  rewrite E, (q_top_at hs k x E). reflexivity.
Qed.

Theorem tac_contrapose_agrees_top : forall k hs g x,
  q_top hs k = Some x -> tac_contrapose_upstream k (hs, g) = tac_contrapose k (hs, g).
Proof.
  intros k hs g x E. unfold tac_contrapose_upstream, tac_contrapose, contrapose_core; simpl.
  rewrite E, (q_top_at hs k x E). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* TacSplit on steps, TacCut, TacClear                                  *)
(* ------------------------------------------------------------------ *)

(* TacSplit.ml:295-299: a Branch step is split on its condition. *)
Definition tac_split_branch (k : nat) : tactic :=
  fun sq =>
    match q_at (fst sq) k with
    | Some (SBranch c _ _) =>
        Some [(q_ins (fst sq) k (SHave c), snd sq);
              (q_ins (fst sq) k (SHave (FNot c)), snd sq)]
    | _ => None
    end.

Theorem tac_split_branch_local_sound : forall k, local_sound (tac_split_branch k).
Proof.
  intros k dom [hs g] subs m Ht Hr. unfold tac_split_branch in Ht; simpl in Ht.
  destruct (q_at hs k) as [[|c a b|]|]; try discriminate.
  injection Ht; intros; subst.
  apply refutes_split in Hr. destruct Hr as [Hh Hg].
  destruct (feval dom m c) eqn:Ec.
  - eexists; split; [left; reflexivity|]. apply refutes_split. split; [|assumption].
    apply q_ins_weaken; [simpl; assumption|assumption].
  - eexists; split; [right; left; reflexivity|]. apply refutes_split. split; [|assumption].
    apply q_ins_weaken; [simpl; rewrite Ec; reflexivity|assumption].
Qed.

(* TacCut.ml:58-71, modus ponens: prove the clause, then insert it. *)
Definition tac_cut (p : form) (pos : nat) : tactic :=
  fun sq => Some [(fst sq, p); (q_ins (fst sq) pos (SHave p), snd sq)].

(* TacCut.ml:72-80, case analysis. *)
Definition tac_cut_cases (p : form) : tactic :=
  fun sq => Some [(fst sq, FImp p (snd sq)); (fst sq, FImp (FNot p) (snd sq))].

Theorem tac_cut_local_sound : forall p pos, local_sound (tac_cut p pos).
Proof.
  intros p pos dom [hs g] subs m Ht Hr. unfold tac_cut in Ht; simpl in Ht.
  injection Ht; intros; subst.
  apply refutes_split in Hr. destruct Hr as [Hh Hg].
  destruct (feval dom m p) eqn:Ep.
  - exists (q_ins hs pos (SHave p), g). split; [right; left; reflexivity|].
    apply refutes_split. split; [apply q_ins_weaken; [exact Ep|exact Hh]|exact Hg].
  - exists (hs, p). split; [left; reflexivity|]. apply refutes_split. auto.
Qed.

Theorem tac_cut_cases_local_sound : forall p, local_sound (tac_cut_cases p).
Proof.
  intros p dom [hs g] subs m Ht Hr. unfold tac_cut_cases in Ht; simpl in Ht.
  injection Ht; intros; subst.
  apply refutes_split in Hr. destruct Hr as [Hh Hg].
  destruct (feval dom m p) eqn:Ep.
  - eexists; split; [left; reflexivity|]. apply refutes_split. simpl. rewrite Ep, Hg. auto.
  - eexists; split; [right; left; reflexivity|]. apply refutes_split. simpl. rewrite Ep, Hg. auto.
Qed.

(* TacClear.ml:20-23: the selected step is replaced by true. *)
Definition tac_clear (k : nat) : tactic :=
  fun sq => Some [(q_rep (fst sq) k (SHave FTrue), snd sq)].

Theorem tac_clear_local_sound : forall k, local_sound (tac_clear k).
Proof.
  intros k dom [hs g] subs m Ht Hr. unfold tac_clear in Ht; simpl in Ht.
  injection Ht; intros; subst.
  apply refutes_split in Hr. destruct Hr as [Hh Hg].
  eexists; split; [left; reflexivity|]. apply refutes_split. split; [|assumption].
  apply q_rep_weaken; [intros; reflexivity|assumption].
Qed.

(* ------------------------------------------------------------------ *)
(* TacSplit on a hypothesis forall x. (c ? p : q)                       *)
(* ------------------------------------------------------------------ *)

(* TacSplit.ml:311-332. [ex = true] is the upstream code, which re-binds
   the variables with Exists; [ex = false] keeps Forall. *)
Definition split_forall_if_core (ex : bool) (k : nat) : tactic :=
  fun sq =>
    let hs := fst sq in
    let g := snd sq in
    let Q := fun x p => if ex then FEx x p else FAll x p in
    match q_at hs k with
    | Some (SHave (FAll x (FIf c p q))) =>
        if ffree x c then
          Some [(q_rep hs k (SHave (FAnd (Q x (FImp c p)) (Q x (FImp (FNot c) q)))), g)]
        else
          Some [(q_rep hs k (SHave (FAnd c (Q x p))), g);
                (q_rep hs k (SHave (FAnd (FNot c) (Q x q))), g)]
    | _ => None
    end.

Definition tac_split_forall_if_upstream := split_forall_if_core true.
Definition tac_split_forall_if := split_forall_if_core false.

Lemma forallb_impl : forall (A : Type) (f g : A -> bool) l,
  (forall x, f x = true -> g x = true) -> forallb f l = true -> forallb g l = true.
Proof.
  intros A f g l H. induction l; simpl; [auto|].
  intros Hf. apply andb_prop in Hf. destruct Hf. rewrite H, IHl by assumption. reflexivity.
Qed.

Lemma forallb_existsb : forall (A : Type) (f g : A -> bool) l,
  l <> [] -> (forall x, f x = true -> g x = true) ->
  forallb f l = true -> existsb g l = true.
Proof.
  intros A f g l Hne H Hf. destruct l as [|a l]; [contradiction|].
  simpl in *. apply andb_prop in Hf. destruct Hf as [Ha _]. rewrite H by assumption. reflexivity.
Qed.

(* The new step holds in every model of the old one. *)
Lemma split_forall_if_step_ok : forall dom m ex x c p q (dc : bool) n,
  (ex = true -> dom <> []) ->
  (n = SHave (FAnd (if ex then FEx x (FImp c p) else FAll x (FImp c p))
                   (if ex then FEx x (FImp (FNot c) q) else FAll x (FImp (FNot c) q)))
   \/ (ffree x c = false /\ feval dom m c = dc /\
       n = SHave (if dc then FAnd c (if ex then FEx x p else FAll x p)
                  else FAnd (FNot c) (if ex then FEx x q else FAll x q)))) ->
  feval dom m (FAll x (FIf c p q)) = true -> step_eval dom m n = true.
Proof.
  intros dom m ex x c p q dc n Hne Hn H. simpl in H.
  destruct Hn as [Hn|[Hf [Hc Hn]]]; subst n; simpl.
  - destruct ex; simpl.
    + apply andb_true_intro; split; (eapply forallb_existsb; [auto| |exact H]);
        intros v Hv; simpl in *; destruct (feval dom (upd m x v) c); simpl in *; auto.
    + apply andb_true_intro; split; (eapply forallb_impl; [|exact H]);
        intros v Hv; simpl in *; destruct (feval dom (upd m x v) c); simpl in *; auto.
  - assert (Hcv : forall v, feval dom (upd m x v) c = dc).
    { intros v. rewrite feval_upd by assumption. assumption. }
    destruct dc; simpl; rewrite Hc; simpl; destruct ex; simpl.
    + eapply forallb_existsb; [auto| |exact H]. intros v Hv. simpl in Hv. rewrite Hcv in Hv. exact Hv.
    + eapply forallb_impl; [|exact H]. intros v Hv. simpl in Hv. rewrite Hcv in Hv. exact Hv.
    + eapply forallb_existsb; [auto| |exact H]. intros v Hv. simpl in Hv. rewrite Hcv in Hv. exact Hv.
    + eapply forallb_impl; [|exact H]. intros v Hv. simpl in Hv. rewrite Hcv in Hv. exact Hv.
Qed.


Lemma split_forall_if_local_gen : forall ex k dom s subs m,
  (ex = true -> dom <> []) -> split_forall_if_core ex k s = Some subs ->
  refutes dom m s = true -> exists s', In s' subs /\ refutes dom m s' = true.
Proof.
  intros ex k dom [hs g] subs m Hne Ht Hr. unfold split_forall_if_core in Ht; simpl in Ht.
  destruct (q_at hs k) as [[p0| |]|] eqn:E; try discriminate.
  destruct p0; try discriminate. destruct p0; try discriminate.
  rename p0_1 into c, p0_2 into p, p0_3 into q.
  apply refutes_split in Hr. destruct Hr as [Hh Hg].
  destruct (ffree x c) eqn:Ef.
  - injection Ht; intros; subst. eexists; split; [left; reflexivity|].
    apply refutes_split. split; [|assumption].
    apply q_rep_weaken; [|assumption]. intros y Ey Hy. rewrite E in Ey. injection Ey; intros; subst.
    eapply (split_forall_if_step_ok dom m ex x c p q true); [exact Hne| left; reflexivity| exact Hy].
  - injection Ht; intros; subst.
    destruct (feval dom m c) eqn:Ec.
    + eexists; split; [left; reflexivity|]. apply refutes_split. split; [|assumption].
      apply q_rep_weaken; [|assumption]. intros y Ey Hy. rewrite E in Ey. injection Ey; intros; subst.
      eapply (split_forall_if_step_ok dom m ex x c p q true);
        [exact Hne| right; repeat split; assumption| exact Hy].
    + eexists; split; [right; left; reflexivity|]. apply refutes_split. split; [|assumption].
      apply q_rep_weaken; [|assumption]. intros y Ey Hy. rewrite E in Ey. injection Ey; intros; subst.
      eapply (split_forall_if_step_ok dom m ex x c p q false);
        [exact Hne| right; repeat split; assumption| exact Hy].
Qed.

Theorem tac_split_forall_if_local_sound : forall k, local_sound (tac_split_forall_if k).
Proof.
  intros k dom s subs m Ht Hr.
  apply (split_forall_if_local_gen false k dom s subs m); [discriminate|assumption|assumption].
Qed.

Theorem tac_split_forall_if_upstream_local_sound_ne : forall k,
  local_sound_ne (tac_split_forall_if_upstream k).
Proof.
  intros k dom s subs m Hne Ht Hr.
  apply (split_forall_if_local_gen true k dom s subs m); [intros; assumption|assumption|assumption].
Qed.

(* Strengthening: if the new step implies the old one, a model of the new
   hypotheses is a model of the old ones. *)
Lemma rep_strengthen_mut : forall dom m n,
  (forall x k, (forall y, s_at x k = Some y -> step_eval dom m n = true ->
                          step_eval dom m y = true) ->
     step_eval dom m (s_rep x k n) = true -> step_eval dom m x = true) /\
  (forall q k, (forall y, q_at q k = Some y -> step_eval dom m n = true ->
                          step_eval dom m y = true) ->
     seq_eval dom m (q_rep q k n) = true -> seq_eval dom m q = true) /\
  (forall cs k, (forall y, c_at cs k = Some y -> step_eval dom m n = true ->
                           step_eval dom m y = true) ->
     cases_eval dom m (c_rep cs k n) = true -> cases_eval dom m cs = true).
Proof.
  intros dom m n. apply sqc_mutind.
  - intros p k Hk He. destruct k; simpl in *; [apply (Hk _ eq_refl He)|exact He].
  - intros c a IHa b IHb k Hk He. destruct k; simpl in *; [apply (Hk _ eq_refl He)|].
    destruct (Nat.ltb k (qsize a)); simpl in *;
      destruct (feval dom m c); eauto.
  - intros cs IH k Hk He. destruct k; simpl in *; [apply (Hk _ eq_refl He)|].
    eapply IH; eassumption.
  - intros k _ He. exact He.
  - intros x IHx r IHr k Hk He. simpl in *.
    destruct (Nat.ltb k (ssize x)); simpl in *; apply andb_prop in He; destruct He;
      apply andb_true_intro; split; eauto.
  - intros k _ He. exact He.
  - intros q IHq r IHr k Hk He. simpl in *.
    destruct (Nat.ltb k (qsize q)); simpl in *; apply orb_true_iff in He;
      apply orb_true_iff; destruct He; eauto.
Qed.

Lemma q_rep_strengthen : forall dom m q k n,
  (forall y, q_at q k = Some y -> step_eval dom m n = true -> step_eval dom m y = true) ->
  seq_eval dom m (q_rep q k n) = true -> seq_eval dom m q = true.
Proof. intros dom m q k n. apply (proj1 (proj2 (rep_strengthen_mut dom m n))). Qed.

Lemma forallb_and2 : forall (A : Type) (f g h : A -> bool) l,
  (forall x, f x = true -> g x = true -> h x = true) ->
  forallb f l = true -> forallb g l = true -> forallb h l = true.
Proof.
  intros A f g h l H. induction l; simpl; [auto|].
  intros Hf Hg. apply andb_prop in Hf. apply andb_prop in Hg.
  destruct Hf, Hg. rewrite H, IHl by assumption. reflexivity.
Qed.

(* Each sub-goal hypothesis of the fixed split implies the original one. *)
Lemma split_forall_if_step_back : forall dom m x c p q n,
  (n = SHave (FAnd (FAll x (FImp c p)) (FAll x (FImp (FNot c) q)))
   \/ (ffree x c = false /\
       (n = SHave (FAnd c (FAll x p)) \/ n = SHave (FAnd (FNot c) (FAll x q))))) ->
  step_eval dom m n = true -> feval dom m (FAll x (FIf c p q)) = true.
Proof.
  intros dom m x c p q n Hn H.
  destruct Hn as [Hn|[Hf [Hn|Hn]]]; subst n; simpl in *;
    apply andb_prop in H; destruct H as [H1 H2].
  - eapply forallb_and2; [|exact H1|exact H2]. intros v A B. simpl in *.
    destruct (feval dom (upd m x v) c); simpl in *; assumption.
  - eapply forallb_impl; [|exact H2]. intros v A. simpl in *.
    rewrite (feval_upd dom c m x v Hf). rewrite H1. assumption.
  - eapply forallb_impl; [|exact H2]. intros v A. simpl in *.
    rewrite (feval_upd dom c m x v Hf). apply negb_true_iff in H1. rewrite H1. assumption.
Qed.

(* The fixed split loses nothing: valid goals give valid sub-goals. *)
Theorem tac_split_forall_if_complete : forall k, tactical_complete (tac_split_forall_if k).
Proof.
  intros k dom [hs g] subs Ht Hv s' Hin m.
  unfold tac_split_forall_if, split_forall_if_core in Ht; simpl in Ht.
  destruct (q_at hs k) as [[p0| |]|] eqn:E; try discriminate.
  destruct p0; try discriminate. destruct p0; try discriminate.
  rename p0_1 into c, p0_2 into p, p0_3 into q.
  assert (Hgen : forall n,
    (forall y, q_at hs k = Some y -> step_eval dom m n = true -> step_eval dom m y = true) ->
    refutes dom m (q_rep hs k n, g) = false).
  { intros n Hn. unfold refutes; simpl.
    destruct (seq_eval dom m (q_rep hs k n)) eqn:Eh; [|reflexivity]. simpl.
    pose proof (q_rep_strengthen dom m hs k n Hn Eh) as Ho.
    pose proof (Hv m) as Hm. unfold refutes in Hm; simpl in Hm. rewrite Ho in Hm. exact Hm. }
  destruct (ffree x c) eqn:Ef; injection Ht; intros; subst; simpl in Hin;
    repeat destruct Hin as [Hin|Hin]; try contradiction; subst s';
    apply Hgen; intros y Ey Hn; rewrite E in Ey; injection Ey; intros; subst; simpl;
    eapply split_forall_if_step_back; try exact Hn.
  - left; reflexivity.
  - right; split; [assumption|left; reflexivity].
  - right; split; [assumption|right; reflexivity].
Qed.
