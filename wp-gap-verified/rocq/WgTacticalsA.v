(** * WgTacticalsA: Infinite-carrier FO sequents and WP tacticals (Part A)

    Formalization of Frama-C 35.0~~dev WP first-order sequents over the
    infinite integer carrier [Z] (extending [WbSequent]'s finite [dom])
    together with 6 of the 11 Area 3 tacticals:
    1. [TacArray]    (plugins/wp/src/TacArray.ml)
    2. [TacChoice]   (plugins/wp/src/TacChoice.ml: choice, absurd, contrapose)
    3. [TacCompound] (plugins/wp/src/TacCompound.ml: Record, Array1, Array2)
    4. [TacFilter]   (plugins/wp/src/TacFilter.ml: hypothesis dropping)
    5. [TacInstance] (plugins/wp/src/TacInstance.ml: Forall/Exists/Range over Z)
    6. [TacUnfold]   (plugins/wp/src/TacUnfold.ml: defs, C-int ranges, multi)

    Classical validity is defined constructively via refutation absence
    ([~ (wseq_eval env hs /\ ~ wform_eval env g)]), so every soundness
    theorem is closed under the global context with zero axioms. *)

From Stdlib Require Import ZArith Bool List Lia.
From WpGapVerified Require Import WgSequent.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 5: Tactical 1 - TacArray (TacArray.ml)                            *)
(* ========================================================================= *)

(** [TacArray.ml:17-46]: decompose [a[i -> v][j]] into Same Indices ([i = j],
    rewriting to [v]) and Diff Indices ([i <> j], rewriting to [a[j]]). *)
Definition tac_array (e : iterm) : wtactic :=
  fun sq =>
    match e with
    | IAGet (ASet a i v) j =>
        let hs := fst sq in
        let g := snd sq in
        Some [
          (SHave (WEq i j) :: hs, rw_wform e v g);
          (SHave (WNeq i j) :: hs, rw_wform e (IAGet a j) g)
        ]
    | _ => None
    end.

Theorem tac_array_sound : forall e, wtactical_sound (tac_array e).
Proof.
  intros t [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_array in Ht. destruct t; try discriminate.
  destruct a; try discriminate.
  injection Ht as <-.
  destruct (Z.eq_dec (ieval env i) (ieval env t)) as [Heq | Hneq].
  - apply (use_valid _ (SHave (WEq i t) :: hs, rw_wform (IAGet (ASet a i i0) t) i0 g) env Hv).
    + left. reflexivity.
    + split; simpl; [split; [exact Heq | exact Hh]|].
      intro Hr. apply Hg. apply rw_wform_eval in Hr; [exact Hr|].
      simpl. unfold array_upd. rewrite (proj2 (Z.eqb_eq _ _) (eq_sym Heq)). reflexivity.
  - apply (use_valid _ (SHave (WNeq i t) :: hs, rw_wform (IAGet (ASet a i i0) t) (IAGet a t) g) env Hv).
    + right; left; reflexivity.
    + split; simpl; [split; [exact Hneq | exact Hh]|].
      intro Hr. apply Hg. apply rw_wform_eval in Hr; [exact Hr|].
      simpl. unfold array_upd.
      assert (Hf : Z.eqb (ieval env t) (ieval env i) = false) by (apply Z.eqb_neq; lia).
      rewrite Hf. reflexivity.
Qed.

(* ========================================================================= *)
(* Section 6: Tactical 2 - TacChoice (TacChoice.ml: choice, absurd, contrap) *)
(* ========================================================================= *)

Definition tac_choice (choose_left : bool) : wtactic :=
  fun sq =>
    match snd sq with
    | WOr p q => Some [(fst sq, if choose_left then p else q)]
    | _ => None
    end.

Definition tac_absurd_goal : wtactic :=
  fun sq => Some [(fst sq ++ [SHave (WNot (snd sq))], WFalse)].

Definition tac_absurd_step (k : nat) : wtactic :=
  fun sq =>
    match nth_error (fst sq) k with
    | Some (SHave p) => Some [(replace_top (fst sq) k (SHave WTrue), WNot p)]
    | _ => None
    end.

Definition tac_contrapose_step (k : nat) : wtactic :=
  fun sq =>
    match nth_error (fst sq) k with
    | Some (SHave p) => Some [(replace_top (fst sq) k (SHave (WNot (snd sq))), WNot p)]
    | _ => None
    end.

Theorem tac_choice_sound : forall b, wtactical_sound (tac_choice b).
Proof.
  intros b [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_choice in Ht; simpl in Ht. destruct g; try discriminate.
  injection Ht as <-.
  destruct b.
  - apply (use_valid _ (hs, g1) env Hv); [left; reflexivity | split; [exact Hh | intro Hp; apply Hg; left; exact Hp]].
  - apply (use_valid _ (hs, g2) env Hv); [left; reflexivity | split; [exact Hh | intro Hq; apply Hg; right; exact Hq]].
Qed.

Theorem tac_absurd_goal_sound : wtactical_sound tac_absurd_goal.
Proof.
  intros [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_absurd_goal in Ht; simpl in Ht. injection Ht as <-.
  apply (use_valid _ (hs ++ [SHave (WNot g)], WFalse) env Hv); [left; reflexivity|].
  split; simpl; [apply wseq_eval_app; split; [exact Hh | simpl; auto] | auto].
Qed.

Theorem tac_absurd_step_sound : forall k, wtactical_sound (tac_absurd_step k).
Proof.
  intros k [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_absurd_step in Ht; simpl in Ht.
  destruct (nth_error hs k) as [[p | | ] | ] eqn:En; try discriminate.
  injection Ht as <-.
  apply (use_valid _ (replace_top hs k (SHave WTrue), WNot p) env Hv); [left; reflexivity|].
  split; simpl.
  - apply replace_top_eval; [exact I | exact Hh].
  - intro Hnp. apply Hnp. exact (wseq_eval_nth env hs k (SHave p) En Hh).
Qed.

Theorem tac_contrapose_step_sound : forall k, wtactical_sound (tac_contrapose_step k).
Proof.
  intros k [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_contrapose_step in Ht; simpl in Ht.
  destruct (nth_error hs k) as [[p | | ] | ] eqn:En; try discriminate.
  injection Ht as <-.
  apply (use_valid _ (replace_top hs k (SHave (WNot g)), WNot p) env Hv); [left; reflexivity|].
  split; simpl.
  - apply replace_top_eval; [exact Hg | exact Hh].
  - intro Hnp. apply Hnp. exact (wseq_eval_nth env hs k (SHave p) En Hh).
Qed.

(* ========================================================================= *)
(* Section 7: Tactical 3 - TacCompound (TacCompound.ml)                      *)
(* ========================================================================= *)

(** [TacCompound.ml:116-127]: Record, Array1 ([a[i->u] = b]), and
    Array2 ([a[i->u] = b[j->v]]) clause decomposition over infinite [Z]. *)
Definition compound_record_clauses (r1 r2 : rterm) (fs : list nat) : list wform :=
  map (fun f => WEq (IRGet r1 f) (IRGet r2 f)) fs.

Definition compound_array1_clauses (k : nat) (a : aterm) (i u : iterm) (b : aterm) : list wform :=
  [ WEq (IAGet b i) u;
    WForall k (WImp (WNeq i (IVar k)) (WEq (IAGet a (IVar k)) (IAGet b (IVar k)))) ].

Definition compound_array2_clauses (k : nat) (a : aterm) (i u : iterm) (b : aterm) (j v : iterm) : list wform :=
  [ WImp (WEq i j) (WEq u v);
    WImp (WNeq i j) (WEq (IAGet a j) v);
    WImp (WNeq i j) (WEq (IAGet b i) u);
    WForall k (WImp (WNeq i (IVar k)) (WImp (WNeq j (IVar k)) (WEq (IAGet a (IVar k)) (IAGet b (IVar k))))) ].

Definition fresh_for_array1 (k : nat) (a : aterm) (i : iterm) (b : aterm) : bool :=
  negb (ivar_in_aterm k a || ivar_in_iterm k i || ivar_in_aterm k b).

Definition fresh_for_array2 (k : nat) (a : aterm) (i : iterm) (b : aterm) (j : iterm) : bool :=
  negb (ivar_in_aterm k a || ivar_in_iterm k i || ivar_in_aterm k b || ivar_in_iterm k j).

Definition tac_compound_goal (k : nat) : wtactic :=
  fun sq =>
    let hs := fst sq in
    match snd sq with
    | WREq r1 r2 fs =>
        Some (map (fun p => (hs, p)) (compound_record_clauses r1 r2 fs))
    | WRNeq r1 r2 fs =>
        Some [(hs, wdisj (map WNot (compound_record_clauses r1 r2 fs)))]
    | WAEq (ASet a i u) b =>
        if fresh_for_array1 k a i b then
          Some (map (fun p => (hs, p)) (compound_array1_clauses k a i u b))
        else None
    | WANeq (ASet a i u) b =>
        if fresh_for_array1 k a i b then
          Some [(hs, wdisj (map WNot (compound_array1_clauses k a i u b)))]
        else None
    | _ => None
    end.

Definition tac_compound_array2_goal (k : nat) : wtactic :=
  fun sq =>
    let hs := fst sq in
    match snd sq with
    | WAEq (ASet a i u) (ASet b j v) =>
        if fresh_for_array2 k a i b j then
          Some (map (fun p => (hs, p)) (compound_array2_clauses k a i u b j v))
        else None
    | WANeq (ASet a i u) (ASet b j v) =>
        if fresh_for_array2 k a i b j then
          Some [(hs, wdisj (map WNot (compound_array2_clauses k a i u b j v)))]
        else None
    | _ => None
    end.

Lemma compound_record_iff : forall env r1 r2 fs,
  (forall p, In p (compound_record_clauses r1 r2 fs) -> wform_eval env p) <->
  rec_eq (reval env r1) (reval env r2) fs.
Proof.
  intros env r1 r2 fs. unfold compound_record_clauses, rec_eq.
  split.
  - intros H f Hf. exact (H (WEq (IRGet r1 f) (IRGet r2 f)) (in_map _ _ _ Hf)).
  - intros H p Hp. apply in_map_iff in Hp. destruct Hp as [f [<- Hf]]. exact (H f Hf).
Qed.

Lemma compound_array1_iff : forall env k a i u b,
  fresh_for_array1 k a i b = true ->
  (wform_eval env (WEq (IAGet b i) u) /\
   wform_eval env (WForall k (WImp (WNeq i (IVar k)) (WEq (IAGet a (IVar k)) (IAGet b (IVar k))))))
  <-> arr_eq (aeval env (ASet a i u)) (aeval env b).
Proof.
  intros env k a i u b Hf. unfold fresh_for_array1 in Hf.
  apply negb_true_iff in Hf. apply orb_false_iff in Hf. destruct Hf as [H12 Hb].
  apply orb_false_iff in H12. destruct H12 as [Ha Hi].
  unfold arr_eq. simpl. unfold array_upd. split.
  - intros [Hbi Hall] z.
    destruct (Z.eq_dec z (ieval env i)) as [-> | Hneq].
    + rewrite Z.eqb_refl. symmetry. exact Hbi.
    + assert (Hzf : Z.eqb z (ieval env i) = false) by (apply Z.eqb_neq; exact Hneq).
      rewrite Hzf. specialize (Hall z).
      rewrite ieval_upd_unused in Hall by exact Hi.
      rewrite Nat.eqb_refl in Hall.
      rewrite aeval_upd_unused in Hall by exact Ha.
      rewrite aeval_upd_unused in Hall by exact Hb.
      apply Hall. lia.
  - intros Heq. split.
    + specialize (Heq (ieval env i)). rewrite Z.eqb_refl in Heq. symmetry. exact Heq.
    + intros z Hneq.
      rewrite ieval_upd_unused in Hneq by exact Hi.
      rewrite Nat.eqb_refl in Hneq.
      rewrite Nat.eqb_refl.
      rewrite aeval_upd_unused by exact Ha.
      rewrite aeval_upd_unused by exact Hb.
      specialize (Heq z).
      assert (Hzf : Z.eqb z (ieval env i) = false) by (apply Z.eqb_neq; lia).
      rewrite Hzf in Heq. exact Heq.
Qed.

Lemma compound_array2_iff : forall env k a i u b j v,
  fresh_for_array2 k a i b j = true ->
  (wform_eval env (WImp (WEq i j) (WEq u v)) /\
   wform_eval env (WImp (WNeq i j) (WEq (IAGet a j) v)) /\
   wform_eval env (WImp (WNeq i j) (WEq (IAGet b i) u)) /\
   wform_eval env (WForall k (WImp (WNeq i (IVar k)) (WImp (WNeq j (IVar k)) (WEq (IAGet a (IVar k)) (IAGet b (IVar k)))))))
  <-> arr_eq (aeval env (ASet a i u)) (aeval env (ASet b j v)).
Proof.
  intros env k a i u b j v Hf. unfold fresh_for_array2 in Hf.
  apply negb_true_iff in Hf. apply orb_false_iff in Hf. destruct Hf as [H123 Hj].
  apply orb_false_iff in H123. destruct H123 as [H12 Hb].
  apply orb_false_iff in H12. destruct H12 as [Ha Hi].
  unfold arr_eq. simpl. unfold array_upd. split.
  - intros (Heqij & Hleft & Hright & Hall) z.
    destruct (Z.eq_dec z (ieval env i)) as [Hzi | Hzi], (Z.eq_dec z (ieval env j)) as [Hzj | Hzj].
    + subst z. rewrite Z.eqb_refl, (proj2 (Z.eqb_eq _ _) Hzj). apply Heqij. exact Hzj.
    + subst z. rewrite Z.eqb_refl.
      assert (Hf2 : Z.eqb (ieval env i) (ieval env j) = false) by (apply Z.eqb_neq; exact Hzj).
      rewrite Hf2. symmetry. apply Hright. exact Hzj.
    + subst z. rewrite Z.eqb_refl.
      assert (Hf1 : Z.eqb (ieval env j) (ieval env i) = false) by (apply Z.eqb_neq; exact Hzi).
      rewrite Hf1. apply Hleft. lia.
    + assert (Hf1 : Z.eqb z (ieval env i) = false) by (apply Z.eqb_neq; exact Hzi).
      assert (Hf2 : Z.eqb z (ieval env j) = false) by (apply Z.eqb_neq; exact Hzj).
      rewrite Hf1, Hf2. specialize (Hall z).
      rewrite ieval_upd_unused in Hall by exact Hi.
      rewrite ieval_upd_unused in Hall by exact Hj.
      rewrite Nat.eqb_refl in Hall.
      rewrite aeval_upd_unused in Hall by exact Ha.
      rewrite aeval_upd_unused in Hall by exact Hb.
      apply Hall; lia.
  - intros Heq. repeat split.
    + intros Hij. specialize (Heq (ieval env i)).
      rewrite Z.eqb_refl, (proj2 (Z.eqb_eq _ _) Hij) in Heq. exact Heq.
    + intros Hij. specialize (Heq (ieval env j)).
      assert (Hf1 : Z.eqb (ieval env j) (ieval env i) = false) by (apply Z.eqb_neq; lia).
      rewrite Hf1, Z.eqb_refl in Heq. exact Heq.
    + intros Hij. specialize (Heq (ieval env i)).
      assert (Hf2 : Z.eqb (ieval env i) (ieval env j) = false) by (apply Z.eqb_neq; exact Hij).
      rewrite Z.eqb_refl, Hf2 in Heq. symmetry. exact Heq.
    + intros z Hiz Hjz.
      rewrite ieval_upd_unused in Hiz by exact Hi.
      rewrite ieval_upd_unused in Hjz by exact Hj.
      rewrite Nat.eqb_refl in Hiz, Hjz. rewrite Nat.eqb_refl.
      rewrite aeval_upd_unused by exact Ha.
      rewrite aeval_upd_unused by exact Hb.
      specialize (Heq z).
      assert (Hf1 : Z.eqb z (ieval env i) = false) by (apply Z.eqb_neq; lia).
      assert (Hf2 : Z.eqb z (ieval env j) = false) by (apply Z.eqb_neq; lia).
      rewrite Hf1, Hf2 in Heq. exact Heq.
Qed.

Lemma not_wdisj_not_all : forall env ps,
  ~ wform_eval env (wdisj (map WNot ps)) ->
  forall p, In p ps -> ~ ~ wform_eval env p.
Proof.
  intros env ps Hnd p Hp Hnp. apply Hnd. apply wdisj_eval.
  exists (WNot p). split; [apply in_map; exact Hp | exact Hnp].
Qed.

Theorem tac_compound_goal_sound : forall k, wtactical_sound (tac_compound_goal k).
Proof.
  intros k [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_compound_goal in Ht; simpl in Ht.
  destruct g; try discriminate.
  - destruct a; try discriminate.
    destruct (fresh_for_array1 k a i a0) eqn:Ef; try discriminate.
    injection Ht as <-.
    assert (H1 : ~ ~ wform_eval env (WEq (IAGet a0 i) i0)).
    { intro Hn. apply (use_valid _ (hs, WEq (IAGet a0 i) i0) env Hv); [left; reflexivity | split; assumption]. }
    assert (H2 : ~ ~ wform_eval env (WForall k (WImp (WNeq i (IVar k)) (WEq (IAGet a (IVar k)) (IAGet a0 (IVar k)))))).
    { intro Hn. apply (use_valid _ (hs, WForall k (WImp (WNeq i (IVar k)) (WEq (IAGet a (IVar k)) (IAGet a0 (IVar k))))) env Hv);
        [right; left; reflexivity | split; assumption]. }
    apply H1; intro P1. apply H2; intro P2. apply Hg.
    apply (proj1 (compound_array1_iff env k a i i0 a0 Ef)). split; assumption.
  - destruct a; try discriminate.
    destruct (fresh_for_array1 k a i a0) eqn:Ef; try discriminate.
    injection Ht as <-.
    apply (use_valid _ (hs, wdisj (map WNot (compound_array1_clauses k a i i0 a0))) env Hv); [left; reflexivity|].
    split; [exact Hh|]. intro Hd. apply Hg. intro Ha.
    apply (proj2 (compound_array1_iff env k a i i0 a0 Ef)) in Ha. destruct Ha as [P1 P2].
    apply wdisj_eval in Hd. destruct Hd as [q [Hq Hqv]].
    simpl in Hq. destruct Hq as [<- | [<- | []]]; [exact (Hqv P1) | exact (Hqv P2)].
  - injection Ht as <-.
    (* Record equality: finite list of decidable Z equalities *)
    assert (Hnn : forall f, In f l -> reval env r f = reval env r0 f).
    { intros f Hf. destruct (Z.eq_dec (reval env r f) (reval env r0 f)) as [Heq | Hneq]; [exact Heq|].
      exfalso. apply (use_valid _ (hs, WEq (IRGet r f) (IRGet r0 f)) env Hv).
      - unfold compound_record_clauses. rewrite map_map.
        apply (in_map (fun x => (hs, WEq (IRGet r x) (IRGet r0 x))) l f Hf).
      - split; [exact Hh | exact Hneq]. }
    apply Hg. exact Hnn.
  - injection Ht as <-.
    apply (use_valid _ (hs, wdisj (map WNot (compound_record_clauses r r0 l))) env Hv); [left; reflexivity|].
    split; [exact Hh|]. intro Hd. apply Hg. intro Hr.
    apply wdisj_eval in Hd. destruct Hd as [q [Hq Hqv]].
    unfold compound_record_clauses in Hq. rewrite map_map in Hq.
    apply in_map_iff in Hq. destruct Hq as [f [<- Hf]].
    exact (Hqv (Hr f Hf)).
Qed.

Theorem tac_compound_array2_goal_sound : forall k, wtactical_sound (tac_compound_array2_goal k).
Proof.
  intros k [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_compound_array2_goal in Ht; simpl in Ht.
  destruct g; try discriminate; destruct a; try discriminate; destruct a0; try discriminate;
    destruct (fresh_for_array2 k a i a0 i1) eqn:Ef; try discriminate; injection Ht as <-.
  - assert (H1 : ~ ~ wform_eval env (WImp (WEq i i1) (WEq i0 i2))).
    { intro Hn. apply (use_valid _ (hs, WImp (WEq i i1) (WEq i0 i2)) env Hv); [left; reflexivity | split; assumption]. }
    assert (H2 : ~ ~ wform_eval env (WImp (WNeq i i1) (WEq (IAGet a i1) i2))).
    { intro Hn. apply (use_valid _ (hs, WImp (WNeq i i1) (WEq (IAGet a i1) i2)) env Hv); [right; left; reflexivity | split; assumption]. }
    assert (H3 : ~ ~ wform_eval env (WImp (WNeq i i1) (WEq (IAGet a0 i) i0))).
    { intro Hn. apply (use_valid _ (hs, WImp (WNeq i i1) (WEq (IAGet a0 i) i0)) env Hv); [right; right; left; reflexivity | split; assumption]. }
    assert (H4 : ~ ~ wform_eval env (WForall k (WImp (WNeq i (IVar k)) (WImp (WNeq i1 (IVar k)) (WEq (IAGet a (IVar k)) (IAGet a0 (IVar k))))))).
    { intro Hn. apply (use_valid _ (hs, WForall k (WImp (WNeq i (IVar k)) (WImp (WNeq i1 (IVar k)) (WEq (IAGet a (IVar k)) (IAGet a0 (IVar k)))))) env Hv);
        [right; right; right; left; reflexivity | split; assumption]. }
    apply H1; intro P1. apply H2; intro P2. apply H3; intro P3. apply H4; intro P4.
    apply Hg. apply (proj1 (compound_array2_iff env k a i i0 a0 i1 i2 Ef)). repeat split; assumption.
  - apply (use_valid _ (hs, wdisj (map WNot (compound_array2_clauses k a i i0 a0 i1 i2))) env Hv); [left; reflexivity|].
    split; [exact Hh|]. intro Hd. apply Hg. intro Ha.
    apply (proj2 (compound_array2_iff env k a i i0 a0 i1 i2 Ef)) in Ha.
    destruct Ha as (P1 & P2 & P3 & P4).
    apply wdisj_eval in Hd. destruct Hd as [q [Hq Hqv]].
    simpl in Hq. destruct Hq as [<- | [<- | [<- | [<- | []]]]];
      [exact (Hqv P1) | exact (Hqv P2) | exact (Hqv P3) | exact (Hqv P4)].
Qed.

(* ========================================================================= *)
(* Section 8: Tactical 4 - TacFilter (TacFilter.ml)                          *)
(* ========================================================================= *)

(** [TacFilter.ml:28-32]: Filtering drops unused hypotheses (normal mode) or
    replaces the goal with [WFalse] when proving contradiction from kept
    hypotheses ([anti = true]). *)
Definition tac_filter (keep : wstep -> bool) (anti : bool) : wtactic :=
  fun sq =>
    let hs' := filter keep (fst sq) in
    Some [(hs', if anti then WFalse else snd sq)].

Lemma filter_wseq_eval : forall env keep sq,
  wseq_eval env sq -> wseq_eval env (filter keep sq).
Proof.
  intros env keep sq. induction sq as [|s rest IH]; simpl; intros H; [exact I|].
  destruct H as [Hs Hr]. destruct (keep s); [split; [exact Hs | apply IH; exact Hr] | apply IH; exact Hr].
Qed.

Theorem tac_filter_sound : forall keep anti, wtactical_sound (tac_filter keep anti).
Proof.
  intros keep anti [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_filter in Ht; simpl in Ht. injection Ht as <-.
  apply (use_valid _ (filter keep hs, if anti then WFalse else g) env Hv); [left; reflexivity|].
  split; simpl; [apply filter_wseq_eval; exact Hh|].
  destruct anti; [intro H; exact H | exact Hg].
Qed.

(* ========================================================================= *)
(* Section 9: Tactical 5 - TacInstance over infinite Z (TacInstance.ml)      *)
(* ========================================================================= *)

(** [TacInstance.ml:59-116]:
    - On goal [WExists x p]: provide witness term [t] over infinite [Z].
    - On hypothesis [WForall x p]: instantiate with term [t].
    - On hypothesis [WImp h (WForall x p)] (lines 136-139): instantiate under
      an implication guard.
    - On hypothesis [WForall x p] with integer range [a..b] (lines 71-97):
      generate conjunction of instances [p[x:=a]], ..., [p[x:=b]]. *)
Definition tac_instance_goal (t : iterm) : wtactic :=
  fun sq =>
    match snd sq with
    | WExists x p =>
        if subst_safe_wform x t p then Some [(fst sq, subst_wform x t p)]
        else None
    | _ => None
    end.

Definition tac_instance_hyp (k : nat) (t : iterm) : wtactic :=
  fun sq =>
    match nth_error (fst sq) k with
    | Some (SHave (WForall x p)) =>
        if subst_safe_wform x t p then
          Some [(SHave (subst_wform x t p) :: fst sq, snd sq)]
        else None
    | Some (SHave (WImp h (WForall x p))) =>
        if subst_safe_wform x t p then
          Some [(SHave (WImp h (subst_wform x t p)) :: fst sq, snd sq)]
        else None
    | _ => None
    end.

Fixpoint mk_range_steps (x : nat) (p : wform) (a : Z) (cnt : nat) : wseq :=
  match cnt with
  | O => []
  | S n => SHave (subst_wform x (ICst a) p) :: mk_range_steps x p (a + 1) n
  end.

Definition tac_instance_range (k : nat) (a b : Z) : wtactic :=
  fun sq =>
    if Z.ltb b a then None
    else match nth_error (fst sq) k with
    | Some (SHave (WForall x p)) =>
        let cnt := S (Z.to_nat (b - a)) in
        Some [(SEither [mk_range_steps x p a cnt] :: fst sq, snd sq)]
    | _ => None
    end.

Lemma subst_safe_cst : forall x z p, subst_safe_wform x (ICst z) p = true.
Proof.
  intros x z. induction p; simpl; try reflexivity.
  - exact IHp.
  - rewrite IHp1, IHp2. reflexivity.
  - rewrite IHp1, IHp2. reflexivity.
  - rewrite IHp1, IHp2. reflexivity.
  - rewrite IHp1, IHp2. reflexivity.
  - destruct (Nat.eqb x n); [reflexivity | exact IHp].
  - destruct (Nat.eqb x n); [reflexivity | exact IHp].
Qed.

Lemma mk_range_steps_eval : forall env x p a cnt,
  (forall v : Z, wform_eval (upd_i env x v) p) ->
  wseq_eval env (mk_range_steps x p a cnt).
Proof.
  intros env x p a cnt Hall. revert a. induction cnt as [|n IH]; intros a; simpl; [exact I|].
  split.
  - apply (proj2 (subst_wform_eval p env x (ICst a) (subst_safe_cst x a p))).
    apply Hall.
  - apply IH.
Qed.

Theorem tac_instance_goal_sound : forall t, wtactical_sound (tac_instance_goal t).
Proof.
  intros t [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_instance_goal in Ht; simpl in Ht. destruct g; try discriminate.
  destruct (subst_safe_wform n t g) eqn:Es; try discriminate.
  injection Ht as <-.
  apply (use_valid _ (hs, subst_wform n t g) env Hv); [left; reflexivity|].
  split; [exact Hh|]. intro Hs. apply Hg.
  exists (ieval env t). apply (proj1 (subst_wform_eval g env n t Es)). exact Hs.
Qed.

Theorem tac_instance_hyp_sound : forall k t, wtactical_sound (tac_instance_hyp k t).
Proof.
  intros k t [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_instance_hyp in Ht; simpl in Ht.
  destruct (nth_error hs k) as [[p | | ] | ] eqn:En; try discriminate.
  destruct p; try discriminate.
  - destruct p2; try discriminate.
    destruct (subst_safe_wform n t p2) eqn:Es; try discriminate.
    injection Ht as <-.
    apply (use_valid _ (SHave (WImp p1 (subst_wform n t p2)) :: hs, g) env Hv); [left; reflexivity|].
    split; simpl; [split; [|exact Hh] | exact Hg].
    intro Hp1. pose proof (wseq_eval_nth env hs k (SHave (WImp p1 (WForall n p2))) En Hh) as Hi.
    simpl in Hi. apply (proj2 (subst_wform_eval p2 env n t Es)). exact (Hi Hp1 (ieval env t)).
  - destruct (subst_safe_wform n t p) eqn:Es; try discriminate.
    injection Ht as <-.
    apply (use_valid _ (SHave (subst_wform n t p) :: hs, g) env Hv); [left; reflexivity|].
    split; simpl; [split; [|exact Hh] | exact Hg].
    pose proof (wseq_eval_nth env hs k (SHave (WForall n p)) En Hh) as Hall.
    simpl in Hall. apply (proj2 (subst_wform_eval p env n t Es)). exact (Hall (ieval env t)).
Qed.

Theorem tac_instance_range_sound : forall k a b, wtactical_sound (tac_instance_range k a b).
Proof.
  intros k a b [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_instance_range in Ht; simpl in Ht.
  destruct (Z.ltb b a); try discriminate.
  destruct (nth_error hs k) as [[p | | ] | ] eqn:En; try discriminate.
  destruct p; try discriminate.
  injection Ht as <-.
  apply (use_valid _ (SEither [mk_range_steps n p a (S (Z.to_nat (b - a)))] :: hs, g) env Hv); [left; reflexivity|].
  split; [|exact Hg]. split; [|exact Hh].
  apply wstep_eval_either_single. apply mk_range_steps_eval.
  exact (wseq_eval_nth env hs k (SHave (WForall n p)) En Hh).
Qed.

(* ========================================================================= *)
(* Section 10: Tactical 6 - TacUnfold (TacUnfold.ml)                         *)
(* ========================================================================= *)

(** [TacUnfold.ml:19-179]: unfold user-defined functions/predicates and
    [Cint.is_*] range predicates, both single-selection and multi-selection. *)
Record def_table : Type := mkdefs {
  dt_fun : nat -> option (nat * iterm);   (* unary function def: fn(x) := body *)
  dt_pred : nat -> option (nat * wform);  (* unary predicate def: pr(x) := body *)
}.

Definition wenv_respects_defs (dt : def_table) (e : wenv) : Prop :=
  (forall fn x body v, dt_fun dt fn = Some (x, body) ->
     env_f e fn [v] = ieval (upd_i e x v) body) /\
  (forall pr x body v, dt_pred dt pr = Some (x, body) ->
     env_p e pr [v] <-> wform_eval (upd_i e x v) body).

Definition wvalid_defs (dt : def_table) (sq : wsequent) : Prop :=
  forall e : wenv, wenv_respects_defs dt e -> ~ wrefutes e sq.

Definition unfold_fun_term (dt : def_table) (t : iterm) : option iterm :=
  match t with
  | IFun fn [arg] =>
      match dt_fun dt fn with
      | Some (x, body) => Some (subst_iterm x arg body)
      | None => None
      end
  | _ => None
  end.

Definition unfold_form_head (dt : def_table) (p : wform) : option wform :=
  match p with
  | WPred pr [arg] =>
      match dt_pred dt pr with
      | Some (x, body) =>
          if subst_safe_wform x arg body then Some (subst_wform x arg body) else None
      | None => None
      end
  | WIsCint lo hi a => Some (WAnd (WLe (ICst lo) a) (WLe a (ICst hi)))
  | _ => None
  end.

Definition tac_unfold_fun_goal (dt : def_table) (t : iterm) : wtactic :=
  fun sq =>
    match unfold_fun_term dt t with
    | Some t' => Some [(fst sq, rw_wform t t' (snd sq))]
    | None => None
    end.

Definition tac_unfold_goal (dt : def_table) : wtactic :=
  fun sq =>
    match unfold_form_head dt (snd sq) with
    | Some g' => Some [(fst sq, g')]
    | None => None
    end.

Definition tac_unfold_step (dt : def_table) (k : nat) : wtactic :=
  fun sq =>
    match nth_error (fst sq) k with
    | Some (SHave p) =>
        match unfold_form_head dt p with
        | Some p' => Some [(replace_top (fst sq) k (SHave p'), snd sq)]
        | None => None
        end
    | _ => None
    end.

(** Multi-selection unfold across multiple top-level hypothesis indices and goal. *)
Fixpoint unfold_steps_multi (dt : def_table) (ks : list nat) (hs : wseq) : wseq :=
  match ks with
  | [] => hs
  | k :: rest =>
      let hs' :=
        match nth_error hs k with
        | Some (SHave p) =>
            match unfold_form_head dt p with
            | Some p' => replace_top hs k (SHave p')
            | None => hs
            end
        | _ => hs
        end
      in unfold_steps_multi dt rest hs'
  end.

Definition tac_unfold_multi (dt : def_table) (ks : list nat) (unfold_g : bool) : wtactic :=
  fun sq =>
    let hs' := unfold_steps_multi dt ks (fst sq) in
    let g' :=
      if unfold_g then
        match unfold_form_head dt (snd sq) with
        | Some q => q
        | None => snd sq
        end
      else snd sq
    in Some [(hs', g')].

Lemma unfold_form_head_iff : forall dt e p p',
  wenv_respects_defs dt e ->
  unfold_form_head dt p = Some p' ->
  (wform_eval e p <-> wform_eval e p').
Proof.
  intros dt e p p' [_ Hp] Hu. unfold unfold_form_head in Hu.
  destruct p; try discriminate.
  - destruct l as [|arg [|]]; try discriminate.
    destruct (dt_pred dt n) as [[x body]|] eqn:Ed; try discriminate.
    destruct (subst_safe_wform x arg body) eqn:Es; try discriminate.
    injection Hu as <-. simpl. rewrite (Hp n x body (ieval e arg) Ed).
    symmetry. apply subst_wform_eval. exact Es.
  - injection Hu as <-. simpl. reflexivity.
Qed.

Lemma unfold_steps_multi_eval : forall dt e ks hs,
  wenv_respects_defs dt e ->
  wseq_eval e hs ->
  wseq_eval e (unfold_steps_multi dt ks hs).
Proof.
  intros dt e ks. induction ks as [|k rest IH]; intros hs Hr Hsq; simpl; [exact Hsq|].
  apply IH; [exact Hr|].
  destruct (nth_error hs k) as [[p | | ] | ] eqn:En; try exact Hsq.
  destruct (unfold_form_head dt p) as [p'|] eqn:Eu; try exact Hsq.
  apply replace_top_eval; [|exact Hsq].
  simpl. apply (proj1 (unfold_form_head_iff dt e p p' Hr Eu)).
  exact (wseq_eval_nth e hs k (SHave p) En Hsq).
Qed.

Theorem tac_unfold_fun_goal_sound : forall dt t sq subs,
  tac_unfold_fun_goal dt t sq = Some subs ->
  (forall s, In s subs -> wvalid_defs dt s) ->
  wvalid_defs dt sq.
Proof.
  intros dt t [hs g] subs Ht Hv env Hr [Hh Hg].
  unfold tac_unfold_fun_goal, unfold_fun_term in Ht; simpl in Ht.
  destruct t; try discriminate. destruct l as [|arg [|]]; try discriminate.
  destruct (dt_fun dt n) as [[x body]|] eqn:Ed; try discriminate.
  injection Ht as <-.
  apply (Hv (hs, rw_wform (IFun n [arg]) (subst_iterm x arg body) g) ltac:(left; reflexivity) env Hr).
  split; [exact Hh|]. intro Hrw. apply Hg.
  apply rw_wform_eval in Hrw; [exact Hrw|].
  simpl. rewrite (proj1 Hr n x body (ieval env arg) Ed).
  symmetry. apply (proj1 subst_eval_terms).
Qed.

Theorem tac_unfold_goal_sound : forall dt sq subs,
  tac_unfold_goal dt sq = Some subs ->
  (forall s, In s subs -> wvalid_defs dt s) ->
  wvalid_defs dt sq.
Proof.
  intros dt [hs g] subs Ht Hv env Hr [Hh Hg].
  unfold tac_unfold_goal in Ht; simpl in Ht.
  destruct (unfold_form_head dt g) as [g'|] eqn:Eu; try discriminate.
  injection Ht as <-.
  apply (Hv (hs, g') ltac:(left; reflexivity) env Hr).
  split; [exact Hh|]. intro Hg'. apply Hg.
  apply (proj2 (unfold_form_head_iff dt env g g' Hr Eu)). exact Hg'.
Qed.

Theorem tac_unfold_step_sound : forall dt k sq subs,
  tac_unfold_step dt k sq = Some subs ->
  (forall s, In s subs -> wvalid_defs dt s) ->
  wvalid_defs dt sq.
Proof.
  intros dt k [hs g] subs Ht Hv env Hr [Hh Hg].
  unfold tac_unfold_step in Ht; simpl in Ht.
  destruct (nth_error hs k) as [[p | | ] | ] eqn:En; try discriminate.
  destruct (unfold_form_head dt p) as [p'|] eqn:Eu; try discriminate.
  injection Ht as <-.
  apply (Hv (replace_top hs k (SHave p'), g) ltac:(left; reflexivity) env Hr).
  split; [|exact Hg]. apply replace_top_eval; [|exact Hh].
  simpl. apply (proj1 (unfold_form_head_iff dt env p p' Hr Eu)).
  exact (wseq_eval_nth env hs k (SHave p) En Hh).
Qed.

Theorem tac_unfold_multi_sound : forall dt ks ug sq subs,
  tac_unfold_multi dt ks ug sq = Some subs ->
  (forall s, In s subs -> wvalid_defs dt s) ->
  wvalid_defs dt sq.
Proof.
  intros dt ks ug [hs g] subs Ht Hv env Hr [Hh Hg].
  unfold tac_unfold_multi in Ht; simpl in Ht. injection Ht as <-.
  eapply Hv; [left; reflexivity | exact Hr|].
  split; [apply unfold_steps_multi_eval; assumption|].
  destruct ug; [|exact Hg].
  destruct (unfold_form_head dt g) as [g'|] eqn:Eu; [|exact Hg].
  intro Hg'. apply Hg. apply (proj2 (unfold_form_head_iff dt env g g' Hr Eu)). exact Hg'.
Qed.
