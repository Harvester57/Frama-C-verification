(** * EqDomain: Verified Equality abstract domain for Equality_core.

    Mirrors Frama-C 34.0~beta [Equality_domain] ([equality_domain.ml]):
    - Lattice constructors & operations: [eqd_empty], [eqd_top],
      [eqd_is_included], [eqd_join], [eqd_narrow], [eqd_widen], [eqd_concat].
    - Transfer & query operations: [eqd_kill_zone], [eqd_assign],
      [eqd_assume_eq], [eqd_find_equivalents], [eqd_substitute],
      [eqs_choose], [eqd_enter_scope], [eqd_leave_scope],
      [eqd_start_call], [eqd_finalize_call].
    - Complete well-formedness preservation ([wf_eq_domain_state]) and
      concretization soundness ([gamma_eq_domain]) proofs for every
      verified operation.
    - Faithful [_upstream] models of the 4 confirmed live Frama-C 34.0~beta
      defects ([eqd_kill_zone_upstream], [eqd_leave_scope_upstream],
      [eqd_finalize_call_upstream], [eqs_union_upstream],
      [eqs_choose_upstream]) for formal refutation in [NegativeWitnesses.v]. *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From OffsetmapVerified Require Import IntIntervals.
From ModelVerified Require Import ModelTypes MemoryZone.
From EqualityVerified Require Import EqTypes EqPartition.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Zone monotonicity and dependency map operations                *)
(** ========================================================================= *)

Definition is_ztop (z : zone) : Prop :=
  match z with
  | ZTop _ _ => True
  | ZMap _ => False
  end.

Lemma z_get_bases_inhabited : forall z b,
  wf_zone z ->
  bs_mem b (z_get_bases z) ->
  exists p, gamma_zone z b p.
Proof.
  intros [bs o | m] b Hwf Hmem; simpl in *.
  - exists 0. exact Hmem.
  - pose proof (wf_zmap_sorted m Hwf) as Hs.
    apply (am_keys_iff _ m b Hs) in Hmem as [s Hf].
    destruct (wf_zmap_find m b s Hwf Hf) as (_ & Hws & Hne).
    destruct (itv_nonbot_inhabited s Hws Hne) as [p Hp].
    exists p. exists s. split; assumption.
Qed.

Lemma z_join_is_ztop : forall z1 z2,
  is_ztop z1 \/ is_ztop z2 -> is_ztop (z_join z1 z2).
Proof.
  intros [[| l1] o1 | m1] [[| l2] o2 | m2] [H | H]; simpl in *; try contradiction; exact I.
Qed.

Lemma z_join_mono : forall z1 z1' z2 z2',
  wf_zone z1 -> wf_zone z1' -> wf_zone z2 -> wf_zone z2' ->
  (forall b p, gamma_zone z1 b p -> gamma_zone z1' b p) ->
  (forall b p, gamma_zone z2 b p -> gamma_zone z2' b p) ->
  (is_ztop z1 -> is_ztop z1') ->
  (is_ztop z2 -> is_ztop z2') ->
  (is_ztop (z_join z1 z2) -> is_ztop (z_join z1' z2')) /\
  (forall b p, gamma_zone (z_join z1 z2) b p -> gamma_zone (z_join z1' z2') b p).
Proof.
  intros z1 z1' z2 z2' Hw1 Hw1' Hw2 Hw2' Hg1 Hg2 Ht1 Ht2.
  split.
  - destruct z1, z2; simpl; intros H; try contradiction;
      apply z_join_is_ztop; [left; exact (Ht1 I) | left; exact (Ht1 I) | right; exact (Ht2 I)].
  - intros b p Hg.
    destruct z1 as [s1 o1 | m1]; destruct z2 as [s2 o2 | m2].
    + assert (Htop : is_ztop z1') by exact (Ht1 I).
      destruct z1' as [s1' o1' | m1']; [| contradiction].
      apply (proj1 (z_join_top_case (ZTop s1 o1) (ZTop s2 o2) b p)) in Hg.
      apply bs_union_mem in Hg;
        [| exact (z_get_bases_wf _ Hw1) | exact (z_get_bases_wf _ Hw2)].
      apply (proj2 (z_join_top_case (ZTop s1' o1') z2' b p)).
      apply bs_union_mem;
        [exact (z_get_bases_wf _ Hw1') | exact (z_get_bases_wf _ Hw2') |].
      destruct Hg as [H | H].
      * left. apply (z_get_bases_sound _ b 0 Hw1'). apply Hg1. exact H.
      * right. apply (z_get_bases_sound _ b 0 Hw2'). apply Hg2. exact H.
    + assert (Htop : is_ztop z1') by exact (Ht1 I).
      destruct z1' as [s1' o1' | m1']; [| contradiction].
      apply (proj1 (z_join_top_case (ZTop s1 o1) (ZMap m2) b p)) in Hg.
      apply bs_union_mem in Hg;
        [| exact (z_get_bases_wf _ Hw1) | exact (z_get_bases_wf _ Hw2)].
      apply (proj2 (z_join_top_case (ZTop s1' o1') z2' b p)).
      apply bs_union_mem;
        [exact (z_get_bases_wf _ Hw1') | exact (z_get_bases_wf _ Hw2') |].
      destruct Hg as [H | H].
      * left. apply (z_get_bases_sound _ b 0 Hw1'). apply Hg1. exact H.
      * destruct (z_get_bases_inhabited (ZMap m2) b Hw2 H) as [p0 Hp0].
        right. exact (z_get_bases_sound _ b p0 Hw2' (Hg2 b p0 Hp0)).
    + assert (Htop : is_ztop z2') by exact (Ht2 I).
      destruct z2' as [s2' o2' | m2']; [| contradiction].
      apply (proj1 (z_join_top_case (ZMap m1) (ZTop s2 o2) b p)) in Hg.
      apply bs_union_mem in Hg;
        [| exact (z_get_bases_wf _ Hw1) | exact (z_get_bases_wf _ Hw2)].
      destruct z1' as [s1' o1' | m1'].
      * apply (proj2 (z_join_top_case (ZTop s1' o1') (ZTop s2' o2') b p)).
        apply bs_union_mem;
          [exact (z_get_bases_wf _ Hw1') | exact (z_get_bases_wf _ Hw2') |].
        destruct Hg as [H | H].
        -- destruct (z_get_bases_inhabited (ZMap m1) b Hw1 H) as [p0 Hp0].
           left. exact (z_get_bases_sound _ b p0 Hw1' (Hg1 b p0 Hp0)).
        -- right. apply (z_get_bases_sound _ b 0 Hw2'). apply Hg2. exact H.
      * apply (proj2 (z_join_top_case (ZMap m1') (ZTop s2' o2') b p)).
        apply bs_union_mem;
          [exact (z_get_bases_wf _ Hw1') | exact (z_get_bases_wf _ Hw2') |].
        destruct Hg as [H | H].
        -- destruct (z_get_bases_inhabited (ZMap m1) b Hw1 H) as [p0 Hp0].
           left. exact (z_get_bases_sound _ b p0 Hw1' (Hg1 b p0 Hp0)).
        -- right. apply (z_get_bases_sound _ b 0 Hw2'). apply Hg2. exact H.
    + apply z_join_map_iff in Hg; [| exact Hw1 | exact Hw2].
      apply z_join_sound; [exact Hw1' | exact Hw2' |].
      destruct Hg as [H | H]; [left; exact (Hg1 b p H) | right; exact (Hg2 b p H)].
Qed.

Fixpoint sorted_dep_map (dm : dep_map) : Prop :=
  match dm with
  | [] => True
  | (k1, _) :: rest =>
      match rest with
      | [] => True
      | (k2, _) :: _ => sym_expr_lt k1 k2 /\ sorted_dep_map rest
      end
  end.

Lemma sorted_dep_map_tail : forall k z dm,
  sorted_dep_map ((k, z) :: dm) -> sorted_dep_map dm.
Proof.
  intros k z [| [k2 z2] r] H; simpl in *; [exact I | exact (proj2 H)].
Qed.

Lemma sorted_dep_map_hd_lt : forall k z dm k' z',
  sorted_dep_map ((k, z) :: dm) -> In (k', z') dm -> sym_expr_lt k k'.
Proof.
  intros k z dm. revert k z.
  induction dm as [| [k2 z2] r IH]; intros k z k' z' Hs Hin; [contradiction |].
  destruct Hs as [Hlt Hr]. simpl in Hin. destruct Hin as [Heq | Hin].
  - inversion Heq; subst. exact Hlt.
  - exact (sym_expr_cmp_trans k k2 k' Hlt (IH k2 z2 k' z' Hr Hin)).
Qed.

Lemma sorted_dep_map_cons_iff : forall k z dm,
  sorted_dep_map ((k, z) :: dm) <->
  sorted_dep_map dm /\ (forall k' z', In (k', z') dm -> sym_expr_lt k k').
Proof.
  intros k z [| [k2 z2] r]; simpl; split.
  - intros _. split; [exact I | intros k' z' []].
  - intros _. exact I.
  - intros [Hlt Hr]. split; [exact Hr |].
    intros k' z' [Heq | Hin].
    + inversion Heq; subst. exact Hlt.
    + exact (sym_expr_cmp_trans k k2 k' Hlt (sorted_dep_map_hd_lt k2 z2 r k' z' Hr Hin)).
  - intros [Hr Hall]. split; [exact (Hall k2 z2 (or_introl eq_refl)) | exact Hr].
Qed.

Lemma dep_add_in : forall e z dm k zk,
  In (k, zk) (dep_add e z dm) -> (k = e /\ zk = z) \/ In (k, zk) dm.
Proof.
  intros e z dm. induction dm as [| [k0 z0] r IH]; intros k zk Hin; simpl in *.
  - destruct Hin as [Heq | []]. inversion Heq; subst. left; split; reflexivity.
  - destruct (sym_expr_cmp e k0) eqn:E; simpl in Hin.
    + apply sym_expr_cmp_eq in E. subst k0.
      destruct Hin as [Heq | Hin].
      * inversion Heq; subst. left; split; reflexivity.
      * right; right; exact Hin.
    + destruct Hin as [Heq | Hin].
      * inversion Heq; subst. left; split; reflexivity.
      * right; exact Hin.
    + destruct Hin as [Heq | Hin].
      * right; left; exact Heq.
      * destruct (IH k zk Hin) as [Hl | Hr]; [left; exact Hl | right; right; exact Hr].
Qed.

Lemma dep_add_sorted : forall e z dm,
  sorted_dep_map dm -> sorted_dep_map (dep_add e z dm).
Proof.
  intros e z dm. induction dm as [| [k0 z0] r IH]; intro Hs; simpl; [exact I |].
  destruct (sym_expr_cmp e k0) eqn:E.
  - apply sym_expr_cmp_eq in E. subst k0.
    apply sorted_dep_map_cons_iff in Hs as [Hr Hall].
    apply sorted_dep_map_cons_iff. split; assumption.
  - apply sorted_dep_map_cons_iff. split; [exact Hs |].
    intros k' z' [Heq | Hin].
    + inversion Heq; subst. exact E.
    + exact (sym_expr_cmp_trans e k0 k' E (sorted_dep_map_hd_lt k0 z0 r k' z' Hs Hin)).
  - apply sorted_dep_map_cons_iff in Hs as [Hr Hall].
    apply sorted_dep_map_cons_iff. split; [exact (IH Hr) |].
    intros k' z' Hin. apply dep_add_in in Hin as [[Hk _] | Hin].
    + subst k'. apply sym_expr_cmp_gt_lt. exact E.
    + exact (Hall k' z' Hin).
Qed.

Lemma dep_add_wf : forall e z dm,
  wf_zone z -> wf_dep_map dm -> wf_dep_map (dep_add e z dm).
Proof.
  intros e z dm Hwz Hwdm. apply Forall_forall.
  intros [k zk] Hin. simpl.
  apply dep_add_in in Hin as [[_ Hz] | Hin].
  - subst zk. exact Hwz.
  - unfold wf_dep_map in Hwdm. rewrite Forall_forall in Hwdm.
    exact (Hwdm (k, zk) Hin).
Qed.

Lemma dep_find_dep_add : forall e z dm k,
  sorted_dep_map dm ->
  dep_find k (dep_add e z dm) =
  if sym_expr_eqb k e then Some z else dep_find k dm.
Proof.
  intros e z dm. induction dm as [| [k0 z0] r IH]; intros k Hs; simpl.
  - unfold sym_expr_eqb. destruct (sym_expr_cmp k e); reflexivity.
  - destruct (sym_expr_cmp e k0) eqn:E; simpl.
    + apply sym_expr_cmp_eq in E. subst k0.
      unfold sym_expr_eqb. destruct (sym_expr_cmp k e); reflexivity.
    + unfold sym_expr_eqb. destruct (sym_expr_cmp k e) eqn:Eke.
      * apply sym_expr_cmp_eq in Eke. subst k. reflexivity.
      * rewrite (sym_expr_cmp_trans k e k0 Eke E). reflexivity.
      * reflexivity.
    + destruct (sym_expr_cmp k k0) eqn:Ekk0.
      * apply sym_expr_cmp_eq in Ekk0. subst k.
        unfold sym_expr_eqb. rewrite sym_expr_cmp_antisym, E. reflexivity.
      * unfold sym_expr_eqb.
        assert (Hke : sym_expr_cmp k e = Lt).
        { apply sym_expr_cmp_gt_lt in E. exact (sym_expr_cmp_trans k k0 e Ekk0 E). }
        rewrite Hke. reflexivity.
      * exact (IH k (sorted_dep_map_tail k0 z0 r Hs)).
Qed.

(** Join of two dependency maps: a key is bound iff it is bound in both maps,
    with its zone joined. Absent keys default to [z_top]. *)
Fixpoint dep_join_aux (iter dm2 acc full1 : dep_map) : dep_map :=
  match iter with
  | [] => acc
  | (e, _) :: rest =>
      match dep_find e full1, dep_find e dm2 with
      | Some z1, Some z2 =>
          dep_join_aux rest dm2 (dep_add e (z_join z1 z2) acc) full1
      | _, _ => dep_join_aux rest dm2 acc full1
      end
  end.

Definition dep_join (dm1 dm2 : dep_map) : dep_map :=
  dep_join_aux dm1 dm2 [] dm1.

Lemma dep_join_aux_wf_sorted : forall iter dm2 acc full1,
  wf_dep_map full1 ->
  wf_dep_map dm2 ->
  wf_dep_map acc ->
  sorted_dep_map acc ->
  wf_dep_map (dep_join_aux iter dm2 acc full1) /\
  sorted_dep_map (dep_join_aux iter dm2 acc full1).
Proof.
  induction iter as [| [e z0] rest IH]; intros dm2 acc full1 Hwf1 Hwf2 Hwfa Hsa; simpl.
  - split; assumption.
  - destruct (dep_find e full1) as [z1 |] eqn:Ef1;
    destruct (dep_find e dm2) as [z2 |] eqn:Ef2;
      try exact (IH dm2 acc full1 Hwf1 Hwf2 Hwfa Hsa).
    apply IH; try assumption.
    + apply dep_add_wf; [| exact Hwfa].
      apply z_join_wf; [exact (dep_find_wf _ _ _ Hwf1 Ef1) | exact (dep_find_wf _ _ _ Hwf2 Ef2)].
    + exact (dep_add_sorted e (z_join z1 z2) acc Hsa).
Qed.

Theorem dep_join_wf : forall dm1 dm2,
  wf_dep_map dm1 -> wf_dep_map dm2 -> wf_dep_map (dep_join dm1 dm2).
Proof.
  intros dm1 dm2 H1 H2. unfold dep_join.
  exact (proj1 (dep_join_aux_wf_sorted dm1 dm2 [] dm1 H1 H2 (Forall_nil _) I)).
Qed.

Lemma dep_join_aux_find : forall iter dm2 acc full1 k z,
  sorted_dep_map acc ->
  (forall k' z', dep_find k' acc = Some z' ->
     exists z1 z2, dep_find k' full1 = Some z1 /\ dep_find k' dm2 = Some z2 /\ z' = z_join z1 z2) ->
  dep_find k (dep_join_aux iter dm2 acc full1) = Some z ->
  exists z1 z2, dep_find k full1 = Some z1 /\ dep_find k dm2 = Some z2 /\ z = z_join z1 z2.
Proof.
  induction iter as [| [e z0] rest IH]; intros dm2 acc full1 k z Hsa Hinv Hf; simpl in *.
  - exact (Hinv k z Hf).
  - destruct (dep_find e full1) as [z1 |] eqn:Ef1;
    destruct (dep_find e dm2) as [z2 |] eqn:Ef2;
      try exact (IH dm2 acc full1 k z Hsa Hinv Hf).
    apply (IH dm2 (dep_add e (z_join z1 z2) acc) full1 k z (dep_add_sorted _ _ _ Hsa));
      [| exact Hf].
    intros k' z' Hf'. rewrite dep_find_dep_add in Hf' by exact Hsa.
    destruct (sym_expr_eqb k' e) eqn:Eke.
    + apply sym_expr_eqb_eq in Eke. subst k'.
      inversion Hf'; subst z'. exists z1, z2. auto.
    + exact (Hinv k' z' Hf').
Qed.

Lemma dep_join_find : forall dm1 dm2 k z,
  dep_find k (dep_join dm1 dm2) = Some z ->
  exists z1 z2, dep_find k dm1 = Some z1 /\ dep_find k dm2 = Some z2 /\ z = z_join z1 z2.
Proof.
  intros dm1 dm2 k z Hf. unfold dep_join in Hf.
  apply (dep_join_aux_find dm1 dm2 [] dm1 k z I); [| exact Hf].
  intros k' z' H. discriminate.
Qed.

Lemma expr_deps_mono : forall dm dm',
  wf_dep_map dm ->
  wf_dep_map dm' ->
  (forall k z', dep_find k dm' = Some z' ->
     exists z, dep_find k dm = Some z /\
               (is_ztop z -> is_ztop z') /\
               (forall b p, gamma_zone z b p -> gamma_zone z' b p)) ->
  forall e,
    (is_ztop (expr_deps dm e) -> is_ztop (expr_deps dm' e)) /\
    (forall b p, gamma_zone (expr_deps dm e) b p -> gamma_zone (expr_deps dm' e) b p).
Proof.
  intros dm dm' Hwf Hwf' Href e.
  cut (((is_ztop (expr_deps dm e) -> is_ztop (expr_deps dm' e)) /\
        (forall b p, gamma_zone (expr_deps dm e) b p -> gamma_zone (expr_deps dm' e) b p)) /\
       match e with
       | ELMem p _ _ =>
           (is_ztop (expr_deps dm p) -> is_ztop (expr_deps dm' p)) /\
           (forall b p0, gamma_zone (expr_deps dm p) b p0 -> gamma_zone (expr_deps dm' p) b p0)
       | _ => True
       end).
  { intros [H _]. exact H. }
  assert (Hcell : forall k,
    let z1 := match dep_find k dm with Some z => z | None => z_top end in
    let z2 := match dep_find k dm' with Some z => z | None => z_top end in
    wf_zone z1 /\ wf_zone z2 /\
    (is_ztop z1 -> is_ztop z2) /\
    (forall b p, gamma_zone z1 b p -> gamma_zone z2 b p)).
  { intro k. simpl.
    destruct (dep_find k dm') as [z' |] eqn:Ef'.
    - destruct (Href k z' Ef') as [z [Ef [Ht Hg]]]. rewrite Ef.
      repeat split; try assumption;
        [exact (dep_find_wf _ _ _ Hwf Ef) | exact (dep_find_wf _ _ _ Hwf' Ef')].
    - destruct (dep_find k dm) as [z |] eqn:Ef.
      + pose proof (dep_find_wf _ _ _ Hwf Ef) as Hwz.
        repeat split; try exact Hwz; try exact z_top_wf; try (intros _; exact I).
        intros b p Hg. apply z_top_full. exact (gamma_zone_nonneg z b p Hwz Hg).
      + repeat split; try exact z_top_wf; auto. }
  induction e; simpl; split; try exact I.
  - split; auto.
  - split; auto.
  - destruct (Hcell (ELVar vid ty vol)) as (_ & _ & Ht & Hg). split; assumption.
  - destruct (Hcell (ELMem e ty vol)) as (Hw1 & Hw1' & Ht1 & Hg1).
    destruct IHe as [[Ht2 Hg2] _].
    exact (z_join_mono _ _ _ _ Hw1 Hw1' (expr_deps_wf dm e Hwf) (expr_deps_wf dm' e Hwf')
             Hg1 Hg2 Ht1 Ht2).
  - exact (proj1 IHe).
  - destruct e; try exact (proj2 IHe); split; auto.
  - exact (proj1 IHe).
  - destruct IHe1 as [[Ht1 Hg1] _]. destruct IHe2 as [[Ht2 Hg2] _].
    exact (z_join_mono _ _ _ _
             (expr_deps_wf dm e1 Hwf) (expr_deps_wf dm' e1 Hwf')
             (expr_deps_wf dm e2 Hwf) (expr_deps_wf dm' e2 Hwf')
             Hg1 Hg2 Ht1 Ht2).
  - exact (proj1 IHe).
Qed.

Theorem dep_join_sound_l : forall dm1 dm2 st,
  wf_dep_map dm1 ->
  wf_dep_map dm2 ->
  dep_map_sound dm1 st ->
  dep_map_sound (dep_join dm1 dm2) st.
Proof.
  intros dm1 dm2 st Hwf1 Hwf2 [Hsvar Hsmem].
  assert (Hmono : forall e b p,
    gamma_zone (expr_deps dm1 e) b p -> gamma_zone (expr_deps (dep_join dm1 dm2) e) b p).
  { intro e.
    assert (Href : forall k z', dep_find k (dep_join dm1 dm2) = Some z' ->
      exists z, dep_find k dm1 = Some z /\
                (is_ztop z -> is_ztop z') /\
                (forall b p, gamma_zone z b p -> gamma_zone z' b p)).
    { intros k z' Hf'. apply dep_join_find in Hf' as [z1 [z2 [Ef1 [Ef2 Hz']]]].
      subst z'. exists z1. split; [exact Ef1 |].
      split; [intro Ht; apply z_join_is_ztop; left; exact Ht |].
      intros b p Hg. apply z_join_sound;
        [exact (dep_find_wf _ _ _ Hwf1 Ef1) | exact (dep_find_wf _ _ _ Hwf2 Ef2) | left; exact Hg]. }
    exact (proj2 (expr_deps_mono dm1 (dep_join dm1 dm2) Hwf1 (dep_join_wf _ _ Hwf1 Hwf2) Href e)). }
  split.
  - intros vid ty vol. apply Hmono. exact (Hsvar vid ty vol).
  - intros ptr ty vol b ofs Heval. apply Hmono. exact (Hsmem ptr ty vol b ofs Heval).
Qed.

Theorem dep_join_sound_r : forall dm1 dm2 st,
  wf_dep_map dm1 ->
  wf_dep_map dm2 ->
  dep_map_sound dm2 st ->
  dep_map_sound (dep_join dm1 dm2) st.
Proof.
  intros dm1 dm2 st Hwf1 Hwf2 [Hsvar Hsmem].
  assert (Hmono : forall e b p,
    gamma_zone (expr_deps dm2 e) b p -> gamma_zone (expr_deps (dep_join dm1 dm2) e) b p).
  { intro e.
    assert (Href : forall k z', dep_find k (dep_join dm1 dm2) = Some z' ->
      exists z, dep_find k dm2 = Some z /\
                (is_ztop z -> is_ztop z') /\
                (forall b p, gamma_zone z b p -> gamma_zone z' b p)).
    { intros k z' Hf'. apply dep_join_find in Hf' as [z1 [z2 [Ef1 [Ef2 Hz']]]].
      subst z'. exists z2. split; [exact Ef2 |].
      split; [intro Ht; apply z_join_is_ztop; right; exact Ht |].
      intros b p Hg. apply z_join_sound;
        [exact (dep_find_wf _ _ _ Hwf1 Ef1) | exact (dep_find_wf _ _ _ Hwf2 Ef2) | right; exact Hg]. }
    exact (proj2 (expr_deps_mono dm2 (dep_join dm1 dm2) Hwf2 (dep_join_wf _ _ Hwf1 Hwf2) Href e)). }
  split.
  - intros vid ty vol. apply Hmono. exact (Hsvar vid ty vol).
  - intros ptr ty vol b ofs Heval. apply Hmono. exact (Hsmem ptr ty vol b ofs Heval).
Qed.

(** ========================================================================= *)
(** Section 2: Constructors and lattice operations on [eq_domain_state]       *)
(** ========================================================================= *)

Definition eqd_empty : eq_domain_state :=
  mk_eq_domain_state eqs_empty [] z_bottom.

Definition eqd_top : eq_domain_state :=
  mk_eq_domain_state eqs_empty [] z_top.

(** Lattice inclusion: [s1 <= s2] iff every equality in [s2] is implied by [s1]
    (more equalities = smaller concretization) and [eds_modified s1 <= eds_modified s2]. *)
Definition eqd_is_included (s1 s2 : eq_domain_state) : bool :=
  eqs_subset (eds_eqs s2) (eds_eqs s1) &&
  z_is_included (eds_modified s1) (eds_modified s2).

Definition eqd_join (s1 s2 : eq_domain_state) : eq_domain_state :=
  mk_eq_domain_state
    (eqs_inter (eds_eqs s1) (eds_eqs s2))
    (dep_join (eds_deps s1) (eds_deps s2))
    (z_join (eds_modified s1) (eds_modified s2)).

Definition eqd_widen (s1 s2 : eq_domain_state) : eq_domain_state :=
  eqd_join s1 s2.

Definition eqd_narrow (s1 s2 : eq_domain_state) : eq_domain_state :=
  mk_eq_domain_state
    (eqs_union (eds_eqs s1) (eds_eqs s2))
    (eds_deps s1)
    (z_narrow (eds_modified s1) (eds_modified s2)).

(** Concatenation of caller [pre] and callee [post]: kill the zone modified by
    [post] in [pre], then unite surviving [pre] equalities with [post]. *)
Definition eqd_concat (pre post : eq_domain_state) : eq_domain_state :=
  let pre_killed := eqs_kill_zone (eds_deps pre) (eds_modified post) (eds_eqs pre) in
  mk_eq_domain_state
    (eqs_union pre_killed (eds_eqs post))
    (dep_join (eds_deps pre) (eds_deps post))
    (z_join (eds_modified pre) (eds_modified post)).

(** --- Well-formedness and soundness of lattice operations --- *)

Theorem eqd_empty_wf : wf_eq_domain_state eqd_empty.
Proof.
  split; [exact eqs_empty_wf | split; [constructor | exact z_bottom_wf]].
Qed.

Theorem eqd_empty_sound : forall st,
  dep_map_sound (eds_deps eqd_empty) st ->
  gamma_eq_domain eqd_empty st.
Proof.
  intros st Hdm. split; [exact (eqs_empty_sound st) | exact Hdm].
Qed.

Theorem eqd_top_wf : wf_eq_domain_state eqd_top.
Proof.
  split; [exact eqs_empty_wf | split; [constructor | exact z_top_wf]].
Qed.

Theorem eqd_top_sound : forall st,
  dep_map_sound (eds_deps eqd_top) st ->
  gamma_eq_domain eqd_top st.
Proof.
  intros st Hdm. split; [exact (eqs_empty_sound st) | exact Hdm].
Qed.

Theorem eqd_is_included_sound : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  eqd_is_included s1 s2 = true ->
  gamma_eq_domain s1 st ->
  dep_map_sound (eds_deps s2) st ->
  gamma_eq_domain s2 st.
Proof.
  intros s1 s2 st [Hwfe1 _] [Hwfe2 _] Hinc [Hge1 _] Hdm2.
  unfold eqd_is_included in Hinc. apply andb_true_iff in Hinc as [Hsub _].
  split; [exact (eqs_subset_sound _ _ st Hwfe2 Hwfe1 Hsub Hge1) | exact Hdm2].
Qed.

Theorem eqd_is_included_mod_sound : forall s1 s2 b p,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  eqd_is_included s1 s2 = true ->
  gamma_zone (eds_modified s1) b p ->
  gamma_zone (eds_modified s2) b p.
Proof.
  intros s1 s2 b p [_ [_ Hwzm1]] [_ [_ Hwzm2]] Hinc Hg.
  unfold eqd_is_included in Hinc. apply andb_true_iff in Hinc as [_ Hzinc].
  exact (z_is_included_sound _ _ Hwzm1 Hwzm2 Hzinc b p Hg).
Qed.

Theorem eqd_join_wf : forall s1 s2,
  wf_eq_domain_state s1 -> wf_eq_domain_state s2 -> wf_eq_domain_state (eqd_join s1 s2).
Proof.
  intros s1 s2 [H1e [H1d H1m]] [H2e [H2d H2m]].
  split; [exact (eqs_inter_wf _ _ H1e H2e) |].
  split; [exact (dep_join_wf _ _ H1d H2d) | exact (z_join_wf _ _ H1m H2m)].
Qed.

Theorem eqd_join_sound_l : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain (eqd_join s1 s2) st.
Proof.
  intros s1 s2 st [H1e [H1d _]] [H2e [H2d _]] [Hg1 Hd1].
  split; [exact (eqs_inter_sound_l _ _ st H1e H2e Hg1) | exact (dep_join_sound_l _ _ st H1d H2d Hd1)].
Qed.

Theorem eqd_join_sound_r : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (eqd_join s1 s2) st.
Proof.
  intros s1 s2 st [H1e [H1d _]] [H2e [H2d _]] [Hg2 Hd2].
  split; [exact (eqs_inter_sound_r _ _ st H1e H2e Hg2) | exact (dep_join_sound_r _ _ st H1d H2d Hd2)].
Qed.

Theorem eqd_widen_wf : forall s1 s2,
  wf_eq_domain_state s1 -> wf_eq_domain_state s2 -> wf_eq_domain_state (eqd_widen s1 s2).
Proof. exact eqd_join_wf. Qed.

Theorem eqd_widen_sound_l : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain (eqd_widen s1 s2) st.
Proof. exact eqd_join_sound_l. Qed.

Theorem eqd_widen_sound_r : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (eqd_widen s1 s2) st.
Proof. exact eqd_join_sound_r. Qed.

Theorem eqd_narrow_wf : forall s1 s2,
  wf_eq_domain_state s1 -> wf_eq_domain_state s2 -> wf_eq_domain_state (eqd_narrow s1 s2).
Proof.
  intros s1 s2 [H1e [H1d H1m]] [H2e [_ H2m]].
  split; [exact (eqs_union_wf _ _ H1e H2e) |].
  split; [exact H1d | exact (z_narrow_wf _ _ H1m H2m)].
Qed.

Theorem eqd_narrow_sound : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (eqd_narrow s1 s2) st.
Proof.
  intros s1 s2 st [H1e _] [H2e _] [Hg1 Hd1] [Hg2 _].
  split; [exact (eqs_union_sound _ _ st H1e H2e Hg1 Hg2) | exact Hd1].
Qed.

Theorem eqd_concat_wf : forall pre post,
  wf_eq_domain_state pre -> wf_eq_domain_state post -> wf_eq_domain_state (eqd_concat pre post).
Proof.
  intros pre post [Hpe [Hpd Hpm]] [Hqe [Hqd Hqm]].
  split; [apply eqs_union_wf; [exact (eqs_kill_zone_wf _ _ _ Hpe) | exact Hqe] |].
  split; [exact (dep_join_wf _ _ Hpd Hqd) | exact (z_join_wf _ _ Hpm Hqm)].
Qed.

Theorem eqd_concat_sound : forall pre post st_pre st_post,
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  gamma_eq_domain pre st_pre ->
  gamma_eq_domain post st_post ->
  cstate_agree_outside (eds_modified post) st_pre st_post ->
  gamma_eq_domain (eqd_concat pre post) st_post.
Proof.
  intros pre post st_pre st_post [Hpe [Hpd _]] [Hqe [Hqd Hqm]] [Hgpre Hdpre] [Hgpost Hdpost] Hagree.
  split.
  - apply eqs_union_sound;
      [exact (eqs_kill_zone_wf _ _ _ Hpe) | exact Hqe | | exact Hgpost].
    exact (eqs_kill_zone_sound (eds_deps pre) (eds_modified post) st_pre st_post (eds_eqs pre)
             Hpd Hqm Hdpre Hagree Hgpre).
  - exact (dep_join_sound_r _ _ st_post Hpd Hqd Hdpost).
Qed.

(** ========================================================================= *)
(** Section 3: Transfer and query operations                                  *)
(** ========================================================================= *)

(** Kill every expression whose [expr_deps (eds_deps s) e] intersects [z],
    including [EAddrOf (ELMem ptr _ _)] when [ptr]'s deps intersect [z].
    For [KModified], join [z] into [eds_modified]; for [KDeleted], keep
    [eds_modified] unchanged so recursive writes are never lost. *)
Definition eqd_kill_zone (kt : kill_type) (z : zone) (s : eq_domain_state)
  : eq_domain_state :=
  let eqs' := eqs_kill_zone (eds_deps s) z (eds_eqs s) in
  let mod' :=
    match kt with
    | KModified => z_join (eds_modified s) z
    | KDeleted => eds_modified s
    end in
  mk_eq_domain_state eqs' (eds_deps s) mod'.

Theorem eqd_kill_zone_wf : forall kt z s,
  wf_eq_domain_state s -> wf_zone z -> wf_eq_domain_state (eqd_kill_zone kt z s).
Proof.
  intros kt z s [He [Hd Hm]] Hwz.
  split; [exact (eqs_kill_zone_wf _ _ _ He) |].
  split; [exact Hd | destruct kt; [exact (z_join_wf _ _ Hm Hwz) | exact Hm]].
Qed.

Theorem eqd_kill_zone_sound : forall kt z s st1 st2,
  wf_eq_domain_state s ->
  wf_zone z ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside z st1 st2 ->
  gamma_eq_domain (eqd_kill_zone kt z s) st2.
Proof.
  intros kt z s st1 st2 [_ [Hd _]] Hwz [Hge Hds1] Hds2 Hagree.
  split; [exact (eqs_kill_zone_sound (eds_deps s) z st1 st2 (eds_eqs s) Hd Hwz Hds1 Hagree Hge)
         | exact Hds2].
Qed.

Theorem eqd_kill_zone_modified_mono : forall kt z s b p,
  wf_eq_domain_state s ->
  wf_zone z ->
  gamma_zone (eds_modified s) b p ->
  gamma_zone (eds_modified (eqd_kill_zone kt z s)) b p.
Proof.
  intros kt z s b p [_ [_ Hm]] Hwz Hg.
  destruct kt; simpl; [apply z_join_sound; [exact Hm | exact Hwz | left; exact Hg] | exact Hg].
Qed.

Theorem eqd_kill_zone_modified_covers : forall z s b p,
  wf_eq_domain_state s ->
  wf_zone z ->
  gamma_zone z b p ->
  gamma_zone (eds_modified (eqd_kill_zone KModified z s)) b p.
Proof.
  intros z s b p [_ [_ Hm]] Hwz Hg. simpl.
  apply z_join_sound; [exact Hm | exact Hwz | right; exact Hg].
Qed.

(** Indirect dependencies of an lvalue (pointer footprint for [ELMem]). *)
Definition lval_indirect_deps (dm : dep_map) (lv : sym_expr) : zone :=
  match lv with
  | ELMem ptr _ _ => expr_deps dm ptr
  | _ => z_bottom
  end.

Lemma lval_indirect_deps_wf : forall dm lv,
  wf_dep_map dm -> wf_zone (lval_indirect_deps dm lv).
Proof.
  intros dm lv Hwdm. destruct lv; simpl; try exact z_bottom_wf.
  exact (expr_deps_wf dm lv Hwdm).
Qed.

(** Assignment [lv := e] writing to [write_zone]:
    1. Kills [write_zone] (with [KModified]).
    2. Unites [lv] and [e] only when [lv] is an lvalue, neither [lv] nor [e]
       is volatile, their scalar types match, and neither [expr_deps dm e]
       nor [lval_indirect_deps dm lv] intersects [write_zone]. *)
Definition eqd_assign (lv e : sym_expr) (write_zone : zone) (s : eq_domain_state)
  : eq_domain_state :=
  let s_killed := eqd_kill_zone KModified write_zone s in
  let dm := eds_deps s in
  let can_unite :=
    is_lval lv &&
    negb (expr_is_volatile lv) &&
    negb (expr_is_volatile e) &&
    scalar_ty_eqb (expr_ty lv) (expr_ty e) &&
    negb (z_intersects (expr_deps dm e) write_zone) &&
    negb (z_intersects (lval_indirect_deps dm lv) write_zone) in
  if can_unite then
    mk_eq_domain_state
      (eqs_unite lv e (eds_eqs s_killed))
      (eds_deps s_killed)
      (eds_modified s_killed)
  else
    s_killed.

Theorem eqd_assign_wf : forall lv e wz s,
  wf_eq_domain_state s -> wf_zone wz -> wf_eq_domain_state (eqd_assign lv e wz s).
Proof.
  intros lv e wz s Hwfs Hwz.
  pose proof (eqd_kill_zone_wf KModified wz s Hwfs Hwz) as Hwfk.
  unfold eqd_assign. destruct (_ && _ && _ && _ && _ && _); [| exact Hwfk].
  destruct Hwfk as [Hk_e [Hk_d Hk_m]].
  split; [exact (eqs_unite_wf lv e _ Hk_e) | split; assumption].
Qed.

Lemma z_intersects_false_disj : forall z1 z2,
  wf_zone z1 -> wf_zone z2 ->
  z_intersects z1 z2 = false ->
  zones_disjoint z1 z2.
Proof.
  intros z1 z2 Hw1 Hw2 Hf b p H1 H2.
  pose proof (z_intersects_sound z1 z2 Hw1 Hw2 (ex_intro _ b (ex_intro _ p (conj H1 H2)))) as Ht.
  congruence.
Qed.

Theorem eqd_assign_sound : forall lv e wz s st1 st2,
  wf_eq_domain_state s ->
  wf_zone wz ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside wz st1 st2 ->
  (is_lval lv = true ->
   expr_is_volatile lv = false ->
   expr_is_volatile e = false ->
   scalar_ty_eqb (expr_ty lv) (expr_ty e) = true ->
   zones_disjoint (lval_indirect_deps (eds_deps s) lv) wz ->
   eval_sym_expr st2 lv = eval_sym_expr st1 e) ->
  gamma_eq_domain (eqd_assign lv e wz s) st2.
Proof.
  intros lv e wz s st1 st2 Hwfs Hwz Hgs1 Hds2 Hagree Hassign.
  pose proof (eqd_kill_zone_wf KModified wz s Hwfs Hwz) as Hwfk.
  pose proof (eqd_kill_zone_sound KModified wz s st1 st2 Hwfs Hwz Hgs1 Hds2 Hagree) as Hgk.
  unfold eqd_assign.
  destruct (is_lval lv && negb (expr_is_volatile lv) && negb (expr_is_volatile e) &&
            scalar_ty_eqb (expr_ty lv) (expr_ty e) &&
            negb (z_intersects (expr_deps (eds_deps s) e) wz) &&
            negb (z_intersects (lval_indirect_deps (eds_deps s) lv) wz)) eqn:Ecan;
    [| exact Hgk].
  repeat (apply andb_true_iff in Ecan as [Ecan ?]).
  rename H into Hni_lv, H0 into Hni_e, H1 into Hty, H2 into Hve, H3 into Hvlv.
  apply negb_true_iff in Hvlv, Hve, Hni_e, Hni_lv.
  destruct Hwfs as [_ [Hwdm _]].
  destruct Hgs1 as [_ Hds1].
  assert (Hdisj_e : zones_disjoint (expr_deps (eds_deps s) e) wz)
    by exact (z_intersects_false_disj _ _ (expr_deps_wf _ e Hwdm) Hwz Hni_e).
  assert (Hdisj_lv : zones_disjoint (lval_indirect_deps (eds_deps s) lv) wz)
    by exact (z_intersects_false_disj _ _ (lval_indirect_deps_wf _ lv Hwdm) Hwz Hni_lv).
  assert (He_eq : eval_sym_expr st1 e = eval_sym_expr st2 e)
    by exact (eval_sym_expr_frame _ st1 st2 wz e Hwdm Hds1 Hagree Hdisj_e).
  assert (Hlv_eq : eval_sym_expr st2 lv = eval_sym_expr st2 e).
  { rewrite <- He_eq. exact (Hassign Ecan Hvlv Hve Hty Hdisj_lv). }
  destruct Hwfk as [Hwke _]. destruct Hgk as [Hgke Hdk].
  split; [exact (eqs_unite_sound lv e _ st2 Hwke Hlv_eq Hgke) | exact Hdk].
Qed.

(** Assume equality [e1 == e2]: unites [e1] and [e2] only when non-volatile,
    scalar types match, and for floating-point types [no_signed_zero_conflict]
    is [true] (guarding against IEEE-754 [-0.0 == +0.0], [NaN], and
    signed/unsigned mismatches). *)
Definition is_float_ty (ty : scalar_ty) : bool :=
  match ty with
  | TyFloat _ => true
  | _ => false
  end.

Definition cval_has_ty (v : cval) (ty : scalar_ty) : Prop :=
  match v, ty with
  | CVInt _ b1 s1, TyInt b2 s2 => b1 = b2 /\ s1 = s2
  | CVFloat _ d1, TyFloat d2 => d1 = d2
  | CVPtr _ _, TyPtr => True
  | _, _ => False
  end.

Definition eqd_assume_eq (e1 e2 : sym_expr) (no_signed_zero_conflict : bool)
  (s : eq_domain_state) : eq_domain_state :=
  let ty1 := expr_ty e1 in
  let ty2 := expr_ty e2 in
  let float_ok := if is_float_ty ty1 then no_signed_zero_conflict else true in
  if negb (expr_is_volatile e1) &&
     negb (expr_is_volatile e2) &&
     scalar_ty_eqb ty1 ty2 &&
     float_ok
  then
    mk_eq_domain_state (eqs_unite e1 e2 (eds_eqs s)) (eds_deps s) (eds_modified s)
  else
    s.

Theorem eqd_assume_eq_wf : forall e1 e2 nsz s,
  wf_eq_domain_state s -> wf_eq_domain_state (eqd_assume_eq e1 e2 nsz s).
Proof.
  intros e1 e2 nsz s [He [Hd Hm]].
  unfold eqd_assume_eq.
  destruct (negb (expr_is_volatile e1) && negb (expr_is_volatile e2) &&
            scalar_ty_eqb (expr_ty e1) (expr_ty e2) &&
            (if is_float_ty (expr_ty e1) then nsz else true));
    [split; [exact (eqs_unite_wf e1 e2 _ He) | split; assumption]
    | split; [exact He | split; assumption]].
Qed.

Theorem eqd_assume_eq_sound : forall e1 e2 nsz s st v1 v2,
  wf_eq_domain_state s ->
  gamma_eq_domain s st ->
  eval_sym_expr st e1 = Some v1 ->
  eval_sym_expr st e2 = Some v2 ->
  cval_has_ty v1 (expr_ty e1) ->
  cval_has_ty v2 (expr_ty e2) ->
  cval_c99_eq v1 v2 = Some true ->
  (nsz = true ->
   match v1, v2 with
   | CVFloat a d1, CVFloat b d2 =>
       ~ (ieee_is_zero a d1 = true /\ ieee_is_zero b d2 = true /\ a <> b)
   | _, _ => True
   end) ->
  gamma_eq_domain (eqd_assume_eq e1 e2 nsz s) st.
Proof.
  intros e1 e2 nsz s st v1 v2 [He _] [Hge Hd] Ev1 Ev2 Ht1 Ht2 Hc99 Hnsz.
  unfold eqd_assume_eq.
  destruct (negb (expr_is_volatile e1) && negb (expr_is_volatile e2) &&
            scalar_ty_eqb (expr_ty e1) (expr_ty e2) &&
            (if is_float_ty (expr_ty e1) then nsz else true)) eqn:Eok;
    [| split; assumption].
  apply andb_true_iff in Eok as [_ Hfl].
  assert (Hv : v1 = v2).
  { apply cval_c99_eq_bit_eq_safe; [| exact Hc99].
    destruct v1 as [a1 b1 s1 | a1 d1 | p1 o1];
    destruct v2 as [a2 b2 s2 | a2 d2 | p2 o2]; try exact I.
    destruct (expr_ty e1) as [? ? | d |]; simpl in Ht1; try contradiction.
    simpl in Hfl. exact (Hnsz Hfl). }
  subst v2.
  split; [| exact Hd].
  apply (eqs_unite_sound e1 e2 _ st He); [congruence | exact Hge].
Qed.

(** Query: all expressions in [e]'s equivalence class except [e] itself. *)
Definition eqd_find_equivalents (e : sym_expr) (s : eq_domain_state)
  : list sym_expr :=
  match eqs_find e (eds_eqs s) with
  | None => []
  | Some c => filter (fun x => negb (sym_expr_eqb x e)) c
  end.

Theorem eqd_find_equivalents_sound : forall e s st e',
  wf_eq_domain_state s ->
  gamma_eq_domain s st ->
  In e' (eqd_find_equivalents e s) ->
  e' <> e /\ eval_sym_expr st e' = eval_sym_expr st e.
Proof.
  intros e s st e' [Hwfe _] [Hge _] Hin.
  unfold eqd_find_equivalents in Hin.
  destruct (eqs_find e (eds_eqs s)) as [c |] eqn:Ef; [| contradiction].
  apply (eqs_find_some e _ c Hwfe) in Ef as [Hcs Hec].
  apply filter_In in Hin as [He'c Hneq].
  apply negb_true_iff in Hneq.
  split.
  - intro Heq. subst e'.
    assert (Ht : sym_expr_eqb e e = true) by (apply sym_expr_eqb_eq; reflexivity).
    congruence.
  - unfold gamma_eq_set in Hge. rewrite Forall_forall in Hge.
    exact (Hge c Hcs e' e He'c Hec).
Qed.

(** Substitution: pick a smallest-height representative in [e]'s class,
    or [e] itself if [e] is not in any class. *)
Fixpoint min_height_expr (best : sym_expr) (l : list sym_expr) : sym_expr :=
  match l with
  | [] => best
  | x :: rest =>
      if Nat.ltb (expr_height x) (expr_height best)
      then min_height_expr x rest
      else min_height_expr best rest
  end.

Lemma min_height_expr_spec : forall l best,
  (min_height_expr best l = best \/ In (min_height_expr best l) l) /\
  (expr_height (min_height_expr best l) <= expr_height best)%nat.
Proof.
  induction l as [| x r IH]; intro best; simpl.
  - split; [left; reflexivity | lia].
  - destruct (Nat.ltb_spec (expr_height x) (expr_height best)) as [Hlt | Hge].
    + destruct (IH x) as [[Heq | Hin] Hle].
      * split; [right; left; symmetry; exact Heq | lia].
      * split; [right; right; exact Hin | lia].
    + destruct (IH best) as [[Heq | Hin] Hle].
      * split; [left; exact Heq | lia].
      * split; [right; right; exact Hin | lia].
Qed.

Definition eqd_substitute (e : sym_expr) (s : eq_domain_state) : sym_expr :=
  match eqs_find e (eds_eqs s) with
  | None => e
  | Some c => min_height_expr e c
  end.

Theorem eqd_substitute_sound : forall e s st,
  wf_eq_domain_state s ->
  gamma_eq_domain s st ->
  eval_sym_expr st (eqd_substitute e s) = eval_sym_expr st e.
Proof.
  intros e s st [Hwfe _] [Hge _].
  unfold eqd_substitute.
  destruct (eqs_find e (eds_eqs s)) as [c |] eqn:Ef; [| reflexivity].
  apply (eqs_find_some e _ c Hwfe) in Ef as [Hcs Hec].
  destruct (min_height_expr_spec c e) as [[Heq | Hin] _].
  - rewrite Heq. reflexivity.
  - unfold gamma_eq_set in Hge. rewrite Forall_forall in Hge.
    exact (Hge c Hcs (min_height_expr e c) e Hin Hec).
Qed.

Theorem eqd_substitute_height : forall e s,
  (expr_height (eqd_substitute e s) <= expr_height e)%nat.
Proof.
  intros e s. unfold eqd_substitute.
  destruct (eqs_find e (eds_eqs s)) as [c |]; [exact (proj2 (min_height_expr_spec c e)) | lia].
Qed.

(** Verified [eqs_choose]: picks the first class from [eds_eqs s], never
    returning an empty class on dependency-only entries (fixes Bug 4). *)
Definition eqs_choose (s : eq_domain_state) : option eq_class :=
  match eds_eqs s with
  | [] => None
  | c :: _ => Some c
  end.

Theorem eqs_choose_wf : forall s c,
  wf_eq_domain_state s ->
  eqs_choose s = Some c ->
  wf_eq_class c /\ (2 <= eq_cardinal c)%nat.
Proof.
  intros s c [Hwfe _] Hch. unfold eqs_choose in Hch.
  destruct (eds_eqs s) as [| c0 r] eqn:Es; [discriminate |].
  inversion Hch; subst c0.
  assert (Hwfc : wf_eq_class c)
    by exact (wf_eq_set_in_wf (c :: r) c Hwfe (or_introl eq_refl)).
  split; [exact Hwfc | exact (eq_cardinal_wf c Hwfc)].
Qed.

Theorem eqs_choose_sound : forall s c st,
  gamma_eq_domain s st ->
  eqs_choose s = Some c ->
  gamma_eq_class c st.
Proof.
  intros s c st [Hge _] Hch. unfold eqs_choose in Hch.
  destruct (eds_eqs s) as [| c0 r] eqn:Es; [discriminate |].
  inversion Hch; subst c0.
  unfold gamma_eq_set in Hge.
  inversion Hge; assumption.
Qed.

(** ========================================================================= *)
(** Section 4: Scope and interprocedural call operations                      *)
(** ========================================================================= *)

Definition eqd_enter_scope (z : zone) (s : eq_domain_state) : eq_domain_state :=
  eqd_kill_zone KDeleted z s.

Definition eqd_leave_scope (z : zone) (s : eq_domain_state) : eq_domain_state :=
  eqd_kill_zone KDeleted z s.

Theorem eqd_enter_scope_wf : forall z s,
  wf_eq_domain_state s -> wf_zone z -> wf_eq_domain_state (eqd_enter_scope z s).
Proof. intros z s. exact (eqd_kill_zone_wf KDeleted z s). Qed.

Theorem eqd_enter_scope_sound : forall z s st1 st2,
  wf_eq_domain_state s ->
  wf_zone z ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside z st1 st2 ->
  gamma_eq_domain (eqd_enter_scope z s) st2.
Proof. intros z s st1 st2. exact (eqd_kill_zone_sound KDeleted z s st1 st2). Qed.

Theorem eqd_leave_scope_wf : forall z s,
  wf_eq_domain_state s -> wf_zone z -> wf_eq_domain_state (eqd_leave_scope z s).
Proof. intros z s. exact (eqd_kill_zone_wf KDeleted z s). Qed.

Theorem eqd_leave_scope_sound : forall z s st1 st2,
  wf_eq_domain_state s ->
  wf_zone z ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside z st1 st2 ->
  gamma_eq_domain (eqd_leave_scope z s) st2.
Proof. intros z s st1 st2. exact (eqd_kill_zone_sound KDeleted z s st1 st2). Qed.

Fixpoint eqd_bind_formals (formals : list (sym_expr * sym_expr * zone))
  (s : eq_domain_state) : eq_domain_state :=
  match formals with
  | [] => s
  | (formal, actual, wz) :: rest =>
      eqd_bind_formals rest (eqd_assign formal actual wz s)
  end.

Definition eqd_start_call (mode : call_init_mode)
  (formals : list (sym_expr * sym_expr * zone)) (s : eq_domain_state)
  : eq_domain_state :=
  match mode with
  | CallISCaller =>
      let s0 := mk_eq_domain_state (eds_eqs s) (eds_deps s) z_bottom in
      eqd_bind_formals formals s0
  | CallISFormals =>
      let s0 := mk_eq_domain_state eqs_empty (eds_deps s) z_bottom in
      eqd_bind_formals formals s0
  | CallISEmpty =>
      mk_eq_domain_state eqs_empty (eds_deps s) z_bottom
  end.

Definition eqd_finalize_call (mode : call_init_mode)
  (pre post : eq_domain_state) : eq_domain_state :=
  match mode with
  | CallISCaller =>
      mk_eq_domain_state (eds_eqs post) (eds_deps post)
        (z_join (eds_modified pre) (eds_modified post))
  | CallISFormals | CallISEmpty =>
      eqd_concat pre post
  end.

Lemma eqd_bind_formals_wf : forall formals s,
  wf_eq_domain_state s ->
  Forall (fun f => wf_zone (snd f)) formals ->
  wf_eq_domain_state (eqd_bind_formals formals s).
Proof.
  induction formals as [| [[lv e] wz] rest IH]; intros s Hwfs Hfa; simpl; [exact Hwfs |].
  inversion Hfa as [| ? ? Hwz Hrest]; subst. simpl in Hwz.
  exact (IH _ (eqd_assign_wf lv e wz s Hwfs Hwz) Hrest).
Qed.

Theorem eqd_start_call_wf : forall mode formals s,
  wf_eq_domain_state s ->
  Forall (fun f => wf_zone (snd f)) formals ->
  wf_eq_domain_state (eqd_start_call mode formals s).
Proof.
  intros mode formals s [He [Hd _]] Hfa.
  destruct mode; simpl.
  - apply eqd_bind_formals_wf; [| exact Hfa].
    split; [exact He | split; [exact Hd | exact z_bottom_wf]].
  - apply eqd_bind_formals_wf; [| exact Hfa].
    split; [exact eqs_empty_wf | split; [exact Hd | exact z_bottom_wf]].
  - split; [exact eqs_empty_wf | split; [exact Hd | exact z_bottom_wf]].
Qed.

(** Concrete execution relation for sequential formal-parameter bindings. *)
Inductive exec_bind_formals (dm : dep_map)
  : list (sym_expr * sym_expr * zone) -> cstate -> cstate -> Prop :=
| EBF_nil : forall st, exec_bind_formals dm [] st st
| EBF_cons : forall lv e wz rest st1 st2 st3,
    wf_zone wz ->
    dep_map_sound dm st2 ->
    cstate_agree_outside wz st1 st2 ->
    (is_lval lv = true ->
     expr_is_volatile lv = false ->
     expr_is_volatile e = false ->
     scalar_ty_eqb (expr_ty lv) (expr_ty e) = true ->
     zones_disjoint (lval_indirect_deps dm lv) wz ->
     eval_sym_expr st2 lv = eval_sym_expr st1 e) ->
    exec_bind_formals dm rest st2 st3 ->
    exec_bind_formals dm ((lv, e, wz) :: rest) st1 st3.

Lemma eqd_assign_deps : forall lv e wz s,
  eds_deps (eqd_assign lv e wz s) = eds_deps s.
Proof.
  intros lv e wz s. unfold eqd_assign.
  destruct (_ && _ && _ && _ && _ && _); reflexivity.
Qed.

Lemma eqd_bind_formals_sound_aux : forall dm formals st1 st2,
  exec_bind_formals dm formals st1 st2 ->
  forall s,
    eds_deps s = dm ->
    wf_eq_domain_state s ->
    gamma_eq_domain s st1 ->
    gamma_eq_domain (eqd_bind_formals formals s) st2.
Proof.
  intros dm formals st1 st2 Hexec.
  induction Hexec; intros s Hdm Hwfs Hgs; simpl; [exact Hgs |].
  subst dm.
  apply IHHexec.
  - exact (eqd_assign_deps lv e wz s).
  - exact (eqd_assign_wf lv e wz s Hwfs H).
  - exact (eqd_assign_sound lv e wz s st1 st2 Hwfs H Hgs H0 H1 H2).
Qed.

Theorem eqd_start_call_sound : forall mode formals s st1 st2,
  wf_eq_domain_state s ->
  gamma_eq_domain s st1 ->
  exec_bind_formals (eds_deps s) formals st1 st2 ->
  gamma_eq_domain (eqd_start_call mode formals s)
    (match mode with CallISEmpty => st1 | _ => st2 end).
Proof.
  intros mode formals s st1 st2 [He [Hd _]] [Hge Hds1] Hexec.
  destruct mode; simpl.
  - apply (eqd_bind_formals_sound_aux (eds_deps s) formals st1 st2 Hexec);
      [reflexivity
      | split; [exact He | split; [exact Hd | exact z_bottom_wf]]
      | split; [exact Hge | exact Hds1]].
  - apply (eqd_bind_formals_sound_aux (eds_deps s) formals st1 st2 Hexec);
      [reflexivity
      | split; [exact eqs_empty_wf | split; [exact Hd | exact z_bottom_wf]]
      | split; [exact (eqs_empty_sound st1) | exact Hds1]].
  - split; [exact (eqs_empty_sound st1) | exact Hds1].
Qed.

Theorem eqd_finalize_call_wf : forall mode pre post,
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  wf_eq_domain_state (eqd_finalize_call mode pre post).
Proof.
  intros mode pre post Hpre Hpost.
  destruct mode; simpl; [| exact (eqd_concat_wf pre post Hpre Hpost)
                         | exact (eqd_concat_wf pre post Hpre Hpost)].
  destruct Hpre as [_ [_ Hpm]]. destruct Hpost as [Hqe [Hqd Hqm]].
  split; [exact Hqe | split; [exact Hqd | exact (z_join_wf _ _ Hpm Hqm)]].
Qed.

Theorem eqd_finalize_call_sound : forall mode pre post st_pre st_post,
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  gamma_eq_domain pre st_pre ->
  gamma_eq_domain post st_post ->
  cstate_agree_outside (eds_modified post) st_pre st_post ->
  gamma_eq_domain (eqd_finalize_call mode pre post) st_post.
Proof.
  intros mode pre post st_pre st_post Hpre Hpost Hgpre Hgpost Hagree.
  destruct mode; simpl;
    [exact Hgpost
    | exact (eqd_concat_sound pre post st_pre st_post Hpre Hpost Hgpre Hgpost Hagree)
    | exact (eqd_concat_sound pre post st_pre st_post Hpre Hpost Hgpre Hgpost Hagree)].
Qed.

(** ========================================================================= *)
(** Section 4b: Recursive calls with base substitution and withdrawal (#181)  *)
(** ========================================================================= *)

(** Add all bit offsets ([IItvTop]) of every non-negative base in [bases]
    into [z]. Covers both read bits (>= 0) and address scope sentinels (< 0). *)
Definition z_add_all_bits (bases : list base_id) (z : zone) : zone :=
  fold_left
    (fun acc b => if 0 <=? b then z_join acc (z_inject b IItvTop) else acc)
    bases z.

(** Translate a callee's modified zone [z] back through a reverted recursion
    substitution [subst] (pairs [(copy, orig)]): every modified bit of [copy]
    is also recorded at [orig], while preserving every bit already in [z]. *)
Definition z_revert_subst (subst : list (base_id * base_id)) (z : zone) : zone :=
  fold_left
    (fun acc p =>
       let '(c, o) := p in
       if 0 <=? o then z_join acc (z_inject o (z_find c z)) else acc)
    subst z.

Lemma z_add_all_bits_wf : forall bases z,
  wf_zone z -> wf_zone (z_add_all_bits bases z).
Proof.
  induction bases as [| b r IH]; intros z Hwz; simpl; [exact Hwz |].
  apply IH. destruct (Z.leb_spec 0 b) as [Hb | _]; [| exact Hwz].
  apply z_join_wf; [exact Hwz | apply z_inject_wf; [exact Hb | exact I]].
Qed.

Lemma z_add_all_bits_mono : forall bases z b p,
  wf_zone z ->
  gamma_zone z b p ->
  gamma_zone (z_add_all_bits bases z) b p.
Proof.
  induction bases as [| b0 r IH]; intros z b p Hwz Hg; simpl; [exact Hg |].
  destruct (Z.leb_spec 0 b0) as [Hb0 | _].
  - apply IH.
    + apply z_join_wf; [exact Hwz | apply z_inject_wf; [exact Hb0 | exact I]].
    + apply z_join_sound; [exact Hwz | apply z_inject_wf; [exact Hb0 | exact I] | left; exact Hg].
  - exact (IH z b p Hwz Hg).
Qed.

Lemma z_add_all_bits_in : forall bases z b p,
  wf_zone z ->
  In b bases ->
  0 <= b ->
  gamma_zone (z_add_all_bits bases z) b p.
Proof.
  induction bases as [| b0 r IH]; intros z b p Hwz Hin Hb; simpl in *; [contradiction |].
  destruct Hin as [Heq | Hin].
  - subst b0.
    assert (Hleb : (0 <=? b) = true) by (apply Z.leb_le; exact Hb).
    rewrite Hleb.
    assert (Hwz' : wf_zone (z_join z (z_inject b IItvTop)))
      by (apply z_join_wf; [exact Hwz | apply z_inject_wf; [exact Hb | exact I]]).
    apply z_add_all_bits_mono; [exact Hwz' |].
    apply z_join_sound; [exact Hwz | apply z_inject_wf; [exact Hb | exact I] | right].
    apply z_inject_iff. split; [reflexivity | exact I].
  - destruct (Z.leb_spec 0 b0) as [Hb0 | _].
    + apply IH; [apply z_join_wf; [exact Hwz | apply z_inject_wf; [exact Hb0 | exact I]]
                | exact Hin | exact Hb].
    + exact (IH z b p Hwz Hin Hb).
Qed.

Lemma z_revert_subst_aux_wf : forall subst orig_z acc,
  wf_zone orig_z ->
  wf_zone acc ->
  wf_zone (fold_left
    (fun a p =>
       let '(c, o) := p in
       if 0 <=? o then z_join a (z_inject o (z_find c orig_z)) else a)
    subst acc).
Proof.
  induction subst as [| [c o] r IH]; intros orig_z acc Hwo Hwa; simpl; [exact Hwa |].
  apply IH; [exact Hwo |].
  destruct (Z.leb_spec 0 o) as [Ho | _]; [| exact Hwa].
  apply z_join_wf; [exact Hwa | apply z_inject_wf; [exact Ho | exact (z_find_wf c orig_z Hwo)]].
Qed.

Lemma z_revert_subst_wf : forall subst z,
  wf_zone z -> wf_zone (z_revert_subst subst z).
Proof.
  intros subst z Hwz. exact (z_revert_subst_aux_wf subst z z Hwz Hwz).
Qed.

Lemma z_revert_subst_aux_mono : forall subst orig_z acc b p,
  wf_zone orig_z ->
  wf_zone acc ->
  gamma_zone acc b p ->
  gamma_zone (fold_left
    (fun a q =>
       let '(c, o) := q in
       if 0 <=? o then z_join a (z_inject o (z_find c orig_z)) else a)
    subst acc) b p.
Proof.
  induction subst as [| [c o] r IH]; intros orig_z acc b p Hwo Hwa Hg; simpl; [exact Hg |].
  destruct (Z.leb_spec 0 o) as [Ho | _].
  - assert (Hwi : wf_zone (z_inject o (z_find c orig_z)))
      by (apply z_inject_wf; [exact Ho | exact (z_find_wf c orig_z Hwo)]).
    apply IH; [exact Hwo | apply z_join_wf; assumption |].
    apply z_join_sound; [exact Hwa | exact Hwi | left; exact Hg].
  - exact (IH orig_z acc b p Hwo Hwa Hg).
Qed.

Lemma z_revert_subst_mono : forall subst z b p,
  wf_zone z ->
  gamma_zone z b p ->
  gamma_zone (z_revert_subst subst z) b p.
Proof.
  intros subst z b p Hwz Hg. exact (z_revert_subst_aux_mono subst z z b p Hwz Hwz Hg).
Qed.

Lemma z_revert_subst_aux_mapped : forall subst orig_z acc c o p,
  wf_zone orig_z ->
  wf_zone acc ->
  In (c, o) subst ->
  0 <= o ->
  gamma_zone orig_z c p ->
  gamma_zone (fold_left
    (fun a q =>
       let '(c0, o0) := q in
       if 0 <=? o0 then z_join a (z_inject o0 (z_find c0 orig_z)) else a)
    subst acc) o p.
Proof.
  induction subst as [| [c0 o0] r IH]; intros orig_z acc c o p Hwo Hwa Hin Ho Hg;
    simpl in *; [contradiction |].
  destruct Hin as [Heq | Hin].
  - inversion Heq; subst c0 o0.
    assert (Hleb : (0 <=? o) = true) by (apply Z.leb_le; exact Ho).
    rewrite Hleb.
    assert (Hwi : wf_zone (z_inject o (z_find c orig_z)))
      by (apply z_inject_wf; [exact Ho | exact (z_find_wf c orig_z Hwo)]).
    apply z_revert_subst_aux_mono; [exact Hwo | apply z_join_wf; assumption |].
    apply z_join_sound; [exact Hwa | exact Hwi | right].
    apply z_inject_iff. split; [reflexivity | exact (z_find_sound c orig_z p Hg)].
  - destruct (Z.leb_spec 0 o0) as [Ho0 | _].
    + apply IH with (c := c); try assumption.
      apply z_join_wf; [exact Hwa | apply z_inject_wf; [exact Ho0 | exact (z_find_wf c0 orig_z Hwo)]].
    + exact (IH orig_z acc c o p Hwo Hwa Hin Ho Hg).
Qed.

Lemma z_revert_subst_mapped : forall subst z c o p,
  wf_zone z ->
  In (c, o) subst ->
  0 <= o ->
  gamma_zone z c p ->
  gamma_zone (z_revert_subst subst z) o p.
Proof.
  intros subst z c o p Hwz Hin Ho Hg.
  exact (z_revert_subst_aux_mapped subst z z c o p Hwz Hwz Hin Ho Hg).
Qed.

(** Renaming-aware recursive [start_call]: kills every base involved in the
    recursion substitution ([subst], [(orig, copy)] pairs) and [withdrawal]
    in [CallISCaller] mode, and starts from [eqs_empty] in [CallISFormals]
    and [CallISEmpty] modes (no formal equalities across recursion). *)
Definition eqd_start_recursive_call (mode : call_init_mode)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (s : eq_domain_state) : eq_domain_state :=
  let rec_zone := z_add_all_bits (map fst subst ++ map snd subst ++ withdrawal) z_bottom in
  match mode with
  | CallISCaller =>
      let s_killed := eqd_leave_scope rec_zone s in
      mk_eq_domain_state (eds_eqs s_killed) (eds_deps s_killed) z_bottom
  | CallISFormals | CallISEmpty =>
      mk_eq_domain_state eqs_empty (eds_deps s) z_bottom
  end.

Theorem eqd_start_recursive_call_wf : forall mode subst withdrawal s,
  wf_eq_domain_state s ->
  wf_eq_domain_state (eqd_start_recursive_call mode subst withdrawal s).
Proof.
  intros mode subst withdrawal s Hwfs.
  unfold eqd_start_recursive_call.
  set (rz := z_add_all_bits (map fst subst ++ map snd subst ++ withdrawal) z_bottom).
  assert (Hwrz : wf_zone rz) by (apply z_add_all_bits_wf; exact z_bottom_wf).
  destruct mode.
  - destruct (eqd_leave_scope_wf rz s Hwfs Hwrz) as [He [Hd _]].
    split; [exact He | split; [exact Hd | exact z_bottom_wf]].
  - destruct Hwfs as [_ [Hd _]].
    split; [exact eqs_empty_wf | split; [exact Hd | exact z_bottom_wf]].
  - destruct Hwfs as [_ [Hd _]].
    split; [exact eqs_empty_wf | split; [exact Hd | exact z_bottom_wf]].
Qed.

Theorem eqd_start_recursive_call_sound : forall mode subst withdrawal s st_pre st_callee,
  wf_eq_domain_state s ->
  gamma_eq_domain s st_pre ->
  dep_map_sound (eds_deps s) st_callee ->
  Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
  Forall (fun w => 0 <= w) withdrawal ->
  (forall b p,
     ~ In b (map fst subst) ->
     ~ In b (map snd subst) ->
     ~ In b withdrawal ->
     st_pre b p = st_callee b p) ->
  gamma_eq_domain (eqd_start_recursive_call mode subst withdrawal s) st_callee.
Proof.
  intros mode subst withdrawal s st_pre st_callee Hwfs Hgs Hds Hsub Hw Hagree.
  unfold eqd_start_recursive_call.
  set (rz := z_add_all_bits (map fst subst ++ map snd subst ++ withdrawal) z_bottom).
  assert (Hwrz : wf_zone rz) by (apply z_add_all_bits_wf; exact z_bottom_wf).
  destruct mode.
  - assert (Hco : cstate_agree_outside rz st_pre st_callee).
    { intros b p Hnrz. apply Hagree; intro Hin.
      - apply in_map_iff in Hin as [[o c] [Hb Hin]]. simpl in Hb. subst o.
        rewrite Forall_forall in Hsub. destruct (Hsub (b, c) Hin) as [Hb0 _].
        apply Hnrz. apply z_add_all_bits_in; [exact z_bottom_wf | | exact Hb0].
        apply in_or_app. left. apply in_map_iff. exists (b, c). auto.
      - apply in_map_iff in Hin as [[o c] [Hb Hin]]. simpl in Hb. subst c.
        rewrite Forall_forall in Hsub. destruct (Hsub (o, b) Hin) as [_ Hb0].
        apply Hnrz. apply z_add_all_bits_in; [exact z_bottom_wf | | exact Hb0].
        apply in_or_app. right. apply in_or_app. left. apply in_map_iff. exists (o, b). auto.
      - rewrite Forall_forall in Hw. pose proof (Hw b Hin) as Hb0.
        apply Hnrz. apply z_add_all_bits_in; [exact z_bottom_wf | | exact Hb0].
        apply in_or_app. right. apply in_or_app. right. exact Hin. }
    pose proof (eqd_leave_scope_sound rz s st_pre st_callee Hwfs Hwrz Hgs Hds Hco) as [Hge Hdm].
    split; [exact Hge | exact Hdm].
  - split; [exact (eqs_empty_sound st_callee) | exact Hds].
  - split; [exact (eqs_empty_sound st_callee) | exact Hds].
Qed.

(** Renaming-aware recursive [finalize_call] (fixes GH #181):
    [subst] is Eva's reverted substitution (pairs [(copy, orig)]), and
    [withdrawal] are the non-address-taken caller locals/formals.
    1. Kills callee equalities referencing [copies], [origs], or [withdrawal]
       in [post] (since those bases revert to the caller's frame on return).
    2. Translates [eds_modified post] back from copy bases to original caller
       bases via [z_revert_subst] (and covers copy bases), so caller equalities
       on caller variables mutated through pointers during recursion are
       properly invalidated by [eqd_finalize_call]. *)
Definition eqd_finalize_recursive_call (mode : call_init_mode)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (pre post : eq_domain_state) : eq_domain_state :=
  let post_rec_zone := z_add_all_bits (map fst subst ++ map snd subst ++ withdrawal) z_bottom in
  let post_eqs := eqs_kill_zone (eds_deps post) post_rec_zone (eds_eqs post) in
  let mod_reverted := z_add_all_bits (map fst subst) (z_revert_subst subst (eds_modified post)) in
  let post_reverted := mk_eq_domain_state post_eqs (eds_deps post) mod_reverted in
  eqd_finalize_call mode pre post_reverted.

Theorem eqd_finalize_recursive_call_wf : forall mode subst withdrawal pre post,
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  wf_eq_domain_state (eqd_finalize_recursive_call mode subst withdrawal pre post).
Proof.
  intros mode subst withdrawal pre post Hpre [Hqe [Hqd Hqm]].
  unfold eqd_finalize_recursive_call.
  apply eqd_finalize_call_wf; [exact Hpre |].
  split; [exact (eqs_kill_zone_wf _ _ _ Hqe) |].
  split; [exact Hqd |].
  apply z_add_all_bits_wf. apply z_revert_subst_wf. exact Hqm.
Qed.

Theorem eqd_finalize_recursive_call_sound :
  forall mode subst withdrawal pre post st_pre st_callee_in st_callee_out st_final,
    wf_eq_domain_state pre ->
    wf_eq_domain_state post ->
    gamma_eq_domain pre st_pre ->
    gamma_eq_domain post st_callee_out ->
    dep_map_sound (eds_deps post) st_final ->
    cstate_agree_outside (eds_modified post) st_callee_in st_callee_out ->
    Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
    Forall (fun w => 0 <= w) withdrawal ->
    (forall c o p, In (c, o) subst -> st_callee_in c p = st_pre o p) ->
    (forall b p,
       ~ In b (map fst subst) ->
       ~ In b (map snd subst) ->
       ~ In b withdrawal ->
       st_callee_in b p = st_pre b p) ->
    (forall c o p, In (c, o) subst -> st_final o p = st_callee_out c p) ->
    (forall w p, In w withdrawal -> ~ In w (map snd subst) -> st_final w p = st_pre w p) ->
    (forall b p,
       ~ In b (map fst subst) ->
       ~ In b (map snd subst) ->
       ~ In b withdrawal ->
       st_final b p = st_callee_out b p) ->
    gamma_eq_domain (eqd_finalize_recursive_call mode subst withdrawal pre post) st_final.
Proof.
  intros mode subst withdrawal pre post st_pre st_callee_in st_callee_out st_final
    Hpre Hpost Hgpre Hgpost Hdm_final Hcallee Hsub Hw
    Hin_sub Hin_oth Hout_sub Hout_w Hout_oth.
  unfold eqd_finalize_recursive_call.
  set (prz := z_add_all_bits (map fst subst ++ map snd subst ++ withdrawal) z_bottom).
  set (mrev := z_add_all_bits (map fst subst) (z_revert_subst subst (eds_modified post))).
  set (post_rev := mk_eq_domain_state (eqs_kill_zone (eds_deps post) prz (eds_eqs post))
                     (eds_deps post) mrev).
  destruct Hpost as [Hqe [Hqd Hqm]].
  assert (Hwprz : wf_zone prz) by (apply z_add_all_bits_wf; exact z_bottom_wf).
  assert (Hwmrev0 : wf_zone (z_revert_subst subst (eds_modified post)))
    by (apply z_revert_subst_wf; exact Hqm).
  assert (Hwmrev : wf_zone mrev) by (apply z_add_all_bits_wf; exact Hwmrev0).
  assert (Hwf_pr : wf_eq_domain_state post_rev).
  { split; [exact (eqs_kill_zone_wf _ _ _ Hqe) | split; [exact Hqd | exact Hwmrev]]. }
  assert (Hpost_agree : cstate_agree_outside prz st_callee_out st_final).
  { intros b p Hnprz. symmetry. apply Hout_oth; intro Hin.
    - apply in_map_iff in Hin as [[c o] [Hb Hin]]. simpl in Hb. subst c.
      rewrite Forall_forall in Hsub. destruct (Hsub (b, o) Hin) as [Hb0 _].
      apply Hnprz. apply z_add_all_bits_in; [exact z_bottom_wf | | exact Hb0].
      apply in_or_app. left. apply in_map_iff. exists (b, o). auto.
    - apply in_map_iff in Hin as [[c o] [Hb Hin]]. simpl in Hb. subst o.
      rewrite Forall_forall in Hsub. destruct (Hsub (c, b) Hin) as [_ Hb0].
      apply Hnprz. apply z_add_all_bits_in; [exact z_bottom_wf | | exact Hb0].
      apply in_or_app. right. apply in_or_app. left. apply in_map_iff. exists (c, b). auto.
    - rewrite Forall_forall in Hw. pose proof (Hw b Hin) as Hb0.
      apply Hnprz. apply z_add_all_bits_in; [exact z_bottom_wf | | exact Hb0].
      apply in_or_app. right. apply in_or_app. right. exact Hin. }
  assert (Hg_pr : gamma_eq_domain post_rev st_final).
  { destruct Hgpost as [Hgpe Hdm_out].
    split; [exact (eqs_kill_zone_sound (eds_deps post) prz st_callee_out st_final
                     (eds_eqs post) Hqd Hwprz Hdm_out Hpost_agree Hgpe)
           | exact Hdm_final]. }
  assert (Hpre_agree : cstate_agree_outside mrev st_pre st_final).
  { intros b p Hnmrev.
    destruct (existsb (Z.eqb b) (map fst subst)) eqn:Efst.
    - exfalso. apply existsb_eqb_iff in Efst.
      apply in_map_iff in Efst as [[c o] [Hb Hin]]. simpl in Hb. subst c.
      rewrite Forall_forall in Hsub. destruct (Hsub (b, o) Hin) as [Hb0 _].
      apply Hnmrev. apply z_add_all_bits_in; [exact Hwmrev0 | | exact Hb0].
      apply in_map_iff. exists (b, o). auto.
    - destruct (existsb (Z.eqb b) (map snd subst)) eqn:Esnd.
      + apply existsb_eqb_iff in Esnd.
        apply in_map_iff in Esnd as [[c o] [Hb Hin]]. simpl in Hb. subst o.
        rewrite Forall_forall in Hsub. destruct (Hsub (c, b) Hin) as [_ Hb0].
        rewrite (Hout_sub c b p Hin), <- (Hin_sub c b p Hin).
        apply Hcallee. intro Hmod.
        apply Hnmrev. apply z_add_all_bits_mono; [exact Hwmrev0 |].
        exact (z_revert_subst_mapped subst (eds_modified post) c b p Hqm Hin Hb0 Hmod).
      + destruct (existsb (Z.eqb b) withdrawal) eqn:Ew.
        * apply existsb_eqb_iff in Ew.
          apply existsb_eqb_false in Esnd.
          symmetry. exact (Hout_w b p Ew Esnd).
        * apply existsb_eqb_false in Efst, Esnd, Ew.
          rewrite (Hout_oth b p Efst Esnd Ew), <- (Hin_oth b p Efst Esnd Ew).
          apply Hcallee. intro Hmod.
          apply Hnmrev. apply z_add_all_bits_mono; [exact Hwmrev0 |].
          exact (z_revert_subst_mono subst (eds_modified post) b p Hqm Hmod). }
  exact (eqd_finalize_call_sound mode pre post_rev st_pre st_final
           Hpre Hwf_pr Hgpre Hg_pr Hpre_agree).
Qed.

(** Mem_exec [relate]: returns empty when the state carries no equalities,
    and [BSTop] otherwise (soundly covering every base referenced by any
    equality class). *)
Definition eqd_relate (s : eq_domain_state) : base_set :=
  if eqs_is_empty (eds_eqs s) then CvalTypes.BSFin [] else CvalTypes.BSTop.

Theorem eqd_relate_wf : forall s,
  wf_bs (eqd_relate s).
Proof.
  intros s. unfold eqd_relate.
  destruct (eqs_is_empty (eds_eqs s)); [split; [exact I | constructor] | exact I].
Qed.

Theorem eqd_relate_sound : forall s c e b p,
  wf_eq_domain_state s ->
  In c (eds_eqs s) ->
  In e c ->
  gamma_zone (expr_deps (eds_deps s) e) b p ->
  bs_mem b (eqd_relate s).
Proof.
  intros s c e b p [_ [Hwdm _]] Hcs Hec Hg.
  unfold eqd_relate.
  destruct (eqs_is_empty (eds_eqs s)) eqn:E.
  - apply eqs_is_empty_iff in E. rewrite E in Hcs. contradiction.
  - exact (gamma_zone_nonneg _ b p (expr_deps_wf _ e Hwdm) Hg).
Qed.

(** ========================================================================= *)
(** Section 5: Upstream Frama-C 34.0~beta buggy models (Bugs 1-4 + GH #181)   *)
(** ========================================================================= *)

(** Helper: syntactic check for [EAddrOf _]. *)
Definition is_addr_of (e : sym_expr) : bool :=
  match e with
  | EAddrOf _ => true
  | _ => false
  end.

(** Bug 1 + Bug 2 upstream model:
    - On [KModified], skips [EAddrOf _] expressions even when their inner
      pointer/index dependencies intersect [z] (Bug 1, [equality.ml:248-252]).
    - On [KDeleted], subtracts [z] from [eds_modified s] via [z_diff]
      (Bug 2, [equality_domain.ml:261-265]). *)
Definition eqd_kill_zone_upstream (kt : kill_type) (z : zone) (s : eq_domain_state)
  : eq_domain_state :=
  let pred :=
    match kt with
    | KModified =>
        fun e => if is_addr_of e then true
                 else negb (z_intersects (expr_deps (eds_deps s) e) z)
    | KDeleted =>
        fun e => negb (z_intersects (expr_deps (eds_deps s) e) z)
    end in
  let eqs' := eqs_filter_exprs pred (eds_eqs s) in
  let mod' :=
    match kt with
    | KModified => z_join (eds_modified s) z
    | KDeleted => z_diff (eds_modified s) z
    end in
  mk_eq_domain_state eqs' (eds_deps s) mod'.

(** Bug 2 upstream model for [leave_scope] and [finalize_call]. *)
Definition eqd_leave_scope_upstream (z : zone) (s : eq_domain_state)
  : eq_domain_state :=
  eqd_kill_zone_upstream KDeleted z s.

Definition eqd_finalize_call_upstream (mode : call_init_mode)
  (pre post : eq_domain_state) : eq_domain_state :=
  match mode with
  | CallISCaller =>
      mk_eq_domain_state (eds_eqs post) (eds_deps post)
        (z_join (eds_modified pre) (eds_modified post))
  | CallISFormals | CallISEmpty =>
      eqd_concat pre post
  end.

(** Bug 3 upstream model: [transitive_closure.join.add] ([equality.ml:320-330])
    merges overlapping classes into [merged] but only drops classes of [s2]
    whose head key appeared in the incoming class [c], leaving stale
    overlapping classes behind and corrupting the partition invariant. *)
Definition eqs_add_class_upstream (c : eq_class) (s : eq_set) : eq_set :=
  let overlapping := filter (fun c' => eq_intersects c c') s in
  let merged := fold_left eq_union overlapping c in
  let kept := filter (fun c' =>
    match c' with
    | h :: _ => negb (eq_mem h c)
    | [] => false
    end) s in
  eqs_insert_disjoint merged kept.

Fixpoint eqs_union_upstream (s1 s2 : eq_set) : eq_set :=
  match s1 with
  | [] => s2
  | c :: rest => eqs_union_upstream rest (eqs_add_class_upstream c s2)
  end.

(** Bug 4 upstream model: [Equality.Set.choose] ([equality.ml:359-360])
    inspects the first binding of the combined map (which may be a
    dependency-only entry absent from [eds_eqs s]) and returns the empty
    class [[]] of cardinal 0. *)
Definition eqs_choose_upstream (s : eq_domain_state) : option eq_class :=
  match eds_deps s with
  | (e, _) :: _ =>
      match eqs_find e (eds_eqs s) with
      | Some c => Some c
      | None => Some []
      end
  | [] =>
      match eds_eqs s with
      | c :: _ => Some c
      | [] => None
      end
  end.

(** GH #181 upstream model: [Equality_domain.finalize_call]
    ([equality_domain.ml:480-515]) ignores [Eval.recursion.substitution] and
    [Eval.recursion.withdrawal], concatenating [pre] and [post] directly.
    A callee write into a caller variable through a pointer lands in
    [eds_modified post] under the renamed copy base and fails to invalidate
    caller equalities on the original base. *)
Definition eqd_finalize_recursive_call_upstream (mode : call_init_mode)
  (_subst : list (base_id * base_id)) (_withdrawal : list base_id)
  (pre post : eq_domain_state) : eq_domain_state :=
  eqd_finalize_call mode pre post.
