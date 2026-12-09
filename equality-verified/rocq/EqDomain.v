(** * EqDomain: Verified Equality abstract domain for Equality_core.

    Mirrors Frama-C 34.0~beta [Equality_domain] ([equality_domain.ml]) over
    canonical [HptmapVerified] Patricia maps with an incremental reverse
    base-to-expressions index ([eq_rev_index]) and parametric O(1)
    [fast_eq]/[intern] hooks ([eq_hc_hooks]):
    - Lattice constructors & operations: [eqd_empty], [eqd_top],
      [eqd_is_included_hc], [eqd_join_hc], [eqd_narrow_hc], [eqd_widen_hc],
      [eqd_concat_hc] (plus pure default specializations).
    - Transfer & query operations: [eqd_add_dep_hc], [eqd_kill_zone_hc],
      [eqd_assign_hc], [eqd_assume_eq_hc], [eqd_find_equivalents],
      [eqd_substitute], [eqs_choose], [eqd_enter_scope_hc],
      [eqd_leave_scope_hc], [eqd_start_call_hc], [eqd_finalize_call_hc],
      [eqd_start_recursive_call_hc], [eqd_finalize_recursive_call_hc],
      [eqd_relate].
    - Complete well-formedness preservation ([wf_eq_domain_state], including
      [wf_rev_index]) and concretization soundness ([gamma_eq_domain]) proofs
      for every verified operation under parametric [wf_hc_hooks].
    - Faithful [_upstream] models of the 5 confirmed live Frama-C 34.0~beta
      defects for formal refutation in [NegativeWitnesses.v]. *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptCombine HptPredicates.
From OffsetmapVerified Require Import IntIntervals.
From ModelVerified Require Import ModelTypes MemoryZone.
From EqualityVerified Require Import EqTypes EqPartition.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Zone monotonicity and HptmapVerified dependency map join       *)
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

(** Bucket-level join for Patricia dependency maps: keeps common keys with
    joined zones. *)
Fixpoint dep_bucket_join_raw (b1 b2 : dep_bucket) : dep_bucket :=
  match b1 with
  | [] => []
  | (e1, z1) :: r1 =>
      (fix aux (m2 : dep_bucket) : dep_bucket :=
         match m2 with
         | [] => []
         | (e2, z2) :: r2 =>
             match sym_expr_cmp e1 e2 with
             | Eq =>
                 let z := if zone_eqb z1 z2 then z1 else z_join z1 z2 in
                 (e1, z) :: dep_bucket_join_raw r1 r2
             | Lt => dep_bucket_join_raw r1 m2
             | Gt => aux r2
             end
         end) b2
  end.

Definition dep_bucket_join (b1 b2 : dep_bucket) : option dep_bucket :=
  match dep_bucket_join_raw b1 b2 with
  | [] => None
  | b => Some b
  end.

Definition dep_bucket_join_idem (b1 b2 : dep_bucket) : option dep_bucket :=
  if dep_bucket_eqb b1 b2 then Some b1 else dep_bucket_join b1 b2.

Lemma dep_bucket_join_idem_refl : forall b, dep_bucket_join_idem b b = Some b.
Proof. intro b. unfold dep_bucket_join_idem. rewrite dep_bucket_eqb_refl. reflexivity. Qed.

Lemma dep_bucket_join_raw_in : forall b1 b2 e z,
  strictly_sorted_alist b1 ->
  strictly_sorted_alist b2 ->
  (In (e, z) (dep_bucket_join_raw b1 b2) <->
   exists z1 z2, In (e, z1) b1 /\ In (e, z2) b2 /\
     z = if zone_eqb z1 z2 then z1 else z_join z1 z2).
Proof.
  induction b1 as [| [e1 z1] r1 IH1].
  - intros b2 e z _ _. simpl. split; [contradiction | intros [a [b [[] _]]]].
  - induction b2 as [| [e2 z2] r2 IH2]; intros e z Hs1 Hs2; simpl.
    + split; [contradiction | intros [a [b [_ [[] _]]]]].
    + destruct (sym_expr_cmp e1 e2) eqn:E.
      * apply sym_expr_cmp_eq in E. subst e2.
        simpl. rewrite IH1 by (exact (strictly_sorted_alist_tail e1 z1 r1 Hs1)
                               || exact (strictly_sorted_alist_tail e1 z2 r2 Hs2)).
        split.
        -- intros [Heq | [a [b [H1 [H2 Hz]]]]].
           ++ inversion Heq; subst. exists z1, z2. auto.
           ++ exists a, b. auto.
        -- intros [a [b [[H1 | H1] [[H2 | H2] Hz]]]].
           ++ inversion H1; inversion H2; subst. left. reflexivity.
           ++ inversion H1; subst.
              exfalso. pose proof (strictly_sorted_alist_hd_lt e z2 r2 e b Hs2 H2) as Hlt.
              unfold sym_expr_lt in Hlt. rewrite sym_expr_cmp_refl in Hlt. discriminate.
           ++ inversion H2; subst.
              exfalso. pose proof (strictly_sorted_alist_hd_lt e z1 r1 e a Hs1 H1) as Hlt.
              unfold sym_expr_lt in Hlt. rewrite sym_expr_cmp_refl in Hlt. discriminate.
           ++ right. exists a, b. auto.
      * rewrite IH1 by (exact (strictly_sorted_alist_tail e1 z1 r1 Hs1) || exact Hs2).
        split.
        -- intros [a [b [H1 [H2 Hz]]]]. exists a, b. auto.
        -- intros [a [b [[H1 | H1] [[H2 | H2] Hz]]]]; try (exists a, b; simpl; auto).
           ++ inversion H1; inversion H2; subst. rewrite sym_expr_cmp_refl in E. discriminate.
           ++ inversion H1; subst.
              exfalso. pose proof (strictly_sorted_alist_hd_lt e2 z2 r2 e b Hs2 H2) as Hlt.
              pose proof (sym_expr_cmp_trans e e2 e E Hlt) as Hc.
              rewrite sym_expr_cmp_refl in Hc. discriminate.
      * rewrite IH2 by (exact Hs1 || exact (strictly_sorted_alist_tail e2 z2 r2 Hs2)).
        split.
        -- intros [a [b [H1 [H2 Hz]]]]. exists a, b. auto.
        -- intros [a [b [[H1 | H1] [[H2 | H2] Hz]]]]; try (exists a, b; simpl; auto).
           ++ inversion H1; inversion H2; subst. rewrite sym_expr_cmp_refl in E. discriminate.
           ++ inversion H2; subst.
              exfalso. apply sym_expr_cmp_gt_lt_swap in E.
              pose proof (strictly_sorted_alist_hd_lt e1 z1 r1 e a Hs1 H1) as Hlt.
              pose proof (sym_expr_cmp_trans e e1 e E Hlt) as Hc.
              rewrite sym_expr_cmp_refl in Hc. discriminate.
Qed.

Lemma dep_bucket_join_raw_sorted : forall b1 b2,
  strictly_sorted_alist b1 ->
  strictly_sorted_alist b2 ->
  strictly_sorted_alist (dep_bucket_join_raw b1 b2).
Proof.
  induction b1 as [| [e1 z1] r1 IH1].
  - intros b2 _ _. exact I.
  - induction b2 as [| [e2 z2] r2 IH2]; intros Hs1 Hs2; simpl; [exact I |].
    destruct (sym_expr_cmp e1 e2) eqn:E.
    + apply sym_expr_cmp_eq in E. subst e2.
      apply strictly_sorted_alist_cons_iff. split.
      * exact (IH1 r2 (strictly_sorted_alist_tail e1 z1 r1 Hs1)
                      (strictly_sorted_alist_tail e1 z2 r2 Hs2)).
      * intros y zy Hin.
        apply (dep_bucket_join_raw_in r1 r2 y zy
                 (strictly_sorted_alist_tail e1 z1 r1 Hs1)
                 (strictly_sorted_alist_tail e1 z2 r2 Hs2)) in Hin as [a [b [H1 _]]].
        exact (strictly_sorted_alist_hd_lt e1 z1 r1 y a Hs1 H1).
    + exact (IH1 ((e2, z2) :: r2) (strictly_sorted_alist_tail e1 z1 r1 Hs1) Hs2).
    + exact (IH2 Hs1 (strictly_sorted_alist_tail e2 z2 r2 Hs2)).
Qed.

(** Join of two dependency maps via [pt_inter_hc]: skips identical subtrees in O(1). *)
Definition dep_join_hc (h : eq_hc_hooks) (dm1 dm2 : dep_map) : dep_map :=
  pt_inter_hc (hc_intern_dep h) (hc_fast_eq_dep h) (hc_val_eq_dep h)
    (fun _ b1 b2 => dep_bucket_join_idem b1 b2) dm1 dm2.

Definition dep_join (dm1 dm2 : dep_map) : dep_map :=
  dep_join_hc eq_hc_default dm1 dm2.

Lemma dep_join_hc_find : forall h dm1 dm2 k z,
  wf_hc_hooks h ->
  wf_dep_map dm1 ->
  wf_dep_map dm2 ->
  dep_find k (dep_join_hc h dm1 dm2) = Some z ->
  exists z1 z2, dep_find k dm1 = Some z1 /\ dep_find k dm2 = Some z2 /\
    (z = z_join z1 z2 \/ (z1 = z2 /\ z = z1)).
Proof.
  intros h dm1 dm2 k z (_ & _ & _ & Hintern & Hfeq & Hvfeq & _) [Hwf1 Hbk1] [Hwf2 Hbk2] Hf.
  unfold dep_find, dep_join_hc in Hf.
  destruct (pt_inter_hc_spec (hc_intern_dep h) (hc_fast_eq_dep h) (hc_val_eq_dep h)
              (fun _ b1 b2 => dep_bucket_join_idem b1 b2)
              Hintern Hfeq Hvfeq (fun _ b => dep_bucket_join_idem_refl b)
              dm1 dm2 Hwf1 Hwf2) as [_ Hfind].
  rewrite Hfind in Hf.
  destruct (pt_find (sym_expr_hash k) dm1) as [b1|] eqn:Ep1; [| discriminate].
  destruct (pt_find (sym_expr_hash k) dm2) as [b2|] eqn:Ep2; [| discriminate].
  destruct (Hbk1 _ b1 Ep1) as [_ [Hs1 _]].
  destruct (Hbk2 _ b2 Ep2) as [_ [Hs2 _]].
  unfold dep_bucket_join_idem in Hf.
  destruct (dep_bucket_eqb b1 b2) eqn:Eeq.
  - apply dep_bucket_eqb_eq in Eeq. subst b2.
    exists z, z. unfold dep_find. rewrite Ep1, Ep2. repeat split; auto.
  - unfold dep_bucket_join in Hf.
    pose proof (dep_bucket_join_raw_sorted b1 b2 Hs1 Hs2) as Hsj.
    destruct (dep_bucket_join_raw b1 b2) as [| p r] eqn:Er; [discriminate |].
    apply (alist_find_In_iff (p :: r) k z Hsj) in Hf.
    rewrite <- Er in Hf.
    apply (dep_bucket_join_raw_in b1 b2 k z Hs1 Hs2) in Hf as [z1 [z2 [H1 [H2 Hz]]]].
    exists z1, z2. unfold dep_find. rewrite Ep1, Ep2.
    repeat split;
      [apply (alist_find_In_iff b1 k z1 Hs1); exact H1
      | apply (alist_find_In_iff b2 k z2 Hs2); exact H2 |].
    destruct (zone_eqb z1 z2) eqn:Ez; [apply zone_eqb_eq in Ez; right; auto | left; exact Hz].
Qed.

Lemma dep_join_hc_find_both : forall h dm1 dm2 k z1 z2,
  wf_hc_hooks h ->
  wf_dep_map dm1 ->
  wf_dep_map dm2 ->
  dep_find k dm1 = Some z1 ->
  dep_find k dm2 = Some z2 ->
  exists z, dep_find k (dep_join_hc h dm1 dm2) = Some z /\
    (z = z_join z1 z2 \/ (z1 = z2 /\ z = z1)).
Proof.
  intros h dm1 dm2 k z1 z2 (_ & _ & _ & Hintern & Hfeq & Hvfeq & _) [Hwf1 Hbk1] [Hwf2 Hbk2] Hf1 Hf2.
  unfold dep_find in Hf1, Hf2.
  destruct (pt_find (sym_expr_hash k) dm1) as [b1|] eqn:Ep1; [| discriminate].
  destruct (pt_find (sym_expr_hash k) dm2) as [b2|] eqn:Ep2; [| discriminate].
  destruct (Hbk1 _ b1 Ep1) as [_ [Hs1 _]].
  destruct (Hbk2 _ b2 Ep2) as [_ [Hs2 _]].
  unfold dep_find, dep_join_hc.
  destruct (pt_inter_hc_spec (hc_intern_dep h) (hc_fast_eq_dep h) (hc_val_eq_dep h)
              (fun _ b1 b2 => dep_bucket_join_idem b1 b2)
              Hintern Hfeq Hvfeq (fun _ b => dep_bucket_join_idem_refl b)
              dm1 dm2 Hwf1 Hwf2) as [_ Hfind].
  rewrite Hfind, Ep1, Ep2. unfold dep_bucket_join_idem.
  destruct (dep_bucket_eqb b1 b2) eqn:Eeq.
  - apply dep_bucket_eqb_eq in Eeq. subst b2.
    rewrite Hf1 in Hf2. inversion Hf2; subst z2.
    exists z1. split; [exact Hf1 | right; auto].
  - unfold dep_bucket_join.
    pose proof (dep_bucket_join_raw_sorted b1 b2 Hs1 Hs2) as Hsj.
    apply (alist_find_In_iff b1 k z1 Hs1) in Hf1.
    apply (alist_find_In_iff b2 k z2 Hs2) in Hf2.
    set (z := if zone_eqb z1 z2 then z1 else z_join z1 z2).
    assert (Hin : In (k, z) (dep_bucket_join_raw b1 b2)).
    { apply (dep_bucket_join_raw_in b1 b2 k z Hs1 Hs2). exists z1, z2. auto. }
    destruct (dep_bucket_join_raw b1 b2) as [| p r] eqn:Er; [contradiction |].
    exists z. split.
    + apply (alist_find_In_iff (p :: r) k z Hsj). exact Hin.
    + unfold z. destruct (zone_eqb z1 z2) eqn:Ez; [apply zone_eqb_eq in Ez; right; auto | left; reflexivity].
Qed.

Theorem dep_join_hc_wf : forall h dm1 dm2,
  wf_hc_hooks h -> wf_dep_map dm1 -> wf_dep_map dm2 -> wf_dep_map (dep_join_hc h dm1 dm2).
Proof.
  intros h dm1 dm2 (_ & _ & _ & Hintern & Hfeq & Hvfeq & _) [Hwf1 Hbk1] [Hwf2 Hbk2].
  unfold dep_join_hc.
  destruct (pt_inter_hc_spec (hc_intern_dep h) (hc_fast_eq_dep h) (hc_val_eq_dep h)
              (fun _ b1 b2 => dep_bucket_join_idem b1 b2)
              Hintern Hfeq Hvfeq (fun _ b => dep_bucket_join_idem_refl b)
              dm1 dm2 Hwf1 Hwf2) as [Hwf' Hfind'].
  split; [exact Hwf' |].
  intros k b Hf. rewrite Hfind' in Hf.
  destruct (pt_find k dm1) as [b1|] eqn:Ep1; [| discriminate].
  destruct (pt_find k dm2) as [b2|] eqn:Ep2; [| discriminate].
  unfold dep_bucket_join_idem in Hf.
  destruct (dep_bucket_eqb b1 b2); [inversion Hf; subst; exact (Hbk1 k b Ep1) |].
  unfold dep_bucket_join in Hf.
  destruct (Hbk1 k b1 Ep1) as [_ [Hs1 Hall1]].
  destruct (Hbk2 k b2 Ep2) as [_ [Hs2 Hall2]].
  destruct (dep_bucket_join_raw b1 b2) as [| p r] eqn:Er; [discriminate |].
  inversion Hf; subst b.
  split; [discriminate |].
  split; [rewrite <- Er; exact (dep_bucket_join_raw_sorted b1 b2 Hs1 Hs2) |].
  intros e z Hin. rewrite <- Er in Hin.
  apply (dep_bucket_join_raw_in b1 b2 e z Hs1 Hs2) in Hin as [z1 [z2 [H1 [H2 Hz]]]].
  destruct (Hall1 e z1 H1) as [Hk Hwz1].
  destruct (Hall2 e z2 H2) as [_ Hwz2].
  split; [exact Hk |].
  subst z. destruct (zone_eqb z1 z2); [exact Hwz1 | exact (z_join_wf z1 z2 Hwz1 Hwz2)].
Qed.

Theorem dep_join_wf : forall dm1 dm2,
  wf_dep_map dm1 -> wf_dep_map dm2 -> wf_dep_map (dep_join dm1 dm2).
Proof.
  intros dm1 dm2. exact (dep_join_hc_wf eq_hc_default dm1 dm2 eq_hc_default_wf).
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

Theorem dep_join_hc_sound_l : forall h dm1 dm2 st,
  wf_hc_hooks h ->
  wf_dep_map dm1 ->
  wf_dep_map dm2 ->
  dep_map_sound dm1 st ->
  dep_map_sound (dep_join_hc h dm1 dm2) st.
Proof.
  intros h dm1 dm2 st Hh Hwf1 Hwf2 [Hsvar Hsmem].
  assert (Hmono : forall e b p,
    gamma_zone (expr_deps dm1 e) b p -> gamma_zone (expr_deps (dep_join_hc h dm1 dm2) e) b p).
  { intro e.
    assert (Href : forall k z', dep_find k (dep_join_hc h dm1 dm2) = Some z' ->
      exists z, dep_find k dm1 = Some z /\
                (is_ztop z -> is_ztop z') /\
                (forall b p, gamma_zone z b p -> gamma_zone z' b p)).
    { intros k z' Hf'. apply (dep_join_hc_find h dm1 dm2 k z' Hh Hwf1 Hwf2) in Hf'
        as [z1 [z2 [Ef1 [Ef2 [Hz' | [Heq Hz']]]]]].
      - subst z'. exists z1. split; [exact Ef1 |].
        split; [intro Ht; apply z_join_is_ztop; left; exact Ht |].
        intros b p Hg. apply z_join_sound;
          [exact (dep_find_wf _ _ _ Hwf1 Ef1) | exact (dep_find_wf _ _ _ Hwf2 Ef2) | left; exact Hg].
      - subst z2 z'. exists z1. split; [exact Ef1 | split; auto]. }
    exact (proj2 (expr_deps_mono dm1 (dep_join_hc h dm1 dm2) Hwf1 (dep_join_hc_wf h _ _ Hh Hwf1 Hwf2) Href e)). }
  split.
  - intros vid ty vol. apply Hmono. exact (Hsvar vid ty vol).
  - intros ptr ty vol b ofs Heval. apply Hmono. exact (Hsmem ptr ty vol b ofs Heval).
Qed.

Theorem dep_join_sound_l : forall dm1 dm2 st,
  wf_dep_map dm1 ->
  wf_dep_map dm2 ->
  dep_map_sound dm1 st ->
  dep_map_sound (dep_join dm1 dm2) st.
Proof.
  intros dm1 dm2 st. exact (dep_join_hc_sound_l eq_hc_default dm1 dm2 st eq_hc_default_wf).
Qed.

Theorem dep_join_hc_sound_r : forall h dm1 dm2 st,
  wf_hc_hooks h ->
  wf_dep_map dm1 ->
  wf_dep_map dm2 ->
  dep_map_sound dm2 st ->
  dep_map_sound (dep_join_hc h dm1 dm2) st.
Proof.
  intros h dm1 dm2 st Hh Hwf1 Hwf2 [Hsvar Hsmem].
  assert (Hmono : forall e b p,
    gamma_zone (expr_deps dm2 e) b p -> gamma_zone (expr_deps (dep_join_hc h dm1 dm2) e) b p).
  { intro e.
    assert (Href : forall k z', dep_find k (dep_join_hc h dm1 dm2) = Some z' ->
      exists z, dep_find k dm2 = Some z /\
                (is_ztop z -> is_ztop z') /\
                (forall b p, gamma_zone z b p -> gamma_zone z' b p)).
    { intros k z' Hf'. apply (dep_join_hc_find h dm1 dm2 k z' Hh Hwf1 Hwf2) in Hf'
        as [z1 [z2 [Ef1 [Ef2 [Hz' | [Heq Hz']]]]]].
      - subst z'. exists z2. split; [exact Ef2 |].
        split; [intro Ht; apply z_join_is_ztop; right; exact Ht |].
        intros b p Hg. apply z_join_sound;
          [exact (dep_find_wf _ _ _ Hwf1 Ef1) | exact (dep_find_wf _ _ _ Hwf2 Ef2) | right; exact Hg].
      - subst z2 z'. exists z1. split; [exact Ef2 | split; auto]. }
    exact (proj2 (expr_deps_mono dm2 (dep_join_hc h dm1 dm2) Hwf2 (dep_join_hc_wf h _ _ Hh Hwf1 Hwf2) Href e)). }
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
  intros dm1 dm2 st. exact (dep_join_hc_sound_r eq_hc_default dm1 dm2 st eq_hc_default_wf).
Qed.

(** Base-set covering lemmas for [z_join] and [expr_deps] (used by [eq_rev_index]). *)

Lemma z_get_bases_z_join_fin : forall z1 z2 bs1 bs2,
  wf_zone z1 -> wf_zone z2 ->
  z_get_bases z1 = CvalTypes.BSFin bs1 ->
  z_get_bases z2 = CvalTypes.BSFin bs2 ->
  exists bs, z_get_bases (z_join z1 z2) = CvalTypes.BSFin bs /\
             forall b, In b bs -> In b bs1 \/ In b bs2.
Proof.
  intros z1 z2 bs1 bs2 Hw1 Hw2 Hb1 Hb2.
  assert (Haux : forall a b0 x y, wf_zone a -> wf_zone b0 ->
            gamma_zone (z_join a b0) x y ->
            bs_mem x (z_get_bases a) \/ bs_mem x (z_get_bases b0)).
  { intros a b0 x y Hwa Hwb Hg.
    destruct a as [sa oa | ma]; destruct b0 as [sb ob | mb].
    - apply (proj1 (z_join_top_case (ZTop sa oa) (ZTop sb ob) x y)) in Hg.
      apply bs_union_mem in Hg; [exact Hg | exact (z_get_bases_wf _ Hwa) | exact (z_get_bases_wf _ Hwb)].
    - apply (proj1 (z_join_top_case (ZTop sa oa) (ZMap mb) x y)) in Hg.
      apply bs_union_mem in Hg; [exact Hg | exact (z_get_bases_wf _ Hwa) | exact (z_get_bases_wf _ Hwb)].
    - apply (proj1 (z_join_top_case (ZMap ma) (ZTop sb ob) x y)) in Hg.
      apply bs_union_mem in Hg; [exact Hg | exact (z_get_bases_wf _ Hwa) | exact (z_get_bases_wf _ Hwb)].
    - apply z_join_map_iff in Hg; [| exact Hwa | exact Hwb].
      destruct Hg as [Hg | Hg];
        [left; exact (z_get_bases_sound _ x y Hwa Hg) | right; exact (z_get_bases_sound _ x y Hwb Hg)]. }
  destruct (z_get_bases (z_join z1 z2)) as [| bs] eqn:Ebj.
  - exfalso.
    destruct z1 as [[| l1] o1 | m1]; destruct z2 as [[| l2] o2 | m2];
      simpl in Hb1, Hb2; try discriminate; simpl in Ebj; try discriminate.
  - exists bs. split; [reflexivity |].
    intros b Hin.
    assert (Hmem : bs_mem b (z_get_bases (z_join z1 z2))) by (rewrite Ebj; exact Hin).
    destruct (z_get_bases_inhabited (z_join z1 z2) b (z_join_wf z1 z2 Hw1 Hw2) Hmem) as [p Hp].
    pose proof (Haux z1 z2 b p Hw1 Hw2 Hp) as [H1 | H2].
    + left. rewrite Hb1 in H1. exact H1.
    + right. rewrite Hb2 in H2. exact H2.
Qed.

Lemma z_join_get_bases_fin_inv : forall z1 z2 bs,
  wf_zone z1 -> wf_zone z2 ->
  z_get_bases (z_join z1 z2) = CvalTypes.BSFin bs ->
  exists bs1 bs2,
    z_get_bases z1 = CvalTypes.BSFin bs1 /\
    z_get_bases z2 = CvalTypes.BSFin bs2 /\
    (forall b, In b bs1 -> In b bs) /\
    (forall b, In b bs2 -> In b bs).
Proof.
  intros z1 z2 bs Hw1 Hw2 Hb.
  destruct (z_get_bases z1) as [| bs1] eqn:Eb1.
  - exfalso. destruct z1 as [[| l1] o1 | m1]; simpl in Eb1; try discriminate.
    destruct z2 as [s2 o2 | m2]; simpl in Hb; discriminate.
  - destruct (z_get_bases z2) as [| bs2] eqn:Eb2.
    + exfalso. destruct z2 as [[| l2] o2 | m2]; simpl in Eb2; try discriminate.
      destruct z1 as [[| l1] o1 | m1]; simpl in Hb; discriminate.
    + exists bs1, bs2. repeat split; intros b Hin.
      * assert (Hm1 : bs_mem b (z_get_bases z1)) by (rewrite Eb1; exact Hin).
        destruct (z_get_bases_inhabited z1 b Hw1 Hm1) as [p Hp].
        pose proof (z_join_sound z1 z2 b p Hw1 Hw2 (or_introl Hp)) as Hj.
        pose proof (z_get_bases_sound _ b p (z_join_wf z1 z2 Hw1 Hw2) Hj) as Hmj.
        rewrite Hb in Hmj. exact Hmj.
      * assert (Hm2 : bs_mem b (z_get_bases z2)) by (rewrite Eb2; exact Hin).
        destruct (z_get_bases_inhabited z2 b Hw2 Hm2) as [p Hp].
        pose proof (z_join_sound z1 z2 b p Hw1 Hw2 (or_intror Hp)) as Hj.
        pose proof (z_get_bases_sound _ b p (z_join_wf z1 z2 Hw1 Hw2) Hj) as Hmj.
        rewrite Hb in Hmj. exact Hmj.
Qed.

Lemma expr_deps_dep_join_bases : forall h dm1 dm2 e,
  wf_hc_hooks h ->
  wf_dep_map dm1 ->
  wf_dep_map dm2 ->
  (forall bs1 bs2,
     z_get_bases (expr_deps dm1 e) = CvalTypes.BSFin bs1 ->
     z_get_bases (expr_deps dm2 e) = CvalTypes.BSFin bs2 ->
     exists bs', z_get_bases (expr_deps (dep_join_hc h dm1 dm2) e) = CvalTypes.BSFin bs' /\
                 forall b, In b bs' -> In b bs1 \/ In b bs2).
Proof.
  intros h dm1 dm2 e Hh Hw1 Hw2.
  cut ((forall bs1 bs2,
          z_get_bases (expr_deps dm1 e) = CvalTypes.BSFin bs1 ->
          z_get_bases (expr_deps dm2 e) = CvalTypes.BSFin bs2 ->
          exists bs', z_get_bases (expr_deps (dep_join_hc h dm1 dm2) e) = CvalTypes.BSFin bs' /\
                      forall b, In b bs' -> In b bs1 \/ In b bs2) /\
       match e with
       | ELMem p _ _ =>
           forall bs1 bs2,
             z_get_bases (expr_deps dm1 p) = CvalTypes.BSFin bs1 ->
             z_get_bases (expr_deps dm2 p) = CvalTypes.BSFin bs2 ->
             exists bs', z_get_bases (expr_deps (dep_join_hc h dm1 dm2) p) = CvalTypes.BSFin bs' /\
                         forall b, In b bs' -> In b bs1 \/ In b bs2
       | _ => True
       end).
  { intros [H _]. exact H. }
  assert (Hcell : forall k bs1 bs2,
    z_get_bases (match dep_find k dm1 with Some z => z | None => z_top end) = CvalTypes.BSFin bs1 ->
    z_get_bases (match dep_find k dm2 with Some z => z | None => z_top end) = CvalTypes.BSFin bs2 ->
    exists bs',
      z_get_bases (match dep_find k (dep_join_hc h dm1 dm2) with Some z => z | None => z_top end) = CvalTypes.BSFin bs' /\
      forall b, In b bs' -> In b bs1 \/ In b bs2).
  { intros k bs1 bs2 Hb1 Hb2.
    destruct (dep_find k dm1) as [z1|] eqn:E1; [| simpl in Hb1; discriminate].
    destruct (dep_find k dm2) as [z2|] eqn:E2; [| simpl in Hb2; discriminate].
    destruct (dep_join_hc_find_both h dm1 dm2 k z1 z2 Hh Hw1 Hw2 E1 E2) as [z [Ej [Hz | [Heq Hz]]]].
    - rewrite Ej, Hz.
      exact (z_get_bases_z_join_fin z1 z2 bs1 bs2 (dep_find_wf _ _ _ Hw1 E1) (dep_find_wf _ _ _ Hw2 E2) Hb1 Hb2).
    - rewrite Ej, Hz. exists bs1. split; [exact Hb1 | intros b H; left; exact H]. }
  induction e; simpl; split; try exact I; intros bs1 bs2 Hb1 Hb2.
  - exists []. split; [reflexivity | intros b []].
  - exists []. split; [reflexivity | intros b []].
  - exact (Hcell (ELVar vid ty vol) bs1 bs2 Hb1 Hb2).
  - assert (Hwc1 : wf_zone (match dep_find (ELMem e ty vol) dm1 with Some z => z | None => z_top end)).
    { destruct (dep_find (ELMem e ty vol) dm1) eqn:E; [exact (dep_find_wf _ _ _ Hw1 E) | exact z_top_wf]. }
    assert (Hwc2 : wf_zone (match dep_find (ELMem e ty vol) dm2 with Some z => z | None => z_top end)).
    { destruct (dep_find (ELMem e ty vol) dm2) eqn:E; [exact (dep_find_wf _ _ _ Hw2 E) | exact z_top_wf]. }
    destruct (z_join_get_bases_fin_inv _ _ bs1 Hwc1 (expr_deps_wf dm1 e Hw1) Hb1)
      as [bc1 [bp1 [Hbc1 [Hbp1 [Hsubc1 Hsubp1]]]]].
    destruct (z_join_get_bases_fin_inv _ _ bs2 Hwc2 (expr_deps_wf dm2 e Hw2) Hb2)
      as [bc2 [bp2 [Hbc2 [Hbp2 [Hsubc2 Hsubp2]]]]].
    destruct (Hcell (ELMem e ty vol) bc1 bc2 Hbc1 Hbc2) as [bc' [Hbc' Hsubc']].
    destruct (proj1 IHe bp1 bp2 Hbp1 Hbp2) as [bp' [Hbp' Hsubp']].
    assert (Hwc' : wf_zone (match dep_find (ELMem e ty vol) (dep_join_hc h dm1 dm2) with Some z => z | None => z_top end)).
    { destruct (dep_find (ELMem e ty vol) (dep_join_hc h dm1 dm2)) eqn:E;
        [exact (dep_find_wf _ _ _ (dep_join_hc_wf h _ _ Hh Hw1 Hw2) E) | exact z_top_wf]. }
    destruct (z_get_bases_z_join_fin _ _ bc' bp' Hwc' (expr_deps_wf _ e (dep_join_hc_wf h _ _ Hh Hw1 Hw2)) Hbc' Hbp')
      as [bs' [Hbs' Hsub']].
    exists bs'. split; [exact Hbs' |].
    intros b Hin. destruct (Hsub' b Hin) as [Hc | Hp].
    + destruct (Hsubc' b Hc) as [H | H]; [left; exact (Hsubc1 b H) | right; exact (Hsubc2 b H)].
    + destruct (Hsubp' b Hp) as [H | H]; [left; exact (Hsubp1 b H) | right; exact (Hsubp2 b H)].
  - exact (proj1 IHe bs1 bs2 Hb1 Hb2).
  - destruct e; try (exists []; split; [reflexivity | intros b []]).
    exact (proj2 IHe bs1 bs2 Hb1 Hb2).
  - exact (proj1 IHe bs1 bs2 Hb1 Hb2).
  - destruct (z_join_get_bases_fin_inv _ _ bs1 (expr_deps_wf dm1 e1 Hw1) (expr_deps_wf dm1 e2 Hw1) Hb1)
      as [ba1 [bb1 [Hba1 [Hbb1 [Hsuba1 Hsubb1]]]]].
    destruct (z_join_get_bases_fin_inv _ _ bs2 (expr_deps_wf dm2 e1 Hw2) (expr_deps_wf dm2 e2 Hw2) Hb2)
      as [ba2 [bb2 [Hba2 [Hbb2 [Hsuba2 Hsubb2]]]]].
    destruct (proj1 IHe1 ba1 ba2 Hba1 Hba2) as [ba' [Hba' Hsuba']].
    destruct (proj1 IHe2 bb1 bb2 Hbb1 Hbb2) as [bb' [Hbb' Hsubb']].
    destruct (z_get_bases_z_join_fin _ _ ba' bb'
                (expr_deps_wf _ e1 (dep_join_hc_wf h _ _ Hh Hw1 Hw2))
                (expr_deps_wf _ e2 (dep_join_hc_wf h _ _ Hh Hw1 Hw2)) Hba' Hbb') as [bs' [Hbs' Hsub']].
    exists bs'. split; [exact Hbs' |].
    intros b Hin. destruct (Hsub' b Hin) as [Ha | Hb].
    + destruct (Hsuba' b Ha) as [H | H]; [left; exact (Hsuba1 b H) | right; exact (Hsuba2 b H)].
    + destruct (Hsubb' b Hb) as [H | H]; [left; exact (Hsubb1 b H) | right; exact (Hsubb2 b H)].
  - exact (proj1 IHe bs1 bs2 Hb1 Hb2).
Qed.

Lemma expr_deps_shrink_bases : forall dm dm' e,
  wf_dep_map dm ->
  wf_dep_map dm' ->
  (forall k z, dep_find k dm = Some z ->
     exists z', dep_find k dm' = Some z' /\
       forall b p, gamma_zone z' b p -> gamma_zone z b p) ->
  forall bs,
    z_get_bases (expr_deps dm e) = CvalTypes.BSFin bs ->
    exists bs', z_get_bases (expr_deps dm' e) = CvalTypes.BSFin bs' /\
                forall b, In b bs' -> In b bs.
Proof.
  intros dm dm' e Hw Hw' Hsh.
  cut ((forall bs,
          z_get_bases (expr_deps dm e) = CvalTypes.BSFin bs ->
          exists bs', z_get_bases (expr_deps dm' e) = CvalTypes.BSFin bs' /\
                      forall b, In b bs' -> In b bs) /\
       match e with
       | ELMem p _ _ =>
           forall bs,
             z_get_bases (expr_deps dm p) = CvalTypes.BSFin bs ->
             exists bs', z_get_bases (expr_deps dm' p) = CvalTypes.BSFin bs' /\
                         forall b, In b bs' -> In b bs
       | _ => True
       end).
  { intros [H _]. exact H. }
  assert (Hcell : forall k bs,
    z_get_bases (match dep_find k dm with Some z => z | None => z_top end) = CvalTypes.BSFin bs ->
    exists bs',
      z_get_bases (match dep_find k dm' with Some z => z | None => z_top end) = CvalTypes.BSFin bs' /\
      forall b, In b bs' -> In b bs).
  { intros k bs Hb.
    destruct (dep_find k dm) as [z|] eqn:Ef; [| simpl in Hb; discriminate].
    destruct (Hsh k z Ef) as [z' [Ef' Hgam]]. rewrite Ef'.
    pose proof (dep_find_wf _ _ _ Hw Ef) as Hwz.
    pose proof (dep_find_wf _ _ _ Hw' Ef') as Hwz'.
    destruct (z_get_bases z') as [| bs'] eqn:Eb'.
    - exfalso.
      assert (Hinf : forall b, 0 <= b -> In b bs).
      { intros b Hb0.
        assert (Hm' : bs_mem b (z_get_bases z')) by (rewrite Eb'; exact Hb0).
        destruct (z_get_bases_inhabited z' b Hwz' Hm') as [p Hp].
        pose proof (z_get_bases_sound z b p Hwz (Hgam b p Hp)) as Hm.
        rewrite Hb in Hm. exact Hm. }
      assert (Hmax : forall l : list Z, exists M, forall x, In x l -> x <= M).
      { intro l. induction l as [| x r [M HM]]; [exists 0; intros y [] | exists (Z.max x M); intros y [Heq | Hin]; [subst; lia | specialize (HM y Hin); lia]]. }
      destruct (Hmax bs) as [M HM].
      pose proof (Hinf (Z.max 0 (M + 1)) (Z.le_max_l 0 (M + 1))) as HinM.
      specialize (HM _ HinM). lia.
    - exists bs'. split; [reflexivity |].
      intros b Hin.
      assert (Hm' : bs_mem b (z_get_bases z')) by (rewrite Eb'; exact Hin).
      destruct (z_get_bases_inhabited z' b Hwz' Hm') as [p Hp].
      pose proof (z_get_bases_sound z b p Hwz (Hgam b p Hp)) as Hm.
      rewrite Hb in Hm. exact Hm. }
  induction e; simpl; split; try exact I; intros bs Hb.
  - exists []. split; [reflexivity | intros b []].
  - exists []. split; [reflexivity | intros b []].
  - exact (Hcell (ELVar vid ty vol) bs Hb).
  - assert (Hwc : wf_zone (match dep_find (ELMem e ty vol) dm with Some z => z | None => z_top end)).
    { destruct (dep_find (ELMem e ty vol) dm) eqn:E; [exact (dep_find_wf _ _ _ Hw E) | exact z_top_wf]. }
    destruct (z_join_get_bases_fin_inv _ _ bs Hwc (expr_deps_wf dm e Hw) Hb)
      as [bc [bp [Hbc [Hbp [Hsubc Hsubp]]]]].
    destruct (Hcell (ELMem e ty vol) bc Hbc) as [bc' [Hbc' Hsubc']].
    destruct (proj1 IHe bp Hbp) as [bp' [Hbp' Hsubp']].
    assert (Hwc' : wf_zone (match dep_find (ELMem e ty vol) dm' with Some z => z | None => z_top end)).
    { destruct (dep_find (ELMem e ty vol) dm') eqn:E; [exact (dep_find_wf _ _ _ Hw' E) | exact z_top_wf]. }
    destruct (z_get_bases_z_join_fin _ _ bc' bp' Hwc' (expr_deps_wf dm' e Hw') Hbc' Hbp') as [bs' [Hbs' Hsub']].
    exists bs'. split; [exact Hbs' |].
    intros b Hin. destruct (Hsub' b Hin) as [H | H]; [exact (Hsubc b (Hsubc' b H)) | exact (Hsubp b (Hsubp' b H))].
  - exact (proj1 IHe bs Hb).
  - destruct e; try (exists []; split; [reflexivity | intros b []]).
    exact (proj2 IHe bs Hb).
  - exact (proj1 IHe bs Hb).
  - destruct (z_join_get_bases_fin_inv _ _ bs (expr_deps_wf dm e1 Hw) (expr_deps_wf dm e2 Hw) Hb)
      as [ba [bb [Hba [Hbb [Hsuba Hsubb]]]]].
    destruct (proj1 IHe1 ba Hba) as [ba' [Hba' Hsuba']].
    destruct (proj1 IHe2 bb Hbb) as [bb' [Hbb' Hsubb']].
    destruct (z_get_bases_z_join_fin _ _ ba' bb' (expr_deps_wf dm' e1 Hw') (expr_deps_wf dm' e2 Hw') Hba' Hbb')
      as [bs' [Hbs' Hsub']].
    exists bs'. split; [exact Hbs' |].
    intros b Hin. destruct (Hsub' b Hin) as [H | H]; [exact (Hsuba b (Hsuba' b H)) | exact (Hsubb b (Hsubb' b H))].
  - exact (proj1 IHe bs Hb).
Qed.

(** ========================================================================= *)
(** Section 1b: Reverse base-to-expressions index ([eq_rev_index])            *)
(** ========================================================================= *)

Definition rev_empty : eq_rev_index :=
  mk_eq_rev_index pt_empty [].

Definition rev_add_base_hc (h : eq_hc_hooks) (e : sym_expr) (b : base_id)
  (m : rev_map) : rev_map :=
  pt_replace_hc (hc_intern_rev h)
    (fun ol => Some (match ol with None => [e] | Some l => eq_add e l end))
    b m.

Definition rev_add_expr_hc (h : eq_hc_hooks) (dm : dep_map) (e : sym_expr)
  (rev : eq_rev_index) : eq_rev_index :=
  match z_get_bases (expr_deps dm e) with
  | CvalTypes.BSTop =>
      mk_eq_rev_index (eri_by_base rev) (eq_add e (eri_top rev))
  | CvalTypes.BSFin bs =>
      mk_eq_rev_index
        (fold_left (fun acc b => rev_add_base_hc h e b acc) bs (eri_by_base rev))
        (eri_top rev)
  end.

Definition rev_remove_base_hc (h : eq_hc_hooks) (e : sym_expr) (b : base_id)
  (m : rev_map) : rev_map :=
  pt_replace_hc (hc_intern_rev h)
    (fun ol =>
       match ol with
       | None => None
       | Some l =>
           match eq_remove_raw e l with
           | [] => None
           | l' => Some l'
           end
       end)
    b m.

Definition rev_remove_expr_hc (h : eq_hc_hooks) (dm : dep_map) (e : sym_expr)
  (rev : eq_rev_index) : eq_rev_index :=
  let top' := match eri_top rev with [] => [] | t => eq_remove_raw e t end in
  let by_base' :=
    match z_get_bases (expr_deps dm e) with
    | CvalTypes.BSTop => eri_by_base rev
    | CvalTypes.BSFin bs =>
        fold_left (fun acc b => rev_remove_base_hc h e b acc) bs (eri_by_base rev)
    end in
  mk_eq_rev_index by_base' top'.

Definition rev_build_hc (h : eq_hc_hooks) (eqs : eq_set) (dm : dep_map) : eq_rev_index :=
  pt_fold
    (fun _ b acc => fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b acc)
    eqs rev_empty.

Definition rev_bucket_union_idem (l1 l2 : list sym_expr) : list sym_expr :=
  if eq_equal l1 l2 then l1 else eq_union l1 l2.

Lemma rev_bucket_union_idem_refl : forall l, rev_bucket_union_idem l l = l.
Proof. intro l. unfold rev_bucket_union_idem. rewrite (proj2 (eq_equal_eq l l) eq_refl). reflexivity. Qed.

Definition rev_filter_live (eqs : eq_set) (l : list sym_expr) : option (list sym_expr) :=
  match filter (fun e => eqs_contains e eqs) l with
  | [] => None
  | l' => Some l'
  end.

Definition rev_join_hc (h : eq_hc_hooks) (eqs' : eq_set) (r1 r2 : eq_rev_index) : eq_rev_index :=
  if eqs_is_empty eqs' then rev_empty
  else
    let top' :=
      eq_union
        (filter (fun e => eqs_contains e eqs') (eri_top r1))
        (filter (fun e => eqs_contains e eqs') (eri_top r2)) in
    let shared :=
      pt_inter_hc (hc_intern_rev h) (hc_fast_eq_rev h) (hc_val_eq_rev h)
        (fun _ l1 l2 =>
           if eq_equal l1 l2 then Some l1
           else rev_filter_live eqs' (eq_union l1 l2))
        (eri_by_base r1) (eri_by_base r2) in
    let only_l :=
      pt_filter_map_hc (hc_intern_rev h) (fun _ l => rev_filter_live eqs' l)
        (pt_diff_hc (hc_intern_rev h) (hc_fast_eq_rev h) (eri_by_base r1) (eri_by_base r2)) in
    let only_r :=
      pt_filter_map_hc (hc_intern_rev h) (fun _ l => rev_filter_live eqs' l)
        (pt_diff_hc (hc_intern_rev h) (hc_fast_eq_rev h) (eri_by_base r2) (eri_by_base r1)) in
    let diff_u :=
      pt_join_hc (hc_intern_rev h) (hc_fast_eq_rev h) (hc_val_eq_rev h)
        (fun _ l1 l2 => rev_bucket_union_idem l1 l2) only_l only_r in
    let by_base' :=
      pt_join_hc (hc_intern_rev h) (hc_fast_eq_rev h) (hc_val_eq_rev h)
        (fun _ l1 l2 => rev_bucket_union_idem l1 l2) shared diff_u in
    mk_eq_rev_index by_base' top'.

Definition rev_union_hc (h : eq_hc_hooks) (r1 r2 : eq_rev_index) : eq_rev_index :=
  mk_eq_rev_index
    (pt_join_hc (hc_intern_rev h) (hc_fast_eq_rev h) (hc_val_eq_rev h)
       (fun _ l1 l2 => rev_bucket_union_idem l1 l2) (eri_by_base r1) (eri_by_base r2))
    (eq_union (eri_top r1) (eri_top r2)).

Definition rev_add_from_eqs_hc (h : eq_hc_hooks) (dm : dep_map) (diff_eqs : eq_set)
  (rev : eq_rev_index) : eq_rev_index :=
  pt_fold
    (fun _ b acc => fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b acc)
    diff_eqs rev.

Definition wf_rev_struct (rev : eq_rev_index) : Prop :=
  wf_ptree (eri_by_base rev) /\
  strictly_sorted_exprs (eri_top rev) /\
  (forall b l, pt_find b (eri_by_base rev) = Some l -> strictly_sorted_exprs l /\ l <> []).

Lemma rev_empty_wf : forall dm, wf_rev_index eqs_empty dm rev_empty.
Proof.
  intro dm. split; [exact wf_pt_empty |].
  split; [exact I |].
  split; [intros b l Hf; simpl in Hf; rewrite pt_find_empty in Hf; discriminate |].
  intros e c Hf. unfold eqs_find, eqs_empty in Hf. rewrite pt_find_empty in Hf. discriminate.
Qed.

Lemma rev_add_base_hc_spec : forall h e b m,
  wf_hc_hooks h ->
  wf_ptree m ->
  (forall k l, pt_find k m = Some l -> strictly_sorted_exprs l /\ l <> []) ->
  wf_ptree (rev_add_base_hc h e b m) /\
  (forall k l, pt_find k (rev_add_base_hc h e b m) = Some l -> strictly_sorted_exprs l /\ l <> []) /\
  (forall k l, pt_find k m = Some l -> exists l', pt_find k (rev_add_base_hc h e b m) = Some l' /\ forall x, In x l -> In x l') /\
  (exists l', pt_find b (rev_add_base_hc h e b m) = Some l' /\ In e l').
Proof.
  intros h e b m (_ & _ & _ & _ & _ & _ & Hintern & _) Hwf Hall.
  unfold rev_add_base_hc.
  split; [apply wf_pt_replace_hc; assumption |].
  split.
  - intros k l Hf. rewrite pt_find_replace_hc in Hf by assumption.
    destruct (Z.eqb k b) eqn:Ek; [| exact (Hall k l Hf)].
    inversion Hf; subst l.
    destruct (pt_find b m) as [l0|] eqn:Ep.
    + destruct (Hall b l0 Ep) as [Hsl0 Hnel0].
      split; [exact (eq_add_sorted e l0 Hsl0) |].
      intro Hnil. pose proof (eq_add_length e l0) as Hlen.
      rewrite Hnil in Hlen. destruct l0; [contradiction | simpl in Hlen; lia].
    + split; [exact I | discriminate].
  - split.
    + intros k l Hf. rewrite pt_find_replace_hc by assumption.
      destruct (Z.eqb k b) eqn:Ek; [| exists l; split; [exact Hf | intros x H; exact H]].
      apply Z.eqb_eq in Ek. subst k. rewrite Hf.
      exists (eq_add e l). split; [reflexivity |].
      intros x Hx. apply (eq_add_in e l x (proj1 (Hall b l Hf))). right. exact Hx.
    + rewrite pt_find_replace_hc by assumption. rewrite Z.eqb_refl.
      destruct (pt_find b m) as [l0|] eqn:Ep.
      * exists (eq_add e l0). split; [reflexivity |].
        apply (eq_add_in e l0 e (proj1 (Hall b l0 Ep))). left. reflexivity.
      * exists [e]. split; [reflexivity | left; reflexivity].
Qed.

Lemma rev_add_bases_fold_spec : forall h e bs m,
  wf_hc_hooks h ->
  wf_ptree m ->
  (forall k l, pt_find k m = Some l -> strictly_sorted_exprs l /\ l <> []) ->
  wf_ptree (fold_left (fun acc b => rev_add_base_hc h e b acc) bs m) /\
  (forall k l, pt_find k (fold_left (fun acc b => rev_add_base_hc h e b acc) bs m) = Some l ->
     strictly_sorted_exprs l /\ l <> []) /\
  (forall k l, pt_find k m = Some l ->
     exists l', pt_find k (fold_left (fun acc b => rev_add_base_hc h e b acc) bs m) = Some l' /\
                forall x, In x l -> In x l') /\
  (forall b, In b bs ->
     exists l', pt_find b (fold_left (fun acc b0 => rev_add_base_hc h e b0 acc) bs m) = Some l' /\
                In e l').
Proof.
  intros h e bs. induction bs as [| b0 r IH]; intros m Hh Hwf Hall; simpl.
  - split; [exact Hwf | split; [exact Hall | split; [intros k l Hf; exists l; auto | intros b []]]].
  - destruct (rev_add_base_hc_spec h e b0 m Hh Hwf Hall) as [Hwf1 [Hall1 [Hmono1 [l0 [Hl0 He0]]]]].
    destruct (IH (rev_add_base_hc h e b0 m) Hh Hwf1 Hall1) as [Hwf2 [Hall2 [Hmono2 Hin2]]].
    split; [exact Hwf2 | split; [exact Hall2 | split]].
    + intros k l Hf. destruct (Hmono1 k l Hf) as [l1 [Hf1 Hsub1]].
      destruct (Hmono2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
      exists l2. split; [exact Hf2 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
    + intros b [Heq | Hr]; [| exact (Hin2 b Hr)].
      subst b0. destruct (Hmono2 b l0 Hl0) as [l2 [Hf2 Hsub2]].
      exists l2. split; [exact Hf2 | exact (Hsub2 e He0)].
Qed.

Lemma rev_add_expr_hc_spec : forall h dm e rev,
  wf_hc_hooks h ->
  wf_rev_struct rev ->
  wf_rev_struct (rev_add_expr_hc h dm e rev) /\
  (forall x, In x (eri_top rev) -> In x (eri_top (rev_add_expr_hc h dm e rev))) /\
  (forall b l, pt_find b (eri_by_base rev) = Some l ->
     exists l', pt_find b (eri_by_base (rev_add_expr_hc h dm e rev)) = Some l' /\
                forall x, In x l -> In x l') /\
  (In e (eri_top (rev_add_expr_hc h dm e rev)) \/
   match z_get_bases (expr_deps dm e) with
   | CvalTypes.BSTop => False
   | CvalTypes.BSFin bs =>
       forall b, In b bs ->
         exists l, pt_find b (eri_by_base (rev_add_expr_hc h dm e rev)) = Some l /\ In e l
   end).
Proof.
  intros h dm e rev Hh [Hwf [Hstop Hall]]. unfold rev_add_expr_hc.
  destruct (z_get_bases (expr_deps dm e)) as [| bs] eqn:Ebs; simpl.
  - split; [split; [exact Hwf | split; [exact (eq_add_sorted e (eri_top rev) Hstop) | exact Hall]] |].
    split; [intros x Hx; apply (eq_add_in e _ x Hstop); right; exact Hx |].
    split; [intros b l Hf; exists l; auto |].
    left. apply (eq_add_in e _ e Hstop). left. reflexivity.
  - destruct (rev_add_bases_fold_spec h e bs (eri_by_base rev) Hh Hwf Hall)
      as [Hwf' [Hall' [Hmono' Hin']]].
    split; [split; [exact Hwf' | split; [exact Hstop | exact Hall']] |].
    split; [intros x Hx; exact Hx |].
    split; [exact Hmono' | right; exact Hin'].
Qed.

Lemma rev_remove_base_hc_spec : forall h e b m,
  wf_hc_hooks h ->
  wf_ptree m ->
  (forall k l, pt_find k m = Some l -> strictly_sorted_exprs l /\ l <> []) ->
  wf_ptree (rev_remove_base_hc h e b m) /\
  (forall k l, pt_find k (rev_remove_base_hc h e b m) = Some l -> strictly_sorted_exprs l /\ l <> []) /\
  (forall k l x, x <> e -> pt_find k m = Some l -> In x l ->
     exists l', pt_find k (rev_remove_base_hc h e b m) = Some l' /\ In x l').
Proof.
  intros h e b m (_ & _ & _ & _ & _ & _ & Hintern & _) Hwf Hall.
  unfold rev_remove_base_hc.
  split; [apply wf_pt_replace_hc; assumption |].
  split.
  - intros k l Hf. rewrite pt_find_replace_hc in Hf by assumption.
    destruct (Z.eqb k b) eqn:Ek; [| exact (Hall k l Hf)].
    apply Z.eqb_eq in Ek. subst k.
    destruct (pt_find b m) as [l0|] eqn:Ep; [| discriminate].
    destruct (Hall b l0 Ep) as [Hsl0 _].
    destruct (eq_remove_raw e l0) as [| y r] eqn:Er; [discriminate |].
    inversion Hf; subst l.
    split; [rewrite <- Er; exact (eq_remove_raw_sorted e l0 Hsl0) | discriminate].
  - intros k l x Hne Hf Hxl. rewrite pt_find_replace_hc by assumption.
    destruct (Z.eqb k b) eqn:Ek; [| exists l; split; assumption].
    apply Z.eqb_eq in Ek. subst k. rewrite Hf.
    destruct (Hall b l Hf) as [Hsl _].
    assert (Hin' : In x (eq_remove_raw e l)) by (apply (eq_remove_raw_in e l x Hsl); split; assumption).
    destruct (eq_remove_raw e l) as [| y r] eqn:Er; [contradiction |].
    exists (y :: r). split; [reflexivity | exact Hin'].
Qed.

Lemma rev_remove_expr_hc_spec : forall h dm e rev,
  wf_hc_hooks h ->
  wf_rev_struct rev ->
  wf_rev_struct (rev_remove_expr_hc h dm e rev) /\
  (forall x, x <> e -> In x (eri_top rev) -> In x (eri_top (rev_remove_expr_hc h dm e rev))) /\
  (forall b l x, x <> e -> pt_find b (eri_by_base rev) = Some l -> In x l ->
     exists l', pt_find b (eri_by_base (rev_remove_expr_hc h dm e rev)) = Some l' /\ In x l').
Proof.
  intros h dm e rev Hh [Hwf [Hstop Hall]]. unfold rev_remove_expr_hc.
  assert (Htop : strictly_sorted_exprs (match eri_top rev with [] => [] | t => eq_remove_raw e t end) /\
                 forall x, x <> e -> In x (eri_top rev) ->
                   In x (match eri_top rev with [] => [] | t => eq_remove_raw e t end)).
  { destruct (eri_top rev) as [| y r] eqn:Et; [split; [exact I | intros x _ []] |].
    split; [exact (eq_remove_raw_sorted e (y :: r) Hstop) |].
    intros x Hne Hin. apply (eq_remove_raw_in e (y :: r) x Hstop). split; assumption. }
  destruct Htop as [Htop_s Htop_in].
  destruct (z_get_bases (expr_deps dm e)) as [| bs]; simpl.
  - split; [split; [exact Hwf | split; [exact Htop_s | exact Hall]] |].
    split; [exact Htop_in | intros b l x _ Hf Hx; exists l; split; assumption].
  - assert (Hfold : forall bs0 m,
      wf_ptree m ->
      (forall k l, pt_find k m = Some l -> strictly_sorted_exprs l /\ l <> []) ->
      wf_ptree (fold_left (fun acc b => rev_remove_base_hc h e b acc) bs0 m) /\
      (forall k l, pt_find k (fold_left (fun acc b => rev_remove_base_hc h e b acc) bs0 m) = Some l ->
         strictly_sorted_exprs l /\ l <> []) /\
      (forall k l x, x <> e -> pt_find k m = Some l -> In x l ->
         exists l', pt_find k (fold_left (fun acc b => rev_remove_base_hc h e b acc) bs0 m) = Some l' /\
                    In x l')).
    { induction bs0 as [| b0 r IH]; intros m Hwfm Hallm; simpl.
      - split; [exact Hwfm | split; [exact Hallm | intros k l x _ Hf Hx; exists l; split; assumption]].
      - destruct (rev_remove_base_hc_spec h e b0 m Hh Hwfm Hallm) as [Hwf1 [Hall1 Hpres1]].
        destruct (IH _ Hwf1 Hall1) as [Hwf2 [Hall2 Hpres2]].
        split; [exact Hwf2 | split; [exact Hall2 |]].
        intros k l x Hne Hf Hx. destruct (Hpres1 k l x Hne Hf Hx) as [l1 [Hf1 Hx1]].
        exact (Hpres2 k l1 x Hne Hf1 Hx1). }
    destruct (Hfold bs (eri_by_base rev) Hwf Hall) as [Hwf' [Hall' Hpres']].
    split; [split; [exact Hwf' | split; [exact Htop_s | exact Hall']] | split; [exact Htop_in | exact Hpres']].
Qed.

Lemma rev_build_hc_wf : forall h eqs dm,
  wf_hc_hooks h -> wf_eq_set eqs -> wf_rev_index eqs dm (rev_build_hc h eqs dm).
Proof.
  intros h eqs dm Hh [Hpt [Hbk _]]. unfold rev_build_hc. rewrite pt_fold_to_list.
  assert (Hbucket : forall (b : eq_bucket) rev,
    wf_rev_struct rev ->
    wf_rev_struct (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b rev) /\
    (forall x, In x (eri_top rev) ->
       In x (eri_top (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b rev))) /\
    (forall k l, pt_find k (eri_by_base rev) = Some l ->
       exists l', pt_find k (eri_by_base (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b rev)) = Some l' /\
                  forall x, In x l -> In x l') /\
    (forall e c, In (e, c) b ->
       In e (eri_top (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b rev)) \/
       match z_get_bases (expr_deps dm e) with
       | CvalTypes.BSTop => False
       | CvalTypes.BSFin bs =>
           forall k, In k bs ->
             exists l, pt_find k (eri_by_base (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b rev)) = Some l /\
                       In e l
       end)).
  { induction b as [| [e0 c0] r IH]; intros rev Hwfr; simpl.
    - split; [exact Hwfr | split; [intros x H; exact H | split; [intros k l H; exists l; auto | intros e c []]]].
    - destruct (rev_add_expr_hc_spec h dm e0 rev Hh Hwfr) as [Hwf1 [Htop1 [Hbase1 Hcov1]]].
      destruct (IH _ Hwf1) as [Hwf2 [Htop2 [Hbase2 Hcov2]]].
      split; [exact Hwf2 | split; [| split]].
      + intros x Hx. exact (Htop2 x (Htop1 x Hx)).
      + intros k l Hf. destruct (Hbase1 k l Hf) as [l1 [Hf1 Hsub1]].
        destruct (Hbase2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
        exists l2. split; [exact Hf2 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
      + intros e c [Heq | Hr]; [| exact (Hcov2 e c Hr)].
        inversion Heq; subst e0 c0.
        destruct Hcov1 as [Ht | Hb]; [left; exact (Htop2 e Ht) |].
        right. destruct (z_get_bases (expr_deps dm e)) as [| bs]; [contradiction |].
        intros k Hk. destruct (Hb k Hk) as [l1 [Hf1 He1]].
        destruct (Hbase2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
        exists l2. split; [exact Hf2 | exact (Hsub2 e He1)]. }
  assert (Hlist : forall (l : list (Z * eq_bucket)) rev,
    wf_rev_struct rev ->
    wf_rev_struct (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l rev) /\
    (forall x, In x (eri_top rev) ->
       In x (eri_top (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l rev))) /\
    (forall k l0, pt_find k (eri_by_base rev) = Some l0 ->
       exists l', pt_find k (eri_by_base (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l rev)) = Some l' /\
                  forall x, In x l0 -> In x l') /\
    (forall hk b e c, In (hk, b) l -> In (e, c) b ->
       In e (eri_top (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l rev)) \/
       match z_get_bases (expr_deps dm e) with
       | CvalTypes.BSTop => False
       | CvalTypes.BSFin bs =>
           forall k, In k bs ->
             exists l0, pt_find k (eri_by_base (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l rev)) = Some l0 /\
                        In e l0
       end)).
  { induction l as [| [hk0 b0] r IH]; intros rev Hwfr; simpl.
    - split; [exact Hwfr | split; [intros x H; exact H | split; [intros k l0 H; exists l0; auto | intros hk b e c []]]].
    - destruct (Hbucket b0 rev Hwfr) as [Hwf1 [Htop1 [Hbase1 Hcov1]]].
      destruct (IH _ Hwf1) as [Hwf2 [Htop2 [Hbase2 Hcov2]]].
      split; [exact Hwf2 | split; [| split]].
      + intros x Hx. exact (Htop2 x (Htop1 x Hx)).
      + intros k l0 Hf. destruct (Hbase1 k l0 Hf) as [l1 [Hf1 Hsub1]].
        destruct (Hbase2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
        exists l2. split; [exact Hf2 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
      + intros hk b e c [Heq | Hr] Hec; [| exact (Hcov2 hk b e c Hr Hec)].
        inversion Heq; subst hk0 b0.
        destruct (Hcov1 e c Hec) as [Ht | Hb]; [left; exact (Htop2 e Ht) |].
        right. destruct (z_get_bases (expr_deps dm e)) as [| bs]; [contradiction |].
        intros k Hk. destruct (Hb k Hk) as [l1 [Hf1 He1]].
        destruct (Hbase2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
        exists l2. split; [exact Hf2 | exact (Hsub2 e He1)]. }
  assert (Hwf0 : wf_rev_struct rev_empty).
  { split; [exact wf_pt_empty | split; [exact I | intros b l Hf; simpl in Hf; rewrite pt_find_empty in Hf; discriminate]]. }
  destruct (Hlist (pt_to_list eqs) rev_empty Hwf0) as [[Hwf' [Htop' Hall']] [_ [_ Hcov']]].
  split; [exact Hwf' | split; [exact Htop' | split; [exact Hall' |]]].
  intros e c Hf. unfold eqs_find in Hf.
  destruct (pt_find (sym_expr_hash e) eqs) as [b|] eqn:Ep; [| discriminate].
  destruct (Hbk _ b Ep) as [_ [Hsb _]].
  apply (alist_find_In_iff b e c Hsb) in Hf.
  apply (pt_to_list_In_iff eqs Hpt) in Ep.
  exact (Hcov' (sym_expr_hash e) b e c Ep Hf).
Qed.

Lemma rev_join_hc_wf : forall h eqs1 eqs2 dm1 dm2 rev1 rev2,
  wf_hc_hooks h ->
  wf_eq_set eqs1 ->
  wf_eq_set eqs2 ->
  wf_dep_map dm1 ->
  wf_dep_map dm2 ->
  wf_rev_index eqs1 dm1 rev1 ->
  wf_rev_index eqs2 dm2 rev2 ->
  wf_rev_index (eqs_inter_hc h eqs1 eqs2) (dep_join_hc h dm1 dm2)
    (rev_join_hc h (eqs_inter_hc h eqs1 eqs2) rev1 rev2).
Proof.
  intros h eqs1 eqs2 dm1 dm2 rev1 rev2 Hh Hwe1 Hwe2 Hwd1 Hwd2
    [Hpt1 [Htop1 [Hall1 Hcov1]]] [Hpt2 [Htop2 [Hall2 Hcov2]]].
  set (eqs' := eqs_inter_hc h eqs1 eqs2).
  set (dm' := dep_join_hc h dm1 dm2).
  pose proof (eqs_inter_hc_wf h eqs1 eqs2 Hh Hwe1 Hwe2) as Hwe'.
  unfold rev_join_hc.
  destruct (eqs_is_empty eqs') eqn:Eemp.
  - apply eqs_is_empty_iff in Eemp. rewrite Eemp. exact (rev_empty_wf dm').
  - pose proof Hh as (_ & _ & _ & _ & _ & _ & Hintern & Hfeq & Hvfeq & _).
    set (dec_shared := fun (_ : Z) (l1 l2 : list sym_expr) =>
           if eq_equal l1 l2 then Some l1 else rev_filter_live eqs' (eq_union l1 l2)).
    assert (Hdec_idem : forall k l, dec_shared k l l = Some l).
    { intros k l. unfold dec_shared. rewrite (proj2 (eq_equal_eq l l) eq_refl). reflexivity. }
    set (sh := pt_inter_hc (hc_intern_rev h) (hc_fast_eq_rev h) (hc_val_eq_rev h)
                 dec_shared (eri_by_base rev1) (eri_by_base rev2)).
    set (dl := pt_diff_hc (hc_intern_rev h) (hc_fast_eq_rev h) (eri_by_base rev1) (eri_by_base rev2)).
    set (dr := pt_diff_hc (hc_intern_rev h) (hc_fast_eq_rev h) (eri_by_base rev2) (eri_by_base rev1)).
    set (ol := pt_filter_map_hc (hc_intern_rev h) (fun _ l => rev_filter_live eqs' l) dl).
    set (or_t := pt_filter_map_hc (hc_intern_rev h) (fun _ l => rev_filter_live eqs' l) dr).
    set (du := pt_join_hc (hc_intern_rev h) (hc_fast_eq_rev h) (hc_val_eq_rev h)
                 (fun _ l1 l2 => rev_bucket_union_idem l1 l2) ol or_t).
    destruct (pt_inter_hc_spec (hc_intern_rev h) (hc_fast_eq_rev h) (hc_val_eq_rev h)
                dec_shared Hintern Hfeq Hvfeq Hdec_idem (eri_by_base rev1) (eri_by_base rev2) Hpt1 Hpt2)
      as [Hwf_sh Hfind_sh]. fold sh in Hwf_sh, Hfind_sh.
    destruct (pt_diff_hc_spec (hc_intern_rev h) (hc_fast_eq_rev h) Hintern Hfeq
                (eri_by_base rev1) (eri_by_base rev2) Hpt1 Hpt2) as [Hwf_dl Hfind_dl]. fold dl in Hwf_dl, Hfind_dl.
    destruct (pt_diff_hc_spec (hc_intern_rev h) (hc_fast_eq_rev h) Hintern Hfeq
                (eri_by_base rev2) (eri_by_base rev1) Hpt2 Hpt1) as [Hwf_dr Hfind_dr]. fold dr in Hwf_dr, Hfind_dr.
    destruct (pt_filter_map_hc_wf_and_find (hc_intern_rev h)
                (fun _ l => rev_filter_live eqs' l) dl Hintern Hwf_dl) as [Hwf_ol Hfind_ol]. fold ol in Hwf_ol, Hfind_ol.
    destruct (pt_filter_map_hc_wf_and_find (hc_intern_rev h)
                (fun _ l => rev_filter_live eqs' l) dr Hintern Hwf_dr) as [Hwf_or Hfind_or]. fold or_t in Hwf_or, Hfind_or.
    destruct (pt_join_hc_spec (hc_intern_rev h) (hc_fast_eq_rev h) (hc_val_eq_rev h)
                (fun _ l1 l2 => rev_bucket_union_idem l1 l2)
                Hintern Hfeq Hvfeq (fun _ l => rev_bucket_union_idem_refl l)
                ol or_t Hwf_ol Hwf_or) as [Hwf_du Hfind_du]. fold du in Hwf_du, Hfind_du.
    destruct (pt_join_hc_spec (hc_intern_rev h) (hc_fast_eq_rev h) (hc_val_eq_rev h)
                (fun _ l1 l2 => rev_bucket_union_idem l1 l2)
                Hintern Hfeq Hvfeq (fun _ l => rev_bucket_union_idem_refl l)
                sh du Hwf_sh Hwf_du) as [Hwf_res Hfind_res].
    assert (Hfl_wf : forall l l', strictly_sorted_exprs l -> rev_filter_live eqs' l = Some l' ->
              strictly_sorted_exprs l' /\ l' <> []).
    { intros l l' Hsl Hf. unfold rev_filter_live in Hf.
      destruct (filter (fun e => eqs_contains e eqs') l) as [| x r] eqn:Ef; [discriminate |].
      inversion Hf; subst l'. split; [rewrite <- Ef; exact (filter_sorted _ l Hsl) | discriminate]. }
    assert (Hall_sh : forall k l, pt_find k sh = Some l ->
              strictly_sorted_exprs l /\ l <> []).
    { intros k l Hf. rewrite Hfind_sh in Hf.
      destruct (pt_find k (eri_by_base rev1)) as [l1|] eqn:E1; [| discriminate].
      destruct (pt_find k (eri_by_base rev2)) as [l2|] eqn:E2; [| discriminate].
      unfold dec_shared in Hf. destruct (eq_equal l1 l2); [inversion Hf; subst; exact (Hall1 k l E1) |].
      exact (Hfl_wf _ l (eq_union_sorted l1 l2 (proj1 (Hall1 k l1 E1)) (proj1 (Hall2 k l2 E2))) Hf). }
    assert (Hall_ol : forall k l, pt_find k ol = Some l ->
              strictly_sorted_exprs l /\ l <> []).
    { intros k l Hf. rewrite Hfind_ol, Hfind_dl in Hf.
      destruct (pt_find k (eri_by_base rev1)) as [l1|] eqn:E1;
      destruct (pt_find k (eri_by_base rev2)) as [l2|] eqn:E2; try discriminate.
      exact (Hfl_wf l1 l (proj1 (Hall1 k l1 E1)) Hf). }
    assert (Hall_or : forall k l, pt_find k or_t = Some l ->
              strictly_sorted_exprs l /\ l <> []).
    { intros k l Hf. rewrite Hfind_or, Hfind_dr in Hf.
      destruct (pt_find k (eri_by_base rev2)) as [l2|] eqn:E2;
      destruct (pt_find k (eri_by_base rev1)) as [l1|] eqn:E1; try discriminate.
      exact (Hfl_wf l2 l (proj1 (Hall2 k l2 E2)) Hf). }
    assert (Hbu_wf : forall l1 l2,
      strictly_sorted_exprs l1 /\ l1 <> [] -> strictly_sorted_exprs l2 /\ l2 <> [] ->
      strictly_sorted_exprs (rev_bucket_union_idem l1 l2) /\ rev_bucket_union_idem l1 l2 <> []).
    { intros l1 l2 [Hs1 Hne1] [Hs2 _]. unfold rev_bucket_union_idem.
      destruct (eq_equal l1 l2); [split; assumption |].
      split; [exact (eq_union_sorted l1 l2 Hs1 Hs2) |].
      intro Hnil. pose proof (eq_union_length_l l1 l2) as Hlen.
      rewrite Hnil in Hlen. destruct l1; [contradiction | simpl in Hlen; lia]. }
    assert (Hall_du : forall k l, pt_find k du = Some l ->
              strictly_sorted_exprs l /\ l <> []).
    { intros k l Hf. rewrite Hfind_du in Hf.
      destruct (pt_find k ol) as [l1|] eqn:E1;
      destruct (pt_find k or_t) as [l2|] eqn:E2;
        try discriminate; inversion Hf; subst l.
      - exact (Hbu_wf l1 l2 (Hall_ol k l1 E1) (Hall_or k l2 E2)).
      - exact (Hall_ol k l1 E1).
      - exact (Hall_or k l2 E2). }
    split; [exact Hwf_res |].
    split; [simpl; exact (eq_union_sorted _ _ (filter_sorted _ _ Htop1) (filter_sorted _ _ Htop2)) |].
    split.
    + intros b l Hf. simpl in Hf. fold dec_shared sh dl dr ol or_t du in Hf. rewrite Hfind_res in Hf.
      destruct (pt_find b sh) as [l1|] eqn:E1;
      destruct (pt_find b du) as [l2|] eqn:E2;
        try discriminate; inversion Hf; subst l.
      * exact (Hbu_wf l1 l2 (Hall_sh b l1 E1) (Hall_du b l2 E2)).
      * exact (Hall_sh b l1 E1).
      * exact (Hall_du b l2 E2).
    + intros e c Hf.
      assert (Hcont : eqs_contains e eqs' = true) by (unfold eqs_contains; rewrite Hf; reflexivity).
      apply (eqs_inter_hc_find h eqs1 eqs2 e c Hh Hwe1 Hwe2) in Hf as [c1 [c2 [Hf1 [Hf2 _]]]].
      destruct (Hcov1 e c1 Hf1) as [Ht1 | Hb1].
      { left. simpl. apply eq_union_in. left. apply filter_In. split; assumption. }
      destruct (Hcov2 e c2 Hf2) as [Ht2 | Hb2].
      { left. simpl. apply eq_union_in. right. apply filter_In. split; assumption. }
      right.
      destruct (z_get_bases (expr_deps dm1 e)) as [| bs1] eqn:Eb1; [contradiction |].
      destruct (z_get_bases (expr_deps dm2 e)) as [| bs2] eqn:Eb2; [contradiction |].
      destruct (expr_deps_dep_join_bases h dm1 dm2 e Hh Hwd1 Hwd2 bs1 bs2 Eb1 Eb2) as [bs' [Eb' Hsub']].
      fold dm' in Eb'. rewrite Eb'.
      intros b Hinb. simpl. fold dec_shared sh dl dr ol or_t du. rewrite Hfind_res.
      assert (Hbu_in : forall l1 l2 x, In x l1 \/ In x l2 -> In x (rev_bucket_union_idem l1 l2)).
      { intros l1 l2 x Hx. unfold rev_bucket_union_idem.
        destruct (eq_equal l1 l2) eqn:Eeq.
        - apply eq_equal_eq in Eeq. subst l2. destruct Hx; assumption.
        - apply eq_union_in. exact Hx. }
      assert (Hcase : exists l, (pt_find b sh = Some l \/ pt_find b du = Some l) /\ In e l).
      { destruct (Hsub' b Hinb) as [Hin1 | Hin2].
        - destruct (Hb1 b Hin1) as [l1 [Ep1 Hel1]].
          destruct (pt_find b (eri_by_base rev2)) as [l2|] eqn:Ep2.
          + assert (Hsh : exists l, pt_find b sh = Some l /\ In e l).
            { rewrite Hfind_sh, Ep1, Ep2. unfold dec_shared.
              destruct (eq_equal l1 l2); [exists l1; split; [reflexivity | exact Hel1] |].
              unfold rev_filter_live.
              assert (Hin_f : In e (filter (fun x => eqs_contains x eqs') (eq_union l1 l2))).
              { apply filter_In. split; [apply eq_union_in; left; exact Hel1 | exact Hcont]. }
              destruct (filter (fun x => eqs_contains x eqs') (eq_union l1 l2)) as [| y r]; [contradiction |].
              exists (y :: r). split; [reflexivity | exact Hin_f]. }
            destruct Hsh as [l [Hfl Hel]]. exists l. split; [left; exact Hfl | exact Hel].
          + assert (Hol : exists l, pt_find b ol = Some l /\ In e l).
            { rewrite Hfind_ol, Hfind_dl, Ep1, Ep2. unfold rev_filter_live.
              assert (Hin_f : In e (filter (fun x => eqs_contains x eqs') l1)) by (apply filter_In; auto).
              destruct (filter (fun x => eqs_contains x eqs') l1) as [| y r]; [contradiction |].
              exists (y :: r). split; [reflexivity | exact Hin_f]. }
            destruct Hol as [l [Hfl Hel]].
            rewrite Hfind_du, Hfl.
            destruct (pt_find b or_t) as [lr|].
            * exists (rev_bucket_union_idem l lr). split; [right; reflexivity | exact (Hbu_in l lr e (or_introl Hel))].
            * exists l. split; [right; reflexivity | exact Hel].
        - destruct (Hb2 b Hin2) as [l2 [Ep2 Hel2]].
          destruct (pt_find b (eri_by_base rev1)) as [l1|] eqn:Ep1.
          + assert (Hsh : exists l, pt_find b sh = Some l /\ In e l).
            { rewrite Hfind_sh, Ep1, Ep2. unfold dec_shared.
              destruct (eq_equal l1 l2) eqn:Eeq;
                [apply eq_equal_eq in Eeq; subst l2; exists l1; split; [reflexivity | exact Hel2] |].
              unfold rev_filter_live.
              assert (Hin_f : In e (filter (fun x => eqs_contains x eqs') (eq_union l1 l2))).
              { apply filter_In. split; [apply eq_union_in; right; exact Hel2 | exact Hcont]. }
              destruct (filter (fun x => eqs_contains x eqs') (eq_union l1 l2)) as [| y r]; [contradiction |].
              exists (y :: r). split; [reflexivity | exact Hin_f]. }
            destruct Hsh as [l [Hfl Hel]]. exists l. split; [left; exact Hfl | exact Hel].
          + assert (Hor : exists l, pt_find b or_t = Some l /\ In e l).
            { rewrite Hfind_or, Hfind_dr, Ep2, Ep1. unfold rev_filter_live.
              assert (Hin_f : In e (filter (fun x => eqs_contains x eqs') l2)) by (apply filter_In; auto).
              destruct (filter (fun x => eqs_contains x eqs') l2) as [| y r]; [contradiction |].
              exists (y :: r). split; [reflexivity | exact Hin_f]. }
            destruct Hor as [l [Hfl Hel]].
            rewrite Hfind_du, Hfl.
            destruct (pt_find b ol) as [ll|].
            * exists (rev_bucket_union_idem ll l). split; [right; reflexivity | exact (Hbu_in ll l e (or_intror Hel))].
            * exists l. split; [right; reflexivity | exact Hel]. }
      destruct Hcase as [l [[Hsh | Hdu] Hel]].
      * rewrite Hsh. destruct (pt_find b du) as [l2|].
        -- exists (rev_bucket_union_idem l l2). split; [reflexivity | exact (Hbu_in l l2 e (or_introl Hel))].
        -- exists l. split; [reflexivity | exact Hel].
      * rewrite Hdu. destruct (pt_find b sh) as [l1|].
        -- exists (rev_bucket_union_idem l1 l). split; [reflexivity | exact (Hbu_in l1 l e (or_intror Hel))].
        -- exists l. split; [reflexivity | exact Hel].
Qed.

Lemma rev_union_hc_spec : forall h r1 r2,
  wf_hc_hooks h ->
  wf_rev_struct r1 ->
  wf_rev_struct r2 ->
  wf_rev_struct (rev_union_hc h r1 r2) /\
  (forall x, In x (eri_top r1) \/ In x (eri_top r2) -> In x (eri_top (rev_union_hc h r1 r2))) /\
  (forall b l x,
     (pt_find b (eri_by_base r1) = Some l \/ pt_find b (eri_by_base r2) = Some l) ->
     In x l ->
     exists l', pt_find b (eri_by_base (rev_union_hc h r1 r2)) = Some l' /\ In x l').
Proof.
  intros h r1 r2 (_ & _ & _ & _ & _ & _ & Hintern & Hfeq & Hvfeq & _)
    [Hpt1 [Htop1 Hall1]] [Hpt2 [Htop2 Hall2]].
  unfold rev_union_hc.
  destruct (pt_join_hc_spec (hc_intern_rev h) (hc_fast_eq_rev h) (hc_val_eq_rev h)
              (fun _ l1 l2 => rev_bucket_union_idem l1 l2)
              Hintern Hfeq Hvfeq (fun _ l => rev_bucket_union_idem_refl l)
              (eri_by_base r1) (eri_by_base r2) Hpt1 Hpt2) as [Hwf' Hfind'].
  assert (Hbu_wf : forall l1 l2,
    strictly_sorted_exprs l1 /\ l1 <> [] -> strictly_sorted_exprs l2 /\ l2 <> [] ->
    strictly_sorted_exprs (rev_bucket_union_idem l1 l2) /\ rev_bucket_union_idem l1 l2 <> []).
  { intros l1 l2 [Hs1 Hne1] [Hs2 _]. unfold rev_bucket_union_idem.
    destruct (eq_equal l1 l2); [split; assumption |].
    split; [exact (eq_union_sorted l1 l2 Hs1 Hs2) |].
    intro Hnil. pose proof (eq_union_length_l l1 l2) as Hlen.
    rewrite Hnil in Hlen. destruct l1; [contradiction | simpl in Hlen; lia]. }
  assert (Hbu_in : forall l1 l2 x, In x l1 \/ In x l2 -> In x (rev_bucket_union_idem l1 l2)).
  { intros l1 l2 x Hx. unfold rev_bucket_union_idem.
    destruct (eq_equal l1 l2) eqn:Eeq.
    - apply eq_equal_eq in Eeq. subst l2. destruct Hx; assumption.
    - apply eq_union_in. exact Hx. }
  split; [split; [exact Hwf' | split; [simpl; exact (eq_union_sorted _ _ Htop1 Htop2) |]] | split].
  - intros b l Hf. simpl in Hf. rewrite Hfind' in Hf.
    destruct (pt_find b (eri_by_base r1)) as [l1|] eqn:E1;
    destruct (pt_find b (eri_by_base r2)) as [l2|] eqn:E2;
      try discriminate; inversion Hf; subst l.
    + exact (Hbu_wf l1 l2 (Hall1 b l1 E1) (Hall2 b l2 E2)).
    + exact (Hall1 b l1 E1).
    + exact (Hall2 b l2 E2).
  - intros x Hx. simpl. apply eq_union_in. exact Hx.
  - intros b l x [E1 | E2] Hx; simpl; rewrite Hfind'.
    + rewrite E1. destruct (pt_find b (eri_by_base r2)) as [l2|].
      * exists (rev_bucket_union_idem l l2). split; [reflexivity | exact (Hbu_in l l2 x (or_introl Hx))].
      * exists l. split; [reflexivity | exact Hx].
    + rewrite E2. destruct (pt_find b (eri_by_base r1)) as [l1|].
      * exists (rev_bucket_union_idem l1 l). split; [reflexivity | exact (Hbu_in l1 l x (or_intror Hx))].
      * exists l. split; [reflexivity | exact Hx].
Qed.

Lemma rev_add_from_eqs_hc_spec : forall h dm diff_eqs rev,
  wf_hc_hooks h ->
  wf_ptree diff_eqs ->
  wf_rev_struct rev ->
  wf_rev_struct (rev_add_from_eqs_hc h dm diff_eqs rev) /\
  (forall x, In x (eri_top rev) -> In x (eri_top (rev_add_from_eqs_hc h dm diff_eqs rev))) /\
  (forall b l, pt_find b (eri_by_base rev) = Some l ->
     exists l', pt_find b (eri_by_base (rev_add_from_eqs_hc h dm diff_eqs rev)) = Some l' /\
                forall x, In x l -> In x l') /\
  (forall hk b e c, pt_find hk diff_eqs = Some b -> In (e, c) b ->
     In e (eri_top (rev_add_from_eqs_hc h dm diff_eqs rev)) \/
     match z_get_bases (expr_deps dm e) with
     | CvalTypes.BSTop => False
     | CvalTypes.BSFin bs =>
         forall k, In k bs ->
           exists l, pt_find k (eri_by_base (rev_add_from_eqs_hc h dm diff_eqs rev)) = Some l /\
                     In e l
     end).
Proof.
  intros h dm diff_eqs rev Hh Hwfd Hwfr. unfold rev_add_from_eqs_hc. rewrite pt_fold_to_list.
  assert (Hbucket : forall (b : eq_bucket) r0,
    wf_rev_struct r0 ->
    wf_rev_struct (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b r0) /\
    (forall x, In x (eri_top r0) ->
       In x (eri_top (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b r0))) /\
    (forall k l, pt_find k (eri_by_base r0) = Some l ->
       exists l', pt_find k (eri_by_base (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b r0)) = Some l' /\
                  forall x, In x l -> In x l') /\
    (forall e c, In (e, c) b ->
       In e (eri_top (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b r0)) \/
       match z_get_bases (expr_deps dm e) with
       | CvalTypes.BSTop => False
       | CvalTypes.BSFin bs =>
           forall k, In k bs ->
             exists l, pt_find k (eri_by_base (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b r0)) = Some l /\
                       In e l
       end)).
  { induction b as [| [e0 c0] r IH]; intros r0 Hwfr0; simpl.
    - split; [exact Hwfr0 | split; [intros x H; exact H | split; [intros k l H; exists l; auto | intros e c []]]].
    - destruct (rev_add_expr_hc_spec h dm e0 r0 Hh Hwfr0) as [Hwf1 [Htop1 [Hbase1 Hcov1]]].
      destruct (IH _ Hwf1) as [Hwf2 [Htop2 [Hbase2 Hcov2]]].
      split; [exact Hwf2 | split; [| split]].
      + intros x Hx. exact (Htop2 x (Htop1 x Hx)).
      + intros k l Hf. destruct (Hbase1 k l Hf) as [l1 [Hf1 Hsub1]].
        destruct (Hbase2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
        exists l2. split; [exact Hf2 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
      + intros e c [Heq | Hr]; [| exact (Hcov2 e c Hr)].
        inversion Heq; subst e0 c0.
        destruct Hcov1 as [Ht | Hb]; [left; exact (Htop2 e Ht) |].
        right. destruct (z_get_bases (expr_deps dm e)) as [| bs]; [contradiction |].
        intros k Hk. destruct (Hb k Hk) as [l1 [Hf1 He1]].
        destruct (Hbase2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
        exists l2. split; [exact Hf2 | exact (Hsub2 e He1)]. }
  assert (Hlist : forall (l : list (Z * eq_bucket)) r0,
    wf_rev_struct r0 ->
    wf_rev_struct (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l r0) /\
    (forall x, In x (eri_top r0) ->
       In x (eri_top (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l r0))) /\
    (forall k l0, pt_find k (eri_by_base r0) = Some l0 ->
       exists l', pt_find k (eri_by_base (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l r0)) = Some l' /\
                  forall x, In x l0 -> In x l') /\
    (forall hk b e c, In (hk, b) l -> In (e, c) b ->
       In e (eri_top (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l r0)) \/
       match z_get_bases (expr_deps dm e) with
       | CvalTypes.BSTop => False
       | CvalTypes.BSFin bs =>
           forall k, In k bs ->
             exists l0, pt_find k (eri_by_base (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l r0)) = Some l0 /\
                        In e l0
       end)).
  { induction l as [| [hk0 b0] r IH]; intros r0 Hwfr0; simpl.
    - split; [exact Hwfr0 | split; [intros x H; exact H | split; [intros k l0 H; exists l0; auto | intros hk b e c []]]].
    - destruct (Hbucket b0 r0 Hwfr0) as [Hwf1 [Htop1 [Hbase1 Hcov1]]].
      destruct (IH _ Hwf1) as [Hwf2 [Htop2 [Hbase2 Hcov2]]].
      split; [exact Hwf2 | split; [| split]].
      + intros x Hx. exact (Htop2 x (Htop1 x Hx)).
      + intros k l0 Hf. destruct (Hbase1 k l0 Hf) as [l1 [Hf1 Hsub1]].
        destruct (Hbase2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
        exists l2. split; [exact Hf2 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
      + intros hk b e c [Heq | Hr] Hec; [| exact (Hcov2 hk b e c Hr Hec)].
        inversion Heq; subst hk0 b0.
        destruct (Hcov1 e c Hec) as [Ht | Hb]; [left; exact (Htop2 e Ht) |].
        right. destruct (z_get_bases (expr_deps dm e)) as [| bs]; [contradiction |].
        intros k Hk. destruct (Hb k Hk) as [l1 [Hf1 He1]].
        destruct (Hbase2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
        exists l2. split; [exact Hf2 | exact (Hsub2 e He1)]. }
  destruct (Hlist (pt_to_list diff_eqs) rev Hwfr) as [Hwf' [Htop' [Hbase' Hcov']]].
  split; [exact Hwf' | split; [exact Htop' | split; [exact Hbase' |]]].
  intros hk b e c Hf Hec. apply (pt_to_list_In_iff diff_eqs Hwfd) in Hf.
  exact (Hcov' hk b e c Hf Hec).
Qed.

(** ========================================================================= *)
(** Section 2: Constructors, transfer [eqd_kill_zone_hc], and lattice ops     *)
(** ========================================================================= *)

Definition state_make (eqs : eq_set) (deps : dep_map) (modified : zone) : eq_domain_state :=
  mk_eq_domain_state eqs deps modified (rev_build_hc eq_hc_default eqs deps).

Definition eqd_empty : eq_domain_state :=
  mk_eq_domain_state eqs_empty dep_empty z_bottom rev_empty.

Definition eqd_top : eq_domain_state :=
  mk_eq_domain_state eqs_empty dep_empty z_top rev_empty.

(** Kill candidates from [cands] whose [expr_deps dm e] intersects [z]. *)
Fixpoint kill_cands_hc (h : eq_hc_hooks) (dm : dep_map) (z : zone)
  (cands : list sym_expr) (st : eq_set * eq_rev_index) : eq_set * eq_rev_index :=
  match cands with
  | [] => st
  | e :: rest =>
      let '(eqs, rev) := st in
      if z_intersects (expr_deps dm e) z then
        let '(eqs1, dropped) := eqs_remove_expr_tracked_hc h e eqs in
        let rev1 := fold_left (fun r x => rev_remove_expr_hc h dm x r) dropped rev in
        kill_cands_hc h dm z rest (eqs1, rev1)
      else
        kill_cands_hc h dm z rest st
  end.

Fixpoint kill_bases_hc (h : eq_hc_hooks) (dm : dep_map) (z : zone)
  (by_base0 : rev_map) (bs : list base_id) (st : eq_set * eq_rev_index)
  : eq_set * eq_rev_index :=
  match bs with
  | [] => st
  | b :: rest =>
      match pt_find b by_base0 with
      | None => kill_bases_hc h dm z by_base0 rest st
      | Some cands => kill_bases_hc h dm z by_base0 rest (kill_cands_hc h dm z cands st)
      end
  end.

(** Indexed O(affected) zone invalidation:
    - When [eqs] is empty, returns immediately in O(1).
    - When [z] has finite bases ([ZMap m] or [ZTop (BSFin bs) _]), looks up
      only [eri_top] and each base in [eri_by_base]; untouched classes and
      bases are never scanned or reallocated!
    - When [z] is [ZTop BSTop _], falls back to [eqs_kill_zone_hc]. *)
Definition eqd_kill_zone_hc (h : eq_hc_hooks) (kt : kill_type) (z : zone)
  (s : eq_domain_state) : eq_domain_state :=
  let mod' :=
    match kt with
    | KModified =>
        if hc_fast_eq_zone h (eds_modified s) z then eds_modified s
        else hc_intern_zone h (z_join (eds_modified s) z)
    | KDeleted => eds_modified s
    end in
  if eqs_is_empty (eds_eqs s) then
    mk_eq_domain_state eqs_empty (eds_deps s) mod' rev_empty
  else
    match z with
    | ZTop CvalTypes.BSTop _ =>
        let eqs' := eqs_kill_zone_hc h (eds_deps s) z (eds_eqs s) in
        let rev' := if eqs_is_empty eqs' then rev_empty else rev_build_hc h eqs' (eds_deps s) in
        mk_eq_domain_state eqs' (eds_deps s) mod' rev'
    | ZTop (CvalTypes.BSFin bs) _ =>
        let st0 := kill_cands_hc h (eds_deps s) z (eri_top (eds_rev s)) (eds_eqs s, eds_rev s) in
        let '(eqs', rev') := kill_bases_hc h (eds_deps s) z (eri_by_base (eds_rev s)) bs st0 in
        mk_eq_domain_state eqs' (eds_deps s) mod' rev'
    | ZMap m =>
        let st0 := kill_cands_hc h (eds_deps s) z (eri_top (eds_rev s)) (eds_eqs s, eds_rev s) in
        let '(eqs', rev') := kill_bases_hc h (eds_deps s) z (eri_by_base (eds_rev s)) (map fst m) st0 in
        mk_eq_domain_state eqs' (eds_deps s) mod' rev'
    end.

Definition eqd_kill_zone (kt : kill_type) (z : zone) (s : eq_domain_state) : eq_domain_state :=
  eqd_kill_zone_hc eq_hc_default kt z s.

Lemma rev_remove_list_hc_spec : forall h dm dropped eqs rev,
  wf_hc_hooks h ->
  wf_rev_index eqs dm rev ->
  (forall x, In x dropped -> eqs_find x eqs = None) ->
  wf_rev_index eqs dm (fold_left (fun r x => rev_remove_expr_hc h dm x r) dropped rev).
Proof.
  intros h dm dropped. induction dropped as [| d r IH]; intros eqs rev Hh Hwfr Hnone; simpl; [exact Hwfr |].
  destruct Hwfr as [Hpt [Htop [Hall Hcov]]].
  destruct (rev_remove_expr_hc_spec h dm d rev Hh (conj Hpt (conj Htop Hall)))
    as [[Hpt1 [Htop1 Hall1]] [Hptop1 Hpbase1]].
  apply IH; [exact Hh | | intros x Hx; exact (Hnone x (or_intror Hx))].
  split; [exact Hpt1 | split; [exact Htop1 | split; [exact Hall1 |]]].
  intros e c Hfe.
  assert (Hne : e <> d).
  { intro Heq. subst d. pose proof (Hnone e (or_introl eq_refl)) as Hn. congruence. }
  destruct (Hcov e c Hfe) as [Ht | Hb]; [left; exact (Hptop1 e Hne Ht) |].
  right. destruct (z_get_bases (expr_deps dm e)) as [| bs]; [contradiction |].
  intros b Hinb. destruct (Hb b Hinb) as [l [Hfl Hel]].
  exact (Hpbase1 b l e Hne Hfl Hel).
Qed.

Lemma kill_cands_hc_spec : forall h dm z cands eqs rev,
  wf_hc_hooks h ->
  wf_eq_set eqs ->
  wf_rev_index eqs dm rev ->
  let '(eqs', rev') := kill_cands_hc h dm z cands (eqs, rev) in
  wf_eq_set eqs' /\
  wf_rev_index eqs' dm rev' /\
  (forall x cx, eqs_find x eqs' = Some cx ->
     exists c0, eqs_find x eqs = Some c0 /\ forall y, In y cx -> In y c0) /\
  (forall e, In e cands -> z_intersects (expr_deps dm e) z = true -> eqs_find e eqs' = None).
Proof.
  intros h dm z cands. induction cands as [| e r IH]; intros eqs rev Hh Hwfe Hwfr; simpl.
  - split; [exact Hwfe | split; [exact Hwfr | split; [intros x cx Hfx; exists cx; auto | intros e []]]].
  - destruct (z_intersects (expr_deps dm e) z) eqn:Eint.
    + pose proof (eqs_remove_expr_tracked_hc_spec h e eqs Hh Hwfe) as Hrem.
      destruct (eqs_remove_expr_tracked_hc h e eqs) as [eqs1 dropped].
      destruct Hrem as [Hwfe1 [Hnone_e [Hnone_d Hsub1]]].
      assert (Hwfr1_pre : wf_rev_index eqs1 dm rev).
      { destruct Hwfr as [Hpt [Htop [Hall Hcov]]].
        split; [exact Hpt | split; [exact Htop | split; [exact Hall |]]].
        intros x cx Hfx. destruct (Hsub1 x cx Hfx) as [_ [c0 [Hfc0 _]]].
        exact (Hcov x c0 Hfc0). }
      pose proof (rev_remove_list_hc_spec h dm dropped eqs1 rev Hh Hwfr1_pre Hnone_d) as Hwfr1.
      pose proof (IH eqs1 _ Hh Hwfe1 Hwfr1) as Hih.
      destruct (kill_cands_hc h dm z r (eqs1, _)) as [eqs' rev'].
      destruct Hih as [Hwfe' [Hwfr' [Hsub2 Hkilled2]]].
      split; [exact Hwfe' | split; [exact Hwfr' | split]].
      * intros x cx Hfx. destruct (Hsub2 x cx Hfx) as [c1 [Hfc1 Hinc1]].
        destruct (Hsub1 x c1 Hfc1) as [_ [c0 [Hfc0 Hinc0]]].
        exists c0. split; [exact Hfc0 | intros y Hy; exact (proj2 (Hinc0 y (Hinc1 y Hy)))].
      * intros x [Heq | Hr] Hint; [| exact (Hkilled2 x Hr Hint)].
        subst x. destruct (eqs_find e eqs') as [ce|] eqn:Efe; [| reflexivity].
        destruct (Hsub2 e ce Efe) as [c1 [Hfc1 _]]. congruence.
    + pose proof (IH eqs rev Hh Hwfe Hwfr) as Hih.
      destruct (kill_cands_hc h dm z r (eqs, rev)) as [eqs' rev'].
      destruct Hih as [Hwfe' [Hwfr' [Hsub2 Hkilled2]]].
      split; [exact Hwfe' | split; [exact Hwfr' | split; [exact Hsub2 |]]].
      intros x [Heq | Hr] Hint; [subst x; congruence | exact (Hkilled2 x Hr Hint)].
Qed.

Lemma kill_bases_hc_spec : forall h dm z by_base0 bs eqs rev,
  wf_hc_hooks h ->
  wf_eq_set eqs ->
  wf_rev_index eqs dm rev ->
  let '(eqs', rev') := kill_bases_hc h dm z by_base0 bs (eqs, rev) in
  wf_eq_set eqs' /\
  wf_rev_index eqs' dm rev' /\
  (forall x cx, eqs_find x eqs' = Some cx ->
     exists c0, eqs_find x eqs = Some c0 /\ forall y, In y cx -> In y c0) /\
  (forall b l e, In b bs -> pt_find b by_base0 = Some l -> In e l ->
     z_intersects (expr_deps dm e) z = true -> eqs_find e eqs' = None).
Proof.
  intros h dm z by_base0 bs. induction bs as [| b0 r IH]; intros eqs rev Hh Hwfe Hwfr; simpl.
  - split; [exact Hwfe | split; [exact Hwfr | split; [intros x cx Hfx; exists cx; auto | intros b l e []]]].
  - destruct (pt_find b0 by_base0) as [cands|] eqn:Eb0.
    + pose proof (kill_cands_hc_spec h dm z cands eqs rev Hh Hwfe Hwfr) as Hk1.
      destruct (kill_cands_hc h dm z cands (eqs, rev)) as [eqs1 rev1].
      destruct Hk1 as [Hwfe1 [Hwfr1 [Hsub1 Hkilled1]]].
      pose proof (IH eqs1 rev1 Hh Hwfe1 Hwfr1) as Hk2.
      destruct (kill_bases_hc h dm z by_base0 r (eqs1, rev1)) as [eqs' rev'].
      destruct Hk2 as [Hwfe' [Hwfr' [Hsub2 Hkilled2]]].
      split; [exact Hwfe' | split; [exact Hwfr' | split]].
      * intros x cx Hfx. destruct (Hsub2 x cx Hfx) as [c1 [Hfc1 Hinc1]].
        destruct (Hsub1 x c1 Hfc1) as [c0 [Hfc0 Hinc0]].
        exists c0. split; [exact Hfc0 | intros y Hy; exact (Hinc0 y (Hinc1 y Hy))].
      * intros b l e [Heq | Hr] Hfl Hel Hint; [| exact (Hkilled2 b l e Hr Hfl Hel Hint)].
        subst b0. rewrite Eb0 in Hfl. inversion Hfl; subst cands.
        pose proof (Hkilled1 e Hel Hint) as Hn1.
        destruct (eqs_find e eqs') as [ce|] eqn:Efe; [| reflexivity].
        destruct (Hsub2 e ce Efe) as [c1 [Hfc1 _]]. congruence.
    + pose proof (IH eqs rev Hh Hwfe Hwfr) as Hk2.
      destruct (kill_bases_hc h dm z by_base0 r (eqs, rev)) as [eqs' rev'].
      destruct Hk2 as [Hwfe' [Hwfr' [Hsub2 Hkilled2]]].
      split; [exact Hwfe' | split; [exact Hwfr' | split; [exact Hsub2 |]]].
      intros b l e [Heq | Hr] Hfl Hel Hint; [subst b0; congruence | exact (Hkilled2 b l e Hr Hfl Hel Hint)].
Qed.

Theorem eqd_kill_zone_hc_wf : forall h kt z s,
  wf_hc_hooks h -> wf_eq_domain_state s -> wf_zone z ->
  wf_eq_domain_state (eqd_kill_zone_hc h kt z s).
Proof.
  intros h kt z s Hh [He [Hd [Hm Hr]]] Hwz.
  pose proof Hh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hiz & Hfz).
  assert (Hmod : wf_zone (match kt with
                          | KModified => if hc_fast_eq_zone h (eds_modified s) z then eds_modified s
                                         else hc_intern_zone h (z_join (eds_modified s) z)
                          | KDeleted => eds_modified s
                          end)).
  { destruct kt; [| exact Hm].
    destruct (hc_fast_eq_zone h (eds_modified s) z); [exact Hm | rewrite Hiz; exact (z_join_wf _ _ Hm Hwz)]. }
  unfold eqd_kill_zone_hc.
  destruct (eqs_is_empty (eds_eqs s));
    [split; [exact eqs_empty_wf | split; [exact Hd | split; [exact Hmod | exact (rev_empty_wf _)]]] |].
  destruct z as [[| bs] o | m].
  - pose proof (eqs_kill_zone_hc_wf h (eds_deps s) (ZTop CvalTypes.BSTop o) (eds_eqs s) Hh He) as Hwfk.
    split; [exact Hwfk | split; [exact Hd | split; [exact Hmod |]]].
    destruct (eqs_is_empty (eqs_kill_zone_hc h (eds_deps s) (ZTop CvalTypes.BSTop o) (eds_eqs s))) eqn:Eemp.
    + apply eqs_is_empty_iff in Eemp. rewrite Eemp. exact (rev_empty_wf _).
    + exact (rev_build_hc_wf h _ _ Hh Hwfk).
  - pose proof (kill_cands_hc_spec h (eds_deps s) (ZTop (CvalTypes.BSFin bs) o) (eri_top (eds_rev s)) (eds_eqs s) (eds_rev s) Hh He Hr) as Hk0.
    destruct (kill_cands_hc h (eds_deps s) (ZTop (CvalTypes.BSFin bs) o) (eri_top (eds_rev s)) (eds_eqs s, eds_rev s)) as [eqs0 rev0].
    destruct Hk0 as [He0 [Hr0 _]].
    pose proof (kill_bases_hc_spec h (eds_deps s) (ZTop (CvalTypes.BSFin bs) o) (eri_by_base (eds_rev s)) bs eqs0 rev0 Hh He0 Hr0) as Hk1.
    destruct (kill_bases_hc h (eds_deps s) (ZTop (CvalTypes.BSFin bs) o) (eri_by_base (eds_rev s)) bs (eqs0, rev0)) as [eqs' rev'].
    destruct Hk1 as [He' [Hr' _]]. split; [exact He' | split; [exact Hd | split; [exact Hmod | exact Hr']]].
  - pose proof (kill_cands_hc_spec h (eds_deps s) (ZMap m) (eri_top (eds_rev s)) (eds_eqs s) (eds_rev s) Hh He Hr) as Hk0.
    destruct (kill_cands_hc h (eds_deps s) (ZMap m) (eri_top (eds_rev s)) (eds_eqs s, eds_rev s)) as [eqs0 rev0].
    destruct Hk0 as [He0 [Hr0 _]].
    pose proof (kill_bases_hc_spec h (eds_deps s) (ZMap m) (eri_by_base (eds_rev s)) (map fst m) eqs0 rev0 Hh He0 Hr0) as Hk1.
    destruct (kill_bases_hc h (eds_deps s) (ZMap m) (eri_by_base (eds_rev s)) (map fst m) (eqs0, rev0)) as [eqs' rev'].
    destruct Hk1 as [He' [Hr' _]]. split; [exact He' | split; [exact Hd | split; [exact Hmod | exact Hr']]].
Qed.

Theorem eqd_kill_zone_wf : forall kt z s,
  wf_eq_domain_state s -> wf_zone z -> wf_eq_domain_state (eqd_kill_zone kt z s).
Proof.
  intros kt z s. exact (eqd_kill_zone_hc_wf eq_hc_default kt z s eq_hc_default_wf).
Qed.

Lemma eqd_kill_zone_hc_survive_spec : forall h kt z s,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  wf_zone z ->
  forall e c',
    eqs_find e (eds_eqs (eqd_kill_zone_hc h kt z s)) = Some c' ->
    (exists c, eqs_find e (eds_eqs s) = Some c /\ forall y, In y c' -> In y c) /\
    forall y, In y c' -> zones_disjoint (expr_deps (eds_deps s) y) z.
Proof.
  intros h kt z s Hh [He [Hd [Hm Hr]]] Hwz e c' Hf.
  unfold eqd_kill_zone_hc in Hf.
  destruct (eqs_is_empty (eds_eqs s)) eqn:Eemp;
    [simpl in Hf; unfold eqs_find, eqs_empty in Hf; rewrite pt_find_empty in Hf; discriminate |].
  destruct z as [[| bs] o | m].
  - simpl in Hf. unfold eqs_kill_zone_hc in Hf.
    apply (eqs_filter_exprs_hc_find h _ (eds_eqs s) e c' Hh He) in Hf as [c [Hfc [_ Ef]]].
    split.
    + exists c. split; [exact Hfc | intros y Hy; exact (proj1 (proj1 (eq_filter_in _ c c' y Ef) Hy))].
    + intros y Hy.
      apply (eq_filter_in _ c c' y Ef) in Hy as [_ Hni].
      apply negb_true_iff in Hni.
      exact (z_intersects_false_disjoint _ _ (expr_deps_wf _ y Hd) Hwz Hni).
  - pose proof (kill_cands_hc_spec h (eds_deps s) (ZTop (CvalTypes.BSFin bs) o) (eri_top (eds_rev s)) (eds_eqs s) (eds_rev s) Hh He Hr) as Hk0.
    destruct (kill_cands_hc h (eds_deps s) (ZTop (CvalTypes.BSFin bs) o) (eri_top (eds_rev s)) (eds_eqs s, eds_rev s)) as [eqs0 rev0].
    destruct Hk0 as [He0 [Hr0 [Hsub0 Hkill0]]].
    pose proof (kill_bases_hc_spec h (eds_deps s) (ZTop (CvalTypes.BSFin bs) o) (eri_by_base (eds_rev s)) bs eqs0 rev0 Hh He0 Hr0) as Hk1.
    destruct (kill_bases_hc h (eds_deps s) (ZTop (CvalTypes.BSFin bs) o) (eri_by_base (eds_rev s)) bs (eqs0, rev0)) as [eqs' rev'].
    destruct Hk1 as [He' [Hr' [Hsub1 Hkill1]]].
    simpl in Hf.
    split.
    + destruct (Hsub1 e c' Hf) as [c0 [Hfc0 Hinc0]].
      destruct (Hsub0 e c0 Hfc0) as [c [Hfc Hinc]].
      exists c. split; [exact Hfc | intros y Hy; exact (Hinc y (Hinc0 y Hy))].
    + intros y Hy b p Hgy Hgz.
      pose proof (wf_eq_set_coherent eqs' e c' y He' Hf Hy) as Hfy'.
      destruct (Hsub1 y c' Hfy') as [cy0 [Hfy0 _]].
      destruct (Hsub0 y cy0 Hfy0) as [cy [Hfy _]].
      assert (Hint : z_intersects (expr_deps (eds_deps s) y) (ZTop (CvalTypes.BSFin bs) o) = true).
      { apply (z_intersects_sound _ _ (expr_deps_wf _ y Hd) Hwz). exists b, p. auto. }
      destruct Hr as [_ [_ [_ Hcov]]].
      destruct (Hcov y cy Hfy) as [Htop | Hby].
      * pose proof (Hkill0 y Htop Hint) as Hn0. congruence.
      * destruct (z_get_bases (expr_deps (eds_deps s) y)) as [| bsy] eqn:Ebsy; [contradiction |].
        pose proof (z_get_bases_sound _ b p (expr_deps_wf _ y Hd) Hgy) as Hmb.
        rewrite Ebsy in Hmb.
        destruct (Hby b Hmb) as [l [Hfl Hyl]].
        assert (Hbz : In b bs) by exact Hgz.
        pose proof (Hkill1 b l y Hbz Hfl Hyl Hint) as Hn1. congruence.
  - pose proof (kill_cands_hc_spec h (eds_deps s) (ZMap m) (eri_top (eds_rev s)) (eds_eqs s) (eds_rev s) Hh He Hr) as Hk0.
    destruct (kill_cands_hc h (eds_deps s) (ZMap m) (eri_top (eds_rev s)) (eds_eqs s, eds_rev s)) as [eqs0 rev0].
    destruct Hk0 as [He0 [Hr0 [Hsub0 Hkill0]]].
    pose proof (kill_bases_hc_spec h (eds_deps s) (ZMap m) (eri_by_base (eds_rev s)) (map fst m) eqs0 rev0 Hh He0 Hr0) as Hk1.
    destruct (kill_bases_hc h (eds_deps s) (ZMap m) (eri_by_base (eds_rev s)) (map fst m) (eqs0, rev0)) as [eqs' rev'].
    destruct Hk1 as [He' [Hr' [Hsub1 Hkill1]]].
    simpl in Hf.
    split.
    + destruct (Hsub1 e c' Hf) as [c0 [Hfc0 Hinc0]].
      destruct (Hsub0 e c0 Hfc0) as [c [Hfc Hinc]].
      exists c. split; [exact Hfc | intros y Hy; exact (Hinc y (Hinc0 y Hy))].
    + intros y Hy b p Hgy Hgz.
      pose proof (wf_eq_set_coherent eqs' e c' y He' Hf Hy) as Hfy'.
      destruct (Hsub1 y c' Hfy') as [cy0 [Hfy0 _]].
      destruct (Hsub0 y cy0 Hfy0) as [cy [Hfy _]].
      assert (Hint : z_intersects (expr_deps (eds_deps s) y) (ZMap m) = true).
      { apply (z_intersects_sound _ _ (expr_deps_wf _ y Hd) Hwz). exists b, p. auto. }
      destruct Hr as [_ [_ [_ Hcov]]].
      destruct (Hcov y cy Hfy) as [Htop | Hby].
      * pose proof (Hkill0 y Htop Hint) as Hn0. congruence.
      * destruct (z_get_bases (expr_deps (eds_deps s) y)) as [| bsy] eqn:Ebsy; [contradiction |].
        pose proof (z_get_bases_sound _ b p (expr_deps_wf _ y Hd) Hgy) as Hmb.
        rewrite Ebsy in Hmb.
        destruct (Hby b Hmb) as [l [Hfl Hyl]].
        pose proof (z_get_bases_sound (ZMap m) b p Hwz Hgz) as Hbz.
        simpl in Hbz.
        pose proof (Hkill1 b l y Hbz Hfl Hyl Hint) as Hn1. congruence.
Qed.

Theorem eqd_kill_zone_hc_sound : forall h kt z s st1 st2,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  wf_zone z ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside z st1 st2 ->
  gamma_eq_domain (eqd_kill_zone_hc h kt z s) st2.
Proof.
  intros h kt z s st1 st2 Hh Hwfs Hwz [Hge Hds1] Hds2 Hagree.
  assert (Hdeps : eds_deps (eqd_kill_zone_hc h kt z s) = eds_deps s).
  { unfold eqd_kill_zone_hc. destruct (eqs_is_empty (eds_eqs s)); [reflexivity |].
    destruct z as [[| bs] o | m]; [reflexivity | |];
      destruct (kill_bases_hc _ _ _ _ _ _); reflexivity. }
  split; [| rewrite Hdeps; exact Hds2].
  intros e c' Hf e1 e2 He1 He2.
  destruct (eqd_kill_zone_hc_survive_spec h kt z s Hh Hwfs Hwz e c' Hf) as [[c [Hfc Hsub]] Hdisj].
  destruct Hwfs as [_ [Hwdm _]].
  rewrite <- (eval_sym_expr_frame _ st1 st2 z e1 Hwdm Hds1 Hagree (Hdisj e1 He1)).
  rewrite <- (eval_sym_expr_frame _ st1 st2 z e2 Hwdm Hds1 Hagree (Hdisj e2 He2)).
  exact (Hge e c Hfc e1 e2 (Hsub e1 He1) (Hsub e2 He2)).
Qed.

Theorem eqd_kill_zone_sound : forall kt z s st1 st2,
  wf_eq_domain_state s ->
  wf_zone z ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside z st1 st2 ->
  gamma_eq_domain (eqd_kill_zone kt z s) st2.
Proof.
  intros kt z s st1 st2. exact (eqd_kill_zone_hc_sound eq_hc_default kt z s st1 st2 eq_hc_default_wf).
Qed.

Lemma eqd_kill_zone_modified_eq : forall kt z s,
  eds_modified (eqd_kill_zone kt z s) =
  match kt with
  | KModified => z_join (eds_modified s) z
  | KDeleted => eds_modified s
  end.
Proof.
  intros kt z s. unfold eqd_kill_zone, eqd_kill_zone_hc. simpl.
  destruct (eqs_is_empty (eds_eqs s)); [reflexivity |].
  destruct z as [[| bs] o | m]; [reflexivity | |];
    destruct (kill_bases_hc _ _ _ _ _ _); reflexivity.
Qed.

Theorem eqd_kill_zone_modified_mono : forall kt z s b p,
  wf_eq_domain_state s ->
  wf_zone z ->
  gamma_zone (eds_modified s) b p ->
  gamma_zone (eds_modified (eqd_kill_zone kt z s)) b p.
Proof.
  intros kt z s b p [_ [_ [Hm _]]] Hwz Hg.
  rewrite eqd_kill_zone_modified_eq. destruct kt; [| exact Hg].
  apply z_join_sound; [exact Hm | exact Hwz | left; exact Hg].
Qed.

Theorem eqd_kill_zone_modified_covers : forall z s b p,
  wf_eq_domain_state s ->
  wf_zone z ->
  gamma_zone z b p ->
  gamma_zone (eds_modified (eqd_kill_zone KModified z s)) b p.
Proof.
  intros z s b p [_ [_ [Hm _]]] Hwz Hg.
  rewrite eqd_kill_zone_modified_eq.
  apply z_join_sound; [exact Hm | exact Hwz | right; exact Hg].
Qed.

(** Lattice operations ([*_hc] + pure defaults). *)

Definition eqd_is_included_hc (h : eq_hc_hooks) (s1 s2 : eq_domain_state) : bool :=
  eqs_subset_fast (hc_fast_eq_eqs h) (hc_val_eq_eqs h) (eds_eqs s2) (eds_eqs s1) &&
  (hc_fast_eq_zone h (eds_modified s1) (eds_modified s2) ||
   z_is_included (eds_modified s1) (eds_modified s2)).

Definition eqd_is_included (s1 s2 : eq_domain_state) : bool :=
  eqd_is_included_hc eq_hc_default s1 s2.

Lemma dep_empty_sound_of : forall dm st,
  wf_dep_map dm -> dep_map_sound dm st -> dep_map_sound dep_empty st.
Proof.
  intros dm st Hwd [Hsvar Hsmem]. split.
  - intros vid ty vol. unfold dep_find, dep_empty. simpl.
    pose proof (Hsvar vid ty vol) as H.
    exact (gamma_zone_nonneg _ vid 0 (expr_deps_wf dm (ELVar vid ty vol) Hwd) H).
  - intros ptr ty vol b ofs Hev. unfold dep_find, dep_empty. simpl.
    pose proof (Hsmem ptr ty vol b ofs Hev) as H.
    destruct (expr_deps pt_empty ptr);
      exact (gamma_zone_nonneg _ b ofs (expr_deps_wf dm (ELMem ptr ty vol) Hwd) H).
Qed.

(** Canonicalize empty-partition states to [dep_empty] + [rev_empty] so
    no stale dependency entries accumulate across joins, kills, or calls. *)
Definition eqd_prune_empty_deps (s : eq_domain_state) : eq_domain_state :=
  if eqs_is_empty (eds_eqs s) then
    mk_eq_domain_state eqs_empty dep_empty (eds_modified s) rev_empty
  else s.

Theorem eqd_prune_empty_deps_wf : forall s,
  wf_eq_domain_state s -> wf_eq_domain_state (eqd_prune_empty_deps s).
Proof.
  intros s [He [Hd [Hm Hr]]]. unfold eqd_prune_empty_deps.
  destruct (eqs_is_empty (eds_eqs s)).
  - split; [exact eqs_empty_wf | split; [exact dep_empty_wf | split; [exact Hm | exact (rev_empty_wf _)]]].
  - split; [exact He | split; [exact Hd | split; [exact Hm | exact Hr]]].
Qed.

Theorem eqd_prune_empty_deps_sound : forall s st,
  wf_eq_domain_state s ->
  gamma_eq_domain s st ->
  gamma_eq_domain (eqd_prune_empty_deps s) st.
Proof.
  intros s st [_ [Hd _]] [Hge Hdm]. unfold eqd_prune_empty_deps.
  destruct (eqs_is_empty (eds_eqs s)); [| split; assumption].
  split; [exact (eqs_empty_sound st) | exact (dep_empty_sound_of _ st Hd Hdm)].
Qed.

Definition eqd_join_hc (h : eq_hc_hooks) (s1 s2 : eq_domain_state) : eq_domain_state :=
  let eqs' := eqs_inter_hc h (eds_eqs s1) (eds_eqs s2) in
  let mod' :=
    if hc_fast_eq_zone h (eds_modified s1) (eds_modified s2) then eds_modified s1
    else hc_intern_zone h (z_join (eds_modified s1) (eds_modified s2)) in
  if eqs_is_empty eqs' then
    mk_eq_domain_state eqs_empty dep_empty mod' rev_empty
  else
    let dm' := dep_join_hc h (eds_deps s1) (eds_deps s2) in
    let rev' :=
      if hc_fast_eq_eqs h (eds_eqs s1) (eds_eqs s2) &&
         hc_fast_eq_dep h (eds_deps s1) (eds_deps s2)
      then eds_rev s1
      else rev_join_hc h eqs' (eds_rev s1) (eds_rev s2) in
    mk_eq_domain_state eqs' dm' mod' rev'.

Definition eqd_join (s1 s2 : eq_domain_state) : eq_domain_state :=
  eqd_join_hc eq_hc_default s1 s2.

Definition eqd_widen_hc (h : eq_hc_hooks) (s1 s2 : eq_domain_state) : eq_domain_state :=
  eqd_join_hc h s1 s2.

Definition eqd_widen (s1 s2 : eq_domain_state) : eq_domain_state :=
  eqd_join s1 s2.

Definition eqd_narrow_hc (h : eq_hc_hooks) (s1 s2 : eq_domain_state) : eq_domain_state :=
  let eqs' := eqs_union_hc h (eds_eqs s1) (eds_eqs s2) in
  let mod' :=
    if hc_fast_eq_zone h (eds_modified s1) (eds_modified s2) then eds_modified s1
    else hc_intern_zone h (z_narrow (eds_modified s1) (eds_modified s2)) in
  let rev' :=
    if hc_fast_eq_eqs h (eds_eqs s1) (eds_eqs s2) || eqs_is_empty (eds_eqs s2) then
      eds_rev s1
    else
      rev_add_from_eqs_hc h (eds_deps s1)
        (eqs_diff_for_union_hc h (eds_eqs s2) (eds_eqs s1)) (eds_rev s1) in
  mk_eq_domain_state eqs' (eds_deps s1) mod' rev'.

Definition eqd_narrow (s1 s2 : eq_domain_state) : eq_domain_state :=
  eqd_narrow_hc eq_hc_default s1 s2.

Definition eqd_concat_hc (h : eq_hc_hooks) (pre post : eq_domain_state) : eq_domain_state :=
  let pre_k := eqd_kill_zone_hc h KDeleted (eds_modified post) pre in
  let eqs' := eqs_union_hc h (eds_eqs pre_k) (eds_eqs post) in
  let mod' :=
    if hc_fast_eq_zone h (eds_modified pre) (eds_modified post) then eds_modified pre
    else hc_intern_zone h (z_join (eds_modified pre) (eds_modified post)) in
  if eqs_is_empty eqs' then
    mk_eq_domain_state eqs_empty dep_empty mod' rev_empty
  else
    let dm' := dep_join_hc h (eds_deps pre) (eds_deps post) in
    let rev' :=
      if hc_fast_eq_dep h (eds_deps pre) (eds_deps post) then
        rev_union_hc h (eds_rev pre_k) (eds_rev post)
      else
        rev_build_hc h eqs' dm' in
    mk_eq_domain_state eqs' dm' mod' rev'.

Definition eqd_concat (pre post : eq_domain_state) : eq_domain_state :=
  eqd_concat_hc eq_hc_default pre post.

(** --- Well-formedness and soundness of lattice operations --- *)

Theorem eqd_empty_wf : wf_eq_domain_state eqd_empty.
Proof.
  split; [exact eqs_empty_wf | split; [exact dep_empty_wf | split; [exact z_bottom_wf | exact (rev_empty_wf _)]]].
Qed.

Theorem eqd_empty_sound : forall st,
  dep_map_sound (eds_deps eqd_empty) st ->
  gamma_eq_domain eqd_empty st.
Proof.
  intros st Hdm. split; [exact (eqs_empty_sound st) | exact Hdm].
Qed.

Theorem eqd_top_wf : wf_eq_domain_state eqd_top.
Proof.
  split; [exact eqs_empty_wf | split; [exact dep_empty_wf | split; [exact z_top_wf | exact (rev_empty_wf _)]]].
Qed.

Theorem eqd_top_sound : forall st,
  dep_map_sound (eds_deps eqd_top) st ->
  gamma_eq_domain eqd_top st.
Proof.
  intros st Hdm. split; [exact (eqs_empty_sound st) | exact Hdm].
Qed.

Theorem eqd_is_included_hc_sound : forall h s1 s2 st,
  wf_hc_hooks h ->
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  eqd_is_included_hc h s1 s2 = true ->
  gamma_eq_domain s1 st ->
  dep_map_sound (eds_deps s2) st ->
  gamma_eq_domain s2 st.
Proof.
  intros h s1 s2 st (_ & Hfeq & Hvfeq & _) [Hwfe1 _] [Hwfe2 _] Hinc [Hge1 _] Hdm2.
  unfold eqd_is_included_hc in Hinc. apply andb_true_iff in Hinc as [Hsub _].
  split; [exact (eqs_subset_fast_sound _ _ _ _ st Hfeq Hvfeq Hwfe2 Hwfe1 Hsub Hge1) | exact Hdm2].
Qed.

Theorem eqd_is_included_sound : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  eqd_is_included s1 s2 = true ->
  gamma_eq_domain s1 st ->
  dep_map_sound (eds_deps s2) st ->
  gamma_eq_domain s2 st.
Proof.
  intros s1 s2 st. exact (eqd_is_included_hc_sound eq_hc_default s1 s2 st eq_hc_default_wf).
Qed.

Theorem eqd_is_included_hc_mod_sound : forall h s1 s2 b p,
  wf_hc_hooks h ->
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  eqd_is_included_hc h s1 s2 = true ->
  gamma_zone (eds_modified s1) b p ->
  gamma_zone (eds_modified s2) b p.
Proof.
  intros h s1 s2 b p (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfz) [_ [_ [Hwzm1 _]]] [_ [_ [Hwzm2 _]]] Hinc Hg.
  unfold eqd_is_included_hc in Hinc. apply andb_true_iff in Hinc as [_ Hzinc].
  apply orb_true_iff in Hzinc as [Hf | Hz].
  - apply Hfz in Hf. rewrite <- Hf. exact Hg.
  - exact (z_is_included_sound _ _ Hwzm1 Hwzm2 Hz b p Hg).
Qed.

Theorem eqd_is_included_mod_sound : forall s1 s2 b p,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  eqd_is_included s1 s2 = true ->
  gamma_zone (eds_modified s1) b p ->
  gamma_zone (eds_modified s2) b p.
Proof.
  intros s1 s2 b p. exact (eqd_is_included_hc_mod_sound eq_hc_default s1 s2 b p eq_hc_default_wf).
Qed.

Lemma dep_map_eq_of_pt_find : forall dm1 dm2,
  wf_dep_map dm1 -> wf_dep_map dm2 ->
  (forall k, pt_find k dm1 = pt_find k dm2) ->
  dm1 = dm2.
Proof.
  intros dm1 dm2 [Hwf1 _] [Hwf2 _] Hf. exact (wf_ptree_canonical dm1 dm2 Hwf1 Hwf2 Hf).
Qed.

Lemma dep_join_hc_self : forall h dm,
  wf_hc_hooks h -> wf_dep_map dm -> dep_join_hc h dm dm = dm.
Proof.
  intros h dm Hh [Hwf Hbk].
  pose proof Hh as (_ & _ & _ & Hintern & Hfeq & Hvfeq & _).
  apply wf_ptree_canonical; [exact (proj1 (dep_join_hc_wf h dm dm Hh (conj Hwf Hbk) (conj Hwf Hbk))) | exact Hwf |].
  intro k. unfold dep_join_hc.
  destruct (pt_inter_hc_spec (hc_intern_dep h) (hc_fast_eq_dep h) (hc_val_eq_dep h)
              (fun _ b1 b2 => dep_bucket_join_idem b1 b2)
              Hintern Hfeq Hvfeq (fun _ b => dep_bucket_join_idem_refl b)
              dm dm Hwf Hwf) as [_ Hfind].
  rewrite Hfind. destruct (pt_find k dm) as [b|]; [apply dep_bucket_join_idem_refl | reflexivity].
Qed.

Lemma eqs_inter_hc_self : forall h s,
  wf_hc_hooks h -> wf_eq_set s -> eqs_inter_hc h s s = s.
Proof.
  intros h s Hh Hwfs.
  pose proof Hh as (Hintern & Hfeq & Hvfeq & _).
  destruct Hwfs as [Hwf [Hbk Hcoh]].
  apply wf_ptree_canonical;
    [exact (proj1 (eqs_inter_hc_wf h s s Hh (conj Hwf (conj Hbk Hcoh)) (conj Hwf (conj Hbk Hcoh)))) | exact Hwf |].
  intro k. unfold eqs_inter_hc.
  destruct (pt_inter_hc_spec (hc_intern_eqs h) (hc_fast_eq_eqs h) (hc_val_eq_eqs h)
              (fun _ b1 b2 => eq_bucket_inter_idem b1 b2)
              Hintern Hfeq Hvfeq (fun _ b => eq_bucket_inter_idem_refl b)
              s s Hwf Hwf) as [_ Hfind].
  rewrite Hfind. destruct (pt_find k s) as [b|]; [apply eq_bucket_inter_idem_refl | reflexivity].
Qed.

Theorem eqd_join_hc_wf : forall h s1 s2,
  wf_hc_hooks h -> wf_eq_domain_state s1 -> wf_eq_domain_state s2 ->
  wf_eq_domain_state (eqd_join_hc h s1 s2).
Proof.
  intros h s1 s2 Hh [H1e [H1d [H1m H1r]]] [H2e [H2d [H2m H2r]]].
  pose proof Hh as (_ & Hfeq_e & _ & _ & Hfeq_d & _ & _ & _ & _ & Hiz & _).
  assert (Hmod : wf_zone (if hc_fast_eq_zone h (eds_modified s1) (eds_modified s2)
                          then eds_modified s1
                          else hc_intern_zone h (z_join (eds_modified s1) (eds_modified s2)))).
  { destruct (hc_fast_eq_zone h (eds_modified s1) (eds_modified s2));
      [exact H1m | rewrite Hiz; exact (z_join_wf _ _ H1m H2m)]. }
  unfold eqd_join_hc.
  destruct (eqs_is_empty (eqs_inter_hc h (eds_eqs s1) (eds_eqs s2))) eqn:Eemp; simpl.
  - split; [exact eqs_empty_wf | split; [exact dep_empty_wf | split; [exact Hmod | exact (rev_empty_wf _)]]].
  - split; [exact (eqs_inter_hc_wf h _ _ Hh H1e H2e)
           | split; [exact (dep_join_hc_wf h _ _ Hh H1d H2d)
                    | split; [exact Hmod |]]].
    destruct (hc_fast_eq_eqs h (eds_eqs s1) (eds_eqs s2) && hc_fast_eq_dep h (eds_deps s1) (eds_deps s2)) eqn:Esame.
    + apply andb_true_iff in Esame as [Heq_e Heq_d].
      assert (Ee : eds_eqs s1 = eds_eqs s2)
        by (apply wf_ptree_canonical; [exact (proj1 H1e) | exact (proj1 H2e) | exact (Hfeq_e _ _ Heq_e)]).
      assert (Ed : eds_deps s1 = eds_deps s2)
        by (apply dep_map_eq_of_pt_find; [exact H1d | exact H2d | exact (Hfeq_d _ _ Heq_d)]).
      rewrite <- Ee, <- Ed, (eqs_inter_hc_self h _ Hh H1e), (dep_join_hc_self h _ Hh H1d).
      exact H1r.
    + exact (rev_join_hc_wf h _ _ _ _ _ _ Hh H1e H2e H1d H2d H1r H2r).
Qed.

Theorem eqd_join_wf : forall s1 s2,
  wf_eq_domain_state s1 -> wf_eq_domain_state s2 -> wf_eq_domain_state (eqd_join s1 s2).
Proof.
  intros s1 s2. exact (eqd_join_hc_wf eq_hc_default s1 s2 eq_hc_default_wf).
Qed.

Theorem eqd_join_hc_sound_l : forall h s1 s2 st,
  wf_hc_hooks h ->
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain (eqd_join_hc h s1 s2) st.
Proof.
  intros h s1 s2 st Hh [H1e [H1d _]] [H2e [H2d _]] [Hg1 Hd1].
  unfold eqd_join_hc. destruct (eqs_is_empty (eqs_inter_hc h (eds_eqs s1) (eds_eqs s2))).
  - split; [exact (eqs_empty_sound st) | exact (dep_empty_sound_of _ st H1d Hd1)].
  - split; [exact (eqs_inter_hc_sound_l h _ _ st Hh H1e H2e Hg1)
           | exact (dep_join_hc_sound_l h _ _ st Hh H1d H2d Hd1)].
Qed.

Theorem eqd_join_sound_l : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain (eqd_join s1 s2) st.
Proof.
  intros s1 s2 st. exact (eqd_join_hc_sound_l eq_hc_default s1 s2 st eq_hc_default_wf).
Qed.

Theorem eqd_join_hc_sound_r : forall h s1 s2 st,
  wf_hc_hooks h ->
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (eqd_join_hc h s1 s2) st.
Proof.
  intros h s1 s2 st Hh [H1e [H1d _]] [H2e [H2d _]] [Hg2 Hd2].
  unfold eqd_join_hc. destruct (eqs_is_empty (eqs_inter_hc h (eds_eqs s1) (eds_eqs s2))).
  - split; [exact (eqs_empty_sound st) | exact (dep_empty_sound_of _ st H2d Hd2)].
  - split; [exact (eqs_inter_hc_sound_r h _ _ st Hh H1e H2e Hg2)
           | exact (dep_join_hc_sound_r h _ _ st Hh H1d H2d Hd2)].
Qed.

Theorem eqd_join_sound_r : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (eqd_join s1 s2) st.
Proof.
  intros s1 s2 st. exact (eqd_join_hc_sound_r eq_hc_default s1 s2 st eq_hc_default_wf).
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

Lemma eqs_union_hc_in_either : forall h s1 s2 e c,
  wf_hc_hooks h ->
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  eqs_find e (eqs_union_hc h s1 s2) = Some c ->
  (exists c1, eqs_find e s1 = Some c1) \/ (exists c2, eqs_find e s2 = Some c2).
Proof.
  intros h s1 s2 e c Hh Hwf1 Hwf2 Hf. unfold eqs_union_hc in Hf.
  destruct (hc_fast_eq_eqs h s1 s2); [right; exists c; exact Hf |].
  destruct (eqs_is_empty s1); [right; exists c; exact Hf |].
  destruct (eqs_is_empty s2); [left; exists c; exact Hf |].
  destruct (eqs_diff_for_union_hc_spec h s1 s2 Hh Hwf1 Hwf2) as [Hwfd Hfindd].
  rewrite pt_fold_to_list in Hf.
  assert (Hadd_in : forall c0 acc x cx,
    wf_eq_class c0 -> wf_eq_set acc ->
    eqs_find x (eqs_add_class_hc h c0 acc) = Some cx ->
    In x c0 \/ exists ca, eqs_find x acc = Some ca).
  { intros c0 acc x cx Hwfc0 Hwfa Hfx. unfold eqs_add_class_hc in Hfx.
    destruct (eqs_collect_merged_spec c0 acc c0 Hwfa Hwfc0) as [Hwfm Hinm].
    destruct (eqs_put_class_hc_spec (hc_intern_eqs h) _ _ acc (proj1 Hh)
                (conj (proj1 Hwfa) (proj1 (proj2 Hwfa))) Hwfm (fun y H => H)) as [_ Hfind'].
    rewrite Hfind' in Hfx.
    destruct (existsb (sym_expr_eqb x) (eqs_collect_merged c0 acc c0)) eqn:Ex.
    - apply existsb_sym_expr_eqb_iff in Ex. apply Hinm in Ex as [Hxc0 | [y [cy [_ [Hfy Hxcy]]]]].
      + left. exact Hxc0.
      + right. exists cy. exact (wf_eq_set_coherent acc y cy x Hwfa Hfy Hxcy).
    - right. exists cx. exact Hfx. }
  assert (Hbuck : forall b acc,
    wf_eq_set acc ->
    (forall y cy, In (y, cy) b -> wf_eq_class cy /\ forall z, In z cy -> exists cz, eqs_find z s1 = Some cz) ->
    forall x cx, eqs_find x (fold_left (fun a ec => match ec with (y, cy) => match cy with h0 :: _ => if sym_expr_eqb y h0 then eqs_add_class_hc h cy a else a | [] => a end end) b acc) = Some cx ->
    (exists c1, eqs_find x s1 = Some c1) \/ (exists ca, eqs_find x acc = Some ca)).
  { induction b as [| [y cy] r IH]; intros acc Hwfa Hall x cx Hfx; simpl in Hfx; [right; exists cx; exact Hfx |].
    destruct cy as [| h0 t];
      [exact (IH acc Hwfa (fun z cz H => Hall z cz (or_intror H)) x cx Hfx) |].
    destruct (sym_expr_eqb y h0).
    - destruct (Hall y (h0 :: t) (or_introl eq_refl)) as [Hwfc0 Hin1].
      destruct (IH _ (eqs_add_class_hc_wf h (h0 :: t) acc Hh Hwfc0 Hwfa)
                  (fun z cz H => Hall z cz (or_intror H)) x cx Hfx) as [H1 | [ca Hca]];
        [left; exact H1 |].
      destruct (Hadd_in (h0 :: t) acc x ca Hwfc0 Hwfa Hca) as [Hx0 | Hacc];
        [left; exact (Hin1 x Hx0) | right; exact Hacc].
    - exact (IH acc Hwfa (fun z cz H => Hall z cz (or_intror H)) x cx Hfx). }
  assert (Hlist : forall (l : list (Z * eq_bucket)) acc,
    wf_eq_set acc ->
    (forall k b y cy, In (k, b) l -> In (y, cy) b -> wf_eq_class cy /\ forall z, In z cy -> exists cz, eqs_find z s1 = Some cz) ->
    forall x cx, eqs_find x (fold_left (fun a kv => fold_left (fun a0 ec => match ec with (y, cy) => match cy with h0 :: _ => if sym_expr_eqb y h0 then eqs_add_class_hc h cy a0 else a0 | [] => a0 end end) (snd kv) a) l acc) = Some cx ->
    (exists c1, eqs_find x s1 = Some c1) \/ (exists ca, eqs_find x acc = Some ca)).
  { induction l as [| [k b] r IH]; intros acc Hwfa Hall x cx Hfx; simpl in Hfx; [right; exists cx; exact Hfx |].
    pose proof (fold_eqs_add_bucket_wf h b acc Hh Hwfa (fun y cy H => proj1 (Hall k b y cy (or_introl eq_refl) H))) as Hwf_mid.
    destruct (IH _ Hwf_mid (fun k' b' y cy H Hy => Hall k' b' y cy (or_intror H) Hy) x cx Hfx) as [H1 | [cm Hcm]];
      [left; exact H1 |].
    exact (Hbuck b acc Hwfa (fun y cy H => Hall k b y cy (or_introl eq_refl) H) x cm Hcm). }
  refine (Hlist (pt_to_list (eqs_diff_for_union_hc h s1 s2)) s2 Hwf2 _ e c Hf).
  intros k b y cy Hin Hy.
  apply (pt_to_list_In_iff _ Hwfd) in Hin. rewrite Hfindd in Hin.
  destruct (pt_find k s1) as [b1|] eqn:Ep1; [| discriminate].
  destruct Hwf1 as [_ [Hbk1 Hcoh1]].
  destruct (Hbk1 k b1 Ep1) as [_ [Hsb1 Hall1]].
  assert (Hb1 : b1 = b).
  { destruct (pt_find k s2) as [b2|]; [destruct (eq_bucket_eqb b1 b2); [discriminate | congruence] | congruence]. }
  subst b1. destruct (Hall1 y cy Hy) as [Hk [Hwfc _]].
  split; [exact Hwfc |].
  intros z Hz. exists cy.
  assert (Hfy : eqs_find y s1 = Some cy) by (unfold eqs_find; rewrite Hk, Ep1; apply (alist_find_In_iff b y cy Hsb1); exact Hy).
  exact (Hcoh1 y cy Hfy z Hz).
Qed.

Theorem eqd_narrow_hc_wf : forall h s1 s2,
  wf_hc_hooks h -> wf_eq_domain_state s1 -> wf_eq_domain_state s2 ->
  wf_eq_domain_state (eqd_narrow_hc h s1 s2).
Proof.
  intros h s1 s2 Hh [H1e [H1d [H1m H1r]]] [H2e [_ [H2m _]]].
  pose proof Hh as (_ & Hfeq_e & _ & _ & _ & _ & _ & _ & _ & Hiz & _).
  unfold eqd_narrow_hc. simpl.
  split; [exact (eqs_union_hc_wf h _ _ Hh H1e H2e) | split; [exact H1d | split]].
  - destruct (hc_fast_eq_zone h (eds_modified s1) (eds_modified s2));
      [exact H1m | rewrite Hiz; exact (z_narrow_wf _ _ H1m H2m)].
  - destruct (hc_fast_eq_eqs h (eds_eqs s1) (eds_eqs s2) || eqs_is_empty (eds_eqs s2)) eqn:Esame.
    + apply orb_true_iff in Esame as [Heq_e | Eemp].
      * assert (Ee : eds_eqs s1 = eds_eqs s2)
          by (apply wf_ptree_canonical; [exact (proj1 H1e) | exact (proj1 H2e) | exact (Hfeq_e _ _ Heq_e)]).
        destruct H1r as [Hpt [Htop [Hall Hcov]]]. split; [exact Hpt | split; [exact Htop | split; [exact Hall |]]].
        intros e c Hf. destruct (eqs_union_hc_in_either h _ _ e c Hh H1e H2e Hf) as [[c1 Hf1] | [c2 Hf2]];
          [exact (Hcov e c1 Hf1) | rewrite <- Ee in Hf2; exact (Hcov e c2 Hf2)].
      * apply eqs_is_empty_iff in Eemp.
        destruct H1r as [Hpt [Htop [Hall Hcov]]]. split; [exact Hpt | split; [exact Htop | split; [exact Hall |]]].
        intros e c Hf. destruct (eqs_union_hc_in_either h _ _ e c Hh H1e H2e Hf) as [[c1 Hf1] | [c2 Hf2]];
          [exact (Hcov e c1 Hf1) | rewrite Eemp in Hf2; unfold eqs_find, eqs_empty in Hf2; rewrite pt_find_empty in Hf2; discriminate].
    + destruct (eqs_diff_for_union_hc_spec h (eds_eqs s2) (eds_eqs s1) Hh H2e H1e) as [Hwfd Hfindd].
      destruct H1r as [Hpt1 [Htop1 [Hall1 Hcov1]]].
      destruct (rev_add_from_eqs_hc_spec h (eds_deps s1) _ (eds_rev s1) Hh Hwfd (conj Hpt1 (conj Htop1 Hall1)))
        as [[Hpt' [Htop' Hall']] [Hptop' [Hpbase' Hcov_d]]].
      split; [exact Hpt' | split; [exact Htop' | split; [exact Hall' |]]].
      intros e c Hf. simpl.
      destruct (eqs_union_hc_in_either h _ _ e c Hh H1e H2e Hf) as [[c1 Hf1] | [c2 Hf2]].
      * destruct (Hcov1 e c1 Hf1) as [Ht | Hb]; [left; exact (Hptop' e Ht) |].
        right. destruct (z_get_bases (expr_deps (eds_deps s1) e)) as [| bs]; [contradiction |].
        intros b Hinb. destruct (Hb b Hinb) as [l [Hfl Hel]].
        destruct (Hpbase' b l Hfl) as [l' [Hfl' Hsub]].
        exists l'. split; [exact Hfl' | exact (Hsub e Hel)].
      * unfold eqs_find in Hf2.
        destruct (pt_find (sym_expr_hash e) (eds_eqs s2)) as [b2|] eqn:Ep2; [| discriminate].
        pose proof (Hfindd (sym_expr_hash e)) as Hd. rewrite Ep2 in Hd.
        destruct (pt_find (sym_expr_hash e) (eds_eqs s1)) as [b1|] eqn:Ep1.
        -- destruct (eq_bucket_eqb b2 b1) eqn:Eb.
           ++ apply eq_bucket_eqb_eq in Eb. subst b2.
              assert (Hf1 : eqs_find e (eds_eqs s1) = Some c2) by (unfold eqs_find; rewrite Ep1; exact Hf2).
              destruct (Hcov1 e c2 Hf1) as [Ht | Hb]; [left; exact (Hptop' e Ht) |].
              right. destruct (z_get_bases (expr_deps (eds_deps s1) e)) as [| bs]; [contradiction |].
              intros b Hinb. destruct (Hb b Hinb) as [l [Hfl Hel]].
              destruct (Hpbase' b l Hfl) as [l' [Hfl' Hsub]].
              exists l'. split; [exact Hfl' | exact (Hsub e Hel)].
           ++ destruct H2e as [_ [Hbk2 _]]. destruct (Hbk2 _ b2 Ep2) as [_ [Hsb2 _]].
              apply (alist_find_In_iff b2 e c2 Hsb2) in Hf2.
              exact (Hcov_d (sym_expr_hash e) b2 e c2 Hd Hf2).
        -- destruct H2e as [_ [Hbk2 _]]. destruct (Hbk2 _ b2 Ep2) as [_ [Hsb2 _]].
           apply (alist_find_In_iff b2 e c2 Hsb2) in Hf2.
           exact (Hcov_d (sym_expr_hash e) b2 e c2 Hd Hf2).
Qed.

Theorem eqd_narrow_wf : forall s1 s2,
  wf_eq_domain_state s1 -> wf_eq_domain_state s2 -> wf_eq_domain_state (eqd_narrow s1 s2).
Proof.
  intros s1 s2. exact (eqd_narrow_hc_wf eq_hc_default s1 s2 eq_hc_default_wf).
Qed.

Theorem eqd_narrow_hc_sound : forall h s1 s2 st,
  wf_hc_hooks h ->
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (eqd_narrow_hc h s1 s2) st.
Proof.
  intros h s1 s2 st Hh [H1e _] [H2e _] [Hg1 Hd1] [Hg2 _].
  split; [exact (eqs_union_hc_sound h _ _ st Hh H1e H2e Hg1 Hg2) | exact Hd1].
Qed.

Theorem eqd_narrow_sound : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (eqd_narrow s1 s2) st.
Proof.
  intros s1 s2 st. exact (eqd_narrow_hc_sound eq_hc_default s1 s2 st eq_hc_default_wf).
Qed.

Theorem eqd_concat_hc_wf : forall h pre post,
  wf_hc_hooks h -> wf_eq_domain_state pre -> wf_eq_domain_state post ->
  wf_eq_domain_state (eqd_concat_hc h pre post).
Proof.
  intros h pre post Hh Hpre Hpost.
  pose proof Hh as (_ & _ & _ & _ & Hfeq_d & _ & _ & _ & _ & Hiz & _).
  destruct Hpre as [Hpe [Hpd [Hpm Hpr]]].
  destruct Hpost as [Hqe [Hqd [Hqm Hqr]]].
  pose proof (eqd_kill_zone_hc_wf h KDeleted (eds_modified post) pre Hh
                (conj Hpe (conj Hpd (conj Hpm Hpr))) Hqm) as [Hke [Hkd [_ Hkr]]].
  assert (Hdeq : eds_deps (eqd_kill_zone_hc h KDeleted (eds_modified post) pre) = eds_deps pre).
  { unfold eqd_kill_zone_hc. destruct (eqs_is_empty (eds_eqs pre)); [reflexivity |].
    destruct (eds_modified post) as [[| bs] o | m]; [reflexivity | |];
      destruct (kill_bases_hc _ _ _ _ _ _); reflexivity. }
  assert (Hmod : wf_zone (if hc_fast_eq_zone h (eds_modified pre) (eds_modified post)
                          then eds_modified pre
                          else hc_intern_zone h (z_join (eds_modified pre) (eds_modified post)))).
  { destruct (hc_fast_eq_zone h (eds_modified pre) (eds_modified post));
      [exact Hpm | rewrite Hiz; exact (z_join_wf _ _ Hpm Hqm)]. }
  unfold eqd_concat_hc.
  destruct (eqs_is_empty (eqs_union_hc h _ (eds_eqs post))) eqn:Eemp; simpl.
  - split; [exact eqs_empty_wf | split; [exact dep_empty_wf | split; [exact Hmod | exact (rev_empty_wf _)]]].
  - pose proof (eqs_union_hc_wf h _ _ Hh Hke Hqe) as Hwu.
    pose proof (dep_join_hc_wf h _ _ Hh Hpd Hqd) as Hwd.
    split; [exact Hwu | split; [exact Hwd | split; [exact Hmod |]]].
    destruct (hc_fast_eq_dep h (eds_deps pre) (eds_deps post)) eqn:Ed.
    + assert (Hed : eds_deps pre = eds_deps post)
        by (apply dep_map_eq_of_pt_find; [exact Hpd | exact Hqd | exact (Hfeq_d _ _ Ed)]).
      rewrite <- Hed, (dep_join_hc_self h _ Hh Hpd).
      rewrite Hdeq in Hkr. rewrite <- Hed in Hqr.
      destruct Hkr as [Hpt1 [Htop1 [Hall1 Hcov1]]].
      destruct Hqr as [Hpt2 [Htop2 [Hall2 Hcov2]]].
      destruct (rev_union_hc_spec h _ (eds_rev post) Hh
                  (conj Hpt1 (conj Htop1 Hall1)) (conj Hpt2 (conj Htop2 Hall2)))
        as [[Hpt' [Htop' Hall']] [Hptop' Hpbase']].
      split; [exact Hpt' | split; [exact Htop' | split; [exact Hall' |]]].
      intros e c Hf. simpl.
      destruct (eqs_union_hc_in_either h _ _ e c Hh Hke Hqe Hf) as [[c1 Hf1] | [c2 Hf2]].
      * destruct (Hcov1 e c1 Hf1) as [Ht | Hb]; [left; exact (Hptop' e (or_introl Ht)) |].
        right. destruct (z_get_bases (expr_deps (eds_deps pre) e)) as [| bs]; [contradiction |].
        intros b Hinb. destruct (Hb b Hinb) as [l [Hfl Hel]].
        exact (Hpbase' b l e (or_introl Hfl) Hel).
      * destruct (Hcov2 e c2 Hf2) as [Ht | Hb]; [left; exact (Hptop' e (or_intror Ht)) |].
        right. destruct (z_get_bases (expr_deps (eds_deps pre) e)) as [| bs]; [contradiction |].
        intros b Hinb. destruct (Hb b Hinb) as [l [Hfl Hel]].
        exact (Hpbase' b l e (or_intror Hfl) Hel).
    + exact (rev_build_hc_wf h _ _ Hh Hwu).
Qed.

Theorem eqd_concat_wf : forall pre post,
  wf_eq_domain_state pre -> wf_eq_domain_state post -> wf_eq_domain_state (eqd_concat pre post).
Proof.
  intros pre post. exact (eqd_concat_hc_wf eq_hc_default pre post eq_hc_default_wf).
Qed.

Theorem eqd_concat_hc_sound : forall h pre post st_pre st_post,
  wf_hc_hooks h ->
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  gamma_eq_domain pre st_pre ->
  gamma_eq_domain post st_post ->
  cstate_agree_outside (eds_modified post) st_pre st_post ->
  gamma_eq_domain (eqd_concat_hc h pre post) st_post.
Proof.
  intros h pre post st_pre st_post Hh Hpre Hpost [Hgpre Hdpre] [Hgpost Hdpost] Hagree.
  destruct Hpost as [Hqe [Hqd [Hqm Hqr]]].
  pose proof (eqd_kill_zone_hc_wf h KDeleted (eds_modified post) pre Hh Hpre Hqm) as [Hke _].
  assert (Hkg : gamma_eq_set (eds_eqs (eqd_kill_zone_hc h KDeleted (eds_modified post) pre)) st_post).
  { intros e c' Hf e1 e2 He1 He2.
    destruct (eqd_kill_zone_hc_survive_spec h KDeleted (eds_modified post) pre Hh Hpre Hqm e c' Hf)
      as [[c [Hfc Hsub]] Hdisj].
    destruct Hpre as [_ [Hpd _]].
    rewrite <- (eval_sym_expr_frame _ st_pre st_post (eds_modified post) e1 Hpd Hdpre Hagree (Hdisj e1 He1)).
    rewrite <- (eval_sym_expr_frame _ st_pre st_post (eds_modified post) e2 Hpd Hdpre Hagree (Hdisj e2 He2)).
    exact (Hgpre e c Hfc e1 e2 (Hsub e1 He1) (Hsub e2 He2)). }
  destruct Hpre as [_ [Hpd _]].
  unfold eqd_concat_hc. destruct (eqs_is_empty (eqs_union_hc h _ (eds_eqs post))).
  - split; [exact (eqs_empty_sound st_post) | exact (dep_empty_sound_of _ st_post Hqd Hdpost)].
  - split.
    + exact (eqs_union_hc_sound h _ _ st_post Hh Hke Hqe Hkg Hgpost).
    + exact (dep_join_hc_sound_r h _ _ st_post Hh Hpd Hqd Hdpost).
Qed.

Theorem eqd_concat_sound : forall pre post st_pre st_post,
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  gamma_eq_domain pre st_pre ->
  gamma_eq_domain post st_post ->
  cstate_agree_outside (eds_modified post) st_pre st_post ->
  gamma_eq_domain (eqd_concat pre post) st_post.
Proof.
  intros pre post st_pre st_post. exact (eqd_concat_hc_sound eq_hc_default pre post st_pre st_post eq_hc_default_wf).
Qed.

(** ========================================================================= *)
(** Section 3: Transfer and query operations                                  *)
(** ========================================================================= *)

(** Incremental dependency registration with O(log N) fast path when the
    lvalue's footprint is unchanged, newly added, or shrinks. *)
Definition eqd_add_dep_hc (h : eq_hc_hooks) (lv : sym_expr) (z : zone)
  (s : eq_domain_state) : eq_domain_state :=
  let z' := hc_intern_zone h z in
  match dep_find lv (eds_deps s) with
  | Some z_old =>
      if hc_fast_eq_zone h z_old z' || zone_eqb z_old z' then s
      else
        let dm' := dep_add_hc (hc_intern_dep h) lv z' (eds_deps s) in
        if z_is_included z' z_old then
          mk_eq_domain_state (eds_eqs s) dm' (eds_modified s) (eds_rev s)
        else
          let rev' := if eqs_is_empty (eds_eqs s) then rev_empty else rev_build_hc h (eds_eqs s) dm' in
          mk_eq_domain_state (eds_eqs s) dm' (eds_modified s) rev'
  | None =>
      let dm' := dep_add_hc (hc_intern_dep h) lv z' (eds_deps s) in
      mk_eq_domain_state (eds_eqs s) dm' (eds_modified s) (eds_rev s)
  end.

Definition eqd_add_dep (lv : sym_expr) (z : zone) (s : eq_domain_state) : eq_domain_state :=
  eqd_add_dep_hc eq_hc_default lv z s.

Theorem eqd_add_dep_hc_wf : forall h lv z s,
  wf_hc_hooks h -> wf_zone z -> wf_eq_domain_state s ->
  wf_eq_domain_state (eqd_add_dep_hc h lv z s).
Proof.
  intros h lv z s Hh Hwz [He [Hd [Hm Hr]]].
  pose proof Hh as (_ & _ & _ & Hintern_d & _ & _ & _ & _ & _ & Hiz & _).
  unfold eqd_add_dep_hc. rewrite Hiz.
  destruct (dep_find lv (eds_deps s)) as [z_old|] eqn:Ef.
  - destruct (hc_fast_eq_zone h z_old z || zone_eqb z_old z);
      [split; [exact He | split; [exact Hd | split; [exact Hm | exact Hr]]] |].
    pose proof (dep_add_hc_wf (hc_intern_dep h) lv z (eds_deps s) Hintern_d Hwz Hd) as Hd'.
    destruct (z_is_included z z_old) eqn:Einc.
    + split; [exact He | split; [exact Hd' | split; [exact Hm |]]].
      split; [exact (proj1 Hr) | split; [exact (proj1 (proj2 Hr)) | split; [exact (proj1 (proj2 (proj2 Hr))) |]]].
      intros e c Hfe. simpl in Hfe |- *. destruct Hr as [_ [_ [_ Hcov]]].
        destruct (Hcov e c Hfe) as [Ht | Hb]; [left; exact Ht |].
        right. destruct (z_get_bases (expr_deps (eds_deps s) e)) as [| bs] eqn:Ebs; [contradiction |].
        assert (Hsh : forall k zk, dep_find k (eds_deps s) = Some zk ->
                  exists zk', dep_find k (dep_add_hc (hc_intern_dep h) lv z (eds_deps s)) = Some zk' /\
                              forall b p, gamma_zone zk' b p -> gamma_zone zk b p).
        { intros k zk Hfk. rewrite (dep_find_add_hc _ lv z (eds_deps s) k Hintern_d Hd).
          destruct (sym_expr_eqb k lv) eqn:Ek.
          - apply sym_expr_eqb_eq in Ek. subst k. rewrite Ef in Hfk. inversion Hfk; subst zk.
            exists z. split; [reflexivity |].
            exact (z_is_included_sound z z_old Hwz (dep_find_wf _ _ _ Hd Ef) Einc).
          - exists zk. split; [exact Hfk | intros b p Hg; exact Hg]. }
        destruct (expr_deps_shrink_bases (eds_deps s) _ e Hd Hd' Hsh bs Ebs) as [bs' [Ebs' Hsub']].
        rewrite Ebs'. intros b Hinb. exact (Hb b (Hsub' b Hinb)).
    + split; [exact He | split; [exact Hd' | split; [exact Hm |]]].
      destruct (eqs_is_empty (eds_eqs s)) eqn:Eemp;
        [apply eqs_is_empty_iff in Eemp; rewrite Eemp; exact (rev_empty_wf _)
        | exact (rev_build_hc_wf h _ _ Hh He)].
  - pose proof (dep_add_hc_wf (hc_intern_dep h) lv z (eds_deps s) Hintern_d Hwz Hd) as Hd'.
    split; [exact He | split; [exact Hd' | split; [exact Hm |]]].
    split; [exact (proj1 Hr) | split; [exact (proj1 (proj2 Hr)) | split; [exact (proj1 (proj2 (proj2 Hr))) |]]].
    intros e c Hfe. simpl in Hfe |- *. destruct Hr as [_ [_ [_ Hcov]]].
      destruct (Hcov e c Hfe) as [Ht | Hb]; [left; exact Ht |].
      right. destruct (z_get_bases (expr_deps (eds_deps s) e)) as [| bs] eqn:Ebs; [contradiction |].
      assert (Hsh : forall k zk, dep_find k (eds_deps s) = Some zk ->
                exists zk', dep_find k (dep_add_hc (hc_intern_dep h) lv z (eds_deps s)) = Some zk' /\
                            forall b p, gamma_zone zk' b p -> gamma_zone zk b p).
      { intros k zk Hfk. rewrite (dep_find_add_hc _ lv z (eds_deps s) k Hintern_d Hd).
        destruct (sym_expr_eqb k lv) eqn:Ek;
          [apply sym_expr_eqb_eq in Ek; subst k; congruence | exists zk; split; [exact Hfk | intros b p H; exact H]]. }
      destruct (expr_deps_shrink_bases (eds_deps s) _ e Hd Hd' Hsh bs Ebs) as [bs' [Ebs' Hsub']].
      rewrite Ebs'. intros b Hinb. exact (Hb b (Hsub' b Hinb)).
Qed.

Theorem eqd_add_dep_hc_sound : forall h lv z s st,
  wf_hc_hooks h ->
  gamma_eq_set (eds_eqs s) st ->
  dep_map_sound (eds_deps (eqd_add_dep_hc h lv z s)) st ->
  gamma_eq_domain (eqd_add_dep_hc h lv z s) st.
Proof.
  intros h lv z s st _ Hge Hdm'.
  assert (Heq : eds_eqs (eqd_add_dep_hc h lv z s) = eds_eqs s).
  { unfold eqd_add_dep_hc. destruct (dep_find lv (eds_deps s)); [| reflexivity].
    destruct (hc_fast_eq_zone h z0 (hc_intern_zone h z) || zone_eqb z0 (hc_intern_zone h z)); [reflexivity |].
    destruct (z_is_included (hc_intern_zone h z) z0); reflexivity. }
  split; [rewrite Heq; exact Hge | exact Hdm'].
Qed.

(** Helper: unite [e1] and [e2] into [eqs] and incrementally index them in [rev]. *)
Definition eqd_unite_state_hc (h : eq_hc_hooks) (e1 e2 : sym_expr) (s : eq_domain_state)
  : eq_domain_state :=
  if sym_expr_eqb e1 e2 then s
  else
    let eqs' := eqs_unite_hc h e1 e2 (eds_eqs s) in
    let rev' := rev_add_expr_hc h (eds_deps s) e1 (rev_add_expr_hc h (eds_deps s) e2 (eds_rev s)) in
    mk_eq_domain_state eqs' (eds_deps s) (eds_modified s) rev'.

Lemma eqd_unite_state_hc_wf : forall h e1 e2 s,
  wf_hc_hooks h -> wf_eq_domain_state s -> wf_eq_domain_state (eqd_unite_state_hc h e1 e2 s).
Proof.
  intros h e1 e2 s Hh [He [Hd [Hm Hr]]]. unfold eqd_unite_state_hc.
  destruct (sym_expr_eqb e1 e2);
    [split; [exact He | split; [exact Hd | split; [exact Hm | exact Hr]]] |].
  split; [exact (eqs_unite_hc_wf h e1 e2 _ Hh He) | split; [exact Hd | split; [exact Hm |]]].
  destruct Hr as [Hpt [Htop [Hall Hcov]]].
  destruct (rev_add_expr_hc_spec h (eds_deps s) e2 (eds_rev s) Hh (conj Hpt (conj Htop Hall)))
    as [Hwf1 [Htop1 [Hbase1 Hcov_e2]]].
  destruct (rev_add_expr_hc_spec h (eds_deps s) e1 _ Hh Hwf1)
    as [[Hpt2 [Htop2 Hall2]] [Htop2' [Hbase2 Hcov_e1]]].
  split; [exact Hpt2 | split; [exact Htop2 | split; [exact Hall2 |]]].
  intros x cx Hfx. simpl. unfold eqs_unite_hc in Hfx.
  destruct (eq_pair e1 e2) as [| c] eqn:Ep.
  - destruct (Hcov x cx Hfx) as [Ht | Hb]; [left; exact (Htop2' x (Htop1 x Ht)) |].
    right. destruct (z_get_bases (expr_deps (eds_deps s) x)) as [| bs]; [contradiction |].
    intros b Hinb. destruct (Hb b Hinb) as [l [Hfl Hxl]].
    destruct (Hbase1 b l Hfl) as [l1 [Hf1 Hsub1]].
    destruct (Hbase2 b l1 Hf1) as [l2 [Hf2 Hsub2]].
    exists l2. split; [exact Hf2 | exact (Hsub2 x (Hsub1 x Hxl))].
  - assert (Hcases : x = e1 \/ x = e2 \/ exists c0, eqs_find x (eds_eqs s) = Some c0).
    { assert (Hadd : eqs_find x (eqs_add_class_hc h c (eds_eqs s)) = Some cx ->
                x = e1 \/ x = e2 \/ exists c0, eqs_find x (eds_eqs s) = Some c0).
      { intro Hfa. unfold eqs_add_class_hc in Hfa.
        destruct (eqs_collect_merged_spec c (eds_eqs s) c He (eq_pair_wf e1 e2 c Ep)) as [Hwfm Hinm].
        destruct (eqs_put_class_hc_spec (hc_intern_eqs h) _ _ (eds_eqs s) (proj1 Hh)
                    (conj (proj1 He) (proj1 (proj2 He))) Hwfm (fun y H => H)) as [_ Hfind'].
        rewrite Hfind' in Hfa.
        destruct (existsb (sym_expr_eqb x) (eqs_collect_merged c (eds_eqs s) c)) eqn:Ex.
        - apply existsb_sym_expr_eqb_iff in Ex. apply Hinm in Ex as [Hxc | [y [cy [_ [Hfy Hxcy]]]]].
          + apply (eq_pair_in e1 e2 c x Ep) in Hxc as [H | H]; auto.
          + right. right. exists cy. exact (wf_eq_set_coherent (eds_eqs s) y cy x He Hfy Hxcy).
        - right. right. exists cx. exact Hfa. }
      destruct (eqs_find e1 (eds_eqs s)) as [c1|];
        [destruct (eq_mem e2 c1); [right; right; exists cx; exact Hfx | exact (Hadd Hfx)]
        | exact (Hadd Hfx)]. }
    destruct Hcases as [Hx1 | [Hx2 | [c0 Hfx0]]].
    + subst x. exact Hcov_e1.
    + subst x. destruct Hcov_e2 as [Ht | Hb]; [left; exact (Htop2' e2 Ht) |].
      right. destruct (z_get_bases (expr_deps (eds_deps s) e2)) as [| bs]; [contradiction |].
      intros b Hinb. destruct (Hb b Hinb) as [l1 [Hf1 He2]].
      destruct (Hbase2 b l1 Hf1) as [l2 [Hf2 Hsub2]].
      exists l2. split; [exact Hf2 | exact (Hsub2 e2 He2)].
    + destruct (Hcov x c0 Hfx0) as [Ht | Hb]; [left; exact (Htop2' x (Htop1 x Ht)) |].
      right. destruct (z_get_bases (expr_deps (eds_deps s) x)) as [| bs]; [contradiction |].
      intros b Hinb. destruct (Hb b Hinb) as [l [Hfl Hxl]].
      destruct (Hbase1 b l Hfl) as [l1 [Hf1 Hsub1]].
      destruct (Hbase2 b l1 Hf1) as [l2 [Hf2 Hsub2]].
      exists l2. split; [exact Hf2 | exact (Hsub2 x (Hsub1 x Hxl))].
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

Definition eqd_assign_hc (h : eq_hc_hooks) (lv e : sym_expr) (write_zone : zone)
  (s : eq_domain_state) : eq_domain_state :=
  let s_killed := eqd_kill_zone_hc h KModified write_zone s in
  let dm := eds_deps s in
  let can_unite :=
    is_lval lv &&
    negb (expr_is_volatile lv) &&
    negb (expr_is_volatile e) &&
    scalar_ty_eqb (expr_ty lv) (expr_ty e) &&
    negb (z_intersects (expr_deps dm e) write_zone) &&
    negb (z_intersects (lval_indirect_deps dm lv) write_zone) in
  if can_unite then eqd_unite_state_hc h lv e s_killed else s_killed.

Definition eqd_assign (lv e : sym_expr) (write_zone : zone) (s : eq_domain_state)
  : eq_domain_state :=
  eqd_assign_hc eq_hc_default lv e write_zone s.

Theorem eqd_assign_hc_wf : forall h lv e wz s,
  wf_hc_hooks h -> wf_eq_domain_state s -> wf_zone wz ->
  wf_eq_domain_state (eqd_assign_hc h lv e wz s).
Proof.
  intros h lv e wz s Hh Hwfs Hwz.
  pose proof (eqd_kill_zone_hc_wf h KModified wz s Hh Hwfs Hwz) as Hwfk.
  unfold eqd_assign_hc. destruct (_ && _ && _ && _ && _ && _);
    [exact (eqd_unite_state_hc_wf h lv e _ Hh Hwfk) | exact Hwfk].
Qed.

Theorem eqd_assign_wf : forall lv e wz s,
  wf_eq_domain_state s -> wf_zone wz -> wf_eq_domain_state (eqd_assign lv e wz s).
Proof.
  intros lv e wz s. exact (eqd_assign_hc_wf eq_hc_default lv e wz s eq_hc_default_wf).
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

Theorem eqd_assign_hc_sound : forall h lv e wz s st1 st2,
  wf_hc_hooks h ->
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
  gamma_eq_domain (eqd_assign_hc h lv e wz s) st2.
Proof.
  intros h lv e wz s st1 st2 Hh Hwfs Hwz Hgs1 Hds2 Hagree Hassign.
  pose proof (eqd_kill_zone_hc_wf h KModified wz s Hh Hwfs Hwz) as Hwfk.
  pose proof (eqd_kill_zone_hc_sound h KModified wz s st1 st2 Hh Hwfs Hwz Hgs1 Hds2 Hagree) as Hgk.
  unfold eqd_assign_hc.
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
  unfold eqd_unite_state_hc. destruct (sym_expr_eqb lv e); [exact Hgk |].
  destruct Hwfk as [Hwke _]. destruct Hgk as [Hgke Hdk].
  split; [exact (eqs_unite_hc_sound h lv e _ st2 Hh Hwke Hlv_eq Hgke) | exact Hdk].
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
  intros lv e wz s st1 st2. exact (eqd_assign_hc_sound eq_hc_default lv e wz s st1 st2 eq_hc_default_wf).
Qed.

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

Definition eqd_assume_eq_hc (h : eq_hc_hooks) (e1 e2 : sym_expr)
  (no_signed_zero_conflict : bool) (s : eq_domain_state) : eq_domain_state :=
  let ty1 := expr_ty e1 in
  let ty2 := expr_ty e2 in
  let float_ok := if is_float_ty ty1 then no_signed_zero_conflict else true in
  if negb (expr_is_volatile e1) &&
     negb (expr_is_volatile e2) &&
     scalar_ty_eqb ty1 ty2 &&
     float_ok
  then eqd_unite_state_hc h e1 e2 s
  else s.

Definition eqd_assume_eq (e1 e2 : sym_expr) (no_signed_zero_conflict : bool)
  (s : eq_domain_state) : eq_domain_state :=
  eqd_assume_eq_hc eq_hc_default e1 e2 no_signed_zero_conflict s.

Theorem eqd_assume_eq_hc_wf : forall h e1 e2 nsz s,
  wf_hc_hooks h -> wf_eq_domain_state s ->
  wf_eq_domain_state (eqd_assume_eq_hc h e1 e2 nsz s).
Proof.
  intros h e1 e2 nsz s Hh Hwfs. unfold eqd_assume_eq_hc.
  destruct (negb (expr_is_volatile e1) && negb (expr_is_volatile e2) &&
            scalar_ty_eqb (expr_ty e1) (expr_ty e2) &&
            (if is_float_ty (expr_ty e1) then nsz else true));
    [exact (eqd_unite_state_hc_wf h e1 e2 s Hh Hwfs) | exact Hwfs].
Qed.

Theorem eqd_assume_eq_wf : forall e1 e2 nsz s,
  wf_eq_domain_state s -> wf_eq_domain_state (eqd_assume_eq e1 e2 nsz s).
Proof.
  intros e1 e2 nsz s. exact (eqd_assume_eq_hc_wf eq_hc_default e1 e2 nsz s eq_hc_default_wf).
Qed.

Theorem eqd_assume_eq_hc_sound : forall h e1 e2 nsz s st v1 v2,
  wf_hc_hooks h ->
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
  gamma_eq_domain (eqd_assume_eq_hc h e1 e2 nsz s) st.
Proof.
  intros h e1 e2 nsz s st v1 v2 Hh [He _] [Hge Hd] Ev1 Ev2 Ht1 Ht2 Hc99 Hnsz.
  unfold eqd_assume_eq_hc.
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
  unfold eqd_unite_state_hc. destruct (sym_expr_eqb e1 e2); [split; assumption |].
  split; [| exact Hd].
  apply (eqs_unite_hc_sound h e1 e2 _ st Hh He); [congruence | exact Hge].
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
  intros e1 e2 nsz s st v1 v2. exact (eqd_assume_eq_hc_sound eq_hc_default e1 e2 nsz s st v1 v2 eq_hc_default_wf).
Qed.

(** Query: all expressions in [e]'s equivalence class except [e] itself (O(log N) lookup). *)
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
  pose proof (proj2 (wf_eq_set_find_wf _ e c Hwfe Ef)) as Hec.
  apply filter_In in Hin as [He'c Hneq].
  apply negb_true_iff in Hneq.
  split.
  - intro Heq. subst e'.
    assert (Ht : sym_expr_eqb e e = true) by (apply sym_expr_eqb_eq; reflexivity).
    congruence.
  - exact (Hge e c Ef e' e He'c Hec).
Qed.

(** Substitution: pick a smallest-height representative in [e]'s class. *)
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
  pose proof (proj2 (wf_eq_set_find_wf _ e c Hwfe Ef)) as Hec.
  destruct (min_height_expr_spec c e) as [[Heq | Hin] _].
  - rewrite Heq. reflexivity.
  - exact (Hge e c Ef (min_height_expr e c) e Hin Hec).
Qed.

Theorem eqd_substitute_height : forall e s,
  (expr_height (eqd_substitute e s) <= expr_height e)%nat.
Proof.
  intros e s. unfold eqd_substitute.
  destruct (eqs_find e (eds_eqs s)) as [c |]; [exact (proj2 (min_height_expr_spec c e)) | lia].
Qed.

(** Verified [eqs_choose]: picks a canonical class from [eds_eqs s] in O(log N)
    via [pt_min_binding], never returning an empty class on dep-only entries. *)
Definition eqs_choose (s : eq_domain_state) : option eq_class :=
  eqs_choose_set (eds_eqs s).

Theorem eqs_choose_wf : forall s c,
  wf_eq_domain_state s ->
  eqs_choose s = Some c ->
  wf_eq_class c /\ (2 <= eq_cardinal c)%nat.
Proof.
  intros s c [[Hpt [Hbk _]] _] Hch. unfold eqs_choose, eqs_choose_set in Hch.
  destruct (pt_min_binding (eds_eqs s)) as [[k [| [e0 c0] r]]|] eqn:Emin; try discriminate.
  inversion Hch; subst c0.
  pose proof (pt_min_binding_spec (eds_eqs s) Hpt) as Hmin.
  rewrite Emin in Hmin. destruct Hmin as [Hf _].
  destruct (Hbk k ((e0, c) :: r) Hf) as [_ [_ Hall]].
  destruct (Hall e0 c (or_introl eq_refl)) as [_ [Hwfc _]].
  split; [exact Hwfc | exact (eq_cardinal_wf c Hwfc)].
Qed.

Theorem eqs_choose_sound : forall s c st,
  wf_eq_domain_state s ->
  gamma_eq_domain s st ->
  eqs_choose s = Some c ->
  gamma_eq_class c st.
Proof.
  intros s c st [[Hpt [Hbk _]] _] [Hge _] Hch. unfold eqs_choose, eqs_choose_set in Hch.
  destruct (pt_min_binding (eds_eqs s)) as [[k [| [e0 c0] r]]|] eqn:Emin; try discriminate.
  inversion Hch; subst c0.
  pose proof (pt_min_binding_spec (eds_eqs s) Hpt) as Hmin.
  rewrite Emin in Hmin. destruct Hmin as [Hf _].
  destruct (Hbk k ((e0, c) :: r) Hf) as [_ [Hsb Hall]].
  destruct (Hall e0 c (or_introl eq_refl)) as [Hk _].
  apply (Hge e0 c). unfold eqs_find. rewrite Hk, Hf.
  apply (alist_find_In_iff ((e0, c) :: r) e0 c Hsb). left. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 4: Scope and interprocedural call operations                      *)
(** ========================================================================= *)

Definition eqd_enter_scope_hc (h : eq_hc_hooks) (z : zone) (s : eq_domain_state) : eq_domain_state :=
  eqd_kill_zone_hc h KDeleted z s.

Definition eqd_enter_scope (z : zone) (s : eq_domain_state) : eq_domain_state :=
  eqd_enter_scope_hc eq_hc_default z s.

Definition eqd_leave_scope_hc (h : eq_hc_hooks) (z : zone) (s : eq_domain_state) : eq_domain_state :=
  eqd_kill_zone_hc h KDeleted z s.

Definition eqd_leave_scope (z : zone) (s : eq_domain_state) : eq_domain_state :=
  eqd_leave_scope_hc eq_hc_default z s.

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

Fixpoint eqd_bind_formals_hc (h : eq_hc_hooks) (formals : list (sym_expr * sym_expr * zone))
  (s : eq_domain_state) : eq_domain_state :=
  match formals with
  | [] => s
  | (formal, actual, wz) :: rest =>
      eqd_bind_formals_hc h rest (eqd_assign_hc h formal actual wz s)
  end.

Definition eqd_start_call_hc (h : eq_hc_hooks) (mode : call_init_mode)
  (formals : list (sym_expr * sym_expr * zone)) (s : eq_domain_state)
  : eq_domain_state :=
  match mode with
  | CallISCaller =>
      let s0 := mk_eq_domain_state (eds_eqs s) (eds_deps s) z_bottom (eds_rev s) in
      eqd_bind_formals_hc h formals s0
  | CallISFormals =>
      let s0 := mk_eq_domain_state eqs_empty (eds_deps s) z_bottom rev_empty in
      eqd_bind_formals_hc h formals s0
  | CallISEmpty =>
      mk_eq_domain_state eqs_empty (eds_deps s) z_bottom rev_empty
  end.

Definition eqd_start_call (mode : call_init_mode)
  (formals : list (sym_expr * sym_expr * zone)) (s : eq_domain_state)
  : eq_domain_state :=
  eqd_start_call_hc eq_hc_default mode formals s.

Definition eqd_finalize_call_hc (h : eq_hc_hooks) (mode : call_init_mode)
  (pre post : eq_domain_state) : eq_domain_state :=
  match mode with
  | CallISCaller =>
      let mod' :=
        if hc_fast_eq_zone h (eds_modified pre) (eds_modified post) then eds_modified pre
        else hc_intern_zone h (z_join (eds_modified pre) (eds_modified post)) in
      mk_eq_domain_state (eds_eqs post) (eds_deps post) mod' (eds_rev post)
  | CallISFormals | CallISEmpty =>
      eqd_concat_hc h pre post
  end.

Definition eqd_finalize_call (mode : call_init_mode)
  (pre post : eq_domain_state) : eq_domain_state :=
  eqd_finalize_call_hc eq_hc_default mode pre post.

Lemma eqd_bind_formals_hc_wf : forall h formals s,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  Forall (fun f => wf_zone (snd f)) formals ->
  wf_eq_domain_state (eqd_bind_formals_hc h formals s).
Proof.
  intros h formals. induction formals as [| [[lv e] wz] rest IH]; intros s Hh Hwfs Hfa; simpl; [exact Hwfs |].
  inversion Hfa as [| ? ? Hwz Hrest]; subst. simpl in Hwz.
  exact (IH _ Hh (eqd_assign_hc_wf h lv e wz s Hh Hwfs Hwz) Hrest).
Qed.

Theorem eqd_start_call_hc_wf : forall h mode formals s,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  Forall (fun f => wf_zone (snd f)) formals ->
  wf_eq_domain_state (eqd_start_call_hc h mode formals s).
Proof.
  intros h mode formals s Hh [He [Hd [_ Hr]]] Hfa.
  destruct mode; simpl.
  - apply eqd_bind_formals_hc_wf;
      [exact Hh | split; [exact He | split; [exact Hd | split; [exact z_bottom_wf | exact Hr]]] | exact Hfa].
  - apply eqd_bind_formals_hc_wf;
      [exact Hh | split; [exact eqs_empty_wf | split; [exact Hd | split; [exact z_bottom_wf | exact (rev_empty_wf _)]]] | exact Hfa].
  - split; [exact eqs_empty_wf | split; [exact Hd | split; [exact z_bottom_wf | exact (rev_empty_wf _)]]].
Qed.

Theorem eqd_start_call_wf : forall mode formals s,
  wf_eq_domain_state s ->
  Forall (fun f => wf_zone (snd f)) formals ->
  wf_eq_domain_state (eqd_start_call mode formals s).
Proof.
  intros mode formals s. exact (eqd_start_call_hc_wf eq_hc_default mode formals s eq_hc_default_wf).
Qed.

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

Lemma eqd_assign_hc_deps : forall h lv e wz s,
  eds_deps (eqd_assign_hc h lv e wz s) = eds_deps s.
Proof.
  intros h lv e wz s.
  assert (Hkill : eds_deps (eqd_kill_zone_hc h KModified wz s) = eds_deps s).
  { unfold eqd_kill_zone_hc. destruct (eqs_is_empty (eds_eqs s)); [reflexivity |].
    destruct wz as [[| bs] o | m]; [reflexivity | |];
      destruct (kill_bases_hc _ _ _ _ _ _); reflexivity. }
  unfold eqd_assign_hc. destruct (_ && _ && _ && _ && _ && _); [| exact Hkill].
  unfold eqd_unite_state_hc. destruct (sym_expr_eqb lv e); exact Hkill.
Qed.

Lemma eqd_bind_formals_hc_sound_aux : forall h dm formals st1 st2,
  wf_hc_hooks h ->
  exec_bind_formals dm formals st1 st2 ->
  forall s,
    eds_deps s = dm ->
    wf_eq_domain_state s ->
    gamma_eq_domain s st1 ->
    gamma_eq_domain (eqd_bind_formals_hc h formals s) st2.
Proof.
  intros h dm formals st1 st2 Hh Hexec.
  induction Hexec; intros s Hdm Hwfs Hgs; simpl; [exact Hgs |].
  subst dm.
  apply IHHexec.
  - exact (eqd_assign_hc_deps h lv e wz s).
  - exact (eqd_assign_hc_wf h lv e wz s Hh Hwfs H).
  - exact (eqd_assign_hc_sound h lv e wz s st1 st2 Hh Hwfs H Hgs H0 H1 H2).
Qed.

Theorem eqd_start_call_hc_sound : forall h mode formals s st1 st2,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  gamma_eq_domain s st1 ->
  exec_bind_formals (eds_deps s) formals st1 st2 ->
  gamma_eq_domain (eqd_start_call_hc h mode formals s)
    (match mode with CallISEmpty => st1 | _ => st2 end).
Proof.
  intros h mode formals s st1 st2 Hh [He [Hd [_ Hr]]] [Hge Hds1] Hexec.
  destruct mode; simpl.
  - apply (eqd_bind_formals_hc_sound_aux h (eds_deps s) formals st1 st2 Hh Hexec);
      [reflexivity
      | split; [exact He | split; [exact Hd | split; [exact z_bottom_wf | exact Hr]]]
      | split; [exact Hge | exact Hds1]].
  - apply (eqd_bind_formals_hc_sound_aux h (eds_deps s) formals st1 st2 Hh Hexec);
      [reflexivity
      | split; [exact eqs_empty_wf | split; [exact Hd | split; [exact z_bottom_wf | exact (rev_empty_wf _)]]]
      | split; [exact (eqs_empty_sound st1) | exact Hds1]].
  - split; [exact (eqs_empty_sound st1) | exact Hds1].
Qed.

Theorem eqd_start_call_sound : forall mode formals s st1 st2,
  wf_eq_domain_state s ->
  gamma_eq_domain s st1 ->
  exec_bind_formals (eds_deps s) formals st1 st2 ->
  gamma_eq_domain (eqd_start_call mode formals s)
    (match mode with CallISEmpty => st1 | _ => st2 end).
Proof.
  intros mode formals s st1 st2. exact (eqd_start_call_hc_sound eq_hc_default mode formals s st1 st2 eq_hc_default_wf).
Qed.

Theorem eqd_finalize_call_hc_wf : forall h mode pre post,
  wf_hc_hooks h ->
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  wf_eq_domain_state (eqd_finalize_call_hc h mode pre post).
Proof.
  intros h mode pre post Hh Hpre Hpost.
  pose proof Hh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hiz & _).
  destruct mode; simpl; [| exact (eqd_concat_hc_wf h pre post Hh Hpre Hpost)
                         | exact (eqd_concat_hc_wf h pre post Hh Hpre Hpost)].
  destruct Hpre as [_ [_ [Hpm _]]]. destruct Hpost as [Hqe [Hqd [Hqm Hqr]]].
  split; [exact Hqe | split; [exact Hqd | split; [| exact Hqr]]].
  destruct (hc_fast_eq_zone h (eds_modified pre) (eds_modified post));
    [exact Hpm | rewrite Hiz; exact (z_join_wf _ _ Hpm Hqm)].
Qed.

Theorem eqd_finalize_call_wf : forall mode pre post,
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  wf_eq_domain_state (eqd_finalize_call mode pre post).
Proof.
  intros mode pre post. exact (eqd_finalize_call_hc_wf eq_hc_default mode pre post eq_hc_default_wf).
Qed.

Theorem eqd_finalize_call_hc_sound : forall h mode pre post st_pre st_post,
  wf_hc_hooks h ->
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  gamma_eq_domain pre st_pre ->
  gamma_eq_domain post st_post ->
  cstate_agree_outside (eds_modified post) st_pre st_post ->
  gamma_eq_domain (eqd_finalize_call_hc h mode pre post) st_post.
Proof.
  intros h mode pre post st_pre st_post Hh Hpre Hpost Hgpre Hgpost Hagree.
  destruct mode; simpl;
    [exact Hgpost
    | exact (eqd_concat_hc_sound h pre post st_pre st_post Hh Hpre Hpost Hgpre Hgpost Hagree)
    | exact (eqd_concat_hc_sound h pre post st_pre st_post Hh Hpre Hpost Hgpre Hgpost Hagree)].
Qed.

Theorem eqd_finalize_call_sound : forall mode pre post st_pre st_post,
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  gamma_eq_domain pre st_pre ->
  gamma_eq_domain post st_post ->
  cstate_agree_outside (eds_modified post) st_pre st_post ->
  gamma_eq_domain (eqd_finalize_call mode pre post) st_post.
Proof.
  intros mode pre post st_pre st_post. exact (eqd_finalize_call_hc_sound eq_hc_default mode pre post st_pre st_post eq_hc_default_wf).
Qed.

(** ========================================================================= *)
(** Section 4b: Recursive calls with base substitution and withdrawal (#181)  *)
(** ========================================================================= *)

Definition z_add_all_bits (bases : list base_id) (z : zone) : zone :=
  fold_left
    (fun acc b => if 0 <=? b then z_join acc (z_inject b IItvTop) else acc)
    bases z.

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

Definition eqd_start_recursive_call_hc (h : eq_hc_hooks) (mode : call_init_mode)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (s : eq_domain_state) : eq_domain_state :=
  let rec_zone := z_add_all_bits (map fst subst ++ map snd subst ++ withdrawal) z_bottom in
  match mode with
  | CallISCaller =>
      let s_killed := eqd_leave_scope_hc h rec_zone s in
      mk_eq_domain_state (eds_eqs s_killed) (eds_deps s_killed) z_bottom (eds_rev s_killed)
  | CallISFormals | CallISEmpty =>
      mk_eq_domain_state eqs_empty (eds_deps s) z_bottom rev_empty
  end.

Definition eqd_start_recursive_call (mode : call_init_mode)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (s : eq_domain_state) : eq_domain_state :=
  eqd_start_recursive_call_hc eq_hc_default mode subst withdrawal s.

Theorem eqd_start_recursive_call_hc_wf : forall h mode subst withdrawal s,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  wf_eq_domain_state (eqd_start_recursive_call_hc h mode subst withdrawal s).
Proof.
  intros h mode subst withdrawal s Hh Hwfs.
  unfold eqd_start_recursive_call_hc.
  set (rz := z_add_all_bits (map fst subst ++ map snd subst ++ withdrawal) z_bottom).
  assert (Hwrz : wf_zone rz) by (apply z_add_all_bits_wf; exact z_bottom_wf).
  destruct mode.
  - destruct (eqd_kill_zone_hc_wf h KDeleted rz s Hh Hwfs Hwrz) as [He [Hd [_ Hr]]].
    split; [exact He | split; [exact Hd | split; [exact z_bottom_wf | exact Hr]]].
  - destruct Hwfs as [_ [Hd _]].
    split; [exact eqs_empty_wf | split; [exact Hd | split; [exact z_bottom_wf | exact (rev_empty_wf _)]]].
  - destruct Hwfs as [_ [Hd _]].
    split; [exact eqs_empty_wf | split; [exact Hd | split; [exact z_bottom_wf | exact (rev_empty_wf _)]]].
Qed.

Theorem eqd_start_recursive_call_wf : forall mode subst withdrawal s,
  wf_eq_domain_state s ->
  wf_eq_domain_state (eqd_start_recursive_call mode subst withdrawal s).
Proof.
  intros mode subst withdrawal s.
  exact (eqd_start_recursive_call_hc_wf eq_hc_default mode subst withdrawal s eq_hc_default_wf).
Qed.

Theorem eqd_start_recursive_call_hc_sound : forall h mode subst withdrawal s st_pre st_callee,
  wf_hc_hooks h ->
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
  gamma_eq_domain (eqd_start_recursive_call_hc h mode subst withdrawal s) st_callee.
Proof.
  intros h mode subst withdrawal s st_pre st_callee Hh Hwfs Hgs Hds Hsub Hw Hagree.
  unfold eqd_start_recursive_call_hc.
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
    pose proof (eqd_kill_zone_hc_sound h KDeleted rz s st_pre st_callee Hh Hwfs Hwrz Hgs Hds Hco) as [Hge Hdm].
    split; [exact Hge | exact Hdm].
  - split; [exact (eqs_empty_sound st_callee) | exact Hds].
  - split; [exact (eqs_empty_sound st_callee) | exact Hds].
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
  intros mode subst withdrawal s st_pre st_callee.
  exact (eqd_start_recursive_call_hc_sound eq_hc_default mode subst withdrawal s st_pre st_callee eq_hc_default_wf).
Qed.

Definition eqd_finalize_recursive_call_hc (h : eq_hc_hooks) (mode : call_init_mode)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (pre post : eq_domain_state) : eq_domain_state :=
  let post_rec_zone := z_add_all_bits (map fst subst ++ map snd subst ++ withdrawal) z_bottom in
  let post_killed := eqd_kill_zone_hc h KDeleted post_rec_zone post in
  let mod_reverted :=
    hc_intern_zone h (z_add_all_bits (map fst subst) (z_revert_subst subst (eds_modified post))) in
  let post_reverted :=
    mk_eq_domain_state (eds_eqs post_killed) (eds_deps post_killed) mod_reverted (eds_rev post_killed) in
  eqd_finalize_call_hc h mode pre post_reverted.

Definition eqd_finalize_recursive_call (mode : call_init_mode)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (pre post : eq_domain_state) : eq_domain_state :=
  eqd_finalize_recursive_call_hc eq_hc_default mode subst withdrawal pre post.

Theorem eqd_finalize_recursive_call_hc_wf : forall h mode subst withdrawal pre post,
  wf_hc_hooks h ->
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  wf_eq_domain_state (eqd_finalize_recursive_call_hc h mode subst withdrawal pre post).
Proof.
  intros h mode subst withdrawal pre post Hh Hpre Hpost.
  pose proof Hh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hiz & _).
  unfold eqd_finalize_recursive_call_hc.
  set (prz := z_add_all_bits (map fst subst ++ map snd subst ++ withdrawal) z_bottom).
  assert (Hwprz : wf_zone prz) by (apply z_add_all_bits_wf; exact z_bottom_wf).
  destruct (eqd_kill_zone_hc_wf h KDeleted prz post Hh Hpost Hwprz) as [Hqe [Hqd [_ Hqr]]].
  apply eqd_finalize_call_hc_wf; [exact Hh | exact Hpre |].
  split; [exact Hqe | split; [exact Hqd | split; [| exact Hqr]]].
  rewrite Hiz. apply z_add_all_bits_wf. apply z_revert_subst_wf. exact (proj1 (proj2 (proj2 Hpost))).
Qed.

Theorem eqd_finalize_recursive_call_wf : forall mode subst withdrawal pre post,
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  wf_eq_domain_state (eqd_finalize_recursive_call mode subst withdrawal pre post).
Proof.
  intros mode subst withdrawal pre post.
  exact (eqd_finalize_recursive_call_hc_wf eq_hc_default mode subst withdrawal pre post eq_hc_default_wf).
Qed.

Theorem eqd_finalize_recursive_call_hc_sound :
  forall h mode subst withdrawal pre post st_pre st_callee_in st_callee_out st_final,
    wf_hc_hooks h ->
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
    gamma_eq_domain (eqd_finalize_recursive_call_hc h mode subst withdrawal pre post) st_final.
Proof.
  intros h mode subst withdrawal pre post st_pre st_callee_in st_callee_out st_final
    Hh Hpre Hpost Hgpre Hgpost Hdm_final Hcallee Hsub Hw
    Hin_sub Hin_oth Hout_sub Hout_w Hout_oth.
  pose proof Hh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hiz & _).
  unfold eqd_finalize_recursive_call_hc.
  set (prz := z_add_all_bits (map fst subst ++ map snd subst ++ withdrawal) z_bottom).
  set (mrev := hc_intern_zone h (z_add_all_bits (map fst subst) (z_revert_subst subst (eds_modified post)))).
  set (pk := eqd_kill_zone_hc h KDeleted prz post).
  set (post_rev := mk_eq_domain_state (eds_eqs pk) (eds_deps pk) mrev (eds_rev pk)).
  pose proof (proj1 (proj2 (proj2 Hpost))) as Hqm.
  assert (Hwprz : wf_zone prz) by (apply z_add_all_bits_wf; exact z_bottom_wf).
  assert (Hwmrev0 : wf_zone (z_revert_subst subst (eds_modified post)))
    by (apply z_revert_subst_wf; exact Hqm).
  assert (Hwmrev : wf_zone mrev) by (unfold mrev; rewrite Hiz; apply z_add_all_bits_wf; exact Hwmrev0).
  assert (Hwf_pr : wf_eq_domain_state post_rev).
  { destruct (eqd_kill_zone_hc_wf h KDeleted prz post Hh Hpost Hwprz) as [Hke [Hkd [_ Hkr]]].
    split; [exact Hke | split; [exact Hkd | split; [exact Hwmrev | exact Hkr]]]. }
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
  { pose proof (eqd_kill_zone_hc_sound h KDeleted prz post st_callee_out st_final
                  Hh Hpost Hwprz Hgpost Hdm_final Hpost_agree) as [Hgpe Hdm_pk].
    split; [exact Hgpe | exact Hdm_pk]. }
  assert (Hpre_agree : cstate_agree_outside mrev st_pre st_final).
  { intros b p Hnmrev. unfold mrev in Hnmrev. rewrite Hiz in Hnmrev.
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
  exact (eqd_finalize_call_hc_sound h mode pre post_rev st_pre st_final
           Hh Hpre Hwf_pr Hgpre Hg_pr Hpre_agree).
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
  intros mode subst withdrawal pre post st_pre st_callee_in st_callee_out st_final.
  exact (eqd_finalize_recursive_call_hc_sound eq_hc_default mode subst withdrawal pre post
           st_pre st_callee_in st_callee_out st_final eq_hc_default_wf).
Qed.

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
  eqs_find e (eds_eqs s) = Some c ->
  gamma_zone (expr_deps (eds_deps s) e) b p ->
  bs_mem b (eqd_relate s).
Proof.
  intros s c e b p [_ [Hwdm _]] Hfe Hg.
  unfold eqd_relate.
  destruct (eqs_is_empty (eds_eqs s)) eqn:E.
  - apply eqs_is_empty_iff in E. rewrite E in Hfe.
    unfold eqs_find, eqs_empty in Hfe. rewrite pt_find_empty in Hfe. discriminate.
  - exact (gamma_zone_nonneg _ b p (expr_deps_wf _ e Hwdm) Hg).
Qed.

(** ========================================================================= *)
(** Section 5: Upstream Frama-C 34.0~beta buggy models (Bugs 1-4 + GH #181)   *)
(** ========================================================================= *)

Definition is_addr_of (e : sym_expr) : bool :=
  match e with
  | EAddrOf _ => true
  | _ => false
  end.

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
  state_make eqs' (eds_deps s) mod'.

Definition eqd_leave_scope_upstream (z : zone) (s : eq_domain_state)
  : eq_domain_state :=
  eqd_kill_zone_upstream KDeleted z s.

Definition eqd_finalize_call_upstream (mode : call_init_mode)
  (pre post : eq_domain_state) : eq_domain_state :=
  match mode with
  | CallISCaller =>
      mk_eq_domain_state (eds_eqs post) (eds_deps post)
        (z_join (eds_modified pre) (eds_modified post)) (eds_rev post)
  | CallISFormals | CallISEmpty =>
      eqd_concat pre post
  end.

(** Bug 3 upstream model: [transitive_closure.join.add] ([equality.ml:320-330])
    merges overlapping classes into [merged] but only writes [merged] at keys
    of the incoming class [c], leaving keys of [merged \ c] pointing to stale
    smaller classes and corrupting partition coherence. *)
Definition eqs_add_class_upstream (c : eq_class) (s : eq_set) : eq_set :=
  let merged := eqs_collect_merged c s c in
  eqs_put_class_hc (fun x => x) c merged s.

Definition eqs_union_upstream (s1 s2 : eq_set) : eq_set :=
  fold_left (fun acc c => eqs_add_class_upstream c acc) (eqs_classes s1) s2.

Definition eqs_choose_upstream (s : eq_domain_state) : option eq_class :=
  match dep_bindings (eds_deps s) with
  | (e, _) :: _ =>
      match eqs_find e (eds_eqs s) with
      | Some c => Some c
      | None => Some []
      end
  | [] => eqs_choose_set (eds_eqs s)
  end.

Definition eqd_finalize_recursive_call_upstream (mode : call_init_mode)
  (_subst : list (base_id * base_id)) (_withdrawal : list base_id)
  (pre post : eq_domain_state) : eq_domain_state :=
  eqd_finalize_call mode pre post.
