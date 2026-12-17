From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats.
From IvalVerified Require Import IvalSpec IvalLattice IvalExtended.
From FvalVerified Require Import FvalFloat FvalSpec FvalBits FvalCompCertBridge.
From CvalueVerified Require Import
  CvalTypes IntSet IvalUnified CvalSpec CvalLattice CvalPointerArith
  IntValExt IntValBitwise IvalExt.

Import ListNotations.
Open Scope Z_scope.

Local Arguments is_to_itv _ : simpl never.
Local Arguments is_subset _ _ : simpl never.
Local Arguments is_union _ _ : simpl never.
Local Arguments is_inter _ _ : simpl never.
Local Arguments is_filter _ _ : simpl never.
Local Arguments is_mem _ _ : simpl never.
Local Arguments is_map _ _ : simpl never.
Local Arguments is_map2 _ _ _ : simpl never.
Local Arguments is_intersects _ _ : simpl never.
Local Arguments is_promote_or_set _ _ : simpl never.
Local Arguments iv_of_itv _ _ : simpl never.
Local Arguments iv_of_itv_or_bottom _ _ : simpl never.
Local Arguments iv_join_int_v2 _ _ _ : simpl never.
Local Arguments iv_add_int_v2 _ _ _ : simpl never.
Local Arguments iv_sub_int_v2 _ _ _ : simpl never.
Local Arguments iv_scale _ _ _ : simpl never.
Local Arguments iv_add_under _ _ _ : simpl never.
Local Arguments iv_neg _ _ : simpl never.
Local Arguments iv_diff_if_one _ _ _ : simpl never.
Local Arguments iv_backward_comp_int_left_full _ _ _ _ : simpl never.
Local Arguments iv_bitwise_and_precise _ _ _ : simpl never.
Local Arguments iv_bitwise_or_precise _ _ _ : simpl never.
Local Arguments iv_bitwise_xor_precise _ _ _ : simpl never.
Local Arguments ival_intersects_v2 _ _ : simpl never.
Local Arguments ival_reinterpret_as_int_v2 _ _ _ _ : simpl never.
Local Arguments ival_extract_bits_v2 _ _ _ _ _ : simpl never.
Local Arguments iv_create_all_values _ _ _ : simpl never.
Local Arguments iv_all_values _ _ _ : simpl never.

(** ========================================================================= *)
(** CvalExt.v: Wave 2 Cvalue.V soundness & precision upgrades.                *)
(**                                                                           *)
(** Implements and proves (wf + soundness, 100% discrete):                    *)
(**   1. [cv_contains_zero_v2] with [base_is_valid_zero_offset] (Trap #14).   *)
(**   2. [cv_eqb], [cv_intersects_v2], [cv_cardinal_zero_or_one_v2],          *)
(**      [cv_forward_comp_int_v2] (signed + multi-base + unsigned NULL < ptr).*)
(**   3. [cv_diff_if_one] & [cv_backward_comp_int_left_v2] (non-null key +    *)
(**      Rge/Rgt singleton_zero removal + CNe).                               *)
(**   4. [cv_cast_int_to_int_v2] & [cv_reinterpret_as_int_v2] (ptr_size       *)
(**      garbling check + FvalBits float reinterpretation).                   *)
(**   5. [cv_add_untyped_v2], [cv_add_untyped_under],                         *)
(**      [cv_sub_untyped_pointwise_v2] (multi-base shift + origin).           *)
(**   6. [cv_bitwise_or_v2], [cv_bitwise_and_v2], [cv_bitwise_xor_v2]         *)
(**      (pointer-preserving identities + verified bit-by-bit bitwise ops).   *)
(**   7. [cv_extract_bits_v2], [cv_shift_bits_v2],                            *)
(**      [cv_merge_distinct_bits_v2], [cv_all_values_v2],                     *)
(**      [cv_anisotropic_cast_v2].                                            *)
(** ========================================================================= *)

(** ========================================================================= *)
(** Section 1: [cv_contains_zero_v2] with OOB pointer callback (Trap #14)     *)
(** ========================================================================= *)

Definition cv_contains_zero_v2
  (base_is_valid_zero_offset : base_id -> ival -> bool) (v : cval) : bool :=
  match v with
  | CVTop _ _ => true
  | CVMap m =>
      existsb (fun kv =>
        let '(b, ofs) := kv in
        if Z.eqb b base_null then iv_contains_zero ofs
        else negb (base_is_valid_zero_offset b ofs)) m
  end.

Theorem cv_contains_zero_v2_sound_int : forall sc f v,
  wf_cval sc v ->
  gamma_cval v (CCInt 0) ->
  cv_contains_zero_v2 f v = true.
Proof.
  intros sc f [bs org | m] Hwf Hg; simpl in *; [reflexivity |].
  destruct Hwf as [Hsort Hfa].
  destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
  apply map_lookup_In in Hlk; [| exact Hsort].
  apply existsb_exists. exists (base_null, iv). split; [exact Hlk |].
  rewrite Z.eqb_refl.
  rewrite Forall_forall in Hfa.
  destruct (Hfa (base_null, iv) Hlk) as [_ [Hiv_wf _]].
  eapply iv_contains_zero_sound_int; eassumption.
Qed.

Theorem cv_contains_zero_v2_sound_oob_ptr : forall sc f m b ofs iv,
  wf_cval sc (CVMap m) ->
  gamma_cval (CVMap m) (CCPtr b ofs) ->
  map_lookup b m = Some iv ->
  f b iv = false ->
  cv_contains_zero_v2 f (CVMap m) = true.
Proof.
  intros sc f m b ofs iv [Hsort _] [Hb_pos _] Hlk Hinv.
  simpl. apply existsb_exists. exists (b, iv).
  apply map_lookup_In in Hlk; [| exact Hsort].
  split; [exact Hlk |].
  destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia |].
  rewrite Hinv. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: Equality, [cv_intersects_v2], [cv_forward_comp_int_v2]         *)
(** ========================================================================= *)

Definition bs_eqb (bs1 bs2 : base_set) : bool :=
  match bs1, bs2 with
  | BSTop, BSTop => true
  | BSFin l1, BSFin l2 => is_eqb l1 l2
  | _, _ => false
  end.

Lemma bs_eqb_eq : forall bs1 bs2, bs_eqb bs1 bs2 = true <-> bs1 = bs2.
Proof.
  intros [| l1] [| l2]; simpl; try (split; discriminate).
  - split; intro; reflexivity.
  - rewrite is_eqb_eq. split; [intros ->; reflexivity | intro H; inversion H; reflexivity].
Qed.

Fixpoint cv_map_eqb (m1 m2 : list (base_id * ival)) : bool :=
  match m1, m2 with
  | [], [] => true
  | (k1, v1) :: r1, (k2, v2) :: r2 =>
      Z.eqb k1 k2 && iv_eqb v1 v2 && cv_map_eqb r1 r2
  | _, _ => false
  end.

Lemma cv_map_eqb_eq : forall m1 m2, cv_map_eqb m1 m2 = true <-> m1 = m2.
Proof.
  induction m1 as [| [k1 v1] r1 IH]; intros [| [k2 v2] r2]; simpl;
    try (split; [intro; reflexivity | intro; reflexivity]);
    try (split; discriminate).
  rewrite !andb_true_iff, Z.eqb_eq, iv_eqb_eq, IH.
  split; [intros [[-> ->] ->]; reflexivity | intro H; inversion H; repeat split; reflexivity].
Qed.

Definition cv_eqb (v1 v2 : cval) : bool :=
  match v1, v2 with
  | CVTop bs1 o1, CVTop bs2 o2 => bs_eqb bs1 bs2 && Z.eqb o1 o2
  | CVMap m1, CVMap m2 => cv_map_eqb m1 m2
  | _, _ => false
  end.

Lemma cv_eqb_eq : forall v1 v2, cv_eqb v1 v2 = true <-> v1 = v2.
Proof.
  intros [bs1 o1 | m1] [bs2 o2 | m2]; simpl; try (split; discriminate).
  - rewrite andb_true_iff, bs_eqb_eq, Z.eqb_eq.
    split; [intros [-> ->]; reflexivity | intro H; inversion H; split; reflexivity].
  - rewrite cv_map_eqb_eq.
    split; [intros ->; reflexivity | intro H; inversion H; reflexivity].
Qed.

Definition cv_cardinal_zero_or_one_v2 (v : cval) : bool :=
  match v with
  | CVTop _ _ => false
  | CVMap [] => true
  | CVMap [(_, iv)] => ival_cardinal_zero_or_one iv
  | CVMap (_ :: _ :: _) => false
  end.

Definition cv_intersects_v2 (v1 v2 : cval) : bool :=
  match v1, v2 with
  | CVTop _ _, CVTop _ _ => true
  | CVTop bs _, CVMap m | CVMap m, CVTop bs _ =>
      existsb (fun kv => Z.eqb (fst kv) base_null || bs_mem_b (fst kv) bs) m
  | CVMap m1, CVMap m2 =>
      existsb (fun kv =>
        match map_lookup (fst kv) m2 with
        | Some iv2 => ival_intersects_v2 (snd kv) iv2
        | None => false
        end) m1
  end.

Lemma ival_non_bottom_has_witness : forall sc v,
  wf_ival sc v -> ival_non_bottom v ->
  exists c, gamma_ival v c.
Proof.
  intros sc v Hwf Hnb.
  destruct (iv_is_bottom v) eqn:Eb.
  - destruct v as [[| a xs] | | |]; simpl in *; try discriminate; contradiction.
  - destruct v as [[| a xs] | fv | fv | t]; simpl in *; try discriminate.
    + exists (CSInt a). left; reflexivity.
    + destruct (FvalSpec.wf_nonempty 24 128 fv f32_prec_gt_1 f32_prec_lt_emax Hwf) as [f Hf].
      exists (CSFloat32 f). exact Hf.
    + destruct (FvalSpec.wf_nonempty 53 1024 fv f64_prec_gt_1 f64_prec_lt_emax Hwf) as [f Hf].
      exists (CSFloat64 f). exact Hf.
    + destruct (IvalSpec.wf_nonempty t Hwf) as [z Hz].
      exists (CSInt z). exact Hz.
Qed.

Lemma ival_int_only_has_int_witness : forall sc v,
  wf_ival sc v -> ival_non_bottom v -> ival_is_int_only v ->
  exists z, gamma_ival_int v z.
Proof.
  intros sc [[| a xs] | fv | fv | t] Hwf Hnb Hi; simpl in *; try contradiction.
  - exists a; left; reflexivity.
  - apply IvalSpec.wf_nonempty; exact Hwf.
Qed.

Theorem cv_intersects_v2_exact : forall sc v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  (cv_intersects_v2 v1 v2 = true <->
   exists c, gamma_cval v1 c /\ gamma_cval v2 c).
Proof.
  intros sc [bs1 o1 | m1] [bs2 o2 | m2] H1 H2; simpl.
  - split; [intros _; exists (CCInt 0); split; exact I | intros _; reflexivity].
  - destruct H2 as [Hsort2 Hfa2]. rewrite Forall_forall in Hfa2.
    rewrite existsb_exists. split.
    + intros [[b iv] [Hin Hcond]]. simpl in Hcond.
      destruct (Hfa2 (b, iv) Hin) as [Hb0 [Hiv_wf [Hnb Hint]]]; simpl in *.
      apply map_lookup_In in Hin; [| exact Hsort2].
      apply orb_true_iff in Hcond. destruct Hcond as [Hz | Hm].
      * apply Z.eqb_eq in Hz. subst b.
        destruct (ival_non_bottom_has_witness sc iv Hiv_wf Hnb) as [[z | f | f] Hc].
        -- exists (CCInt z). simpl. rewrite Hin. split; [exact I | exact Hc].
        -- exists (CCFloat32 f). simpl. rewrite Hin. split; [exact I | exact Hc].
        -- exists (CCFloat64 f). simpl. rewrite Hin. split; [exact I | exact Hc].
      * apply bs_mem_b_iff in Hm; [| exact H1].
        destruct (Z.eq_dec b base_null) as [-> | Hbnz].
        -- destruct (ival_non_bottom_has_witness sc iv Hiv_wf Hnb) as [[z | f | f] Hc];
             [exists (CCInt z) | exists (CCFloat32 f) | exists (CCFloat64 f)];
             (simpl; rewrite Hin; split; [exact I | exact Hc]).
        -- assert (Hbpos : 0 < b) by (unfold base_null in *; lia).
           destruct (ival_int_only_has_int_witness sc iv Hiv_wf Hnb (Hint Hbpos)) as [z Hz].
           exists (CCPtr b z). simpl. rewrite Hin. split; [split; assumption | split; assumption].
    + intros [[z | f | f | b ofs | bs'] [Hc1 Hc2]]; simpl in *; try contradiction.
      * destruct (map_lookup base_null m2) as [iv|] eqn:Hlk; [| contradiction].
        apply map_lookup_In in Hlk; [| exact Hsort2].
        exists (base_null, iv). split; [exact Hlk | rewrite Z.eqb_refl; reflexivity].
      * destruct (map_lookup base_null m2) as [iv|] eqn:Hlk; [| contradiction].
        apply map_lookup_In in Hlk; [| exact Hsort2].
        exists (base_null, iv). split; [exact Hlk | rewrite Z.eqb_refl; reflexivity].
      * destruct (map_lookup base_null m2) as [iv|] eqn:Hlk; [| contradiction].
        apply map_lookup_In in Hlk; [| exact Hsort2].
        exists (base_null, iv). split; [exact Hlk | rewrite Z.eqb_refl; reflexivity].
      * destruct Hc1 as [Hbpos Hmem], Hc2 as [_ Hlk_g].
        destruct (map_lookup b m2) as [iv|] eqn:Hlk; [| contradiction].
        apply map_lookup_In in Hlk; [| exact Hsort2].
        exists (b, iv). split; [exact Hlk |].
        simpl. apply orb_true_iff. right. apply bs_mem_b_iff; assumption.
  - destruct H1 as [Hsort1 Hfa1]. rewrite Forall_forall in Hfa1.
    rewrite existsb_exists. split.
    + intros [[b iv] [Hin Hcond]]. simpl in Hcond.
      destruct (Hfa1 (b, iv) Hin) as [Hb0 [Hiv_wf [Hnb Hint]]]; simpl in *.
      apply map_lookup_In in Hin; [| exact Hsort1].
      apply orb_true_iff in Hcond. destruct Hcond as [Hz | Hm].
      * apply Z.eqb_eq in Hz. subst b.
        destruct (ival_non_bottom_has_witness sc iv Hiv_wf Hnb) as [[z | f | f] Hc];
          [exists (CCInt z) | exists (CCFloat32 f) | exists (CCFloat64 f)];
          (simpl; rewrite Hin; split; [exact Hc | exact I]).
      * apply bs_mem_b_iff in Hm; [| exact H2].
        destruct (Z.eq_dec b base_null) as [-> | Hbnz].
        -- destruct (ival_non_bottom_has_witness sc iv Hiv_wf Hnb) as [[z | f | f] Hc];
             [exists (CCInt z) | exists (CCFloat32 f) | exists (CCFloat64 f)];
             (simpl; rewrite Hin; split; [exact Hc | exact I]).
        -- assert (Hbpos : 0 < b) by (unfold base_null in *; lia).
           destruct (ival_int_only_has_int_witness sc iv Hiv_wf Hnb (Hint Hbpos)) as [z Hz].
           exists (CCPtr b z). simpl. rewrite Hin. split; [split; assumption | split; assumption].
    + intros [[z | f | f | b ofs | bs'] [Hc1 Hc2]]; simpl in *; try contradiction.
      * destruct (map_lookup base_null m1) as [iv|] eqn:Hlk; [| contradiction].
        apply map_lookup_In in Hlk; [| exact Hsort1].
        exists (base_null, iv). split; [exact Hlk | rewrite Z.eqb_refl; reflexivity].
      * destruct (map_lookup base_null m1) as [iv|] eqn:Hlk; [| contradiction].
        apply map_lookup_In in Hlk; [| exact Hsort1].
        exists (base_null, iv). split; [exact Hlk | rewrite Z.eqb_refl; reflexivity].
      * destruct (map_lookup base_null m1) as [iv|] eqn:Hlk; [| contradiction].
        apply map_lookup_In in Hlk; [| exact Hsort1].
        exists (base_null, iv). split; [exact Hlk | rewrite Z.eqb_refl; reflexivity].
      * destruct Hc2 as [Hbpos Hmem], Hc1 as [_ Hlk_g].
        destruct (map_lookup b m1) as [iv|] eqn:Hlk; [| contradiction].
        apply map_lookup_In in Hlk; [| exact Hsort1].
        exists (b, iv). split; [exact Hlk |].
        simpl. apply orb_true_iff. right. apply bs_mem_b_iff; assumption.
  - destruct H1 as [Hsort1 Hfa1], H2 as [Hsort2 Hfa2].
    rewrite Forall_forall in Hfa1, Hfa2.
    rewrite existsb_exists. split.
    + intros [[b iv1] [Hin1 Hcond]]. simpl in Hcond.
      destruct (map_lookup b m2) as [iv2|] eqn:Hlk2; [| discriminate].
      pose proof (proj1 (map_lookup_In m2 b iv2 Hsort2) Hlk2) as Hin2.
      destruct (Hfa1 (b, iv1) Hin1) as [Hb0 [Hw1 [Hnb1 Hi1]]]; simpl in *.
      destruct (Hfa2 (b, iv2) Hin2) as [_ [Hw2 [Hnb2 Hi2]]]; simpl in *.
      apply (proj1 (ival_intersects_v2_exact sc iv1 iv2 Hw1 Hw2)) in Hcond.
      destruct Hcond as [cs [Hs1 Hs2]].
      apply map_lookup_In in Hin1; [| exact Hsort1].
      destruct (Z.eq_dec b base_null) as [-> | Hbnz].
      * destruct cs as [z | f | f];
          [exists (CCInt z) | exists (CCFloat32 f) | exists (CCFloat64 f)];
          simpl; rewrite Hin1, Hlk2; split; assumption.
      * assert (Hbpos : 0 < b) by (unfold base_null in *; lia).
        destruct cs as [z | f | f].
        -- exists (CCPtr b z). simpl. rewrite Hin1, Hlk2. split; split; assumption.
        -- destruct iv1 as [s1 | | | t1]; simpl in *; try contradiction.
           ++ destruct Hs1 as [H0 _]. exists (CCPtr b 0). simpl. rewrite Hin1, Hlk2.
              split; [split; assumption | split; [exact Hbpos |]].
              destruct iv2 as [s2 | | | t2]; simpl in *; try contradiction; destruct Hs2; assumption.
           ++ destruct Hs1 as [H0 _]. exists (CCPtr b 0). simpl. rewrite Hin1, Hlk2.
              split; [split; assumption | split; [exact Hbpos |]].
              destruct iv2 as [s2 | | | t2]; simpl in *; try contradiction; destruct Hs2; assumption.
        -- destruct iv1 as [s1 | | | t1]; simpl in *; try contradiction.
           ++ destruct Hs1 as [H0 _]. exists (CCPtr b 0). simpl. rewrite Hin1, Hlk2.
              split; [split; assumption | split; [exact Hbpos |]].
              destruct iv2 as [s2 | | | t2]; simpl in *; try contradiction; destruct Hs2; assumption.
           ++ destruct Hs1 as [H0 _]. exists (CCPtr b 0). simpl. rewrite Hin1, Hlk2.
              split; [split; assumption | split; [exact Hbpos |]].
              destruct iv2 as [s2 | | | t2]; simpl in *; try contradiction; destruct Hs2; assumption.
    + intros [[z | f | f | b ofs | bs'] [Hc1 Hc2]]; simpl in *; try contradiction.
      * destruct (map_lookup base_null m1) as [iv1|] eqn:Hlk1; [| contradiction].
        destruct (map_lookup base_null m2) as [iv2|] eqn:Hlk2; [| contradiction].
        pose proof (proj1 (map_lookup_In m1 base_null iv1 Hsort1) Hlk1) as Hin1.
        pose proof (proj1 (map_lookup_In m2 base_null iv2 Hsort2) Hlk2) as Hin2.
        exists (base_null, iv1). split; [exact Hin1 | simpl; rewrite Hlk2].
        apply (proj2 (ival_intersects_v2_exact sc iv1 iv2 (proj1 (proj2 (Hfa1 _ Hin1))) (proj1 (proj2 (Hfa2 _ Hin2))))).
        exists (CSInt z); split; assumption.
      * destruct (map_lookup base_null m1) as [iv1|] eqn:Hlk1; [| contradiction].
        destruct (map_lookup base_null m2) as [iv2|] eqn:Hlk2; [| contradiction].
        pose proof (proj1 (map_lookup_In m1 base_null iv1 Hsort1) Hlk1) as Hin1.
        pose proof (proj1 (map_lookup_In m2 base_null iv2 Hsort2) Hlk2) as Hin2.
        exists (base_null, iv1). split; [exact Hin1 | simpl; rewrite Hlk2].
        apply (proj2 (ival_intersects_v2_exact sc iv1 iv2 (proj1 (proj2 (Hfa1 _ Hin1))) (proj1 (proj2 (Hfa2 _ Hin2))))).
        exists (CSFloat32 f); split; assumption.
      * destruct (map_lookup base_null m1) as [iv1|] eqn:Hlk1; [| contradiction].
        destruct (map_lookup base_null m2) as [iv2|] eqn:Hlk2; [| contradiction].
        pose proof (proj1 (map_lookup_In m1 base_null iv1 Hsort1) Hlk1) as Hin1.
        pose proof (proj1 (map_lookup_In m2 base_null iv2 Hsort2) Hlk2) as Hin2.
        exists (base_null, iv1). split; [exact Hin1 | simpl; rewrite Hlk2].
        apply (proj2 (ival_intersects_v2_exact sc iv1 iv2 (proj1 (proj2 (Hfa1 _ Hin1))) (proj1 (proj2 (Hfa2 _ Hin2))))).
        exists (CSFloat64 f); split; assumption.
      * destruct Hc1 as [Hbpos Hg1], Hc2 as [_ Hg2].
        destruct (map_lookup b m1) as [iv1|] eqn:Hlk1; [| contradiction].
        destruct (map_lookup b m2) as [iv2|] eqn:Hlk2; [| contradiction].
        pose proof (proj1 (map_lookup_In m1 b iv1 Hsort1) Hlk1) as Hin1.
        pose proof (proj1 (map_lookup_In m2 b iv2 Hsort2) Hlk2) as Hin2.
        exists (b, iv1). split; [exact Hin1 | simpl; rewrite Hlk2].
        apply (proj2 (ival_intersects_v2_exact sc iv1 iv2 (proj1 (proj2 (Hfa1 _ Hin1))) (proj1 (proj2 (Hfa2 _ Hin2))))).
        exists (CSInt ofs); split; assumption.
Qed.

Definition ctruth_neg (t : ctruth) : ctruth :=
  match t with
  | CTTrue => CTFalse
  | CTFalse => CTTrue
  | CTUnknown => CTUnknown
  end.

Definition cv_forward_eq_int_v2 (weak1 : bool) (v1 v2 : cval) : ctruth :=
  if negb weak1 && cv_eqb v1 v2 && cv_cardinal_zero_or_one_v2 v1 then CTTrue
  else if cv_intersects_v2 v1 v2 then CTUnknown
  else CTFalse.

Definition cv_forward_rel_int_v2 (signed : bool) (op : crel) (v1 v2 : cval) : ctruth :=
  match v1, v2 with
  | CVMap [(k1, iv1)], CVMap [(k2, iv2)] =>
      if Z.eqb k1 k2 then
        iv_forward_comp_int op iv1 iv2
      else if signed then CTUnknown
      else
        let e1_zero := cv_is_zero v1 in
        let e2_zero := cv_is_zero v2 in
        match op with
        | CLe | CLt =>
            if e1_zero then CTTrue else if e2_zero then CTFalse else CTUnknown
        | CGe | CGt =>
            if e2_zero then CTTrue else if e1_zero then CTFalse else CTUnknown
        | CEq | CNe => CTUnknown
        end
  | _, _ => CTUnknown
  end.

Definition cv_forward_comp_int_v2
  (signed weak1 weak2 : bool) (op : crel) (v1 v2 : cval) : ctruth :=
  match op with
  | CEq => cv_forward_eq_int_v2 weak1 v1 v2
  | CNe => ctruth_neg (cv_forward_eq_int_v2 weak1 v1 v2)
  | CLt | CLe | CGt | CGe =>
      if weak1 || weak2 then CTUnknown
      else cv_forward_rel_int_v2 signed op v1 v2
  end.

Theorem cv_forward_comp_int_v2_sound_int : forall sc signed weak1 weak2 op v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  (cv_forward_comp_int_v2 signed weak1 weak2 op v1 v2 = CTTrue -> eval_crel op z1 z2) /\
  (cv_forward_comp_int_v2 signed weak1 weak2 op v1 v2 = CTFalse -> ~ eval_crel op z1 z2).
Proof.
  intros sc signed weak1 weak2 op v1 v2 z1 z2 H1 H2 Hg1 Hg2.
  assert (Heq_sound :
    (cv_forward_eq_int_v2 weak1 v1 v2 = CTTrue -> z1 = z2) /\
    (cv_forward_eq_int_v2 weak1 v1 v2 = CTFalse -> z1 <> z2)).
  { unfold cv_forward_eq_int_v2.
    destruct (negb weak1 && cv_eqb v1 v2 && cv_cardinal_zero_or_one_v2 v1) eqn:Eeq.
    - split; [intros _ | discriminate].
      rewrite !andb_true_iff, cv_eqb_eq in Eeq. destruct Eeq as [[_ <-] Hc01].
      destruct v1 as [bs o | [| [k iv] [| ? ?]]]; simpl in *; try discriminate; try contradiction.
      destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (Z.ltb base_null k); contradiction].
      destruct H1 as [_ Hfa]. inversion Hfa as [| ? ? [_ [Hw _]] _]; subst.
      destruct iv as [s | | | t]; simpl in *; try contradiction.
      * exact (proj1 (ival_cardinal_zero_or_one_int_iff sc (ISet s) Hw I) Hc01 z1 z2 Hg1 Hg2).
      * exact (proj1 (ival_cardinal_zero_or_one_int_iff sc (ITop t) Hw I) Hc01 z1 z2 Hg1 Hg2).
    - destruct (cv_intersects_v2 v1 v2) eqn:Eint; [split; discriminate |].
      split; [discriminate | intros _ Heq]. subst z2.
      assert (Hi : cv_intersects_v2 v1 v2 = true).
      { apply (proj2 (cv_intersects_v2_exact sc v1 v2 H1 H2)). exists (CCInt z1); split; assumption. }
      congruence. }
  destruct op; unfold cv_forward_comp_int_v2; simpl.
  - (* CLt *)
    destruct (weak1 || weak2); [split; discriminate |].
    destruct v1 as [| [| [k1 iv1] [| ? ?]]], v2 as [| [| [k2 iv2] [| ? ?]]];
      simpl in *; try (split; discriminate); try contradiction.
    destruct (Z.eqb_spec k1 base_null) as [-> |]; [| destruct (Z.ltb base_null k1); contradiction].
    destruct (Z.eqb_spec k2 base_null) as [-> |]; [| destruct (Z.ltb base_null k2); contradiction].
    rewrite Z.eqb_refl.
    destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
    inversion Hfa1 as [| ? ? [_ [Hw1 _]] _]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
    apply (iv_forward_comp_int_sound sc CLt iv1 iv2 Hw1 Hw2 z1 z2 Hg1 Hg2).
  - (* CLe *)
    destruct (weak1 || weak2); [split; discriminate |].
    destruct v1 as [| [| [k1 iv1] [| ? ?]]], v2 as [| [| [k2 iv2] [| ? ?]]];
      simpl in *; try (split; discriminate); try contradiction.
    destruct (Z.eqb_spec k1 base_null) as [-> |]; [| destruct (Z.ltb base_null k1); contradiction].
    destruct (Z.eqb_spec k2 base_null) as [-> |]; [| destruct (Z.ltb base_null k2); contradiction].
    rewrite Z.eqb_refl.
    destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
    inversion Hfa1 as [| ? ? [_ [Hw1 _]] _]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
    apply (iv_forward_comp_int_sound sc CLe iv1 iv2 Hw1 Hw2 z1 z2 Hg1 Hg2).
  - (* CGt *)
    destruct (weak1 || weak2); [split; discriminate |].
    destruct v1 as [| [| [k1 iv1] [| ? ?]]], v2 as [| [| [k2 iv2] [| ? ?]]];
      simpl in *; try (split; discriminate); try contradiction.
    destruct (Z.eqb_spec k1 base_null) as [-> |]; [| destruct (Z.ltb base_null k1); contradiction].
    destruct (Z.eqb_spec k2 base_null) as [-> |]; [| destruct (Z.ltb base_null k2); contradiction].
    rewrite Z.eqb_refl.
    destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
    inversion Hfa1 as [| ? ? [_ [Hw1 _]] _]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
    apply (iv_forward_comp_int_sound sc CGt iv1 iv2 Hw1 Hw2 z1 z2 Hg1 Hg2).
  - (* CGe *)
    destruct (weak1 || weak2); [split; discriminate |].
    destruct v1 as [| [| [k1 iv1] [| ? ?]]], v2 as [| [| [k2 iv2] [| ? ?]]];
      simpl in *; try (split; discriminate); try contradiction.
    destruct (Z.eqb_spec k1 base_null) as [-> |]; [| destruct (Z.ltb base_null k1); contradiction].
    destruct (Z.eqb_spec k2 base_null) as [-> |]; [| destruct (Z.ltb base_null k2); contradiction].
    rewrite Z.eqb_refl.
    destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
    inversion Hfa1 as [| ? ? [_ [Hw1 _]] _]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
    apply (iv_forward_comp_int_sound sc CGe iv1 iv2 Hw1 Hw2 z1 z2 Hg1 Hg2).
  - (* CEq *)
    exact Heq_sound.
  - (* CNe *)
    destruct (cv_forward_eq_int_v2 weak1 v1 v2); destruct Heq_sound as [Ht Hf];
      simpl; unfold eval_crel, IvalSpec.eval_rel; simpl;
      split; intro H; try discriminate; [intro Hne; apply Hne; apply Ht; reflexivity | apply Hf; reflexivity].
Qed.

Theorem cv_forward_comp_int_v2_sound_same_ptr : forall sc signed weak1 weak2 op v1 v2 b o1 o2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCPtr b o1) -> gamma_cval v2 (CCPtr b o2) ->
  (cv_forward_comp_int_v2 signed weak1 weak2 op v1 v2 = CTTrue -> eval_crel op o1 o2) /\
  (cv_forward_comp_int_v2 signed weak1 weak2 op v1 v2 = CTFalse -> ~ eval_crel op o1 o2).
Proof.
  intros sc signed weak1 weak2 op v1 v2 b o1 o2 H1 H2 Hg1 Hg2.
  assert (Heq_sound :
    (cv_forward_eq_int_v2 weak1 v1 v2 = CTTrue -> o1 = o2) /\
    (cv_forward_eq_int_v2 weak1 v1 v2 = CTFalse -> o1 <> o2)).
  { unfold cv_forward_eq_int_v2.
    destruct (negb weak1 && cv_eqb v1 v2 && cv_cardinal_zero_or_one_v2 v1) eqn:Eeq.
    - split; [intros _ | discriminate].
      rewrite !andb_true_iff, cv_eqb_eq in Eeq. destruct Eeq as [[_ <-] Hc01].
      destruct v1 as [bs o | [| [k iv] [| ? ?]]]; simpl in *; try discriminate; try tauto.
      destruct Hg1 as [Hbpos Hg1], Hg2 as [_ Hg2].
      destruct (Z.eqb_spec k b) as [-> |]; [| destruct (Z.ltb b k); contradiction].
      destruct H1 as [_ Hfa]. inversion Hfa as [| ? ? [_ [Hw [_ Hint]]] _]; subst.
      eapply (proj1 (ival_cardinal_zero_or_one_int_iff sc iv Hw (Hint Hbpos))); eassumption.
    - destruct (cv_intersects_v2 v1 v2) eqn:Eint; [split; discriminate |].
      split; [discriminate | intros _ Heq]. subst o2.
      assert (Hi : cv_intersects_v2 v1 v2 = true).
      { apply (proj2 (cv_intersects_v2_exact sc v1 v2 H1 H2)). exists (CCPtr b o1); split; assumption. }
      congruence. }
  destruct op; unfold cv_forward_comp_int_v2; simpl.
  - destruct (weak1 || weak2); [split; discriminate |].
    destruct v1 as [| [| [k1 iv1] [| ? ?]]], v2 as [| [| [k2 iv2] [| ? ?]]];
      simpl in *; try (split; discriminate); try tauto.
    destruct Hg1 as [Hbpos Hg1], Hg2 as [_ Hg2].
    destruct (Z.eqb_spec k1 b) as [-> |]; [| destruct (Z.ltb b k1); contradiction].
    destruct (Z.eqb_spec k2 b) as [-> |]; [| destruct (Z.ltb b k2); contradiction].
    rewrite Z.eqb_refl.
    destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
    inversion Hfa1 as [| ? ? [_ [Hw1 _]] _]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
    apply (iv_forward_comp_int_sound sc CLt iv1 iv2 Hw1 Hw2 o1 o2 Hg1 Hg2).
  - destruct (weak1 || weak2); [split; discriminate |].
    destruct v1 as [| [| [k1 iv1] [| ? ?]]], v2 as [| [| [k2 iv2] [| ? ?]]];
      simpl in *; try (split; discriminate); try tauto.
    destruct Hg1 as [Hbpos Hg1], Hg2 as [_ Hg2].
    destruct (Z.eqb_spec k1 b) as [-> |]; [| destruct (Z.ltb b k1); contradiction].
    destruct (Z.eqb_spec k2 b) as [-> |]; [| destruct (Z.ltb b k2); contradiction].
    rewrite Z.eqb_refl.
    destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
    inversion Hfa1 as [| ? ? [_ [Hw1 _]] _]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
    apply (iv_forward_comp_int_sound sc CLe iv1 iv2 Hw1 Hw2 o1 o2 Hg1 Hg2).
  - destruct (weak1 || weak2); [split; discriminate |].
    destruct v1 as [| [| [k1 iv1] [| ? ?]]], v2 as [| [| [k2 iv2] [| ? ?]]];
      simpl in *; try (split; discriminate); try tauto.
    destruct Hg1 as [Hbpos Hg1], Hg2 as [_ Hg2].
    destruct (Z.eqb_spec k1 b) as [-> |]; [| destruct (Z.ltb b k1); contradiction].
    destruct (Z.eqb_spec k2 b) as [-> |]; [| destruct (Z.ltb b k2); contradiction].
    rewrite Z.eqb_refl.
    destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
    inversion Hfa1 as [| ? ? [_ [Hw1 _]] _]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
    apply (iv_forward_comp_int_sound sc CGt iv1 iv2 Hw1 Hw2 o1 o2 Hg1 Hg2).
  - destruct (weak1 || weak2); [split; discriminate |].
    destruct v1 as [| [| [k1 iv1] [| ? ?]]], v2 as [| [| [k2 iv2] [| ? ?]]];
      simpl in *; try (split; discriminate); try tauto.
    destruct Hg1 as [Hbpos Hg1], Hg2 as [_ Hg2].
    destruct (Z.eqb_spec k1 b) as [-> |]; [| destruct (Z.ltb b k1); contradiction].
    destruct (Z.eqb_spec k2 b) as [-> |]; [| destruct (Z.ltb b k2); contradiction].
    rewrite Z.eqb_refl.
    destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
    inversion Hfa1 as [| ? ? [_ [Hw1 _]] _]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
    apply (iv_forward_comp_int_sound sc CGe iv1 iv2 Hw1 Hw2 o1 o2 Hg1 Hg2).
  - exact Heq_sound.
  - destruct (cv_forward_eq_int_v2 weak1 v1 v2); destruct Heq_sound as [Ht Hf];
      simpl; unfold eval_crel, IvalSpec.eval_rel; simpl;
      split; intro H; try discriminate; [intro Hne; apply Hne; apply Ht; reflexivity | apply Hf; reflexivity].
Qed.

Theorem cv_cardinal_zero_or_one_v2_sound : forall sc v c1 c2,
  wf_cval sc v ->
  cv_cardinal_zero_or_one_v2 v = true ->
  gamma_cval v c1 -> gamma_cval v c2 ->
  (match c1, c2 with
   | CCInt x, CCInt y => x = y
   | CCFloat32 f1, CCFloat32 f2 => f1 = f2
   | CCFloat64 f1, CCFloat64 f2 => f1 = f2
   | CCPtr b1 o1, CCPtr b2 o2 => b1 = b2 /\ o1 = o2
   | _, _ => Logic.True
   end).
Proof.
  intros sc [bs org | [| [k iv] [| p ps]]] c1 c2 Hwf Hc H1 H2;
    destruct c1 as [z1 | f1 | f1 | b1 o1 | g1], c2 as [z2 | f2 | f2 | b2 o2 | g2];
    simpl in *; try exact I; try discriminate; try contradiction; try tauto.
  - destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (Z.ltb base_null k); contradiction].
    destruct Hwf as [_ Hfa]. inversion Hfa as [| ? ? [_ [Hwiv _]] _]; subst.
    destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
    + exact (proj1 (ival_cardinal_zero_or_one_int_iff sc (ISet s) Hwiv I) Hc z1 z2 H1 H2).
    + exact (proj1 (ival_cardinal_zero_or_one_int_iff sc (ITop t) Hwiv I) Hc z1 z2 H1 H2).
  - destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (Z.ltb base_null k); contradiction].
    destruct Hwf as [_ Hfa]. inversion Hfa as [| ? ? [_ [Hwiv _]] _]; subst.
    destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
    + destruct H1 as [_ ->], H2 as [_ ->]; reflexivity.
    + destruct (proj1 (ival_cardinal_zero_or_one_f32_iff sc fv Hwiv) Hc) as [x Hx].
      apply Hx in H1; apply Hx in H2; congruence.
    + destruct H1 as [_ ->], H2 as [_ ->]; reflexivity.
  - destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (Z.ltb base_null k); contradiction].
    destruct Hwf as [_ Hfa]. inversion Hfa as [| ? ? [_ [Hwiv _]] _]; subst.
    destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
    + destruct H1 as [_ ->], H2 as [_ ->]; reflexivity.
    + destruct (proj1 (ival_cardinal_zero_or_one_f64_iff sc fv Hwiv) Hc) as [x Hx].
      apply Hx in H1; apply Hx in H2; congruence.
    + destruct H1 as [_ ->], H2 as [_ ->]; reflexivity.
  - destruct H1 as [Hb1 H1], H2 as [Hb2 H2].
    destruct (Z.eqb_spec k b1) as [-> |]; [| destruct (Z.ltb b1 k); contradiction].
    destruct (Z.eqb_spec b1 b2) as [<- |]; [| destruct (Z.ltb b2 b1); contradiction].
    split; [reflexivity |].
    destruct Hwf as [_ Hfa]. inversion Hfa as [| ? ? [_ [Hwiv [_ Hint]]] _]; subst.
    exact (proj1 (ival_cardinal_zero_or_one_int_iff sc iv Hwiv (Hint Hb1)) Hc o1 o2 H1 H2).
Qed.

Theorem cv_forward_comp_int_v2_sound_ptr_null_unsigned : forall sc weak1 weak2 op v1 v2 b o,
  wf_cval sc v1 -> wf_cval sc v2 ->
  ((gamma_cval v1 (CCInt 0) /\ gamma_cval v2 (CCPtr b o)) ->
   (cv_forward_comp_int_v2 false weak1 weak2 op v1 v2 = CTTrue -> eval_crel op 0 1) /\
   (cv_forward_comp_int_v2 false weak1 weak2 op v1 v2 = CTFalse -> ~ eval_crel op 0 1)) /\
  ((gamma_cval v1 (CCPtr b o) /\ gamma_cval v2 (CCInt 0)) ->
   (cv_forward_comp_int_v2 false weak1 weak2 op v1 v2 = CTTrue -> eval_crel op 1 0) /\
   (cv_forward_comp_int_v2 false weak1 weak2 op v1 v2 = CTFalse -> ~ eval_crel op 1 0)).
Proof.
  intros sc weak1 weak2 op v1 v2 b o H1 H2.
  assert (Hcv_zero : forall v, cv_is_zero v = true -> forall b' o', ~ gamma_cval v (CCPtr b' o')).
  { intros [bs org | [| [k [[| z [| ? ?]] | ? | ? | ?]] [| ? ?]]] Hz b' o' [Hb' Hg];
      simpl in *; try discriminate.
    apply andb_true_iff in Hz as [Hk _]. apply Z.eqb_eq in Hk. subst k.
    unfold base_null in *.
    rewrite (proj2 (Z.eqb_neq 0 b') ltac:(lia)) in Hg.
    destruct (b' <? 0); exact Hg. }
  assert (Hneq : forall v, gamma_cval v (CCInt 0) -> gamma_cval v (CCPtr b o) ->
    cv_cardinal_zero_or_one_v2 v = true -> Logic.False).
  { intros [bs org | [| [k iv] [| ? ?]]] Hg1 [Hbpos Hg2] Hc01;
      simpl in *; try discriminate; try contradiction.
    destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (base_null <? k); contradiction].
    unfold base_null in *.
    rewrite (proj2 (Z.eqb_neq 0 b) ltac:(lia)) in Hg2.
    destruct (b <? 0); exact Hg2. }
  split; intros [Hg1 Hg2].
  - destruct op; unfold cv_forward_comp_int_v2.
    1-4: destruct (weak1 || weak2); [split; discriminate |];
      unfold cv_forward_rel_int_v2;
      destruct v1 as [bs1 org1 | [| [k1 iv1] [| ? ?]]], v2 as [bs2 org2 | [| [k2 iv2] [| ? ?]]];
      try (split; discriminate);
      destruct Hg2 as [Hbpos Hg2]; simpl in Hg1, Hg2;
      destruct (Z.eqb_spec k1 base_null) as [-> |]; [| destruct (base_null <? k1); contradiction];
      destruct (Z.eqb_spec k2 b) as [-> |]; [| destruct (b <? k2); contradiction];
      rewrite (proj2 (Z.eqb_neq base_null b) ltac:(unfold base_null; lia));
      destruct (cv_is_zero (CVMap [(b, iv2)])) eqn:Ez2;
        [exfalso; eapply Hcv_zero; [exact Ez2 | simpl; rewrite Z.eqb_refl; split; eassumption] |];
      destruct (cv_is_zero (CVMap [(base_null, iv1)]));
      unfold eval_crel, IvalSpec.eval_rel; simpl; split; intro H; try discriminate; lia.
    + unfold cv_forward_eq_int_v2.
      destruct (negb weak1 && cv_eqb v1 v2 && cv_cardinal_zero_or_one_v2 v1) eqn:Eeq.
      * rewrite !andb_true_iff, cv_eqb_eq in Eeq. destruct Eeq as [[_ <-] Hc01].
        exfalso; exact (Hneq v1 Hg1 Hg2 Hc01).
      * destruct (cv_intersects_v2 v1 v2); unfold eval_crel, IvalSpec.eval_rel; simpl; split; intro H; try discriminate; lia.
    + unfold cv_forward_eq_int_v2.
      destruct (negb weak1 && cv_eqb v1 v2 && cv_cardinal_zero_or_one_v2 v1) eqn:Eeq.
      * rewrite !andb_true_iff, cv_eqb_eq in Eeq. destruct Eeq as [[_ <-] Hc01].
        exfalso; exact (Hneq v1 Hg1 Hg2 Hc01).
      * destruct (cv_intersects_v2 v1 v2); unfold eval_crel, IvalSpec.eval_rel; simpl; split; intro H; try discriminate; lia.
  - destruct op; unfold cv_forward_comp_int_v2.
    1-4: destruct (weak1 || weak2); [split; discriminate |];
      unfold cv_forward_rel_int_v2;
      destruct v1 as [bs1 org1 | [| [k1 iv1] [| ? ?]]], v2 as [bs2 org2 | [| [k2 iv2] [| ? ?]]];
      try (split; discriminate);
      destruct Hg1 as [Hbpos Hg1]; simpl in Hg1, Hg2;
      destruct (Z.eqb_spec k1 b) as [-> |]; [| destruct (b <? k1); contradiction];
      destruct (Z.eqb_spec k2 base_null) as [-> |]; [| destruct (base_null <? k2); contradiction];
      rewrite (proj2 (Z.eqb_neq b base_null) ltac:(unfold base_null; lia));
      destruct (cv_is_zero (CVMap [(b, iv1)])) eqn:Ez1;
        [exfalso; eapply Hcv_zero; [exact Ez1 | simpl; rewrite Z.eqb_refl; split; eassumption] |];
      destruct (cv_is_zero (CVMap [(base_null, iv2)]));
      unfold eval_crel, IvalSpec.eval_rel; simpl; split; intro H; try discriminate; lia.
    + unfold cv_forward_eq_int_v2.
      destruct (negb weak1 && cv_eqb v1 v2 && cv_cardinal_zero_or_one_v2 v1) eqn:Eeq.
      * rewrite !andb_true_iff, cv_eqb_eq in Eeq. destruct Eeq as [[_ <-] Hc01].
        exfalso; exact (Hneq v1 Hg2 Hg1 Hc01).
      * destruct (cv_intersects_v2 v1 v2); unfold eval_crel, IvalSpec.eval_rel; simpl; split; intro H; try discriminate; lia.
    + unfold cv_forward_eq_int_v2.
      destruct (negb weak1 && cv_eqb v1 v2 && cv_cardinal_zero_or_one_v2 v1) eqn:Eeq.
      * rewrite !andb_true_iff, cv_eqb_eq in Eeq. destruct Eeq as [[_ <-] Hc01].
        exfalso; exact (Hneq v1 Hg2 Hg1 Hc01).
      * destruct (cv_intersects_v2 v1 v2); unfold eval_crel, IvalSpec.eval_rel; simpl; split; intro H; try discriminate; lia.
Qed.

(** ========================================================================= *)
(** Section 3: [cv_diff_if_one] & [cv_backward_comp_int_left_v2]              *)
(** ========================================================================= *)

Definition cv_map_set_or_remove (k : base_id) (iv : ival)
  (m : list (base_id * ival)) : list (base_id * ival) :=
  if iv_is_bottom iv then cv_map_remove k m else cv_map_insert k iv m.

Local Arguments cv_map_set_or_remove : simpl never.

Lemma cv_map_set_or_remove_wf : forall sc k iv m,
  0 <= k -> wf_ival sc iv -> (0 < k -> ival_is_int_only iv) ->
  wf_cval sc (CVMap m) ->
  wf_cval sc (CVMap (cv_map_set_or_remove k iv m)).
Proof.
  intros sc k iv m Hk Hiv Hint [Hsort Hfa].
  unfold cv_map_set_or_remove.
  destruct (iv_is_bottom iv) eqn:Eb.
  - split; [apply cv_map_remove_sorted; exact Hsort | apply cv_map_remove_Forall; exact Hfa].
  - split; [apply cv_map_insert_sorted; exact Hsort |].
    apply cv_map_insert_Forall; [| exact Hfa].
    unfold wf_cval_entry; simpl. repeat split; try assumption.
    destruct iv as [[| ? ?] | | |]; simpl in *; try discriminate; exact I.
Qed.

Lemma cv_map_set_or_remove_lookup : forall k iv m b,
  sorted_strict (map fst m) ->
  map_lookup b (cv_map_set_or_remove k iv m) =
  if Z.eqb b k then (if iv_is_bottom iv then None else Some iv) else map_lookup b m.
Proof.
  intros k iv m b Hsort. unfold cv_map_set_or_remove.
  destruct (iv_is_bottom iv).
  - apply cv_map_remove_lookup; exact Hsort.
  - apply cv_map_insert_lookup; exact Hsort.
Qed.

Definition cv_diff_if_one (sc : Z) (v1 v2 : cval) : cval :=
  match v1, v2 with
  | CVMap m1, CVMap [(k, iv2)] =>
      if ival_cardinal_zero_or_one iv2 then
        match map_lookup k m1 with
        | Some iv1 => CVMap (cv_map_set_or_remove k (iv_diff_if_one sc iv1 iv2) m1)
        | None => v1
        end
      else v1
  | _, _ => v1
  end.

Theorem cv_diff_if_one_wf : forall sc v1 v2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_diff_if_one sc v1 v2).
Proof.
  intros sc [bs1 o1 | m1] [bs2 o2 | [| [k iv2] [| ? ?]]] Hsc H1 H2; simpl; try exact H1.
  destruct (ival_cardinal_zero_or_one iv2); [| exact H1].
  destruct (map_lookup k m1) as [iv1|] eqn:Hlk; [| exact H1].
  destruct H1 as [Hsort1 Hfa1], H2 as [_ Hfa2].
  pose proof (proj1 (map_lookup_In m1 k iv1 Hsort1) Hlk) as Hin1.
  rewrite Forall_forall in Hfa1.
  destruct (Hfa1 (k, iv1) Hin1) as [Hk0 [Hw1 [Hnb1 Hi1]]]; simpl in *.
  inversion Hfa2 as [| ? ? [_ [Hw2 _]] _]; subst.
  apply cv_map_set_or_remove_wf; try assumption.
  - apply iv_diff_if_one_wf; assumption.
  - intro Hkp. specialize (Hi1 Hkp).
    unfold iv_diff_if_one. destruct (iv_project_singleton_int iv2); [| exact Hi1].
    destruct iv1 as [s | | | t]; simpl in *; try contradiction; try exact I.
    destruct (IvalSpec.min t) as [a|], (IvalSpec.max t) as [b|];
      repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      try exact I;
      unfold iv_of_itv_or_bottom, iv_of_itv;
      repeat match goal with |- context [match ?e with _ => _ end] => destruct e end; exact I.
  - split; [exact Hsort1 | rewrite Forall_forall; exact Hfa1].
Qed.

Theorem cv_diff_if_one_sound_int : forall sc v1 v2 z,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z) -> ~ gamma_cval v2 (CCInt z) ->
  gamma_cval (cv_diff_if_one sc v1 v2) (CCInt z).
Proof.
  intros sc [bs1 o1 | m1] [bs2 o2 | [| [k iv2] [| ? ?]]] z Hsc H1 H2 Hg1 Hn2; simpl in *; try exact Hg1.
  destruct (ival_cardinal_zero_or_one iv2); [| exact Hg1].
  destruct (map_lookup k m1) as [iv1|] eqn:Hlk; [| exact Hg1].
  destruct H1 as [Hsort1 Hfa1], H2 as [_ Hfa2].
  cbn [gamma_cval]. rewrite cv_map_set_or_remove_lookup by exact Hsort1.
  destruct (Z.eqb_spec base_null k) as [<- | Hne]; [| exact Hg1].
  rewrite Z.eqb_refl in Hn2. rewrite Hlk in Hg1.
  pose proof (proj1 (map_lookup_In m1 base_null iv1 Hsort1) Hlk) as Hin1.
  rewrite Forall_forall in Hfa1.
  destruct (Hfa1 (base_null, iv1) Hin1) as [_ [Hw1 _]]; simpl in *.
  inversion Hfa2 as [| ? ? [_ [Hw2 _]] _]; subst.
  pose proof (iv_diff_if_one_sound sc iv1 iv2 z Hw1 Hw2 Hg1 Hn2) as Hd.
  destruct (iv_is_bottom (iv_diff_if_one sc iv1 iv2)) eqn:Eb; [| exact Hd].
  exfalso. exact (proj1 (iv_is_bottom_spec sc _ (iv_diff_if_one_wf sc iv1 iv2 Hsc Hw1 Hw2)) Eb (CSInt z) Hd).
Qed.

Theorem cv_diff_if_one_sound_ptr : forall sc v1 v2 b ofs,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCPtr b ofs) -> ~ gamma_cval v2 (CCPtr b ofs) ->
  gamma_cval (cv_diff_if_one sc v1 v2) (CCPtr b ofs).
Proof.
  intros sc [bs1 o1 | m1] [bs2 o2 | [| [k iv2] [| ? ?]]] b ofs Hsc H1 H2 Hg1 Hn2; simpl in *; try exact Hg1.
  destruct (ival_cardinal_zero_or_one iv2); [| exact Hg1].
  destruct (map_lookup k m1) as [iv1|] eqn:Hlk; [| exact Hg1].
  destruct H1 as [Hsort1 Hfa1], H2 as [_ Hfa2].
  destruct Hg1 as [Hbpos Hg1]. split; [exact Hbpos |].
  cbn [gamma_cval]. rewrite cv_map_set_or_remove_lookup by exact Hsort1.
  destruct (Z.eqb_spec b k) as [<- | Hne]; [| exact Hg1].
  rewrite Hlk in Hg1.
  assert (Hn2' : ~ gamma_ival_int iv2 ofs).
  { intro H. apply Hn2. split; [exact Hbpos | rewrite Z.eqb_refl; exact H]. }
  pose proof (proj1 (map_lookup_In m1 b iv1 Hsort1) Hlk) as Hin1.
  rewrite Forall_forall in Hfa1.
  destruct (Hfa1 (b, iv1) Hin1) as [_ [Hw1 _]]; simpl in *.
  inversion Hfa2 as [| ? ? [_ [Hw2 _]] _]; subst.
  pose proof (iv_diff_if_one_sound sc iv1 iv2 ofs Hw1 Hw2 Hg1 Hn2') as Hd.
  destruct (iv_is_bottom (iv_diff_if_one sc iv1 iv2)) eqn:Eb; [| exact Hd].
  exfalso. exact (proj1 (iv_is_bottom_spec sc _ (iv_diff_if_one_wf sc iv1 iv2 Hsc Hw1 Hw2)) Eb (CSInt ofs) Hd).
Qed.

Definition cv_backward_comp_int_left_v2
  (sc : Z) (weak_l weak_r : bool) (op : crel) (l r : cval) : cval :=
  match op with
  | CNe =>
      if weak_r then l
      else cv_diff_if_one sc l r
  | CEq => cv_narrow l r
  | CLt | CLe | CGt | CGe =>
      if weak_l || weak_r then l
      else
        match l, r with
        | CVMap m1, CVMap [(k, iv2)] =>
            let iv1 := match map_lookup k m1 with Some iv => iv | None => iv_bottom end in
            let iv1' := iv_backward_comp_int_left_full sc op iv1 iv2 in
            let res := CVMap (cv_map_set_or_remove k iv1' m1) in
            if negb (Z.eqb k base_null) &&
               match op with CGe | CGt => true | _ => false end
            then cv_diff_if_one sc res cv_singleton_zero
            else res
        | _, _ => l
        end
  end.

Lemma iv_of_itv_int_only : forall sc t, ival_is_int_only (iv_of_itv sc t).
Proof. intros sc t. unfold iv_of_itv. destruct (is_of_itv_opt sc t); exact I. Qed.

Lemma iv_of_itv_or_bottom_int_only : forall sc r, ival_is_int_only (iv_of_itv_or_bottom sc r).
Proof. intros sc [| t]; [exact I | apply iv_of_itv_int_only]. Qed.

Lemma iv_narrow_int_only : forall sc v1 v2,
  ival_is_int_only v1 -> ival_is_int_only v2 ->
  ival_is_int_only (IvalUnified.iv_narrow sc v1 v2).
Proof.
  intros sc [[| ? ?] | | | t1] [[| ? ?] | | | t2] H1 H2; simpl in *; try contradiction; try exact I;
    apply iv_of_itv_or_bottom_int_only.
Qed.

Lemma iv_bwd_int_only : forall sc op iv1 iv2,
  ival_is_int_only iv1 ->
  ival_is_int_only (iv_backward_comp_int_left sc op iv1 iv2).
Proof.
  intros sc op [[| ? ?] | | | ?] [[| ? ?] | | | ?] Hi1;
    cbn [iv_backward_comp_int_left iv_to_itv_opt iv_bottom];
    simpl in Hi1; try contradiction; try exact I;
    (apply iv_narrow_int_only; [exact I | apply iv_of_itv_or_bottom_int_only]).
Qed.

Lemma iv_bwd_full_preserves_int_only : forall sc op iv1 iv2,
  ival_is_int_only iv1 ->
  ival_is_int_only (iv_backward_comp_int_left_full sc op iv1 iv2).
Proof.
  intros sc op iv1 iv2 Hi1.
  destruct op; unfold iv_backward_comp_int_left_full;
    try (apply iv_bwd_int_only; exact Hi1).
  unfold iv_diff_if_one. destruct (iv_project_singleton_int iv2); [| exact Hi1].
  destruct iv1 as [s | | | t]; simpl in *; try contradiction; try exact I.
  destruct (IvalSpec.min t) as [a|], (IvalSpec.max t) as [b|];
    repeat match goal with
    | |- context [if ?c then _ else _] => destruct c
    | |- context [match IvalExtended.cardinal ?x with _ => _ end] => destruct (IvalExtended.cardinal x)
    end;
    try apply iv_of_itv_or_bottom_int_only; try apply iv_of_itv_int_only; exact I.
Qed.

Theorem cv_backward_comp_int_left_v2_wf : forall sc weak_l weak_r op l r,
  1 <= sc -> wf_cval sc l -> wf_cval sc r ->
  wf_cval sc (cv_backward_comp_int_left_v2 sc weak_l weak_r op l r).
Proof.
  intros sc weak_l weak_r op l r Hsc Hl Hr.
  assert (Hsc0 : 0 <= sc) by lia.
  destruct op; unfold cv_backward_comp_int_left_v2.
  - (* CLt *)
    destruct (weak_l || weak_r); [exact Hl |].
    destruct l as [| m1], r as [| [| [k iv2] [| ? ?]]]; try exact Hl.
    destruct Hl as [Hsort1 Hfa1], Hr as [_ Hfa2].
    inversion Hfa2 as [| ? ? [Hk0 [Hw2 _]] _]; subst.
    assert (Hw1 : wf_ival sc (match map_lookup k m1 with Some iv => iv | None => iv_bottom end)).
    { destruct (map_lookup k m1) as [iv1|] eqn:E; [| apply iv_bottom_wf; exact Hsc0].
      apply map_lookup_In in E; [| exact Hsort1]. rewrite Forall_forall in Hfa1.
      destruct (Hfa1 (k, iv1) E) as [_ [H _]]; exact H. }
    assert (Hi1 : 0 < k -> ival_is_int_only (match map_lookup k m1 with Some iv => iv | None => iv_bottom end)).
    { intro Hkp. destruct (map_lookup k m1) as [iv1|] eqn:E; [| exact I].
      apply map_lookup_In in E; [| exact Hsort1]. rewrite Forall_forall in Hfa1.
      destruct (Hfa1 (k, iv1) E) as [_ [_ [_ Hi]]]; exact (Hi Hkp). }
    rewrite andb_false_r.
    apply cv_map_set_or_remove_wf; try assumption;
      [apply iv_backward_comp_int_left_full_wf; assumption
      | intro Hkp; apply iv_bwd_full_preserves_int_only; exact (Hi1 Hkp)
      | split; assumption].
  - (* CLe *)
    destruct (weak_l || weak_r); [exact Hl |].
    destruct l as [| m1], r as [| [| [k iv2] [| ? ?]]]; try exact Hl.
    destruct Hl as [Hsort1 Hfa1], Hr as [_ Hfa2].
    inversion Hfa2 as [| ? ? [Hk0 [Hw2 _]] _]; subst.
    assert (Hw1 : wf_ival sc (match map_lookup k m1 with Some iv => iv | None => iv_bottom end)).
    { destruct (map_lookup k m1) as [iv1|] eqn:E; [| apply iv_bottom_wf; exact Hsc0].
      apply map_lookup_In in E; [| exact Hsort1]. rewrite Forall_forall in Hfa1.
      destruct (Hfa1 (k, iv1) E) as [_ [H _]]; exact H. }
    assert (Hi1 : 0 < k -> ival_is_int_only (match map_lookup k m1 with Some iv => iv | None => iv_bottom end)).
    { intro Hkp. destruct (map_lookup k m1) as [iv1|] eqn:E; [| exact I].
      apply map_lookup_In in E; [| exact Hsort1]. rewrite Forall_forall in Hfa1.
      destruct (Hfa1 (k, iv1) E) as [_ [_ [_ Hi]]]; exact (Hi Hkp). }
    rewrite andb_false_r.
    apply cv_map_set_or_remove_wf; try assumption;
      [apply iv_backward_comp_int_left_full_wf; assumption
      | intro Hkp; apply iv_bwd_full_preserves_int_only; exact (Hi1 Hkp)
      | split; assumption].
  - (* CGt *)
    destruct (weak_l || weak_r); [exact Hl |].
    destruct l as [| m1], r as [| [| [k iv2] [| ? ?]]]; try exact Hl.
    destruct Hl as [Hsort1 Hfa1], Hr as [_ Hfa2].
    inversion Hfa2 as [| ? ? [Hk0 [Hw2 _]] _]; subst.
    assert (Hw1 : wf_ival sc (match map_lookup k m1 with Some iv => iv | None => iv_bottom end)).
    { destruct (map_lookup k m1) as [iv1|] eqn:E; [| apply iv_bottom_wf; exact Hsc0].
      apply map_lookup_In in E; [| exact Hsort1]. rewrite Forall_forall in Hfa1.
      destruct (Hfa1 (k, iv1) E) as [_ [H _]]; exact H. }
    assert (Hi1 : 0 < k -> ival_is_int_only (match map_lookup k m1 with Some iv => iv | None => iv_bottom end)).
    { intro Hkp. destruct (map_lookup k m1) as [iv1|] eqn:E; [| exact I].
      apply map_lookup_In in E; [| exact Hsort1]. rewrite Forall_forall in Hfa1.
      destruct (Hfa1 (k, iv1) E) as [_ [_ [_ Hi]]]; exact (Hi Hkp). }
    assert (Hres : wf_cval sc (CVMap (cv_map_set_or_remove k (iv_backward_comp_int_left_full sc CGt
                    (match map_lookup k m1 with Some iv => iv | None => iv_bottom end) iv2) m1))).
    { apply cv_map_set_or_remove_wf; try assumption;
        [apply iv_backward_comp_int_left_full_wf; assumption
        | intro Hkp; apply iv_bwd_full_preserves_int_only; exact (Hi1 Hkp)
        | split; assumption]. }
    rewrite andb_true_r. destruct (negb (k =? base_null)); [| exact Hres].
    apply cv_diff_if_one_wf; [exact Hsc0 | exact Hres | apply cv_singleton_zero_wf; exact Hsc].
  - (* CGe *)
    destruct (weak_l || weak_r); [exact Hl |].
    destruct l as [| m1], r as [| [| [k iv2] [| ? ?]]]; try exact Hl.
    destruct Hl as [Hsort1 Hfa1], Hr as [_ Hfa2].
    inversion Hfa2 as [| ? ? [Hk0 [Hw2 _]] _]; subst.
    assert (Hw1 : wf_ival sc (match map_lookup k m1 with Some iv => iv | None => iv_bottom end)).
    { destruct (map_lookup k m1) as [iv1|] eqn:E; [| apply iv_bottom_wf; exact Hsc0].
      apply map_lookup_In in E; [| exact Hsort1]. rewrite Forall_forall in Hfa1.
      destruct (Hfa1 (k, iv1) E) as [_ [H _]]; exact H. }
    assert (Hi1 : 0 < k -> ival_is_int_only (match map_lookup k m1 with Some iv => iv | None => iv_bottom end)).
    { intro Hkp. destruct (map_lookup k m1) as [iv1|] eqn:E; [| exact I].
      apply map_lookup_In in E; [| exact Hsort1]. rewrite Forall_forall in Hfa1.
      destruct (Hfa1 (k, iv1) E) as [_ [_ [_ Hi]]]; exact (Hi Hkp). }
    assert (Hres : wf_cval sc (CVMap (cv_map_set_or_remove k (iv_backward_comp_int_left_full sc CGe
                    (match map_lookup k m1 with Some iv => iv | None => iv_bottom end) iv2) m1))).
    { apply cv_map_set_or_remove_wf; try assumption;
        [apply iv_backward_comp_int_left_full_wf; assumption
        | intro Hkp; apply iv_bwd_full_preserves_int_only; exact (Hi1 Hkp)
        | split; assumption]. }
    rewrite andb_true_r. destruct (negb (k =? base_null)); [| exact Hres].
    apply cv_diff_if_one_wf; [exact Hsc0 | exact Hres | apply cv_singleton_zero_wf; exact Hsc].
  - apply cv_narrow_wf; assumption.
  - destruct weak_r; [exact Hl | apply cv_diff_if_one_wf; assumption].
Qed.

Theorem cv_backward_comp_int_left_v2_sound_int : forall sc weak_l weak_r op l r x y,
  1 <= sc -> wf_cval sc l -> wf_cval sc r ->
  gamma_cval l (CCInt x) -> gamma_cval r (CCInt y) ->
  eval_crel op x y ->
  gamma_cval (cv_backward_comp_int_left_v2 sc weak_l weak_r op l r) (CCInt x).
Proof.
  intros sc weak_l weak_r op l r x y Hsc Hl Hr Hx Hy Hrel.
  assert (Hsc0 : 0 <= sc) by lia.
  destruct op; unfold cv_backward_comp_int_left_v2.
  - (* CLt *)
    destruct (weak_l || weak_r); [exact Hx |].
    destruct l as [| m1], r as [| [| [k iv2] [| ? ?]]]; try exact Hx.
    cbv iota zeta.
    simpl in Hy; try contradiction. destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (Z.ltb base_null k); contradiction].
    rewrite ?Z.eqb_refl, ?andb_false_r; cbn [negb andb].
    destruct Hl as [Hsort1 Hfa1], Hr as [_ Hfa2].
    inversion Hfa2 as [| ? ? [_ [Hw2 _]] _]; subst.
    simpl in Hx. destruct (map_lookup base_null m1) as [iv1|] eqn:Hlk; [| contradiction].
    pose proof (proj1 (map_lookup_In m1 base_null iv1 Hsort1) Hlk) as Hin1.
    rewrite Forall_forall in Hfa1. destruct (Hfa1 _ Hin1) as [_ [Hw1 _]]; simpl in *.
    simpl. rewrite cv_map_set_or_remove_lookup, Z.eqb_refl by exact Hsort1.
    pose proof (iv_backward_comp_int_left_full_sound sc CLt iv1 iv2 x y Hsc0 Hw1 Hw2 Hx Hy Hrel) as Hb.
    destruct (iv_is_bottom (iv_backward_comp_int_left_full sc CLt iv1 iv2)) eqn:Eb; [| exact Hb].
    exfalso. exact (proj1 (iv_is_bottom_spec sc _ (iv_backward_comp_int_left_full_wf sc CLt iv1 iv2 Hsc0 Hw1 Hw2)) Eb (CSInt x) Hb).
  - (* CLe *)
    destruct (weak_l || weak_r); [exact Hx |].
    destruct l as [| m1], r as [| [| [k iv2] [| ? ?]]]; try exact Hx.
    cbv iota zeta.
    simpl in Hy; try contradiction. destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (Z.ltb base_null k); contradiction].
    rewrite ?Z.eqb_refl, ?andb_false_r; cbn [negb andb].
    destruct Hl as [Hsort1 Hfa1], Hr as [_ Hfa2].
    inversion Hfa2 as [| ? ? [_ [Hw2 _]] _]; subst.
    simpl in Hx. destruct (map_lookup base_null m1) as [iv1|] eqn:Hlk; [| contradiction].
    pose proof (proj1 (map_lookup_In m1 base_null iv1 Hsort1) Hlk) as Hin1.
    rewrite Forall_forall in Hfa1. destruct (Hfa1 _ Hin1) as [_ [Hw1 _]]; simpl in *.
    simpl. rewrite cv_map_set_or_remove_lookup, Z.eqb_refl by exact Hsort1.
    pose proof (iv_backward_comp_int_left_full_sound sc CLe iv1 iv2 x y Hsc0 Hw1 Hw2 Hx Hy Hrel) as Hb.
    destruct (iv_is_bottom (iv_backward_comp_int_left_full sc CLe iv1 iv2)) eqn:Eb; [| exact Hb].
    exfalso. exact (proj1 (iv_is_bottom_spec sc _ (iv_backward_comp_int_left_full_wf sc CLe iv1 iv2 Hsc0 Hw1 Hw2)) Eb (CSInt x) Hb).
  - (* CGt *)
    destruct (weak_l || weak_r); [exact Hx |].
    destruct l as [| m1], r as [| [| [k iv2] [| ? ?]]]; try exact Hx.
    cbv iota zeta.
    simpl in Hy; try contradiction. destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (Z.ltb base_null k); contradiction].
    rewrite ?Z.eqb_refl, ?andb_false_r; cbn [negb andb].
    destruct Hl as [Hsort1 Hfa1], Hr as [_ Hfa2].
    inversion Hfa2 as [| ? ? [_ [Hw2 _]] _]; subst.
    simpl in Hx. destruct (map_lookup base_null m1) as [iv1|] eqn:Hlk; [| contradiction].
    pose proof (proj1 (map_lookup_In m1 base_null iv1 Hsort1) Hlk) as Hin1.
    rewrite Forall_forall in Hfa1. destruct (Hfa1 _ Hin1) as [_ [Hw1 _]]; simpl in *.
    simpl. rewrite cv_map_set_or_remove_lookup, Z.eqb_refl by exact Hsort1.
    pose proof (iv_backward_comp_int_left_full_sound sc CGt iv1 iv2 x y Hsc0 Hw1 Hw2 Hx Hy Hrel) as Hb.
    destruct (iv_is_bottom (iv_backward_comp_int_left_full sc CGt iv1 iv2)) eqn:Eb; [| exact Hb].
    exfalso. exact (proj1 (iv_is_bottom_spec sc _ (iv_backward_comp_int_left_full_wf sc CGt iv1 iv2 Hsc0 Hw1 Hw2)) Eb (CSInt x) Hb).
  - (* CGe *)
    destruct (weak_l || weak_r); [exact Hx |].
    destruct l as [| m1], r as [| [| [k iv2] [| ? ?]]]; try exact Hx.
    cbv iota zeta.
    simpl in Hy; try contradiction. destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (Z.ltb base_null k); contradiction].
    rewrite ?Z.eqb_refl, ?andb_false_r; cbn [negb andb].
    destruct Hl as [Hsort1 Hfa1], Hr as [_ Hfa2].
    inversion Hfa2 as [| ? ? [_ [Hw2 _]] _]; subst.
    simpl in Hx. destruct (map_lookup base_null m1) as [iv1|] eqn:Hlk; [| contradiction].
    pose proof (proj1 (map_lookup_In m1 base_null iv1 Hsort1) Hlk) as Hin1.
    rewrite Forall_forall in Hfa1. destruct (Hfa1 _ Hin1) as [_ [Hw1 _]]; simpl in *.
    simpl. rewrite cv_map_set_or_remove_lookup, Z.eqb_refl by exact Hsort1.
    pose proof (iv_backward_comp_int_left_full_sound sc CGe iv1 iv2 x y Hsc0 Hw1 Hw2 Hx Hy Hrel) as Hb.
    destruct (iv_is_bottom (iv_backward_comp_int_left_full sc CGe iv1 iv2)) eqn:Eb; [| exact Hb].
    exfalso. exact (proj1 (iv_is_bottom_spec sc _ (iv_backward_comp_int_left_full_wf sc CGe iv1 iv2 Hsc0 Hw1 Hw2)) Eb (CSInt x) Hb).
  - (* CEq *)
    unfold eval_crel, IvalSpec.eval_rel in Hrel; simpl in Hrel. subst y.
    apply (cv_narrow_sound sc l r Hl Hr (CCInt x) Hx Hy).
  - (* CNe *)
    destruct weak_r; [exact Hx |].
    unfold eval_crel, IvalSpec.eval_rel in Hrel; simpl in Hrel.
    unfold cv_diff_if_one.
    destruct l as [| m1], r as [| [| [k iv2] [| ? ?]]]; try exact Hx.
    destruct (ival_cardinal_zero_or_one iv2) eqn:Ec01; [| exact Hx].
    destruct (map_lookup k m1) as [iv1|] eqn:Hlk; [| exact Hx].
    destruct Hl as [Hsort1 Hfa1], Hr as [_ Hfa2].
    simpl in Hy. destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (Z.ltb base_null k); contradiction].
    inversion Hfa2 as [| ? ? [_ [Hw2 _]] _]; subst.
    assert (Hnx : ~ gamma_cval (CVMap [(base_null, iv2)]) (CCInt x)).
    { intro Hrx. simpl in Hrx.
      destruct iv2 as [s2 | | | t2]; simpl in *; try contradiction.
      * pose proof (proj1 (ival_cardinal_zero_or_one_int_iff sc (ISet s2) Hw2 I) Ec01 x y Hrx Hy); lia.
      * pose proof (proj1 (ival_cardinal_zero_or_one_int_iff sc (ITop t2) Hw2 I) Ec01 x y Hrx Hy); lia. }
    pose proof (cv_diff_if_one_sound_int sc (CVMap m1) (CVMap [(base_null, iv2)]) x Hsc0
                  (conj Hsort1 Hfa1) (conj I Hfa2) Hx Hnx) as Hd.
    unfold cv_diff_if_one in Hd. rewrite Ec01, Hlk in Hd. exact Hd.
Qed.

(** ========================================================================= *)
(** Section 4: [cv_cast_int_to_int_v2] & [cv_reinterpret_as_int_v2]           *)
(** ========================================================================= *)

Local Arguments cv_topify_with_origin : simpl never.

Definition cv_to_int_v2 (sc : Z) (on_null : Z -> bool -> ival -> ival)
  (org : origin) (ptr_size size : Z) (signed : bool) (v : cval) : cval :=
  match v with
  | CVTop bs o => CVTop bs o
  | CVMap m =>
      let int_part := match map_lookup base_null m with Some iv => iv | None => iv_bottom end in
      let ptr_part := cv_map_remove base_null m in
      let int_part' := on_null size signed int_part in
      let m' := cv_map_set_or_remove base_null int_part' ptr_part in
      let no_garble := Z.leb ptr_size size || match ptr_part with [] => true | _ => false end in
      if no_garble then CVMap m' else cv_topify_with_origin org (CVMap m')
  end.

Definition cv_cast_int_to_int_v2 (sc : Z) (org : origin)
  (ptr_size size : Z) (signed : bool) (v : cval) : cval :=
  cv_to_int_v2 sc (fun sz sg iv => iv_cast_int_to_int sc sz sg iv) org ptr_size size signed v.

Definition cv_reinterpret_as_int_v2 (sc : Z) (org : origin)
  (ptr_size size : Z) (signed : bool) (v : cval) : cval :=
  cv_to_int_v2 sc (fun sz sg iv => ival_reinterpret_as_int_v2 sc sg sz iv) org ptr_size size signed v.

Lemma cv_to_int_v2_wf : forall sc on_null org ptr_size size signed v,
  0 <= sc ->
  (forall iv, wf_ival sc iv -> wf_ival sc (on_null size signed iv)) ->
  wf_cval sc v ->
  wf_cval sc (cv_to_int_v2 sc on_null org ptr_size size signed v).
Proof.
  intros sc on_null org ptr_size size signed [bs o | m] Hsc Hon Hwf; simpl; [exact Hwf |].
  destruct Hwf as [Hsort Hfa].
  assert (Hint_wf : wf_ival sc (match map_lookup base_null m with Some iv => iv | None => iv_bottom end)).
  { destruct (map_lookup base_null m) as [iv|] eqn:E; [| apply iv_bottom_wf; exact Hsc].
    apply map_lookup_In in E; [| exact Hsort]. rewrite Forall_forall in Hfa.
    destruct (Hfa _ E) as [_ [H _]]; exact H. }
  assert (Hptr_wf : wf_cval sc (CVMap (cv_map_remove base_null m)))
    by (split; [apply cv_map_remove_sorted; exact Hsort | apply cv_map_remove_Forall; exact Hfa]).
  assert (Hm'_wf : wf_cval sc (CVMap (cv_map_set_or_remove base_null
                     (on_null size signed (match map_lookup base_null m with Some iv => iv | None => iv_bottom end))
                     (cv_map_remove base_null m)))).
  { apply cv_map_set_or_remove_wf; try assumption.
    - unfold base_null; lia.
    - apply Hon; exact Hint_wf.
    - unfold base_null; lia. }
  destruct (Z.leb ptr_size size || match cv_map_remove base_null m with [] => true | _ => false end).
  - exact Hm'_wf.
  - apply cv_topify_with_origin_wf; exact Hm'_wf.
Qed.

Theorem cv_cast_int_to_int_v2_wf : forall sc org ptr_size size signed v,
  0 <= sc -> wf_cval sc v ->
  wf_cval sc (cv_cast_int_to_int_v2 sc org ptr_size size signed v).
Proof.
  intros sc org ptr_size size signed v Hsc Hwf.
  apply cv_to_int_v2_wf; [exact Hsc | intros iv Hiv; apply iv_cast_int_to_int_wf; assumption | exact Hwf].
Qed.

Theorem cv_cast_int_to_int_v2_sound_int : forall sc org ptr_size size signed v z,
  0 <= sc -> wf_cval sc v -> 1 <= size ->
  gamma_cval v (CCInt z) ->
  gamma_cval (cv_cast_int_to_int_v2 sc org ptr_size size signed v)
             (CCInt (IvalSpec.z_cast size signed z)).
Proof.
  intros sc org ptr_size size signed [bs o | m] z Hsc Hwf Hsz Hg; simpl in *; [exact I |].
  destruct Hwf as [Hsort Hfa].
  destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
  pose proof (proj1 (map_lookup_In m base_null iv Hsort) Hlk) as Hin.
  rewrite Forall_forall in Hfa. destruct (Hfa _ Hin) as [_ [Hiv _]]; simpl in *.
  set (m' := cv_map_set_or_remove base_null (iv_cast_int_to_int sc size signed iv) (cv_map_remove base_null m)).
  assert (Hm'_g : gamma_cval (CVMap m') (CCInt (IvalSpec.z_cast size signed z))).
  { simpl. unfold m'. rewrite cv_map_set_or_remove_lookup, Z.eqb_refl by (apply cv_map_remove_sorted; exact Hsort).
    pose proof (iv_cast_int_to_int_sound sc size signed iv Hiv Hsz z Hg) as Hc.
    destruct (iv_is_bottom (iv_cast_int_to_int sc size signed iv)) eqn:Eb; [| exact Hc].
    exfalso. exact (proj1 (iv_is_bottom_spec sc _ (iv_cast_int_to_int_wf sc size signed iv Hsc Hiv)) Eb (CSInt _) Hc). }
  destruct (Z.leb ptr_size size || match cv_map_remove base_null m with [] => true | _ => false end).
  - exact Hm'_g.
  - apply cv_topify_with_origin_sound with (sc := sc); [| exact Hm'_g].
    apply cv_map_set_or_remove_wf; try (unfold base_null; lia);
      [apply iv_cast_int_to_int_wf; assumption
      | split; [apply cv_map_remove_sorted; exact Hsort | apply cv_map_remove_Forall; rewrite Forall_forall; exact Hfa]].
Qed.

Theorem cv_cast_int_to_int_v2_sound_ptr : forall sc org ptr_size size signed v b ofs,
  0 <= sc -> wf_cval sc v ->
  gamma_cval v (CCPtr b ofs) ->
  gamma_cval (cv_cast_int_to_int_v2 sc org ptr_size size signed v) (CCPtr b ofs).
Proof.
  intros sc org ptr_size size signed [bs o | m] b ofs Hsc Hwf Hg; simpl in *; [exact Hg |].
  destruct Hwf as [Hsort Hfa]. destruct Hg as [Hbpos Hg].
  set (iv0 := match map_lookup base_null m with Some iv => iv | None => iv_bottom end).
  assert (Hiv0 : wf_ival sc iv0).
  { unfold iv0. destruct (map_lookup base_null m) as [iv|] eqn:E; [| apply iv_bottom_wf; exact Hsc].
    apply map_lookup_In in E; [| exact Hsort]. rewrite Forall_forall in Hfa.
    destruct (Hfa _ E) as [_ [H _]]; exact H. }
  set (m' := cv_map_set_or_remove base_null (iv_cast_int_to_int sc size signed iv0) (cv_map_remove base_null m)).
  assert (Hm'_g : gamma_cval (CVMap m') (CCPtr b ofs)).
  { simpl. split; [exact Hbpos |].
    unfold m'. rewrite cv_map_set_or_remove_lookup by (apply cv_map_remove_sorted; exact Hsort).
    destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia |].
    rewrite cv_map_remove_lookup by exact Hsort.
    destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | exact Hg]. }
  destruct (Z.leb ptr_size size || match cv_map_remove base_null m with [] => true | _ => false end).
  - exact Hm'_g.
  - apply cv_topify_with_origin_sound with (sc := sc); [| exact Hm'_g].
    apply cv_map_set_or_remove_wf; try (unfold base_null; lia);
      [apply iv_cast_int_to_int_wf; assumption
      | split; [apply cv_map_remove_sorted; exact Hsort | apply cv_map_remove_Forall; exact Hfa]].
Qed.

Theorem cv_reinterpret_as_int_v2_wf : forall sc org ptr_size size signed v,
  0 <= sc -> wf_cval sc v ->
  wf_cval sc (cv_reinterpret_as_int_v2 sc org ptr_size size signed v).
Proof.
  intros sc org ptr_size size signed v Hsc Hwf.
  apply cv_to_int_v2_wf; [exact Hsc | intros iv Hiv; apply ival_reinterpret_as_int_v2_wf; assumption | exact Hwf].
Qed.

Theorem cv_reinterpret_as_int_v2_sound_int : forall sc org ptr_size size signed v z,
  0 <= sc -> wf_cval sc v -> 1 <= size ->
  gamma_cval v (CCInt z) ->
  gamma_cval (cv_reinterpret_as_int_v2 sc org ptr_size size signed v)
             (CCInt (IvalSpec.z_cast size signed z)).
Proof.
  intros sc org ptr_size size signed [bs o | m] z Hsc Hwf Hsz Hg; simpl in *; [exact I |].
  destruct Hwf as [Hsort Hfa].
  destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
  pose proof (proj1 (map_lookup_In m base_null iv Hsort) Hlk) as Hin.
  rewrite Forall_forall in Hfa. destruct (Hfa _ Hin) as [_ [Hiv _]]; simpl in *.
  set (m' := cv_map_set_or_remove base_null (ival_reinterpret_as_int_v2 sc signed size iv) (cv_map_remove base_null m)).
  assert (Hm'_g : gamma_cval (CVMap m') (CCInt (IvalSpec.z_cast size signed z))).
  { simpl. unfold m'. rewrite cv_map_set_or_remove_lookup, Z.eqb_refl by (apply cv_map_remove_sorted; exact Hsort).
    pose proof (ival_reinterpret_as_int_v2_sound_int sc signed size iv z Hsc Hiv Hsz Hg) as Hc.
    destruct (iv_is_bottom (ival_reinterpret_as_int_v2 sc signed size iv)) eqn:Eb; [| exact Hc].
    exfalso. exact (proj1 (iv_is_bottom_spec sc _ (ival_reinterpret_as_int_v2_wf sc signed size iv Hsc Hiv)) Eb (CSInt _) Hc). }
  destruct (Z.leb ptr_size size || match cv_map_remove base_null m with [] => true | _ => false end).
  - exact Hm'_g.
  - apply cv_topify_with_origin_sound with (sc := sc); [| exact Hm'_g].
    apply cv_map_set_or_remove_wf; try (unfold base_null; lia);
      [apply ival_reinterpret_as_int_v2_wf; assumption
      | split; [apply cv_map_remove_sorted; exact Hsort | apply cv_map_remove_Forall; rewrite Forall_forall; exact Hfa]].
Qed.

(** ========================================================================= *)
(** Section 5: Multi-base [cv_add_untyped_v2], [cv_add_untyped_under],        *)
(**            and [cv_sub_untyped_pointwise_v2]                              *)
(** ========================================================================= *)

Fixpoint cv_map_shift (sc : Z) (ofs : ival) (m : list (base_id * ival))
  : list (base_id * ival) :=
  match m with
  | [] => []
  | (b, iv) :: rest =>
      let iv' := iv_add_int_v2 sc iv ofs in
      if iv_is_bottom iv' then cv_map_shift sc ofs rest
      else (b, iv') :: cv_map_shift sc ofs rest
  end.

Definition cv_shift (sc : Z) (ofs : ival) (v : cval) : cval :=
  if iv_is_bottom ofs then cv_bottom
  else
    match v with
    | CVTop bs o => CVTop bs o
    | CVMap m => CVMap (cv_map_shift sc ofs m)
    end.

Lemma iv_add_int_v2_int_only : forall sc v1 v2,
  ival_is_int_only (iv_add_int_v2 sc v1 v2).
Proof.
  intros sc [[| ? [| ? ?]] | | | ?] [[| ? [| ? ?]] | | | ?];
    unfold iv_add_int_v2, iv_add_singleton, is_promote_or_set, iv_of_itv;
    repeat match goal with |- context [match ?e with _ => _ end] => destruct e end;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; exact I.
Qed.

Lemma cv_map_shift_keys_sub : forall sc ofs m k,
  In k (map fst (cv_map_shift sc ofs m)) -> In k (map fst m).
Proof.
  intros sc ofs m. induction m as [| [b iv] rest IH]; intros k Hin; simpl in *; [exact Hin |].
  destruct (iv_is_bottom (iv_add_int_v2 sc iv ofs)); simpl in *.
  - right; apply IH; exact Hin.
  - destruct Hin as [<- | Hin']; [left; reflexivity | right; apply IH; exact Hin'].
Qed.

Lemma cv_map_shift_wf : forall sc ofs m,
  0 <= sc -> wf_ival sc ofs -> wf_cval sc (CVMap m) ->
  wf_cval sc (CVMap (cv_map_shift sc ofs m)).
Proof.
  intros sc ofs m Hsc Hofs [Hsort Hfa].
  induction m as [| [b iv] rest IH]; simpl; [split; [exact I | constructor] |].
  cbn [map fst] in Hsort. apply sorted_strict_cons_iff in Hsort. destruct Hsort as [Hrest Hlt].
  inversion Hfa as [| ? ? [Hb0 [Hiv [Hnb Hint]]] Hfa_rest]; subst; simpl in *.
  destruct (IH Hrest Hfa_rest) as [Hsr Hfr].
  destruct (iv_is_bottom (iv_add_int_v2 sc iv ofs)) eqn:Eb; [split; assumption |].
  split.
  - cbn [map fst]. apply sorted_strict_cons_iff. split; [exact Hsr |].
    intros k Hk. apply Hlt. eapply cv_map_shift_keys_sub; eassumption.
  - constructor; [| exact Hfr].
    unfold wf_cval_entry; simpl. repeat split; try assumption.
    + apply iv_add_int_v2_wf; assumption.
    + destruct (iv_add_int_v2 sc iv ofs) as [[| ? ?] | | |]; simpl in *; try discriminate; exact I.
    + intro; apply iv_add_int_v2_int_only.
Qed.

Lemma cv_map_shift_lookup : forall sc ofs m b,
  sorted_strict (map fst m) ->
  map_lookup b (cv_map_shift sc ofs m) =
  match map_lookup b m with
  | Some iv =>
      let iv' := iv_add_int_v2 sc iv ofs in
      if iv_is_bottom iv' then None else Some iv'
  | None => None
  end.
Proof.
  intros sc ofs m. induction m as [| [k iv] rest IH]; intros b Hsort; simpl; [reflexivity |].
  cbn [map fst] in Hsort. apply sorted_strict_cons_iff in Hsort. destruct Hsort as [Hrest Hlt].
  destruct (iv_is_bottom (iv_add_int_v2 sc iv ofs)) eqn:Eb.
  - rewrite IH by exact Hrest.
    destruct (Z.eqb_spec k b) as [-> | Hne].
    + destruct (map_lookup b rest) as [iv'|] eqn:E; [| rewrite Eb; reflexivity].
      apply map_lookup_In in E; [| exact Hrest].
      assert (Hin : In b (map fst rest)) by (apply in_map_iff; exists (b, iv'); auto).
      specialize (Hlt b Hin); lia.
    + destruct (Z.ltb_spec b k) as [Hbk | Hgk]; [| reflexivity].
      destruct (map_lookup b rest) as [iv'|] eqn:E; [| reflexivity].
      apply map_lookup_In in E; [| exact Hrest].
      assert (Hin : In b (map fst rest)) by (apply in_map_iff; exists (b, iv'); auto).
      specialize (Hlt b Hin); lia.
  - simpl. destruct (Z.eqb_spec k b); [rewrite Eb; reflexivity |].
    destruct (Z.ltb_spec b k); [reflexivity |].
    apply IH; exact Hrest.
Qed.

Definition cv_add_untyped_v2 (sc : Z) (org : origin) (factor : Z) (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else if Z.eqb factor (-1) then
    match v1, v2 with
    | CVMap [(b1, o1)], CVMap [(b2, o2)] =>
        if Z.eqb b1 b2 then cv_inject_ival (iv_sub_int_v2 sc o1 o2)
        else if Z.eqb b2 0 then cv_shift sc (iv_scale sc (-1) o2) v1
        else cv_topify_with_origin org (cv_join sc v1 v2)
    | _, CVMap [(b2, o2)] =>
        if Z.eqb b2 0 then cv_shift sc (iv_scale sc (-1) o2) v1
        else cv_topify_with_origin org (cv_join sc v1 v2)
    | _, _ => cv_topify_with_origin org (cv_join sc v1 v2)
    end
  else if Z.eqb factor 1 then
    match v2 with
    | CVMap [(b2, o2)] =>
        if Z.eqb b2 0 then cv_shift sc o2 v1
        else
          match v1 with
          | CVMap [(b1, o1)] =>
              if Z.eqb b1 0 then cv_shift sc o1 v2
              else cv_topify_with_origin org (cv_join sc v1 v2)
          | _ => cv_topify_with_origin org (cv_join sc v1 v2)
          end
    | _ =>
        match v1 with
        | CVMap [(b1, o1)] =>
            if Z.eqb b1 0 then cv_shift sc o1 v2
            else cv_topify_with_origin org (cv_join sc v1 v2)
        | _ => cv_topify_with_origin org (cv_join sc v1 v2)
        end
    end
  else
    match v2 with
    | CVMap [(b2, o2)] =>
        if Z.eqb b2 0 then cv_shift sc (iv_scale sc factor o2) v1
        else cv_topify_with_origin org (cv_join sc v1 v2)
    | _ => cv_topify_with_origin org (cv_join sc v1 v2)
    end.

Lemma cv_shift_wf : forall sc ofs v,
  0 <= sc -> wf_ival sc ofs -> wf_cval sc v ->
  wf_cval sc (cv_shift sc ofs v).
Proof.
  intros sc ofs [bs o | m] Hsc Hofs Hwf; unfold cv_shift;
    destruct (iv_is_bottom ofs); try apply cv_bottom_wf; try exact Hwf.
  apply cv_map_shift_wf; assumption.
Qed.

Theorem cv_add_untyped_v2_wf : forall sc org factor v1 v2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_add_untyped_v2 sc org factor v1 v2).
Proof.
  intros sc org factor v1 v2 Hsc H1 H2.
  unfold cv_add_untyped_v2.
  destruct (cv_is_bottom v1 || cv_is_bottom v2); [apply cv_bottom_wf |].
  assert (Htop : wf_cval sc (cv_topify_with_origin org (cv_join sc v1 v2)))
    by (apply cv_topify_with_origin_wf, cv_join_wf; assumption).
  destruct (Z.eqb factor (-1)).
  - destruct v1 as [| [| [b1 o1] [| ? ?]]], v2 as [| [| [b2 o2] [| ? ?]]];
      try exact Htop;
      try (destruct (Z.eqb b2 0); [| exact Htop];
           destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _];
           apply cv_shift_wf; [exact Hsc | apply iv_scale_wf; assumption | exact H1]).
    destruct (Z.eqb b1 b2).
    + destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
      inversion Hfa1 as [| ? ? [_ [Hw1 _]] _]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
      apply cv_inject_ival_wf; apply iv_sub_int_v2_wf; assumption.
    + destruct (Z.eqb b2 0); [| exact Htop].
      destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
      apply cv_shift_wf; [exact Hsc | apply iv_scale_wf; assumption | exact H1].
  - destruct (Z.eqb factor 1).
    + destruct v2 as [| [| [b2 o2] [| ? ?]]];
        [| | destruct (Z.eqb b2 0) |];
        try (destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _];
             apply cv_shift_wf; assumption);
        (destruct v1 as [| [| [b1 o1] [| ? ?]]]; try exact Htop;
         destruct (Z.eqb b1 0); [| exact Htop];
         destruct H1 as [_ Hfa1]; inversion Hfa1 as [| ? ? [_ [Hw1 _]] _];
         apply cv_shift_wf; assumption).
    + destruct v2 as [| [| [b2 o2] [| ? ?]]]; try exact Htop.
      destruct (Z.eqb b2 0); [| exact Htop].
      destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
      apply cv_shift_wf; [exact Hsc | apply iv_scale_wf; assumption | exact H1].
Qed.

Lemma cv_shift_sound_int : forall sc ofs v z1 z2,
  0 <= sc -> wf_ival sc ofs -> wf_cval sc v ->
  gamma_cval v (CCInt z1) -> gamma_ival_int ofs z2 ->
  gamma_cval (cv_shift sc ofs v) (CCInt (z1 + z2)).
Proof.
  intros sc ofs [bs o | m] z1 z2 Hsc Hofs Hwf Hg1 Hg2; unfold cv_shift.
  - destruct (iv_is_bottom ofs) eqn:Eb; [exfalso; exact (proj1 (iv_is_bottom_spec sc ofs Hofs) Eb (CSInt z2) Hg2) | exact I].
  - destruct (iv_is_bottom ofs) eqn:Eb; [exfalso; exact (proj1 (iv_is_bottom_spec sc ofs Hofs) Eb (CSInt z2) Hg2) |].
    destruct Hwf as [Hsort Hfa]. simpl in *.
    rewrite cv_map_shift_lookup by exact Hsort.
    destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
    pose proof (proj1 (map_lookup_In m base_null iv Hsort) Hlk) as Hin.
    rewrite Forall_forall in Hfa. destruct (Hfa _ Hin) as [_ [Hiv _]]; simpl in *.
    pose proof (iv_add_int_v2_sound sc iv ofs z1 z2 Hiv Hofs Hg1 Hg2) as Ha.
    destruct (iv_is_bottom (iv_add_int_v2 sc iv ofs)) eqn:Eb'; [| exact Ha].
    exfalso. exact (proj1 (iv_is_bottom_spec sc _ (iv_add_int_v2_wf sc iv ofs Hsc Hiv Hofs)) Eb' (CSInt _) Ha).
Qed.

Lemma cv_shift_sound_ptr : forall sc ofs v b o1 z2,
  0 <= sc -> wf_ival sc ofs -> wf_cval sc v ->
  gamma_cval v (CCPtr b o1) -> gamma_ival_int ofs z2 ->
  gamma_cval (cv_shift sc ofs v) (CCPtr b (o1 + z2)).
Proof.
  intros sc ofs [bs o | m] b o1 z2 Hsc Hofs Hwf Hg1 Hg2; unfold cv_shift.
  - destruct (iv_is_bottom ofs) eqn:Eb; [exfalso; exact (proj1 (iv_is_bottom_spec sc ofs Hofs) Eb (CSInt z2) Hg2) | exact Hg1].
  - destruct (iv_is_bottom ofs) eqn:Eb; [exfalso; exact (proj1 (iv_is_bottom_spec sc ofs Hofs) Eb (CSInt z2) Hg2) |].
    destruct Hwf as [Hsort Hfa]. destruct Hg1 as [Hbpos Hg1]. simpl in *.
    split; [exact Hbpos |].
    rewrite cv_map_shift_lookup by exact Hsort.
    destruct (map_lookup b m) as [iv|] eqn:Hlk; [| contradiction].
    pose proof (proj1 (map_lookup_In m b iv Hsort) Hlk) as Hin.
    rewrite Forall_forall in Hfa. destruct (Hfa _ Hin) as [_ [Hiv _]]; simpl in *.
    pose proof (iv_add_int_v2_sound sc iv ofs o1 z2 Hiv Hofs Hg1 Hg2) as Ha.
    destruct (iv_is_bottom (iv_add_int_v2 sc iv ofs)) eqn:Eb'; [| exact Ha].
    exfalso. exact (proj1 (iv_is_bottom_spec sc _ (iv_add_int_v2_wf sc iv ofs Hsc Hiv Hofs)) Eb' (CSInt _) Ha).
Qed.

Theorem cv_add_untyped_v2_sound_int : forall sc org factor v1 v2 z1 z2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_add_untyped_v2 sc org factor v1 v2) (CCInt (z1 + factor * z2)).
Proof.
  intros sc org factor v1 v2 z1 z2 Hsc H1 H2 Hg1 Hg2.
  assert (Hnb1 : cv_is_bottom v1 = false).
  { destruct (cv_is_bottom v1) eqn:E; [exfalso; eapply cv_is_bottom_sound; eauto | reflexivity]. }
  assert (Hnb2 : cv_is_bottom v2 = false).
  { destruct (cv_is_bottom v2) eqn:E; [exfalso; eapply cv_is_bottom_sound; eauto | reflexivity]. }
  unfold cv_add_untyped_v2. rewrite Hnb1, Hnb2; simpl.
  assert (Htop : gamma_cval (cv_topify_with_origin org (cv_join sc v1 v2)) (CCInt (z1 + factor * z2))).
  { unfold cv_topify_with_origin.
    pose proof (cv_join_sound sc v1 v2 H1 H2 (CCInt z1) (or_introl Hg1)) as Hj.
    destruct (cv_join sc v1 v2) as [| [| ? ?]]; [exact I | contradiction | exact I]. }
  destruct (Z.eqb_spec factor (-1)) as [-> | Hf1].
  - destruct v1 as [| [| [b1 o1] [| ? ?]]], v2 as [| [| [b2 o2] [| ? ?]]];
      try exact Htop;
      try (destruct (Z.eqb_spec b2 0) as [-> |]; try exact Htop;
           destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _];
           simpl in Hg2;
           apply (cv_shift_sound_int sc (iv_scale sc (-1) o2) _ z1 ((-1) * z2) Hsc
                    (iv_scale_wf sc (-1) o2 Hsc Hw2) H1 Hg1 (iv_scale_sound sc (-1) o2 z2 Hw2 Hg2))).
    destruct (Z.eqb_spec b1 b2) as [<- | Hne].
    + simpl in Hg1, Hg2.
      destruct (Z.eqb_spec b1 base_null) as [-> |]; [| destruct (Z.ltb base_null b1); contradiction].
      destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
      inversion Hfa1 as [| ? ? [_ [Hw1 _]] _]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
      replace (z1 + -1 * z2) with (z1 - z2) by lia.
      apply cv_inject_ival_sound_int. apply iv_sub_int_v2_sound; assumption.
    + destruct (Z.eqb_spec b2 0) as [-> |]; try exact Htop.
      destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
      simpl in Hg2.
      apply (cv_shift_sound_int sc (iv_scale sc (-1) o2) _ z1 ((-1) * z2) Hsc
               (iv_scale_wf sc (-1) o2 Hsc Hw2) H1 Hg1 (iv_scale_sound sc (-1) o2 z2 Hw2 Hg2)).
  - destruct (Z.eqb_spec factor 1) as [-> | Hf2].
    + replace (z1 + 1 * z2) with (z1 + z2) in * by lia.
      destruct v2 as [| [| [b2 o2] [| ? ?]]];
        [| | destruct (Z.eqb_spec b2 0) as [-> |] |];
        try (destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _];
             simpl in Hg2; apply cv_shift_sound_int; assumption);
        (destruct v1 as [| [| [b1 o1] [| ? ?]]]; try exact Htop;
         destruct (Z.eqb_spec b1 0) as [-> |]; try exact Htop;
         destruct H1 as [_ Hfa1]; inversion Hfa1 as [| ? ? [_ [Hw1 _]] _];
         simpl in Hg1; replace (z1 + z2) with (z2 + z1) by lia;
         apply cv_shift_sound_int; assumption).
    + destruct v2 as [| [| [b2 o2] [| ? ?]]]; try exact Htop.
      destruct (Z.eqb_spec b2 0) as [-> |]; try exact Htop.
      destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
      simpl in Hg2.
      apply (cv_shift_sound_int sc (iv_scale sc factor o2) _ z1 (factor * z2) Hsc
               (iv_scale_wf sc factor o2 Hsc Hw2) H1 Hg1 (iv_scale_sound sc factor o2 z2 Hw2 Hg2)).
Qed.

Theorem cv_add_untyped_v2_sound_ptr_int : forall sc org factor v1 v2 b o1 z2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCPtr b o1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_add_untyped_v2 sc org factor v1 v2) (CCPtr b (o1 + factor * z2)).
Proof.
  intros sc org factor v1 v2 b o1 z2 Hsc H1 H2 Hg1 Hg2.
  assert (Hnb1 : cv_is_bottom v1 = false).
  { destruct (cv_is_bottom v1) eqn:E; [exfalso; eapply cv_is_bottom_sound; eauto | reflexivity]. }
  assert (Hnb2 : cv_is_bottom v2 = false).
  { destruct (cv_is_bottom v2) eqn:E; [exfalso; eapply cv_is_bottom_sound; eauto | reflexivity]. }
  unfold cv_add_untyped_v2. rewrite Hnb1, Hnb2; simpl.
  assert (Htop : gamma_cval (cv_topify_with_origin org (cv_join sc v1 v2)) (CCPtr b (o1 + factor * z2))).
  { pose proof (cv_join_wf sc v1 v2 H1 H2) as Hjw.
    pose proof (cv_join_sound sc v1 v2 H1 H2 (CCPtr b o1) (or_introl Hg1)) as Hjg.
    pose proof (cv_topify_with_origin_sound sc org (cv_join sc v1 v2) (CCPtr b o1) Hjw Hjg) as Ht.
    unfold cv_topify_with_origin in *. destruct (cv_join sc v1 v2) as [| [| ? ?]]; exact Ht. }
  destruct (Z.eqb_spec factor (-1)) as [-> | Hf1].
  - destruct v1 as [| [| [b1 iv1] [| ? ?]]], v2 as [| [| [b2 iv2] [| ? ?]]];
      try exact Htop;
      try (destruct (Z.eqb_spec b2 0) as [-> |]; try exact Htop;
           destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _];
           simpl in Hg2;
           apply (cv_shift_sound_ptr sc (iv_scale sc (-1) iv2) _ b o1 ((-1) * z2) Hsc
                    (iv_scale_wf sc (-1) iv2 Hsc Hw2) H1 Hg1 (iv_scale_sound sc (-1) iv2 z2 Hw2 Hg2))).
    destruct (Z.eqb_spec b1 b2) as [<- | Hne].
    + simpl in Hg1, Hg2. destruct Hg1 as [Hbpos Hg1].
      destruct (Z.eqb_spec b1 b) as [-> |]; [| destruct (Z.ltb b b1); contradiction].
      destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b); contradiction].
    + destruct (Z.eqb_spec b2 0) as [-> |]; try exact Htop.
      destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
      simpl in Hg2.
      apply (cv_shift_sound_ptr sc (iv_scale sc (-1) iv2) _ b o1 ((-1) * z2) Hsc
               (iv_scale_wf sc (-1) iv2 Hsc Hw2) H1 Hg1 (iv_scale_sound sc (-1) iv2 z2 Hw2 Hg2)).
  - destruct (Z.eqb_spec factor 1) as [-> | Hf2].
    + replace (o1 + 1 * z2) with (o1 + z2) in * by lia.
      destruct v2 as [| [| [b2 iv2] [| ? ?]]];
        [| | destruct (Z.eqb_spec b2 0) as [-> |] |];
        try (destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _];
             simpl in Hg2; apply cv_shift_sound_ptr; assumption);
        (destruct v1 as [| [| [b1 iv1] [| ? ?]]]; try exact Htop;
         destruct (Z.eqb_spec b1 0) as [-> |]; try exact Htop;
         destruct Hg1 as [Hbpos Hg1]; destruct b; simpl in Hg1; try lia; contradiction).
    + destruct v2 as [| [| [b2 iv2] [| ? ?]]]; try exact Htop.
      destruct (Z.eqb_spec b2 0) as [-> |]; try exact Htop.
      destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
      simpl in Hg2.
      apply (cv_shift_sound_ptr sc (iv_scale sc factor iv2) _ b o1 (factor * z2) Hsc
               (iv_scale_wf sc factor iv2 Hsc Hw2) H1 Hg1 (iv_scale_sound sc factor iv2 z2 Hw2 Hg2)).
Qed.

(** Under-approximating [cv_add_untyped_under] *)

Fixpoint cv_map_shift_under (sc : Z) (ofs : ival) (m : list (base_id * ival))
  : list (base_id * ival) :=
  match m with
  | [] => []
  | (b, iv) :: rest =>
      let iv' := iv_add_under sc iv ofs in
      if iv_is_bottom iv' then cv_map_shift_under sc ofs rest
      else (b, iv') :: cv_map_shift_under sc ofs rest
  end.

Definition cv_shift_under (sc : Z) (ofs : ival) (v : cval) : cval :=
  if iv_is_bottom ofs then cv_bottom
  else
    match v with
    | CVTop _ _ => cv_bottom
    | CVMap m => CVMap (cv_map_shift_under sc ofs m)
    end.

Definition cv_add_untyped_under (sc : Z) (factor : Z) (v1 v2 : cval) : cval :=
  if Z.eqb factor (-1) then
    match v1, v2 with
    | CVMap [(b1, o1)], CVMap [(b2, o2)] =>
        if Z.eqb b1 b2 then cv_inject_ival (iv_add_under sc o1 (iv_neg sc o2))
        else cv_bottom
    | _, _ => cv_bottom
    end
  else
    match v2 with
    | CVMap [(b2, o2)] =>
        if Z.eqb b2 0 then
          let ofs := if Z.eqb factor 1 then o2 else iv_scale sc factor o2 in
          cv_shift_under sc ofs v1
        else cv_bottom
    | _ => cv_bottom
    end.

Lemma iv_add_under_int_only : forall sc v1 v2,
  ival_is_int_only (iv_add_under sc v1 v2).
Proof.
  intros sc [[| a1 s1] | | | t1] [[| a2 s2] | | | t2]; unfold iv_add_under;
    try exact I;
    try apply iv_of_itv_int_only;
    try apply iv_of_itv_or_bottom_int_only.
  destruct (Z.leb (Z.of_nat (length (is_map2 Z.add (a1 :: s1) (a2 :: s2)))) sc); exact I.
Qed.

Lemma cv_map_shift_under_keys_sub : forall sc ofs m k,
  In k (map fst (cv_map_shift_under sc ofs m)) -> In k (map fst m).
Proof.
  intros sc ofs m. induction m as [| [b iv] rest IH]; intros k Hin; simpl in *; [exact Hin |].
  destruct (iv_is_bottom (iv_add_under sc iv ofs)); simpl in *.
  - right; apply IH; exact Hin.
  - destruct Hin as [<- | Hin']; [left; reflexivity | right; apply IH; exact Hin'].
Qed.

Lemma cv_map_shift_under_wf : forall sc ofs m,
  0 <= sc -> wf_ival sc ofs -> wf_cval sc (CVMap m) ->
  wf_cval sc (CVMap (cv_map_shift_under sc ofs m)).
Proof.
  intros sc ofs m Hsc Hofs [Hsort Hfa].
  induction m as [| [b iv] rest IH]; simpl; [split; [exact I | constructor] |].
  cbn [map fst] in Hsort. apply sorted_strict_cons_iff in Hsort. destruct Hsort as [Hrest Hlt].
  inversion Hfa as [| ? ? [Hb0 [Hiv [Hnb Hint]]] Hfa_rest]; subst; simpl in *.
  destruct (IH Hrest Hfa_rest) as [Hsr Hfr].
  destruct (iv_is_bottom (iv_add_under sc iv ofs)) eqn:Eb; [split; assumption |].
  split.
  - cbn [map fst]. apply sorted_strict_cons_iff. split; [exact Hsr |].
    intros k Hk. apply Hlt. eapply cv_map_shift_under_keys_sub; eassumption.
  - constructor; [| exact Hfr].
    unfold wf_cval_entry; simpl. repeat split; try assumption.
    + apply iv_add_under_wf; assumption.
    + destruct (iv_add_under sc iv ofs) as [[| ? ?] | | |]; simpl in *; try discriminate; exact I.
    + intro; apply iv_add_under_int_only.
Qed.

Theorem cv_add_untyped_under_wf : forall sc factor v1 v2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_add_untyped_under sc factor v1 v2).
Proof.
  intros sc factor v1 v2 Hsc H1 H2. unfold cv_add_untyped_under.
  destruct (Z.eqb factor (-1)).
  - destruct v1 as [| [| [b1 o1] [| ? ?]]], v2 as [| [| [b2 o2] [| ? ?]]]; try apply cv_bottom_wf.
    destruct (Z.eqb b1 b2); [| apply cv_bottom_wf].
    destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
    inversion Hfa1 as [| ? ? [_ [Hw1 _]] _]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
    apply cv_inject_ival_wf; apply iv_add_under_wf; [exact Hsc | exact Hw1 | apply iv_neg_wf; exact Hw2].
  - destruct v2 as [| [| [b2 o2] [| ? ?]]]; try apply cv_bottom_wf.
    destruct (Z.eqb b2 0); [| apply cv_bottom_wf].
    destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
    unfold cv_shift_under; cbv zeta.
    set (ofs := if Z.eqb factor 1 then o2 else iv_scale sc factor o2).
    destruct (iv_is_bottom ofs); [apply cv_bottom_wf |].
    destruct v1 as [| m1]; [apply cv_bottom_wf |].
    apply cv_map_shift_under_wf; [exact Hsc | | exact H1].
    unfold ofs. destruct (Z.eqb factor 1); [exact Hw2 | apply iv_scale_wf; assumption].
Qed.

Lemma cv_map_shift_under_lookup : forall sc ofs m k iv,
  sorted_strict (map fst m) ->
  map_lookup k (cv_map_shift_under sc ofs m) = Some iv ->
  exists iv0, map_lookup k m = Some iv0 /\ iv = iv_add_under sc iv0 ofs.
Proof.
  intros sc ofs m k iv.
  induction m as [| [k0 iv0] rest IH]; intros Hsort Hlu; simpl in *; [discriminate |].
  apply sorted_strict_cons_iff in Hsort as [Hsr Hlt].
  destruct (iv_is_bottom (iv_add_under sc iv0 ofs)) eqn:Eb.
  - destruct (IH Hsr Hlu) as [iv1 [Hl1 ->]].
    destruct (Z.eqb_spec k0 k) as [-> | Hne].
    + exfalso.
      assert (Hin : In k (map fst rest)).
      { clear -Hl1. induction rest as [| [a b] rs IHr]; simpl in *; [discriminate |].
        destruct (Z.eqb_spec a k) as [-> |]; [left; reflexivity |].
        destruct (Z.ltb k a); [discriminate | right; exact (IHr Hl1)]. }
      specialize (Hlt k Hin). lia.
    + destruct (Z.ltb_spec k k0).
      * exfalso.
        assert (Hin : In k (map fst rest)).
        { clear -Hl1. induction rest as [| [a b] rs IHr]; simpl in *; [discriminate |].
          destruct (Z.eqb_spec a k) as [-> |]; [left; reflexivity |].
          destruct (Z.ltb k a); [discriminate | right; exact (IHr Hl1)]. }
        specialize (Hlt k Hin). lia.
      * exists iv1. split; [exact Hl1 | reflexivity].
  - simpl in Hlu.
    destruct (Z.eqb_spec k0 k) as [-> | Hne].
    + inversion Hlu; subst. exists iv0. split; reflexivity.
    + destruct (Z.ltb_spec k k0); [discriminate |].
      exact (IH Hsr Hlu).
Qed.

Theorem cv_add_untyped_under_sound_int : forall sc factor v1 v2 z,
  wf_cval sc v1 -> wf_cval sc v2 ->
  (factor = 1 \/ factor = -1) ->
  (forall f, ~ gamma_cval v2 (CCFloat32 f)) ->
  (forall f, ~ gamma_cval v2 (CCFloat64 f)) ->
  gamma_cval (cv_add_untyped_under sc factor v1 v2) (CCInt z) ->
  (exists x y, gamma_cval v1 (CCInt x) /\ gamma_cval v2 (CCInt y) /\ x + factor * y = z) \/
  (factor = -1 /\ exists b o1 o2, gamma_cval v1 (CCPtr b o1) /\ gamma_cval v2 (CCPtr b o2) /\ o1 - o2 = z).
Proof.
  intros sc factor v1 v2 z H1 H2 Hfac Hnf32 Hnf64 Hg. unfold cv_add_untyped_under in Hg.
  destruct (Z.eqb_spec factor (-1)) as [-> | Hnf].
  - destruct v1 as [| [| [b1 o1] [| ? ?]]], v2 as [| [| [b2 o2] [| ? ?]]];
      simpl in Hg; try contradiction.
    destruct (Z.eqb_spec b1 b2) as [-> |]; [| simpl in Hg; contradiction].
    destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
    inversion Hfa1 as [| ? ? [Hb1 [Hw1 _]] _]; inversion Hfa2 as [| ? ? [Hb2 [Hw2 [_ Hint2]]] _].
    simpl in Hb1, Hb2, Hw1, Hw2, Hint2.
    assert (Hiz : gamma_ival_int (iv_add_under sc o1 (iv_neg sc o2)) z).
    { unfold cv_inject_ival, cv_bottom in Hg.
      destruct (ival_is_bottom_b (iv_add_under sc o1 (iv_neg sc o2))); simpl in Hg;
        [contradiction | unfold base_null in Hg; simpl in Hg; exact Hg]. }
    destruct (iv_add_under_sound sc o1 (iv_neg sc o2) z Hw1 (iv_neg_wf sc o2 Hw2) Hiz)
      as (vx & vy & Hvx & Hvy & Hsum).
    assert (Hy' : gamma_ival_int o2 (- vy)).
    { destruct o2 as [s2 | fv | fv | t2]; cbn [iv_neg] in Hvy.
      - unfold gamma_ival_int, gamma_ival in *; simpl in *.
        apply is_map_sound in Hvy as (vw & Hvw & Hnw).
        replace (- vy) with vw by lia. exact Hvw.
      - destruct (Z.eqb_spec b2 base_null) as [-> | Hnb].
        + destruct (FvalSpec.wf_nonempty 24 128 fv f32_prec_gt_1 f32_prec_lt_emax Hw2) as [f Hf].
          exfalso; apply (Hnf32 f); simpl; exact Hf.
        + exfalso; exact (Hint2 ltac:(unfold base_null in *; lia)).
      - destruct (Z.eqb_spec b2 base_null) as [-> | Hnb].
        + destruct (FvalSpec.wf_nonempty 53 1024 fv f64_prec_gt_1 f64_prec_lt_emax Hw2) as [f Hf].
          exfalso; apply (Hnf64 f); simpl; exact Hf.
        + exfalso; exact (Hint2 ltac:(unfold base_null in *; lia)).
      - apply (proj1 (iv_of_itv_sound sc (IvalArith.neg t2) vy (IvalArith.neg_wf t2 Hw2))) in Hvy.
        destruct t2 as [mn mx r m]. destruct Hw2 as [Hm [Hr [Hmn [Hmx Hord]]]].
        unfold IvalArith.neg in Hvy; simpl in *.
        destruct Hvy as [Hlo [Hhi Hmd]].
        unfold gamma_ival_int, gamma_ival, IvalSpec.gamma; simpl.
        unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
        assert (Hrem : Z.modulo (- vy) m = r).
        { rewrite (IvalArith.mod_opp_compat vy (Z.modulo (- r) m) m Hm Hmd).
          rewrite <- (IvalArith.mod_opp_compat (- r) (Z.modulo (- r) m) m Hm eq_refl).
          rewrite Z.opp_involutive, Z.mod_small by lia. reflexivity. }
        destruct mn, mx; simpl in *; repeat split; try exact I; try lia; exact Hrem. }
    destruct (Z.eqb_spec b2 base_null) as [-> | Hnb].
    + left. exists vx, (- vy). cbn [gamma_cval map_lookup]. try rewrite Z.eqb_refl. repeat split; [exact Hvx | exact Hy' | lia].
    + right. split; [reflexivity |]. exists b2, vx, (- vy).
      cbn [gamma_cval map_lookup]. try rewrite Z.eqb_refl. unfold base_null in *. repeat split; try lia; assumption.
  - destruct Hfac as [-> | ->]; [| contradiction].
    destruct v2 as [| [| [b2 o2] [| ? ?]]]; simpl in Hg; try contradiction.
    destruct (Z.eqb_spec b2 0) as [-> |]; [| simpl in Hg; contradiction].
    destruct H2 as [_ Hfa2]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _]; simpl in Hw2.
    unfold cv_shift_under, cv_bottom in Hg; cbv zeta in Hg.
    destruct (iv_is_bottom o2); [simpl in Hg; contradiction |].
    destruct v1 as [| m1]; [simpl in Hg; contradiction |].
    destruct H1 as [Hsort1 Hfa1]. simpl in Hg.
    destruct (map_lookup base_null (cv_map_shift_under sc o2 m1)) as [iv'|] eqn:Hlu; [| contradiction].
    destruct (cv_map_shift_under_lookup sc o2 m1 base_null iv' Hsort1 Hlu) as [iv0 [Hlu0 ->]].
    assert (Hw0 : wf_ival sc iv0).
    { clear -Hfa1 Hlu0. induction m1 as [| [a b] rs IH]; simpl in *; [discriminate |].
      inversion Hfa1 as [| ? ? [_ [Hwb _]] Hfr]; subst; simpl in Hwb.
      destruct (Z.eqb_spec a base_null); [inversion Hlu0; subst; exact Hwb |].
      destruct (Z.ltb base_null a); [discriminate | exact (IH Hfr Hlu0)]. }
    destruct (iv_add_under_sound sc iv0 o2 z Hw0 Hw2 Hg) as (vx & vw & Hvx & Hvw & Hsum).
    left. exists vx, vw. cbn [gamma_cval map_lookup]. rewrite Hlu0. try rewrite Z.eqb_refl. repeat split; [exact Hvx | exact Hvw | lia].
Qed.

(** Multi-base [cv_sub_untyped_pointwise_v2] *)

Fixpoint cv_map_sub_pointwise (sc : Z) (m1 m2 : list (base_id * ival)) (acc : ival) : ival :=
  match m1 with
  | [] => acc
  | (b, o1) :: rest =>
      let acc' :=
        match map_lookup b m2 with
        | Some o2 => iv_join_int_v2 sc acc (iv_sub_int_v2 sc o1 o2)
        | None => acc
        end in
      cv_map_sub_pointwise sc rest m2 acc'
  end.

Definition cv_sub_untyped_pointwise_v2 (sc : Z) (v1 v2 : cval) : ival :=
  match v1, v2 with
  | CVTop _ _, _ | _, CVTop _ _ => iv_top
  | CVMap m1, CVMap m2 => cv_map_sub_pointwise sc m1 m2 iv_bottom
  end.

Lemma cv_map_sub_pointwise_wf : forall sc m1 m2 acc,
  0 <= sc ->
  Forall (wf_cval_entry sc) m1 ->
  wf_cval sc (CVMap m2) ->
  wf_ival sc acc ->
  wf_ival sc (cv_map_sub_pointwise sc m1 m2 acc).
Proof.
  intros sc m1 m2. induction m1 as [| [b o1] rest IH]; intros acc Hsc Hfa1 H2 Hacc; simpl; [exact Hacc |].
  inversion Hfa1 as [| ? ? [_ [Ho1 _]] Hrest]; subst; simpl in *.
  apply IH; try assumption.
  destruct (map_lookup b m2) as [o2|] eqn:Hlk; [| exact Hacc].
  destruct H2 as [Hsort2 Hfa2].
  apply map_lookup_In in Hlk; [| exact Hsort2]. rewrite Forall_forall in Hfa2.
  destruct (Hfa2 _ Hlk) as [_ [Ho2 _]]; simpl in *.
  apply iv_join_int_v2_wf; [exact Hacc | apply iv_sub_int_v2_wf; assumption].
Qed.

Lemma cv_map_sub_pointwise_sound_acc : forall sc m1 m2 acc z,
  0 <= sc ->
  Forall (wf_cval_entry sc) m1 ->
  wf_cval sc (CVMap m2) ->
  wf_ival sc acc ->
  gamma_ival_int acc z ->
  gamma_ival_int (cv_map_sub_pointwise sc m1 m2 acc) z.
Proof.
  intros sc m1 m2. induction m1 as [| [b o1] rest IH]; intros acc z Hsc Hfa1 H2 Hacc Hz; simpl; [exact Hz |].
  inversion Hfa1 as [| ? ? [_ [Ho1 _]] Hrest]; subst; simpl in *.
  destruct (map_lookup b m2) as [o2|] eqn:Hlk; [| apply IH; assumption].
  destruct H2 as [Hsort2 Hfa2].
  pose proof (proj1 (map_lookup_In m2 b o2 Hsort2) Hlk) as Hin2.
  rewrite Forall_forall in Hfa2. destruct (Hfa2 _ Hin2) as [_ [Ho2 _]]; simpl in *.
  apply IH; try assumption; [split; [exact Hsort2 | rewrite Forall_forall; exact Hfa2]
                            | apply iv_join_int_v2_wf; [exact Hacc | apply iv_sub_int_v2_wf; assumption]
                            | apply iv_join_int_v2_sound; [exact Hacc | apply iv_sub_int_v2_wf; assumption | left; exact Hz]].
Qed.

Lemma cv_map_sub_pointwise_sound_In : forall sc m1 m2 acc b o1 o2 z1 z2,
  0 <= sc ->
  Forall (wf_cval_entry sc) m1 ->
  wf_cval sc (CVMap m2) ->
  wf_ival sc acc ->
  In (b, o1) m1 ->
  map_lookup b m2 = Some o2 ->
  gamma_ival_int o1 z1 -> gamma_ival_int o2 z2 ->
  gamma_ival_int (cv_map_sub_pointwise sc m1 m2 acc) (z1 - z2).
Proof.
  intros sc m1 m2. induction m1 as [| [k iv1] rest IH]; intros acc b o1 o2 z1 z2 Hsc Hfa1 H2 Hacc Hin Hlk Hz1 Hz2;
    simpl in *; [contradiction |].
  inversion Hfa1 as [| ? ? [_ [Hiv1 _]] Hrest]; subst; simpl in *.
  destruct Hin as [Heq | Hin'].
  - inversion Heq; subst k iv1. rewrite Hlk.
    destruct H2 as [Hsort2 Hfa2].
    pose proof (proj1 (map_lookup_In m2 b o2 Hsort2) Hlk) as Hin2.
    rewrite Forall_forall in Hfa2. destruct (Hfa2 _ Hin2) as [_ [Ho2 _]]; simpl in *.
    apply cv_map_sub_pointwise_sound_acc;
      [exact Hsc | exact Hrest | split; [exact Hsort2 | rewrite Forall_forall; exact Hfa2]
      | apply iv_join_int_v2_wf; [exact Hacc | apply iv_sub_int_v2_wf; assumption]
      | apply iv_join_int_v2_sound; [exact Hacc | apply iv_sub_int_v2_wf; assumption | right; apply iv_sub_int_v2_sound; assumption]].
  - eapply IH; [exact Hsc | exact Hrest | exact H2 | | exact Hin' | exact Hlk | exact Hz1 | exact Hz2].
    destruct (map_lookup k m2) as [iv2|] eqn:Hlk'; [| exact Hacc].
    destruct H2 as [Hsort2 Hfa2].
    apply map_lookup_In in Hlk'; [| exact Hsort2]. rewrite Forall_forall in Hfa2.
    destruct (Hfa2 _ Hlk') as [_ [Hiv2 _]]; simpl in *.
    apply iv_join_int_v2_wf; [exact Hacc | apply iv_sub_int_v2_wf; assumption].
Qed.

Theorem cv_sub_untyped_pointwise_v2_wf : forall sc v1 v2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  wf_ival sc (cv_sub_untyped_pointwise_v2 sc v1 v2).
Proof.
  intros sc [bs1 o1 | m1] [bs2 o2 | m2] Hsc H1 H2; simpl; try apply (iv_top_wf sc).
  destruct H1 as [_ Hfa1]. apply cv_map_sub_pointwise_wf; [exact Hsc | exact Hfa1 | exact H2 | apply iv_bottom_wf; exact Hsc].
Qed.

Theorem cv_sub_untyped_pointwise_v2_sound_same_ptr : forall sc v1 v2 b o1 o2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCPtr b o1) -> gamma_cval v2 (CCPtr b o2) ->
  gamma_ival_int (cv_sub_untyped_pointwise_v2 sc v1 v2) (o1 - o2).
Proof.
  intros sc [bs1 org1 | m1] [bs2 org2 | m2] b o1 o2 Hsc H1 H2 Hg1 Hg2; simpl in *; try apply iv_top_sound_int.
  destruct Hg1 as [_ Hg1], Hg2 as [_ Hg2].
  destruct (map_lookup b m1) as [iv1|] eqn:Hlk1; [| contradiction].
  destruct (map_lookup b m2) as [iv2|] eqn:Hlk2; [| contradiction].
  destruct H1 as [Hsort1 Hfa1].
  apply map_lookup_In in Hlk1; [| exact Hsort1].
  eapply cv_map_sub_pointwise_sound_In; [exact Hsc | exact Hfa1 | exact H2 | apply iv_bottom_wf; exact Hsc
                                        | exact Hlk1 | exact Hlk2 | exact Hg1 | exact Hg2].
Qed.

(** ========================================================================= *)
(** Section 6: Pointer-preserving & precise [cv_bitwise_{and,or,xor}_v2]      *)
(** ========================================================================= *)

Definition cv_arith_binop (sc : Z) (org : origin) (f : ival -> ival -> ival)
  (v1 v2 : cval) : cval :=
  match v1, v2 with
  | CVMap [(k1, iv1)], CVMap [(k2, iv2)] =>
      if Z.eqb k1 0 && Z.eqb k2 0 then cv_inject_ival (f iv1 iv2)
      else if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
      else cv_topify_with_origin org (cv_join sc v1 v2)
  | _, _ =>
      if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
      else cv_topify_with_origin org (cv_join sc v1 v2)
  end.

Definition cv_bitwise_or_v2 (sc : Z) (org : origin) (v1 v2 : cval) : cval :=
  if cv_is_zero v1 then v2
  else if cv_is_zero v2 then v1
  else if cv_eqb v1 v2 && cv_cardinal_zero_or_one_v2 v1 then v1
  else cv_arith_binop sc org (iv_bitwise_or_precise sc) v1 v2.

Definition cv_bitwise_and_v2 (sc : Z) (org : origin) (v1 v2 : cval) : cval :=
  if cv_eqb v1 v2 && cv_cardinal_zero_or_one_v2 v1 then v1
  else cv_arith_binop sc org (iv_bitwise_and_precise sc) v1 v2.

Definition cv_bitwise_xor_v2 (sc : Z) (org : origin) (v1 v2 : cval) : cval :=
  cv_arith_binop sc org (iv_bitwise_xor_precise sc) v1 v2.

Lemma cv_arith_binop_wf : forall sc org f v1 v2,
  (forall iv1 iv2, wf_ival sc iv1 -> wf_ival sc iv2 -> wf_ival sc (f iv1 iv2)) ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_arith_binop sc org f v1 v2).
Proof.
  intros sc org f v1 v2 Hf H1 H2. unfold cv_arith_binop.
  destruct v1 as [| [| [k1 iv1] [| ? ?]]], v2 as [| [| [k2 iv2] [| ? ?]]];
    try (destruct (cv_is_bottom _ || cv_is_bottom _); [apply cv_bottom_wf | apply cv_topify_with_origin_wf, cv_join_wf; assumption]).
  destruct (Z.eqb k1 0 && Z.eqb k2 0);
    [| destruct (cv_is_bottom _ || cv_is_bottom _); [apply cv_bottom_wf | apply cv_topify_with_origin_wf, cv_join_wf; assumption]].
  destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
  inversion Hfa1 as [| ? ? [_ [Hw1 _]] _]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
  apply cv_inject_ival_wf; apply Hf; assumption.
Qed.

Theorem cv_bitwise_or_v2_wf : forall sc org v1 v2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_bitwise_or_v2 sc org v1 v2).
Proof.
  intros sc org v1 v2 Hsc H1 H2. unfold cv_bitwise_or_v2.
  destruct (cv_is_zero v1); [exact H2 |].
  destruct (cv_is_zero v2); [exact H1 |].
  destruct (cv_eqb v1 v2 && cv_cardinal_zero_or_one_v2 v1); [exact H1 |].
  apply cv_arith_binop_wf; [intros; apply iv_bitwise_or_precise_wf; assumption | exact H1 | exact H2].
Qed.

Lemma cv_topify_join_sound_int : forall sc org v1 v2 z1 z,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) ->
  gamma_cval (cv_topify_with_origin org (cv_join sc v1 v2)) (CCInt z).
Proof.
  intros sc org v1 v2 z1 z H1 H2 Hg1.
  unfold cv_topify_with_origin.
  pose proof (cv_join_sound sc v1 v2 H1 H2 (CCInt z1) (or_introl Hg1)) as Hj.
  destruct (cv_join sc v1 v2) as [| [| ? ?]]; [exact I | contradiction | exact I].
Qed.

Lemma cv_is_zero_sound_int : forall v z,
  cv_is_zero v = true -> gamma_cval v (CCInt z) -> z = 0.
Proof.
  intros [| [| [k [[| x [| ? ?]] | | |]] [| ? ?]]] z0 Hz Hg; simpl in *; try discriminate.
  rewrite andb_true_iff, !Z.eqb_eq in Hz. destruct Hz as [-> ->].
  simpl in Hg. destruct Hg as [H | []]. lia.
Qed.

Lemma cv_arith_binop_sound_int : forall sc org f op v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  (forall iv1 iv2, wf_ival sc iv1 -> wf_ival sc iv2 ->
     gamma_ival_int iv1 z1 -> gamma_ival_int iv2 z2 ->
     gamma_ival_int (f iv1 iv2) (op z1 z2)) ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_arith_binop sc org f v1 v2) (CCInt (op z1 z2)).
Proof.
  intros sc org f op v1 v2 z1 z2 H1 H2 Hf Hg1 Hg2.
  assert (Hnb1 : cv_is_bottom v1 = false)
    by (destruct (cv_is_bottom v1) eqn:E; [exfalso; eapply cv_is_bottom_sound; eauto | reflexivity]).
  assert (Hnb2 : cv_is_bottom v2 = false)
    by (destruct (cv_is_bottom v2) eqn:E; [exfalso; eapply cv_is_bottom_sound; eauto | reflexivity]).
  assert (Htop : gamma_cval (cv_topify_with_origin org (cv_join sc v1 v2)) (CCInt (op z1 z2)))
    by (eapply cv_topify_join_sound_int; eassumption).
  assert (Hfb : gamma_cval (if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
                            else cv_topify_with_origin org (cv_join sc v1 v2)) (CCInt (op z1 z2)))
    by (rewrite Hnb1, Hnb2; exact Htop).
  unfold cv_arith_binop.
  destruct v1 as [| [| [k1 iv1] [| ? ?]]], v2 as [| [| [k2 iv2] [| ? ?]]]; try exact Hfb.
  destruct (Z.eqb_spec k1 0) as [-> |]; [| exact Hfb].
  destruct (Z.eqb_spec k2 0) as [-> |]; [| exact Hfb].
  simpl. destruct H1 as [_ Hfa1], H2 as [_ Hfa2].
  inversion Hfa1 as [| ? ? [_ [Hw1 _]] _]; inversion Hfa2 as [| ? ? [_ [Hw2 _]] _].
  simpl in Hg1, Hg2.
  apply cv_inject_ival_sound_int. apply Hf; assumption.
Qed.

Theorem cv_bitwise_or_v2_sound_int : forall sc org v1 v2 z1 z2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_bitwise_or_v2 sc org v1 v2) (CCInt (Z.lor z1 z2)).
Proof.
  intros sc org v1 v2 z1 z2 Hsc H1 H2 Hg1 Hg2. unfold cv_bitwise_or_v2.
  destruct (cv_is_zero v1) eqn:Ez1.
  - rewrite (cv_is_zero_sound_int v1 z1 Ez1 Hg1), Z.lor_0_l. exact Hg2.
  - destruct (cv_is_zero v2) eqn:Ez2.
    + rewrite (cv_is_zero_sound_int v2 z2 Ez2 Hg2), Z.lor_0_r. exact Hg1.
    + destruct (cv_eqb v1 v2 && cv_cardinal_zero_or_one_v2 v1) eqn:Eeq.
      * rewrite andb_true_iff, cv_eqb_eq in Eeq. destruct Eeq as [<- Hc01].
        destruct v1 as [| [| [k iv] [| ? ?]]]; simpl in *; try discriminate; try contradiction.
        destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (Z.ltb base_null k); contradiction].
        destruct H1 as [_ Hfa]. inversion Hfa as [| ? ? [_ [Hw _]] _]; subst.
        assert (Hz : z1 = z2).
        { destruct iv as [s | | | t]; simpl in *; try contradiction.
          - exact (proj1 (ival_cardinal_zero_or_one_int_iff sc (ISet s) Hw I) Hc01 z1 z2 Hg1 Hg2).
          - exact (proj1 (ival_cardinal_zero_or_one_int_iff sc (ITop t) Hw I) Hc01 z1 z2 Hg1 Hg2). }
        subst z2. rewrite Z.lor_diag. exact Hg1.
      * apply (cv_arith_binop_sound_int sc org (iv_bitwise_or_precise sc) Z.lor v1 v2 z1 z2 H1 H2);
          [intros; apply iv_bitwise_or_precise_sound; assumption | exact Hg1 | exact Hg2].
Qed.

Theorem cv_bitwise_and_v2_wf : forall sc org v1 v2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_bitwise_and_v2 sc org v1 v2).
Proof.
  intros sc org v1 v2 Hsc H1 H2. unfold cv_bitwise_and_v2.
  destruct (cv_eqb v1 v2 && cv_cardinal_zero_or_one_v2 v1); [exact H1 |].
  apply cv_arith_binop_wf; [intros; apply iv_bitwise_and_precise_wf; assumption | exact H1 | exact H2].
Qed.

Theorem cv_bitwise_and_v2_sound_int : forall sc org v1 v2 z1 z2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_bitwise_and_v2 sc org v1 v2) (CCInt (Z.land z1 z2)).
Proof.
  intros sc org v1 v2 z1 z2 Hsc H1 H2 Hg1 Hg2. unfold cv_bitwise_and_v2.
  destruct (cv_eqb v1 v2 && cv_cardinal_zero_or_one_v2 v1) eqn:Eeq.
  - rewrite andb_true_iff, cv_eqb_eq in Eeq. destruct Eeq as [<- Hc01].
    destruct v1 as [| [| [k iv] [| ? ?]]]; simpl in *; try discriminate; try contradiction.
    destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (Z.ltb base_null k); contradiction].
    destruct H1 as [_ Hfa]. inversion Hfa as [| ? ? [_ [Hw _]] _]; subst.
    assert (Hz : z1 = z2).
    { destruct iv as [s | | | t]; simpl in *; try contradiction.
      - exact (proj1 (ival_cardinal_zero_or_one_int_iff sc (ISet s) Hw I) Hc01 z1 z2 Hg1 Hg2).
      - exact (proj1 (ival_cardinal_zero_or_one_int_iff sc (ITop t) Hw I) Hc01 z1 z2 Hg1 Hg2). }
    subst z2. rewrite Z.land_diag. exact Hg1.
  - apply (cv_arith_binop_sound_int sc org (iv_bitwise_and_precise sc) Z.land v1 v2 z1 z2 H1 H2);
      [intros; apply iv_bitwise_and_precise_sound; assumption | exact Hg1 | exact Hg2].
Qed.

Theorem cv_bitwise_xor_v2_wf : forall sc org v1 v2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_bitwise_xor_v2 sc org v1 v2).
Proof.
  intros sc org v1 v2 Hsc H1 H2. unfold cv_bitwise_xor_v2.
  apply cv_arith_binop_wf; [intros; apply iv_bitwise_xor_precise_wf; assumption | exact H1 | exact H2].
Qed.

Theorem cv_bitwise_xor_v2_sound_int : forall sc org v1 v2 z1 z2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_bitwise_xor_v2 sc org v1 v2) (CCInt (Z.lxor z1 z2)).
Proof.
  intros sc org v1 v2 z1 z2 Hsc H1 H2 Hg1 Hg2. unfold cv_bitwise_xor_v2.
  apply (cv_arith_binop_sound_int sc org (iv_bitwise_xor_precise sc) Z.lxor v1 v2 z1 z2 H1 H2);
    [intros; apply iv_bitwise_xor_precise_sound; assumption | exact Hg1 | exact Hg2].
Qed.

(** ========================================================================= *)
(** Section 7: Bit-slice, merge, all_values, anisotropic_cast upgrades        *)
(** ========================================================================= *)

Definition cv_extract_bits_v2 (sc : Z) (org : origin) (le : bool)
  (start stop size ptr_size : Z) (v : cval) : bool * cval :=
  match v with
  | CVTop _ _ => (false, v)
  | CVMap [] => (false, cv_bottom)
  | CVMap [(k, iv)] =>
      if Z.eqb k 0 then
        let s0 := if le then start else size - 1 - stop in
        let e0 := if le then stop else size - 1 - start in
        (false, cv_inject_ival (ival_extract_bits_v2 sc s0 e0 size iv))
      else if Z.eqb start 0 && Z.eqb (stop + 1) ptr_size && Z.eqb size ptr_size then
        (false, v)
      else
        (true, cv_topify_with_origin org v)
  | CVMap _ =>
      if Z.eqb start 0 && Z.eqb (stop + 1) ptr_size && Z.eqb size ptr_size then
        (false, v)
      else
        (true, cv_topify_with_origin org v)
  end.

Theorem cv_extract_bits_v2_wf : forall sc org le start stop size ptr_size v,
  0 <= sc -> wf_cval sc v ->
  wf_cval sc (snd (cv_extract_bits_v2 sc org le start stop size ptr_size v)).
Proof.
  intros sc org le start stop size ptr_size v Hsc Hwf.
  destruct v as [bs o | [| [k iv] [| ? ?]]]; simpl;
    try exact Hwf; try apply cv_bottom_wf.
  - destruct (Z.eqb k 0).
    + destruct Hwf as [_ Hfa]; inversion Hfa as [| ? ? [_ [Hiv _]] _].
      apply cv_inject_ival_wf; apply ival_extract_bits_v2_wf; assumption.
    + destruct (Z.eqb start 0 && Z.eqb (stop + 1) ptr_size && Z.eqb size ptr_size); [exact Hwf | apply cv_topify_with_origin_wf; exact Hwf].
  - destruct (Z.eqb start 0 && Z.eqb (stop + 1) ptr_size && Z.eqb size ptr_size); [exact Hwf | apply cv_topify_with_origin_wf; exact Hwf].
Qed.

Theorem cv_extract_bits_v2_sound_int : forall sc org (le : bool) start stop size ptr_size v z,
  0 <= sc -> wf_cval sc v ->
  let s0 := if le then start else size - 1 - stop in
  let e0 := if le then stop else size - 1 - start in
  0 <= s0 -> s0 <= e0 ->
  0 <= z < Z.pow 2 size ->
  gamma_cval v (CCInt z) ->
  gamma_cval (snd (cv_extract_bits_v2 sc org le start stop size ptr_size v))
             (CCInt (z_extract_bits s0 e0 z)).
Proof.
  intros sc org le start stop size ptr_size v z Hsc Hwf s0 e0 Hs0 Hle Hzbd Hg.
  destruct v as [bs o | [| [k iv] [| ? ?]]]; simpl in *; try exact I; try contradiction.
  - destruct (Z.eqb_spec k 0) as [-> | Hknz].
    + destruct Hwf as [_ Hfa]; inversion Hfa as [| ? ? [_ [Hiv _]] _].
      apply cv_inject_ival_sound_int. apply ival_extract_bits_v2_sound_int; assumption.
    + destruct (Z.eqb_spec k base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null k); contradiction].
  - destruct (Z.eqb start 0 && Z.eqb (stop + 1) ptr_size && Z.eqb size ptr_size) eqn:Ef.
    + rewrite !andb_true_iff, !Z.eqb_eq in Ef. destruct Ef as [[Hst Hstop] Hsz].
      assert (Hs0_eq : s0 = 0) by (unfold s0; destruct le; lia).
      assert (He0_eq : e0 = size - 1) by (unfold e0; destruct le; lia).
      assert (Hz_eq : z_extract_bits s0 e0 z = z).
      { unfold z_extract_bits, IvalExtended.rem_op, IvalExtended.div_op.
        rewrite Hs0_eq, He0_eq.
        change (Z.shiftl 1 0) with 1.
        replace (size - 1 - 0 + 1) with size by lia.
        rewrite Z.shiftl_1_l, IvalSpec.ediv_eucl_pos by lia.
        rewrite Z.div_1_r.
        pose proof (Z.pow_pos_nonneg 2 size ltac:(lia) ltac:(lia)) as Hp.
        unfold IvalSpec.erem_eucl. rewrite (proj2 (Z.gtb_lt (2 ^ size) 0) Hp).
        apply Z.mod_small. exact Hzbd. }
      rewrite Hz_eq. exact Hg.
    + unfold cv_topify_with_origin. exact I.
Qed.

Definition restrict_topint_to_size (sc : Z) (size : Z) (v : cval) : cval :=
  if cv_eqb v cv_top_int then cv_inject_ival (iv_create_all_values sc false size)
  else v.

Definition cv_shift_bits_v2 (sc : Z) (org : origin) (offset size : Z) (v : cval) : cval :=
  let v1 := restrict_topint_to_size sc size v in
  match v1 with
  | CVMap [] => cv_bottom
  | CVMap [(k, iv)] =>
      if Z.eqb k 0 then
        if Z.leb 0 offset && Z.leb offset 4096 then
          cv_inject_ival (iv_scale sc (Z.shiftl 1 offset) iv)
        else cv_top_int
      else if Z.eqb offset 0 then v1 else cv_topify_with_origin org v1
  | _ =>
      if Z.eqb offset 0 then v1 else cv_topify_with_origin org v1
  end.

Theorem cv_shift_bits_v2_wf : forall sc org offset size v,
  0 <= sc -> wf_cval sc v ->
  wf_cval sc (cv_shift_bits_v2 sc org offset size v).
Proof.
  intros sc org offset size v Hsc Hwf.
  unfold cv_shift_bits_v2, restrict_topint_to_size.
  assert (Hv1 : wf_cval sc (if cv_eqb v cv_top_int then cv_inject_ival (iv_create_all_values sc false size) else v)).
  { destruct (cv_eqb v cv_top_int); [apply cv_inject_ival_wf, iv_create_all_values_wf; exact Hsc | exact Hwf]. }
  set (v1 := if cv_eqb v cv_top_int then cv_inject_ival (iv_create_all_values sc false size) else v) in *.
  destruct v1 as [bs o | [| [k iv] [| ? ?]]]; try apply cv_bottom_wf;
    try (destruct (Z.eqb offset 0); [exact Hv1 | apply cv_topify_with_origin_wf; exact Hv1]).
  destruct (Z.eqb k 0);
    [| destruct (Z.eqb offset 0); [exact Hv1 | apply cv_topify_with_origin_wf; exact Hv1]].
  destruct (Z.leb 0 offset && Z.leb offset 4096); [| apply cv_top_int_wf].
  destruct Hv1 as [_ Hfa]; inversion Hfa as [| ? ? [_ [Hiv _]] _].
  apply cv_inject_ival_wf; apply iv_scale_wf; assumption.
Qed.

Theorem cv_shift_bits_v2_sound_int : forall sc org offset size v z,
  0 <= sc -> wf_cval sc v ->
  0 < size -> 0 <= z < Z.pow 2 size -> 0 <= offset ->
  gamma_cval v (CCInt z) ->
  gamma_cval (cv_shift_bits_v2 sc org offset size v) (CCInt (Z.shiftl z offset)).
Proof.
  intros sc org offset size v z Hsc Hwf Hsz Hz Hof Hg.
  unfold cv_shift_bits_v2, restrict_topint_to_size.
  assert (Hv1_wf : wf_cval sc (if cv_eqb v cv_top_int then cv_inject_ival (iv_create_all_values sc false size) else v)).
  { destruct (cv_eqb v cv_top_int); [apply cv_inject_ival_wf, iv_create_all_values_wf; exact Hsc | exact Hwf]. }
  assert (Hv1_g : gamma_cval (if cv_eqb v cv_top_int then cv_inject_ival (iv_create_all_values sc false size) else v) (CCInt z)).
  { destruct (cv_eqb v cv_top_int); [| exact Hg].
    apply cv_inject_ival_sound_int. apply iv_create_all_values_sound; lia. }
  set (v1 := if cv_eqb v cv_top_int then cv_inject_ival (iv_create_all_values sc false size) else v) in *.
  destruct v1 as [bs o | [| [k iv] [| ? ?]]]; simpl in *; try contradiction.
  - destruct (Z.eqb offset 0); exact I.
  - destruct (Z.eqb_spec k 0) as [-> | Hknz].
    + destruct (Z.leb_spec 0 offset); [| lia].
      destruct (Z.leb_spec offset 4096); simpl; [| apply IvalSpec.top_sound].
      destruct Hv1_wf as [_ Hfa]; inversion Hfa as [| ? ? [_ [Hiv _]] _].
      replace (Z.shiftl z offset) with (Z.shiftl 1 offset * z)
        by (rewrite Z.shiftl_1_l, Z.shiftl_mul_pow2 by exact Hof; lia).
      apply cv_inject_ival_sound_int. apply iv_scale_sound; assumption.
    + destruct (Z.eqb_spec k base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null k); contradiction].
  - destruct (Z.eqb_spec offset 0) as [-> | Hnz].
    + rewrite Z.shiftl_0_r. exact Hv1_g.
    + unfold cv_topify_with_origin. exact I.
Qed.

Definition cv_merge_distinct_bits_v2 (sc : Z) (org : origin) (conflate_bottom : bool)
  (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then
    if conflate_bottom then cv_bottom
    else cv_topify_with_origin org (cv_join sc v1 v2)
  else
    cv_add_untyped_v2 sc org 1 v1 v2.

Theorem cv_merge_distinct_bits_v2_wf : forall sc org cb v1 v2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_merge_distinct_bits_v2 sc org cb v1 v2).
Proof.
  intros sc org cb v1 v2 Hsc H1 H2. unfold cv_merge_distinct_bits_v2.
  destruct (cv_is_bottom v1 || cv_is_bottom v2).
  - destruct cb; [apply cv_bottom_wf | apply cv_topify_with_origin_wf, cv_join_wf; assumption].
  - apply cv_add_untyped_v2_wf; assumption.
Qed.

Theorem cv_merge_distinct_bits_v2_sound_int : forall sc org cb v1 v2 z1 z2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_merge_distinct_bits_v2 sc org cb v1 v2) (CCInt (z1 + z2)).
Proof.
  intros sc org cb v1 v2 z1 z2 Hsc H1 H2 Hg1 Hg2. unfold cv_merge_distinct_bits_v2.
  assert (Hnb1 : cv_is_bottom v1 = false).
  { destruct (cv_is_bottom v1) eqn:E; [exfalso; eapply cv_is_bottom_sound; eauto | reflexivity]. }
  assert (Hnb2 : cv_is_bottom v2 = false).
  { destruct (cv_is_bottom v2) eqn:E; [exfalso; eapply cv_is_bottom_sound; eauto | reflexivity]. }
  rewrite Hnb1, Hnb2; simpl.
  replace (z1 + z2) with (z1 + 1 * z2) by lia.
  apply cv_add_untyped_v2_sound_int; assumption.
Qed.

Definition cv_all_values_v2 (sc : Z) (size : Z) (v : cval) : bool :=
  if Z.eqb size 0 then true
  else
    match v with
    | CVMap [(k, iv)] => if Z.eqb k 0 then iv_all_values sc size iv else false
    | _ => false
    end.

Theorem cv_all_values_v2_sound : forall sc size v,
  0 <= sc -> wf_cval sc v ->
  0 < size ->
  cv_all_values_v2 sc size v = true ->
  forall z, 0 <= z < Z.pow 2 size ->
    exists x, gamma_cval v (CCInt x) /\ IvalSpec.z_cast size false x = z.
Proof.
  intros sc size v Hsc Hwf Hsz Hall z Hz.
  unfold cv_all_values_v2 in Hall.
  destruct (Z.eqb_spec size 0); [lia |].
  destruct v as [| [| [k iv] [| ? ?]]]; try discriminate.
  destruct (Z.eqb_spec k 0) as [-> |]; [| discriminate].
  destruct Hwf as [_ Hfa]; inversion Hfa as [| ? ? [_ [Hiv _]] _].
  destruct (iv_all_values_sound sc size iv Hsc Hiv Hsz Hall z Hz) as [x0 [Hx Hc]].
  exists x0. split; [exact Hx | exact Hc].
Qed.

Definition cv_anisotropic_cast_v2 (sc : Z) (size : Z) (v : cval) : cval :=
  if cv_all_values_v2 sc size v then cv_top_int else v.

Theorem cv_anisotropic_cast_v2_wf : forall sc size v,
  wf_cval sc v -> wf_cval sc (cv_anisotropic_cast_v2 sc size v).
Proof.
  intros sc size v Hwf. unfold cv_anisotropic_cast_v2.
  destruct (cv_all_values_v2 sc size v); [apply cv_top_int_wf | exact Hwf].
Qed.

Theorem cv_anisotropic_cast_v2_sound_int : forall sc size v z,
  gamma_cval v (CCInt z) ->
  gamma_cval (cv_anisotropic_cast_v2 sc size v) (CCInt z).
Proof.
  intros sc size v z Hg. unfold cv_anisotropic_cast_v2.
  destruct (cv_all_values_v2 sc size v); [apply IvalSpec.top_sound | exact Hg].
Qed.
