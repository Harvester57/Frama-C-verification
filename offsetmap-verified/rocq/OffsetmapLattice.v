From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import BitVal TrOffset VOrUninit OffsetmapSpec.
Import ListNotations.
Open Scope Z_scope.

(** Lattice operations over canonical same-domain Offsetmaps:
    om_is_included, om_join, om_narrow, om_narrow_reinterpret, om_widen,
    and om_map_on_values. *)

(** ========================================================================= *)
(** Generic two-pointer aligned slice sweeps (structural nested fixpoints)    *)
(** ========================================================================= *)

Fixpoint sweep2_map (f : slice -> slice -> slice) (m1 : offsetmap) : offsetmap -> offsetmap :=
  match m1 with
  | [] => fun _ => []
  | s1 :: tl1 =>
      (fix go2 (s1_cur : slice) (m2 : offsetmap) : offsetmap :=
         match m2 with
         | [] => []
         | s2 :: tl2 =>
             if sl_hi s1_cur <? sl_hi s2 then
               let s2_head := slice_restrict s2 (sl_lo s2) (sl_hi s1_cur) in
               let s2_tail := slice_restrict s2 (sl_hi s1_cur + 1) (sl_hi s2) in
               cons_coalesce (f s1_cur s2_head) (sweep2_map f tl1 (s2_tail :: tl2))
             else if sl_hi s2 <? sl_hi s1_cur then
               let s1_head := slice_restrict s1_cur (sl_lo s1_cur) (sl_hi s2) in
               let s1_tail := slice_restrict s1_cur (sl_hi s2 + 1) (sl_hi s1_cur) in
               cons_coalesce (f s1_head s2) (go2 s1_tail tl2)
             else
               cons_coalesce (f s1_cur s2) (sweep2_map f tl1 tl2)
         end) s1
  end.

Fixpoint sweep2_ob (f : slice -> slice -> or_bottom slice) (m1 : offsetmap)
  : offsetmap -> or_bottom offsetmap :=
  match m1 with
  | [] => fun m2 => match m2 with [] => Value [] | _ :: _ => Bottom end
  | s1 :: tl1 =>
      (fix go2 (s1_cur : slice) (m2 : offsetmap) : or_bottom offsetmap :=
         match m2 with
         | [] => Bottom
         | s2 :: tl2 =>
             if sl_hi s1_cur <? sl_hi s2 then
               let s2_head := slice_restrict s2 (sl_lo s2) (sl_hi s1_cur) in
               let s2_tail := slice_restrict s2 (sl_hi s1_cur + 1) (sl_hi s2) in
               match f s1_cur s2_head, sweep2_ob f tl1 (s2_tail :: tl2) with
               | Value s', Value tl' => Value (cons_coalesce s' tl')
               | _, _ => Bottom
               end
             else if sl_hi s2 <? sl_hi s1_cur then
               let s1_head := slice_restrict s1_cur (sl_lo s1_cur) (sl_hi s2) in
               let s1_tail := slice_restrict s1_cur (sl_hi s2 + 1) (sl_hi s1_cur) in
               match f s1_head s2, go2 s1_tail tl2 with
               | Value s', Value tl' => Value (cons_coalesce s' tl')
               | _, _ => Bottom
               end
             else
               match f s1_cur s2, sweep2_ob f tl1 tl2 with
               | Value s', Value tl' => Value (cons_coalesce s' tl')
               | _, _ => Bottom
               end
         end) s1
  end.

(** Unfolding equations for the sweep combinators. *)

Lemma sweep2_map_cons : forall f s1 tl1 s2 tl2,
  sweep2_map f (s1 :: tl1) (s2 :: tl2) =
  if sl_hi s1 <? sl_hi s2 then
    cons_coalesce (f s1 (slice_restrict s2 (sl_lo s2) (sl_hi s1)))
      (sweep2_map f tl1 (slice_restrict s2 (sl_hi s1 + 1) (sl_hi s2) :: tl2))
  else if sl_hi s2 <? sl_hi s1 then
    cons_coalesce (f (slice_restrict s1 (sl_lo s1) (sl_hi s2)) s2)
      (sweep2_map f (slice_restrict s1 (sl_hi s2 + 1) (sl_hi s1) :: tl1) tl2)
  else
    cons_coalesce (f s1 s2) (sweep2_map f tl1 tl2).
Proof.
  intros f s1 tl1 s2 tl2. reflexivity.
Qed.

Lemma sweep2_ob_cons : forall f s1 tl1 s2 tl2,
  sweep2_ob f (s1 :: tl1) (s2 :: tl2) =
  if sl_hi s1 <? sl_hi s2 then
    match f s1 (slice_restrict s2 (sl_lo s2) (sl_hi s1)),
          sweep2_ob f tl1 (slice_restrict s2 (sl_hi s1 + 1) (sl_hi s2) :: tl2) with
    | Value s', Value tl' => Value (cons_coalesce s' tl')
    | _, _ => Bottom
    end
  else if sl_hi s2 <? sl_hi s1 then
    match f (slice_restrict s1 (sl_lo s1) (sl_hi s2)) s2,
          sweep2_ob f (slice_restrict s1 (sl_hi s2 + 1) (sl_hi s1) :: tl1) tl2 with
    | Value s', Value tl' => Value (cons_coalesce s' tl')
    | _, _ => Bottom
    end
  else
    match f s1 s2, sweep2_ob f tl1 tl2 with
    | Value s', Value tl' => Value (cons_coalesce s' tl')
    | _, _ => Bottom
    end.
Proof.
  intros f s1 tl1 s2 tl2. reflexivity.
Qed.

(** Generic induction helper on raw-contiguous slice lists (ignoring non-coalescence
    between the head slice and its tail, so shrinking the head preserves the invariant). *)

Fixpoint raw_wf_from (start : Z) (m : offsetmap) : Prop :=
  match m with
  | [] => True
  | s :: tl => wf_slice s /\ sl_lo s = start /\ raw_wf_from (sl_hi s + 1) tl
  end.

Lemma wf_slices_from_raw : forall start m,
  wf_slices_from start m -> raw_wf_from start m.
Proof.
  intros start m. revert start.
  induction m as [| s tl IH]; intros start Hwf; simpl in *; [exact I |].
  destruct Hwf as (Hwfs & Hlo & _ & Hrest).
  split; [exact Hwfs | split; [exact Hlo | apply IH; exact Hrest]].
Qed.

Lemma raw_wf_from_nonneg_hi : forall start m,
  raw_wf_from start m -> m <> [] -> start <= om_last_hi m.
Proof.
  intros start m. revert start.
  induction m as [| s tl IH]; intros start Hwf Hne; [congruence |].
  destruct Hwf as (Hwfs & Hlo & Hrest).
  destruct Hwfs as (Hlh & _).
  destruct tl as [| s2 tl']; [simpl; lia |].
  change (start <= om_last_hi (s2 :: tl')).
  specialize (IH (sl_hi s + 1) Hrest (ltac:(discriminate))). lia.
Qed.

Ltac unfold_sr := repeat match goal with | x := slice_restrict _ _ _ |- _ => progress unfold x end.

Lemma mk_norm_slice_lo : forall lo hi rem modu v, sl_lo (mk_norm_slice lo hi rem modu v) = lo.
Proof. intros. unfold mk_norm_slice. destruct (vou_is_isotropic v); [reflexivity | destruct (modu <=? 0); reflexivity]. Qed.

Lemma mk_norm_slice_hi : forall lo hi rem modu v, sl_hi (mk_norm_slice lo hi rem modu v) = hi.
Proof. intros. unfold mk_norm_slice. destruct (vou_is_isotropic v); [reflexivity | destruct (modu <=? 0); reflexivity]. Qed.

Lemma slice_restrict_self : forall s,
  wf_slice s -> slice_restrict s (sl_lo s) (sl_hi s) = s.
Proof.
  intros [lo hi rem modu val] (Hlh & Hm & Hr & Hwv & Hiso).
  unfold slice_restrict; simpl in *.
  destruct (vou_is_isotropic val) eqn:Ei.
  - destruct (Hiso eq_refl) as [-> ->]. reflexivity.
  - replace (lo + rem - lo) with rem by lia.
    rewrite Z.mod_small by exact Hr. reflexivity.
Qed.

Lemma slice_restrict_restrict : forall s a b c d,
  wf_slice s ->
  slice_restrict (slice_restrict s a b) c d = slice_restrict s c d.
Proof.
  intros s a b c d (Hlh & Hm & Hr & Hwv & Hiso).
  unfold slice_restrict.
  destruct (vou_is_isotropic (sl_val s)) eqn:Ei; simpl; rewrite Ei; [reflexivity |].
  f_equal.
  rewrite Zminus_mod.
  rewrite Z.add_mod by lia.
  rewrite Z.mod_mod by lia.
  rewrite <- Z.add_mod by lia.
  rewrite <- Zminus_mod.
  f_equal. lia.
Qed.

Lemma slice_coalesce_restrict_l : forall s1 s2,
  wf_slice s1 -> wf_slice s2 ->
  sl_hi s1 + 1 = sl_lo s2 ->
  slices_can_coalesce s1 s2 = true ->
  slice_restrict (mk_slice (sl_lo s1) (sl_hi s2) (sl_rem s1) (sl_modu s1) (sl_val s1))
                 (sl_lo s1) (sl_hi s1) = s1.
Proof.
  intros [lo1 hi1 r1 m1 v1] s2 (Hlh1 & Hm1 & Hr1 & _ & Hiso1) _ _ _.
  unfold slice_restrict; simpl in *.
  destruct (vou_is_isotropic v1) eqn:Ei.
  - destruct (Hiso1 eq_refl) as [-> ->]. reflexivity.
  - replace (lo1 + r1 - lo1) with r1 by lia.
    rewrite Z.mod_small by exact Hr1. reflexivity.
Qed.

Lemma slice_coalesce_restrict_r : forall s1 s2,
  wf_slice s1 -> wf_slice s2 ->
  sl_hi s1 + 1 = sl_lo s2 ->
  slices_can_coalesce s1 s2 = true ->
  slice_restrict (mk_slice (sl_lo s1) (sl_hi s2) (sl_rem s1) (sl_modu s1) (sl_val s1))
                 (sl_lo s2) (sl_hi s2) = s2.
Proof.
  intros s1 [lo2 hi2 r2 m2 v2] (Hlh1 & Hm1 & Hr1 & _ & Hiso1) (Hlh2 & Hm2 & Hr2 & _ & Hiso2) Hadj Hcoal.
  apply slices_can_coalesce_spec in Hcoal.
  destruct Hcoal as (Hv & Hm & Har & Hr20); simpl in *.
  unfold slice_restrict; simpl.
  rewrite Hv.
  destruct (vou_is_isotropic v2) eqn:Ei.
  - destruct (Hiso2 eq_refl) as [-> ->]. reflexivity.
  - rewrite Hm. f_equal.
    assert (Hlo2_mod : lo2 mod m2 = (sl_lo s1 + sl_rem s1) mod m2).
    { unfold abs_rem in Har; simpl in Har. rewrite Hr20, Z.add_0_r in Har.
      rewrite Hm in Har. symmetry; exact Har. }
    rewrite Zminus_mod, <- Hlo2_mod.
    replace (lo2 mod m2 - lo2 mod m2) with 0 by lia.
    rewrite Z.mod_0_l by lia. lia.
Qed.

(** ========================================================================= *)
(** 1. Inclusion: om_is_included                                              *)
(** ========================================================================= *)

Definition slice_is_included_aligned (s1 s2 : slice) : bool :=
  if vou_is_bottom (sl_val s1) then true
  else if vou_is_isotropic (sl_val s2) then
    vou_is_included (sl_val s1) (sl_val s2)
  else if vou_is_isotropic (sl_val s1) then
    vou_is_included (sl_val s1) (sl_val s2)
  else if Z.eqb (sl_modu s1) (sl_modu s2) && Z.eqb (abs_rem s1) (abs_rem s2) then
    vou_is_included (sl_val s1) (sl_val s2)
  else false.

Definition boundary_aligned_for (s2 : slice) (split_pt : Z) : bool :=
  vou_is_isotropic (sl_val s2) ||
  Z.eqb (split_pt mod sl_modu s2) (abs_rem s2).

Fixpoint om_is_included (m1 : offsetmap) : offsetmap -> bool :=
  match m1 with
  | [] => fun m2 => match m2 with [] => true | _ :: _ => false end
  | s1 :: tl1 =>
      (fix go2 (s1_cur : slice) (m2 : offsetmap) : bool :=
         match m2 with
         | [] => false
         | s2 :: tl2 =>
             if sl_hi s1_cur <? sl_hi s2 then
               let s2_head := slice_restrict s2 (sl_lo s2) (sl_hi s1_cur) in
               let s2_tail := slice_restrict s2 (sl_hi s1_cur + 1) (sl_hi s2) in
               boundary_aligned_for s2 (sl_hi s1_cur + 1) &&
               slice_is_included_aligned s1_cur s2_head &&
               om_is_included tl1 (s2_tail :: tl2)
             else if sl_hi s2 <? sl_hi s1_cur then
               let s1_head := slice_restrict s1_cur (sl_lo s1_cur) (sl_hi s2) in
               let s1_tail := slice_restrict s1_cur (sl_hi s2 + 1) (sl_hi s1_cur) in
               slice_is_included_aligned s1_head s2 &&
               go2 s1_tail tl2
             else
               slice_is_included_aligned s1_cur s2 &&
               om_is_included tl1 tl2
         end) s1
  end.

Lemma om_is_included_cons : forall s1 tl1 s2 tl2,
  om_is_included (s1 :: tl1) (s2 :: tl2) =
  if sl_hi s1 <? sl_hi s2 then
    boundary_aligned_for s2 (sl_hi s1 + 1) &&
    slice_is_included_aligned s1 (slice_restrict s2 (sl_lo s2) (sl_hi s1)) &&
    om_is_included tl1 (slice_restrict s2 (sl_hi s1 + 1) (sl_hi s2) :: tl2)
  else if sl_hi s2 <? sl_hi s1 then
    slice_is_included_aligned (slice_restrict s1 (sl_lo s1) (sl_hi s2)) s2 &&
    om_is_included (slice_restrict s1 (sl_hi s2 + 1) (sl_hi s1) :: tl1) tl2
  else
    slice_is_included_aligned s1 s2 &&
    om_is_included tl1 tl2.
Proof.
  intros; reflexivity.
Qed.

Lemma slice_is_included_aligned_sound : forall le s1 s2 M,
  wf_slice s1 -> wf_slice s2 ->
  sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
  slice_is_included_aligned s1 s2 = true ->
  gamma_slice le s1 M ->
  gamma_slice le s2 M.
Proof.
  intros le s1 s2 M Hw1 Hw2 Hlo Hhi Hinc Hg1.
  unfold slice_is_included_aligned in Hinc.
  destruct (vou_is_bottom (sl_val s1)) eqn:Hb1.
  - exfalso. pose proof (gamma_slice_not_bottom le s1 M Hw1 Hg1). congruence.
  - destruct (vou_is_isotropic (sl_val s2)) eqn:Hiso2.
    + apply gamma_slice_isotropic_iff; [exact Hw2 | exact Hiso2 |].
      intros p Hp.
      destruct Hw1 as (Hlh1 & Hm1 & Hr1 & Hwv1 & _).
      destruct Hw2 as (Hlh2 & Hm2 & Hr2 & Hwv2 & _).
      set (w0 := round_down_mod p (abs_rem s1) (sl_modu s1)).
      assert (Har : 0 <= abs_rem s1 < sl_modu s1) by (apply abs_rem_bounds; exact Hm1).
      assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hm1).
      assert (Hw0_gt : p - sl_modu s1 < w0) by (apply round_down_mod_gt; exact Hm1).
      assert (Hw0_mod : w0 mod sl_modu s1 = abs_rem s1) by (apply round_down_mod_mod; assumption).
      destruct (Hg1 w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Heq]].
      pose proof (vou_is_included_sound le (sl_modu s1) (sl_val s1) (sl_val s2) cw Hwv1 Hwv2 Hm1 Hinc Hcw) as Hcw2.
      rewrite Heq by lia.
      eapply gamma_v_implies_bits; [exact Hcw2 | lia].
    + destruct (vou_is_isotropic (sl_val s1)) eqn:Hiso1.
      * (* s1 isotropic, s2 non-isotropic *)
        pose proof Hw1 as Hw1_keep.
        destruct Hw1 as (Hlh1 & Hm1 & Hr1 & Hwv1 & _).
        destruct Hw2 as (Hlh2 & Hm2 & Hr2 & Hwv2 & _).
        intros w0 Hwmod Hwle Hwlt.
        set (p0 := Z.max (sl_lo s2) w0).
        assert (Hp0 : sl_lo s1 <= p0 <= sl_hi s1) by (unfold p0; lia).
        set (cw := fun k => if (sl_lo s2 <=? w0 + k) && (w0 + k <=? sl_hi s2) then M (w0 + k) else M p0).
        assert (Hcw1 : gamma_v le (sl_modu s2) (sl_val s1) cw).
        { rewrite gamma_v_isotropic_iff by exact Hiso1.
          intros k Hk. unfold cw.
          destruct ((sl_lo s2 <=? w0 + k) && (w0 + k <=? sl_hi s2)) eqn:Hin.
          - apply andb_true_iff in Hin; destruct Hin as [H1 H2].
            apply Z.leb_le in H1; apply Z.leb_le in H2.
            eapply gamma_slice_implies_bit; [exact Hw1_keep | exact Hg1 | lia].
          - eapply gamma_slice_implies_bit; [exact Hw1_keep | exact Hg1 | exact Hp0]. }
        exists cw. split.
        -- exact (vou_is_included_sound le (sl_modu s2) (sl_val s1) (sl_val s2) cw Hwv1 Hwv2 Hm2 Hinc Hcw1).
        -- intros p Hpr. unfold cw.
           replace (w0 + (p - w0)) with p by lia.
           replace ((sl_lo s2 <=? p) && (p <=? sl_hi s2)) with true; [reflexivity |].
           symmetry. apply andb_true_iff; split; apply Z.leb_le; lia.
      * destruct ((sl_modu s1 =? sl_modu s2) && (abs_rem s1 =? abs_rem s2)) eqn:Halign; [| discriminate].
        apply andb_true_iff in Halign; destruct Halign as [Hm Har].
        apply Z.eqb_eq in Hm; apply Z.eqb_eq in Har.
        destruct Hw1 as (Hlh1 & Hm1 & Hr1 & Hwv1 & _).
        destruct Hw2 as (Hlh2 & Hm2 & Hr2 & Hwv2 & _).
        intros w0 Hwmod Hwle Hwlt.
        rewrite <- Hm, <- Har in Hwmod.
        destruct (Hg1 w0 Hwmod (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Hp]].
        exists cw. split.
        -- rewrite <- Hm. exact (vou_is_included_sound le (sl_modu s1) (sl_val s1) (sl_val s2) cw Hwv1 Hwv2 Hm1 Hinc Hcw).
        -- intros p Hpr. apply Hp; lia.
Qed.

Lemma slice_split_recombine : forall le s mid M,
  wf_slice s ->
  sl_lo s <= mid -> mid < sl_hi s ->
  boundary_aligned_for s (mid + 1) = true ->
  gamma_slice le (slice_restrict s (sl_lo s) mid) M ->
  gamma_slice le (slice_restrict s (mid + 1) (sl_hi s)) M ->
  gamma_slice le s M.
Proof.
  intros le s mid M Hw Hlm Hmh Hba Hg1 Hg2.
  set (s1 := slice_restrict s (sl_lo s) mid).
  set (s2 := slice_restrict s (mid + 1) (sl_hi s)).
  assert (Hws1 : wf_slice s1) by (apply slice_restrict_wf; [exact Hw | lia]).
  assert (Hws2 : wf_slice s2) by (apply slice_restrict_wf; [exact Hw | lia]).
  assert (Hcoal : slices_can_coalesce s1 s2 = true).
  { apply slices_can_coalesce_spec.
    repeat split.
    - unfold s1, s2. rewrite !slice_restrict_val. reflexivity.
    - unfold s1, s2. rewrite !slice_restrict_modu by exact Hw. reflexivity.
    - unfold s1, s2. rewrite !slice_restrict_abs_rem by exact Hw. reflexivity.
    - unfold s2, slice_restrict.
      destruct (vou_is_isotropic (sl_val s)) eqn:Ei; [reflexivity |].
      simpl. unfold boundary_aligned_for in Hba. rewrite Ei in Hba. simpl in Hba.
      apply Z.eqb_eq in Hba.
      destruct Hw as (_ & Hm & _).
      rewrite Zminus_mod. unfold abs_rem in Hba. rewrite Hba.
      replace ((sl_lo s + sl_rem s) mod sl_modu s - (sl_lo s + sl_rem s) mod sl_modu s) with 0 by lia.
      apply Z.mod_0_l; lia. }
  assert (Hadj : sl_hi s1 + 1 = sl_lo s2) by (unfold s1, s2; unfold_sr; rewrite slice_restrict_hi, slice_restrict_lo; reflexivity).
  pose proof (proj2 (gamma_slice_coalesce_iff le s1 s2 M Hws1 Hws2 Hadj Hcoal) (conj Hg1 Hg2)) as Hgc.
  replace (mk_slice (sl_lo s1) (sl_hi s2) (sl_rem s1) (sl_modu s1) (sl_val s1)) with s in Hgc.
  - exact Hgc.
  - unfold s1, s2, slice_restrict.
    destruct s as [lo hi rem modu val]; simpl in *.
    destruct Hw as (_ & Hm & Hr & _ & Hiso).
    destruct (vou_is_isotropic val) eqn:Ei.
    + destruct (Hiso Ei) as [Hr0 Hm1]. simpl in Hr0, Hm1. subst. reflexivity.
    + f_equal. replace (lo + rem - lo) with rem by lia. symmetry. apply Z.mod_small; exact Hr.
Qed.

Lemma om_is_included_sound_aux : forall le M n start m1 m2,
  (length m1 + length m2 <= n)%nat ->
  raw_wf_from start m1 -> raw_wf_from start m2 ->
  om_is_included m1 m2 = true ->
  gamma_offsetmap le m1 M ->
  gamma_offsetmap le m2 M.
Proof.
  intros le M n.
  induction n as [| n IH]; intros start m1 m2 Hlen Hw1 Hw2 Hinc Hg1.
  - destruct m1, m2; simpl in *; try lia. constructor.
  - destruct m1 as [| s1 tl1]; destruct m2 as [| s2 tl2]; try discriminate.
    + constructor.
    + simpl in Hw1, Hw2.
      destruct Hw1 as (Hws1 & Hlo1 & Hrt1).
      destruct Hw2 as (Hws2 & Hlo2 & Hrt2).
      inversion Hg1 as [| ? ? Hgs1 Hgtl1]; subst.
      rewrite om_is_included_cons in Hinc.
      destruct (sl_hi s1 <? sl_hi s2) eqn:Hlt12.
      * apply Z.ltb_lt in Hlt12.
        rewrite !andb_true_iff in Hinc; destruct Hinc as [[Hba Hsi] Hrec].
        set (s2h := slice_restrict s2 (sl_lo s2) (sl_hi s1)).
        set (s2t := slice_restrict s2 (sl_hi s1 + 1) (sl_hi s2)).
        assert (Hws2h : wf_slice s2h) by (apply slice_restrict_wf; [exact Hws2 | destruct Hws1; lia]).
        assert (Hws2t : wf_slice s2t) by (apply slice_restrict_wf; [exact Hws2 | lia]).
        assert (Hgs2h : gamma_slice le s2h M).
        { apply (slice_is_included_aligned_sound le s1 s2h M Hws1 Hws2h);
            [unfold s2h; unfold_sr; rewrite slice_restrict_lo; lia | unfold s2h; unfold_sr; rewrite slice_restrict_hi; reflexivity | exact Hsi | exact Hgs1]. }
        assert (Hgtl2' : gamma_offsetmap le (s2t :: tl2) M).
        { apply (IH (sl_hi s1 + 1) tl1 (s2t :: tl2)); simpl in *; try lia; try assumption.
          split; [exact Hws2t | split; [unfold s2t; unfold_sr; apply slice_restrict_lo | unfold s2t; unfold_sr; rewrite slice_restrict_hi; exact Hrt2]]. }
        inversion Hgtl2' as [| ? ? Hgs2t Hgtl2]; subst.
        constructor; [| exact Hgtl2].
        apply slice_split_recombine with (sl_hi s1); try assumption; try (destruct Hws1; lia).
      * destruct (sl_hi s2 <? sl_hi s1) eqn:Hlt21.
        -- apply Z.ltb_lt in Hlt21.
           apply andb_true_iff in Hinc; destruct Hinc as [Hsi Hrec].
           set (s1h := slice_restrict s1 (sl_lo s1) (sl_hi s2)).
           set (s1t := slice_restrict s1 (sl_hi s2 + 1) (sl_hi s1)).
           assert (Hws1h : wf_slice s1h) by (apply slice_restrict_wf; [exact Hws1 | destruct Hws2; lia]).
           assert (Hws1t : wf_slice s1t) by (apply slice_restrict_wf; [exact Hws1 | lia]).
           assert (Hgs1h : gamma_slice le s1h M) by (apply gamma_slice_restrict; [exact Hws1 | lia | destruct Hws2; lia | lia | exact Hgs1]).
           assert (Hgs1t : gamma_slice le s1t M) by (apply gamma_slice_restrict; [exact Hws1 | destruct Hws2; lia | lia | lia | exact Hgs1]).
           constructor.
           ++ apply (slice_is_included_aligned_sound le s1h s2 M Hws1h Hws2);
                [unfold s1h; unfold_sr; rewrite slice_restrict_lo; lia | unfold s1h; unfold_sr; rewrite slice_restrict_hi; reflexivity | exact Hsi | exact Hgs1h].
           ++ apply (IH (sl_hi s2 + 1) (s1t :: tl1) tl2); simpl in *; try lia; try assumption.
              ** split; [exact Hws1t | split; [unfold s1t; unfold_sr; apply slice_restrict_lo | unfold s1t; unfold_sr; rewrite slice_restrict_hi; exact Hrt1]].
              ** constructor; assumption.
        -- apply Z.ltb_ge in Hlt12; apply Z.ltb_ge in Hlt21.
           apply andb_true_iff in Hinc; destruct Hinc as [Hsi Hrec].
           constructor.
           ++ apply (slice_is_included_aligned_sound le s1 s2 M Hws1 Hws2); [lia | lia | exact Hsi | exact Hgs1].
           ++ apply (IH (sl_hi s1 + 1) tl1 tl2); simpl in *; try lia; try assumption.
              replace (sl_hi s1 + 1) with (sl_hi s2 + 1) by lia. exact Hrt2.
Qed.

Theorem om_is_included_sound : forall le m1 m2 M,
  wf_offsetmap m1 -> wf_offsetmap m2 ->
  om_is_included m1 m2 = true ->
  gamma_offsetmap le m1 M ->
  gamma_offsetmap le m2 M.
Proof.
  intros le m1 m2 M Hw1 Hw2 Hinc Hg1.
  apply (om_is_included_sound_aux le M (length m1 + length m2) 0 m1 m2 (Nat.le_refl _));
    [apply wf_slices_from_raw; exact Hw1 | apply wf_slices_from_raw; exact Hw2 | exact Hinc | exact Hg1].
Qed.

Lemma slice_is_included_aligned_refl : forall s,
  wf_slice s -> slice_is_included_aligned s s = true.
Proof.
  intros s (_ & _ & _ & Hwv & _).
  unfold slice_is_included_aligned.
  destruct (vou_is_bottom (sl_val s)); [reflexivity |].
  destruct (vou_is_isotropic (sl_val s)); [apply vou_is_included_refl; exact Hwv |].
  rewrite !Z.eqb_refl; simpl.
  apply vou_is_included_refl; exact Hwv.
Qed.

Theorem om_is_included_refl : forall m,
  wf_offsetmap m -> om_is_included m m = true.
Proof.
  assert (Haux : forall start m, raw_wf_from start m -> om_is_included m m = true).
  { intros start m. revert start.
    induction m as [| s tl IH]; intros start Hw; [reflexivity |].
    destruct Hw as (Hws & Hlo & Hrt).
    rewrite om_is_included_cons, Z.ltb_irrefl.
    apply andb_true_iff; split; [apply slice_is_included_aligned_refl; exact Hws | apply IH with (sl_hi s + 1); exact Hrt]. }
  intros m Hw. apply Haux with 0. apply wf_slices_from_raw; exact Hw.
Qed.

(** Coalescing invariance for om_is_included (used to prove om_join_incl_l/r and om_join_incl_widen). *)

Lemma slice_is_included_aligned_restrict_eq : forall s1 s2 a b,
  wf_slice s1 -> wf_slice s2 ->
  slice_is_included_aligned (slice_restrict s1 a b) (slice_restrict s2 a b) =
  slice_is_included_aligned s1 s2.
Proof.
  intros s1 s2 a b Hw1 Hw2.
  unfold slice_is_included_aligned.
  rewrite !slice_restrict_val, !slice_restrict_modu, !slice_restrict_abs_rem by assumption.
  reflexivity.
Qed.

Lemma slice_is_included_aligned_restrict_l : forall s1 s2 a b,
  wf_slice s1 ->
  slice_is_included_aligned (slice_restrict s1 a b) s2 = slice_is_included_aligned s1 s2.
Proof.
  intros s1 s2 a b Hw1.
  unfold slice_is_included_aligned.
  unfold_sr; rewrite slice_restrict_val, slice_restrict_modu, slice_restrict_abs_rem by exact Hw1.
  reflexivity.
Qed.

Lemma slice_is_included_aligned_restrict_r : forall s1 s2 a b,
  wf_slice s2 ->
  slice_is_included_aligned s1 (slice_restrict s2 a b) = slice_is_included_aligned s1 s2.
Proof.
  intros s1 s2 a b Hw2.
  unfold slice_is_included_aligned.
  unfold_sr; rewrite slice_restrict_val, slice_restrict_modu, slice_restrict_abs_rem by exact Hw2.
  reflexivity.
Qed.

Lemma om_is_included_cons_coalesce_l_imp : forall n s tl1 m2,
  (length tl1 + length m2 <= n)%nat ->
  wf_slice s -> wf_slices_from (sl_hi s + 1) tl1 -> raw_wf_from (sl_lo s) m2 ->
  om_is_included (s :: tl1) m2 = true ->
  om_is_included (cons_coalesce s tl1) m2 = true.
Proof.
  intros n. induction n as [| n IH]; intros s tl1 m2 Hlen Hws Hwtl1 Hwm2 Hinc.
  - destruct tl1, m2; simpl in *; try lia; exact Hinc.
  - destruct tl1 as [| s2 tl1']; [exact Hinc |].
    unfold cons_coalesce.
    destruct Hwtl1 as (Hws2 & Hlo2 & Hnext & Hrest1).
    replace (sl_hi s + 1 =? sl_lo s2) with true by (symmetry; apply Z.eqb_eq; lia).
    simpl andb.
    destruct (slices_can_coalesce s s2) eqn:Hcoal; [| exact Hinc].
    set (s12 := mk_slice (sl_lo s) (sl_hi s2) (sl_rem s) (sl_modu s) (sl_val s)).
    assert (Hws12 : wf_slice s12).
    { pose proof (cons_coalesce_wf s (s2 :: tl1') Hws (conj Hws2 (conj Hlo2 (conj Hnext Hrest1)))) as Hcc.
      unfold cons_coalesce in Hcc.
      replace (sl_hi s + 1 =? sl_lo s2) with true in Hcc by (symmetry; apply Z.eqb_eq; lia).
      simpl andb in Hcc. rewrite Hcoal in Hcc. exact (proj1 Hcc). }
    assert (Hs12_l : slice_restrict s12 (sl_lo s) (sl_hi s) = s)
      by (apply (slice_coalesce_restrict_l s s2); try assumption; lia).
    assert (Hs12_r : slice_restrict s12 (sl_lo s2) (sl_hi s2) = s2)
      by (apply (slice_coalesce_restrict_r s s2); try assumption; lia).
    destruct m2 as [| t tl2]; [exact Hinc |].
    destruct Hwm2 as (Hwt & Hlot & Hrt2).
    rewrite om_is_included_cons in Hinc |- *.
    destruct Hws as (Hlh1 & Hm1 & Hr1 & Hwv1 & Hiso1).
    destruct Hws2 as (Hlh2 & Hm2 & Hr2 & Hwv2 & Hiso2).
    destruct Hwt as (Hlht & Hmt & Hrt & Hwvt & Hisot).
    assert (Hws' : wf_slice s) by (split; [exact Hlh1 | split; [exact Hm1 | split; [exact Hr1 | split; [exact Hwv1 | exact Hiso1]]]]).
    assert (Hws2' : wf_slice s2) by (split; [exact Hlh2 | split; [exact Hm2 | split; [exact Hr2 | split; [exact Hwv2 | exact Hiso2]]]]).
    assert (Hwt' : wf_slice t) by (split; [exact Hlht | split; [exact Hmt | split; [exact Hrt | split; [exact Hwvt | exact Hisot]]]]).
    simpl sl_hi in *; simpl sl_lo in *.
    destruct (Z_lt_ge_dec (sl_hi t) (sl_hi s)) as [Ht_lt1 | Ht_ge1].
    + replace (sl_hi s2 <? sl_hi t) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (sl_hi t <? sl_hi s2) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (sl_hi s <? sl_hi t) with false in Hinc by (symmetry; apply Z.ltb_ge; lia).
      replace (sl_hi t <? sl_hi s) with true in Hinc by (symmetry; apply Z.ltb_lt; lia).
      apply andb_true_iff in Hinc; destruct Hinc as [Hsi Hrec].
      apply andb_true_iff; split.
      * rewrite <- Hs12_l in Hsi. rewrite slice_restrict_lo, slice_restrict_restrict in Hsi by exact Hws12. exact Hsi.
      * set (s_rem' := slice_restrict s (sl_hi t + 1) (sl_hi s)).
        assert (Hws_r : wf_slice s_rem') by (apply slice_restrict_wf; [exact Hws' | lia]).
        assert (Hcoal' : slices_can_coalesce s_rem' s2 = true).
        { apply slices_can_coalesce_spec in Hcoal. apply slices_can_coalesce_spec.
          unfold s_rem'. unfold_sr; rewrite slice_restrict_val, slice_restrict_modu, slice_restrict_abs_rem by exact Hws'. exact Hcoal. }
        assert (Hcc_eq : cons_coalesce s_rem' (s2 :: tl1') = slice_restrict s12 (sl_hi t + 1) (sl_hi s2) :: tl1').
        { unfold cons_coalesce. rewrite Hcoal'.
          unfold_sr; rewrite slice_restrict_hi.
          replace (sl_hi s + 1 =? sl_lo s2) with true by (symmetry; apply Z.eqb_eq; lia).
          simpl andb. f_equal.
          unfold s_rem', s12, slice_restrict. simpl.
          destruct (vou_is_isotropic (sl_val s)); reflexivity. }
        rewrite <- Hcc_eq.
        apply (IH s_rem' (s2 :: tl1') tl2); simpl in *; try lia; try assumption.
        -- unfold_sr; rewrite slice_restrict_hi. split; [exact Hws2' | split; [exact Hlo2 | split; [exact Hnext | exact Hrest1]]].
        -- unfold_sr; rewrite slice_restrict_lo. exact Hrt2.
    + destruct (Z.eq_dec (sl_hi t) (sl_hi s)) as [Ht_eq1 | Ht_gt1].
      * replace (sl_hi s2 <? sl_hi t) with false by (symmetry; apply Z.ltb_ge; lia).
        replace (sl_hi t <? sl_hi s2) with true by (symmetry; apply Z.ltb_lt; lia).
        replace (sl_hi s <? sl_hi t) with false in Hinc by (symmetry; apply Z.ltb_ge; lia).
        replace (sl_hi t <? sl_hi s) with false in Hinc by (symmetry; apply Z.ltb_ge; lia).
        rewrite Ht_eq1.
        replace (slice_restrict s12 (sl_lo s) (sl_hi s)) with s by (symmetry; exact Hs12_l).
        replace (sl_hi s + 1) with (sl_lo s2) by lia.
        rewrite Hs12_r. exact Hinc.
      * replace (sl_hi s <? sl_hi t) with true in Hinc by (symmetry; apply Z.ltb_lt; lia).
        rewrite !andb_true_iff in Hinc; destruct Hinc as [[Hba1 Hsi1] Hrec1].
        rewrite om_is_included_cons, slice_restrict_hi, slice_restrict_lo in Hrec1.
        destruct (Z_lt_ge_dec (sl_hi t) (sl_hi s2)) as [Ht_lt2 | Ht_ge2].
        -- replace (sl_hi s2 <? sl_hi t) with false in Hrec1 |- * by (symmetry; apply Z.ltb_ge; lia).
           replace (sl_hi t <? sl_hi s2) with true in Hrec1 |- * by (symmetry; apply Z.ltb_lt; lia).
           apply andb_true_iff in Hrec1; destruct Hrec1 as [Hsi2 Hrec2].
           apply andb_true_iff; split.
           ++ rewrite slice_is_included_aligned_restrict_l by exact Hws12.
              rewrite slice_is_included_aligned_restrict_r in Hsi1 by exact Hwt'.
              unfold slice_is_included_aligned in *.
              replace (sl_val s12) with (sl_val s) by reflexivity.
              replace (sl_modu s12) with (sl_modu s) by reflexivity.
              replace (abs_rem s12) with (abs_rem s) by reflexivity.
              exact Hsi1.
           ++ replace (slice_restrict s12 (sl_hi t + 1) (sl_hi s2))
                 with (slice_restrict s2 (sl_hi t + 1) (sl_hi s2)).
              ** exact Hrec2.
              ** rewrite <- Hs12_r at 1. apply slice_restrict_restrict; exact Hws12.
        -- destruct (Z.eq_dec (sl_hi t) (sl_hi s2)) as [Ht_eq2 | Ht_gt2].
           ++ replace (sl_hi s2 <? sl_hi t) with false in Hrec1 |- * by (symmetry; apply Z.ltb_ge; lia).
              replace (sl_hi t <? sl_hi s2) with false in Hrec1 |- * by (symmetry; apply Z.ltb_ge; lia).
              apply andb_true_iff in Hrec1; destruct Hrec1 as [Hsi2 Hrec2].
              apply andb_true_iff; split; [| exact Hrec2].
              rewrite slice_is_included_aligned_restrict_r in Hsi1 by exact Hwt'.
              unfold slice_is_included_aligned in *.
              replace (sl_val s12) with (sl_val s) by reflexivity.
              replace (sl_modu s12) with (sl_modu s) by reflexivity.
              replace (abs_rem s12) with (abs_rem s) by reflexivity.
              exact Hsi1.
           ++ replace (sl_hi s2 <? sl_hi t) with true in Hrec1 |- * by (symmetry; apply Z.ltb_lt; lia).
              rewrite !andb_true_iff in Hrec1; destruct Hrec1 as [[Hba2 Hsi2] Hrec2].
              rewrite !andb_true_iff; repeat split.
              ** unfold boundary_aligned_for in *.
                 unfold_sr; rewrite slice_restrict_val, slice_restrict_modu, slice_restrict_abs_rem in Hba2 by exact Hwt'.
                 exact Hba2.
              ** rewrite slice_is_included_aligned_restrict_r in Hsi1 |- * by exact Hwt'.
                 unfold slice_is_included_aligned in *.
                 replace (sl_val s12) with (sl_val s) by reflexivity.
                 replace (sl_modu s12) with (sl_modu s) by reflexivity.
                 replace (abs_rem s12) with (abs_rem s) by reflexivity.
                 exact Hsi1.
              ** rewrite slice_restrict_restrict in Hrec2 by exact Hwt'. exact Hrec2.
Qed.

Lemma om_is_included_cons_coalesce_r_imp : forall n m1 s tl2,
  (length m1 + length tl2 <= n)%nat ->
  raw_wf_from (sl_lo s) m1 -> wf_slice s -> wf_slices_from (sl_hi s + 1) tl2 ->
  om_is_included m1 (s :: tl2) = true ->
  om_is_included m1 (cons_coalesce s tl2) = true.
Proof.
  intros n. induction n as [| n IH]; intros m1 s tl2 Hlen Hwm1 Hws Hwtl2 Hinc.
  - destruct m1, tl2; simpl in *; try lia; exact Hinc.
  - destruct tl2 as [| s2 tl2']; [exact Hinc |].
    unfold cons_coalesce.
    destruct Hwtl2 as (Hws2 & Hlo2 & Hnext & Hrest2).
    replace (sl_hi s + 1 =? sl_lo s2) with true by (symmetry; apply Z.eqb_eq; lia).
    simpl andb.
    destruct (slices_can_coalesce s s2) eqn:Hcoal; [| exact Hinc].
    set (s12 := mk_slice (sl_lo s) (sl_hi s2) (sl_rem s) (sl_modu s) (sl_val s)).
    assert (Hws12 : wf_slice s12).
    { pose proof (cons_coalesce_wf s (s2 :: tl2') Hws (conj Hws2 (conj Hlo2 (conj Hnext Hrest2)))) as Hcc.
      unfold cons_coalesce in Hcc.
      replace (sl_hi s + 1 =? sl_lo s2) with true in Hcc by (symmetry; apply Z.eqb_eq; lia).
      simpl andb in Hcc. rewrite Hcoal in Hcc. exact (proj1 Hcc). }
    assert (Hs12_l : slice_restrict s12 (sl_lo s) (sl_hi s) = s)
      by (apply (slice_coalesce_restrict_l s s2); try assumption; lia).
    assert (Hs12_r : slice_restrict s12 (sl_lo s2) (sl_hi s2) = s2)
      by (apply (slice_coalesce_restrict_r s s2); try assumption; lia).
    destruct m1 as [| t tl1]; [exact Hinc |].
    destruct Hwm1 as (Hwt & Hlot & Hrt1).
    rewrite om_is_included_cons in Hinc |- *.
    destruct Hws as (Hlh1 & Hm1 & Hr1 & Hwv1 & Hiso1).
    destruct Hws2 as (Hlh2 & Hm2 & Hr2 & Hwv2 & Hiso2).
    destruct Hwt as (Hlht & Hmt & Hrt & Hwvt & Hisot).
    assert (Hws' : wf_slice s) by (split; [exact Hlh1 | split; [exact Hm1 | split; [exact Hr1 | split; [exact Hwv1 | exact Hiso1]]]]).
    assert (Hws2' : wf_slice s2) by (split; [exact Hlh2 | split; [exact Hm2 | split; [exact Hr2 | split; [exact Hwv2 | exact Hiso2]]]]).
    assert (Hwt' : wf_slice t) by (split; [exact Hlht | split; [exact Hmt | split; [exact Hrt | split; [exact Hwvt | exact Hisot]]]]).
    simpl sl_hi in *; simpl sl_lo in *.
    destruct (Z_lt_ge_dec (sl_hi t) (sl_hi s)) as [Ht_lt1 | Ht_ge1].
    + replace (sl_hi t <? sl_hi s2) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (sl_hi t <? sl_hi s) with true in Hinc by (symmetry; apply Z.ltb_lt; lia).
      rewrite !andb_true_iff in Hinc; destruct Hinc as [[Hba1 Hsi1] Hrec1].
      rewrite !andb_true_iff; repeat split.
      * exact Hba1.
      * rewrite <- Hs12_l in Hsi1. rewrite slice_restrict_lo, slice_restrict_restrict in Hsi1 by exact Hws12. exact Hsi1.
      * set (s_rem' := slice_restrict s (sl_hi t + 1) (sl_hi s)).
        assert (Hws_r : wf_slice s_rem') by (apply slice_restrict_wf; [exact Hws' | lia]).
        assert (Hcoal' : slices_can_coalesce s_rem' s2 = true).
        { apply slices_can_coalesce_spec in Hcoal. apply slices_can_coalesce_spec.
          unfold s_rem'. unfold_sr; rewrite slice_restrict_val, slice_restrict_modu, slice_restrict_abs_rem by exact Hws'. exact Hcoal. }
        assert (Hcc_eq : cons_coalesce s_rem' (s2 :: tl2') = slice_restrict s12 (sl_hi t + 1) (sl_hi s2) :: tl2').
        { unfold cons_coalesce. rewrite Hcoal'.
          unfold_sr; rewrite slice_restrict_hi.
          replace (sl_hi s + 1 =? sl_lo s2) with true by (symmetry; apply Z.eqb_eq; lia).
          simpl andb. f_equal.
          unfold s_rem', s12, slice_restrict. simpl.
          destruct (vou_is_isotropic (sl_val s)); reflexivity. }
        rewrite <- Hcc_eq.
        apply (IH tl1 s_rem' (s2 :: tl2')); simpl in *; try lia; try assumption.
        -- unfold_sr; rewrite slice_restrict_lo. exact Hrt1.
        -- unfold_sr; rewrite slice_restrict_hi. split; [exact Hws2' | split; [exact Hlo2 | split; [exact Hnext | exact Hrest2]]].
    + destruct (Z.eq_dec (sl_hi t) (sl_hi s)) as [Ht_eq1 | Ht_gt1].
      * replace (sl_hi t <? sl_hi s2) with true by (symmetry; apply Z.ltb_lt; lia).
        replace (sl_hi t <? sl_hi s) with false in Hinc by (symmetry; apply Z.ltb_ge; lia).
        replace (sl_hi s <? sl_hi t) with false in Hinc by (symmetry; apply Z.ltb_ge; lia).
        apply andb_true_iff in Hinc; destruct Hinc as [Hsi1 Hrec1].
        rewrite !andb_true_iff; repeat split.
        -- unfold boundary_aligned_for, s12; simpl.
           destruct (vou_is_isotropic (sl_val s)) eqn:Ei; [reflexivity |].
           simpl. apply slices_can_coalesce_spec in Hcoal. destruct Hcoal as (_ & Hms & Har & Hr20).
           apply Z.eqb_eq. rewrite Ht_eq1, <- Hlo2.
           unfold abs_rem in *; simpl in *. rewrite Har, Hr20, Z.add_0_r, Hms. reflexivity.
        -- rewrite Ht_eq1. replace (slice_restrict s12 (sl_lo s) (sl_hi s)) with s by (symmetry; exact Hs12_l). exact Hsi1.
        -- rewrite Ht_eq1. replace (sl_hi s + 1) with (sl_lo s2) by lia. rewrite Hs12_r. exact Hrec1.
      * replace (sl_hi t <? sl_hi s) with false in Hinc by (symmetry; apply Z.ltb_ge; lia).
        replace (sl_hi s <? sl_hi t) with true in Hinc by (symmetry; apply Z.ltb_lt; lia).
        apply andb_true_iff in Hinc; destruct Hinc as [Hsi1 Hrec1].
        rewrite om_is_included_cons, slice_restrict_hi, slice_restrict_lo in Hrec1.
        destruct (Z_lt_ge_dec (sl_hi t) (sl_hi s2)) as [Ht_lt2 | Ht_ge2].
        -- replace (sl_hi t <? sl_hi s2) with true in Hrec1 |- * by (symmetry; apply Z.ltb_lt; lia).
           rewrite !andb_true_iff in Hrec1; destruct Hrec1 as [[Hba2 Hsi2] Hrec2].
           rewrite !andb_true_iff; repeat split.
           ++ unfold boundary_aligned_for in *.
              apply slices_can_coalesce_spec in Hcoal. destruct Hcoal as (Hv & Hm & Har & _).
              simpl. rewrite Hv, Hm. unfold abs_rem in *. simpl in *. rewrite Har. exact Hba2.
           ++ rewrite slice_is_included_aligned_restrict_r by exact Hws12.
              rewrite slice_is_included_aligned_restrict_l in Hsi1 by exact Hwt'.
              unfold slice_is_included_aligned in *.
              replace (sl_val s12) with (sl_val s) by reflexivity.
              replace (sl_modu s12) with (sl_modu s) by reflexivity.
              replace (abs_rem s12) with (abs_rem s) by reflexivity.
              exact Hsi1.
           ++ replace (slice_restrict s12 (sl_hi t + 1) (sl_hi s2))
                 with (slice_restrict s2 (sl_hi t + 1) (sl_hi s2)).
              ** exact Hrec2.
              ** rewrite <- Hs12_r at 1. apply slice_restrict_restrict; exact Hws12.
        -- destruct (Z.eq_dec (sl_hi t) (sl_hi s2)) as [Ht_eq2 | Ht_gt2].
           ++ replace (sl_hi t <? sl_hi s2) with false in Hrec1 |- * by (symmetry; apply Z.ltb_ge; lia).
              replace (sl_hi s2 <? sl_hi t) with false in Hrec1 |- * by (symmetry; apply Z.ltb_ge; lia).
              apply andb_true_iff in Hrec1; destruct Hrec1 as [Hsi2 Hrec2].
              apply andb_true_iff; split; [| exact Hrec2].
              rewrite slice_is_included_aligned_restrict_l in Hsi1 by exact Hwt'.
              unfold slice_is_included_aligned in *.
              replace (sl_val s12) with (sl_val s) by reflexivity.
              replace (sl_modu s12) with (sl_modu s) by reflexivity.
              replace (abs_rem s12) with (abs_rem s) by reflexivity.
              exact Hsi1.
           ++ replace (sl_hi t <? sl_hi s2) with false in Hrec1 |- * by (symmetry; apply Z.ltb_ge; lia).
              replace (sl_hi s2 <? sl_hi t) with true in Hrec1 |- * by (symmetry; apply Z.ltb_lt; lia).
              apply andb_true_iff in Hrec1; destruct Hrec1 as [Hsi2 Hrec2].
              apply andb_true_iff; split.
              ** rewrite slice_is_included_aligned_restrict_l by exact Hwt'.
                 rewrite slice_is_included_aligned_restrict_l in Hsi1 by exact Hwt'.
                 unfold slice_is_included_aligned in *.
                 replace (sl_val s12) with (sl_val s) by reflexivity.
                 replace (sl_modu s12) with (sl_modu s) by reflexivity.
                 replace (abs_rem s12) with (abs_rem s) by reflexivity.
                 exact Hsi1.
              ** rewrite slice_restrict_restrict in Hrec2 by exact Hwt'. exact Hrec2.
Qed.

(** ========================================================================= *)
(** Generic sweep2_map well-formedness, size, and soundness                   *)
(** ========================================================================= *)

Lemma sweep2_map_wf_gen : forall (f : slice -> slice -> slice) n start m1 m2,
  (forall s1 s2, wf_slice s1 -> wf_slice s2 ->
     sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
     wf_slice (f s1 s2) /\ sl_lo (f s1 s2) = sl_lo s1 /\ sl_hi (f s1 s2) = sl_hi s1) ->
  (length m1 + length m2 <= n)%nat ->
  raw_wf_from start m1 -> raw_wf_from start m2 ->
  (m1 = [] <-> m2 = []) ->
  om_last_hi m1 = om_last_hi m2 ->
  wf_slices_from start (sweep2_map f m1 m2) /\
  (sweep2_map f m1 m2 = [] <-> m1 = []) /\
  om_last_hi (sweep2_map f m1 m2) = om_last_hi m1.
Proof.
  intros f n.
  induction n as [| n IH]; intros start m1 m2 Hf Hlen Hw1 Hw2 Hne Hsz.
  - destruct m1, m2; simpl in *; try lia; repeat split; try exact I; try reflexivity; tauto.
  - destruct m1 as [| s1 tl1]; destruct m2 as [| s2 tl2].
    + simpl; repeat split; try exact I; tauto.
    + exfalso. assert (s2 :: tl2 = []) by (apply Hne; reflexivity). discriminate.
    + exfalso. assert (s1 :: tl1 = []) by (apply Hne; reflexivity). discriminate.
    + destruct Hw1 as (Hws1 & Hlo1 & Hrt1).
      destruct Hw2 as (Hws2 & Hlo2 & Hrt2).
      rewrite sweep2_map_cons.
      destruct (sl_hi s1 <? sl_hi s2) eqn:Hlt12.
      * apply Z.ltb_lt in Hlt12.
        set (s2h := slice_restrict s2 (sl_lo s2) (sl_hi s1)).
        set (s2t := slice_restrict s2 (sl_hi s1 + 1) (sl_hi s2)).
        assert (Hws2h : wf_slice s2h) by (apply slice_restrict_wf; [exact Hws2 | destruct Hws1; lia]).
        assert (Hws2t : wf_slice s2t) by (apply slice_restrict_wf; [exact Hws2 | lia]).
        destruct (Hf s1 s2h Hws1 Hws2h (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity)))
          as (Hwres & Hlores & Hhires).
        assert (Htl1_ne : tl1 <> []).
        { intro Hnil; subst tl1. simpl in Hsz.
          destruct tl2 as [| s2' tl2']; [simpl in Hsz; lia |].
          change (sl_hi s1 = om_last_hi (s2' :: tl2')) in Hsz.
          pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (s2' :: tl2') Hrt2 (ltac:(discriminate))). lia. }
        assert (Hsz_rec : om_last_hi tl1 = om_last_hi (s2t :: tl2)).
        { destruct tl1 as [| s l]; [congruence |].
          change (om_last_hi (s1 :: s :: l)) with (om_last_hi (s :: l)) in Hsz.
          destruct tl2 as [| ? ?]; [simpl in Hsz |- *; unfold_sr; rewrite slice_restrict_hi; exact Hsz | exact Hsz]. }
        destruct (IH (sl_hi s1 + 1) tl1 (s2t :: tl2) Hf (ltac:(simpl in *; lia)) Hrt1
                    (conj Hws2t (conj (slice_restrict_lo _ _ _) (eq_rect_r (fun z => raw_wf_from (z + 1) tl2) Hrt2 (slice_restrict_hi s2 _ _))))
                    (ltac:(split; intro H; [congruence | discriminate])) Hsz_rec)
          as (Hwrec & Hnerec & Hszrec).
        split; [rewrite <- Hlo1, <- Hlores; apply cons_coalesce_wf; [exact Hwres | rewrite Hhires; exact Hwrec] |].
        split.
        -- split; [| discriminate].
           intro Hc. unfold cons_coalesce in Hc.
           destruct (sweep2_map f tl1 (s2t :: tl2)) as [| a b]; [discriminate |].
           destruct ((sl_hi (f s1 s2h) + 1 =? sl_lo a) && slices_can_coalesce (f s1 s2h) a); discriminate.
        -- rewrite cons_coalesce_last_hi by (rewrite Hhires; exact Hwrec).
           destruct (sweep2_map f tl1 (s2t :: tl2)) eqn:Erec.
           ++ exfalso. apply Htl1_ne. apply Hnerec; reflexivity.
           ++ rewrite Hszrec.
              destruct tl1 as [| ? ?]; [congruence | reflexivity].
      * destruct (sl_hi s2 <? sl_hi s1) eqn:Hlt21.
        -- apply Z.ltb_lt in Hlt21.
           set (s1h := slice_restrict s1 (sl_lo s1) (sl_hi s2)).
           set (s1t := slice_restrict s1 (sl_hi s2 + 1) (sl_hi s1)).
           assert (Hws1h : wf_slice s1h) by (apply slice_restrict_wf; [exact Hws1 | destruct Hws2; lia]).
           assert (Hws1t : wf_slice s1t) by (apply slice_restrict_wf; [exact Hws1 | lia]).
           destruct (Hf s1h s2 Hws1h Hws2 (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity)))
             as (Hwres & Hlores & Hhires).
           assert (Htl2_ne : tl2 <> []).
           { intro Hnil; subst tl2. simpl in Hsz.
             destruct tl1 as [| s1' tl1']; [simpl in Hsz; lia |].
             change (om_last_hi (s1' :: tl1') = sl_hi s2) in Hsz.
             pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (s1' :: tl1') Hrt1 (ltac:(discriminate))). lia. }
           assert (Hsz_rec : om_last_hi (s1t :: tl1) = om_last_hi tl2).
           { destruct tl2 as [| s l]; [congruence |].
             change (om_last_hi (s2 :: s :: l)) with (om_last_hi (s :: l)) in Hsz.
             destruct tl1 as [| ? ?]; [simpl in Hsz |- *; unfold_sr; rewrite slice_restrict_hi; exact Hsz | exact Hsz]. }
           destruct (IH (sl_hi s2 + 1) (s1t :: tl1) tl2 Hf (ltac:(simpl in *; lia))
                       (conj Hws1t (conj (slice_restrict_lo _ _ _) (eq_rect_r (fun z => raw_wf_from (z + 1) tl1) Hrt1 (slice_restrict_hi s1 _ _))))
                       Hrt2 (ltac:(split; intro H; [discriminate | congruence])) Hsz_rec)
             as (Hwrec & Hnerec & Hszrec).
           split; [rewrite <- Hlo1, <- (slice_restrict_lo s1 (sl_lo s1) (sl_hi s2)); fold s1h; rewrite <- Hlores;
                   apply cons_coalesce_wf; [exact Hwres | rewrite Hhires; unfold_sr; rewrite slice_restrict_hi; exact Hwrec] |].
           split.
           ++ split; [| discriminate].
              intro Hc. unfold cons_coalesce in Hc.
              destruct (sweep2_map f (s1t :: tl1) tl2) as [| a b]; [discriminate |].
              destruct ((sl_hi (f s1h s2) + 1 =? sl_lo a) && slices_can_coalesce (f s1h s2) a); discriminate.
           ++ rewrite cons_coalesce_last_hi by (rewrite Hhires; unfold_sr; rewrite slice_restrict_hi; exact Hwrec).
              destruct (sweep2_map f (s1t :: tl1) tl2) eqn:Erec.
              ** exfalso. assert (s1t :: tl1 = []) by (apply Hnerec; reflexivity). discriminate.
              ** rewrite Hszrec.
                 destruct tl1 as [| ? ?]; [simpl; unfold_sr; rewrite slice_restrict_hi; reflexivity | reflexivity].
        -- apply Z.ltb_ge in Hlt12; apply Z.ltb_ge in Hlt21.
           destruct (Hf s1 s2 Hws1 Hws2 (ltac:(lia)) (ltac:(lia))) as (Hwres & Hlores & Hhires).
           assert (Hne_tl : tl1 = [] <-> tl2 = []).
           { split; intro Hnil; subst.
             - destruct tl2 as [| s2' tl2']; [reflexivity |].
               simpl in Hsz. change (sl_hi s1 = om_last_hi (s2' :: tl2')) in Hsz.
               pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (s2' :: tl2') Hrt2 (ltac:(discriminate))). lia.
             - destruct tl1 as [| s1' tl1']; [reflexivity |].
               simpl in Hsz. change (om_last_hi (s1' :: tl1') = sl_hi s2) in Hsz.
               pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (s1' :: tl1') Hrt1 (ltac:(discriminate))). lia. }
           assert (Hsz_rec : om_last_hi tl1 = om_last_hi tl2).
           { destruct tl1 as [| a b], tl2 as [| c d]; simpl in *; try reflexivity; try exact Hsz;
               [exfalso; assert (c :: d = []) by (apply Hne_tl; reflexivity); discriminate
               | exfalso; assert (a :: b = []) by (apply Hne_tl; reflexivity); discriminate]. }
           assert (Hrt2' : raw_wf_from (sl_hi s1 + 1) tl2) by (replace (sl_hi s1 + 1) with (sl_hi s2 + 1) by lia; exact Hrt2).
           destruct (IH (sl_hi s1 + 1) tl1 tl2 Hf (ltac:(simpl in *; lia)) Hrt1 Hrt2' Hne_tl Hsz_rec)
             as (Hwrec & Hnerec & Hszrec).
           split; [rewrite <- Hlo1, <- Hlores; apply cons_coalesce_wf; [exact Hwres | rewrite Hhires; exact Hwrec] |].
           split.
           ++ split; [| discriminate].
              intro Hc. unfold cons_coalesce in Hc.
              destruct (sweep2_map f tl1 tl2) as [| a b]; [discriminate |].
              destruct ((sl_hi (f s1 s2) + 1 =? sl_lo a) && slices_can_coalesce (f s1 s2) a); discriminate.
           ++ rewrite cons_coalesce_last_hi by (rewrite Hhires; exact Hwrec).
              destruct (sweep2_map f tl1 tl2) as [| a b] eqn:Erec.
              ** assert (tl1 = []) by (apply Hnerec; reflexivity). subst tl1. simpl. exact Hhires.
              ** rewrite Hszrec.
                 destruct tl1 as [| ? ?]; [exfalso; assert (a :: b = []) by (apply Hnerec; reflexivity); discriminate | reflexivity].
Qed.

Lemma sweep2_map_sound_l_gen : forall (f : slice -> slice -> slice) le M n start m1 m2,
  (forall s1 s2, wf_slice s1 -> wf_slice s2 ->
     sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
     wf_slice (f s1 s2) /\ sl_lo (f s1 s2) = sl_lo s1 /\ sl_hi (f s1 s2) = sl_hi s1) ->
  (forall s1 s2, wf_slice s1 -> wf_slice s2 ->
     sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
     gamma_slice le s1 M -> gamma_slice le (f s1 s2) M) ->
  (length m1 + length m2 <= n)%nat ->
  raw_wf_from start m1 -> raw_wf_from start m2 ->
  (m1 = [] <-> m2 = []) ->
  om_last_hi m1 = om_last_hi m2 ->
  gamma_offsetmap le m1 M ->
  gamma_offsetmap le (sweep2_map f m1 m2) M.
Proof.
  intros f le M n.
  induction n as [| n IH]; intros start m1 m2 Hfw Hfs Hlen Hw1 Hw2 Hne Hsz Hg1.
  - destruct m1, m2; simpl in *; try lia; constructor.
  - destruct m1 as [| s1 tl1]; destruct m2 as [| s2 tl2]; try constructor.
    + destruct Hw1 as (Hws1 & Hlo1 & Hrt1).
      destruct Hw2 as (Hws2 & Hlo2 & Hrt2).
      inversion Hg1 as [| ? ? Hgs1 Hgtl1]; subst.
      rewrite sweep2_map_cons.
      destruct (sl_hi s1 <? sl_hi s2) eqn:Hlt12.
      * apply Z.ltb_lt in Hlt12.
        set (s2h := slice_restrict s2 (sl_lo s2) (sl_hi s1)).
        set (s2t := slice_restrict s2 (sl_hi s1 + 1) (sl_hi s2)).
        assert (Hws2h : wf_slice s2h) by (apply slice_restrict_wf; [exact Hws2 | destruct Hws1; lia]).
        assert (Hws2t : wf_slice s2t) by (apply slice_restrict_wf; [exact Hws2 | lia]).
        destruct (Hfw s1 s2h Hws1 Hws2h (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity)))
          as (Hwres & Hlores & Hhires).
        assert (Htl1_ne : tl1 <> []).
        { intro Hnil; subst tl1. simpl in Hsz.
          destruct tl2 as [| s2' tl2']; [simpl in Hsz; lia |].
          change (sl_hi s1 = om_last_hi (s2' :: tl2')) in Hsz.
          pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (s2' :: tl2') Hrt2 (ltac:(discriminate))). lia. }
        assert (Hsz_rec : om_last_hi tl1 = om_last_hi (s2t :: tl2)).
        { destruct tl1 as [| s l]; [congruence |].
          change (om_last_hi (s1 :: s :: l)) with (om_last_hi (s :: l)) in Hsz.
          destruct tl2 as [| ? ?]; [simpl in Hsz |- *; unfold_sr; rewrite slice_restrict_hi; exact Hsz | exact Hsz]. }
        assert (Hrw2t : raw_wf_from (sl_hi s1 + 1) (s2t :: tl2)).
        { split; [exact Hws2t | split; [unfold_sr; apply slice_restrict_lo | unfold_sr; rewrite slice_restrict_hi; exact Hrt2]]. }
        destruct (sweep2_map_wf_gen f (length tl1 + length (s2t :: tl2)) (sl_hi s1 + 1) tl1 (s2t :: tl2)
                    Hfw (Nat.le_refl _) Hrt1 Hrw2t (ltac:(split; intro H; [congruence | discriminate])) Hsz_rec)
          as (Hwrec & _ & _).
        apply cons_coalesce_gamma_iff; [exact Hwres | rewrite Hhires; exact Hwrec |].
        split.
        -- apply Hfs; [exact Hws1 | exact Hws2h | unfold_sr; rewrite slice_restrict_lo; lia | unfold_sr; rewrite slice_restrict_hi; reflexivity | exact Hgs1].
        -- apply (IH (sl_hi s1 + 1) tl1 (s2t :: tl2)); simpl in *; try lia; try assumption.
           split; intro H; [congruence | discriminate].
      * destruct (sl_hi s2 <? sl_hi s1) eqn:Hlt21.
        -- apply Z.ltb_lt in Hlt21.
           set (s1h := slice_restrict s1 (sl_lo s1) (sl_hi s2)).
           set (s1t := slice_restrict s1 (sl_hi s2 + 1) (sl_hi s1)).
           assert (Hws1h : wf_slice s1h) by (apply slice_restrict_wf; [exact Hws1 | destruct Hws2; lia]).
           assert (Hws1t : wf_slice s1t) by (apply slice_restrict_wf; [exact Hws1 | lia]).
           destruct (Hfw s1h s2 Hws1h Hws2 (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity)))
             as (Hwres & Hlores & Hhires).
           assert (Htl2_ne : tl2 <> []).
           { intro Hnil; subst tl2. simpl in Hsz.
             destruct tl1 as [| s1' tl1']; [simpl in Hsz; lia |].
             change (om_last_hi (s1' :: tl1') = sl_hi s2) in Hsz.
             pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (s1' :: tl1') Hrt1 (ltac:(discriminate))). lia. }
           assert (Hsz_rec : om_last_hi (s1t :: tl1) = om_last_hi tl2).
           { destruct tl2 as [| s l]; [congruence |].
             change (om_last_hi (s2 :: s :: l)) with (om_last_hi (s :: l)) in Hsz.
             destruct tl1 as [| ? ?]; [simpl in Hsz |- *; unfold_sr; rewrite slice_restrict_hi; exact Hsz | exact Hsz]. }
           assert (Hrw1t : raw_wf_from (sl_hi s2 + 1) (s1t :: tl1)).
           { split; [exact Hws1t | split; [unfold_sr; apply slice_restrict_lo | unfold_sr; rewrite slice_restrict_hi; exact Hrt1]]. }
           destruct (sweep2_map_wf_gen f (length (s1t :: tl1) + length tl2) (sl_hi s2 + 1) (s1t :: tl1) tl2
                       Hfw (Nat.le_refl _) Hrw1t Hrt2 (ltac:(split; intro H; [discriminate | congruence])) Hsz_rec)
             as (Hwrec & _ & _).
           apply cons_coalesce_gamma_iff; [exact Hwres | rewrite Hhires; unfold_sr; rewrite slice_restrict_hi; exact Hwrec |].
           split.
           ++ apply Hfs; [exact Hws1h | exact Hws2 | unfold_sr; rewrite slice_restrict_lo; lia | unfold_sr; rewrite slice_restrict_hi; reflexivity |].
              apply gamma_slice_restrict; [exact Hws1 | lia | destruct Hws2; lia | lia | exact Hgs1].
           ++ apply (IH (sl_hi s2 + 1) (s1t :: tl1) tl2); simpl in *; try lia; try assumption.
              ** split; intro H; [discriminate | congruence].
              ** constructor; [apply gamma_slice_restrict; [exact Hws1 | destruct Hws2; lia | lia | lia | exact Hgs1] | exact Hgtl1].
        -- apply Z.ltb_ge in Hlt12; apply Z.ltb_ge in Hlt21.
           destruct (Hfw s1 s2 Hws1 Hws2 (ltac:(lia)) (ltac:(lia))) as (Hwres & Hlores & Hhires).
           assert (Hne_tl : tl1 = [] <-> tl2 = []).
           { split; intro Hnil; subst.
             - destruct tl2 as [| s2' tl2']; [reflexivity |].
               simpl in Hsz. change (sl_hi s1 = om_last_hi (s2' :: tl2')) in Hsz.
               pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (s2' :: tl2') Hrt2 (ltac:(discriminate))). lia.
             - destruct tl1 as [| s1' tl1']; [reflexivity |].
               simpl in Hsz. change (om_last_hi (s1' :: tl1') = sl_hi s2) in Hsz.
               pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (s1' :: tl1') Hrt1 (ltac:(discriminate))). lia. }
           assert (Hsz_rec : om_last_hi tl1 = om_last_hi tl2).
           { destruct tl1 as [| a b], tl2 as [| c d]; simpl in *; try reflexivity; try exact Hsz;
               [exfalso; assert (c :: d = []) by (apply Hne_tl; reflexivity); discriminate
               | exfalso; assert (a :: b = []) by (apply Hne_tl; reflexivity); discriminate]. }
           assert (Hrt2' : raw_wf_from (sl_hi s1 + 1) tl2) by (replace (sl_hi s1 + 1) with (sl_hi s2 + 1) by lia; exact Hrt2).
           destruct (sweep2_map_wf_gen f (length tl1 + length tl2) (sl_hi s1 + 1) tl1 tl2
                       Hfw (Nat.le_refl _) Hrt1 Hrt2' Hne_tl Hsz_rec)
             as (Hwrec & _ & _).
           apply cons_coalesce_gamma_iff; [exact Hwres | rewrite Hhires; exact Hwrec |].
           split.
           ++ apply Hfs; [exact Hws1 | exact Hws2 | lia | lia | exact Hgs1].
           ++ apply (IH (sl_hi s1 + 1) tl1 tl2); simpl in *; try lia; try assumption.
Qed.

Lemma sweep2_map_comm : forall f g,
  (forall s1 s2, f s1 s2 = g s2 s1) ->
  forall n m1 m2,
    (length m1 + length m2 <= n)%nat ->
    sweep2_map f m1 m2 = sweep2_map g m2 m1.
Proof.
  intros f g Hfg n.
  induction n as [| n IH]; intros m1 m2 Hlen.
  - destruct m1, m2; simpl in *; try lia; reflexivity.
  - destruct m1 as [| s1 tl1]; destruct m2 as [| s2 tl2]; try reflexivity.
    rewrite !sweep2_map_cons.
    destruct (sl_hi s1 <? sl_hi s2) eqn:Hlt12.
    + apply Z.ltb_lt in Hlt12.
      replace (sl_hi s2 <? sl_hi s1) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (sl_hi s1 <? sl_hi s2) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite Hfg, (IH tl1 (slice_restrict s2 (sl_hi s1 + 1) (sl_hi s2) :: tl2)) by (simpl in *; lia).
      reflexivity.
    + destruct (sl_hi s2 <? sl_hi s1) eqn:Hlt21.
      * apply Z.ltb_lt in Hlt21.
        rewrite Hfg, (IH (slice_restrict s1 (sl_hi s2 + 1) (sl_hi s1) :: tl1) tl2) by (simpl in *; lia).
        reflexivity.
      * rewrite Hfg, (IH tl1 tl2) by (simpl in *; lia). reflexivity.
Qed.

Lemma sweep2_map_incl_gen : forall f g,
  (forall s1 s2, wf_slice s1 -> wf_slice s2 ->
     sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
     wf_slice (f s1 s2) /\ sl_lo (f s1 s2) = sl_lo s1 /\ sl_hi (f s1 s2) = sl_hi s1) ->
  (forall s1 s2, wf_slice s1 -> wf_slice s2 ->
     sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
     wf_slice (g s1 s2) /\ sl_lo (g s1 s2) = sl_lo s1 /\ sl_hi (g s1 s2) = sl_hi s1) ->
  (forall s1 s2, wf_slice s1 -> wf_slice s2 ->
     sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
     slice_is_included_aligned (f s1 s2) (g s1 s2) = true) ->
  forall n start m1 m2,
    (length m1 + length m2 <= n)%nat ->
    raw_wf_from start m1 -> raw_wf_from start m2 ->
    (m1 = [] <-> m2 = []) ->
    om_last_hi m1 = om_last_hi m2 ->
    om_is_included (sweep2_map f m1 m2) (sweep2_map g m1 m2) = true.
Proof.
  intros f g Hwf_f Hwf_g Hfg n.
  induction n as [| n IH]; intros start m1 m2 Hlen Hw1 Hw2 Hne Hsz.
  - destruct m1, m2; simpl in *; try lia; reflexivity.
  - destruct m1 as [| s1 tl1]; destruct m2 as [| s2 tl2].
    + reflexivity.
    + exfalso. assert (s2 :: tl2 = []) by (apply Hne; reflexivity). discriminate.
    + exfalso. assert (s1 :: tl1 = []) by (apply Hne; reflexivity). discriminate.
    + destruct Hw1 as (Hws1 & Hlo1 & Hrt1).
      destruct Hw2 as (Hws2 & Hlo2 & Hrt2).
      rewrite !sweep2_map_cons.
      assert (Hstep_cc : forall sf sg rf rg,
        wf_slice sf -> wf_slice sg ->
        sl_lo sf = start -> sl_lo sg = start ->
        sl_hi sf = sl_hi sg ->
        wf_slices_from (sl_hi sf + 1) rf -> wf_slices_from (sl_hi sg + 1) rg ->
        slice_is_included_aligned sf sg = true ->
        om_is_included rf rg = true ->
        om_is_included (cons_coalesce sf rf) (cons_coalesce sg rg) = true).
      { intros sf sg rf rg Hwsf Hwsg Hlosf Hlosg Hhieq Hwrf Hwrg Hsi Hrec.
        apply (om_is_included_cons_coalesce_l_imp (length rf + length (cons_coalesce sg rg)));
          try assumption; [lia | |].
        - apply wf_slices_from_raw. rewrite Hlosf, <- Hlosg. apply cons_coalesce_wf; assumption.
        - apply (om_is_included_cons_coalesce_r_imp (length (sf :: rf) + length rg));
            try assumption; [lia | |].
          + rewrite Hlosg, <- Hlosf. split; [exact Hwsf | split; [reflexivity | apply wf_slices_from_raw; exact Hwrf]].
          + rewrite om_is_included_cons, Hhieq, Z.ltb_irrefl.
            apply andb_true_iff; split; assumption. }
      destruct (sl_hi s1 <? sl_hi s2) eqn:Hlt12.
      * apply Z.ltb_lt in Hlt12.
        set (s2h := slice_restrict s2 (sl_lo s2) (sl_hi s1)).
        set (s2t := slice_restrict s2 (sl_hi s1 + 1) (sl_hi s2)).
        assert (Hws2h : wf_slice s2h) by (apply slice_restrict_wf; [exact Hws2 | destruct Hws1; lia]).
        assert (Hws2t : wf_slice s2t) by (apply slice_restrict_wf; [exact Hws2 | lia]).
        assert (Htl1_ne : tl1 <> []).
        { intro Hnil; subst tl1. simpl in Hsz.
          destruct tl2 as [| s2' tl2']; [simpl in Hsz; lia |].
          change (sl_hi s1 = om_last_hi (s2' :: tl2')) in Hsz.
          pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (s2' :: tl2') Hrt2 (ltac:(discriminate))). lia. }
        assert (Hsz_rec : om_last_hi tl1 = om_last_hi (s2t :: tl2)).
        { destruct tl1 as [| s l]; [congruence |].
          change (om_last_hi (s1 :: s :: l)) with (om_last_hi (s :: l)) in Hsz.
          destruct tl2 as [| ? ?]; [simpl in Hsz |- *; unfold_sr; rewrite slice_restrict_hi; exact Hsz | exact Hsz]. }
        assert (Hrw2t : raw_wf_from (sl_hi s1 + 1) (s2t :: tl2)).
        { split; [exact Hws2t | split; [unfold_sr; apply slice_restrict_lo | unfold_sr; rewrite slice_restrict_hi; exact Hrt2]]. }
        destruct (Hwf_f s1 s2h Hws1 Hws2h (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity))) as (Hwf1 & Hlo_f & Hhi_f).
        destruct (Hwf_g s1 s2h Hws1 Hws2h (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity))) as (Hwg1 & Hlo_g & Hhi_g).
        destruct (sweep2_map_wf_gen f (length tl1 + length (s2t :: tl2)) (sl_hi s1 + 1) tl1 (s2t :: tl2)
                    Hwf_f (Nat.le_refl _) Hrt1 Hrw2t (ltac:(split; intro H; [congruence | discriminate])) Hsz_rec) as (Hwrf & _).
        destruct (sweep2_map_wf_gen g (length tl1 + length (s2t :: tl2)) (sl_hi s1 + 1) tl1 (s2t :: tl2)
                    Hwf_g (Nat.le_refl _) Hrt1 Hrw2t (ltac:(split; intro H; [congruence | discriminate])) Hsz_rec) as (Hwrg & _).
        apply Hstep_cc; try assumption; try lia.
        -- rewrite Hhi_f; exact Hwrf.
        -- rewrite Hhi_g; exact Hwrg.
        -- apply Hfg; [exact Hws1 | exact Hws2h | unfold_sr; rewrite slice_restrict_lo; lia | unfold_sr; rewrite slice_restrict_hi; reflexivity].
        -- apply (IH (sl_hi s1 + 1) tl1 (s2t :: tl2)); simpl in *; try lia; try assumption.
           split; intro H; [congruence | discriminate].
      * destruct (sl_hi s2 <? sl_hi s1) eqn:Hlt21.
        -- apply Z.ltb_lt in Hlt21.
           set (s1h := slice_restrict s1 (sl_lo s1) (sl_hi s2)).
           set (s1t := slice_restrict s1 (sl_hi s2 + 1) (sl_hi s1)).
           assert (Hws1h : wf_slice s1h) by (apply slice_restrict_wf; [exact Hws1 | destruct Hws2; lia]).
           assert (Hws1t : wf_slice s1t) by (apply slice_restrict_wf; [exact Hws1 | lia]).
           assert (Htl2_ne : tl2 <> []).
           { intro Hnil; subst tl2. simpl in Hsz.
             destruct tl1 as [| s1' tl1']; [simpl in Hsz; lia |].
             change (om_last_hi (s1' :: tl1') = sl_hi s2) in Hsz.
             pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (s1' :: tl1') Hrt1 (ltac:(discriminate))). lia. }
           assert (Hsz_rec : om_last_hi (s1t :: tl1) = om_last_hi tl2).
           { destruct tl2 as [| s l]; [congruence |].
             change (om_last_hi (s2 :: s :: l)) with (om_last_hi (s :: l)) in Hsz.
             destruct tl1 as [| ? ?]; [simpl in Hsz |- *; unfold_sr; rewrite slice_restrict_hi; exact Hsz | exact Hsz]. }
           assert (Hrw1t : raw_wf_from (sl_hi s2 + 1) (s1t :: tl1)).
           { split; [exact Hws1t | split; [unfold_sr; apply slice_restrict_lo | unfold_sr; rewrite slice_restrict_hi; exact Hrt1]]. }
           destruct (Hwf_f s1h s2 Hws1h Hws2 (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity))) as (Hwf1 & Hlo_f & Hhi_f).
           destruct (Hwf_g s1h s2 Hws1h Hws2 (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity))) as (Hwg1 & Hlo_g & Hhi_g).
           destruct (sweep2_map_wf_gen f (length (s1t :: tl1) + length tl2) (sl_hi s2 + 1) (s1t :: tl1) tl2
                       Hwf_f (Nat.le_refl _) Hrw1t Hrt2 (ltac:(split; intro H; [discriminate | congruence])) Hsz_rec) as (Hwrf & _).
           destruct (sweep2_map_wf_gen g (length (s1t :: tl1) + length tl2) (sl_hi s2 + 1) (s1t :: tl1) tl2
                       Hwf_g (Nat.le_refl _) Hrw1t Hrt2 (ltac:(split; intro H; [discriminate | congruence])) Hsz_rec) as (Hwrg & _).
           apply Hstep_cc; try assumption.
           ++ rewrite Hlo_f; unfold_sr; rewrite slice_restrict_lo; exact Hlo1.
           ++ rewrite Hlo_g; unfold_sr; rewrite slice_restrict_lo; exact Hlo1.
           ++ rewrite Hhi_f, Hhi_g; reflexivity.
           ++ rewrite Hhi_f; unfold_sr; rewrite slice_restrict_hi; exact Hwrf.
           ++ rewrite Hhi_g; unfold_sr; rewrite slice_restrict_hi; exact Hwrg.
           ++ apply Hfg; [exact Hws1h | exact Hws2 | unfold_sr; rewrite slice_restrict_lo; lia | unfold_sr; rewrite slice_restrict_hi; reflexivity].
           ++ apply (IH (sl_hi s2 + 1) (s1t :: tl1) tl2); simpl in *; try lia; try assumption.
              split; intro H; [discriminate | congruence].
        -- apply Z.ltb_ge in Hlt12; apply Z.ltb_ge in Hlt21.
           assert (Hne_tl : tl1 = [] <-> tl2 = []).
           { split; intro Hnil; subst.
             - destruct tl2 as [| s2' tl2']; [reflexivity |].
               simpl in Hsz. change (sl_hi s1 = om_last_hi (s2' :: tl2')) in Hsz.
               pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (s2' :: tl2') Hrt2 (ltac:(discriminate))). lia.
             - destruct tl1 as [| s1' tl1']; [reflexivity |].
               simpl in Hsz. change (om_last_hi (s1' :: tl1') = sl_hi s2) in Hsz.
               pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (s1' :: tl1') Hrt1 (ltac:(discriminate))). lia. }
           assert (Hsz_rec : om_last_hi tl1 = om_last_hi tl2).
           { destruct tl1 as [| a b], tl2 as [| c d]; simpl in *; try reflexivity; try exact Hsz;
               [exfalso; assert (c :: d = []) by (apply Hne_tl; reflexivity); discriminate
               | exfalso; assert (a :: b = []) by (apply Hne_tl; reflexivity); discriminate]. }
           assert (Hrt2' : raw_wf_from (sl_hi s1 + 1) tl2) by (replace (sl_hi s1 + 1) with (sl_hi s2 + 1) by lia; exact Hrt2).
           destruct (Hwf_f s1 s2 Hws1 Hws2 (ltac:(lia)) (ltac:(lia))) as (Hwf1 & Hlo_f & Hhi_f).
           destruct (Hwf_g s1 s2 Hws1 Hws2 (ltac:(lia)) (ltac:(lia))) as (Hwg1 & Hlo_g & Hhi_g).
           destruct (sweep2_map_wf_gen f (length tl1 + length tl2) (sl_hi s1 + 1) tl1 tl2
                       Hwf_f (Nat.le_refl _) Hrt1 Hrt2' Hne_tl Hsz_rec) as (Hwrf & _).
           destruct (sweep2_map_wf_gen g (length tl1 + length tl2) (sl_hi s1 + 1) tl1 tl2
                       Hwf_g (Nat.le_refl _) Hrt1 Hrt2' Hne_tl Hsz_rec) as (Hwrg & _).
           apply Hstep_cc; try assumption; try lia.
           ++ rewrite Hhi_f; exact Hwrf.
           ++ rewrite Hhi_g; exact Hwrg.
           ++ apply Hfg; [exact Hws1 | exact Hws2 | lia | lia].
           ++ apply (IH (sl_hi s1 + 1) tl1 tl2); simpl in *; try lia; try assumption.
Qed.

(** ========================================================================= *)
(** 2. Join: om_join                                                          *)
(** ========================================================================= *)

Definition slice_join (s1 s2 : slice) : slice :=
  if vou_is_bottom (sl_val s1) then s2
  else if vou_is_bottom (sl_val s2) then s1
  else if vou_is_isotropic (sl_val s1) && vou_is_isotropic (sl_val s2) then
    mk_slice (sl_lo s1) (sl_hi s1) 0 1 (vou_join (sl_val s1) (sl_val s2))
  else if Z.eqb (sl_modu s1) (sl_modu s2) && Z.eqb (abs_rem s1) (abs_rem s2) then
    mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s1) (sl_modu s1) (vou_join (sl_val s1) (sl_val s2))
  else if vou_is_isotropic (sl_val s1) then
    mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s2) (sl_modu s2) (vou_join (sl_val s1) (sl_val s2))
  else if vou_is_isotropic (sl_val s2) then
    mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s1) (sl_modu s1) (vou_join (sl_val s1) (sl_val s2))
  else
    mk_slice (sl_lo s1) (sl_hi s1) 0 1 (vou_join (vou_topify (sl_val s1)) (vou_topify (sl_val s2))).

Definition om_join (m1 m2 : offsetmap) : offsetmap :=
  sweep2_map slice_join m1 m2.

Lemma vou_join_isotropic : forall v1 v2,
  vou_is_isotropic v1 = true -> vou_is_isotropic v2 = true ->
  vou_is_isotropic (vou_join v1 v2) = true.
Proof.
  intros [f1 s1] [f2 s2] H1 H2.
  unfold vou_join.
  destruct (vou_is_bottom (mk_vou f1 s1)); [exact H2 |].
  destruct (vou_is_bottom (mk_vou f2 s2)); [exact H1 |].
  destruct s1, s2; simpl in *; try discriminate; reflexivity.
Qed.

Lemma slice_join_wf : forall s1 s2,
  wf_slice s1 -> wf_slice s2 ->
  sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
  wf_slice (slice_join s1 s2) /\
  sl_lo (slice_join s1 s2) = sl_lo s1 /\
  sl_hi (slice_join s1 s2) = sl_hi s1.
Proof.
  intros s1 s2 Hw1 Hw2 Hlo Hhi.
  destruct Hw1 as (Hlh1 & Hm1 & Hr1 & Hwv1 & Hiso1).
  destruct Hw2 as (Hlh2 & Hm2 & Hr2 & Hwv2 & Hiso2).
  assert (Hws1 : wf_slice s1) by (split; [exact Hlh1 | split; [exact Hm1 | split; [exact Hr1 | split; [exact Hwv1 | exact Hiso1]]]]).
  assert (Hws2 : wf_slice s2) by (split; [exact Hlh2 | split; [exact Hm2 | split; [exact Hr2 | split; [exact Hwv2 | exact Hiso2]]]]).
  unfold slice_join.
  destruct (vou_is_bottom (sl_val s1)); [split; [exact Hws2 | lia] |].
  destruct (vou_is_bottom (sl_val s2)); [split; [exact Hws1 | lia] |].
  destruct (vou_is_isotropic (sl_val s1) && vou_is_isotropic (sl_val s2)) eqn:Eii.
  - split; [| simpl; lia].
    unfold wf_slice; simpl.
    split; [exact Hlh1 | split; [lia | split; [lia | split; [apply vou_join_wf; assumption | intros _; split; reflexivity]]]].
  - destruct ((sl_modu s1 =? sl_modu s2) && (abs_rem s1 =? abs_rem s2)).
    + split; [apply mk_norm_slice_wf; [exact Hlh1 | apply vou_join_wf; assumption] |].
      rewrite mk_norm_slice_lo, mk_norm_slice_hi; split; reflexivity.
    + destruct (vou_is_isotropic (sl_val s1)).
      * split; [apply mk_norm_slice_wf; [exact Hlh1 | apply vou_join_wf; assumption] |].
        rewrite mk_norm_slice_lo, mk_norm_slice_hi; split; reflexivity.
      * destruct (vou_is_isotropic (sl_val s2)).
        -- split; [apply mk_norm_slice_wf; [exact Hlh1 | apply vou_join_wf; assumption] |].
           rewrite mk_norm_slice_lo, mk_norm_slice_hi; split; reflexivity.
        -- split; [| simpl; lia].
           unfold wf_slice; simpl.
           split; [exact Hlh1 | split; [lia | split; [lia | split; [apply vou_join_wf; apply vou_topify_wf; assumption | intros _; split; reflexivity]]]].
Qed.

Lemma slice_join_incl_l : forall s1 s2,
  wf_slice s1 -> wf_slice s2 ->
  sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
  slice_is_included_aligned s1 (slice_join s1 s2) = true.
Proof.
  intros s1 s2 Hw1 Hw2 Hlo Hhi.
  destruct Hw1 as (Hlh1 & Hm1 & Hr1 & Hwv1 & Hiso1).
  destruct Hw2 as (Hlh2 & Hm2 & Hr2 & Hwv2 & Hiso2).
  assert (Hws1 : wf_slice s1) by (split; [exact Hlh1 | split; [exact Hm1 | split; [exact Hr1 | split; [exact Hwv1 | exact Hiso1]]]]).
  unfold slice_join.
  destruct (vou_is_bottom (sl_val s1)) eqn:Hb1.
  - unfold slice_is_included_aligned. rewrite Hb1. reflexivity.
  - destruct (vou_is_bottom (sl_val s2)) eqn:Hb2.
    + apply slice_is_included_aligned_refl; exact Hws1.
    + destruct (vou_is_isotropic (sl_val s1) && vou_is_isotropic (sl_val s2)) eqn:Eii.
      * apply andb_true_iff in Eii; destruct Eii as [Hi1 Hi2].
        unfold slice_is_included_aligned; simpl.
        rewrite Hb1, vou_join_isotropic by assumption.
        apply vou_join_incl_l; assumption.
      * assert (Hmk_incl : forall r m, 0 < m ->
          (vou_is_isotropic (sl_val s1) = true \/ (sl_modu s1 = m /\ (sl_lo s1 + r) mod m = abs_rem s1)) ->
          slice_is_included_aligned s1 (mk_norm_slice (sl_lo s1) (sl_hi s1) r m (vou_join (sl_val s1) (sl_val s2))) = true).
        { intros r m Hm Hal.
          unfold mk_norm_slice, slice_is_included_aligned.
          rewrite Hb1.
          destruct (vou_is_isotropic (vou_join (sl_val s1) (sl_val s2))) eqn:Ej; simpl.
          - rewrite Ej. apply vou_join_incl_l; assumption.
          - replace (m <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hm).
            simpl. rewrite Ej.
            destruct Hal as [Hi1 | [Hmeq Hareq]].
            + rewrite Hi1. apply vou_join_incl_l; assumption.
            + destruct (vou_is_isotropic (sl_val s1)); [apply vou_join_incl_l; assumption |].
              rewrite Hmeq, Z.eqb_refl.
              replace (abs_rem (mk_slice (sl_lo s1) (sl_hi s1) (r mod m) m (vou_join (sl_val s1) (sl_val s2))))
                 with (abs_rem s1).
              * rewrite Z.eqb_refl; simpl. apply vou_join_incl_l; assumption.
              * symmetry. unfold abs_rem at 1; simpl.
                rewrite Z.add_mod by lia. rewrite Z.mod_mod by lia. rewrite <- Z.add_mod by lia.
                exact Hareq. }
        destruct ((sl_modu s1 =? sl_modu s2) && (abs_rem s1 =? abs_rem s2)) eqn:Hal.
        -- apply Hmk_incl; [exact Hm1 | right; split; reflexivity].
        -- destruct (vou_is_isotropic (sl_val s1)) eqn:Hi1.
           ++ apply Hmk_incl; [exact Hm2 | left; reflexivity].
           ++ destruct (vou_is_isotropic (sl_val s2)) eqn:Hi2.
              ** apply Hmk_incl; [exact Hm1 | right; split; reflexivity].
              ** unfold slice_is_included_aligned; simpl.
                 rewrite Hb1, vou_join_isotropic by (apply vou_topify_isotropic).
                 (* Need vou_is_included (sl_val s1) (vou_join (vou_topify (sl_val s1)) (vou_topify (sl_val s2))) = true *)
                 unfold vou_is_included. rewrite Hb1.
                 assert (Ht1 : vou_is_bottom (vou_topify (sl_val s1)) = false).
                 { destruct (sl_val s1) as [f [| | lo hi r m |]]; simpl in *; try discriminate; exact Hb1. }
                 unfold vou_join. rewrite Ht1.
                 destruct (vou_is_bottom (vou_topify (sl_val s2))) eqn:Ht2;
                   destruct (sl_val s1) as [f1 [| | lo1 hi1 r1 m1 |]]; simpl in *; try discriminate;
                   destruct (sl_val s2) as [f2 [| | lo2 hi2 r2 m2 |]]; simpl in *; try discriminate;
                   destruct (v_init f1), (v_esc f1), (v_init f2), (v_esc f2); reflexivity.
Qed.

Lemma slice_join_incl_r : forall s1 s2,
  wf_slice s1 -> wf_slice s2 ->
  sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
  slice_is_included_aligned s2 (slice_join s1 s2) = true.
Proof.
  intros s1 s2 Hw1 Hw2 Hlo Hhi.
  destruct Hw1 as (Hlh1 & Hm1 & Hr1 & Hwv1 & Hiso1).
  destruct Hw2 as (Hlh2 & Hm2 & Hr2 & Hwv2 & Hiso2).
  assert (Hws2 : wf_slice s2) by (split; [exact Hlh2 | split; [exact Hm2 | split; [exact Hr2 | split; [exact Hwv2 | exact Hiso2]]]]).
  unfold slice_join.
  destruct (vou_is_bottom (sl_val s1)) eqn:Hb1.
  - apply slice_is_included_aligned_refl; exact Hws2.
  - destruct (vou_is_bottom (sl_val s2)) eqn:Hb2.
    + unfold slice_is_included_aligned. rewrite Hb2. reflexivity.
    + destruct (vou_is_isotropic (sl_val s1) && vou_is_isotropic (sl_val s2)) eqn:Eii.
      * apply andb_true_iff in Eii; destruct Eii as [Hi1 Hi2].
        unfold slice_is_included_aligned; simpl.
        rewrite Hb2, vou_join_isotropic by assumption.
        apply vou_join_incl_r; assumption.
      * assert (Hmk_incl : forall r m, 0 < m ->
          (vou_is_isotropic (sl_val s2) = true \/ (sl_modu s2 = m /\ (sl_lo s1 + r) mod m = abs_rem s2)) ->
          slice_is_included_aligned s2 (mk_norm_slice (sl_lo s1) (sl_hi s1) r m (vou_join (sl_val s1) (sl_val s2))) = true).
        { intros r m Hm Hal.
          unfold mk_norm_slice, slice_is_included_aligned.
          rewrite Hb2.
          destruct (vou_is_isotropic (vou_join (sl_val s1) (sl_val s2))) eqn:Ej; simpl.
          - rewrite Ej. apply vou_join_incl_r; assumption.
          - replace (m <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hm).
            simpl. rewrite Ej.
            destruct Hal as [Hi2 | [Hmeq Hareq]].
            + rewrite Hi2. apply vou_join_incl_r; assumption.
            + destruct (vou_is_isotropic (sl_val s2)); [apply vou_join_incl_r; assumption |].
              rewrite Hmeq, Z.eqb_refl.
              replace (abs_rem (mk_slice (sl_lo s1) (sl_hi s1) (r mod m) m (vou_join (sl_val s1) (sl_val s2))))
                 with (abs_rem s2).
              * rewrite Z.eqb_refl; simpl. apply vou_join_incl_r; assumption.
              * symmetry. unfold abs_rem at 1; simpl.
                rewrite Z.add_mod by lia. rewrite Z.mod_mod by lia. rewrite <- Z.add_mod by lia.
                exact Hareq. }
        destruct ((sl_modu s1 =? sl_modu s2) && (abs_rem s1 =? abs_rem s2)) eqn:Hal.
        -- apply andb_true_iff in Hal; destruct Hal as [Hm Har].
           apply Z.eqb_eq in Hm; apply Z.eqb_eq in Har.
           apply Hmk_incl; [exact Hm1 | right; split; [symmetry; exact Hm | exact Har]].
        -- destruct (vou_is_isotropic (sl_val s1)) eqn:Hi1.
           ++ apply Hmk_incl; [exact Hm2 | right; split; [reflexivity | rewrite Hlo; reflexivity]].
           ++ destruct (vou_is_isotropic (sl_val s2)) eqn:Hi2.
              ** apply Hmk_incl; [exact Hm1 | left; reflexivity].
              ** unfold slice_is_included_aligned; simpl.
                 rewrite Hb2, vou_join_isotropic by (apply vou_topify_isotropic).
                 unfold vou_is_included. rewrite Hb2.
                 assert (Ht2 : vou_is_bottom (vou_topify (sl_val s2)) = false).
                 { destruct (sl_val s2) as [f [| | lo hi r m |]]; simpl in *; try discriminate; exact Hb2. }
                 unfold vou_join.
                 destruct (vou_is_bottom (vou_topify (sl_val s1))) eqn:Ht1;
                   [| rewrite Ht2];
                   destruct (sl_val s1) as [f1 [| | lo1 hi1 r1 m1 |]]; simpl in *; try discriminate;
                   destruct (sl_val s2) as [f2 [| | lo2 hi2 r2 m2 |]]; simpl in *; try discriminate;
                   destruct (v_init f1), (v_esc f1), (v_init f2), (v_esc f2); reflexivity.
Qed.

Theorem om_join_wf : forall m1 m2,
  wf_offsetmap m1 -> wf_offsetmap m2 -> om_size m1 = om_size m2 ->
  wf_offsetmap (om_join m1 m2).
Proof.
  intros m1 m2 Hw1 Hw2 Hsz.
  assert (Hne : m1 = [] <-> m2 = []).
  { rewrite !wf_offsetmap_empty_iff_size_0 by assumption. lia. }
  unfold om_size in Hsz.
  exact (proj1 (sweep2_map_wf_gen slice_join (length m1 + length m2) 0 m1 m2
                  slice_join_wf (Nat.le_refl _) (wf_slices_from_raw 0 m1 Hw1)
                  (wf_slices_from_raw 0 m2 Hw2) Hne (ltac:(lia)))).
Qed.

Theorem om_join_size : forall m1 m2,
  wf_offsetmap m1 -> wf_offsetmap m2 -> om_size m1 = om_size m2 ->
  om_size (om_join m1 m2) = om_size m1.
Proof.
  intros m1 m2 Hw1 Hw2 Hsz.
  assert (Hne : m1 = [] <-> m2 = []).
  { rewrite !wf_offsetmap_empty_iff_size_0 by assumption. lia. }
  unfold om_size in *.
  pose proof (proj2 (proj2 (sweep2_map_wf_gen slice_join (length m1 + length m2) 0 m1 m2
                              slice_join_wf (Nat.le_refl _) (wf_slices_from_raw 0 m1 Hw1)
                              (wf_slices_from_raw 0 m2 Hw2) Hne (ltac:(lia))))) as Hhi.
  unfold om_join. lia.
Qed.

Theorem om_join_sound_l : forall le m1 m2 M,
  wf_offsetmap m1 -> wf_offsetmap m2 -> om_size m1 = om_size m2 ->
  gamma_offsetmap le m1 M ->
  gamma_offsetmap le (om_join m1 m2) M.
Proof.
  intros le m1 m2 M Hw1 Hw2 Hsz Hg1.
  assert (Hne : m1 = [] <-> m2 = []).
  { rewrite !wf_offsetmap_empty_iff_size_0 by assumption. lia. }
  unfold om_size in Hsz.
  apply (sweep2_map_sound_l_gen slice_join le M (length m1 + length m2) 0 m1 m2
           slice_join_wf); try (apply wf_slices_from_raw; assumption); try lia; try assumption.
  intros s1 s2 Hws1 Hws2 Hlo Hhi Hgs1.
  destruct (slice_join_wf s1 s2 Hws1 Hws2 Hlo Hhi) as (Hwj & Hloj & Hhij).
  apply (slice_is_included_aligned_sound le s1 (slice_join s1 s2) M Hws1 Hwj);
    [symmetry; exact Hloj | symmetry; exact Hhij | apply slice_join_incl_l; assumption | exact Hgs1].
Qed.

Theorem om_join_sound_r : forall le m1 m2 M,
  wf_offsetmap m1 -> wf_offsetmap m2 -> om_size m1 = om_size m2 ->
  gamma_offsetmap le m2 M ->
  gamma_offsetmap le (om_join m1 m2) M.
Proof.
  intros le m1 m2 M Hw1 Hw2 Hsz Hg2.
  assert (Hne : m2 = [] <-> m1 = []).
  { rewrite !wf_offsetmap_empty_iff_size_0 by assumption. lia. }
  unfold om_size in Hsz.
  set (slice_join_flip := fun s2 s1 => slice_join s1 s2).
  replace (om_join m1 m2) with (sweep2_map slice_join_flip m2 m1)
    by (unfold om_join; apply (sweep2_map_comm slice_join_flip slice_join (fun _ _ => eq_refl) (length m2 + length m1) m2 m1 (Nat.le_refl _))).
  apply (sweep2_map_sound_l_gen slice_join_flip le M (length m2 + length m1) 0 m2 m1);
    try (apply wf_slices_from_raw; assumption); try lia; try assumption.
  - intros s2 s1 Hws2 Hws1 Hlo Hhi.
    unfold slice_join_flip.
    destruct (slice_join_wf s1 s2 Hws1 Hws2 (eq_sym Hlo) (eq_sym Hhi)) as (Hwj & Hloj & Hhij).
    split; [exact Hwj | lia].
  - intros s2 s1 Hws2 Hws1 Hlo Hhi Hgs2.
    unfold slice_join_flip.
    destruct (slice_join_wf s1 s2 Hws1 Hws2 (eq_sym Hlo) (eq_sym Hhi)) as (Hwj & Hloj & Hhij).
    apply (slice_is_included_aligned_sound le s2 (slice_join s1 s2) M Hws2 Hwj);
      [lia | lia | apply slice_join_incl_r; try assumption; lia | exact Hgs2].
Qed.

(** ========================================================================= *)
(** 3. Widen: om_widen (FIXED via vou_widen so om_join <= om_widen!)          *)
(** ========================================================================= *)

Definition slice_widen (s1 s2 : slice) : slice :=
  if vou_is_bottom (sl_val s1) then s2
  else if vou_is_bottom (sl_val s2) then s1
  else if vou_is_isotropic (sl_val s1) && vou_is_isotropic (sl_val s2) then
    mk_slice (sl_lo s1) (sl_hi s1) 0 1 (vou_widen (sl_val s1) (sl_val s2))
  else if Z.eqb (sl_modu s1) (sl_modu s2) && Z.eqb (abs_rem s1) (abs_rem s2) then
    mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s1) (sl_modu s1) (vou_widen (sl_val s1) (sl_val s2))
  else if vou_is_isotropic (sl_val s1) then
    mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s2) (sl_modu s2) (vou_widen (sl_val s1) (sl_val s2))
  else if vou_is_isotropic (sl_val s2) then
    mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s1) (sl_modu s1) (vou_widen (sl_val s1) (sl_val s2))
  else
    mk_slice (sl_lo s1) (sl_hi s1) 0 1 (vou_widen (vou_topify (sl_val s1)) (vou_topify (sl_val s2))).

Definition om_widen (m1 m2 : offsetmap) : offsetmap :=
  sweep2_map slice_widen m1 m2.

Lemma vou_widen_isotropic : forall v1 v2,
  vou_is_isotropic v1 = true -> vou_is_isotropic v2 = true ->
  vou_is_isotropic (vou_widen v1 v2) = true.
Proof.
  intros [f1 s1] [f2 s2] H1 H2.
  unfold vou_widen.
  destruct (vou_is_bottom (mk_vou f1 s1)); [exact H2 |].
  destruct (vou_is_bottom (mk_vou f2 s2)); [exact H1 |].
  destruct s1, s2; simpl in *; try discriminate; reflexivity.
Qed.

Lemma slice_widen_wf : forall s1 s2,
  wf_slice s1 -> wf_slice s2 ->
  sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
  wf_slice (slice_widen s1 s2) /\
  sl_lo (slice_widen s1 s2) = sl_lo s1 /\
  sl_hi (slice_widen s1 s2) = sl_hi s1.
Proof.
  intros s1 s2 Hw1 Hw2 Hlo Hhi.
  destruct Hw1 as (Hlh1 & Hm1 & Hr1 & Hwv1 & Hiso1).
  destruct Hw2 as (Hlh2 & Hm2 & Hr2 & Hwv2 & Hiso2).
  assert (Hws1 : wf_slice s1) by (split; [exact Hlh1 | split; [exact Hm1 | split; [exact Hr1 | split; [exact Hwv1 | exact Hiso1]]]]).
  assert (Hws2 : wf_slice s2) by (split; [exact Hlh2 | split; [exact Hm2 | split; [exact Hr2 | split; [exact Hwv2 | exact Hiso2]]]]).
  unfold slice_widen.
  destruct (vou_is_bottom (sl_val s1)); [split; [exact Hws2 | lia] |].
  destruct (vou_is_bottom (sl_val s2)); [split; [exact Hws1 | lia] |].
  destruct (vou_is_isotropic (sl_val s1) && vou_is_isotropic (sl_val s2)) eqn:Eii.
  - split; [| simpl; lia].
    unfold wf_slice; simpl.
    split; [exact Hlh1 | split; [lia | split; [lia | split; [apply vou_widen_wf; assumption | intros _; split; reflexivity]]]].
  - destruct ((sl_modu s1 =? sl_modu s2) && (abs_rem s1 =? abs_rem s2)).
    + split; [apply mk_norm_slice_wf; [exact Hlh1 | apply vou_widen_wf; assumption] |].
      rewrite mk_norm_slice_lo, mk_norm_slice_hi; split; reflexivity.
    + destruct (vou_is_isotropic (sl_val s1)).
      * split; [apply mk_norm_slice_wf; [exact Hlh1 | apply vou_widen_wf; assumption] |].
        rewrite mk_norm_slice_lo, mk_norm_slice_hi; split; reflexivity.
      * destruct (vou_is_isotropic (sl_val s2)).
        -- split; [apply mk_norm_slice_wf; [exact Hlh1 | apply vou_widen_wf; assumption] |].
           rewrite mk_norm_slice_lo, mk_norm_slice_hi; split; reflexivity.
        -- split; [| simpl; lia].
           unfold wf_slice; simpl.
           split; [exact Hlh1 | split; [lia | split; [lia | split; [apply vou_widen_wf; apply vou_topify_wf; assumption | intros _; split; reflexivity]]]].
Qed.

Lemma slice_join_incl_widen : forall s1 s2,
  wf_slice s1 -> wf_slice s2 ->
  sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
  slice_is_included_aligned (slice_join s1 s2) (slice_widen s1 s2) = true.
Proof.
  intros s1 s2 Hw1 Hw2 Hlo Hhi.
  destruct Hw1 as (Hlh1 & Hm1 & Hr1 & Hwv1 & Hiso1).
  destruct Hw2 as (Hlh2 & Hm2 & Hr2 & Hwv2 & Hiso2).
  assert (Hws1 : wf_slice s1) by (split; [exact Hlh1 | split; [exact Hm1 | split; [exact Hr1 | split; [exact Hwv1 | exact Hiso1]]]]).
  assert (Hws2 : wf_slice s2) by (split; [exact Hlh2 | split; [exact Hm2 | split; [exact Hr2 | split; [exact Hwv2 | exact Hiso2]]]]).
  assert (Hmk_jw : forall r m, 0 < m ->
    slice_is_included_aligned
      (mk_norm_slice (sl_lo s1) (sl_hi s1) r m (vou_join (sl_val s1) (sl_val s2)))
      (mk_norm_slice (sl_lo s1) (sl_hi s1) r m (vou_widen (sl_val s1) (sl_val s2))) = true).
  { intros r m Hm.
    unfold mk_norm_slice, slice_is_included_aligned.
    destruct (vou_is_isotropic (vou_join (sl_val s1) (sl_val s2))) eqn:Ej;
    destruct (vou_is_isotropic (vou_widen (sl_val s1) (sl_val s2))) eqn:Ew;
      try (replace (m <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hm));
      simpl;
      destruct (vou_is_bottom (vou_join (sl_val s1) (sl_val s2))); try reflexivity;
      rewrite ?Ej, ?Ew, ?Z.eqb_refl; simpl;
      apply vou_join_incl_widen; assumption. }
  unfold slice_join, slice_widen.
  destruct (vou_is_bottom (sl_val s1)); [apply slice_is_included_aligned_refl; exact Hws2 |].
  destruct (vou_is_bottom (sl_val s2)); [apply slice_is_included_aligned_refl; exact Hws1 |].
  destruct (vou_is_isotropic (sl_val s1) && vou_is_isotropic (sl_val s2)) eqn:Eii.
  - apply andb_true_iff in Eii; destruct Eii as [Hi1 Hi2].
    unfold slice_is_included_aligned; simpl.
    destruct (vou_is_bottom (vou_join (sl_val s1) (sl_val s2))); [reflexivity |].
    rewrite vou_widen_isotropic by assumption.
    apply vou_join_incl_widen; assumption.
  - destruct ((sl_modu s1 =? sl_modu s2) && (abs_rem s1 =? abs_rem s2)); [apply Hmk_jw; exact Hm1 |].
    destruct (vou_is_isotropic (sl_val s1)); [apply Hmk_jw; exact Hm2 |].
    destruct (vou_is_isotropic (sl_val s2)); [apply Hmk_jw; exact Hm1 |].
    unfold slice_is_included_aligned; simpl.
    destruct (vou_is_bottom (vou_join (vou_topify (sl_val s1)) (vou_topify (sl_val s2)))); [reflexivity |].
    rewrite vou_widen_isotropic by (apply vou_topify_isotropic).
    apply vou_join_incl_widen; apply vou_topify_wf; assumption.
Qed.

Theorem om_widen_wf : forall m1 m2,
  wf_offsetmap m1 -> wf_offsetmap m2 -> om_size m1 = om_size m2 ->
  wf_offsetmap (om_widen m1 m2).
Proof.
  intros m1 m2 Hw1 Hw2 Hsz.
  assert (Hne : m1 = [] <-> m2 = []).
  { rewrite !wf_offsetmap_empty_iff_size_0 by assumption. lia. }
  unfold om_size in Hsz.
  exact (proj1 (sweep2_map_wf_gen slice_widen (length m1 + length m2) 0 m1 m2
                  slice_widen_wf (Nat.le_refl _) (wf_slices_from_raw 0 m1 Hw1)
                  (wf_slices_from_raw 0 m2 Hw2) Hne (ltac:(lia)))).
Qed.

Theorem om_widen_size : forall m1 m2,
  wf_offsetmap m1 -> wf_offsetmap m2 -> om_size m1 = om_size m2 ->
  om_size (om_widen m1 m2) = om_size m1.
Proof.
  intros m1 m2 Hw1 Hw2 Hsz.
  assert (Hne : m1 = [] <-> m2 = []).
  { rewrite !wf_offsetmap_empty_iff_size_0 by assumption. lia. }
  unfold om_size in *.
  pose proof (proj2 (proj2 (sweep2_map_wf_gen slice_widen (length m1 + length m2) 0 m1 m2
                              slice_widen_wf (Nat.le_refl _) (wf_slices_from_raw 0 m1 Hw1)
                              (wf_slices_from_raw 0 m2 Hw2) Hne (ltac:(lia))))) as Hhi.
  unfold om_widen. lia.
Qed.

Theorem om_join_incl_widen : forall m1 m2,
  wf_offsetmap m1 -> wf_offsetmap m2 -> om_size m1 = om_size m2 ->
  om_is_included (om_join m1 m2) (om_widen m1 m2) = true.
Proof.
  intros m1 m2 Hw1 Hw2 Hsz.
  assert (Hne : m1 = [] <-> m2 = []).
  { rewrite !wf_offsetmap_empty_iff_size_0 by assumption. lia. }
  unfold om_size in Hsz.
  apply (sweep2_map_incl_gen slice_join slice_widen slice_join_wf slice_widen_wf slice_join_incl_widen
           (length m1 + length m2) 0 m1 m2 (Nat.le_refl _)
           (wf_slices_from_raw 0 m1 Hw1) (wf_slices_from_raw 0 m2 Hw2) Hne (ltac:(lia))).
Qed.

Theorem om_widen_sound_l : forall le m1 m2 M,
  wf_offsetmap m1 -> wf_offsetmap m2 -> om_size m1 = om_size m2 ->
  gamma_offsetmap le m1 M ->
  gamma_offsetmap le (om_widen m1 m2) M.
Proof.
  intros le m1 m2 M Hw1 Hw2 Hsz Hg1.
  apply om_is_included_sound with (om_join m1 m2);
    [apply om_join_wf; assumption | apply om_widen_wf; assumption
    | apply om_join_incl_widen; assumption | apply om_join_sound_l; assumption].
Qed.

Theorem om_widen_sound_r : forall le m1 m2 M,
  wf_offsetmap m1 -> wf_offsetmap m2 -> om_size m1 = om_size m2 ->
  gamma_offsetmap le m2 M ->
  gamma_offsetmap le (om_widen m1 m2) M.
Proof.
  intros le m1 m2 M Hw1 Hw2 Hsz Hg2.
  apply om_is_included_sound with (om_join m1 m2);
    [apply om_join_wf; assumption | apply om_widen_wf; assumption
    | apply om_join_incl_widen; assumption | apply om_join_sound_r; assumption].
Qed.

(** ========================================================================= *)
(** 4. Narrow and Narrow_reinterpret: om_narrow, om_narrow_reinterpret        *)
(** ========================================================================= *)

Definition vou_narrow_flags (v1 v2 : v_or_uninit) : v_or_uninit :=
  mk_vou (mk_v_flags (v_init (vou_flags v1) || v_init (vou_flags v2))
                     (v_esc (vou_flags v1) && v_esc (vou_flags v2)))
         (vou_val v1).

Lemma vou_narrow_flags_wf : forall v1 v2,
  wf_vou v1 -> wf_vou (vou_narrow_flags v1 v2).
Proof. intros v1 v2 H. exact H. Qed.

Lemma gamma_slice_narrow_flags : forall le s1 s2 M,
  wf_slice s1 -> wf_slice s2 ->
  sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
  gamma_slice le s1 M -> gamma_slice le s2 M ->
  gamma_slice le (mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s1) (sl_modu s1)
                    (vou_narrow_flags (sl_val s1) (sl_val s2))) M.
Proof.
  intros le s1 s2 M Hw1 Hw2 Hlo Hhi Hg1 Hg2.
  destruct Hw1 as (Hlh1 & Hm1 & Hr1 & Hwv1 & Hiso1).
  assert (Hws1 : wf_slice s1) by (split; [exact Hlh1 | split; [exact Hm1 | split; [exact Hr1 | split; [exact Hwv1 | exact Hiso1]]]]).
  unfold mk_norm_slice, vou_narrow_flags.
  destruct (sl_val s1) as [f1 sv1] eqn:Ev1; simpl vou_flags; simpl vou_val.
  destruct (vou_is_isotropic (mk_vou (mk_v_flags (v_init f1 || v_init (vou_flags (sl_val s2)))
                                                 (v_esc f1 && v_esc (vou_flags (sl_val s2)))) sv1)) eqn:Hiso.
  - apply gamma_slice_isotropic_iff.
    + unfold wf_slice; simpl.
      split; [exact Hlh1 | split; [lia | split; [lia | split; [exact Hwv1 | intros _; split; reflexivity]]]].
    + exact Hiso.
    + simpl. intros p Hp.
      pose proof (gamma_slice_implies_bit le s1 M p Hws1 Hg1 Hp) as Hb1.
      pose proof (gamma_slice_implies_bit le s2 M p Hw2 Hg2 (ltac:(lia))) as Hb2.
      rewrite Ev1 in Hb1.
      destruct (M p); simpl in *;
        [exact Hb1 | rewrite Hb1, Hb2; reflexivity | rewrite Hb1, Hb2; reflexivity].
  - replace (sl_modu s1 <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hm1).
    rewrite Z.mod_small by exact Hr1.
    destruct sv1 as [| | lo1 hi1 r1 m1 |]; try discriminate.
    intros w0 Hwmod Hwle Hwlt. unfold abs_rem in Hwmod; simpl in *.
    destruct (Hg1 w0 Hwmod Hwle Hwlt) as [cw [Hcw Hp]].
    rewrite Ev1 in Hcw; simpl in Hcw.
    destruct Hcw as [n [Hn Hbits]].
    set (cw' := fun k => if (sl_lo s1 <=? w0 + k) && (w0 + k <=? sl_hi s1)
                         then M (w0 + k)
                         else CB_bit (Z.testbit n (bit_pos le (sl_modu s1) k))).
    exists cw'. split.
    + simpl. exists n. split; [exact Hn |].
      intros k Hk. unfold cw'.
      destruct ((sl_lo s1 <=? w0 + k) && (w0 + k <=? sl_hi s1)) eqn:Hin; [| reflexivity].
      apply andb_true_iff in Hin; destruct Hin as [H1 H2].
      apply Z.leb_le in H1; apply Z.leb_le in H2.
      assert (Heqk : M (w0 + k) = cw k).
      { replace k with ((w0 + k) - w0) at 2 by lia. apply Hp; lia. }
      pose proof (Hbits k Hk) as Hbk.
      pose proof (gamma_slice_implies_bit le s2 M (w0 + k) Hw2 Hg2 (ltac:(lia))) as Hb2.
      rewrite Heqk. destruct (cw k) eqn:Ecw; simpl in *.
      * exact Hbk.
      * rewrite Hbk. rewrite Heqk in Hb2. simpl in Hb2. rewrite Hb2. reflexivity.
      * rewrite Hbk. rewrite Heqk in Hb2. simpl in Hb2. rewrite Hb2. reflexivity.
    + intros p Hpr. unfold cw'.
      replace (w0 + (p - w0)) with p by lia.
      replace ((sl_lo s1 <=? p) && (p <=? sl_hi s1)) with true; [reflexivity |].
      symmetry. apply andb_true_iff; split; apply Z.leb_le; lia.
Qed.

Definition slice_narrow (s1 s2 : slice) : or_bottom slice :=
  if vou_is_isotropic (sl_val s1) && vou_is_isotropic (sl_val s2) then
    let v := vou_narrow (sl_val s1) (sl_val s2) in
    if vou_is_bottom v then Bottom else Value (mk_slice (sl_lo s1) (sl_hi s1) 0 1 v)
  else if Z.eqb (sl_modu s1) (sl_modu s2) && Z.eqb (abs_rem s1) (abs_rem s2) then
    let v := vou_narrow (sl_val s1) (sl_val s2) in
    if vou_is_bottom v then Bottom
    else Value (mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s1) (sl_modu s1) v)
  else if vou_is_isotropic (sl_val s1) then
    let v := vou_narrow (sl_val s1) (sl_val s2) in
    if vou_is_bottom v then Bottom
    else Value (mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s2) (sl_modu s2) v)
  else if vou_is_isotropic (sl_val s2) then
    let v := vou_narrow (sl_val s1) (sl_val s2) in
    if vou_is_bottom v then Bottom
    else Value (mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s1) (sl_modu s1) v)
  else
    let v_iso := vou_narrow (vou_topify (sl_val s1)) (vou_topify (sl_val s2)) in
    if vou_is_bottom v_iso then Bottom
    else Value (mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s1) (sl_modu s1)
                  (vou_narrow_flags (sl_val s1) (sl_val s2))).

Definition om_narrow (m1 m2 : offsetmap) : or_bottom offsetmap :=
  sweep2_ob slice_narrow m1 m2.

(** Sound bit-level narrow_reinterpret over arbitrary periods and alignments! *)

Definition slice_full_windows (s : slice) : bool :=
  Z.eqb (sl_rem s) 0 && Z.eqb ((sl_hi s - sl_lo s + 1) mod sl_modu s) 0.

Definition slice_narrow_reinterpret (le : bool) (s1 s2 : slice) : or_bottom slice :=
  let v_iso := vou_narrow (vou_topify (sl_val s1)) (vou_topify (sl_val s2)) in
  if vou_is_bottom v_iso then Bottom
  else if vou_is_isotropic (sl_val s1) && vou_is_isotropic (sl_val s2) then
    let v := vou_narrow (sl_val s1) (sl_val s2) in
    if vou_is_bottom v then Bottom else Value (mk_slice (sl_lo s1) (sl_hi s1) 0 1 v)
  else if Z.eqb (sl_modu s1) (sl_modu s2) && Z.eqb (abs_rem s1) (abs_rem s2) &&
          slice_full_windows s1 then
    let v := vou_narrow_reinterpret le (sl_modu s1) (sl_val s1) (sl_val s2) in
    if vou_is_bottom v then Bottom
    else Value (mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s1) (sl_modu s1) v)
  else if vou_is_isotropic (sl_val s1) && slice_full_windows s2 then
    let v := vou_narrow_reinterpret le (sl_modu s2) (sl_val s1) (sl_val s2) in
    if vou_is_bottom v then Bottom
    else Value (mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s2) (sl_modu s2) v)
  else if vou_is_isotropic (sl_val s2) && slice_full_windows s1 then
    let v := vou_narrow_reinterpret le (sl_modu s1) (sl_val s1) (sl_val s2) in
    if vou_is_bottom v then Bottom
    else Value (mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s1) (sl_modu s1) v)
  else if vou_is_isotropic (sl_val s1) then
    let v1_n := vou_narrow (sl_val s1) (vou_topify (sl_val s2)) in
    if vou_is_bottom v1_n then Bottom
    else match vou_val v1_n with
         | VBot | VZero => Value (mk_slice (sl_lo s1) (sl_hi s1) 0 1 v1_n)
         | _ => Value (mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s2) (sl_modu s2)
                         (vou_narrow_flags (sl_val s2) (sl_val s1)))
         end
  else if vou_is_isotropic (sl_val s2) then
    let v2_n := vou_narrow (vou_topify (sl_val s1)) (sl_val s2) in
    if vou_is_bottom v2_n then Bottom
    else match vou_val v2_n with
         | VBot | VZero => Value (mk_slice (sl_lo s1) (sl_hi s1) 0 1 v2_n)
         | _ => Value (mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s1) (sl_modu s1)
                         (vou_narrow_flags (sl_val s1) (sl_val s2)))
         end
  else
    (* Different periods/alignments or partial windows: check single-window extraction if possible,
       otherwise preserve s1 with narrowed flags! *)
    let w1 := round_down_mod (sl_lo s1) (abs_rem s1) (sl_modu s1) in
    let w2 := round_down_mod (sl_lo s2) (abs_rem s2) (sl_modu s2) in
    if (sl_hi s1 <? w1 + sl_modu s1) && (sl_hi s2 <? w2 + sl_modu s2) then
      let len := sl_hi s1 - sl_lo s1 + 1 in
      let e1 := vou_extract_bits le (sl_lo s1 - w1) (sl_hi s1 - w1) (sl_modu s1) (sl_val s1) in
      let e2 := vou_extract_bits le (sl_lo s2 - w2) (sl_hi s2 - w2) (sl_modu s2) (sl_val s2) in
      let v := vou_narrow_reinterpret le len e1 e2 in
      if vou_is_bottom v then Bottom
      else Value (mk_norm_slice (sl_lo s1) (sl_hi s1) 0 len v)
    else
      Value (mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s1) (sl_modu s1)
               (vou_narrow_flags (sl_val s1) (sl_val s2))).

Definition om_narrow_reinterpret (le : bool) (m1 m2 : offsetmap) : or_bottom offsetmap :=
  sweep2_ob (slice_narrow_reinterpret le) m1 m2.

(** Generic sweep2_ob well-formedness and soundness. *)

Lemma sweep2_ob_wf_gen : forall (f : slice -> slice -> or_bottom slice) n start m1 m2 m',
  (forall s1 s2 s', wf_slice s1 -> wf_slice s2 ->
     sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
     f s1 s2 = Value s' ->
     wf_slice s' /\ sl_lo s' = sl_lo s1 /\ sl_hi s' = sl_hi s1) ->
  (length m1 + length m2 <= n)%nat ->
  raw_wf_from start m1 -> raw_wf_from start m2 ->
  sweep2_ob f m1 m2 = Value m' ->
  wf_slices_from start m' /\ (m' = [] <-> m1 = []) /\ om_last_hi m' = om_last_hi m1.
Proof.
  intros f n.
  induction n as [| n IH]; intros start m1 m2 m' Hf Hlen Hw1 Hw2 Heq.
  - destruct m1, m2; simpl in *; try lia.
    inversion Heq; subst. repeat split; try exact I; tauto.
  - destruct m1 as [| s1 tl1]; destruct m2 as [| s2 tl2]; simpl in Heq; try discriminate.
    + inversion Heq; subst. repeat split; try exact I; tauto.
    + destruct Hw1 as (Hws1 & Hlo1 & Hrt1).
      destruct Hw2 as (Hws2 & Hlo2 & Hrt2).
      change (sweep2_ob f (s1 :: tl1) (s2 :: tl2) = Value m') in Heq.
      rewrite sweep2_ob_cons in Heq.
      destruct (sl_hi s1 <? sl_hi s2) eqn:Hlt12.
      * apply Z.ltb_lt in Hlt12.
        set (s2h := slice_restrict s2 (sl_lo s2) (sl_hi s1)) in *.
        set (s2t := slice_restrict s2 (sl_hi s1 + 1) (sl_hi s2)) in *.
        assert (Hws2h : wf_slice s2h) by (apply slice_restrict_wf; [exact Hws2 | destruct Hws1; lia]).
        assert (Hws2t : wf_slice s2t) by (apply slice_restrict_wf; [exact Hws2 | lia]).
        destruct (f s1 s2h) as [| s'] eqn:Efs; [discriminate |].
        destruct (sweep2_ob f tl1 (s2t :: tl2)) as [| tl'] eqn:Erec; [discriminate |].
        inversion Heq; subst m'.
        destruct (Hf s1 s2h s' Hws1 Hws2h (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity)) Efs)
          as (Hws' & Hlos' & Hhis').
        assert (Hrw2t : raw_wf_from (sl_hi s1 + 1) (s2t :: tl2))
          by (split; [exact Hws2t | split; [unfold_sr; apply slice_restrict_lo | unfold_sr; rewrite slice_restrict_hi; exact Hrt2]]).
        destruct (IH (sl_hi s1 + 1) tl1 (s2t :: tl2) tl' Hf (ltac:(simpl in *; lia)) Hrt1 Hrw2t Erec)
          as (Hwtl' & Hnetl' & Hsz').
        split; [rewrite <- Hlo1, <- Hlos'; apply cons_coalesce_wf; [exact Hws' | rewrite Hhis'; exact Hwtl'] |].
        split.
        -- split; [| discriminate].
           intro Hc. unfold cons_coalesce in Hc.
           destruct tl'; [discriminate |].
           destruct ((sl_hi s' + 1 =? sl_lo s) && slices_can_coalesce s' s); discriminate.
        -- rewrite cons_coalesce_last_hi by (rewrite Hhis'; exact Hwtl').
           destruct tl' as [| a b].
           ++ assert (tl1 = []) by (apply Hnetl'; reflexivity). subst tl1. simpl in Erec; discriminate.
           ++ rewrite Hsz'.
              destruct tl1 as [| ? ?]; [exfalso; assert (a :: b = []) by (apply Hnetl'; reflexivity); discriminate | reflexivity].
      * destruct (sl_hi s2 <? sl_hi s1) eqn:Hlt21.
        -- apply Z.ltb_lt in Hlt21.
           set (s1h := slice_restrict s1 (sl_lo s1) (sl_hi s2)) in *.
           set (s1t := slice_restrict s1 (sl_hi s2 + 1) (sl_hi s1)) in *.
           assert (Hws1h : wf_slice s1h) by (apply slice_restrict_wf; [exact Hws1 | destruct Hws2; lia]).
           assert (Hws1t : wf_slice s1t) by (apply slice_restrict_wf; [exact Hws1 | lia]).
           destruct (f s1h s2) as [| s'] eqn:Efs; [discriminate |].
           destruct (sweep2_ob f (s1t :: tl1) tl2) as [| tl'] eqn:Erec; [discriminate |].
           inversion Heq; subst m'.
           destruct (Hf s1h s2 s' Hws1h Hws2 (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity)) Efs)
             as (Hws' & Hlos' & Hhis').
           assert (Hrw1t : raw_wf_from (sl_hi s2 + 1) (s1t :: tl1))
             by (split; [exact Hws1t | split; [unfold_sr; apply slice_restrict_lo | unfold_sr; rewrite slice_restrict_hi; exact Hrt1]]).
           destruct (IH (sl_hi s2 + 1) (s1t :: tl1) tl2 tl' Hf (ltac:(simpl in *; lia)) Hrw1t Hrt2 Erec)
             as (Hwtl' & Hnetl' & Hsz').
           split; [rewrite <- Hlo1, <- (slice_restrict_lo s1 (sl_lo s1) (sl_hi s2)); fold s1h; rewrite <- Hlos';
                   apply cons_coalesce_wf; [exact Hws' | rewrite Hhis'; unfold_sr; rewrite slice_restrict_hi; exact Hwtl'] |].
           split.
           ++ split; [| discriminate].
              intro Hc. unfold cons_coalesce in Hc.
              destruct tl'; [discriminate |].
              destruct ((sl_hi s' + 1 =? sl_lo s) && slices_can_coalesce s' s); discriminate.
           ++ rewrite cons_coalesce_last_hi by (rewrite Hhis'; unfold_sr; rewrite slice_restrict_hi; exact Hwtl').
              destruct tl' as [| a b].
              ** exfalso. assert (s1t :: tl1 = []) by (apply Hnetl'; reflexivity). discriminate.
              ** rewrite Hsz'. destruct tl1 as [| ? ?]; [simpl; unfold_sr; rewrite slice_restrict_hi; reflexivity | reflexivity].
        -- apply Z.ltb_ge in Hlt12; apply Z.ltb_ge in Hlt21.
           destruct (f s1 s2) as [| s'] eqn:Efs; [discriminate |].
           destruct (sweep2_ob f tl1 tl2) as [| tl'] eqn:Erec; [discriminate |].
           inversion Heq; subst m'.
           destruct (Hf s1 s2 s' Hws1 Hws2 (ltac:(lia)) (ltac:(lia)) Efs) as (Hws' & Hlos' & Hhis').
           assert (Hrt2' : raw_wf_from (sl_hi s1 + 1) tl2) by (replace (sl_hi s1 + 1) with (sl_hi s2 + 1) by lia; exact Hrt2).
           destruct (IH (sl_hi s1 + 1) tl1 tl2 tl' Hf (ltac:(simpl in *; lia)) Hrt1 Hrt2' Erec)
             as (Hwtl' & Hnetl' & Hsz').
           split; [rewrite <- Hlo1, <- Hlos'; apply cons_coalesce_wf; [exact Hws' | rewrite Hhis'; exact Hwtl'] |].
           split.
           ++ split; [| discriminate].
              intro Hc. unfold cons_coalesce in Hc.
              destruct tl'; [discriminate |].
              destruct ((sl_hi s' + 1 =? sl_lo s) && slices_can_coalesce s' s); discriminate.
           ++ rewrite cons_coalesce_last_hi by (rewrite Hhis'; exact Hwtl').
              destruct tl' as [| a b].
              ** assert (tl1 = []) by (apply Hnetl'; reflexivity). subst tl1. simpl. exact Hhis'.
              ** rewrite Hsz'.
                 destruct tl1 as [| ? ?]; [exfalso; assert (a :: b = []) by (apply Hnetl'; reflexivity); discriminate | reflexivity].
Qed.

Lemma sweep2_ob_sound_gen : forall (f : slice -> slice -> or_bottom slice) le M n start m1 m2,
  (forall s1 s2 s', wf_slice s1 -> wf_slice s2 ->
     sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
     f s1 s2 = Value s' ->
     wf_slice s' /\ sl_lo s' = sl_lo s1 /\ sl_hi s' = sl_hi s1) ->
  (forall s1 s2, wf_slice s1 -> wf_slice s2 ->
     sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
     gamma_slice le s1 M -> gamma_slice le s2 M ->
     exists s', f s1 s2 = Value s' /\ gamma_slice le s' M) ->
  (length m1 + length m2 <= n)%nat ->
  raw_wf_from start m1 -> raw_wf_from start m2 ->
  (m1 = [] <-> m2 = []) ->
  om_last_hi m1 = om_last_hi m2 ->
  gamma_offsetmap le m1 M -> gamma_offsetmap le m2 M ->
  exists m', sweep2_ob f m1 m2 = Value m' /\ gamma_offsetmap le m' M.
Proof.
  intros f le M n.
  induction n as [| n IH]; intros start m1 m2 Hfw Hfs Hlen Hw1 Hw2 Hne Hsz Hg1 Hg2.
  - destruct m1, m2; simpl in *; try lia. exists []; split; [reflexivity | constructor].
  - destruct m1 as [| s1 tl1]; destruct m2 as [| s2 tl2].
    + exists []; split; [reflexivity | constructor].
    + exfalso. assert (s2 :: tl2 = []) by (apply Hne; reflexivity). discriminate.
    + exfalso. assert (s1 :: tl1 = []) by (apply Hne; reflexivity). discriminate.
    + destruct Hw1 as (Hws1 & Hlo1 & Hrt1).
      destruct Hw2 as (Hws2 & Hlo2 & Hrt2).
      inversion Hg1 as [| ? ? Hgs1 Hgtl1]; subst.
      inversion Hg2 as [| ? ? Hgs2 Hgtl2]; subst.
      rewrite sweep2_ob_cons.
      destruct (sl_hi s1 <? sl_hi s2) eqn:Hlt12.
      * apply Z.ltb_lt in Hlt12.
        set (s2h := slice_restrict s2 (sl_lo s2) (sl_hi s1)).
        set (s2t := slice_restrict s2 (sl_hi s1 + 1) (sl_hi s2)).
        assert (Hws2h : wf_slice s2h) by (apply slice_restrict_wf; [exact Hws2 | destruct Hws1; lia]).
        assert (Hws2t : wf_slice s2t) by (apply slice_restrict_wf; [exact Hws2 | lia]).
        assert (Hgs2h : gamma_slice le s2h M) by (apply gamma_slice_restrict; [exact Hws2 | lia | destruct Hws1; lia | lia | exact Hgs2]).
        assert (Hgs2t : gamma_slice le s2t M) by (apply gamma_slice_restrict; [exact Hws2 | destruct Hws1; lia | lia | lia | exact Hgs2]).
        destruct (Hfs s1 s2h Hws1 Hws2h (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity)) Hgs1 Hgs2h)
          as [s' [Efs Hgs']].
        assert (Htl1_ne : tl1 <> []).
        { intro Hnil; subst tl1. simpl in Hsz.
          destruct tl2 as [| s2' tl2']; [simpl in Hsz; lia |].
          change (sl_hi s1 = om_last_hi (s2' :: tl2')) in Hsz.
          pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (s2' :: tl2') Hrt2 (ltac:(discriminate))). lia. }
        assert (Hsz_rec : om_last_hi tl1 = om_last_hi (s2t :: tl2)).
        { destruct tl1 as [| s l]; [congruence |].
          change (om_last_hi (s1 :: s :: l)) with (om_last_hi (s :: l)) in Hsz.
          destruct tl2 as [| ? ?]; [simpl in Hsz |- *; unfold_sr; rewrite slice_restrict_hi; exact Hsz | exact Hsz]. }
        assert (Hrw2t : raw_wf_from (sl_hi s1 + 1) (s2t :: tl2))
          by (split; [exact Hws2t | split; [unfold_sr; apply slice_restrict_lo | unfold_sr; rewrite slice_restrict_hi; exact Hrt2]]).
        destruct (IH (sl_hi s1 + 1) tl1 (s2t :: tl2) Hfw Hfs (ltac:(simpl in *; lia)) Hrt1 Hrw2t
                    (ltac:(split; intro H; [congruence | discriminate])) Hsz_rec Hgtl1 (Forall_cons s2t Hgs2t Hgtl2))
          as [tl' [Erec Hgtl']].
        rewrite Efs, Erec.
        destruct (Hfw s1 s2h s' Hws1 Hws2h (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity)) Efs)
          as (Hws' & _ & Hhis').
        destruct (sweep2_ob_wf_gen f (length tl1 + length (s2t :: tl2)) (sl_hi s1 + 1) tl1 (s2t :: tl2) tl'
                    Hfw (Nat.le_refl _) Hrt1 Hrw2t Erec) as (Hwtl' & _).
        exists (cons_coalesce s' tl'). split; [reflexivity |].
        apply cons_coalesce_gamma_iff; [exact Hws' | rewrite Hhis'; exact Hwtl' | split; assumption].
      * destruct (sl_hi s2 <? sl_hi s1) eqn:Hlt21.
        -- apply Z.ltb_lt in Hlt21.
           set (s1h := slice_restrict s1 (sl_lo s1) (sl_hi s2)).
           set (s1t := slice_restrict s1 (sl_hi s2 + 1) (sl_hi s1)).
           assert (Hws1h : wf_slice s1h) by (apply slice_restrict_wf; [exact Hws1 | destruct Hws2; lia]).
           assert (Hws1t : wf_slice s1t) by (apply slice_restrict_wf; [exact Hws1 | lia]).
           assert (Hgs1h : gamma_slice le s1h M) by (apply gamma_slice_restrict; [exact Hws1 | lia | destruct Hws2; lia | lia | exact Hgs1]).
           assert (Hgs1t : gamma_slice le s1t M) by (apply gamma_slice_restrict; [exact Hws1 | destruct Hws2; lia | lia | lia | exact Hgs1]).
           destruct (Hfs s1h s2 Hws1h Hws2 (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity)) Hgs1h Hgs2)
             as [s' [Efs Hgs']].
           assert (Htl2_ne : tl2 <> []).
           { intro Hnil; subst tl2. simpl in Hsz.
             destruct tl1 as [| s1' tl1']; [simpl in Hsz; lia |].
             change (om_last_hi (s1' :: tl1') = sl_hi s2) in Hsz.
             pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (s1' :: tl1') Hrt1 (ltac:(discriminate))). lia. }
           assert (Hsz_rec : om_last_hi (s1t :: tl1) = om_last_hi tl2).
           { destruct tl2 as [| s l]; [congruence |].
             change (om_last_hi (s2 :: s :: l)) with (om_last_hi (s :: l)) in Hsz.
             destruct tl1 as [| ? ?]; [simpl in Hsz |- *; unfold_sr; rewrite slice_restrict_hi; exact Hsz | exact Hsz]. }
           assert (Hrw1t : raw_wf_from (sl_hi s2 + 1) (s1t :: tl1))
             by (split; [exact Hws1t | split; [unfold_sr; apply slice_restrict_lo | unfold_sr; rewrite slice_restrict_hi; exact Hrt1]]).
           destruct (IH (sl_hi s2 + 1) (s1t :: tl1) tl2 Hfw Hfs (ltac:(simpl in *; lia)) Hrw1t Hrt2
                       (ltac:(split; intro H; [discriminate | congruence])) Hsz_rec (Forall_cons s1t Hgs1t Hgtl1) Hgtl2)
             as [tl' [Erec Hgtl']].
           rewrite Efs, Erec.
           destruct (Hfw s1h s2 s' Hws1h Hws2 (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity)) Efs)
             as (Hws' & _ & Hhis').
           destruct (sweep2_ob_wf_gen f (length (s1t :: tl1) + length tl2) (sl_hi s2 + 1) (s1t :: tl1) tl2 tl'
                       Hfw (Nat.le_refl _) Hrw1t Hrt2 Erec) as (Hwtl' & _).
           exists (cons_coalesce s' tl'). split; [reflexivity |].
           apply cons_coalesce_gamma_iff; [exact Hws' | rewrite Hhis'; unfold_sr; rewrite slice_restrict_hi; exact Hwtl' | split; assumption].
        -- apply Z.ltb_ge in Hlt12; apply Z.ltb_ge in Hlt21.
           destruct (Hfs s1 s2 Hws1 Hws2 (ltac:(lia)) (ltac:(lia)) Hgs1 Hgs2) as [s' [Efs Hgs']].
           assert (Hne_tl : tl1 = [] <-> tl2 = []).
           { split; intro Hnil; subst.
             - destruct tl2 as [| s2' tl2']; [reflexivity |].
               simpl in Hsz. change (sl_hi s1 = om_last_hi (s2' :: tl2')) in Hsz.
               pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (s2' :: tl2') Hrt2 (ltac:(discriminate))). lia.
             - destruct tl1 as [| s1' tl1']; [reflexivity |].
               simpl in Hsz. change (om_last_hi (s1' :: tl1') = sl_hi s2) in Hsz.
               pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (s1' :: tl1') Hrt1 (ltac:(discriminate))). lia. }
           assert (Hsz_rec : om_last_hi tl1 = om_last_hi tl2).
           { destruct tl1 as [| a b], tl2 as [| c d]; simpl in *; try reflexivity; try exact Hsz;
               [exfalso; assert (c :: d = []) by (apply Hne_tl; reflexivity); discriminate
               | exfalso; assert (a :: b = []) by (apply Hne_tl; reflexivity); discriminate]. }
           assert (Hrt2' : raw_wf_from (sl_hi s1 + 1) tl2) by (replace (sl_hi s1 + 1) with (sl_hi s2 + 1) by lia; exact Hrt2).
           destruct (IH (sl_hi s1 + 1) tl1 tl2 Hfw Hfs (ltac:(simpl in *; lia)) Hrt1 Hrt2' Hne_tl Hsz_rec Hgtl1 Hgtl2)
             as [tl' [Erec Hgtl']].
           rewrite Efs, Erec.
           destruct (Hfw s1 s2 s' Hws1 Hws2 (ltac:(lia)) (ltac:(lia)) Efs) as (Hws' & _ & Hhis').
           destruct (sweep2_ob_wf_gen f (length tl1 + length tl2) (sl_hi s1 + 1) tl1 tl2 tl'
                       Hfw (Nat.le_refl _) Hrt1 Hrt2' Erec) as (Hwtl' & _).
           exists (cons_coalesce s' tl'). split; [reflexivity |].
           apply cons_coalesce_gamma_iff; [exact Hws' | rewrite Hhis'; exact Hwtl' | split; assumption].
Qed.

(** WF and Soundness for om_narrow. *)

Lemma slice_narrow_wf : forall s1 s2 s',
  wf_slice s1 -> wf_slice s2 ->
  sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
  slice_narrow s1 s2 = Value s' ->
  wf_slice s' /\ sl_lo s' = sl_lo s1 /\ sl_hi s' = sl_hi s1.
Proof.
  intros s1 s2 s' Hw1 Hw2 Hlo Hhi Heq.
  destruct Hw1 as (Hlh1 & Hm1 & Hr1 & Hwv1 & Hiso1).
  destruct Hw2 as (Hlh2 & Hm2 & Hr2 & Hwv2 & Hiso2).
  unfold slice_narrow in Heq.
  assert (Hmk : forall r m v, wf_vou v ->
    Value (mk_norm_slice (sl_lo s1) (sl_hi s1) r m v) = Value s' ->
    wf_slice s' /\ sl_lo s' = sl_lo s1 /\ sl_hi s' = sl_hi s1).
  { intros r m v Hwv Hv. inversion Hv; subst.
    split; [apply mk_norm_slice_wf; assumption |].
    unfold mk_norm_slice. destruct (vou_is_isotropic v); simpl; [lia |].
    destruct (m <=? 0); simpl; lia. }
  destruct (vou_is_isotropic (sl_val s1) && vou_is_isotropic (sl_val s2)) eqn:Eii.
  - destruct (vou_is_bottom (vou_narrow (sl_val s1) (sl_val s2))); [discriminate |].
    inversion Heq; subst. split; [| simpl; lia].
    unfold wf_slice; simpl.
    split; [exact Hlh1 | split; [lia | split; [lia | split; [apply vou_narrow_wf; assumption | intros _; split; reflexivity]]]].
  - destruct ((sl_modu s1 =? sl_modu s2) && (abs_rem s1 =? abs_rem s2)).
    + destruct (vou_is_bottom _); [discriminate | apply Hmk with (sl_rem s1) (sl_modu s1) (vou_narrow (sl_val s1) (sl_val s2)); [apply vou_narrow_wf; assumption | exact Heq]].
    + destruct (vou_is_isotropic (sl_val s1)).
      * destruct (vou_is_bottom _); [discriminate | apply Hmk with (sl_rem s2) (sl_modu s2) (vou_narrow (sl_val s1) (sl_val s2)); [apply vou_narrow_wf; assumption | exact Heq]].
      * destruct (vou_is_isotropic (sl_val s2)).
        -- destruct (vou_is_bottom _); [discriminate | apply Hmk with (sl_rem s1) (sl_modu s1) (vou_narrow (sl_val s1) (sl_val s2)); [apply vou_narrow_wf; assumption | exact Heq]].
        -- destruct (vou_is_bottom _); [discriminate | apply Hmk with (sl_rem s1) (sl_modu s1) (vou_narrow_flags (sl_val s1) (sl_val s2)); [exact Hwv1 | exact Heq]].
Qed.

Theorem om_narrow_wf : forall m1 m2 m',
  wf_offsetmap m1 -> wf_offsetmap m2 ->
  om_narrow m1 m2 = Value m' ->
  wf_offsetmap m'.
Proof.
  intros m1 m2 m' Hw1 Hw2 Heq.
  exact (proj1 (sweep2_ob_wf_gen slice_narrow (length m1 + length m2) 0 m1 m2 m'
                  slice_narrow_wf (Nat.le_refl _) (wf_slices_from_raw 0 m1 Hw1)
                  (wf_slices_from_raw 0 m2 Hw2) Heq)).
Qed.

Theorem om_narrow_size : forall m1 m2 m',
  wf_offsetmap m1 -> wf_offsetmap m2 ->
  om_narrow m1 m2 = Value m' ->
  om_size m' = om_size m1.
Proof.
  intros m1 m2 m' Hw1 Hw2 Heq.
  unfold om_size.
  pose proof (proj2 (proj2 (sweep2_ob_wf_gen slice_narrow (length m1 + length m2) 0 m1 m2 m'
                              slice_narrow_wf (Nat.le_refl _) (wf_slices_from_raw 0 m1 Hw1)
                              (wf_slices_from_raw 0 m2 Hw2) Heq))) as Hhi.
  lia.
Qed.

Theorem om_narrow_sound_isotropic : forall le m1 m2 M,
  wf_offsetmap m1 -> wf_offsetmap m2 -> om_size m1 = om_size m2 ->
  Forall (fun s => vou_is_isotropic (sl_val s) = true) m1 ->
  Forall (fun s => vou_is_isotropic (sl_val s) = true) m2 ->
  gamma_offsetmap le m1 M -> gamma_offsetmap le m2 M ->
  exists m', om_narrow m1 m2 = Value m' /\ gamma_offsetmap le m' M.
Proof.
  intros le m1 m2 M Hw1 Hw2 Hsz Hiso1 Hiso2 Hg1 Hg2.
  assert (Hiso_gen : forall n start l1 l2,
    (length l1 + length l2 <= n)%nat ->
    raw_wf_from start l1 -> raw_wf_from start l2 ->
    (l1 = [] <-> l2 = []) -> om_last_hi l1 = om_last_hi l2 ->
    Forall (fun s => vou_is_isotropic (sl_val s) = true) l1 ->
    Forall (fun s => vou_is_isotropic (sl_val s) = true) l2 ->
    gamma_offsetmap le l1 M -> gamma_offsetmap le l2 M ->
    exists m', om_narrow l1 l2 = Value m' /\ gamma_offsetmap le m' M).
  { (* Note: every restricted slice stays isotropic, so slice_narrow always takes branch 1! *)
    intro n.
    induction n as [| n IH]; intros start l1 l2 Hlen Hwl1 Hwl2 Hne Hlh Hi1 Hi2 Hgl1 Hgl2.
    - destruct l1, l2; simpl in *; try lia. exists []; split; [reflexivity | constructor].
    - destruct l1 as [| s1 tl1]; destruct l2 as [| s2 tl2].
      + exists []; split; [reflexivity | constructor].
      + exfalso. assert (s2 :: tl2 = []) by (apply Hne; reflexivity). discriminate.
      + exfalso. assert (s1 :: tl1 = []) by (apply Hne; reflexivity). discriminate.
      + destruct Hwl1 as (Hws1 & Hlo1 & Hrt1).
        destruct Hwl2 as (Hws2 & Hlo2 & Hrt2).
        inversion Hi1 as [| ? ? His1 Hitl1]; subst.
        inversion Hi2 as [| ? ? His2 Hitl2]; subst.
        inversion Hgl1 as [| ? ? Hgs1 Hgtl1]; subst.
        inversion Hgl2 as [| ? ? Hgs2 Hgtl2]; subst.
        assert (Hsn_iso : forall a b, wf_slice a -> wf_slice b ->
          sl_lo a = sl_lo b -> sl_hi a = sl_hi b ->
          vou_is_isotropic (sl_val a) = true -> vou_is_isotropic (sl_val b) = true ->
          gamma_slice le a M -> gamma_slice le b M ->
          exists s', slice_narrow a b = Value s' /\ gamma_slice le s' M).
        { intros a b Hwa Hwb Hloa Hhia Hia Hib Hga Hgb.
          unfold slice_narrow. rewrite Hia, Hib. simpl.
          set (vn := vou_narrow (sl_val a) (sl_val b)).
          assert (Hgsn : gamma_slice le (mk_slice (sl_lo a) (sl_hi a) 0 1 vn) M).
          { apply gamma_slice_isotropic_iff.
            - destruct Hwa as (Hlha & _ & _ & Hwva & _); destruct Hwb as (_ & _ & _ & Hwvb & _).
              unfold wf_slice; simpl.
              split; [exact Hlha | split; [lia | split; [lia | split; [apply vou_narrow_wf; assumption | intros _; split; reflexivity]]]].
            - simpl. unfold vn, vou_narrow.
              destruct (sl_val a) as [? sa], (sl_val b) as [? sb]; simpl in *;
                destruct sa; try discriminate; destruct sb; try discriminate; reflexivity.
            - simpl. intros p Hp.
              pose proof (gamma_slice_implies_bit le a M p Hwa Hga Hp) as Hba.
              pose proof (gamma_slice_implies_bit le b M p Hwb Hgb (ltac:(lia))) as Hbb.
              pose proof (vou_narrow_sound_isotropic le 1 (sl_val a) (sl_val b) (fun _ => M p) Hia Hib
                            (ltac:(rewrite gamma_v_isotropic_iff by exact Hia; intros _ _; exact Hba))
                            (ltac:(rewrite gamma_v_isotropic_iff by exact Hib; intros _ _; exact Hbb))) as Hvn.
              exact (gamma_v_implies_bits le 1 _ (fun _ => M p) 0 Hvn (ltac:(lia))). }
          assert (Hwvn : wf_slice (mk_slice (sl_lo a) (sl_hi a) 0 1 vn)).
          { destruct Hwa as (Hlha & _ & _ & Hwva & _); destruct Hwb as (_ & _ & _ & Hwvb & _).
            unfold wf_slice; simpl.
            split; [exact Hlha | split; [lia | split; [lia | split; [apply vou_narrow_wf; assumption | intros _; split; reflexivity]]]]. }
          pose proof (gamma_slice_not_bottom le _ M Hwvn Hgsn) as Hnb; simpl in Hnb.
          rewrite Hnb. exists (mk_slice (sl_lo a) (sl_hi a) 0 1 vn). split; [reflexivity | exact Hgsn]. }
        unfold om_narrow. rewrite sweep2_ob_cons.
        destruct (sl_hi s1 <? sl_hi s2) eqn:Hlt12.
        * apply Z.ltb_lt in Hlt12.
          set (s2h := slice_restrict s2 (sl_lo s2) (sl_hi s1)).
          set (s2t := slice_restrict s2 (sl_hi s1 + 1) (sl_hi s2)).
          assert (Hws2h : wf_slice s2h) by (apply slice_restrict_wf; [exact Hws2 | destruct Hws1; lia]).
          assert (Hws2t : wf_slice s2t) by (apply slice_restrict_wf; [exact Hws2 | lia]).
          assert (Hgs2h : gamma_slice le s2h M) by (apply gamma_slice_restrict; [exact Hws2 | lia | destruct Hws1; lia | lia | exact Hgs2]).
          assert (Hgs2t : gamma_slice le s2t M) by (apply gamma_slice_restrict; [exact Hws2 | destruct Hws1; lia | lia | lia | exact Hgs2]).
          destruct (Hsn_iso s1 s2h Hws1 Hws2h (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity))
                      His1 (ltac:(unfold_sr; rewrite slice_restrict_val; exact His2)) Hgs1 Hgs2h) as [s' [Efs Hgs']].
          assert (Htl1_ne : tl1 <> []).
          { intro Hnil; subst tl1. simpl in Hlh.
            destruct tl2 as [| s2' tl2']; [simpl in Hlh; lia |].
            change (sl_hi s1 = om_last_hi (s2' :: tl2')) in Hlh.
            pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (s2' :: tl2') Hrt2 (ltac:(discriminate))). lia. }
          assert (Hsz_rec : om_last_hi tl1 = om_last_hi (s2t :: tl2)).
          { destruct tl1 as [| s l]; [congruence |].
            change (om_last_hi (s1 :: s :: l)) with (om_last_hi (s :: l)) in Hlh.
            destruct tl2 as [| ? ?]; [simpl in Hlh |- *; unfold_sr; rewrite slice_restrict_hi; exact Hlh | exact Hlh]. }
          assert (Hrw2t : raw_wf_from (sl_hi s1 + 1) (s2t :: tl2))
            by (split; [exact Hws2t | split; [unfold_sr; apply slice_restrict_lo | unfold_sr; rewrite slice_restrict_hi; exact Hrt2]]).
          destruct (IH (sl_hi s1 + 1) tl1 (s2t :: tl2) (ltac:(simpl in *; lia)) Hrt1 Hrw2t
                      (ltac:(split; intro H; [congruence | discriminate])) Hsz_rec Hitl1
                      (Forall_cons s2t (eq_rect_r (fun v => vou_is_isotropic v = true) His2 (slice_restrict_val s2 _ _)) Hitl2)
                      Hgtl1 (Forall_cons s2t Hgs2t Hgtl2)) as [tl' [Erec Hgtl']].
          unfold om_narrow in Erec. rewrite Efs, Erec.
          destruct (slice_narrow_wf s1 s2h s' Hws1 Hws2h (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity)) Efs)
            as (Hws' & _ & Hhis').
          destruct (sweep2_ob_wf_gen slice_narrow (length tl1 + length (s2t :: tl2)) (sl_hi s1 + 1) tl1 (s2t :: tl2) tl'
                      slice_narrow_wf (Nat.le_refl _) Hrt1 Hrw2t Erec) as (Hwtl' & _).
          exists (cons_coalesce s' tl'). split; [reflexivity |].
          apply cons_coalesce_gamma_iff; [exact Hws' | rewrite Hhis'; exact Hwtl' | split; assumption].
        * destruct (sl_hi s2 <? sl_hi s1) eqn:Hlt21.
          -- apply Z.ltb_lt in Hlt21.
             set (s1h := slice_restrict s1 (sl_lo s1) (sl_hi s2)).
             set (s1t := slice_restrict s1 (sl_hi s2 + 1) (sl_hi s1)).
             assert (Hws1h : wf_slice s1h) by (apply slice_restrict_wf; [exact Hws1 | destruct Hws2; lia]).
             assert (Hws1t : wf_slice s1t) by (apply slice_restrict_wf; [exact Hws1 | lia]).
             assert (Hgs1h : gamma_slice le s1h M) by (apply gamma_slice_restrict; [exact Hws1 | lia | destruct Hws2; lia | lia | exact Hgs1]).
             assert (Hgs1t : gamma_slice le s1t M) by (apply gamma_slice_restrict; [exact Hws1 | destruct Hws2; lia | lia | lia | exact Hgs1]).
             destruct (Hsn_iso s1h s2 Hws1h Hws2 (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity))
                         (ltac:(unfold_sr; rewrite slice_restrict_val; exact His1)) His2 Hgs1h Hgs2) as [s' [Efs Hgs']].
             assert (Htl2_ne : tl2 <> []).
             { intro Hnil; subst tl2. simpl in Hlh.
               destruct tl1 as [| s1' tl1']; [simpl in Hlh; lia |].
               change (om_last_hi (s1' :: tl1') = sl_hi s2) in Hlh.
               pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (s1' :: tl1') Hrt1 (ltac:(discriminate))). lia. }
             assert (Hsz_rec : om_last_hi (s1t :: tl1) = om_last_hi tl2).
             { destruct tl2 as [| s l]; [congruence |].
               change (om_last_hi (s2 :: s :: l)) with (om_last_hi (s :: l)) in Hlh.
               destruct tl1 as [| ? ?]; [simpl in Hlh |- *; unfold_sr; rewrite slice_restrict_hi; exact Hlh | exact Hlh]. }
             assert (Hrw1t : raw_wf_from (sl_hi s2 + 1) (s1t :: tl1))
               by (split; [exact Hws1t | split; [unfold_sr; apply slice_restrict_lo | unfold_sr; rewrite slice_restrict_hi; exact Hrt1]]).
             destruct (IH (sl_hi s2 + 1) (s1t :: tl1) tl2 (ltac:(simpl in *; lia)) Hrw1t Hrt2
                         (ltac:(split; intro H; [discriminate | congruence])) Hsz_rec
                         (Forall_cons s1t (eq_rect_r (fun v => vou_is_isotropic v = true) His1 (slice_restrict_val s1 _ _)) Hitl1)
                         Hitl2 (Forall_cons s1t Hgs1t Hgtl1) Hgtl2) as [tl' [Erec Hgtl']].
             unfold om_narrow in Erec. rewrite Efs, Erec.
             destruct (slice_narrow_wf s1h s2 s' Hws1h Hws2 (ltac:(unfold_sr; rewrite slice_restrict_lo; lia)) (ltac:(unfold_sr; rewrite slice_restrict_hi; reflexivity)) Efs)
               as (Hws' & _ & Hhis').
             destruct (sweep2_ob_wf_gen slice_narrow (length (s1t :: tl1) + length tl2) (sl_hi s2 + 1) (s1t :: tl1) tl2 tl'
                         slice_narrow_wf (Nat.le_refl _) Hrw1t Hrt2 Erec) as (Hwtl' & _).
             exists (cons_coalesce s' tl'). split; [reflexivity |].
             apply cons_coalesce_gamma_iff; [exact Hws' | rewrite Hhis'; unfold_sr; rewrite slice_restrict_hi; exact Hwtl' | split; assumption].
          -- apply Z.ltb_ge in Hlt12; apply Z.ltb_ge in Hlt21.
             destruct (Hsn_iso s1 s2 Hws1 Hws2 (ltac:(lia)) (ltac:(lia)) His1 His2 Hgs1 Hgs2) as [s' [Efs Hgs']].
             assert (Hne_tl : tl1 = [] <-> tl2 = []).
             { split; intro Hnil; subst.
               - destruct tl2 as [| s2' tl2']; [reflexivity |].
                 simpl in Hlh. change (sl_hi s1 = om_last_hi (s2' :: tl2')) in Hlh.
                 pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (s2' :: tl2') Hrt2 (ltac:(discriminate))). lia.
               - destruct tl1 as [| s1' tl1']; [reflexivity |].
                 simpl in Hlh. change (om_last_hi (s1' :: tl1') = sl_hi s2) in Hlh.
                 pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (s1' :: tl1') Hrt1 (ltac:(discriminate))). lia. }
             assert (Hsz_rec : om_last_hi tl1 = om_last_hi tl2).
             { destruct tl1 as [| a b], tl2 as [| c d]; simpl in *; try reflexivity; try exact Hlh;
                 [exfalso; assert (c :: d = []) by (apply Hne_tl; reflexivity); discriminate
                 | exfalso; assert (a :: b = []) by (apply Hne_tl; reflexivity); discriminate]. }
             assert (Hrt2' : raw_wf_from (sl_hi s1 + 1) tl2) by (replace (sl_hi s1 + 1) with (sl_hi s2 + 1) by lia; exact Hrt2).
             destruct (IH (sl_hi s1 + 1) tl1 tl2 (ltac:(simpl in *; lia)) Hrt1 Hrt2' Hne_tl Hsz_rec Hitl1 Hitl2 Hgtl1 Hgtl2)
               as [tl' [Erec Hgtl']].
             unfold om_narrow in Erec. rewrite Efs, Erec.
             destruct (slice_narrow_wf s1 s2 s' Hws1 Hws2 (ltac:(lia)) (ltac:(lia)) Efs) as (Hws' & _ & Hhis').
             destruct (sweep2_ob_wf_gen slice_narrow (length tl1 + length tl2) (sl_hi s1 + 1) tl1 tl2 tl'
                         slice_narrow_wf (Nat.le_refl _) Hrt1 Hrt2' Erec) as (Hwtl' & _).
             exists (cons_coalesce s' tl'). split; [reflexivity |].
             apply cons_coalesce_gamma_iff; [exact Hws' | rewrite Hhis'; exact Hwtl' | split; assumption]. }
  assert (Hne : m1 = [] <-> m2 = []).
  { rewrite !wf_offsetmap_empty_iff_size_0 by assumption. lia. }
  unfold om_size in Hsz.
  apply (Hiso_gen (length m1 + length m2)%nat 0 m1 m2 (Nat.le_refl _)
           (wf_slices_from_raw 0 m1 Hw1) (wf_slices_from_raw 0 m2 Hw2) Hne (ltac:(lia)) Hiso1 Hiso2 Hg1 Hg2).
Qed.

(** WF and UNCONDITIONAL bit-level soundness for om_narrow_reinterpret! *)

Lemma slice_full_windows_spec : forall s w0,
  wf_slice s ->
  slice_full_windows s = true ->
  w0 mod sl_modu s = abs_rem s ->
  w0 <= sl_hi s ->
  sl_lo s < w0 + sl_modu s ->
  sl_lo s <= w0 /\ w0 + sl_modu s - 1 <= sl_hi s.
Proof.
  intros s w0 (Hlh & Hm & Hr & _ & _) Hfw Hmod Hle Hlt.
  unfold slice_full_windows in Hfw.
  apply andb_true_iff in Hfw; destruct Hfw as [Hr0 Hlen].
  apply Z.eqb_eq in Hr0; apply Z.eqb_eq in Hlen.
  assert (Hlo_mod : sl_lo s mod sl_modu s = abs_rem s)
    by (unfold abs_rem; rewrite Hr0, Z.add_0_r; reflexivity).
  assert (Hhi1_mod : (sl_hi s + 1) mod sl_modu s = abs_rem s).
  { replace (sl_hi s + 1) with (sl_lo s + (sl_hi s - sl_lo s + 1)) by lia.
    rewrite Z.add_mod, Hlo_mod, Hlen, Z.add_0_r by lia.
    apply Z.mod_small; apply abs_rem_bounds; exact Hm. }
  assert (Hdiff1 : (w0 - sl_lo s) mod sl_modu s = 0).
  { rewrite Zminus_mod, Hmod, Hlo_mod.
    replace (abs_rem s - abs_rem s) with 0 by lia. apply Z.mod_0_l; lia. }
  assert (Hdiff2 : (sl_hi s + 1 - w0) mod sl_modu s = 0).
  { rewrite Zminus_mod, Hhi1_mod, Hmod.
    replace (abs_rem s - abs_rem s) with 0 by lia. apply Z.mod_0_l; lia. }
  pose proof (Z.div_mod (w0 - sl_lo s) (sl_modu s) (ltac:(lia))) as Hdm1.
  pose proof (Z.div_mod (sl_hi s + 1 - w0) (sl_modu s) (ltac:(lia))) as Hdm2.
  rewrite Hdiff1, Z.add_0_r in Hdm1.
  rewrite Hdiff2, Z.add_0_r in Hdm2.
  set (q1 := (w0 - sl_lo s) / sl_modu s) in *.
  set (q2 := (sl_hi s + 1 - w0) / sl_modu s) in *.
  split.
  - destruct (Z_le_gt_dec 0 q1); nia.
  - destruct (Z_le_gt_dec 1 q2); nia.
Qed.

Lemma slice_narrow_reinterpret_wf : forall le s1 s2 s',
  wf_slice s1 -> wf_slice s2 ->
  sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
  slice_narrow_reinterpret le s1 s2 = Value s' ->
  wf_slice s' /\ sl_lo s' = sl_lo s1 /\ sl_hi s' = sl_hi s1.
Proof.
  intros le s1 s2 s' Hw1 Hw2 Hlo Hhi Heq.
  destruct Hw1 as (Hlh1 & Hm1 & Hr1 & Hwv1 & Hiso1).
  destruct Hw2 as (Hlh2 & Hm2 & Hr2 & Hwv2 & Hiso2).
  assert (Hmk : forall r m v,
    Value (mk_norm_slice (sl_lo s1) (sl_hi s1) r m v) = Value s' ->
    wf_vou v ->
    wf_slice s' /\ sl_lo s' = sl_lo s1 /\ sl_hi s' = sl_hi s1).
  { intros r m v Hv Hwv. inversion Hv; subst.
    split; [apply mk_norm_slice_wf; assumption |].
    rewrite mk_norm_slice_lo, mk_norm_slice_hi; split; reflexivity. }
  unfold slice_narrow_reinterpret in Heq.
  destruct (vou_is_bottom (vou_narrow (vou_topify (sl_val s1)) (vou_topify (sl_val s2)))); [discriminate |].
  destruct (vou_is_isotropic (sl_val s1) && vou_is_isotropic (sl_val s2)).
  - destruct (vou_is_bottom _); [discriminate |].
    inversion Heq; subst. split; [| simpl; lia].
    unfold wf_slice; simpl.
    split; [exact Hlh1 | split; [lia | split; [lia | split; [apply vou_narrow_wf; assumption | intros _; split; reflexivity]]]].
  - destruct (((sl_modu s1 =? sl_modu s2) && (abs_rem s1 =? abs_rem s2)) && slice_full_windows s1).
    + destruct (vou_is_bottom _); [discriminate |].
      eapply Hmk; [exact Heq | apply vou_narrow_reinterpret_wf; assumption].
    + destruct (vou_is_isotropic (sl_val s1) && slice_full_windows s2).
      * destruct (vou_is_bottom _); [discriminate |].
        eapply Hmk; [exact Heq | apply vou_narrow_reinterpret_wf; assumption].
      * destruct (vou_is_isotropic (sl_val s2) && slice_full_windows s1).
        -- destruct (vou_is_bottom _); [discriminate |].
           eapply Hmk; [exact Heq | apply vou_narrow_reinterpret_wf; assumption].
        -- destruct (vou_is_isotropic (sl_val s1)).
           ++ destruct (vou_is_bottom _) eqn:Hb; [discriminate |].
              set (v1n := vou_narrow (sl_val s1) (vou_topify (sl_val s2))) in *.
              assert (Hwv1n : wf_vou v1n) by (apply vou_narrow_wf; [exact Hwv1 | apply vou_topify_wf; exact Hwv2]).
              destruct (vou_val v1n) eqn:Ev1n.
              ** inversion Heq; subst. split; [| simpl; lia].
                 unfold wf_slice; simpl.
                 split; [exact Hlh1 | split; [lia | split; [lia | split; [exact Hwv1n | intros _; split; reflexivity]]]].
              ** inversion Heq; subst. split; [| simpl; lia].
                 unfold wf_slice; simpl.
                 split; [exact Hlh1 | split; [lia | split; [lia | split; [exact Hwv1n | intros _; split; reflexivity]]]].
              ** eapply Hmk; [exact Heq | exact Hwv2].
              ** eapply Hmk; [exact Heq | exact Hwv2].
           ++ destruct (vou_is_isotropic (sl_val s2)).
              ** destruct (vou_is_bottom _) eqn:Hb; [discriminate |].
                 set (v2n := vou_narrow (vou_topify (sl_val s1)) (sl_val s2)) in *.
                 assert (Hwv2n : wf_vou v2n) by (apply vou_narrow_wf; [apply vou_topify_wf; exact Hwv1 | exact Hwv2]).
                 destruct (vou_val v2n) eqn:Ev2n.
                 --- inversion Heq; subst. split; [| simpl; lia].
                     unfold wf_slice; simpl.
                     split; [exact Hlh1 | split; [lia | split; [lia | split; [exact Hwv2n | intros _; split; reflexivity]]]].
                 --- inversion Heq; subst. split; [| simpl; lia].
                     unfold wf_slice; simpl.
                     split; [exact Hlh1 | split; [lia | split; [lia | split; [exact Hwv2n | intros _; split; reflexivity]]]].
                 --- eapply Hmk; [exact Heq | exact Hwv1].
                 --- eapply Hmk; [exact Heq | exact Hwv1].
              ** destruct ((sl_hi s1 <? round_down_mod (sl_lo s1) (abs_rem s1) (sl_modu s1) + sl_modu s1) &&
                           (sl_hi s2 <? round_down_mod (sl_lo s2) (abs_rem s2) (sl_modu s2) + sl_modu s2)).
                 --- destruct (vou_is_bottom _); [discriminate |].
                     eapply Hmk; [exact Heq | apply vou_narrow_reinterpret_wf; apply vou_extract_bits_wf; assumption].
                 --- eapply Hmk; [exact Heq | exact Hwv1].
Qed.

Lemma slice_narrow_reinterpret_sound : forall le s1 s2 M,
  wf_slice s1 -> wf_slice s2 ->
  sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
  gamma_slice le s1 M -> gamma_slice le s2 M ->
  exists s', slice_narrow_reinterpret le s1 s2 = Value s' /\ gamma_slice le s' M.
Proof.
  intros le s1 s2 M Hw1 Hw2 Hlo Hhi Hg1 Hg2.
  destruct Hw1 as (Hlh1 & Hm1 & Hr1 & Hwv1 & Hiso1).
  destruct Hw2 as (Hlh2 & Hm2 & Hr2 & Hwv2 & Hiso2).
  assert (Hws1 : wf_slice s1) by (split; [exact Hlh1 | split; [exact Hm1 | split; [exact Hr1 | split; [exact Hwv1 | exact Hiso1]]]]).
  assert (Hws2 : wf_slice s2) by (split; [exact Hlh2 | split; [exact Hm2 | split; [exact Hr2 | split; [exact Hwv2 | exact Hiso2]]]]).
  assert (Hiso_narrow_sound : forall va vb,
    wf_vou va -> wf_vou vb ->
    vou_is_isotropic va = true -> vou_is_isotropic vb = true ->
    (forall p, sl_lo s1 <= p <= sl_hi s1 -> gamma_bit va (M p)) ->
    (forall p, sl_lo s1 <= p <= sl_hi s1 -> gamma_bit vb (M p)) ->
    vou_is_bottom (vou_narrow va vb) = false /\
    gamma_slice le (mk_slice (sl_lo s1) (sl_hi s1) 0 1 (vou_narrow va vb)) M).
  { intros va vb Hwva Hwvb Hia Hib Hba Hbb.
    assert (Hvn_iso : vou_is_isotropic (vou_narrow va vb) = true).
    { unfold vou_narrow. destruct va as [? sa], vb as [? sb]; simpl in *;
        destruct sa; try discriminate; destruct sb; try discriminate; reflexivity. }
    assert (Hwvn : wf_slice (mk_slice (sl_lo s1) (sl_hi s1) 0 1 (vou_narrow va vb))).
    { unfold wf_slice; simpl.
      split; [exact Hlh1 | split; [lia | split; [lia | split; [apply vou_narrow_wf; assumption | intros _; split; reflexivity]]]]. }
    assert (Hgvn : gamma_slice le (mk_slice (sl_lo s1) (sl_hi s1) 0 1 (vou_narrow va vb)) M).
    { apply gamma_slice_isotropic_iff; [exact Hwvn | exact Hvn_iso |].
      simpl. intros p Hp.
      pose proof (vou_narrow_sound_isotropic le 1 va vb (fun _ => M p) Hia Hib
                    (ltac:(rewrite gamma_v_isotropic_iff by exact Hia; intros _ _; apply Hba; exact Hp))
                    (ltac:(rewrite gamma_v_isotropic_iff by exact Hib; intros _ _; apply Hbb; exact Hp))) as Hvn.
      exact (gamma_v_implies_bits le 1 _ (fun _ => M p) 0 Hvn (ltac:(lia))). }
    split; [exact (gamma_slice_not_bottom le _ M Hwvn Hgvn) | exact Hgvn]. }
  assert (Htop1 : forall p, sl_lo s1 <= p <= sl_hi s1 -> gamma_bit (vou_topify (sl_val s1)) (M p)).
  { intros p Hp. pose proof (gamma_slice_implies_bit le s1 M p Hws1 Hg1 Hp) as Hb.
    destruct (sl_val s1) as [f [| | lo hi r m |]]; simpl in *; exact Hb. }
  assert (Htop2 : forall p, sl_lo s1 <= p <= sl_hi s1 -> gamma_bit (vou_topify (sl_val s2)) (M p)).
  { intros p Hp. pose proof (gamma_slice_implies_bit le s2 M p Hws2 Hg2 (ltac:(lia))) as Hb.
    destruct (sl_val s2) as [f [| | lo hi r m |]]; simpl in *; exact Hb. }
  destruct (Hiso_narrow_sound (vou_topify (sl_val s1)) (vou_topify (sl_val s2))
              (vou_topify_wf _ Hwv1) (vou_topify_wf _ Hwv2)
              (vou_topify_isotropic _) (vou_topify_isotropic _) Htop1 Htop2) as [Hviso_nb _].
  unfold slice_narrow_reinterpret.
  rewrite Hviso_nb.
  (* Helper for full-window vou_narrow_reinterpret *)
  assert (Hfull_nr : forall s_ref v1 v2,
    wf_slice s_ref -> sl_lo s_ref = sl_lo s1 -> sl_hi s_ref = sl_hi s1 ->
    slice_full_windows s_ref = true ->
    wf_vou v1 -> wf_vou v2 ->
    (forall w0, w0 mod sl_modu s_ref = abs_rem s_ref -> w0 <= sl_hi s_ref -> sl_lo s_ref < w0 + sl_modu s_ref ->
       gamma_v le (sl_modu s_ref) v1 (mem_read_slice M w0)) ->
    (forall w0, w0 mod sl_modu s_ref = abs_rem s_ref -> w0 <= sl_hi s_ref -> sl_lo s_ref < w0 + sl_modu s_ref ->
       gamma_v le (sl_modu s_ref) v2 (mem_read_slice M w0)) ->
    let v := vou_narrow_reinterpret le (sl_modu s_ref) v1 v2 in
    vou_is_bottom v = false /\
    gamma_slice le (mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s_ref) (sl_modu s_ref) v) M).
  { intros s_ref v1 v2 Hwr Hlor Hhir Hfw Hwv1' Hwv2' Hg_v1 Hg_v2.
    set (v := vou_narrow_reinterpret le (sl_modu s_ref) v1 v2).
    assert (Hwv : wf_vou v) by (apply vou_narrow_reinterpret_wf; assumption).
    assert (Hmr : 0 < sl_modu s_ref) by (destruct Hwr; lia).
    assert (Hrr : 0 <= sl_rem s_ref < sl_modu s_ref) by (destruct Hwr; lia).
    assert (Hg_s : gamma_slice le (mk_norm_slice (sl_lo s1) (sl_hi s1) (sl_rem s_ref) (sl_modu s_ref) v) M).
    { unfold mk_norm_slice.
      destruct (vou_is_isotropic v) eqn:Eiv.
      - apply gamma_slice_isotropic_iff.
        + unfold wf_slice; simpl.
          split; [exact Hlh1 | split; [lia | split; [lia | split; [exact Hwv | intros _; split; reflexivity]]]].
        + exact Eiv.
        + simpl. intros p Hp.
          set (w0 := round_down_mod p (abs_rem s_ref) (sl_modu s_ref)).
          assert (Har : 0 <= abs_rem s_ref < sl_modu s_ref) by (apply abs_rem_bounds; exact Hmr).
          assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hmr).
          assert (Hw0_gt : p - sl_modu s_ref < w0) by (apply round_down_mod_gt; exact Hmr).
          assert (Hw0_mod : w0 mod sl_modu s_ref = abs_rem s_ref) by (apply round_down_mod_mod; assumption).
          pose proof (vou_narrow_reinterpret_sound le (sl_modu s_ref) v1 v2 (mem_read_slice M w0) Hwv1' Hwv2' Hmr
                        (Hg_v1 w0 Hw0_mod (ltac:(lia)) (ltac:(lia)))
                        (Hg_v2 w0 Hw0_mod (ltac:(lia)) (ltac:(lia)))) as Hvnr.
          pose proof (gamma_v_implies_bits le (sl_modu s_ref) v (mem_read_slice M w0) (p - w0) Hvnr (ltac:(lia))) as Hbp.
          unfold mem_read_slice in Hbp. replace (w0 + (p - w0)) with p in Hbp by lia. exact Hbp.
      - replace (sl_modu s_ref <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hmr).
        rewrite Z.mod_small by exact Hrr.
        intros w0 Hwmod Hwle Hwlt. unfold abs_rem in Hwmod; simpl in *.
        rewrite <- Hlor in Hwmod.
        exists (mem_read_slice M w0). split.
        + apply vou_narrow_reinterpret_sound; try assumption;
            [apply Hg_v1 | apply Hg_v2]; try exact Hwmod; lia.
        + intros p Hpr. unfold mem_read_slice. f_equal. lia. }
    split.
    - pose proof (gamma_slice_not_bottom le _ M (mk_norm_slice_wf _ _ _ _ _ Hlh1 Hwv) Hg_s) as Hnb.
      unfold mk_norm_slice in Hnb.
      destruct (vou_is_isotropic v); [exact Hnb |].
      replace (sl_modu s_ref <=? 0) with false in Hnb by (symmetry; apply Z.leb_gt; exact Hmr).
      exact Hnb.
    - exact Hg_s. }
  destruct (vou_is_isotropic (sl_val s1) && vou_is_isotropic (sl_val s2)) eqn:Eii.
  - apply andb_true_iff in Eii; destruct Eii as [Hi1 Hi2].
    destruct (Hiso_narrow_sound (sl_val s1) (sl_val s2) Hwv1 Hwv2 Hi1 Hi2
                (fun p Hp => gamma_slice_implies_bit le s1 M p Hws1 Hg1 Hp)
                (fun p Hp => gamma_slice_implies_bit le s2 M p Hws2 Hg2 (ltac:(lia)))) as [Hnb Hg].
    rewrite Hnb. eexists; split; [reflexivity | exact Hg].
  - destruct (((sl_modu s1 =? sl_modu s2) && (abs_rem s1 =? abs_rem s2)) && slice_full_windows s1) eqn:Efull12.
    + rewrite !andb_true_iff, !Z.eqb_eq in Efull12. destruct Efull12 as [[Hmeq Hareq] Hfw1].
      destruct (Hfull_nr s1 (sl_val s1) (sl_val s2) Hws1 eq_refl eq_refl Hfw1 Hwv1 Hwv2) as [Hnb Hg].
      * intros w0 Hmod Hle Hlt.
        destruct (slice_full_windows_spec s1 w0 Hws1 Hfw1 Hmod Hle Hlt) as [Hlo_w Hhi_w].
        destruct (Hg1 w0 Hmod Hle Hlt) as [cw [Hcw Hp]].
        eapply gamma_v_eq_on; [| exact Hcw].
        intros k Hk. unfold mem_read_slice. symmetry. replace k with ((w0 + k) - w0) at 2 by lia. apply Hp; lia.
      * intros w0 Hmod Hle Hlt.
        destruct (slice_full_windows_spec s1 w0 Hws1 Hfw1 Hmod Hle Hlt) as [Hlo_w Hhi_w].
        assert (Hmod2 : w0 mod sl_modu s2 = abs_rem s2) by (rewrite <- Hmeq, <- Hareq; exact Hmod).
        destruct (Hg2 w0 Hmod2 (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Hp]].
        rewrite Hmeq. eapply gamma_v_eq_on; [| exact Hcw].
        intros k Hk. unfold mem_read_slice. symmetry. replace k with ((w0 + k) - w0) at 2 by lia. apply Hp; lia.
      * rewrite Hnb. eexists; split; [reflexivity | exact Hg].
    + destruct (vou_is_isotropic (sl_val s1) && slice_full_windows s2) eqn:Eiso1f.
      * apply andb_true_iff in Eiso1f; destruct Eiso1f as [Hi1 Hfw2].
        destruct (Hfull_nr s2 (sl_val s1) (sl_val s2) Hws2 (eq_sym Hlo) (eq_sym Hhi) Hfw2 Hwv1 Hwv2) as [Hnb Hg].
        -- intros w0 Hmod Hle Hlt.
           destruct (slice_full_windows_spec s2 w0 Hws2 Hfw2 Hmod Hle Hlt) as [Hlo_w Hhi_w].
           rewrite gamma_v_isotropic_iff by exact Hi1.
           intros k Hk. unfold mem_read_slice.
           eapply gamma_slice_implies_bit; [exact Hws1 | exact Hg1 | lia].
        -- intros w0 Hmod Hle Hlt.
           destruct (slice_full_windows_spec s2 w0 Hws2 Hfw2 Hmod Hle Hlt) as [Hlo_w Hhi_w].
           destruct (Hg2 w0 Hmod Hle Hlt) as [cw [Hcw Hp]].
           eapply gamma_v_eq_on; [| exact Hcw].
           intros k Hk. unfold mem_read_slice. symmetry. replace k with ((w0 + k) - w0) at 2 by lia. apply Hp; lia.
        -- rewrite Hnb. eexists; split; [reflexivity | exact Hg].
      * destruct (vou_is_isotropic (sl_val s2) && slice_full_windows s1) eqn:Eiso2f.
        -- apply andb_true_iff in Eiso2f; destruct Eiso2f as [Hi2 Hfw1].
           destruct (Hfull_nr s1 (sl_val s1) (sl_val s2) Hws1 eq_refl eq_refl Hfw1 Hwv1 Hwv2) as [Hnb Hg].
           ++ intros w0 Hmod Hle Hlt.
              destruct (slice_full_windows_spec s1 w0 Hws1 Hfw1 Hmod Hle Hlt) as [Hlo_w Hhi_w].
              destruct (Hg1 w0 Hmod Hle Hlt) as [cw [Hcw Hp]].
              eapply gamma_v_eq_on; [| exact Hcw].
              intros k Hk. unfold mem_read_slice. symmetry. replace k with ((w0 + k) - w0) at 2 by lia. apply Hp; lia.
           ++ intros w0 Hmod Hle Hlt.
              destruct (slice_full_windows_spec s1 w0 Hws1 Hfw1 Hmod Hle Hlt) as [Hlo_w Hhi_w].
              rewrite gamma_v_isotropic_iff by exact Hi2.
              intros k Hk. unfold mem_read_slice.
              eapply gamma_slice_implies_bit; [exact Hws2 | exact Hg2 | lia].
           ++ rewrite Hnb. eexists; split; [reflexivity | exact Hg].
        -- destruct (vou_is_isotropic (sl_val s1)) eqn:Hi1.
           ++ destruct (Hiso_narrow_sound (sl_val s1) (vou_topify (sl_val s2))
                          Hwv1 (vou_topify_wf _ Hwv2) Hi1 (vou_topify_isotropic _)
                          (fun p Hp => gamma_slice_implies_bit le s1 M p Hws1 Hg1 Hp) Htop2) as [Hnb Hg_iso].
              rewrite Hnb.
              destruct (vou_val (vou_narrow (sl_val s1) (vou_topify (sl_val s2))));
                try (eexists; split; [reflexivity | exact Hg_iso]).
              ** eexists; split; [reflexivity |].
                 rewrite Hlo, Hhi. apply gamma_slice_narrow_flags; try assumption; lia.
              ** eexists; split; [reflexivity |].
                 rewrite Hlo, Hhi. apply gamma_slice_narrow_flags; try assumption; lia.
           ++ destruct (vou_is_isotropic (sl_val s2)) eqn:Hi2.
              ** destruct (Hiso_narrow_sound (vou_topify (sl_val s1)) (sl_val s2)
                             (vou_topify_wf _ Hwv1) Hwv2 (vou_topify_isotropic _) Hi2
                             Htop1 (fun p Hp => gamma_slice_implies_bit le s2 M p Hws2 Hg2 (ltac:(lia)))) as [Hnb Hg_iso].
                 rewrite Hnb.
                 destruct (vou_val (vou_narrow (vou_topify (sl_val s1)) (sl_val s2)));
                   try (eexists; split; [reflexivity | exact Hg_iso]);
                   (eexists; split; [reflexivity | apply gamma_slice_narrow_flags; assumption]).
              ** set (w1 := round_down_mod (sl_lo s1) (abs_rem s1) (sl_modu s1)).
                 set (w2 := round_down_mod (sl_lo s2) (abs_rem s2) (sl_modu s2)).
                 destruct ((sl_hi s1 <? w1 + sl_modu s1) && (sl_hi s2 <? w2 + sl_modu s2)) eqn:Esw.
                 --- apply andb_true_iff in Esw; destruct Esw as [Hsw1 Hsw2].
                     apply Z.ltb_lt in Hsw1; apply Z.ltb_lt in Hsw2.
                     set (len := sl_hi s1 - sl_lo s1 + 1).
                     assert (Hlen_pos : 0 < len) by (unfold len; lia).
                     assert (Har1 : 0 <= abs_rem s1 < sl_modu s1) by (apply abs_rem_bounds; exact Hm1).
                     assert (Har2 : 0 <= abs_rem s2 < sl_modu s2) by (apply abs_rem_bounds; exact Hm2).
                     assert (Hw1_le : w1 <= sl_lo s1) by (apply round_down_mod_le; exact Hm1).
                     assert (Hw1_gt : sl_lo s1 - sl_modu s1 < w1) by (apply round_down_mod_gt; exact Hm1).
                     assert (Hw1_mod : w1 mod sl_modu s1 = abs_rem s1) by (apply round_down_mod_mod; assumption).
                     assert (Hw2_le : w2 <= sl_lo s2) by (apply round_down_mod_le; exact Hm2).
                     assert (Hw2_gt : sl_lo s2 - sl_modu s2 < w2) by (apply round_down_mod_gt; exact Hm2).
                     assert (Hw2_mod : w2 mod sl_modu s2 = abs_rem s2) by (apply round_down_mod_mod; assumption).
                     destruct (Hg1 w1 Hw1_mod (ltac:(lia)) (ltac:(lia))) as [cw1 [Hcw1 Hp1]].
                     destruct (Hg2 w2 Hw2_mod (ltac:(lia)) (ltac:(lia))) as [cw2 [Hcw2 Hp2]].
                     set (e1 := vou_extract_bits le (sl_lo s1 - w1) (sl_hi s1 - w1) (sl_modu s1) (sl_val s1)).
                     set (e2 := vou_extract_bits le (sl_lo s2 - w2) (sl_hi s2 - w2) (sl_modu s2) (sl_val s2)).
                     assert (Hge1 : gamma_v le len e1 (mem_read_slice M (sl_lo s1))).
                     { apply gamma_v_eq_on with (cw1 := cword_slice cw1 (sl_lo s1 - w1)).
                       - intros k Hk. unfold cword_slice, mem_read_slice. symmetry.
                         replace (sl_lo s1 - w1 + k) with ((sl_lo s1 + k) - w1) by lia.
                         apply Hp1; unfold len in Hk; lia.
                       - replace len with ((sl_hi s1 - w1) - (sl_lo s1 - w1) + 1) by (unfold len; lia).
                         apply vou_extract_bits_sound; try assumption; lia. }
                     assert (Hge2 : gamma_v le len e2 (mem_read_slice M (sl_lo s1))).
                     { apply gamma_v_eq_on with (cw1 := cword_slice cw2 (sl_lo s2 - w2)).
                       - intros k Hk. unfold cword_slice, mem_read_slice. symmetry.
                         replace (sl_lo s2 - w2 + k) with ((sl_lo s1 + k) - w2) by lia.
                         apply Hp2; unfold len in Hk; lia.
                       - replace len with ((sl_hi s2 - w2) - (sl_lo s2 - w2) + 1) by (unfold len; lia).
                         apply vou_extract_bits_sound; try assumption; lia. }
                     set (v := vou_narrow_reinterpret le len e1 e2).
                     assert (Hgv : gamma_v le len v (mem_read_slice M (sl_lo s1)))
                       by (apply vou_narrow_reinterpret_sound; [apply vou_extract_bits_wf; exact Hwv1 | apply vou_extract_bits_wf; exact Hwv2 | exact Hlen_pos | exact Hge1 | exact Hge2]).
                     assert (Hnb : vou_is_bottom v = false).
                     { destruct (vou_is_bottom v) eqn:Hb; [exfalso; exact (vou_is_bottom_empty _ le len _ Hlen_pos Hb Hgv) | reflexivity]. }
                     rewrite Hnb. eexists; split; [reflexivity |].
                     unfold mk_norm_slice.
                     destruct (vou_is_isotropic v) eqn:Eiv.
                     { apply gamma_slice_isotropic_iff.
                       - unfold wf_slice; simpl.
                         split; [exact Hlh1 | split; [lia | split; [lia | split; [apply vou_narrow_reinterpret_wf; apply vou_extract_bits_wf; assumption | intros _; split; reflexivity]]]].
                       - exact Eiv.
                       - simpl. intros p Hp.
                         pose proof (gamma_v_implies_bits le len v (mem_read_slice M (sl_lo s1)) (p - sl_lo s1) Hgv (ltac:(unfold len; lia))) as Hbp.
                         unfold mem_read_slice in Hbp. replace (sl_lo s1 + (p - sl_lo s1)) with p in Hbp by lia. exact Hbp. }
                     replace (len <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hlen_pos).
                     rewrite Z.mod_0_l by lia.
                     intros w0 Hwmod Hwle Hwlt. unfold abs_rem in Hwmod; simpl in *.
                     rewrite Z.add_0_r in Hwmod.
                     assert (Hdiff : (w0 - sl_lo s1) mod len = 0).
                     { rewrite Zminus_mod, Hwmod. replace (sl_lo s1 mod len - sl_lo s1 mod len) with 0 by lia. apply Z.mod_0_l; lia. }
                     pose proof (Z.div_mod (w0 - sl_lo s1) len (ltac:(lia))) as Hdm.
                     rewrite Hdiff, Z.add_0_r in Hdm.
                     set (q := (w0 - sl_lo s1) / len) in *.
                     assert (Hq0 : q = 0) by (destruct (Z_le_gt_dec 1 q); [nia | destruct (Z_le_gt_dec q (-1)); nia]).
                     assert (Hw0_eq : w0 = sl_lo s1) by (unfold len in *; nia).
                     clear Hdm Hq0 q. subst w0.
                     exists (mem_read_slice M (sl_lo s1)). split; [exact Hgv |].
                     intros p Hpr. unfold mem_read_slice. f_equal. lia.
                 --- eexists; split; [reflexivity | apply gamma_slice_narrow_flags; assumption].
Qed.

Theorem om_narrow_reinterpret_wf : forall le m1 m2 m',
  wf_offsetmap m1 -> wf_offsetmap m2 ->
  om_narrow_reinterpret le m1 m2 = Value m' ->
  wf_offsetmap m'.
Proof.
  intros le m1 m2 m' Hw1 Hw2 Heq.
  exact (proj1 (sweep2_ob_wf_gen (slice_narrow_reinterpret le) (length m1 + length m2) 0 m1 m2 m'
                  (slice_narrow_reinterpret_wf le) (Nat.le_refl _) (wf_slices_from_raw 0 m1 Hw1)
                  (wf_slices_from_raw 0 m2 Hw2) Heq)).
Qed.

Theorem om_narrow_reinterpret_size : forall le m1 m2 m',
  wf_offsetmap m1 -> wf_offsetmap m2 ->
  om_narrow_reinterpret le m1 m2 = Value m' ->
  om_size m' = om_size m1.
Proof.
  intros le m1 m2 m' Hw1 Hw2 Heq.
  unfold om_size.
  pose proof (proj2 (proj2 (sweep2_ob_wf_gen (slice_narrow_reinterpret le) (length m1 + length m2) 0 m1 m2 m'
                              (slice_narrow_reinterpret_wf le) (Nat.le_refl _) (wf_slices_from_raw 0 m1 Hw1)
                              (wf_slices_from_raw 0 m2 Hw2) Heq))) as Hhi.
  lia.
Qed.

Theorem om_narrow_reinterpret_sound : forall le m1 m2 M,
  wf_offsetmap m1 -> wf_offsetmap m2 -> om_size m1 = om_size m2 ->
  gamma_offsetmap le m1 M -> gamma_offsetmap le m2 M ->
  exists m', om_narrow_reinterpret le m1 m2 = Value m' /\ gamma_offsetmap le m' M.
Proof.
  intros le m1 m2 M Hw1 Hw2 Hsz Hg1 Hg2.
  assert (Hne : m1 = [] <-> m2 = []).
  { rewrite !wf_offsetmap_empty_iff_size_0 by assumption. lia. }
  unfold om_size in Hsz.
  apply (sweep2_ob_sound_gen (slice_narrow_reinterpret le) le M (length m1 + length m2) 0 m1 m2
           (slice_narrow_reinterpret_wf le) (fun s1 s2 => slice_narrow_reinterpret_sound le s1 s2 M)
           (Nat.le_refl _) (wf_slices_from_raw 0 m1 Hw1) (wf_slices_from_raw 0 m2 Hw2)
           Hne (ltac:(lia)) Hg1 Hg2).
Qed.

(** ========================================================================= *)
(** 5. Map on values: om_map_on_values                                        *)
(** ========================================================================= *)

Fixpoint om_map_on_values (f : v_or_uninit -> v_or_uninit) (m : offsetmap) : offsetmap :=
  match m with
  | [] => []
  | s :: tl =>
      cons_coalesce
        (mk_norm_slice (sl_lo s) (sl_hi s) (sl_rem s) (sl_modu s) (f (sl_val s)))
        (om_map_on_values f tl)
  end.

Lemma om_map_on_values_wf_from : forall f start m,
  (forall v, wf_vou v -> wf_vou (f v)) ->
  raw_wf_from start m ->
  wf_slices_from start (om_map_on_values f m) /\
  (om_map_on_values f m = [] <-> m = []) /\
  om_last_hi (om_map_on_values f m) = om_last_hi m.
Proof.
  intros f start m Hf. revert start.
  induction m as [| s tl IH]; intros start Hw; simpl.
  - repeat split; try exact I; tauto.
  - destruct Hw as (Hws & Hlo & Hrt).
    destruct (IH (sl_hi s + 1) Hrt) as (Hwrec & Hnerec & Hszrec).
    destruct Hws as (Hlh & Hm & Hr & Hwv & Hiso).
    set (s' := mk_norm_slice (sl_lo s) (sl_hi s) (sl_rem s) (sl_modu s) (f (sl_val s))).
    assert (Hws' : wf_slice s') by (apply mk_norm_slice_wf; [exact Hlh | apply Hf; exact Hwv]).
    assert (Hlos' : sl_lo s' = sl_lo s) by apply mk_norm_slice_lo.
    assert (Hhis' : sl_hi s' = sl_hi s) by apply mk_norm_slice_hi.
    split; [rewrite <- Hlo, <- Hlos'; apply cons_coalesce_wf; [exact Hws' | rewrite Hhis'; exact Hwrec] |].
    split.
    + split; [| discriminate].
      intro Hc. unfold cons_coalesce in Hc.
      destruct (om_map_on_values f tl) as [| a b]; [discriminate |].
      destruct ((sl_hi s' + 1 =? sl_lo a) && slices_can_coalesce s' a); discriminate.
    + rewrite cons_coalesce_last_hi by (rewrite Hhis'; exact Hwrec).
      destruct (om_map_on_values f tl) as [| a b] eqn:Erec.
      * assert (tl = []) by (apply Hnerec; reflexivity). subst tl. simpl. exact Hhis'.
      * rewrite Hszrec.
        destruct tl as [| ? ?]; [exfalso; assert (a :: b = []) by (apply Hnerec; reflexivity); discriminate | reflexivity].
Qed.

Theorem om_map_on_values_wf : forall f m,
  (forall v, wf_vou v -> wf_vou (f v)) ->
  wf_offsetmap m ->
  wf_offsetmap (om_map_on_values f m).
Proof.
  intros f m Hf Hw.
  exact (proj1 (om_map_on_values_wf_from f 0 m Hf (wf_slices_from_raw 0 m Hw))).
Qed.

Theorem om_map_on_values_size : forall f m,
  (forall v, wf_vou v -> wf_vou (f v)) ->
  wf_offsetmap m ->
  om_size (om_map_on_values f m) = om_size m.
Proof.
  intros f m Hf Hw. unfold om_size.
  pose proof (proj2 (proj2 (om_map_on_values_wf_from f 0 m Hf (wf_slices_from_raw 0 m Hw)))) as Hhi.
  lia.
Qed.

Theorem om_map_on_values_sound : forall le f m M,
  (forall v, wf_vou v -> wf_vou (f v)) ->
  (forall w v cw, 0 < w -> wf_vou v -> gamma_v le w v cw -> gamma_v le w (f v) cw) ->
  wf_offsetmap m ->
  gamma_offsetmap le m M ->
  gamma_offsetmap le (om_map_on_values f m) M.
Proof.
  intros le f m M Hfw Hfs Hw Hg.
  assert (Haux : forall start l, raw_wf_from start l -> gamma_offsetmap le l M ->
    gamma_offsetmap le (om_map_on_values f l) M).
  { intros start l. revert start.
    induction l as [| s tl IH]; intros start Hwl Hgl; simpl; [constructor |].
    destruct Hwl as (Hws & Hlo & Hrt).
    inversion Hgl as [| ? ? Hgs Hgtl]; subst.
    destruct Hws as (Hlh & Hm & Hr & Hwv & Hiso).
    set (s' := mk_norm_slice (sl_lo s) (sl_hi s) (sl_rem s) (sl_modu s) (f (sl_val s))).
    assert (Hws' : wf_slice s') by (apply mk_norm_slice_wf; [exact Hlh | apply Hfw; exact Hwv]).
    assert (Hhis' : sl_hi s' = sl_hi s) by apply mk_norm_slice_hi.
    destruct (om_map_on_values_wf_from f (sl_hi s + 1) tl Hfw Hrt) as (Hwrec & _).
    apply cons_coalesce_gamma_iff; [exact Hws' | rewrite Hhis'; exact Hwrec |].
    split; [| apply IH with (sl_hi s + 1); assumption].
    unfold s', mk_norm_slice.
    destruct (vou_is_isotropic (f (sl_val s))) eqn:Eif.
    - apply gamma_slice_isotropic_iff.
      + unfold wf_slice; simpl.
        split; [exact Hlh | split; [lia | split; [lia | split; [apply Hfw; exact Hwv | intros _; split; reflexivity]]]].
      + exact Eif.
      + simpl. intros p Hp.
        set (w0 := round_down_mod p (abs_rem s) (sl_modu s)).
        assert (Har : 0 <= abs_rem s < sl_modu s) by (apply abs_rem_bounds; exact Hm).
        assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hm).
        assert (Hw0_gt : p - sl_modu s < w0) by (apply round_down_mod_gt; exact Hm).
        assert (Hw0_mod : w0 mod sl_modu s = abs_rem s) by (apply round_down_mod_mod; assumption).
        destruct (Hgs w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Heq]].
        pose proof (Hfs (sl_modu s) (sl_val s) cw Hm Hwv Hcw) as Hcwf.
        rewrite Heq by lia. eapply gamma_v_implies_bits; [exact Hcwf | lia].
    - replace (sl_modu s <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hm).
      rewrite Z.mod_small by exact Hr.
      intros w0 Hwmod Hwle Hwlt. unfold abs_rem in Hwmod; simpl in *.
      destruct (Hgs w0 Hwmod Hwle Hwlt) as [cw [Hcw Hp]].
      exists cw. split; [apply Hfs; assumption | exact Hp]. }
  apply Haux with 0; [apply wf_slices_from_raw; exact Hw | exact Hg].
Qed.
