From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import
  BitVal IntIntervals TrOffset VOrUninit VOrUninitFlags
  IntIntervalsExt OffsetmapParam OffsetmapParamOps.
Import ListNotations.
Open Scope Z_scope.

(** Concrete instantiation of the Option B parametric slice/node algebra
    ([OffsetmapParam], [OffsetmapParamOps]) for [VOrUninit.v_or_uninit],
    plus formal refutation of the residual boundary-straddling weak isotropic
    write shortcut in Frama-C [offsetmap.ml:1686]. *)

(** ========================================================================= *)
(** 1. Concrete [v_ops v_or_uninit] and [v_sem v_or_uninit]                   *)
(** ========================================================================= *)

Definition vou_v_ops : v_ops v_or_uninit := {|
  vop_equal                := vou_eqb;
  vop_is_isotropic         := vou_is_isotropic;
  vop_cardinal_zero_or_one := vou_cardinal_zero_or_one;
  vop_is_included          := vou_is_included;
  vop_join                 := vou_join;
  vop_topify               := vou_topify;
  vop_anisotropic_cast     := vou_anisotropic_cast;
  vop_extract_bits         := fun start stop size v => vou_extract_bits true start stop size v;
  vop_shift_bits           := fun off _sz v => vou_shift_bits off v;
  vop_merge_distinct_bits  := vou_merge_distinct_bits;
  vop_merge_neutral        := vou_merge_neutral_element
|}.

Definition vou_gamma_out (cb le : bool) (w : Z) (v : v_or_uninit) (cw : cword) : Prop :=
  if cb then gamma_v_conflated le w v cw else gamma_v le w v cw.

Definition vou_gamma_masked (cb le : bool) (w : Z) (P : Z -> bool) (v : v_or_uninit) (cw : cword) : Prop :=
  (vou_val v = VBot -> exists k, 0 <= k < w /\ P k = true) /\
  (if cb then gamma_v_masked_conflated le w P v cw else gamma_v_masked le w P v cw).

Definition vou_v_sem : v_sem v_or_uninit := {|
  vs_wf           := wf_vou;
  vs_gamma_bit    := gamma_bit;
  vs_gamma        := gamma_v;
  vs_gamma_out    := vou_gamma_out;
  vs_gamma_masked := vou_gamma_masked
|}.

(** ========================================================================= *)
(** 2. Helper lemmas for [v_sem_laws vou_v_ops vou_v_sem]                     *)
(** ========================================================================= *)

Lemma gamma_v_masked_eq_on_P : forall le w P1 P2 v cw1 cw2,
  (forall k, 0 <= k < w -> P1 k = P2 k) ->
  cword_eq_on w cw1 cw2 ->
  gamma_v_masked le w P1 v cw1 ->
  gamma_v_masked le w P2 v cw2.
Proof.
  intros le w P1 P2 [f [| | lo hi r m |]] cw1 cw2 HP Hcw H; simpl in *.
  - destruct H as [Hin Hout]. split; intros k Hk Hp.
    + rewrite <- Hcw by exact Hk. apply Hin; [exact Hk | rewrite HP by exact Hk; exact Hp].
    + rewrite <- Hcw by exact Hk. apply Hout; [exact Hk | rewrite HP by exact Hk; exact Hp].
  - destruct H as [Hin Hout]. split; intros k Hk Hp.
    + rewrite <- Hcw by exact Hk. apply Hin; [exact Hk | rewrite HP by exact Hk; exact Hp].
    + rewrite <- Hcw by exact Hk. apply Hout; [exact Hk | rewrite HP by exact Hk; exact Hp].
  - destruct H as (n & Hn & Hrng & Hout & Hin).
    exists n. split; [exact Hn | split; [exact Hrng | split]]; intros k Hk Hp.
    + rewrite <- Hcw by exact Hk. apply Hout; [exact Hk | rewrite HP by exact Hk; exact Hp].
    + rewrite <- Hcw by exact Hk. apply Hin; [exact Hk | rewrite HP by exact Hk; exact Hp].
  - destruct H as [Hin Hout]. split; intros k Hk Hp.
    + rewrite <- Hcw by exact Hk. apply Hin; [exact Hk | rewrite HP by exact Hk; exact Hp].
    + rewrite <- Hcw by exact Hk. apply Hout; [exact Hk | rewrite HP by exact Hk; exact Hp].
Qed.

Lemma gamma_v_masked_conflated_eq_on_P : forall le w P1 P2 v cw1 cw2,
  (forall k, 0 <= k < w -> P1 k = P2 k) ->
  cword_eq_on w cw1 cw2 ->
  gamma_v_masked_conflated le w P1 v cw1 ->
  gamma_v_masked_conflated le w P2 v cw2.
Proof.
  intros le w P1 P2 v cw1 cw2 HP Hcw [Hout Hmain].
  assert (Hu : cword_has_uninit w cw1 <-> cword_has_uninit w cw2).
  { split; intros [k [Hk Hc]]; exists k; split; try exact Hk;
      [rewrite <- Hcw by exact Hk | rewrite Hcw by exact Hk]; exact Hc. }
  assert (He : cword_has_esc w cw1 <-> cword_has_esc w cw2).
  { split; intros [k [Hk Hc]]; exists k; split; try exact Hk;
      [rewrite <- Hcw by exact Hk | rewrite Hcw by exact Hk]; exact Hc. }
  split.
  - intros k Hk Hp. rewrite <- Hcw by exact Hk. apply Hout; [exact Hk | rewrite HP by exact Hk; exact Hp].
  - destruct Hmain as [(Hu1 & Hi & Hesc) | [(He1 & Hesc & Hiu) | Hgm]].
    + left. repeat split; [apply Hu; exact Hu1 | exact Hi | intro; apply Hesc; apply He; assumption].
    + right; left. repeat split; [apply He; exact He1 | exact Hesc | intro; apply Hiu; apply Hu; assumption].
    + right; right. eapply gamma_v_masked_eq_on_P; eassumption.
Qed.

(** Canonical [wf_vou_canon]: forbids unnormalized [VInt (Some 0) (Some 0)],
    which every [mk_v_int] / [vou_*] constructor maintains, ensuring strict
    transitivity of [vou_is_included]. *)

Definition wf_v_scalar_canon (s : v_scalar) : Prop :=
  wf_v_scalar s /\
  match s with
  | VInt (Some a) (Some b) _ _ => ~ (a = 0 /\ b = 0)
  | _ => True
  end.

Definition wf_vou_canon (v : v_or_uninit) : Prop :=
  wf_v_scalar_canon (vou_val v).

Lemma mk_v_int_canon : forall lo hi rem modu,
  wf_ival_in (IRange lo hi rem modu) ->
  wf_v_scalar_canon (mk_v_int lo hi rem modu).
Proof.
  intros [a|] [b|] rem modu Hwf; unfold mk_v_int; simpl in *;
    try (split; [exact Hwf | exact I]).
  - destruct ((a =? 0) && (b =? 0)) eqn:Ez; [split; exact I |].
    split; [exact Hwf |].
    intros [-> ->]. simpl in Ez. discriminate.
  - destruct (modu =? 1); split; try exact I; exact Hwf.
Qed.

Lemma v_scalar_is_included_trans_canon : forall s1 s2 s3,
  wf_v_scalar_canon s1 -> wf_v_scalar_canon s2 -> wf_v_scalar_canon s3 ->
  v_scalar_is_included s1 s2 = true ->
  v_scalar_is_included s2 s3 = true ->
  v_scalar_is_included s1 s3 = true.
Proof.
  intros [| | lo1 hi1 r1 m1 |] [| | lo2 hi2 r2 m2 |] [| | lo3 hi3 r3 m3 |]
    [Hw1 Hc1] [Hw2 Hc2] [Hw3 Hc3] H12 H23; simpl in *; try reflexivity; try discriminate; try assumption.
  - (* VZero <= VInt2 <= VInt3 *)
    rewrite !andb_true_iff in H12; rewrite !andb_true_iff in H23; rewrite !andb_true_iff.
    destruct H12 as [[Hl2 Hh2] Hr2].
    destruct H23 as [[[Hl23 Hh23] Hm23] Hr23].
    apply Z.eqb_eq in Hr2; apply Z.eqb_eq in Hm23; apply Z.eqb_eq in Hr23.
    destruct Hw2 as (Hm2 & _); destruct Hw3 as (Hm3 & _).
    repeat split.
    + destruct lo2 as [a2|], lo3 as [a3|]; simpl in *; try reflexivity; try discriminate.
      apply Z.leb_le in Hl2; apply Z.leb_le in Hl23; apply Z.leb_le; lia.
    + destruct hi2 as [b2|], hi3 as [b3|]; simpl in *; try reflexivity; try discriminate.
      apply Z.leb_le in Hh2; apply Z.leb_le in Hh23; apply Z.leb_le; lia.
    + apply Z.eqb_eq. rewrite <- Hr23, Hr2, Z.mod_0_l by lia. reflexivity.
  - (* VInt1 <= VZero <= VInt3: impossible under Hc1! *)
    destruct lo1 as [a1|], hi1 as [b1|]; try discriminate.
    apply andb_true_iff in H12; destruct H12 as [Ha Hb]; apply Z.eqb_eq in Ha; apply Z.eqb_eq in Hb.
    exfalso; apply Hc1; split; assumption.
  - (* VInt1 <= VInt2 <= VZero: impossible under Hc2! *)
    destruct lo2 as [a2|], hi2 as [b2|]; try discriminate.
    apply andb_true_iff in H23; destruct H23 as [Ha Hb]; apply Z.eqb_eq in Ha; apply Z.eqb_eq in Hb.
    exfalso; apply Hc2; split; assumption.
  - (* VInt1 <= VInt2 <= VInt3 *)
    rewrite !andb_true_iff in H12; rewrite !andb_true_iff in H23; rewrite !andb_true_iff.
    destruct H12 as [[[Hl12 Hh12] Hm12] Hr12].
    destruct H23 as [[[Hl23 Hh23] Hm23] Hr23].
    apply Z.eqb_eq in Hm12; apply Z.eqb_eq in Hr12; apply Z.eqb_eq in Hm23; apply Z.eqb_eq in Hr23.
    destruct Hw1 as (Hm1 & _); destruct Hw2 as (Hm2 & _); destruct Hw3 as (Hm3 & _).
    repeat split.
    + destruct lo1 as [a1|], lo2 as [a2|], lo3 as [a3|]; simpl in *; try reflexivity; try discriminate.
      apply Z.leb_le in Hl12; apply Z.leb_le in Hl23; apply Z.leb_le; lia.
    + destruct hi1 as [b1|], hi2 as [b2|], hi3 as [b3|]; simpl in *; try reflexivity; try discriminate.
      apply Z.leb_le in Hh12; apply Z.leb_le in Hh23; apply Z.leb_le; lia.
    + apply Z.eqb_eq.
      assert (Hm1_eq : m1 = (m1 / m2) * m2) by (pose proof (Z.div_mod m1 m2 (ltac:(lia))); lia).
      assert (Hm2_eq : m2 = (m2 / m3) * m3) by (pose proof (Z.div_mod m2 m3 (ltac:(lia))); lia).
      rewrite Hm1_eq. rewrite Hm2_eq at 2.
      replace ((m1 / m2) * ((m2 / m3) * m3)) with (((m1 / m2) * (m2 / m3)) * m3) by lia.
      apply Z_mod_mult.
    + apply Z.eqb_eq.
      rewrite <- Hr23.
      assert (Hr1_eq : r1 = (r1 / m2) * m2 + r2).
      { pose proof (Z.div_mod r1 m2 (ltac:(lia))). lia. }
      assert (Hm2_eq : m2 = (m2 / m3) * m3) by (pose proof (Z.div_mod m2 m3 (ltac:(lia))); lia).
      rewrite Hr1_eq. rewrite Hm2_eq at 2.
      replace ((r1 / m2) * ((m2 / m3) * m3) + r2) with (r2 + ((r1 / m2) * (m2 / m3)) * m3) by lia.
      apply Z.mod_add; lia.
Qed.

Lemma vou_is_included_trans_canon : forall v1 v2 v3,
  wf_vou_canon v1 -> wf_vou_canon v2 -> wf_vou_canon v3 ->
  vou_is_included v1 v2 = true ->
  vou_is_included v2 v3 = true ->
  vou_is_included v1 v3 = true.
Proof.
  intros [f1 s1] [f2 s2] [f3 s3] H1 H2 H3 H12 H23.
  unfold vou_is_included in *.
  destruct (vou_is_bottom (mk_vou f1 s1)) eqn:Hb1; [reflexivity |].
  destruct (vou_is_bottom (mk_vou f2 s2)) eqn:Hb2.
  - apply vou_is_bottom_spec in Hb2; simpl in Hb2; destruct Hb2 as (Hi2 & He2 & ->).
    rewrite !andb_true_iff in H12; destruct H12 as [[Hfi Hfe] Hs12].
    simpl in Hfi, Hfe, Hs12. rewrite Hi2 in Hfi. rewrite He2 in Hfe.
    destruct f1 as [[] []]; destruct s1; simpl in *; try discriminate.
  - rewrite !andb_true_iff in H12; rewrite !andb_true_iff in H23; rewrite !andb_true_iff.
    destruct H12 as [[Hi12 He12] Hs12].
    destruct H23 as [[Hi23 He23] Hs23].
    split; [split |].
    + simpl in *. destruct (v_init f1), (v_init f2), (v_init f3); simpl in *; try reflexivity; discriminate.
    + simpl in *. destruct (v_esc f1), (v_esc f2), (v_esc f3); simpl in *; try reflexivity; discriminate.
    + exact (v_scalar_is_included_trans_canon s1 s2 s3 H1 H2 H3 Hs12 Hs23).
Qed.

Lemma vou_extract_bits_endian_eq : forall le start stop modu v,
  0 <= start -> start <= stop -> stop < modu ->
  let '(es, ee) := om_extract_bits_bounds le start stop modu in
  vou_extract_bits true es ee modu v = vou_extract_bits le start stop modu v.
Proof.
  intros [] start stop modu [f [| | [a|] [b|] r m |]] Hs Hss Hm;
    unfold om_extract_bits_bounds, vou_extract_bits; simpl; try reflexivity.
  all: replace ((modu - 1 - stop <? 0) || (modu - 1 - start <? modu - 1 - stop) || (modu <=? modu - 1 - start)) with false
         by (symmetry; apply orb_false_iff; split; [apply orb_false_iff; split |];
             first [apply Z.ltb_ge; lia | apply Z.leb_gt; lia]);
       replace ((start <? 0) || (stop <? start) || (modu <=? stop)) with false
         by (symmetry; apply orb_false_iff; split; [apply orb_false_iff; split |];
             first [apply Z.ltb_ge; lia | apply Z.leb_gt; lia]);
       replace (modu - 1 - start - (modu - 1 - stop) + 1) with (stop - start + 1) by lia;
       unfold extract_shift; reflexivity.
Qed.

Lemma mk_v_int_canon_part : forall lo hi rem modu,
  match mk_v_int lo hi rem modu with
  | VInt (Some a) (Some b) _ _ => ~ (a = 0 /\ b = 0)
  | _ => True
  end.
Proof.
  intros [a|] [b|] rem modu; unfold mk_v_int; simpl; try exact I.
  - destruct ((a =? 0) && (b =? 0)) eqn:Ez; [exact I | intros [-> ->]; discriminate].
  - destruct (modu =? 1); exact I.
Qed.

Lemma vou_v_sem_canon_join_wf : forall v1 v2,
  wf_vou_canon v1 -> wf_vou_canon v2 -> wf_vou_canon (vou_join v1 v2).
Proof.
  intros [f1 s1] [f2 s2] [Hw1 Hc1] [Hw2 Hc2].
  unfold wf_vou_canon.
  split; [apply vou_join_wf; assumption |].
  unfold vou_join.
  destruct (vou_is_bottom (mk_vou f1 s1)); [exact Hc2 |].
  destruct (vou_is_bottom (mk_vou f2 s2)); [exact Hc1 |].
  simpl.
  destruct s1 as [| | lo1 hi1 r1 m1 |]; destruct s2 as [| | lo2 hi2 r2 m2 |]; simpl; try exact I;
    try exact Hc1; try exact Hc2; unfold v_int_join; apply mk_v_int_canon_part.
Qed.

Lemma vou_v_sem_canon_extract_wf : forall le start stop size v,
  wf_vou_canon v -> wf_vou_canon (vou_extract_bits le start stop size v).
Proof.
  intros le start stop size [f s] [Hw Hc].
  split; [apply vou_extract_bits_wf; exact Hw |].
  unfold vou_extract_bits; simpl.
  destruct s as [| | [a|] [b|] r m |]; try exact I.
  all: destruct ((start <? 0) || (stop <? start) || (size <=? stop)); try exact I.
  - destruct ((extract_shift le start stop size =? 0) && (0 <=? a) && (b <? 2 ^ (stop - start + 1)));
      [apply mk_v_int_canon_part |].
    destruct (Z.shiftr a (extract_shift le start stop size) / 2 ^ (stop - start + 1) =?
              Z.shiftr b (extract_shift le start stop size) / 2 ^ (stop - start + 1));
      apply mk_v_int_canon_part.
  - apply mk_v_int_canon_part.
  - apply mk_v_int_canon_part.
  - apply mk_v_int_canon_part.
Qed.

Lemma vou_v_sem_canon_shift_wf : forall sh v,
  wf_vou_canon v -> wf_vou_canon (vou_shift_bits sh v).
Proof.
  intros sh [f s] [Hw Hc].
  split; [apply vou_shift_bits_wf; exact Hw |].
  unfold vou_shift_bits; simpl.
  destruct (sh <? 0); [destruct s; exact I |].
  destruct (sh =? 0); [exact Hc |].
  destruct s as [| | lo hi r m |]; simpl; try exact I.
  apply mk_v_int_canon_part.
Qed.

Lemma vou_v_sem_canon_merge_wf : forall cb v1 v2,
  wf_vou_canon v1 -> wf_vou_canon v2 -> wf_vou_canon (vou_merge_distinct_bits cb v1 v2).
Proof.
  intros cb [f1 s1] [f2 s2] [Hw1 Hc1] [Hw2 Hc2].
  split; [apply vou_merge_distinct_bits_wf; assumption |].
  unfold vou_merge_distinct_bits.
  destruct (vou_is_bottom (mk_vou f1 s1) || vou_is_bottom (mk_vou f2 s2)); [exact I |].
  simpl.
  destruct s1 as [| | [a1|] hi1 r1 m1 |]; destruct s2 as [| | [a2|] hi2 r2 m2 |];
    simpl; try exact I; try (destruct cb; exact I || assumption); try exact Hc1; try exact Hc2.
  destruct ((0 <=? a1) && (0 <=? a2)); [apply mk_v_int_canon_part | exact I].
Qed.

Definition vou_v_sem_canon : v_sem v_or_uninit := {|
  vs_wf           := wf_vou_canon;
  vs_gamma_bit    := gamma_bit;
  vs_gamma        := gamma_v;
  vs_gamma_out    := vou_gamma_out;
  vs_gamma_masked := vou_gamma_masked
|}.

Theorem vou_v_sem_canon_laws : v_sem_laws vou_v_ops vou_v_sem_canon.
Proof.
  constructor; simpl.
  - exact gamma_v_eq_on.
  - intros [] le w v cw1 cw2 Heq H; [eapply gamma_v_conflated_eq_on | eapply gamma_v_eq_on]; eassumption.
  - intros [] le w P1 P2 v cw1 cw2 HP Hcw [Hbot Hgm]; split.
    + intro Hv. destruct (Hbot Hv) as [k [Hk Hpk]]. exists k. rewrite <- HP by exact Hk. split; assumption.
    + eapply gamma_v_masked_conflated_eq_on_P; eassumption.
    + intro Hv. destruct (Hbot Hv) as [k [Hk Hpk]]. exists k. rewrite <- HP by exact Hk. split; assumption.
    + eapply gamma_v_masked_eq_on_P; eassumption.
  - intros v1 v2 Heq le w cw. apply vou_eqb_iff in Heq. subst. reflexivity.
  - intros v Hiso le w cw. apply gamma_v_isotropic_iff; exact Hiso.
  - exact gamma_v_implies_bits.
  - intros v le w cw1 cw2 [Hw _] Hw0 Hc H1 H2. eapply vou_cardinal_zero_or_one_spec; eassumption.
  - intros v [Hw _]. apply vou_is_included_refl; exact Hw.
  - exact vou_is_included_trans_canon.
  - intros le w v1 v2 cw [Hw1 _] [Hw2 _] Hw0 Hinc Hg1. exact (vou_is_included_sound le w v1 v2 cw Hw1 Hw2 Hw0 Hinc Hg1).
  - exact vou_v_sem_canon_join_wf.
  - intros le w v1 v2 cw [Hw1 _] [Hw2 _] Hw0 Hg1. apply vou_join_sound_l; assumption.
  - intros le w v1 v2 cw [Hw1 _] [Hw2 _] Hw0 Hg2. apply vou_join_sound_r; assumption.
  - intros [f s] [Hw _]. split; [apply vou_topify_wf; exact Hw | destruct s; exact I].
  - exact vou_topify_isotropic.
  - exact vou_topify_sound.
  - intros sz v [Hw Hc]. split; [apply vou_anisotropic_cast_wf; exact Hw |].
    unfold vou_anisotropic_cast. destruct (vou_is_isotropic v); [exact Hc |].
    destruct (sz <=? 0); [destruct v as [f [| | |]]; exact I | exact Hc].
  - exact vou_anisotropic_cast_sound.
  - split; exact I.
  - intros [] le w; split; [discriminate | apply gamma_v_masked_to_conflated; apply gamma_v_masked_neutral
                           | discriminate | apply gamma_v_masked_neutral].
  - intros [] le w P v cw Hfull [_ Hgm]; [eapply gamma_v_masked_conflated_full | eapply gamma_v_masked_full]; eassumption.
  - intros cb le a len w v acc Hwv Hwacc _ _ _ _.
    apply vou_v_sem_canon_merge_wf; [apply vou_v_sem_canon_shift_wf; exact Hwv | exact Hwacc].
  - (* vsl_stitch_iso_sound *)
    intros cb le a b w P v acc cw_acc cw_src [Hwv Hcv] [Hwacc Hcacc] Hiso Ha Hab Hb Hmask [Hacc_bot Hacc_gm] Hsrc.
    assert (Hsh_eq : om_merge_bits_offset le a (b - a + 1) w = place_shift le a b w)
      by (destruct le; unfold om_merge_bits_offset, place_shift; lia).
    rewrite Hsh_eq.
    assert (Hplace : gamma_v_masked le w (fun k => (a <=? k) && (k <=? b))
                       (vou_shift_bits (place_shift le a b w) v) (cword_place a b cw_src)).
    { apply gamma_v_masked_place; try assumption; [destruct v as [f [| | |]]; simpl in Hiso; try discriminate; exact I |].
      apply gamma_v_isotropic_iff; [exact Hiso | exact Hsrc]. }
    assert (Hcomm_mask : forall k, 0 <= k < w -> ((a <=? k) && (k <=? b)) || P k = mask_or_range P a b k)
      by (intros k _; unfold mask_or_range; apply orb_comm).
    assert (Hcomm_cw : cword_eq_on w (cword_merge (cword_place a b cw_src) cw_acc)
                                     (cword_merge cw_acc (cword_place a b cw_src)))
      by (intros k _; unfold cword_merge; apply cbit_merge_comm).
    assert (Hdisj : forall k, 0 <= k < w -> (a <=? k) && (k <=? b) = true -> P k = false).
    { intros k Hk Habk. apply andb_true_iff in Habk; destruct Habk as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
      apply Hmask; lia. }
    assert (Hne1 : exists k, 0 <= k < w /\ (a <=? k) && (k <=? b) = true).
    { exists a. split; [lia | apply andb_true_iff; split; apply Z.leb_le; lia]. }
    split.
    + intros _. exists a. split; [lia | unfold mask_or_range; replace ((a <=? a) && (a <=? b)) with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia); apply orb_true_r].
    + destruct cb.
      * eapply gamma_v_masked_conflated_eq_on_P; [exact Hcomm_mask | exact Hcomm_cw |].
        apply vou_merge_distinct_bits_true_sound;
          [apply vou_shift_bits_wf; exact Hwv | exact Hwacc | lia | exact Hdisj
          | intros _; exact Hne1 | exact Hacc_bot | apply gamma_v_masked_to_conflated; exact Hplace | exact Hacc_gm].
      * eapply gamma_v_masked_eq_on_P; [exact Hcomm_mask | exact Hcomm_cw |].
        apply vou_merge_distinct_bits_false_sound;
          [apply vou_shift_bits_wf; exact Hwv | exact Hwacc | lia | exact Hdisj
          | intros _; exact Hne1 | intro Hbot; apply Hacc_bot; apply vou_is_bottom_spec in Hbot; exact (proj2 (proj2 Hbot))
          | exact Hplace | exact Hacc_gm].
  - (* vsl_stitch_step_wf *)
    intros cb le a start stop modu w v acc Hwv Hwacc Hs Hss Hm Ha Hal.
    destruct (om_extract_bits_bounds le start stop modu) as [es ee].
    apply vou_v_sem_canon_merge_wf;
      [apply vou_v_sem_canon_shift_wf; apply vou_v_sem_canon_extract_wf; exact Hwv | exact Hwacc].
  - (* vsl_stitch_step_sound *)
    intros cb le a start stop modu w P v acc cw_acc cw_word [Hwv Hcv] [Hwacc Hcacc]
      Hs Hss Hm Ha Hal Hmask [Hacc_bot Hacc_gm] Hcw_word.
    pose proof (vou_extract_bits_endian_eq le start stop modu v Hs Hss Hm) as Heq_ext.
    destruct (om_extract_bits_bounds le start stop modu) as [es ee] eqn:Heb.
    rewrite Heq_ext.
    set (b := a + stop - start).
    assert (Hb_eq : b - a + 1 = stop - start + 1) by (unfold b; lia).
    assert (Hsh_eq : om_merge_bits_offset le a (stop - start + 1) w = place_shift le a b w)
      by (destruct le; unfold om_merge_bits_offset, place_shift, b; lia).
    rewrite Hsh_eq.
    set (v_ext := vou_extract_bits le start stop modu v).
    assert (Hw_ext : wf_vou v_ext) by (apply vou_extract_bits_wf; exact Hwv).
    assert (Hg_ext : gamma_v le (stop - start + 1) v_ext (cword_slice cw_word start))
      by (apply vou_extract_bits_sound; assumption).
    assert (Hbnd_ext : match vou_val v_ext with
      | VInt lo hi _ _ => exists lo_z hi_z, lo = Some lo_z /\ hi = Some hi_z /\ 0 <= lo_z /\ hi_z < 2 ^ (b - a + 1)
      | _ => True end).
    { rewrite Hb_eq. destruct (vou_val v_ext) as [| | lo hi r m |] eqn:Eve; try exact I.
      eapply vou_extract_bits_bounds; [exact Hwv | exact Hs | exact Hss | exact Hm | exact Eve]. }
    assert (Hplace : gamma_v_masked le w (fun k => (a <=? k) && (k <=? b))
                       (vou_shift_bits (place_shift le a b w) v_ext)
                       (cword_place a b (cword_slice cw_word start))).
    { apply gamma_v_masked_place; [exact Hw_ext | lia | unfold b; lia | unfold b; lia | exact Hbnd_ext | rewrite Hb_eq; exact Hg_ext]. }
    assert (Hcomm_mask : forall k, 0 <= k < w -> ((a <=? k) && (k <=? b)) || P k = mask_or_range P a b k)
      by (intros k _; unfold mask_or_range; apply orb_comm).
    assert (Hcomm_cw : cword_eq_on w (cword_merge (cword_place a b (cword_slice cw_word start)) cw_acc)
                                     (cword_merge cw_acc (cword_place a b (cword_slice cw_word start))))
      by (intros k _; unfold cword_merge; apply cbit_merge_comm).
    assert (Hdisj : forall k, 0 <= k < w -> (a <=? k) && (k <=? b) = true -> P k = false).
    { intros k Hk Habk. apply andb_true_iff in Habk; destruct Habk as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
      apply Hmask; unfold b in *; lia. }
    assert (Hne1 : exists k, 0 <= k < w /\ (a <=? k) && (k <=? b) = true).
    { exists a. split; [unfold b in *; lia | apply andb_true_iff; split; apply Z.leb_le; unfold b; lia]. }
    split.
    + intros _. exists a. split; [unfold b in *; lia | unfold mask_or_range; replace ((a <=? a) && (a <=? b)) with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; unfold b; lia); apply orb_true_r].
    + destruct cb.
      * eapply gamma_v_masked_conflated_eq_on_P; [exact Hcomm_mask | exact Hcomm_cw |].
        apply vou_merge_distinct_bits_true_sound;
          [apply vou_shift_bits_wf; exact Hw_ext | exact Hwacc | lia | exact Hdisj
          | intros _; exact Hne1 | exact Hacc_bot | apply gamma_v_masked_to_conflated; exact Hplace | exact Hacc_gm].
      * eapply gamma_v_masked_eq_on_P; [exact Hcomm_mask | exact Hcomm_cw |].
        apply vou_merge_distinct_bits_false_sound;
          [apply vou_shift_bits_wf; exact Hw_ext | exact Hwacc | lia | exact Hdisj
          | intros _; exact Hne1 | intro Hbot; apply Hacc_bot; apply vou_is_bottom_spec in Hbot; exact (proj2 (proj2 Hbot))
          | exact Hplace | exact Hacc_gm].
Qed.

(** ========================================================================= *)
(** 3. Negative Witness: Residual Boundary-Straddling Weak Isotropic Bug      *)
(**    (Frama-C offsetmap.ml:1686 even after Layer 1 off-by-one patch #7)     *)
(** ========================================================================= *)

(** Models Frama-C [offsetmap.ml:1657-1696] AFTER fixing [new_node_size = write_max - new_offset + 1]
    (issue #7) but BEFORE replacing [size > new_node_size] with our verified [same_block] guard. *)
Definition buggy_straddling_weak_update_step
  (once : bool) (offset abs_max rem size : Z) (v : v_or_uninit)
  (node_off node_max r_node m_node : Z) (v_node : v_or_uninit) : Z * Z * Z * Z * v_or_uninit :=
  let '(new_offset, write_max, new_node_size) :=
    om_subspan_params offset abs_max node_off node_max in
  let rem' := om_realign offset new_offset rem size in
  let r_node' := om_realign node_off new_offset r_node m_node in
  let joined_value := vou_join v_node v in
  let '(new_r, new_m, new_v) :=
    if (0 <? size) && Z.eqb rem' r_node' && Z.eqb m_node size then
      (rem', size, joined_value)
    else if (0 <? size) && vou_is_isotropic v_node then
      (rem', size, vou_anisotropic_cast size joined_value)
    else if vou_is_isotropic v && (once || (new_node_size <? size)) then
      (r_node', m_node, vou_anisotropic_cast m_node joined_value)
    else
      (0, 1, vou_topify joined_value) in
  (new_offset, write_max, new_r, new_m, new_v).

(** Refutation witness:
    Existing 16-bit node [[24..39]] holds singleton [0xFFFF = 65535] ([m_node=16, r_node=0]).
    Weak 32-bit isotropic write of [{0}] over [[0..63]] ([once = false, size = 32, rem = 0]):
    - [new_node_size = 39 - 24 + 1 = 16 < 32 = size], so [buggy_straddling_weak_update_step]
      skips topification and returns [[24..39] -> {0; 65535}] (encoded as [VInt [0..65535] 0%65535]).
    - Yet the valid aligned concrete 32-bit write of [0] at [w_off = 0] ([[0..31]]) overwrites
      bits [[24..31]] with [0] while leaving bits [[32..39]] equal to [0xFF], producing concrete
      16-bit LE value [0xFF00 = 65280] at [[24..39]], which is NOT in [{0; 65535}]! *)
Theorem refute_buggy_straddling_weak_isotropic_shortcut :
  let v_node := vou_singleton (-1) in
  let v_write := vou_zero in
  let M : mem := fun p => if (24 <=? p) && (p <=? 39) then CB_bit true else CB_bit false in
  let M' := mem_write_slice M 0 32 cword_zero in
  let '(no, wm, new_r, new_m, new_v) :=
    buggy_straddling_weak_update_step false 0 63 0 32 v_write 24 15 0 16 v_node in
  gamma_param_span vou_v_sem_canon true 24 39 0 16 v_node M /\
  ~ gamma_param_span vou_v_sem_canon true no wm new_r new_m new_v M'.
Proof.
  cbv zeta.
  assert (Hstep_bug : buggy_straddling_weak_update_step false 0 63 0 32 vou_zero 24 15 0 16 (vou_singleton (-1)) =
                      (24, 39, 0, 16, mk_vou (mk_v_flags true false) (VInt (Some (-1)) (Some 0) 0 1)))
    by (vm_compute; reflexivity).
  rewrite Hstep_bug.
  split.
  - intros w0 Hw0 Hge Hle.
    assert (Hw0_eq : w0 = 24).
    { rewrite Z.add_0_r in Hw0.
      assert (Hd : (w0 - 24) mod 16 = 0) by (rewrite Zminus_mod, Hw0; reflexivity).
      pose proof (Z.div_mod (w0 - 24) 16 (ltac:(lia))).
      assert ((w0 - 24) / 16 = 0) by nia. nia. }
    subst w0.
    exists (cword_of_Z true 16 (-1)). split.
    + unfold vou_singleton, mk_v_int; simpl. exists (-1). split; [unfold gamma_ival_in, bound_le, bound_ge; repeat split; try lia; reflexivity |].
      intros k Hk. reflexivity.
    + intros p Hp. unfold cword_of_Z, bit_pos.
      replace ((24 <=? p) && (p <=? 39)) with true
        by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
      rewrite Z.bits_m1 by lia. reflexivity.
  - intro Hbad.
    specialize (Hbad 24 (ltac:(reflexivity)) (ltac:(lia)) (ltac:(lia))).
    destruct Hbad as [cw [Hcw Heq]].
    simpl in Hcw. destruct Hcw as [n [(Hn1 & Hn2 & _) Hbits]].
    unfold bound_le, bound_ge in Hn1, Hn2.
    assert (Hcase : n = -1 \/ n = 0) by lia.
    destruct Hcase as [-> | ->].
    + (* At p = 24 (bit 0 of [24..39]): M' 24 = CB_bit false, but testbit (-1) 0 = true! *)
      pose proof (Heq 24 (ltac:(lia))) as E24.
      pose proof (Hbits 0 (ltac:(lia))) as B0.
      replace (24 - 24) with 0 in E24 by lia.
      simpl in E24. rewrite <- E24 in B0. discriminate.
    + (* At p = 32 (bit 8 of [24..39]): M' 32 = CB_bit true, but testbit 0 8 = false! *)
      pose proof (Heq 32 (ltac:(lia))) as E32.
      pose proof (Hbits 8 (ltac:(lia))) as B8.
      replace (32 - 24) with 8 in E32 by lia.
      simpl in E32. rewrite <- E32 in B8. discriminate.
Qed.

(** Our verified [om_weak_update_node_step] detects that [[24..39]] straddles the
    32-bit write boundary (24/32 = 0 <> 1 = 39/32), topifies soundly, and covers [M']! *)
Theorem fixed_weak_update_node_step_straddling_sound :
  let v_node := vou_singleton (-1) in
  let v_write := vou_zero in
  let M : mem := fun p => if (24 <=? p) && (p <=? 39) then CB_bit true else CB_bit false in
  let M' := mem_write_slice M 0 32 cword_zero in
  let '(no, wm, new_r, new_m, new_v) :=
    om_weak_update_node_step vou_v_ops false 0 63 0 32 v_write 24 15 0 16 v_node in
  gamma_param_span vou_v_sem_canon true no wm new_r new_m new_v M'.
Proof.
  cbv zeta.
  assert (Hstep_ok : om_weak_update_node_step vou_v_ops false 0 63 0 32 vou_zero 24 15 0 16 (vou_singleton (-1)) =
                     (24, 39, 0, 1, mk_vou (mk_v_flags true false) VTop))
    by (vm_compute; reflexivity).
  rewrite Hstep_ok.
  eapply (om_weak_update_node_step_covers_write v_or_uninit vou_v_ops vou_v_sem_canon
            vou_v_sem_canon_laws true false 0 63 0 32 vou_zero 24 15 0 16 (vou_singleton (-1))
            24 39 0 1 (mk_vou (mk_v_flags true false) VTop)
            (fun p => if (24 <=? p) && (p <=? 39) then CB_bit true else CB_bit false) 0 cword_zero).
  - lia.
  - lia.
  - lia.
  - lia.
  - unfold wf_param_span, vou_v_sem_canon, wf_vou_canon, wf_v_scalar_canon, wf_v_scalar, wf_ival_in, vou_singleton, mk_v_int; simpl.
    repeat split; try lia; try reflexivity; intros [? ?]; discriminate.
  - split; exact I.
  - exact (proj1 refute_buggy_straddling_weak_isotropic_shortcut).
  - intros k Hk. reflexivity.
  - reflexivity.
  - lia.
  - exact Hstep_ok.
Qed.
