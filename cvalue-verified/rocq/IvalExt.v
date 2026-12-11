From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN IEEE754.Bits.
From compcert.lib Require Import Integers Floats.
From IvalVerified Require Import IvalSpec IvalLattice IvalExtended.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalExt FvalBits FvalCompCertBridge.
From CvalueVerified Require Import CvalTypes IntSet IvalUnified IntValExt.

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
Local Arguments iv_cast_int_to_int _ _ _ _ : simpl never.
Local Arguments iv_extract_bits _ _ _ _ : simpl never.
Local Arguments iv_inject_range _ _ _ : simpl never.

(** ========================================================================= *)
(** IvalExt.v: Wave 2 Ival completeness, Trap #4 & #9 fixes, FvalBits bridge. *)
(**                                                                           *)
(** 100% purely discrete (zero Reals axioms, zero custom axioms).             *)
(** ========================================================================= *)

(** ========================================================================= *)
(** Section 1: [ival_narrow_full] (Trap #9: ill-typed Float /\ non-zero Int)  *)
(** ========================================================================= *)

Definition iv_is_top (v : ival) : bool :=
  match v with
  | ITop t => IvalSpec.itv_eqb t IvalSpec.top
  | _ => false
  end.

Local Arguments iv_is_zero : simpl never.
Local Arguments iv_is_top : simpl never.

Definition ival_narrow_full (sc : Z) (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => iv_bottom
  | IFloat32 f1, IFloat32 f2 =>
      match FvalLattice.narrow 24 128 f1 f2 with
      | FvalSpec.Bottom => iv_bottom
      | FvalSpec.Value f => IFloat32 f
      end
  | IFloat64 f1, IFloat64 f2 =>
      match FvalLattice.narrow 53 1024 f1 f2 with
      | FvalSpec.Bottom => iv_bottom
      | FvalSpec.Value f => IFloat64 f
      end
  | IFloat32 _, IFloat64 _ | IFloat64 _, IFloat32 _ => iv_top
  | (ISet _ | ITop _), (ISet _ | ITop _) => IvalUnified.iv_narrow sc v1 v2
  | IFloat32 f, o | o, IFloat32 f =>
      if iv_is_top o then IFloat32 f
      else if iv_is_zero o then
        if FvalSpec.contains_pos_zero 24 128 f then iv_inject_singleton sc 0
        else iv_bottom
      else iv_top
  | IFloat64 f, o | o, IFloat64 f =>
      if iv_is_top o then IFloat64 f
      else if iv_is_zero o then
        if FvalSpec.contains_pos_zero 53 1024 f then iv_inject_singleton sc 0
        else iv_bottom
      else iv_top
  end.

Theorem ival_narrow_full_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (ival_narrow_full sc v1 v2).
Proof.
  intros sc v1 v2 Hsc H1 H2.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    cbn [ival_narrow_full];
    try (apply iv_bottom_wf; exact Hsc);
    try apply (iv_top_wf sc);
    try (apply IvalUnified.iv_narrow_wf; assumption).
  - destruct (iv_is_zero (ISet (x1 :: xs1))); [| apply (iv_top_wf sc)].
    destruct (FvalSpec.contains_pos_zero 24 128 f2);
      [apply iv_inject_singleton_wf | apply iv_bottom_wf; exact Hsc].
  - destruct (iv_is_zero (ISet (x1 :: xs1))); [| apply (iv_top_wf sc)].
    destruct (FvalSpec.contains_pos_zero 53 1024 f2);
      [apply iv_inject_singleton_wf | apply iv_bottom_wf; exact Hsc].
  - destruct (iv_is_zero (ISet (x2 :: xs2))); [| apply (iv_top_wf sc)].
    destruct (FvalSpec.contains_pos_zero 24 128 f1);
      [apply iv_inject_singleton_wf | apply iv_bottom_wf; exact Hsc].
  - destruct (FvalLattice.narrow 24 128 f1 f2) as [| f] eqn:E;
      [apply iv_bottom_wf; exact Hsc |].
    eapply FvalLattice.narrow_wf;
      [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact H1 | exact H2 | exact E].
  - destruct (iv_is_top (ITop t2)); [exact H1 |].
    destruct (iv_is_zero (ITop t2)); [| apply (iv_top_wf sc)].
    destruct (FvalSpec.contains_pos_zero 24 128 f1);
      [apply iv_inject_singleton_wf | apply iv_bottom_wf; exact Hsc].
  - destruct (iv_is_zero (ISet (x2 :: xs2))); [| apply (iv_top_wf sc)].
    destruct (FvalSpec.contains_pos_zero 53 1024 f1);
      [apply iv_inject_singleton_wf | apply iv_bottom_wf; exact Hsc].
  - destruct (FvalLattice.narrow 53 1024 f1 f2) as [| f] eqn:E;
      [apply iv_bottom_wf; exact Hsc |].
    eapply FvalLattice.narrow_wf;
      [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact H1 | exact H2 | exact E].
  - destruct (iv_is_top (ITop t2)); [exact H1 |].
    destruct (iv_is_zero (ITop t2)); [| apply (iv_top_wf sc)].
    destruct (FvalSpec.contains_pos_zero 53 1024 f1);
      [apply iv_inject_singleton_wf | apply iv_bottom_wf; exact Hsc].
  - destruct (iv_is_top (ITop t1)); [exact H2 |].
    destruct (iv_is_zero (ITop t1)); [| apply (iv_top_wf sc)].
    destruct (FvalSpec.contains_pos_zero 24 128 f2);
      [apply iv_inject_singleton_wf | apply iv_bottom_wf; exact Hsc].
  - destruct (iv_is_top (ITop t1)); [exact H2 |].
    destruct (iv_is_zero (ITop t1)); [| apply (iv_top_wf sc)].
    destruct (FvalSpec.contains_pos_zero 53 1024 f2);
      [apply iv_inject_singleton_wf | apply iv_bottom_wf; exact Hsc].
Qed.

Lemma iv_inject_singleton_zero_f32 : forall sc,
  gamma_ival (iv_inject_singleton sc 0) (CSFloat32 (flt_pos_zero 24 128)).
Proof.
  intro sc. unfold iv_inject_singleton.
  apply is_promote_or_set_sound_cscalar; [exact I |].
  simpl. split; [left; reflexivity | reflexivity].
Qed.

Lemma iv_inject_singleton_zero_f64 : forall sc,
  gamma_ival (iv_inject_singleton sc 0) (CSFloat64 (flt_pos_zero 53 1024)).
Proof.
  intro sc. unfold iv_inject_singleton.
  apply is_promote_or_set_sound_cscalar; [exact I |].
  simpl. split; [left; reflexivity | reflexivity].
Qed.

Theorem ival_narrow_full_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall c, gamma_ival v1 c -> gamma_ival v2 c ->
  gamma_ival (ival_narrow_full sc v1 v2) c.
Proof.
  intros sc v1 v2 H1 H2 c Hc1 Hc2.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    cbn [ival_narrow_full];
    try (exfalso; eapply iv_bottom_sound; eassumption);
    try (apply IvalUnified.iv_narrow_sound; assumption).
  - (* ISet / IFloat32 *)
    destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hc1 as [H0 ->].
    destruct (iv_is_zero (ISet (x1 :: xs1))); [| unfold iv_top; simpl; split; [apply IvalSpec.top_sound | reflexivity]].
    pose proof (proj2 (FvalSpec.contains_pos_zero_sound 24 128 f2 f32_prec_gt_1 f32_prec_lt_emax H2) Hc2) as Hpz.
    rewrite Hpz. apply iv_inject_singleton_zero_f32.
  - (* ISet / IFloat64 *)
    destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hc1 as [H0 ->].
    destruct (iv_is_zero (ISet (x1 :: xs1))); [| unfold iv_top; simpl; split; [apply IvalSpec.top_sound | reflexivity]].
    pose proof (proj2 (FvalSpec.contains_pos_zero_sound 53 1024 f2 f64_prec_gt_1 f64_prec_lt_emax H2) Hc2) as Hpz.
    rewrite Hpz. apply iv_inject_singleton_zero_f64.
  - (* IFloat32 / ISet *)
    destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hc2 as [H0 ->].
    destruct (iv_is_zero (ISet (x2 :: xs2))); [| unfold iv_top; simpl; split; [apply IvalSpec.top_sound | reflexivity]].
    pose proof (proj2 (FvalSpec.contains_pos_zero_sound 24 128 f1 f32_prec_gt_1 f32_prec_lt_emax H1) Hc1) as Hpz.
    rewrite Hpz. apply iv_inject_singleton_zero_f32.
  - (* IFloat32 / IFloat32 *)
    destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct (FvalLattice.narrow_sound 24 128 f1 f2 f32_prec_gt_1 f32_prec_lt_emax H1 H2 f Hc1 Hc2) as [fr [E Hn]].
    rewrite E. exact Hn.
  - (* IFloat32 / IFloat64 *)
    destruct c as [z | f | f]; simpl in *; contradiction.
  - (* IFloat32 / ITop *)
    destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hc2 as [H0 ->].
    destruct (iv_is_top (ITop t2)); [exact Hc1 |].
    destruct (iv_is_zero (ITop t2)); [| unfold iv_top; simpl; split; [apply IvalSpec.top_sound | reflexivity]].
    pose proof (proj2 (FvalSpec.contains_pos_zero_sound 24 128 f1 f32_prec_gt_1 f32_prec_lt_emax H1) Hc1) as Hpz.
    rewrite Hpz. apply iv_inject_singleton_zero_f32.
  - (* IFloat64 / ISet *)
    destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hc2 as [H0 ->].
    destruct (iv_is_zero (ISet (x2 :: xs2))); [| unfold iv_top; simpl; split; [apply IvalSpec.top_sound | reflexivity]].
    pose proof (proj2 (FvalSpec.contains_pos_zero_sound 53 1024 f1 f64_prec_gt_1 f64_prec_lt_emax H1) Hc1) as Hpz.
    rewrite Hpz. apply iv_inject_singleton_zero_f64.
  - (* IFloat64 / IFloat32 *)
    destruct c as [z | f | f]; simpl in *; contradiction.
  - (* IFloat64 / IFloat64 *)
    destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct (FvalLattice.narrow_sound 53 1024 f1 f2 f64_prec_gt_1 f64_prec_lt_emax H1 H2 f Hc1 Hc2) as [fr [E Hn]].
    rewrite E. exact Hn.
  - (* IFloat64 / ITop *)
    destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hc2 as [H0 ->].
    destruct (iv_is_top (ITop t2)); [exact Hc1 |].
    destruct (iv_is_zero (ITop t2)); [| unfold iv_top; simpl; split; [apply IvalSpec.top_sound | reflexivity]].
    pose proof (proj2 (FvalSpec.contains_pos_zero_sound 53 1024 f1 f64_prec_gt_1 f64_prec_lt_emax H1) Hc1) as Hpz.
    rewrite Hpz. apply iv_inject_singleton_zero_f64.
  - (* ITop / IFloat32 *)
    destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hc1 as [H0 ->].
    destruct (iv_is_top (ITop t1)); [exact Hc2 |].
    destruct (iv_is_zero (ITop t1)); [| unfold iv_top; simpl; split; [apply IvalSpec.top_sound | reflexivity]].
    pose proof (proj2 (FvalSpec.contains_pos_zero_sound 24 128 f2 f32_prec_gt_1 f32_prec_lt_emax H2) Hc2) as Hpz.
    rewrite Hpz. apply iv_inject_singleton_zero_f32.
  - (* ITop / IFloat64 *)
    destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hc1 as [H0 ->].
    destruct (iv_is_top (ITop t1)); [exact Hc2 |].
    destruct (iv_is_zero (ITop t1)); [| unfold iv_top; simpl; split; [apply IvalSpec.top_sound | reflexivity]].
    pose proof (proj2 (FvalSpec.contains_pos_zero_sound 53 1024 f2 f64_prec_gt_1 f64_prec_lt_emax H2) Hc2) as Hpz.
    rewrite Hpz. apply iv_inject_singleton_zero_f64.
Qed.

(** ========================================================================= *)
(** Section 2: Exact [ival_intersects_v2] (Trap #4: Bottom/NaN/+-0.0 fix)     *)
(** ========================================================================= *)

Definition fval_intersects (prec emax : Z) (f1 f2 : FvalSpec.fval prec emax) : bool :=
  match FvalLattice.narrow prec emax f1 f2 with
  | FvalSpec.Bottom => false
  | FvalSpec.Value _ => true
  end.

Lemma fval_intersects_exact : forall prec emax (f1 f2 : FvalSpec.fval prec emax),
  1 < prec -> prec < emax ->
  FvalSpec.wf f1 -> FvalSpec.wf f2 ->
  (fval_intersects prec emax f1 f2 = true <->
   exists x, FvalSpec.gamma f1 x /\ FvalSpec.gamma f2 x).
Proof.
  intros prec emax f1 f2 Hprec Hmax H1 H2.
  unfold fval_intersects.
  destruct (FvalLattice.narrow prec emax f1 f2) as [| r] eqn:E.
  - split; [discriminate |].
    intros [x [Hx1 Hx2]].
    destruct (FvalLattice.narrow_sound prec emax f1 f2 Hprec Hmax H1 H2 x Hx1 Hx2) as [v [Hv _]].
    rewrite E in Hv. discriminate Hv.
  - split; [intros _ | intros _; reflexivity].
    pose proof (FvalLattice.narrow_wf prec emax f1 f2 r Hprec Hmax H1 H2 E) as Hr.
    destruct (FvalSpec.wf_nonempty prec emax r Hprec Hmax Hr) as [x Hx].
    exists x.
    eapply FvalLattice.narrow_complete; eassumption.
Qed.

Definition ival_intersects_v2 (v1 v2 : ival) : bool :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => false
  | (ISet _ | ITop _), (ISet _ | ITop _) => iv_intersects v1 v2
  | IFloat32 f1, IFloat32 f2 => fval_intersects 24 128 f1 f2
  | IFloat64 f1, IFloat64 f2 => fval_intersects 53 1024 f1 f2
  | IFloat32 _, IFloat64 _ | IFloat64 _, IFloat32 _ => false
  | IFloat32 f, o | o, IFloat32 f =>
      iv_contains_zero o && FvalSpec.contains_pos_zero 24 128 f
  | IFloat64 f, o | o, IFloat64 f =>
      iv_contains_zero o && FvalSpec.contains_pos_zero 53 1024 f
  end.

Theorem ival_intersects_v2_exact : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  (ival_intersects_v2 v1 v2 = true <->
   exists c, gamma_ival v1 c /\ gamma_ival v2 c).
Proof.
  intros sc v1 v2 H1 H2.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    cbn [ival_intersects_v2 iv_contains_zero];
    try (split; [discriminate | intros [c [Hc1 Hc2]];
                 try (eapply iv_bottom_sound; eassumption);
                 destruct c; simpl in Hc1, Hc2; tauto]).
  - (* ISet / ISet *)
    rewrite iv_intersects_iff with (sc := sc) by (assumption || exact I).
    split.
    + intros [z [Hz1 Hz2]]. exists (CSInt z); split; assumption.
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *.
      * exists z; split; assumption.
      * destruct Hc1 as [H0 _], Hc2 as [H0' _]. exists 0; split; assumption.
      * destruct Hc1 as [H0 _], Hc2 as [H0' _]. exists 0; split; assumption.
  - (* ISet / IFloat32 *)
    rewrite andb_true_iff.
    destruct H1 as [Hsort1 _].
    rewrite is_mem_iff by exact Hsort1.
    rewrite FvalSpec.contains_pos_zero_sound by (apply f32_prec_gt_1 || apply f32_prec_lt_emax || exact H2).
    split.
    + intros [H0 Hpz]. exists (CSFloat32 (flt_pos_zero 24 128)).
      simpl. split; [split; [exact H0 | reflexivity] | exact Hpz].
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *; try contradiction.
      destruct Hc1 as [H0 ->]. split; assumption.
  - (* ISet / IFloat64 *)
    rewrite andb_true_iff.
    destruct H1 as [Hsort1 _].
    rewrite is_mem_iff by exact Hsort1.
    rewrite FvalSpec.contains_pos_zero_sound by (apply f64_prec_gt_1 || apply f64_prec_lt_emax || exact H2).
    split.
    + intros [H0 Hpz]. exists (CSFloat64 (flt_pos_zero 53 1024)).
      simpl. split; [split; [exact H0 | reflexivity] | exact Hpz].
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *; try contradiction.
      destruct Hc1 as [H0 ->]. split; assumption.
  - (* ISet / ITop *)
    rewrite iv_intersects_iff with (sc := sc) by (assumption || exact I).
    split.
    + intros [z [Hz1 Hz2]]. exists (CSInt z); split; assumption.
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *.
      * exists z; split; assumption.
      * destruct Hc1 as [H0 _], Hc2 as [H0' _]. exists 0; split; assumption.
      * destruct Hc1 as [H0 _], Hc2 as [H0' _]. exists 0; split; assumption.
  - (* IFloat32 / ISet *)
    rewrite andb_true_iff.
    destruct H2 as [Hsort2 _].
    rewrite is_mem_iff by exact Hsort2.
    rewrite FvalSpec.contains_pos_zero_sound by (apply f32_prec_gt_1 || apply f32_prec_lt_emax || exact H1).
    split.
    + intros [H0 Hpz]. exists (CSFloat32 (flt_pos_zero 24 128)).
      simpl. split; [exact Hpz | split; [exact H0 | reflexivity]].
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *; try contradiction.
      destruct Hc2 as [H0 ->]. split; assumption.
  - (* IFloat32 / IFloat32 *)
    rewrite fval_intersects_exact by (apply f32_prec_gt_1 || apply f32_prec_lt_emax || assumption).
    split.
    + intros [f [Hf1 Hf2]]. exists (CSFloat32 f); split; assumption.
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *; try contradiction.
      exists f; split; assumption.
  - (* IFloat32 / ITop *)
    rewrite andb_true_iff, IvalSpec.mem_iff.
    rewrite FvalSpec.contains_pos_zero_sound by (apply f32_prec_gt_1 || apply f32_prec_lt_emax || exact H1).
    split.
    + intros [H0 Hpz]. exists (CSFloat32 (flt_pos_zero 24 128)).
      simpl. split; [exact Hpz | split; [exact H0 | reflexivity]].
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *; try contradiction.
      destruct Hc2 as [H0 ->]. split; assumption.
  - (* IFloat64 / ISet *)
    rewrite andb_true_iff.
    destruct H2 as [Hsort2 _].
    rewrite is_mem_iff by exact Hsort2.
    rewrite FvalSpec.contains_pos_zero_sound by (apply f64_prec_gt_1 || apply f64_prec_lt_emax || exact H1).
    split.
    + intros [H0 Hpz]. exists (CSFloat64 (flt_pos_zero 53 1024)).
      simpl. split; [exact Hpz | split; [exact H0 | reflexivity]].
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *; try contradiction.
      destruct Hc2 as [H0 ->]. split; assumption.
  - (* IFloat64 / IFloat64 *)
    rewrite fval_intersects_exact by (apply f64_prec_gt_1 || apply f64_prec_lt_emax || assumption).
    split.
    + intros [f [Hf1 Hf2]]. exists (CSFloat64 f); split; assumption.
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *; try contradiction.
      exists f; split; assumption.
  - (* IFloat64 / ITop *)
    rewrite andb_true_iff, IvalSpec.mem_iff.
    rewrite FvalSpec.contains_pos_zero_sound by (apply f64_prec_gt_1 || apply f64_prec_lt_emax || exact H1).
    split.
    + intros [H0 Hpz]. exists (CSFloat64 (flt_pos_zero 53 1024)).
      simpl. split; [exact Hpz | split; [exact H0 | reflexivity]].
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *; try contradiction.
      destruct Hc2 as [H0 ->]. split; assumption.
  - (* ITop / ISet *)
    rewrite iv_intersects_iff with (sc := sc) by (assumption || exact I).
    split.
    + intros [z [Hz1 Hz2]]. exists (CSInt z); split; assumption.
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *.
      * exists z; split; assumption.
      * destruct Hc1 as [H0 _], Hc2 as [H0' _]. exists 0; split; assumption.
      * destruct Hc1 as [H0 _], Hc2 as [H0' _]. exists 0; split; assumption.
  - (* ITop / IFloat32 *)
    rewrite andb_true_iff, IvalSpec.mem_iff.
    rewrite FvalSpec.contains_pos_zero_sound by (apply f32_prec_gt_1 || apply f32_prec_lt_emax || exact H2).
    split.
    + intros [H0 Hpz]. exists (CSFloat32 (flt_pos_zero 24 128)).
      simpl. split; [split; [exact H0 | reflexivity] | exact Hpz].
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *; try contradiction.
      destruct Hc1 as [H0 ->]. split; assumption.
  - (* ITop / IFloat64 *)
    rewrite andb_true_iff, IvalSpec.mem_iff.
    rewrite FvalSpec.contains_pos_zero_sound by (apply f64_prec_gt_1 || apply f64_prec_lt_emax || exact H2).
    split.
    + intros [H0 Hpz]. exists (CSFloat64 (flt_pos_zero 53 1024)).
      simpl. split; [split; [exact H0 | reflexivity] | exact Hpz].
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *; try contradiction.
      destruct Hc1 as [H0 ->]. split; assumption.
  - (* ITop / ITop *)
    rewrite iv_intersects_iff with (sc := sc) by (assumption || exact I).
    split.
    + intros [z [Hz1 Hz2]]. exists (CSInt z); split; assumption.
    + intros [[z | f | f] [Hc1 Hc2]]; simpl in *.
      * exists z; split; assumption.
      * destruct Hc1 as [H0 _], Hc2 as [H0' _]. exists 0; split; assumption.
      * destruct Hc1 as [H0 _], Hc2 as [H0' _]. exists 0; split; assumption.
Qed.

(** ========================================================================= *)
(** Section 3: Exact Float bit reinterpretation & extraction via [FvalBits]   *)
(** ========================================================================= *)

Fixpoint fold_join_ranges (sc : Z) (f : Z * Z -> ival) (rs : list (Z * Z)) (acc : ival) : ival :=
  match rs with
  | [] => acc
  | r :: rest => fold_join_ranges sc f rest (iv_join_int_v2 sc acc (f r))
  end.

Lemma fold_join_ranges_wf : forall sc f rs acc,
  (forall r, In r rs -> wf_ival sc (f r)) ->
  wf_ival sc acc ->
  wf_ival sc (fold_join_ranges sc f rs acc).
Proof.
  intros sc f rs. induction rs as [| r rest IH]; intros acc Hf Hacc; simpl; [exact Hacc |].
  apply IH; [intros r' Hr'; apply Hf; right; exact Hr'
            | apply iv_join_int_v2_wf; [exact Hacc | apply Hf; left; reflexivity]].
Qed.

Lemma fold_join_ranges_sound_acc : forall sc f rs acc z,
  (forall r, In r rs -> wf_ival sc (f r)) ->
  wf_ival sc acc ->
  gamma_ival_int acc z ->
  gamma_ival_int (fold_join_ranges sc f rs acc) z.
Proof.
  intros sc f rs. induction rs as [| r rest IH]; intros acc z Hf Hacc Hz; simpl; [exact Hz |].
  apply IH; [intros r' Hr'; apply Hf; right; exact Hr'
            | apply iv_join_int_v2_wf; [exact Hacc | apply Hf; left; reflexivity]
            | apply iv_join_int_v2_sound; [exact Hacc | apply Hf; left; reflexivity | left; exact Hz]].
Qed.

Lemma fold_join_ranges_sound_In : forall sc f rs acc r z,
  (forall r', In r' rs -> wf_ival sc (f r')) ->
  wf_ival sc acc ->
  In r rs ->
  gamma_ival_int (f r) z ->
  gamma_ival_int (fold_join_ranges sc f rs acc) z.
Proof.
  intros sc f rs. induction rs as [| r0 rest IH]; intros acc r z Hf Hacc Hin Hz; simpl in *; [contradiction |].
  destruct Hin as [<- | Hin'].
  - apply fold_join_ranges_sound_acc;
      [intros r' Hr'; apply Hf; right; exact Hr'
      | apply iv_join_int_v2_wf; [exact Hacc | apply Hf; left; reflexivity]
      | apply iv_join_int_v2_sound; [exact Hacc | apply Hf; left; reflexivity | right; exact Hz]].
  - eapply IH; [intros r' Hr'; apply Hf; right; exact Hr'
               | apply iv_join_int_v2_wf; [exact Hacc | apply Hf; left; reflexivity]
               | exact Hin' | exact Hz].
Qed.

Definition ival_reinterpret_as_int_v2 (sc : Z) (signed : bool) (size : Z) (v : ival) : ival :=
  match v with
  | ISet [] => iv_bottom
  | ISet _ | ITop _ => iv_cast_int_to_int sc size signed v
  | IFloat32 fv =>
      if Z.eqb size 32 then
        let one '(b, e) := iv_cast_int_to_int sc 32 signed (iv_inject_range sc (Some b) (Some e)) in
        fold_join_ranges sc one (FvalBits.bits_of_float32_list fv) iv_bottom
      else iv_top
  | IFloat64 fv =>
      if Z.eqb size 64 then
        let one '(b, e) := iv_cast_int_to_int sc 64 signed (iv_inject_range sc (Some b) (Some e)) in
        fold_join_ranges sc one (FvalBits.bits_of_float64_list fv) iv_bottom
      else iv_top
  end.

Theorem ival_reinterpret_as_int_v2_wf : forall sc signed size v,
  0 <= sc -> wf_ival sc v ->
  wf_ival sc (ival_reinterpret_as_int_v2 sc signed size v).
Proof.
  intros sc signed size v Hsc Hwf.
  destruct v as [[| x xs] | fv | fv | t]; simpl;
    try (apply iv_bottom_wf; exact Hsc);
    try (apply iv_cast_int_to_int_wf; assumption).
  - destruct (Z.eqb size 32); [| apply (iv_top_wf sc)].
    apply fold_join_ranges_wf; [| apply iv_bottom_wf; exact Hsc].
    intros [b e] _. apply iv_cast_int_to_int_wf; [exact Hsc | apply iv_inject_range_wf; exact Hsc].
  - destruct (Z.eqb size 64); [| apply (iv_top_wf sc)].
    apply fold_join_ranges_wf; [| apply iv_bottom_wf; exact Hsc].
    intros [b e] _. apply iv_cast_int_to_int_wf; [exact Hsc | apply iv_inject_range_wf; exact Hsc].
Qed.

Theorem ival_reinterpret_as_int_v2_sound_int : forall sc signed size v z,
  0 <= sc -> wf_ival sc v ->
  1 <= size ->
  gamma_ival_int v z ->
  gamma_ival_int (ival_reinterpret_as_int_v2 sc signed size v) (IvalSpec.z_cast size signed z).
Proof.
  intros sc signed size v z Hsc Hwf Hsz Hz.
  destruct v as [[| x xs] | fv | fv | t]; simpl in *; try contradiction;
    apply iv_cast_int_to_int_sound; assumption.
Qed.

Theorem ival_reinterpret_as_int_v2_sound_f32 : forall sc signed fv u,
  0 <= sc -> FvalSpec.wf fv ->
  0 <= u < fb32_mod_bits ->
  FvalSpec.gamma fv (fb_flt32_of_bits u) ->
  gamma_ival_int (ival_reinterpret_as_int_v2 sc signed 32 (IFloat32 fv))
                 (IvalSpec.z_cast 32 signed (fb_sbits32 u)).
Proof.
  intros sc signed fv u Hsc Hwf Hbd Hg.
  simpl.
  pose proof (proj1 (bits_of_float32_list_sound fv u Hwf Hbd) Hg) as Hin.
  unfold in_z_ranges in Hin. apply Exists_exists in Hin.
  destruct Hin as [[b e] [Hmem [Hlo Hhi]]]. simpl in Hlo, Hhi.
  eapply fold_join_ranges_sound_In with (r := (b, e));
    [intros [b' e'] _; apply iv_cast_int_to_int_wf; [exact Hsc | apply iv_inject_range_wf; exact Hsc]
    | apply iv_bottom_wf; exact Hsc
    | exact Hmem |].
  apply iv_cast_int_to_int_sound; [apply iv_inject_range_wf; exact Hsc | lia |].
  apply iv_inject_range_sound; unfold IvalSpec.bound_le, IvalSpec.bound_ge; simpl; assumption.
Qed.

Theorem ival_reinterpret_as_int_v2_sound_f64 : forall sc signed fv u,
  0 <= sc -> FvalSpec.wf fv ->
  0 <= u < fb64_mod_bits ->
  FvalSpec.gamma fv (fb_flt64_of_bits u) ->
  gamma_ival_int (ival_reinterpret_as_int_v2 sc signed 64 (IFloat64 fv))
                 (IvalSpec.z_cast 64 signed (fb_sbits64 u)).
Proof.
  intros sc signed fv u Hsc Hwf Hbd Hg.
  simpl.
  pose proof (proj1 (bits_of_float64_list_sound fv u Hwf Hbd) Hg) as Hin.
  unfold in_z_ranges in Hin. apply Exists_exists in Hin.
  destruct Hin as [[b e] [Hmem [Hlo Hhi]]]. simpl in Hlo, Hhi.
  eapply fold_join_ranges_sound_In with (r := (b, e));
    [intros [b' e'] _; apply iv_cast_int_to_int_wf; [exact Hsc | apply iv_inject_range_wf; exact Hsc]
    | apply iv_bottom_wf; exact Hsc
    | exact Hmem |].
  apply iv_cast_int_to_int_sound; [apply iv_inject_range_wf; exact Hsc | lia |].
  apply iv_inject_range_sound; unfold IvalSpec.bound_le, IvalSpec.bound_ge; simpl; assumption.
Qed.

(** CompCert 3.18 bridges for [Float32.to_bits] and [Float.to_bits] (signed & unsigned)! *)

Lemma z_cast_32_signed_eq : forall x : Int.int,
  IvalSpec.z_cast 32 true (Int.signed x) = Int.signed x.
Proof.
  intro x. pose proof (Int.signed_range x) as Hrg.
  unfold IvalSpec.z_cast.
  change (Z.pow 2 32) with 4294967296.
  change (Z.pow 2 (32 - 1)) with 2147483648.
  change Int.min_signed with (-2147483648) in Hrg.
  change Int.max_signed with 2147483647 in Hrg.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma z_cast_32_unsigned_of_signed : forall x : Int.int,
  IvalSpec.z_cast 32 false (Int.signed x) = Int.unsigned x.
Proof.
  intro x. pose proof (Int.unsigned_range x) as Hrg.
  unfold Int.signed, IvalSpec.z_cast.
  change (Z.pow 2 32) with 4294967296.
  change Int.modulus with 4294967296 in *.
  change Int.half_modulus with 2147483648 in *.
  destruct (Coqlib.zlt (Int.unsigned x) 2147483648).
  - apply Z.mod_small; lia.
  - replace (Int.unsigned x - 4294967296) with (Int.unsigned x + (-1) * 4294967296) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small; lia.
Qed.

Lemma z_cast_64_signed_eq : forall x : Int64.int,
  IvalSpec.z_cast 64 true (Int64.signed x) = Int64.signed x.
Proof.
  intro x. pose proof (Int64.signed_range x) as Hrg.
  unfold IvalSpec.z_cast.
  change (Z.pow 2 64) with 18446744073709551616.
  change (Z.pow 2 (64 - 1)) with 9223372036854775808.
  change Int64.min_signed with (-9223372036854775808) in Hrg.
  change Int64.max_signed with 9223372036854775807 in Hrg.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma z_cast_64_unsigned_of_signed : forall x : Int64.int,
  IvalSpec.z_cast 64 false (Int64.signed x) = Int64.unsigned x.
Proof.
  intro x. pose proof (Int64.unsigned_range x) as Hrg.
  unfold Int64.signed, IvalSpec.z_cast.
  change (Z.pow 2 64) with 18446744073709551616.
  change Int64.modulus with 18446744073709551616 in *.
  change Int64.half_modulus with 9223372036854775808 in *.
  destruct (Coqlib.zlt (Int64.unsigned x) 9223372036854775808).
  - apply Z.mod_small; lia.
  - replace (Int64.unsigned x - 18446744073709551616) with (Int64.unsigned x + (-1) * 18446744073709551616) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small; lia.
Qed.

Theorem compcert_ival_reinterpret_f32_signed_sound : forall sc fv (f : float32),
  0 <= sc -> FvalSpec.wf fv ->
  FvalCompCertBridge.gamma_cc32 fv f ->
  gamma_ival_int (ival_reinterpret_as_int_v2 sc true 32 (IFloat32 fv))
                 (Int.signed (Float32.to_bits f)).
Proof.
  intros sc fv f Hsc Hwf Hg.
  rewrite <- z_cast_32_signed_eq.
  rewrite FvalCompCertBridge.compcert_float32_to_bits_signed_eq.
  pose proof (bits_of_binary_float_range 23 8 ltac:(lia) ltac:(lia) f) as Hrg.
  change (2 ^ (23 + 8 + 1)) with fb32_mod_bits in Hrg.
  apply ival_reinterpret_as_int_v2_sound_f32; try assumption.
  unfold fb_flt32_of_bits, bits_of_b32, b32_of_bits.
  rewrite binary_float_of_bits_of_binary_float. exact Hg.
Qed.

Theorem compcert_ival_reinterpret_f32_unsigned_sound : forall sc fv (f : float32),
  0 <= sc -> FvalSpec.wf fv ->
  FvalCompCertBridge.gamma_cc32 fv f ->
  gamma_ival_int (ival_reinterpret_as_int_v2 sc false 32 (IFloat32 fv))
                 (Int.unsigned (Float32.to_bits f)).
Proof.
  intros sc fv f Hsc Hwf Hg.
  rewrite <- z_cast_32_unsigned_of_signed.
  rewrite FvalCompCertBridge.compcert_float32_to_bits_signed_eq.
  pose proof (bits_of_binary_float_range 23 8 ltac:(lia) ltac:(lia) f) as Hrg.
  change (2 ^ (23 + 8 + 1)) with fb32_mod_bits in Hrg.
  apply ival_reinterpret_as_int_v2_sound_f32; try assumption.
  unfold fb_flt32_of_bits, bits_of_b32, b32_of_bits.
  rewrite binary_float_of_bits_of_binary_float. exact Hg.
Qed.

Theorem compcert_ival_reinterpret_f64_signed_sound : forall sc fv (f : float),
  0 <= sc -> FvalSpec.wf fv ->
  FvalCompCertBridge.gamma_cc64 fv f ->
  gamma_ival_int (ival_reinterpret_as_int_v2 sc true 64 (IFloat64 fv))
                 (Int64.signed (Float.to_bits f)).
Proof.
  intros sc fv f Hsc Hwf Hg.
  rewrite <- z_cast_64_signed_eq.
  rewrite FvalCompCertBridge.compcert_float_to_bits_signed_eq.
  pose proof (bits_of_binary_float_range 52 11 ltac:(lia) ltac:(lia) f) as Hrg.
  change (2 ^ (52 + 11 + 1)) with fb64_mod_bits in Hrg.
  apply ival_reinterpret_as_int_v2_sound_f64; try assumption.
  unfold fb_flt64_of_bits, bits_of_b64, b64_of_bits.
  rewrite binary_float_of_bits_of_binary_float. exact Hg.
Qed.

Theorem compcert_ival_reinterpret_f64_unsigned_sound : forall sc fv (f : float),
  0 <= sc -> FvalSpec.wf fv ->
  FvalCompCertBridge.gamma_cc64 fv f ->
  gamma_ival_int (ival_reinterpret_as_int_v2 sc false 64 (IFloat64 fv))
                 (Int64.unsigned (Float.to_bits f)).
Proof.
  intros sc fv f Hsc Hwf Hg.
  rewrite <- z_cast_64_unsigned_of_signed.
  rewrite FvalCompCertBridge.compcert_float_to_bits_signed_eq.
  pose proof (bits_of_binary_float_range 52 11 ltac:(lia) ltac:(lia) f) as Hrg.
  change (2 ^ (52 + 11 + 1)) with fb64_mod_bits in Hrg.
  apply ival_reinterpret_as_int_v2_sound_f64; try assumption.
  unfold fb_flt64_of_bits, bits_of_b64, b64_of_bits.
  rewrite binary_float_of_bits_of_binary_float. exact Hg.
Qed.

(** [ival_extract_bits_v2] supporting Float32 / Float64 via [FvalBits] *)

Definition ival_extract_bits_v2 (sc : Z) (start stop size : Z) (v : ival) : ival :=
  match v with
  | ISet [] => iv_bottom
  | ISet _ | ITop _ => iv_extract_bits sc start stop v
  | IFloat32 fv =>
      if Z.eqb size 32 then
        let one '(b, e) := iv_extract_bits sc start stop (iv_inject_range sc (Some b) (Some e)) in
        fold_join_ranges sc one (FvalBits.bits_of_float32_list fv) iv_bottom
      else iv_top
  | IFloat64 fv =>
      if Z.eqb size 64 then
        let one '(b, e) := iv_extract_bits sc start stop (iv_inject_range sc (Some b) (Some e)) in
        fold_join_ranges sc one (FvalBits.bits_of_float64_list fv) iv_bottom
      else iv_top
  end.

Theorem ival_extract_bits_v2_wf : forall sc start stop size v,
  0 <= sc -> wf_ival sc v ->
  wf_ival sc (ival_extract_bits_v2 sc start stop size v).
Proof.
  intros sc start stop size v Hsc Hwf.
  destruct v as [[| x xs] | fv | fv | t]; simpl;
    try (apply iv_bottom_wf; exact Hsc);
    try (apply iv_extract_bits_wf; assumption).
  - destruct (Z.eqb size 32); [| apply (iv_top_wf sc)].
    apply fold_join_ranges_wf; [| apply iv_bottom_wf; exact Hsc].
    intros [b e] _. apply iv_extract_bits_wf; [exact Hsc | apply iv_inject_range_wf; exact Hsc].
  - destruct (Z.eqb size 64); [| apply (iv_top_wf sc)].
    apply fold_join_ranges_wf; [| apply iv_bottom_wf; exact Hsc].
    intros [b e] _. apply iv_extract_bits_wf; [exact Hsc | apply iv_inject_range_wf; exact Hsc].
Qed.

Theorem ival_extract_bits_v2_sound_int : forall sc start stop size v x,
  0 <= sc -> wf_ival sc v ->
  0 <= start -> start <= stop ->
  gamma_ival_int v x ->
  gamma_ival_int (ival_extract_bits_v2 sc start stop size v) (z_extract_bits start stop x).
Proof.
  intros sc start stop size v x Hsc Hwf Hst Hle Hx.
  destruct v as [[| a xs] | fv | fv | t]; simpl in *; try contradiction;
    apply iv_extract_bits_sound; assumption.
Qed.

Theorem ival_extract_bits_v2_sound_f32 : forall sc start stop fv (f : float32),
  0 <= sc -> FvalSpec.wf fv ->
  0 <= start -> start <= stop ->
  FvalCompCertBridge.gamma_cc32 fv f ->
  gamma_ival_int (ival_extract_bits_v2 sc start stop 32 (IFloat32 fv))
                 (z_extract_bits start stop (Int.signed (Float32.to_bits f))).
Proof.
  intros sc start stop fv f Hsc Hwf Hst Hle Hg.
  simpl.
  pose proof (FvalCompCertBridge.compcert_float32_bits_of_float32_list_sound fv f Hwf Hg) as Hin.
  unfold in_z_ranges, FvalApi.bits_of_float32_list in Hin.
  apply Exists_exists in Hin.
  destruct Hin as [[b e] [Hmem [Hlo Hhi]]]. simpl in Hlo, Hhi.
  eapply fold_join_ranges_sound_In with (r := (b, e));
    [intros [b' e'] _; apply iv_extract_bits_wf; [exact Hsc | apply iv_inject_range_wf; exact Hsc]
    | apply iv_bottom_wf; exact Hsc
    | exact Hmem |].
  apply iv_extract_bits_sound; [exact Hsc | apply iv_inject_range_wf; exact Hsc | exact Hst | exact Hle |].
  apply iv_inject_range_sound; unfold IvalSpec.bound_le, IvalSpec.bound_ge; simpl; assumption.
Qed.

Theorem ival_extract_bits_v2_sound_f64 : forall sc start stop fv (f : float),
  0 <= sc -> FvalSpec.wf fv ->
  0 <= start -> start <= stop ->
  FvalCompCertBridge.gamma_cc64 fv f ->
  gamma_ival_int (ival_extract_bits_v2 sc start stop 64 (IFloat64 fv))
                 (z_extract_bits start stop (Int64.signed (Float.to_bits f))).
Proof.
  intros sc start stop fv f Hsc Hwf Hst Hle Hg.
  simpl.
  pose proof (FvalCompCertBridge.compcert_float_bits_of_float64_list_sound fv f Hwf Hg) as Hin.
  unfold in_z_ranges, FvalApi.bits_of_float64_list in Hin.
  apply Exists_exists in Hin.
  destruct Hin as [[b e] [Hmem [Hlo Hhi]]]. simpl in Hlo, Hhi.
  eapply fold_join_ranges_sound_In with (r := (b, e));
    [intros [b' e'] _; apply iv_extract_bits_wf; [exact Hsc | apply iv_inject_range_wf; exact Hsc]
    | apply iv_bottom_wf; exact Hsc
    | exact Hmem |].
  apply iv_extract_bits_sound; [exact Hsc | apply iv_inject_range_wf; exact Hsc | exact Hst | exact Hle |].
  apply iv_inject_range_sound; unfold IvalSpec.bound_le, IvalSpec.bound_ge; simpl; assumption.
Qed.

(** ========================================================================= *)
(** Section 4: [ival_subdivide], [ival_cardinal], [ival_cardinal_zero_or_one] *)
(** ========================================================================= *)

Definition ival_subdivide (sc : Z) (v : ival) : option (ival * ival) :=
  match v with
  | ISet _ | ITop _ => iv_subdivide sc v
  | IFloat32 fv =>
      match FvalExt.fval_subdivide 24 128 f32_prec_gt_1 f32_prec_lt_emax fv with
      | Some (f1, f2) => Some (IFloat32 f1, IFloat32 f2)
      | None => None
      end
  | IFloat64 fv =>
      match FvalExt.fval_subdivide 53 1024 f64_prec_gt_1 f64_prec_lt_emax fv with
      | Some (f1, f2) => Some (IFloat64 f1, IFloat64 f2)
      | None => None
      end
  end.

Theorem ival_subdivide_spec : forall sc v v1 v2,
  wf_ival sc v ->
  ival_subdivide sc v = Some (v1, v2) ->
  wf_ival sc v1 /\ wf_ival sc v2 /\
  (forall c, gamma_ival v c <-> gamma_ival v1 c \/ gamma_ival v2 c) /\
  (forall c, ~ (gamma_ival v1 c /\ gamma_ival v2 c)).
Proof.
  intros sc v v1 v2 Hwf Hsub.
  destruct v as [s | fv | fv | t]; simpl in Hsub.
  - destruct (is_subdivide s) as [[s1 s2]|] eqn:E; [| discriminate].
    inversion Hsub; subst v1 v2.
    destruct (is_subdivide_spec sc s s1 s2 Hwf E) as [H1 [H2 [Hcov [Hdisj _]]]].
    split; [exact H1 | split; [exact H2 | split]].
    + intros [z | f | f]; simpl.
      * apply Hcov.
      * specialize (Hcov 0). unfold gamma_int_set in Hcov. tauto.
      * specialize (Hcov 0). unfold gamma_int_set in Hcov. tauto.
    + intros [z | f | f] [Hc1 Hc2]; simpl in *.
      * exact (Hdisj z (conj Hc1 Hc2)).
      * destruct Hc1 as [H0 _], Hc2 as [H0' _]. exact (Hdisj 0 (conj H0 H0')).
      * destruct Hc1 as [H0 _], Hc2 as [H0' _]. exact (Hdisj 0 (conj H0 H0')).
  - destruct (FvalExt.fval_subdivide 24 128 f32_prec_gt_1 f32_prec_lt_emax fv) as [[f1 f2]|] eqn:E; [| discriminate].
    inversion Hsub; subst v1 v2.
    pose proof (FvalExt.fval_subdivide_wf 24 128 f32_prec_gt_1 f32_prec_lt_emax fv f1 f2 Hwf E) as [H1 H2].
    split; [exact H1 | split; [exact H2 | split]].
    + intros [z | f | f]; simpl; try tauto.
      apply (FvalExt.fval_subdivide_sound 24 128 f32_prec_gt_1 f32_prec_lt_emax fv f1 f2 Hwf E).
    + intros [z | f | f] [Hc1 Hc2]; simpl in *; try contradiction.
      exact (FvalExt.fval_subdivide_disjoint 24 128 f32_prec_gt_1 f32_prec_lt_emax fv f1 f2 Hwf E f (conj Hc1 Hc2)).
  - destruct (FvalExt.fval_subdivide 53 1024 f64_prec_gt_1 f64_prec_lt_emax fv) as [[f1 f2]|] eqn:E; [| discriminate].
    inversion Hsub; subst v1 v2.
    pose proof (FvalExt.fval_subdivide_wf 53 1024 f64_prec_gt_1 f64_prec_lt_emax fv f1 f2 Hwf E) as [H1 H2].
    split; [exact H1 | split; [exact H2 | split]].
    + intros [z | f | f]; simpl; try tauto.
      apply (FvalExt.fval_subdivide_sound 53 1024 f64_prec_gt_1 f64_prec_lt_emax fv f1 f2 Hwf E).
    + intros [z | f | f] [Hc1 Hc2]; simpl in *; try contradiction.
      exact (FvalExt.fval_subdivide_disjoint 53 1024 f64_prec_gt_1 f64_prec_lt_emax fv f1 f2 Hwf E f (conj Hc1 Hc2)).
  - destruct (IvalExtended.subdivide t) as [[t1 t2]|] eqn:E; [| discriminate].
    inversion Hsub; subst v1 v2.
    pose proof (IvalExtended.subdivide_wf t t1 t2 Hwf E) as [H1 H2].
    split; [apply iv_of_itv_wf; exact H1 | split; [apply iv_of_itv_wf; exact H2 | split]].
    + intro c. rewrite !iv_of_itv_sound_cscalar by assumption.
      destruct c as [z | f | f]; simpl.
      * apply IvalExtended.subdivide_cover; assumption.
      * rewrite (IvalExtended.subdivide_cover t t1 t2 Hwf E 0). tauto.
      * rewrite (IvalExtended.subdivide_cover t t1 t2 Hwf E 0). tauto.
    + intros c [Hc1 Hc2].
      rewrite iv_of_itv_sound_cscalar in Hc1 by exact H1.
      rewrite iv_of_itv_sound_cscalar in Hc2 by exact H2.
      destruct c as [z | f | f]; simpl in *.
      * exact (IvalExtended.subdivide_disjoint t t1 t2 Hwf E z (conj Hc1 Hc2)).
      * destruct Hc1 as [H0 _], Hc2 as [H0' _].
        exact (IvalExtended.subdivide_disjoint t t1 t2 Hwf E 0 (conj H0 H0')).
      * destruct Hc1 as [H0 _], Hc2 as [H0' _].
        exact (IvalExtended.subdivide_disjoint t t1 t2 Hwf E 0 (conj H0 H0')).
Qed.

Definition ival_cardinal (v : ival) : option Z := iv_cardinal v.

Definition ival_cardinal_zero_or_one (v : ival) : bool :=
  match v with
  | ISet s => is_cardinal_zero_or_one s
  | ITop t => IvalExtended.cardinal_zero_or_one t
  | IFloat32 fv => FvalExt.is_singleton 24 128 fv
  | IFloat64 fv => FvalExt.is_singleton 53 1024 fv
  end.

Theorem ival_cardinal_zero_or_one_int_iff : forall sc v,
  wf_ival sc v -> ival_is_int_only v ->
  (ival_cardinal_zero_or_one v = true <->
   forall x y, gamma_ival_int v x -> gamma_ival_int v y -> x = y).
Proof.
  intros sc [s | fv | fv | t] Hwf Hint; simpl in *; try contradiction.
  - destruct s as [| a [| b rest]]; simpl.
    + split; [intros _ x y [] | intros _; reflexivity].
    + split; [intros _ x y [<- | []] [<- | []]; reflexivity | intros _; reflexivity].
    + destruct Hwf as [[Hab _] _].
      split; [discriminate | intro Huniq; specialize (Huniq a b (or_introl eq_refl) (or_intror (or_introl eq_refl))); lia].
  - apply IvalExtended.cardinal_zero_or_one_spec; exact Hwf.
Qed.

Theorem ival_cardinal_zero_or_one_f32_iff : forall sc fv,
  wf_ival sc (IFloat32 fv) ->
  (ival_cardinal_zero_or_one (IFloat32 fv) = true <->
   exists x, forall y, gamma_ival_f32 (IFloat32 fv) y <-> y = x).
Proof.
  intros sc fv Hwf. simpl.
  apply FvalExt.is_singleton_sound; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hwf].
Qed.

Theorem ival_cardinal_zero_or_one_f64_iff : forall sc fv,
  wf_ival sc (IFloat64 fv) ->
  (ival_cardinal_zero_or_one (IFloat64 fv) = true <->
   exists x, forall y, gamma_ival_f64 (IFloat64 fv) y <-> y = x).
Proof.
  intros sc fv Hwf. simpl.
  apply FvalExt.is_singleton_sound; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hwf].
Qed.
