From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec IvalLattice IvalBitwise.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice.
From CvalueVerified Require Import CvalTypes CvalSpec.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** CvalLattice.v: Complete lattice operations on Cvalue.V (inclusion, join,  *)
(** narrow, widen) and Offsetmap_lattice_with_isotropy.S bit-slice operations *)
(** with full well-formedness, soundness, and algebraic law proofs.           *)
(** ========================================================================= *)

Lemma f32_prec_gt_1 : 1 < 24.
Proof. lia. Qed.

Lemma f32_prec_lt_emax : 24 < 128.
Proof. lia. Qed.

Lemma f64_prec_gt_1 : 1 < 53.
Proof. lia. Qed.

Lemma f64_prec_lt_emax : 53 < 1024.
Proof. lia. Qed.

(** ========================================================================= *)
(** Part 1: Self-contained lattice helpers on CvalTypes.ival                  *)
(** ========================================================================= *)

Definition iv_is_included (v1 v2 : ival) : bool :=
  match v1, v2 with
  | ISet [], _ => true
  | _, ISet [] => false
  | ISet s1, ISet s2 => sorted_subset_b s1 s2
  | ISet s1, ITop iv2 => forallb (fun z => IvalSpec.mem z iv2) s1
  | ITop iv1, ITop iv2 => IvalSpec.is_included iv1 iv2
  | IFloat32 fv1, IFloat32 fv2 => FvalLattice.is_included 24 128 fv1 fv2
  | IFloat64 fv1, IFloat64 fv2 => FvalLattice.is_included 53 1024 fv1 fv2
  | _, _ => false
  end.

Definition cv_lat_iv_join (sc : Z) (v1 v2 : ival) : option ival :=
  match v1, v2 with
  | ISet [], v2 => Some v2
  | v1, ISet [] => Some v1
  | ISet s1, ISet s2 =>
      let u := sorted_union s1 s2 in
      if Z.leb (Z.of_nat (length u)) sc then Some (ISet u)
      else Some (ITop (IvalLattice.join (int_set_to_itv s1) (int_set_to_itv s2)))
  | ISet s1, ITop iv2 => Some (ITop (IvalLattice.join (int_set_to_itv s1) iv2))
  | ITop iv1, ISet s2 => Some (ITop (IvalLattice.join iv1 (int_set_to_itv s2)))
  | ITop iv1, ITop iv2 => Some (ITop (IvalLattice.join iv1 iv2))
  | IFloat32 fv1, IFloat32 fv2 => Some (IFloat32 (FvalLattice.join 24 128 fv1 fv2))
  | IFloat64 fv1, IFloat64 fv2 => Some (IFloat64 (FvalLattice.join 53 1024 fv1 fv2))
  | _, _ => None
  end.

Definition iv_narrow (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => ISet []
  | ISet s1, ISet s2 => ISet (sorted_inter s1 s2)
  | ISet s1, ITop iv2 => ISet (List.filter (fun z => IvalSpec.mem z iv2) s1)
  | ITop iv1, ISet s2 => ISet (List.filter (fun z => IvalSpec.mem z iv1) s2)
  | ITop iv1, ITop iv2 =>
      match IvalLattice.narrow iv1 iv2 with
      | IvalSpec.Bottom => ISet []
      | IvalSpec.Value iv => ITop iv
      end
  | IFloat32 fv1, IFloat32 fv2 =>
      match FvalLattice.narrow 24 128 fv1 fv2 with
      | FvalSpec.Bottom => ISet []
      | FvalSpec.Value fv => IFloat32 fv
      end
  | IFloat64 fv1, IFloat64 fv2 =>
      match FvalLattice.narrow 53 1024 fv1 fv2 with
      | FvalSpec.Bottom => ISet []
      | FvalSpec.Value fv => IFloat64 fv
      end
  | ISet s, IFloat32 fv | IFloat32 fv, ISet s =>
      if sorted_mem_b 0 s && FvalSpec.contains_pos_zero 24 128 fv
      then IFloat32 (FvalSpec.singleton 24 128 (flt_pos_zero 24 128))
      else ISet []
  | ITop iv, IFloat32 fv | IFloat32 fv, ITop iv =>
      if IvalSpec.mem 0 iv && FvalSpec.contains_pos_zero 24 128 fv
      then IFloat32 (FvalSpec.singleton 24 128 (flt_pos_zero 24 128))
      else ISet []
  | ISet s, IFloat64 fv | IFloat64 fv, ISet s =>
      if sorted_mem_b 0 s && FvalSpec.contains_pos_zero 53 1024 fv
      then IFloat64 (FvalSpec.singleton 53 1024 (flt_pos_zero 53 1024))
      else ISet []
  | ITop iv, IFloat64 fv | IFloat64 fv, ITop iv =>
      if IvalSpec.mem 0 iv && FvalSpec.contains_pos_zero 53 1024 fv
      then IFloat64 (FvalSpec.singleton 53 1024 (flt_pos_zero 53 1024))
      else ISet []
  | IFloat32 _, IFloat64 _ | IFloat64 _, IFloat32 _ => ISet []
  end.

Definition iv_widen (sc : Z) (hints : list Z) (v1 v2 : ival) : option ival :=
  match v1, v2 with
  | ISet [], v2 => Some v2
  | v1, ISet [] => Some v1
  | ISet s1, ISet s2 =>
      let u := sorted_union s1 s2 in
      if Z.leb (Z.of_nat (length u)) sc then Some (ISet u)
      else Some (ITop (IvalLattice.widen hints (int_set_to_itv s1) (int_set_to_itv s2)))
  | ISet s1, ITop iv2 => Some (ITop (IvalLattice.widen hints (int_set_to_itv s1) iv2))
  | ITop iv1, ISet s2 => Some (ITop (IvalLattice.widen hints iv1 (int_set_to_itv s2)))
  | ITop iv1, ITop iv2 => Some (ITop (IvalLattice.widen hints iv1 iv2))
  | IFloat32 fv1, IFloat32 fv2 =>
      Some (IFloat32 (FvalLattice.widen 24 128 f32_prec_gt_1 f32_prec_lt_emax [] fv1 fv2))
  | IFloat64 fv1, IFloat64 fv2 =>
      Some (IFloat64 (FvalLattice.widen 53 1024 f64_prec_gt_1 f64_prec_lt_emax [] fv1 fv2))
  | _, _ => None
  end.

Lemma sorted_inter_length_le : forall l1 l2,
  (length (sorted_inter l1 l2) <= length l1)%nat.
Proof.
  induction l1 as [| x xs IH1]; intros l2; simpl; [lia |].
  induction l2 as [| y ys IH2]; simpl; [lia |].
  destruct (Z.ltb x y).
  - specialize (IH1 (y :: ys)). lia.
  - destruct (Z.eqb x y); simpl.
    + specialize (IH1 ys). lia.
    + exact IH2.
Qed.

Lemma filter_length_le : forall {A : Type} (p : A -> bool) (l : list A),
  (length (List.filter p l) <= length l)%nat.
Proof.
  intros A p l. induction l as [| x xs IH]; simpl; [lia |].
  destruct (p x); simpl; lia.
Qed.

Local Arguments sorted_union _ _ : simpl never.
Local Arguments sorted_inter _ _ : simpl never.
Local Arguments sorted_subset_b _ _ : simpl never.
Local Arguments sorted_mem_b _ _ : simpl never.
Local Arguments int_set_to_itv _ : simpl never.

Lemma iv_is_included_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  iv_is_included v1 v2 = true ->
  forall c, gamma_ival v1 c -> gamma_ival v2 c.
Proof.
  intros sc [[| x1 xs1] | fv1 | fv1 | iv1] [[| x2 xs2] | fv2 | fv2 | iv2] H1 H2 Hinc c Hgam;
    cbn [iv_is_included wf_ival] in *; try discriminate; try (destruct c; simpl in Hgam; tauto).
  - destruct H1 as [Hso1 _], H2 as [Hso2 _].
    rewrite sorted_subset_b_iff in Hinc by assumption.
    destruct c as [z | f | f]; simpl in *.
    + apply Hinc; exact Hgam.
    + destruct Hgam as [Hin ->]. split; [apply Hinc; exact Hin | reflexivity].
    + destruct Hgam as [Hin ->]. split; [apply Hinc; exact Hin | reflexivity].
  - rewrite forallb_forall in Hinc.
    destruct c as [z | f | f]; simpl in *.
    + apply IvalSpec.mem_iff; apply Hinc; exact Hgam.
    + destruct Hgam as [Hin ->]. split; [apply IvalSpec.mem_iff; apply Hinc; exact Hin | reflexivity].
    + destruct Hgam as [Hin ->]. split; [apply IvalSpec.mem_iff; apply Hinc; exact Hin | reflexivity].
  - destruct c as [z | f | f]; cbn [gamma_ival] in *; try contradiction.
    eapply FvalLattice.is_included_sound; [exact f32_prec_gt_1 | exact f32_prec_lt_emax | exact H1 | exact H2 | exact Hinc | exact Hgam].
  - destruct c as [z | f | f]; cbn [gamma_ival] in *; try contradiction.
    eapply FvalLattice.is_included_sound; [exact f64_prec_gt_1 | exact f64_prec_lt_emax | exact H1 | exact H2 | exact Hinc | exact Hgam].
  - destruct c as [z | f | f]; cbn [gamma_ival] in *.
    + exact (IvalSpec.is_included_sound iv1 iv2 H1 H2 Hinc z Hgam).
    + destruct Hgam as [H0 ->]. split; [exact (IvalSpec.is_included_sound iv1 iv2 H1 H2 Hinc 0 H0) | reflexivity].
    + destruct Hgam as [H0 ->]. split; [exact (IvalSpec.is_included_sound iv1 iv2 H1 H2 Hinc 0 H0) | reflexivity].
Qed.

Lemma iv_join_wf : forall sc v1 v2 r,
  wf_ival sc v1 -> wf_ival sc v2 ->
  cv_lat_iv_join sc v1 v2 = Some r ->
  wf_ival sc r /\
  ((ival_non_bottom v1 \/ ival_non_bottom v2) -> ival_non_bottom r) /\
  (ival_is_int_only v1 -> ival_is_int_only v2 -> ival_is_int_only r).
Proof.
  intros sc [[| x1 xs1] | fv1 | fv1 | iv1] [[| x2 xs2] | fv2 | fv2 | iv2] r H1 H2 Heq;
    cbn [cv_lat_iv_join wf_ival ival_non_bottom ival_is_int_only] in *; try discriminate;
    try (inversion Heq; subst; split; [exact H2 | split; [intros [H | H]; [contradiction | exact H] | intros _ H; exact H]]);
    try (inversion Heq; subst; split; [exact H1 | split; [intros [H | H]; [exact H | contradiction] | intros H _; exact H]]).
  - destruct H1 as [Hso1 _], H2 as [Hso2 _].
    destruct (Z.leb_spec (Z.of_nat (length (sorted_union (x1 :: xs1) (x2 :: xs2)))) sc) as [Hle | Hgt];
      inversion Heq; subst; cbn [wf_ival ival_non_bottom ival_is_int_only].
    + split.
      * split; [apply sorted_union_sorted; assumption | exact Hle].
      * split; [| intros _ _; exact I].
        intros _. destruct (sorted_union (x1 :: xs1) (x2 :: xs2)) eqn:Hu; [| exact I].
        assert (Hin : In x1 (sorted_union (x1 :: xs1) (x2 :: xs2))).
        { rewrite sorted_union_In. left; left; reflexivity. }
        rewrite Hu in Hin. exact Hin.
    + split; [| split; [intros _; exact I | intros _ _; exact I]].
      apply IvalLattice.join_wf; apply int_set_to_itv_wf; assumption.
  - inversion Heq; subst; cbn [wf_ival ival_non_bottom ival_is_int_only].
    split; [| split; [intros _; exact I | intros _ _; exact I]].
    destruct H1 as [Hso1 _].
    apply IvalLattice.join_wf; [apply int_set_to_itv_wf; exact Hso1 | exact H2].
  - inversion Heq; subst; cbn [wf_ival ival_non_bottom ival_is_int_only].
    split; [| split; [intros _; exact I | intros H _; contradiction]].
    apply FvalLattice.join_wf; [exact f32_prec_gt_1 | exact f32_prec_lt_emax | exact H1 | exact H2].
  - inversion Heq; subst; cbn [wf_ival ival_non_bottom ival_is_int_only].
    split; [| split; [intros _; exact I | intros H _; contradiction]].
    apply FvalLattice.join_wf; [exact f64_prec_gt_1 | exact f64_prec_lt_emax | exact H1 | exact H2].
  - inversion Heq; subst; cbn [wf_ival ival_non_bottom ival_is_int_only].
    split; [| split; [intros _; exact I | intros _ _; exact I]].
    destruct H2 as [Hso2 _].
    apply IvalLattice.join_wf; [exact H1 | apply int_set_to_itv_wf; exact Hso2].
  - inversion Heq; subst; cbn [wf_ival ival_non_bottom ival_is_int_only].
    split; [| split; [intros _; exact I | intros _ _; exact I]].
    apply IvalLattice.join_wf; assumption.
Qed.

Lemma iv_join_sound : forall sc v1 v2 r,
  wf_ival sc v1 -> wf_ival sc v2 ->
  cv_lat_iv_join sc v1 v2 = Some r ->
  forall c, (gamma_ival v1 c \/ gamma_ival v2 c) -> gamma_ival r c.
Proof.
  intros sc [[| x1 xs1] | fv1 | fv1 | iv1] [[| x2 xs2] | fv2 | fv2 | iv2] r H1 H2 Heq c Hgam;
    cbn [cv_lat_iv_join wf_ival] in *; try discriminate;
    try (inversion Heq; subst; destruct Hgam as [H | H]; [destruct c; simpl in H; tauto | exact H]);
    try (inversion Heq; subst; destruct Hgam as [H | H]; [exact H | destruct c; simpl in H; tauto]).
  - destruct H1 as [Hso1 _], H2 as [Hso2 _].
    destruct (Z.leb_spec (Z.of_nat (length (sorted_union (x1 :: xs1) (x2 :: xs2)))) sc) as [Hle | Hgt];
      inversion Heq; subst.
    + destruct c as [z | f | f]; cbn [gamma_ival] in *.
      * rewrite sorted_union_In. exact Hgam.
      * destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity; rewrite sorted_union_In; auto.
      * destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity; rewrite sorted_union_In; auto.
    + destruct c as [z | f | f]; simpl in *.
      * destruct Hgam as [Hg | Hg].
        -- apply IvalLattice.join_sound_l; try (apply int_set_to_itv_wf; assumption).
           apply int_set_to_itv_sound; assumption.
        -- apply IvalLattice.join_sound_r; try (apply int_set_to_itv_wf; assumption).
           apply int_set_to_itv_sound; assumption.
      * destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity.
        -- apply IvalLattice.join_sound_l; try (apply int_set_to_itv_wf; assumption).
           apply int_set_to_itv_sound; assumption.
        -- apply IvalLattice.join_sound_r; try (apply int_set_to_itv_wf; assumption).
           apply int_set_to_itv_sound; assumption.
      * destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity.
        -- apply IvalLattice.join_sound_l; try (apply int_set_to_itv_wf; assumption).
           apply int_set_to_itv_sound; assumption.
        -- apply IvalLattice.join_sound_r; try (apply int_set_to_itv_wf; assumption).
           apply int_set_to_itv_sound; assumption.
  - destruct H1 as [Hso1 _]. inversion Heq; subst.
    destruct c as [z | f | f]; simpl in *.
    + destruct Hgam as [Hg | Hg].
      * apply IvalLattice.join_sound_l; try (apply int_set_to_itv_wf; exact Hso1); try exact H2.
        apply int_set_to_itv_sound; assumption.
      * apply IvalLattice.join_sound_r; try (apply int_set_to_itv_wf; exact Hso1); try exact H2; exact Hg.
    + destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity.
      * apply IvalLattice.join_sound_l; try (apply int_set_to_itv_wf; exact Hso1); try exact H2.
        apply int_set_to_itv_sound; assumption.
      * apply IvalLattice.join_sound_r; try (apply int_set_to_itv_wf; exact Hso1); try exact H2; exact Hg.
    + destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity.
      * apply IvalLattice.join_sound_l; try (apply int_set_to_itv_wf; exact Hso1); try exact H2.
        apply int_set_to_itv_sound; assumption.
      * apply IvalLattice.join_sound_r; try (apply int_set_to_itv_wf; exact Hso1); try exact H2; exact Hg.
  - inversion Heq; subst. destruct c as [z | f | f]; simpl in *; try (destruct Hgam; contradiction).
    apply FvalLattice.join_sound; [exact f32_prec_gt_1 | exact f32_prec_lt_emax | exact H1 | exact H2 | exact Hgam].
  - inversion Heq; subst. destruct c as [z | f | f]; simpl in *; try (destruct Hgam; contradiction).
    apply FvalLattice.join_sound; [exact f64_prec_gt_1 | exact f64_prec_lt_emax | exact H1 | exact H2 | exact Hgam].
  - destruct H2 as [Hso2 _]. inversion Heq; subst.
    destruct c as [z | f | f]; simpl in *.
    + destruct Hgam as [Hg | Hg].
      * apply IvalLattice.join_sound_l; try exact H1; try (apply int_set_to_itv_wf; exact Hso2); exact Hg.
      * apply IvalLattice.join_sound_r; try exact H1; try (apply int_set_to_itv_wf; exact Hso2).
        apply int_set_to_itv_sound; assumption.
    + destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity.
      * apply IvalLattice.join_sound_l; try exact H1; try (apply int_set_to_itv_wf; exact Hso2); exact Hg.
      * apply IvalLattice.join_sound_r; try exact H1; try (apply int_set_to_itv_wf; exact Hso2).
        apply int_set_to_itv_sound; assumption.
    + destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity.
      * apply IvalLattice.join_sound_l; try exact H1; try (apply int_set_to_itv_wf; exact Hso2); exact Hg.
      * apply IvalLattice.join_sound_r; try exact H1; try (apply int_set_to_itv_wf; exact Hso2).
        apply int_set_to_itv_sound; assumption.
  - inversion Heq; subst.
    destruct c as [z | f | f]; simpl in *.
    + destruct Hgam as [Hg | Hg]; [apply IvalLattice.join_sound_l | apply IvalLattice.join_sound_r]; assumption.
    + destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity;
        [apply IvalLattice.join_sound_l | apply IvalLattice.join_sound_r]; assumption.
    + destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity;
        [apply IvalLattice.join_sound_l | apply IvalLattice.join_sound_r]; assumption.
Qed.

Lemma iv_narrow_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_narrow v1 v2) /\
  (ival_is_int_only v1 -> ival_is_int_only v2 -> ival_is_int_only (iv_narrow v1 v2)).
Proof.
  intros sc [[| x1 xs1] | fv1 | fv1 | iv1] [[| x2 xs2] | fv2 | fv2 | iv2] Hsc H1 H2;
    cbn [iv_narrow wf_ival ival_is_int_only] in *;
    try (split; [split; [exact I | simpl; lia] | intros _ _; exact I]).
  - destruct H1 as [Hso1 Hlen1], H2 as [Hso2 Hlen2].
    split; [| intros _ _; exact I].
    split; [apply sorted_inter_sorted; assumption |].
    pose proof (sorted_inter_length_le (x1 :: xs1) (x2 :: xs2)). lia.
  - destruct (sorted_mem_b 0 (x1 :: xs1) && FvalSpec.contains_pos_zero 24 128 fv2).
    + split; [apply FvalSpec.singleton_wf; lia | intros _ H; contradiction].
    + split; [split; [exact I | simpl; lia] | intros _ H; contradiction].
  - destruct (sorted_mem_b 0 (x1 :: xs1) && FvalSpec.contains_pos_zero 53 1024 fv2).
    + split; [apply FvalSpec.singleton_wf; lia | intros _ H; contradiction].
    + split; [split; [exact I | simpl; lia] | intros _ H; contradiction].
  - destruct H1 as [Hso1 Hlen1].
    split; [| intros _ _; exact I].
    split; [apply sorted_filter_sorted; exact Hso1 |].
    pose proof (filter_length_le (fun z => IvalSpec.mem z iv2) (x1 :: xs1)). lia.
  - destruct (sorted_mem_b 0 (x2 :: xs2) && FvalSpec.contains_pos_zero 24 128 fv1).
    + split; [apply FvalSpec.singleton_wf; lia | intros H _; contradiction].
    + split; [split; [exact I | simpl; lia] | intros H _; contradiction].
  - destruct (FvalLattice.narrow 24 128 fv1 fv2) eqn:Hnar.
    + split; [split; [exact I | simpl; lia] | intros H _; contradiction].
    + split; [eapply FvalLattice.narrow_wf; [exact f32_prec_gt_1 | exact f32_prec_lt_emax | exact H1 | exact H2 | exact Hnar]
             | intros H _; contradiction].
  - destruct (IvalSpec.mem 0 iv2 && FvalSpec.contains_pos_zero 24 128 fv1).
    + split; [apply FvalSpec.singleton_wf; lia | intros H _; contradiction].
    + split; [split; [exact I | simpl; lia] | intros H _; contradiction].
  - destruct (sorted_mem_b 0 (x2 :: xs2) && FvalSpec.contains_pos_zero 53 1024 fv1).
    + split; [apply FvalSpec.singleton_wf; lia | intros H _; contradiction].
    + split; [split; [exact I | simpl; lia] | intros H _; contradiction].
  - destruct (FvalLattice.narrow 53 1024 fv1 fv2) eqn:Hnar.
    + split; [split; [exact I | simpl; lia] | intros H _; contradiction].
    + split; [eapply FvalLattice.narrow_wf; [exact f64_prec_gt_1 | exact f64_prec_lt_emax | exact H1 | exact H2 | exact Hnar]
             | intros H _; contradiction].
  - destruct (IvalSpec.mem 0 iv2 && FvalSpec.contains_pos_zero 53 1024 fv1).
    + split; [apply FvalSpec.singleton_wf; lia | intros H _; contradiction].
    + split; [split; [exact I | simpl; lia] | intros H _; contradiction].
  - destruct H2 as [Hso2 Hlen2].
    split; [| intros _ _; exact I].
    split; [apply sorted_filter_sorted; exact Hso2 |].
    pose proof (filter_length_le (fun z => IvalSpec.mem z iv1) (x2 :: xs2)). lia.
  - destruct (IvalSpec.mem 0 iv1 && FvalSpec.contains_pos_zero 24 128 fv2).
    + split; [apply FvalSpec.singleton_wf; lia | intros _ H; contradiction].
    + split; [split; [exact I | simpl; lia] | intros _ H; contradiction].
  - destruct (IvalSpec.mem 0 iv1 && FvalSpec.contains_pos_zero 53 1024 fv2).
    + split; [apply FvalSpec.singleton_wf; lia | intros _ H; contradiction].
    + split; [split; [exact I | simpl; lia] | intros _ H; contradiction].
  - destruct (IvalLattice.narrow iv1 iv2) as [| iv'] eqn:Hnar.
    + split; [split; [exact I | simpl; lia] | intros _ _; exact I].
    + split; [exact (IvalLattice.narrow_wf iv1 iv2 iv' H1 H2 Hnar) | intros _ _; exact I].
Qed.

Lemma flt_contains_pos_zero_of_gamma : forall prec emax (fv : FvalSpec.fval prec emax),
  1 < prec -> prec < emax ->
  FvalSpec.wf fv ->
  FvalSpec.gamma fv (flt_pos_zero prec emax) ->
  FvalSpec.contains_pos_zero prec emax fv = true.
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf Hgam; simpl in *.
  - discriminate.
  - destruct Hwf as [Hlo [Hhi _]].
    destruct Hgam as [H1 H2].
    rewrite andb_true_iff. split; apply flt_leb_le; try assumption; reflexivity.
Qed.

Lemma iv_narrow_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall c, gamma_ival v1 c -> gamma_ival v2 c ->
  gamma_ival (iv_narrow v1 v2) c.
Proof.
  intros sc [[| x1 xs1] | fv1 | fv1 | iv1] [[| x2 xs2] | fv2 | fv2 | iv2] H1 H2 c Hg1 Hg2;
    cbn [iv_narrow wf_ival] in *;
    try (destruct c; simpl in *; tauto).
  - destruct H1 as [Hso1 _], H2 as [Hso2 _].
    destruct c as [z | f | f]; simpl in *.
    + rewrite sorted_inter_In by assumption. split; assumption.
    + destruct Hg1 as [Ha ->], Hg2 as [Hb _]. split; [rewrite sorted_inter_In by assumption; split; assumption | reflexivity].
    + destruct Hg1 as [Ha ->], Hg2 as [Hb _]. split; [rewrite sorted_inter_In by assumption; split; assumption | reflexivity].
  - destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hg1 as [H0 ->]. destruct H1 as [Hso1 _].
    assert (Hm : sorted_mem_b 0 (x1 :: xs1) = true) by (apply sorted_mem_b_iff; assumption).
    assert (Hpz : FvalSpec.contains_pos_zero 24 128 fv2 = true)
      by (apply flt_contains_pos_zero_of_gamma; [exact f32_prec_gt_1 | exact f32_prec_lt_emax | exact H2 | exact Hg2]).
    rewrite Hm, Hpz. cbn [andb gamma_ival]. apply FvalSpec.singleton_sound; try lia; reflexivity.
  - destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hg1 as [H0 ->]. destruct H1 as [Hso1 _].
    assert (Hm : sorted_mem_b 0 (x1 :: xs1) = true) by (apply sorted_mem_b_iff; assumption).
    assert (Hpz : FvalSpec.contains_pos_zero 53 1024 fv2 = true)
      by (apply flt_contains_pos_zero_of_gamma; [exact f64_prec_gt_1 | exact f64_prec_lt_emax | exact H2 | exact Hg2]).
    rewrite Hm, Hpz. cbn [andb gamma_ival]. apply FvalSpec.singleton_sound; try lia; reflexivity.
  - destruct c as [z | f | f]; cbn [gamma_ival] in *.
    + apply filter_In; split; [exact Hg1 | apply IvalSpec.mem_iff; assumption].
    + destruct Hg1 as [Ha ->], Hg2 as [Hb _].
      split; [apply filter_In; split; [exact Ha | apply IvalSpec.mem_iff; assumption] | reflexivity].
    + destruct Hg1 as [Ha ->], Hg2 as [Hb _].
      split; [apply filter_In; split; [exact Ha | apply IvalSpec.mem_iff; assumption] | reflexivity].
  - destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hg2 as [H0 ->]. destruct H2 as [Hso2 _].
    assert (Hm : sorted_mem_b 0 (x2 :: xs2) = true) by (apply sorted_mem_b_iff; assumption).
    assert (Hpz : FvalSpec.contains_pos_zero 24 128 fv1 = true)
      by (apply flt_contains_pos_zero_of_gamma; [exact f32_prec_gt_1 | exact f32_prec_lt_emax | exact H1 | exact Hg1]).
    rewrite Hm, Hpz. cbn [andb gamma_ival]. apply FvalSpec.singleton_sound; try lia; reflexivity.
  - destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct (FvalLattice.narrow_sound 24 128 fv1 fv2 f32_prec_gt_1 f32_prec_lt_emax H1 H2 f Hg1 Hg2)
      as [fv' [Hnar Hfv']].
    rewrite Hnar. exact Hfv'.
  - destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hg2 as [H0 ->].
    assert (Hm : IvalSpec.mem 0 iv2 = true) by (apply IvalSpec.mem_iff; assumption).
    assert (Hpz : FvalSpec.contains_pos_zero 24 128 fv1 = true)
      by (apply flt_contains_pos_zero_of_gamma; [exact f32_prec_gt_1 | exact f32_prec_lt_emax | exact H1 | exact Hg1]).
    rewrite Hm, Hpz. cbn [andb gamma_ival]. apply FvalSpec.singleton_sound; try lia; reflexivity.
  - destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hg2 as [H0 ->]. destruct H2 as [Hso2 _].
    assert (Hm : sorted_mem_b 0 (x2 :: xs2) = true) by (apply sorted_mem_b_iff; assumption).
    assert (Hpz : FvalSpec.contains_pos_zero 53 1024 fv1 = true)
      by (apply flt_contains_pos_zero_of_gamma; [exact f64_prec_gt_1 | exact f64_prec_lt_emax | exact H1 | exact Hg1]).
    rewrite Hm, Hpz. cbn [andb gamma_ival]. apply FvalSpec.singleton_sound; try lia; reflexivity.
  - destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct (FvalLattice.narrow_sound 53 1024 fv1 fv2 f64_prec_gt_1 f64_prec_lt_emax H1 H2 f Hg1 Hg2)
      as [fv' [Hnar Hfv']].
    rewrite Hnar. exact Hfv'.
  - destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hg2 as [H0 ->].
    assert (Hm : IvalSpec.mem 0 iv2 = true) by (apply IvalSpec.mem_iff; assumption).
    assert (Hpz : FvalSpec.contains_pos_zero 53 1024 fv1 = true)
      by (apply flt_contains_pos_zero_of_gamma; [exact f64_prec_gt_1 | exact f64_prec_lt_emax | exact H1 | exact Hg1]).
    rewrite Hm, Hpz. cbn [andb gamma_ival]. apply FvalSpec.singleton_sound; try lia; reflexivity.
  - destruct c as [z | f | f]; cbn [gamma_ival] in *.
    + apply filter_In; split; [exact Hg2 | apply IvalSpec.mem_iff; assumption].
    + destruct Hg1 as [Ha _], Hg2 as [Hb ->].
      split; [apply filter_In; split; [exact Hb | apply IvalSpec.mem_iff; assumption] | reflexivity].
    + destruct Hg1 as [Ha _], Hg2 as [Hb ->].
      split; [apply filter_In; split; [exact Hb | apply IvalSpec.mem_iff; assumption] | reflexivity].
  - destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hg1 as [H0 ->].
    assert (Hm : IvalSpec.mem 0 iv1 = true) by (apply IvalSpec.mem_iff; assumption).
    assert (Hpz : FvalSpec.contains_pos_zero 24 128 fv2 = true)
      by (apply flt_contains_pos_zero_of_gamma; [exact f32_prec_gt_1 | exact f32_prec_lt_emax | exact H2 | exact Hg2]).
    rewrite Hm, Hpz. cbn [andb gamma_ival]. apply FvalSpec.singleton_sound; try lia; reflexivity.
  - destruct c as [z | f | f]; simpl in *; try contradiction.
    destruct Hg1 as [H0 ->].
    assert (Hm : IvalSpec.mem 0 iv1 = true) by (apply IvalSpec.mem_iff; assumption).
    assert (Hpz : FvalSpec.contains_pos_zero 53 1024 fv2 = true)
      by (apply flt_contains_pos_zero_of_gamma; [exact f64_prec_gt_1 | exact f64_prec_lt_emax | exact H2 | exact Hg2]).
    rewrite Hm, Hpz. cbn [andb gamma_ival]. apply FvalSpec.singleton_sound; try lia; reflexivity.
  - destruct c as [z | f | f]; simpl in *.
    + destruct (IvalLattice.narrow_sound iv1 iv2 H1 H2 z Hg1 Hg2) as [iv' [Hnar Hiv']].
      rewrite Hnar. exact Hiv'.
    + destruct Hg1 as [Ha ->], Hg2 as [Hb _].
      destruct (IvalLattice.narrow_sound iv1 iv2 H1 H2 0 Ha Hb) as [iv' [Hnar Hiv']].
      rewrite Hnar. split; [exact Hiv' | reflexivity].
    + destruct Hg1 as [Ha ->], Hg2 as [Hb _].
      destruct (IvalLattice.narrow_sound iv1 iv2 H1 H2 0 Ha Hb) as [iv' [Hnar Hiv']].
      rewrite Hnar. split; [exact Hiv' | reflexivity].
Qed.

Lemma iv_widen_wf : forall sc hints v1 v2 r,
  wf_ival sc v1 -> wf_ival sc v2 ->
  iv_widen sc hints v1 v2 = Some r ->
  wf_ival sc r /\
  ((ival_non_bottom v1 \/ ival_non_bottom v2) -> ival_non_bottom r) /\
  (ival_is_int_only v1 -> ival_is_int_only v2 -> ival_is_int_only r).
Proof.
  intros sc hints [[| x1 xs1] | fv1 | fv1 | iv1] [[| x2 xs2] | fv2 | fv2 | iv2] r H1 H2 Heq;
    cbn [iv_widen wf_ival ival_non_bottom ival_is_int_only] in *; try discriminate;
    try (inversion Heq; subst; split; [exact H2 | split; [intros [H | H]; [contradiction | exact H] | intros _ H; exact H]]);
    try (inversion Heq; subst; split; [exact H1 | split; [intros [H | H]; [exact H | contradiction] | intros H _; exact H]]).
  - destruct H1 as [Hso1 _], H2 as [Hso2 _].
    destruct (Z.leb_spec (Z.of_nat (length (sorted_union (x1 :: xs1) (x2 :: xs2)))) sc) as [Hle | Hgt];
      inversion Heq; subst; cbn [wf_ival ival_non_bottom ival_is_int_only].
    + split.
      * split; [apply sorted_union_sorted; assumption | exact Hle].
      * split; [| intros _ _; exact I].
        intros _. destruct (sorted_union (x1 :: xs1) (x2 :: xs2)) eqn:Hu; [| exact I].
        assert (Hin : In x1 (sorted_union (x1 :: xs1) (x2 :: xs2))).
        { rewrite sorted_union_In. left; left; reflexivity. }
        rewrite Hu in Hin. exact Hin.
    + split; [| split; [intros _; exact I | intros _ _; exact I]].
      apply IvalLattice.widen_wf; apply int_set_to_itv_wf; assumption.
  - inversion Heq; subst; cbn [wf_ival ival_non_bottom ival_is_int_only].
    split; [| split; [intros _; exact I | intros _ _; exact I]].
    destruct H1 as [Hso1 _].
    apply IvalLattice.widen_wf; [apply int_set_to_itv_wf; exact Hso1 | exact H2].
  - inversion Heq; subst; cbn [wf_ival ival_non_bottom ival_is_int_only].
    split; [| split; [intros _; exact I | intros H _; contradiction]].
    apply FvalLattice.widen_wf; assumption.
  - inversion Heq; subst; cbn [wf_ival ival_non_bottom ival_is_int_only].
    split; [| split; [intros _; exact I | intros H _; contradiction]].
    apply FvalLattice.widen_wf; assumption.
  - inversion Heq; subst; cbn [wf_ival ival_non_bottom ival_is_int_only].
    split; [| split; [intros _; exact I | intros _ _; exact I]].
    destruct H2 as [Hso2 _].
    apply IvalLattice.widen_wf; [exact H1 | apply int_set_to_itv_wf; exact Hso2].
  - inversion Heq; subst; cbn [wf_ival ival_non_bottom ival_is_int_only].
    split; [| split; [intros _; exact I | intros _ _; exact I]].
    apply IvalLattice.widen_wf; assumption.
Qed.

Lemma iv_widen_sound : forall sc hints v1 v2 r,
  wf_ival sc v1 -> wf_ival sc v2 ->
  iv_widen sc hints v1 v2 = Some r ->
  forall c, (gamma_ival v1 c \/ gamma_ival v2 c) -> gamma_ival r c.
Proof.
  intros sc hints [[| x1 xs1] | fv1 | fv1 | iv1] [[| x2 xs2] | fv2 | fv2 | iv2] r H1 H2 Heq c Hgam;
    cbn [iv_widen wf_ival] in *; try discriminate;
    try (inversion Heq; subst; destruct Hgam as [H | H]; [destruct c; simpl in H; tauto | exact H]);
    try (inversion Heq; subst; destruct Hgam as [H | H]; [exact H | destruct c; simpl in H; tauto]).
  - destruct H1 as [Hso1 _], H2 as [Hso2 _].
    destruct (Z.leb_spec (Z.of_nat (length (sorted_union (x1 :: xs1) (x2 :: xs2)))) sc) as [Hle | Hgt];
      inversion Heq; subst.
    + destruct c as [z | f | f]; cbn [gamma_ival] in *.
      * rewrite sorted_union_In. exact Hgam.
      * destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity; rewrite sorted_union_In; auto.
      * destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity; rewrite sorted_union_In; auto.
    + destruct c as [z | f | f]; simpl in *.
      * apply IvalLattice.widen_sound; try (apply int_set_to_itv_wf; assumption).
        destruct Hgam as [Hg | Hg]; [left | right]; apply int_set_to_itv_sound; assumption.
      * destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity;
        apply IvalLattice.widen_sound; try (apply int_set_to_itv_wf; assumption);
        [left | right]; apply int_set_to_itv_sound; assumption.
      * destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity;
        apply IvalLattice.widen_sound; try (apply int_set_to_itv_wf; assumption);
        [left | right]; apply int_set_to_itv_sound; assumption.
  - destruct H1 as [Hso1 _]. inversion Heq; subst.
    destruct c as [z | f | f]; simpl in *.
    + apply IvalLattice.widen_sound; try (apply int_set_to_itv_wf; exact Hso1); try exact H2.
      destruct Hgam as [Hg | Hg]; [left; apply int_set_to_itv_sound; assumption | right; exact Hg].
    + destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity;
      apply IvalLattice.widen_sound; try (apply int_set_to_itv_wf; exact Hso1); try exact H2;
      [left; apply int_set_to_itv_sound; assumption | right; exact Hg].
    + destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity;
      apply IvalLattice.widen_sound; try (apply int_set_to_itv_wf; exact Hso1); try exact H2;
      [left; apply int_set_to_itv_sound; assumption | right; exact Hg].
  - inversion Heq; subst. destruct c as [z | f | f]; simpl in *; try (destruct Hgam; contradiction).
    apply FvalLattice.widen_sound; assumption.
  - inversion Heq; subst. destruct c as [z | f | f]; simpl in *; try (destruct Hgam; contradiction).
    apply FvalLattice.widen_sound; assumption.
  - destruct H2 as [Hso2 _]. inversion Heq; subst.
    destruct c as [z | f | f]; simpl in *.
    + apply IvalLattice.widen_sound; try exact H1; try (apply int_set_to_itv_wf; exact Hso2).
      destruct Hgam as [Hg | Hg]; [left; exact Hg | right; apply int_set_to_itv_sound; assumption].
    + destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity;
      apply IvalLattice.widen_sound; try exact H1; try (apply int_set_to_itv_wf; exact Hso2);
      [left; exact Hg | right; apply int_set_to_itv_sound; assumption].
    + destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity;
      apply IvalLattice.widen_sound; try exact H1; try (apply int_set_to_itv_wf; exact Hso2);
      [left; exact Hg | right; apply int_set_to_itv_sound; assumption].
  - inversion Heq; subst.
    destruct c as [z | f | f]; simpl in *.
    + apply IvalLattice.widen_sound; assumption.
    + destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity;
      apply IvalLattice.widen_sound; auto.
    + destruct Hgam as [[Hg ->] | [Hg ->]]; split; try reflexivity;
      apply IvalLattice.widen_sound; auto.
Qed.

(** ========================================================================= *)
(** Part 2: Sorted-map lattice combinators                                    *)
(** ========================================================================= *)

Fixpoint cv_map_is_included (m1 m2 : list (base_id * ival)) : bool :=
  match m1 with
  | [] => true
  | (k1, v1) :: rest1 =>
      (fix aux (m2 : list (base_id * ival)) : bool :=
        match m2 with
        | [] => false
        | (k2, v2) :: rest2 =>
            if Z.ltb k1 k2 then false
            else if Z.eqb k1 k2 then iv_is_included v1 v2 && cv_map_is_included rest1 rest2
            else aux rest2
        end) m2
  end.

Fixpoint cv_map_merge_opt (f : ival -> ival -> option ival)
  (m1 m2 : list (base_id * ival)) : option (list (base_id * ival)) :=
  match m1 with
  | [] => Some m2
  | (k1, v1) :: rest1 =>
      (fix aux (m2 : list (base_id * ival)) : option (list (base_id * ival)) :=
        match m2 with
        | [] => Some ((k1, v1) :: rest1)
        | (k2, v2) :: rest2 =>
            if Z.ltb k1 k2 then
              match cv_map_merge_opt f rest1 ((k2, v2) :: rest2) with
              | Some r => Some ((k1, v1) :: r)
              | None => None
              end
            else if Z.eqb k1 k2 then
              match f v1 v2, cv_map_merge_opt f rest1 rest2 with
              | Some v, Some r => Some ((k1, v) :: r)
              | _, _ => None
              end
            else
              match aux rest2 with
              | Some r => Some ((k2, v2) :: r)
              | None => None
              end
        end) m2
  end.

Fixpoint cv_map_narrow (m1 m2 : list (base_id * ival)) : list (base_id * ival) :=
  match m1 with
  | [] => []
  | (k1, v1) :: rest1 =>
      (fix aux (m2 : list (base_id * ival)) : list (base_id * ival) :=
        match m2 with
        | [] => []
        | (k2, v2) :: rest2 =>
            if Z.ltb k1 k2 then cv_map_narrow rest1 ((k2, v2) :: rest2)
            else if Z.eqb k1 k2 then
              let v := iv_narrow v1 v2 in
              if ival_is_bottom_b v then cv_map_narrow rest1 rest2
              else (k1, v) :: cv_map_narrow rest1 rest2
            else aux rest2
        end) m2
  end.

Lemma cv_map_is_included_spec : forall m1 m2,
  sorted_strict (map fst m1) -> sorted_strict (map fst m2) ->
  cv_map_is_included m1 m2 = true ->
  forall k v1, map_lookup k m1 = Some v1 ->
  exists v2, map_lookup k m2 = Some v2 /\ iv_is_included v1 v2 = true.
Proof.
  induction m1 as [| [k1 v1] rest1 IH1]; intros m2 H1 H2 Hinc k v Hlk.
  - simpl in Hlk; discriminate.
  - cbn [map fst] in H1. rewrite sorted_strict_cons_iff in H1. destruct H1 as [Hrest1 Hlt1].
    induction m2 as [| [k2 v2] rest2 IH2].
    + simpl in Hinc; discriminate.
    + cbn [map fst] in H2. rewrite sorted_strict_cons_iff in H2. destruct H2 as [Hrest2 Hlt2].
      simpl in Hinc.
      destruct (Z.ltb_spec k1 k2) as [H12 | Hge]; [discriminate |].
      destruct (Z.eqb_spec k1 k2) as [Heq | Hne].
      * subst k2. rewrite andb_true_iff in Hinc. destruct Hinc as [Hv Hrest].
        simpl in Hlk. destruct (Z.eqb_spec k1 k) as [-> | Hne1].
        -- inversion Hlk; subst v. exists v2. simpl. rewrite Z.eqb_refl. split; [reflexivity | exact Hv].
        -- destruct (Z.ltb_spec k k1) as [Hkk1 | Hgk1]; [discriminate |].
           destruct (IH1 rest2 Hrest1 Hrest2 Hrest k v Hlk) as [v2' [Hlk2 Hinc2]].
           exists v2'. simpl. destruct (Z.eqb_spec k1 k); [lia |].
           destruct (Z.ltb_spec k k1); [lia | split; assumption].
      * destruct (IH2 Hrest2 Hinc) as [v2' [Hlk2 Hinc2]].
        exists v2'. simpl.
        destruct (Z.eqb_spec k2 k) as [-> | Hne2].
        -- apply map_lookup_In in Hlk2; [| exact Hrest2].
           assert (Hin : In k (map fst rest2)) by (apply in_map_iff; exists (k, v2'); auto).
           specialize (Hlt2 k Hin). lia.
        -- destruct (Z.ltb_spec k k2) as [Hkk2 | Hgk2]; [| split; assumption].
           apply map_lookup_In in Hlk2; [| exact Hrest2].
           assert (Hin : In k (map fst rest2)) by (apply in_map_iff; exists (k, v2'); auto).
           specialize (Hlt2 k Hin). lia.
Qed.

Lemma cv_map_merge_opt_keys : forall f m1 m2 r k,
  cv_map_merge_opt f m1 m2 = Some r ->
  In k (map fst r) <-> In k (map fst m1) \/ In k (map fst m2).
Proof.
  intros f. induction m1 as [| [k1 v1] rest1 IH1]; intros m2 r k Heq.
  - simpl in Heq. inversion Heq; subst. simpl; tauto.
  - revert r Heq. induction m2 as [| [k2 v2] rest2 IH2]; intros r Heq.
    + simpl in Heq. inversion Heq; subst. simpl; tauto.
    + simpl in Heq.
      destruct (Z.ltb_spec k1 k2) as [H12 | Hge].
      * match type of Heq with match ?e with Some _ => _ | None => _ end = _ =>
          change e with (cv_map_merge_opt f rest1 ((k2, v2) :: rest2)) in Heq end.
        destruct (cv_map_merge_opt f rest1 ((k2, v2) :: rest2)) as [r'|] eqn:Er; [| discriminate].
        inversion Heq; subst r. simpl.
        rewrite (IH1 _ _ k Er). simpl. tauto.
      * destruct (Z.eqb_spec k1 k2) as [Heq12 | Hne].
        -- subst k2. destruct (f v1 v2) as [v|]; [| discriminate].
           revert Heq. destruct (cv_map_merge_opt f rest1 rest2) as [r'|] eqn:Er; intro Heq; [| discriminate].
           inversion Heq; subst r. simpl.
           rewrite (IH1 _ _ k Er). tauto.
        -- match type of Heq with context [match ?e with Some _ => _ | None => _ end] =>
             change e with (cv_map_merge_opt f ((k1, v1) :: rest1) rest2) in Heq end.
           revert Heq. destruct (cv_map_merge_opt f ((k1, v1) :: rest1) rest2) as [r'|] eqn:Er; intro Heq; [| discriminate].
           inversion Heq; subst r. simpl.
           rewrite (IH2 r' eq_refl). simpl. tauto.
Qed.

Lemma cv_map_merge_opt_sorted : forall f m1 m2 r,
  sorted_strict (map fst m1) -> sorted_strict (map fst m2) ->
  cv_map_merge_opt f m1 m2 = Some r ->
  sorted_strict (map fst r).
Proof.
  intros f. induction m1 as [| [k1 v1] rest1 IH1]; intros m2 r H1 H2 Heq.
  - simpl in Heq. inversion Heq; subst. exact H2.
  - cbn [map fst] in H1. rewrite sorted_strict_cons_iff in H1. destruct H1 as [Hrest1 Hlt1].
    revert r H2 Heq. induction m2 as [| [k2 v2] rest2 IH2]; intros r H2 Heq.
    + simpl in Heq. inversion Heq; subst.
      cbn [map fst]. rewrite sorted_strict_cons_iff. split; assumption.
    + cbn [map fst] in H2. rewrite sorted_strict_cons_iff in H2. destruct H2 as [Hrest2 Hlt2].
      simpl in Heq.
      destruct (Z.ltb_spec k1 k2) as [H12 | Hge].
      * match type of Heq with match ?e with Some _ => _ | None => _ end = _ =>
          change e with (cv_map_merge_opt f rest1 ((k2, v2) :: rest2)) in Heq end.
        destruct (cv_map_merge_opt f rest1 ((k2, v2) :: rest2)) as [r'|] eqn:Er; [| discriminate].
        inversion Heq; subst r. cbn [map fst]. rewrite sorted_strict_cons_iff. split.
        -- apply (IH1 ((k2, v2) :: rest2) r' Hrest1); [cbn [map fst]; rewrite sorted_strict_cons_iff; split; assumption | exact Er].
        -- intros z Hin. rewrite (cv_map_merge_opt_keys f _ _ _ z Er) in Hin.
           simpl in Hin. destruct Hin as [Hin | [<- | Hin]]; [apply Hlt1; exact Hin | lia | specialize (Hlt2 z Hin); lia].
      * destruct (Z.eqb_spec k1 k2) as [Heq12 | Hne].
        -- subst k2. destruct (f v1 v2) as [v|]; [| discriminate].
           revert Heq. destruct (cv_map_merge_opt f rest1 rest2) as [r'|] eqn:Er; intro Heq; [| discriminate].
           inversion Heq; subst r. cbn [map fst]. rewrite sorted_strict_cons_iff. split.
           ++ eapply IH1; eauto.
           ++ intros z Hin. rewrite (cv_map_merge_opt_keys f _ _ _ z Er) in Hin.
              destruct Hin as [Hin | Hin]; [apply Hlt1 | apply Hlt2]; exact Hin.
        -- match type of Heq with context [match ?e with Some _ => _ | None => _ end] =>
             change e with (cv_map_merge_opt f ((k1, v1) :: rest1) rest2) in Heq end.
           revert Heq. destruct (cv_map_merge_opt f ((k1, v1) :: rest1) rest2) as [r'|] eqn:Er; intro Heq; [| discriminate].
           inversion Heq; subst r. cbn [map fst]. rewrite sorted_strict_cons_iff. split.
           ++ eapply IH2; [exact Hrest2 | reflexivity].
           ++ intros z Hin. rewrite (cv_map_merge_opt_keys f _ _ _ z Er) in Hin.
              simpl in Hin. destruct Hin as [[<- | Hin] | Hin]; [lia | specialize (Hlt1 z Hin); lia | apply Hlt2; exact Hin].
Qed.

Lemma cv_map_merge_opt_Forall : forall sc f m1 m2 r,
  (forall v1 v2 v, wf_ival sc v1 -> wf_ival sc v2 -> f v1 v2 = Some v ->
     wf_ival sc v /\ ((ival_non_bottom v1 \/ ival_non_bottom v2) -> ival_non_bottom v) /\
     (ival_is_int_only v1 -> ival_is_int_only v2 -> ival_is_int_only v)) ->
  Forall (wf_cval_entry sc) m1 -> Forall (wf_cval_entry sc) m2 ->
  cv_map_merge_opt f m1 m2 = Some r ->
  Forall (wf_cval_entry sc) r.
Proof.
  intros sc f. induction m1 as [| [k1 v1] rest1 IH1]; intros m2 r Hf H1 H2 Heq.
  - simpl in Heq. inversion Heq; subst. exact H2.
  - inversion H1 as [| ? ? Hkv1 Hrest1]; subst.
    revert r H2 Heq. induction m2 as [| [k2 v2] rest2 IH2]; intros r H2 Heq.
    + simpl in Heq. inversion Heq; subst. constructor; assumption.
    + inversion H2 as [| ? ? Hkv2 Hrest2]; subst.
      simpl in Heq.
      destruct (Z.ltb_spec k1 k2) as [H12 | Hge].
      * match type of Heq with match ?e with Some _ => _ | None => _ end = _ =>
          change e with (cv_map_merge_opt f rest1 ((k2, v2) :: rest2)) in Heq end.
        destruct (cv_map_merge_opt f rest1 ((k2, v2) :: rest2)) as [r'|] eqn:Er; [| discriminate].
        inversion Heq; subst r. constructor; [exact Hkv1 | eapply IH1; [exact Hf | exact Hrest1 | exact H2 | exact Er]].
      * destruct (Z.eqb_spec k1 k2) as [Heq12 | Hne].
        -- subst k2. destruct (f v1 v2) as [v|] eqn:Ef; [| discriminate].
           revert Heq. destruct (cv_map_merge_opt f rest1 rest2) as [r'|] eqn:Er; intro Heq; [| discriminate].
           inversion Heq; subst r. constructor.
           ++ destruct Hkv1 as (Hk1 & Hw1 & Hnb1 & Hio1).
              destruct Hkv2 as (Hk2 & Hw2 & Hnb2 & Hio2). simpl in *.
              destruct (Hf v1 v2 v Hw1 Hw2 Ef) as (Hw & Hnb & Hio).
              unfold wf_cval_entry; simpl.
              split; [exact Hk1 | split; [exact Hw | split; [apply Hnb; left; exact Hnb1 | intro Hpos; apply Hio; auto]]].
           ++ eapply IH1; eauto.
        -- match type of Heq with context [match ?e with Some _ => _ | None => _ end] =>
             change e with (cv_map_merge_opt f ((k1, v1) :: rest1) rest2) in Heq end.
           revert Heq. destruct (cv_map_merge_opt f ((k1, v1) :: rest1) rest2) as [r'|] eqn:Er; intro Heq; [| discriminate].
           inversion Heq; subst r. constructor; [exact Hkv2 | eapply IH2; [exact Hrest2 | reflexivity]].
Qed.

Lemma cv_map_merge_opt_lookup : forall f m1 m2 r k,
  sorted_strict (map fst m1) -> sorted_strict (map fst m2) ->
  cv_map_merge_opt f m1 m2 = Some r ->
  match map_lookup k m1, map_lookup k m2 with
  | Some v1, Some v2 => exists v, f v1 v2 = Some v /\ map_lookup k r = Some v
  | Some v1, None => map_lookup k r = Some v1
  | None, Some v2 => map_lookup k r = Some v2
  | None, None => map_lookup k r = None
  end.
Proof.
  intros f. induction m1 as [| [k1 v1] rest1 IH1]; intros m2 r k H1 H2 Heq.
  - simpl in Heq. inversion Heq; subst. simpl. destruct (map_lookup k r); reflexivity.
  - cbn [map fst] in H1. rewrite sorted_strict_cons_iff in H1. destruct H1 as [Hrest1 Hlt1].
    revert r H2 Heq. induction m2 as [| [k2 v2] rest2 IH2]; intros r H2 Heq.
    + simpl in Heq. inversion Heq; subst. simpl.
      destruct (Z.eqb k1 k); [reflexivity | destruct (Z.ltb k k1); [reflexivity | destruct (map_lookup k rest1); reflexivity]].
    + cbn [map fst] in H2. rewrite sorted_strict_cons_iff in H2. destruct H2 as [Hrest2 Hlt2].
      simpl in Heq.
      destruct (Z.ltb_spec k1 k2) as [H12 | Hge].
      * match type of Heq with match ?e with Some _ => _ | None => _ end = _ =>
          change e with (cv_map_merge_opt f rest1 ((k2, v2) :: rest2)) in Heq end.
        destruct (cv_map_merge_opt f rest1 ((k2, v2) :: rest2)) as [r'|] eqn:Er; [| discriminate].
        inversion Heq; subst r.
        specialize (IH1 ((k2, v2) :: rest2) r' k Hrest1 ltac:(cbn [map fst]; rewrite sorted_strict_cons_iff; split; assumption) Er).
        simpl. destruct (Z.eqb_spec k1 k) as [-> | Hne1].
        -- destruct (Z.eqb_spec k2 k); [lia |].
           destruct (Z.ltb_spec k k2); [reflexivity | lia].
        -- destruct (Z.ltb_spec k k1) as [Hkk1 | Hgk1].
           ++ destruct (Z.eqb_spec k2 k); [lia |].
              destruct (Z.ltb_spec k k2); [reflexivity | lia].
           ++ exact IH1.
      * destruct (Z.eqb_spec k1 k2) as [Heq12 | Hne].
        -- subst k2. destruct (f v1 v2) as [v|] eqn:Ef; [| discriminate].
           revert Heq. destruct (cv_map_merge_opt f rest1 rest2) as [r'|] eqn:Er; intro Heq; [| discriminate].
           inversion Heq; subst r.
           specialize (IH1 rest2 r' k Hrest1 Hrest2 Er).
           simpl. destruct (Z.eqb_spec k1 k) as [-> | Hne1].
           ++ exists v. split; [exact Ef | reflexivity].
           ++ destruct (Z.ltb_spec k k1); [reflexivity | exact IH1].
        -- match type of Heq with context [match ?e with Some _ => _ | None => _ end] =>
             change e with (cv_map_merge_opt f ((k1, v1) :: rest1) rest2) in Heq end.
           revert Heq. destruct (cv_map_merge_opt f ((k1, v1) :: rest1) rest2) as [r'|] eqn:Er; intro Heq; [| discriminate].
           inversion Heq; subst r.
           specialize (IH2 r' Hrest2 eq_refl).
           simpl. destruct (Z.eqb_spec k2 k) as [-> | Hne2].
           ++ destruct (Z.eqb_spec k1 k); [lia |].
              destruct (Z.ltb_spec k k1); [reflexivity | lia].
           ++ destruct (Z.ltb_spec k k2) as [Hkk2 | Hgk2].
              ** destruct (Z.eqb_spec k1 k); [lia |].
                 destruct (Z.ltb_spec k k1); [reflexivity | lia].
              ** exact IH2.
Qed.

Lemma cv_map_narrow_keys : forall m1 m2 k,
  sorted_strict (map fst m1) -> sorted_strict (map fst m2) ->
  In k (map fst (cv_map_narrow m1 m2)) ->
  In k (map fst m1) /\ In k (map fst m2).
Proof.
  induction m1 as [| [k1 v1] rest1 IH1]; intros m2 k H1 H2 Hin; [simpl in Hin; contradiction |].
  cbn [map fst] in H1. rewrite sorted_strict_cons_iff in H1. destruct H1 as [Hrest1 Hlt1].
  induction m2 as [| [k2 v2] rest2 IH2]; [simpl in Hin; contradiction |].
  cbn [map fst] in H2. rewrite sorted_strict_cons_iff in H2. destruct H2 as [Hrest2 Hlt2].
  cbn [cv_map_narrow] in Hin.
  destruct (Z.ltb_spec k1 k2) as [H12 | Hge].
  - specialize (IH1 ((k2, v2) :: rest2) k Hrest1 ltac:(cbn [map fst]; rewrite sorted_strict_cons_iff; split; assumption) Hin).
    destruct IH1 as [Ha Hb]. split; [right; exact Ha | exact Hb].
  - destruct (Z.eqb_spec k1 k2) as [Heq12 | Hne].
    + subst k2. destruct (ival_is_bottom_b (iv_narrow v1 v2)).
      * specialize (IH1 rest2 k Hrest1 Hrest2 Hin). destruct IH1; split; right; assumption.
      * simpl in Hin. destruct Hin as [-> | Hin'].
        -- split; left; reflexivity.
        -- specialize (IH1 rest2 k Hrest1 Hrest2 Hin'). destruct IH1; split; right; assumption.
    + specialize (IH2 Hrest2 Hin). destruct IH2 as [Ha Hb]. split; [exact Ha | right; exact Hb].
Qed.

Lemma cv_map_narrow_sorted : forall m1 m2,
  sorted_strict (map fst m1) -> sorted_strict (map fst m2) ->
  sorted_strict (map fst (cv_map_narrow m1 m2)).
Proof.
  induction m1 as [| [k1 v1] rest1 IH1]; intros m2 H1 H2; [simpl; exact I |].
  cbn [map fst] in H1. rewrite sorted_strict_cons_iff in H1. destruct H1 as [Hrest1 Hlt1].
  induction m2 as [| [k2 v2] rest2 IH2]; [simpl; exact I |].
  cbn [map fst] in H2. rewrite sorted_strict_cons_iff in H2. destruct H2 as [Hrest2 Hlt2].
  cbn [cv_map_narrow].
  destruct (Z.ltb_spec k1 k2) as [H12 | Hge].
  - apply IH1; [exact Hrest1 | cbn [map fst]; rewrite sorted_strict_cons_iff; split; assumption].
  - destruct (Z.eqb_spec k1 k2) as [Heq12 | Hne].
    + subst k2. destruct (ival_is_bottom_b (iv_narrow v1 v2)).
      * apply IH1; assumption.
      * cbn [map fst]. rewrite sorted_strict_cons_iff. split.
        -- apply IH1; assumption.
        -- intros z Hin. apply cv_map_narrow_keys in Hin; [| exact Hrest1 | exact Hrest2].
           apply Hlt1; destruct Hin; assumption.
    + apply IH2; exact Hrest2.
Qed.

Lemma cv_map_narrow_Forall : forall sc m1 m2,
  0 <= sc ->
  Forall (wf_cval_entry sc) m1 -> Forall (wf_cval_entry sc) m2 ->
  Forall (wf_cval_entry sc) (cv_map_narrow m1 m2).
Proof.
  intros sc. induction m1 as [| [k1 v1] rest1 IH1]; intros m2 Hsc H1 H2; [simpl; constructor |].
  inversion H1 as [| ? ? Hkv1 Hrest1]; subst.
  induction m2 as [| [k2 v2] rest2 IH2]; [simpl; constructor |].
  inversion H2 as [| ? ? Hkv2 Hrest2]; subst.
  cbn [cv_map_narrow].
  destruct (Z.ltb_spec k1 k2) as [H12 | Hge].
  - apply IH1; assumption.
  - destruct (Z.eqb_spec k1 k2) as [Heq12 | Hne].
    + subst k2. destruct (ival_is_bottom_b (iv_narrow v1 v2)) eqn:Hbot.
      * apply IH1; assumption.
      * constructor; [| apply IH1; assumption].
        destruct Hkv1 as (Hk1 & Hw1 & _ & Hio1).
        destruct Hkv2 as (_ & Hw2 & _ & Hio2). simpl in *.
        destruct (iv_narrow_wf sc v1 v2 Hsc Hw1 Hw2) as [Hw Hio].
        unfold wf_cval_entry; simpl.
        split; [exact Hk1 | split; [exact Hw | split]].
        -- destruct (iv_narrow v1 v2) as [[| x xs] | fv | fv | iv]; simpl in *; try discriminate; exact I.
        -- intro Hpos. apply Hio; auto.
    + apply IH2; exact Hrest2.
Qed.

Lemma cv_map_narrow_lookup : forall m1 m2 k v1 v2,
  sorted_strict (map fst m1) -> sorted_strict (map fst m2) ->
  map_lookup k m1 = Some v1 -> map_lookup k m2 = Some v2 ->
  map_lookup k (cv_map_narrow m1 m2) =
  if ival_is_bottom_b (iv_narrow v1 v2) then None else Some (iv_narrow v1 v2).
Proof.
  induction m1 as [| [k1 v1'] rest1 IH1]; intros m2 k v1 v2 H1 H2 Hlk1 Hlk2;
    [simpl in Hlk1; discriminate |].
  cbn [map fst] in H1. rewrite sorted_strict_cons_iff in H1. destruct H1 as [Hrest1 Hlt1].
  induction m2 as [| [k2 v2'] rest2 IH2]; [simpl in Hlk2; discriminate |].
  cbn [map fst] in H2. rewrite sorted_strict_cons_iff in H2. destruct H2 as [Hrest2 Hlt2].
  cbn [cv_map_narrow].
  destruct (Z.ltb_spec k1 k2) as [H12 | Hge].
  - simpl in Hlk1, Hlk2.
    destruct (Z.eqb_spec k1 k) as [-> | Hne1].
    + destruct (Z.eqb_spec k2 k); [lia |].
      destruct (Z.ltb_spec k k2); [discriminate | lia].
    + destruct (Z.ltb_spec k k1) as [Hkk1 | Hgk1]; [discriminate |].
      eapply IH1; [exact Hrest1 | cbn [map fst]; rewrite sorted_strict_cons_iff; split; assumption | exact Hlk1 |].
      simpl. exact Hlk2.
  - destruct (Z.eqb_spec k1 k2) as [Heq12 | Hne].
    + subst k2. simpl in Hlk1, Hlk2.
      destruct (Z.eqb_spec k1 k) as [-> | Hne1].
      * inversion Hlk1; inversion Hlk2; subst v1' v2'.
        destruct (ival_is_bottom_b (iv_narrow v1 v2)) eqn:Hbot.
        -- destruct (map_lookup k (cv_map_narrow rest1 rest2)) eqn:Hfind; [| reflexivity].
           assert (Hsn : sorted_strict (map fst (cv_map_narrow rest1 rest2)))
             by (apply cv_map_narrow_sorted; assumption).
           apply map_lookup_In in Hfind; [| exact Hsn].
           assert (Hin : In k (map fst (cv_map_narrow rest1 rest2))) by (apply in_map_iff; exists (k, i); auto).
           apply cv_map_narrow_keys in Hin; [| exact Hrest1 | exact Hrest2].
           specialize (Hlt1 k (proj1 Hin)). lia.
        -- simpl. rewrite Z.eqb_refl. reflexivity.
      * destruct (Z.ltb_spec k k1) as [Hkk1 | Hgk1]; [discriminate |].
        destruct (ival_is_bottom_b (iv_narrow v1' v2')).
        -- eapply IH1; eauto.
        -- simpl. destruct (Z.eqb_spec k1 k); [lia |].
           destruct (Z.ltb_spec k k1); [lia |].
           eapply IH1; eauto.
    + simpl in Hlk2.
      destruct (Z.eqb_spec k2 k) as [-> | Hne2].
      * simpl in Hlk1. destruct (Z.eqb_spec k1 k); [lia |].
        destruct (Z.ltb_spec k k1); [discriminate | lia].
      * destruct (Z.ltb_spec k k2) as [Hkk2 | Hgk2]; [discriminate |].
        apply IH2; assumption.
Qed.

(** ========================================================================= *)
(** Part 3: Cvalue.V lattice operations                                       *)
(** ========================================================================= *)

Definition cv_is_included (v1 v2 : cval) : bool :=
  match v1, v2 with
  | CVMap [], _ => true
  | CVTop bs1 _, CVTop bs2 _ => bs_subset_b bs1 bs2
  | CVTop _ _, CVMap _ => false
  | CVMap m1, CVTop bs2 _ => bs_subset_b (cv_map_bases m1) bs2
  | CVMap m1, CVMap m2 => cv_map_is_included m1 m2
  end.

Definition cv_join (sc : Z) (v1 v2 : cval) : cval :=
  match v1, v2 with
  | CVMap [], v2 => v2
  | v1, CVMap [] => v1
  | CVTop bs1 o1, CVTop bs2 _ => CVTop (bs_union bs1 bs2) o1
  | CVTop bs1 o1, CVMap m2 => CVTop (bs_union bs1 (cv_map_bases m2)) o1
  | CVMap m1, CVTop bs2 o2 => CVTop (bs_union (cv_map_bases m1) bs2) o2
  | CVMap m1, CVMap m2 =>
      match cv_map_merge_opt (cv_lat_iv_join sc) m1 m2 with
      | Some m => CVMap m
      | None => CVTop (bs_union (cv_map_bases m1) (cv_map_bases m2)) 0
      end
  end.

Definition cv_narrow (v1 v2 : cval) : cval :=
  match v1, v2 with
  | CVMap [], _ | _, CVMap [] => cv_bottom
  | CVTop bs1 o1, CVTop bs2 _ => CVTop (bs_inter bs1 bs2) o1
  | CVTop bs1 _, CVMap m2 =>
      CVMap (cv_map_filter (fun b => Z.eqb b base_null || bs_mem_b b bs1) m2)
  | CVMap m1, CVTop bs2 _ =>
      CVMap (cv_map_filter (fun b => Z.eqb b base_null || bs_mem_b b bs2) m1)
  | CVMap m1, CVMap m2 => CVMap (cv_map_narrow m1 m2)
  end.

Definition cv_widen (sc : Z) (hints : list Z) (v1 v2 : cval) : cval :=
  match v1, v2 with
  | CVMap [], v2 => v2
  | v1, CVMap [] => v1
  | CVTop bs1 o1, CVTop bs2 _ => CVTop (bs_union bs1 bs2) o1
  | CVTop bs1 o1, CVMap m2 => CVTop (bs_union bs1 (cv_map_bases m2)) o1
  | CVMap m1, CVTop bs2 o2 => CVTop (bs_union (cv_map_bases m1) bs2) o2
  | CVMap m1, CVMap m2 =>
      match cv_map_merge_opt (iv_widen sc hints) m1 m2 with
      | Some m => CVMap m
      | None => CVTop (bs_union (cv_map_bases m1) (cv_map_bases m2)) 0
      end
  end.

Theorem cv_is_included_sound : forall sc v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  cv_is_included v1 v2 = true ->
  forall c, gamma_cval v1 c -> gamma_cval v2 c.
Proof.
  intros sc [bs1 o1 | [| p1 rest1]] [bs2 o2 | m2] H1 H2 Hinc c Hgam;
    try (exfalso; exact (cv_bottom_sound c Hgam));
    try (simpl in Hinc; discriminate).
  - cbn [wf_cval cv_is_included] in *. apply bs_subset_b_iff in Hinc; [| exact H1 | exact H2].
    destruct c as [z | f | f | b ofs | bs']; cbn [gamma_cval] in *; try exact I.
    + destruct Hgam as [Hb Hmem]. split; [exact Hb | apply Hinc; exact Hmem].
    + intros b Hb. apply Hinc; apply Hgam; exact Hb.
  - destruct H1 as [Hsort1 _]. cbn [cv_is_included] in Hinc.
    apply bs_subset_b_iff in Hinc; [| apply cv_map_bases_wf; exact Hsort1 | exact H2].
    destruct c as [z | f | f | b ofs | bs']; cbn [gamma_cval] in *; try exact I; try contradiction.
    destruct Hgam as [Hb Hlk].
    destruct (map_lookup b (p1 :: rest1)) as [iv|] eqn:Hfind; [| contradiction].
    split; [exact Hb |]. apply Hinc.
    rewrite cv_map_bases_mem by exact Hsort1. split; [exact Hb | exists iv; exact Hfind].
  - destruct H1 as [Hsort1 Hfor1], H2 as [Hsort2 Hfor2]. cbn [cv_is_included] in Hinc.
    destruct c as [z | f | f | b ofs | bs']; cbn [gamma_cval] in *; try contradiction.
    + destruct (map_lookup base_null (p1 :: rest1)) as [iv1|] eqn:Hlk1; [| contradiction].
      destruct (cv_map_is_included_spec _ _ Hsort1 Hsort2 Hinc base_null iv1 Hlk1) as [iv2 [Hlk2 Hiv]].
      rewrite Hlk2.
      apply map_lookup_In in Hlk1; [| exact Hsort1].
      apply map_lookup_In in Hlk2; [| exact Hsort2].
      rewrite Forall_forall in Hfor1, Hfor2.
      pose proof (Hfor1 _ Hlk1) as (_ & Hw1 & _ & _).
      pose proof (Hfor2 _ Hlk2) as (_ & Hw2 & _ & _).
      exact (iv_is_included_sound sc iv1 iv2 Hw1 Hw2 Hiv _ Hgam).
    + destruct (map_lookup base_null (p1 :: rest1)) as [iv1|] eqn:Hlk1; [| contradiction].
      destruct (cv_map_is_included_spec _ _ Hsort1 Hsort2 Hinc base_null iv1 Hlk1) as [iv2 [Hlk2 Hiv]].
      rewrite Hlk2.
      apply map_lookup_In in Hlk1; [| exact Hsort1].
      apply map_lookup_In in Hlk2; [| exact Hsort2].
      rewrite Forall_forall in Hfor1, Hfor2.
      pose proof (Hfor1 _ Hlk1) as (_ & Hw1 & _ & _).
      pose proof (Hfor2 _ Hlk2) as (_ & Hw2 & _ & _).
      exact (iv_is_included_sound sc iv1 iv2 Hw1 Hw2 Hiv _ Hgam).
    + destruct (map_lookup base_null (p1 :: rest1)) as [iv1|] eqn:Hlk1; [| contradiction].
      destruct (cv_map_is_included_spec _ _ Hsort1 Hsort2 Hinc base_null iv1 Hlk1) as [iv2 [Hlk2 Hiv]].
      rewrite Hlk2.
      apply map_lookup_In in Hlk1; [| exact Hsort1].
      apply map_lookup_In in Hlk2; [| exact Hsort2].
      rewrite Forall_forall in Hfor1, Hfor2.
      pose proof (Hfor1 _ Hlk1) as (_ & Hw1 & _ & _).
      pose proof (Hfor2 _ Hlk2) as (_ & Hw2 & _ & _).
      exact (iv_is_included_sound sc iv1 iv2 Hw1 Hw2 Hiv _ Hgam).
    + destruct Hgam as [Hb Hlk1].
      destruct (map_lookup b (p1 :: rest1)) as [iv1|] eqn:Hfind; [| contradiction].
      destruct (cv_map_is_included_spec _ _ Hsort1 Hsort2 Hinc b iv1 Hfind) as [iv2 [Hlk2 Hiv]].
      split; [exact Hb |]. rewrite Hlk2.
      apply map_lookup_In in Hfind; [| exact Hsort1].
      apply map_lookup_In in Hlk2; [| exact Hsort2].
      rewrite Forall_forall in Hfor1, Hfor2.
      pose proof (Hfor1 _ Hfind) as (_ & Hw1 & _ & _).
      pose proof (Hfor2 _ Hlk2) as (_ & Hw2 & _ & _).
      exact (iv_is_included_sound sc iv1 iv2 Hw1 Hw2 Hiv _ Hlk1).
Qed.

Local Arguments bs_union _ _ : simpl never.
Local Arguments bs_inter _ _ : simpl never.
Local Arguments base_set_mem _ _ : simpl never.
Local Arguments cv_map_bases _ : simpl never.
Local Arguments map_lookup _ _ : simpl never.
Local Arguments cv_map_merge_opt _ _ _ : simpl never.
Local Arguments cv_map_narrow _ _ : simpl never.
Local Arguments cv_map_filter _ _ : simpl never.
Local Arguments sorted_strict _ : simpl never.

Theorem cv_join_wf : forall sc v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc (cv_join sc v1 v2).
Proof.
  intros sc [bs1 o1 | [| p1 r1]] [bs2 o2 | [| p2 r2]] H1 H2; cbn [wf_cval cv_join] in *;
    try exact H1; try exact H2.
  - apply bs_union_wf; assumption.
  - destruct H2 as [Hs2 _]. apply bs_union_wf; [exact H1 | apply cv_map_bases_wf; exact Hs2].
  - destruct H1 as [Hs1 _]. apply bs_union_wf; [apply cv_map_bases_wf; exact Hs1 | exact H2].
  - destruct H1 as [Hs1 Hf1], H2 as [Hs2 Hf2].
    destruct (cv_map_merge_opt (cv_lat_iv_join sc) (p1 :: r1) (p2 :: r2)) as [m|] eqn:Em.
    + split.
      * exact (cv_map_merge_opt_sorted _ _ _ _ Hs1 Hs2 Em).
      * eapply cv_map_merge_opt_Forall; [intros; eapply iv_join_wf; eauto | exact Hf1 | exact Hf2 | exact Em].
    + apply bs_union_wf; apply cv_map_bases_wf; assumption.
Qed.

Theorem cv_join_sound : forall sc v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  forall c, (gamma_cval v1 c \/ gamma_cval v2 c) -> gamma_cval (cv_join sc v1 v2) c.
Proof.
  intros sc [bs1 o1 | [| p1 r1]] [bs2 o2 | [| p2 r2]] H1 H2 c Hgam;
    try (destruct Hgam as [H | H]; [exact H | exfalso; exact (cv_bottom_sound c H)]);
    try (destruct Hgam as [H | H]; [exfalso; exact (cv_bottom_sound c H) | exact H]).
  - simpl in *. destruct c as [z | f | f | b ofs | bs']; simpl in *; try exact I.
    + destruct Hgam as [[Hb Hm] | [Hb Hm]]; split; try exact Hb;
        rewrite bs_union_mem by assumption; auto.
    + intros b Hb. rewrite bs_union_mem by assumption.
      destruct Hgam as [Hsub | Hsub]; [left | right]; apply Hsub; exact Hb.
  - destruct H2 as [Hs2 _]. simpl in *.
    destruct c as [z | f | f | b ofs | bs']; simpl in *; try exact I.
    + destruct Hgam as [[Hb Hm] | [Hb Hlk]].
      * split; [exact Hb |]. rewrite bs_union_mem by (try exact H1; apply cv_map_bases_wf; exact Hs2).
        left; exact Hm.
      * destruct (map_lookup b (p2 :: r2)) as [iv|] eqn:Hfind; [| contradiction].
        split; [exact Hb |]. rewrite bs_union_mem by (try exact H1; apply cv_map_bases_wf; exact Hs2).
        right. rewrite cv_map_bases_mem by exact Hs2. split; [exact Hb | exists iv; exact Hfind].
    + destruct Hgam as [Hsub | []]. intros b Hb.
      rewrite bs_union_mem by (try exact H1; apply cv_map_bases_wf; exact Hs2).
      left; apply Hsub; exact Hb.
  - destruct H1 as [Hs1 _]. simpl in *.
    destruct c as [z | f | f | b ofs | bs']; simpl in *; try exact I.
    + destruct Hgam as [[Hb Hlk] | [Hb Hm]].
      * destruct (map_lookup b (p1 :: r1)) as [iv|] eqn:Hfind; [| contradiction].
        split; [exact Hb |]. rewrite bs_union_mem by (try exact H2; apply cv_map_bases_wf; exact Hs1).
        left. rewrite cv_map_bases_mem by exact Hs1. split; [exact Hb | exists iv; exact Hfind].
      * split; [exact Hb |]. rewrite bs_union_mem by (try exact H2; apply cv_map_bases_wf; exact Hs1).
        right; exact Hm.
    + destruct Hgam as [[] | Hsub]. intros b Hb.
      rewrite bs_union_mem by (try exact H2; apply cv_map_bases_wf; exact Hs1).
      right; apply Hsub; exact Hb.
  - destruct H1 as [Hs1 Hf1], H2 as [Hs2 Hf2].
    cbn [cv_join].
    destruct (cv_map_merge_opt (cv_lat_iv_join sc) (p1 :: r1) (p2 :: r2)) as [m|] eqn:Em.
    + assert (Hlk_spec := fun k => cv_map_merge_opt_lookup (cv_lat_iv_join sc) (p1 :: r1) (p2 :: r2) m k Hs1 Hs2 Em).
      destruct c as [z | f | f | b ofs | bs']; simpl in *; try (destruct Hgam; contradiction).
      * specialize (Hlk_spec base_null).
        destruct (map_lookup base_null (p1 :: r1)) as [iv1|] eqn:H1',
                 (map_lookup base_null (p2 :: r2)) as [iv2|] eqn:H2'.
        -- destruct Hlk_spec as [v [Hv Hmr]]. rewrite Hmr.
           apply map_lookup_In in H1'; [| exact Hs1]. apply map_lookup_In in H2'; [| exact Hs2].
           rewrite Forall_forall in Hf1, Hf2.
           eapply iv_join_sound; [exact (proj1 (proj2 (Hf1 _ H1'))) | exact (proj1 (proj2 (Hf2 _ H2'))) | exact Hv | exact Hgam].
        -- rewrite Hlk_spec. destruct Hgam; [assumption | contradiction].
        -- rewrite Hlk_spec. destruct Hgam; [contradiction | assumption].
        -- destruct Hgam; contradiction.
      * specialize (Hlk_spec base_null).
        destruct (map_lookup base_null (p1 :: r1)) as [iv1|] eqn:H1',
                 (map_lookup base_null (p2 :: r2)) as [iv2|] eqn:H2'.
        -- destruct Hlk_spec as [v [Hv Hmr]]. rewrite Hmr.
           apply map_lookup_In in H1'; [| exact Hs1]. apply map_lookup_In in H2'; [| exact Hs2].
           rewrite Forall_forall in Hf1, Hf2.
           eapply iv_join_sound; [exact (proj1 (proj2 (Hf1 _ H1'))) | exact (proj1 (proj2 (Hf2 _ H2'))) | exact Hv | exact Hgam].
        -- rewrite Hlk_spec. destruct Hgam; [assumption | contradiction].
        -- rewrite Hlk_spec. destruct Hgam; [contradiction | assumption].
        -- destruct Hgam; contradiction.
      * specialize (Hlk_spec base_null).
        destruct (map_lookup base_null (p1 :: r1)) as [iv1|] eqn:H1',
                 (map_lookup base_null (p2 :: r2)) as [iv2|] eqn:H2'.
        -- destruct Hlk_spec as [v [Hv Hmr]]. rewrite Hmr.
           apply map_lookup_In in H1'; [| exact Hs1]. apply map_lookup_In in H2'; [| exact Hs2].
           rewrite Forall_forall in Hf1, Hf2.
           eapply iv_join_sound; [exact (proj1 (proj2 (Hf1 _ H1'))) | exact (proj1 (proj2 (Hf2 _ H2'))) | exact Hv | exact Hgam].
        -- rewrite Hlk_spec. destruct Hgam; [assumption | contradiction].
        -- rewrite Hlk_spec. destruct Hgam; [contradiction | assumption].
        -- destruct Hgam; contradiction.
      * specialize (Hlk_spec b).
        destruct (map_lookup b (p1 :: r1)) as [iv1|] eqn:H1',
                 (map_lookup b (p2 :: r2)) as [iv2|] eqn:H2'.
        -- destruct Hlk_spec as [v [Hv Hmr]]. rewrite Hmr.
           destruct Hgam as [[Hb Hg] | [Hb Hg]];
           apply map_lookup_In in H1'; try exact Hs1; apply map_lookup_In in H2'; try exact Hs2;
           rewrite Forall_forall in Hf1, Hf2;
           split; [exact Hb | exact (iv_join_sound sc iv1 iv2 v (proj1 (proj2 (Hf1 _ H1'))) (proj1 (proj2 (Hf2 _ H2'))) Hv (CSInt ofs) (or_introl Hg))
                  | exact Hb | exact (iv_join_sound sc iv1 iv2 v (proj1 (proj2 (Hf1 _ H1'))) (proj1 (proj2 (Hf2 _ H2'))) Hv (CSInt ofs) (or_intror Hg))].
        -- rewrite Hlk_spec. destruct Hgam as [[Hb Hg] | [_ []]]; split; assumption.
        -- rewrite Hlk_spec. destruct Hgam as [[_ []] | [Hb Hg]]; split; assumption.
        -- destruct Hgam as [[_ []] | [_ []]].
    + destruct c as [z | f | f | b ofs | bs']; simpl in *; try exact I; try (destruct Hgam; contradiction).
      destruct Hgam as [[Hb Hlk] | [Hb Hlk]].
      * destruct (map_lookup b (p1 :: r1)) as [iv|] eqn:Hfind; [| contradiction].
        split; [exact Hb |]. rewrite bs_union_mem by (apply cv_map_bases_wf; assumption).
        left. rewrite cv_map_bases_mem by exact Hs1. split; [exact Hb | exists iv; exact Hfind].
      * destruct (map_lookup b (p2 :: r2)) as [iv|] eqn:Hfind; [| contradiction].
        split; [exact Hb |]. rewrite bs_union_mem by (apply cv_map_bases_wf; assumption).
        right. rewrite cv_map_bases_mem by exact Hs2. split; [exact Hb | exists iv; exact Hfind].
Qed.

Theorem cv_narrow_wf : forall sc v1 v2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc (cv_narrow v1 v2).
Proof.
  intros sc [bs1 o1 | [| p1 r1]] [bs2 o2 | [| p2 r2]] Hsc H1 H2; cbn [wf_cval cv_narrow] in *;
    try apply cv_bottom_wf.
  - apply bs_inter_wf; assumption.
  - destruct H2 as [Hs2 Hf2]. split; [apply cv_map_filter_sorted; exact Hs2 | apply cv_map_filter_Forall; exact Hf2].
  - destruct H1 as [Hs1 Hf1]. split; [apply cv_map_filter_sorted; exact Hs1 | apply cv_map_filter_Forall; exact Hf1].
  - destruct H1 as [Hs1 Hf1], H2 as [Hs2 Hf2]. split.
    + apply cv_map_narrow_sorted; assumption.
    + apply cv_map_narrow_Forall; assumption.
Qed.

Theorem cv_narrow_sound : forall sc v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  forall c, gamma_cval v1 c -> gamma_cval v2 c -> gamma_cval (cv_narrow v1 v2) c.
Proof.
  intros sc [bs1 o1 | [| p1 r1]] [bs2 o2 | [| p2 r2]] H1 H2 c Hg1 Hg2;
    try (exfalso; exact (cv_bottom_sound c Hg1));
    try (exfalso; exact (cv_bottom_sound c Hg2)).
  - simpl in *. destruct c as [z | f | f | b ofs | bs']; simpl in *; try exact I.
    + destruct Hg1 as [Hb Hm1], Hg2 as [_ Hm2]. split; [exact Hb |].
      rewrite bs_inter_mem by assumption; split; assumption.
    + intros b Hb. rewrite bs_inter_mem by assumption; split; [apply Hg1 | apply Hg2]; exact Hb.
  - destruct H2 as [Hs2 _]. cbn [cv_narrow].
    destruct c as [z | f | f | b ofs | bs']; simpl in *; try contradiction.
    + rewrite cv_map_filter_lookup by exact Hs2. rewrite Z.eqb_refl. exact Hg2.
    + rewrite cv_map_filter_lookup by exact Hs2. rewrite Z.eqb_refl. exact Hg2.
    + rewrite cv_map_filter_lookup by exact Hs2. rewrite Z.eqb_refl. exact Hg2.
    + destruct Hg1 as [Hb Hm1], Hg2 as [_ Hlk2].
      split; [exact Hb |]. rewrite cv_map_filter_lookup by exact Hs2.
      assert (Hmb : bs_mem_b b bs1 = true) by (apply bs_mem_b_iff; assumption).
      rewrite Hmb, orb_true_r. exact Hlk2.
  - destruct H1 as [Hs1 _]. cbn [cv_narrow].
    destruct c as [z | f | f | b ofs | bs']; simpl in *; try contradiction.
    + rewrite cv_map_filter_lookup by exact Hs1. rewrite Z.eqb_refl. exact Hg1.
    + rewrite cv_map_filter_lookup by exact Hs1. rewrite Z.eqb_refl. exact Hg1.
    + rewrite cv_map_filter_lookup by exact Hs1. rewrite Z.eqb_refl. exact Hg1.
    + destruct Hg1 as [Hb Hlk1], Hg2 as [_ Hm2].
      split; [exact Hb |]. rewrite cv_map_filter_lookup by exact Hs1.
      assert (Hmb : bs_mem_b b bs2 = true) by (apply bs_mem_b_iff; assumption).
      rewrite Hmb, orb_true_r. exact Hlk1.
  - destruct H1 as [Hs1 Hf1], H2 as [Hs2 Hf2]. cbn [cv_narrow].
    destruct c as [z | f | f | b ofs | bs']; cbn [gamma_cval] in *; try contradiction.
    + destruct (map_lookup base_null (p1 :: r1)) as [iv1|] eqn:Hlk1; [| contradiction].
      destruct (map_lookup base_null (p2 :: r2)) as [iv2|] eqn:Hlk2; [| contradiction].
      rewrite (cv_map_narrow_lookup _ _ base_null iv1 iv2 Hs1 Hs2 Hlk1 Hlk2).
      apply map_lookup_In in Hlk1; [| exact Hs1]. apply map_lookup_In in Hlk2; [| exact Hs2].
      rewrite Forall_forall in Hf1, Hf2.
      pose proof (iv_narrow_sound sc iv1 iv2 (proj1 (proj2 (Hf1 _ Hlk1))) (proj1 (proj2 (Hf2 _ Hlk2))) (CSInt z) Hg1 Hg2) as Hn.
      destruct (iv_narrow iv1 iv2) as [[| x xs] | fv | fv | iv]; simpl in *; try contradiction; exact Hn.
    + destruct (map_lookup base_null (p1 :: r1)) as [iv1|] eqn:Hlk1; [| contradiction].
      destruct (map_lookup base_null (p2 :: r2)) as [iv2|] eqn:Hlk2; [| contradiction].
      rewrite (cv_map_narrow_lookup _ _ base_null iv1 iv2 Hs1 Hs2 Hlk1 Hlk2).
      apply map_lookup_In in Hlk1; [| exact Hs1]. apply map_lookup_In in Hlk2; [| exact Hs2].
      rewrite Forall_forall in Hf1, Hf2.
      pose proof (iv_narrow_sound sc iv1 iv2 (proj1 (proj2 (Hf1 _ Hlk1))) (proj1 (proj2 (Hf2 _ Hlk2))) (CSFloat32 f) Hg1 Hg2) as Hn.
      destruct (iv_narrow iv1 iv2) as [[| x xs] | fv | fv | iv]; simpl in *; try tauto; exact Hn.
    + destruct (map_lookup base_null (p1 :: r1)) as [iv1|] eqn:Hlk1; [| contradiction].
      destruct (map_lookup base_null (p2 :: r2)) as [iv2|] eqn:Hlk2; [| contradiction].
      rewrite (cv_map_narrow_lookup _ _ base_null iv1 iv2 Hs1 Hs2 Hlk1 Hlk2).
      apply map_lookup_In in Hlk1; [| exact Hs1]. apply map_lookup_In in Hlk2; [| exact Hs2].
      rewrite Forall_forall in Hf1, Hf2.
      pose proof (iv_narrow_sound sc iv1 iv2 (proj1 (proj2 (Hf1 _ Hlk1))) (proj1 (proj2 (Hf2 _ Hlk2))) (CSFloat64 f) Hg1 Hg2) as Hn.
      destruct (iv_narrow iv1 iv2) as [[| x xs] | fv | fv | iv]; simpl in *; try tauto; exact Hn.
    + destruct Hg1 as [Hb H1'], Hg2 as [_ H2'].
      destruct (map_lookup b (p1 :: r1)) as [iv1|] eqn:Hlk1; [| contradiction].
      destruct (map_lookup b (p2 :: r2)) as [iv2|] eqn:Hlk2; [| contradiction].
      split; [exact Hb |].
      rewrite (cv_map_narrow_lookup _ _ b iv1 iv2 Hs1 Hs2 Hlk1 Hlk2).
      apply map_lookup_In in Hlk1; [| exact Hs1]. apply map_lookup_In in Hlk2; [| exact Hs2].
      rewrite Forall_forall in Hf1, Hf2.
      pose proof (iv_narrow_sound sc iv1 iv2 (proj1 (proj2 (Hf1 _ Hlk1))) (proj1 (proj2 (Hf2 _ Hlk2))) (CSInt ofs) H1' H2') as Hn.
      destruct (iv_narrow iv1 iv2) as [[| x xs] | fv | fv | iv]; simpl in *; try contradiction; exact Hn.
Qed.

Theorem cv_widen_wf : forall sc hints v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc (cv_widen sc hints v1 v2).
Proof.
  intros sc hints [bs1 o1 | [| p1 r1]] [bs2 o2 | [| p2 r2]] H1 H2; cbn [wf_cval cv_widen] in *;
    try exact H1; try exact H2.
  - apply bs_union_wf; assumption.
  - destruct H2 as [Hs2 _]. apply bs_union_wf; [exact H1 | apply cv_map_bases_wf; exact Hs2].
  - destruct H1 as [Hs1 _]. apply bs_union_wf; [apply cv_map_bases_wf; exact Hs1 | exact H2].
  - destruct H1 as [Hs1 Hf1], H2 as [Hs2 Hf2].
    destruct (cv_map_merge_opt (iv_widen sc hints) (p1 :: r1) (p2 :: r2)) as [m|] eqn:Em.
    + split.
      * exact (cv_map_merge_opt_sorted _ _ _ _ Hs1 Hs2 Em).
      * eapply cv_map_merge_opt_Forall; [intros; eapply iv_widen_wf; eauto | exact Hf1 | exact Hf2 | exact Em].
    + apply bs_union_wf; apply cv_map_bases_wf; assumption.
Qed.

Theorem cv_widen_sound : forall sc hints v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  forall c, (gamma_cval v1 c \/ gamma_cval v2 c) -> gamma_cval (cv_widen sc hints v1 v2) c.
Proof.
  intros sc hints [bs1 o1 | [| p1 r1]] [bs2 o2 | [| p2 r2]] H1 H2 c Hgam;
    try (destruct Hgam as [H | H]; [exact H | exfalso; exact (cv_bottom_sound c H)]);
    try (destruct Hgam as [H | H]; [exfalso; exact (cv_bottom_sound c H) | exact H]).
  - simpl in *. destruct c as [z | f | f | b ofs | bs']; simpl in *; try exact I.
    + destruct Hgam as [[Hb Hm] | [Hb Hm]]; split; try exact Hb;
        rewrite bs_union_mem by assumption; auto.
    + intros b Hb. rewrite bs_union_mem by assumption.
      destruct Hgam as [Hsub | Hsub]; [left | right]; apply Hsub; exact Hb.
  - destruct H2 as [Hs2 _]. simpl in *.
    destruct c as [z | f | f | b ofs | bs']; simpl in *; try exact I.
    + destruct Hgam as [[Hb Hm] | [Hb Hlk]].
      * split; [exact Hb |]. rewrite bs_union_mem by (try exact H1; apply cv_map_bases_wf; exact Hs2).
        left; exact Hm.
      * destruct (map_lookup b (p2 :: r2)) as [iv|] eqn:Hfind; [| contradiction].
        split; [exact Hb |]. rewrite bs_union_mem by (try exact H1; apply cv_map_bases_wf; exact Hs2).
        right. rewrite cv_map_bases_mem by exact Hs2. split; [exact Hb | exists iv; exact Hfind].
    + destruct Hgam as [Hsub | []]. intros b Hb.
      rewrite bs_union_mem by (try exact H1; apply cv_map_bases_wf; exact Hs2).
      left; apply Hsub; exact Hb.
  - destruct H1 as [Hs1 _]. simpl in *.
    destruct c as [z | f | f | b ofs | bs']; simpl in *; try exact I.
    + destruct Hgam as [[Hb Hlk] | [Hb Hm]].
      * destruct (map_lookup b (p1 :: r1)) as [iv|] eqn:Hfind; [| contradiction].
        split; [exact Hb |]. rewrite bs_union_mem by (try exact H2; apply cv_map_bases_wf; exact Hs1).
        left. rewrite cv_map_bases_mem by exact Hs1. split; [exact Hb | exists iv; exact Hfind].
      * split; [exact Hb |]. rewrite bs_union_mem by (try exact H2; apply cv_map_bases_wf; exact Hs1).
        right; exact Hm.
    + destruct Hgam as [[] | Hsub]. intros b Hb.
      rewrite bs_union_mem by (try exact H2; apply cv_map_bases_wf; exact Hs1).
      right; apply Hsub; exact Hb.
  - destruct H1 as [Hs1 Hf1], H2 as [Hs2 Hf2].
    cbn [cv_widen].
    destruct (cv_map_merge_opt (iv_widen sc hints) (p1 :: r1) (p2 :: r2)) as [m|] eqn:Em.
    + assert (Hlk_spec := fun k => cv_map_merge_opt_lookup (iv_widen sc hints) (p1 :: r1) (p2 :: r2) m k Hs1 Hs2 Em).
      destruct c as [z | f | f | b ofs | bs']; simpl in *; try (destruct Hgam; contradiction).
      * specialize (Hlk_spec base_null).
        destruct (map_lookup base_null (p1 :: r1)) as [iv1|] eqn:H1',
                 (map_lookup base_null (p2 :: r2)) as [iv2|] eqn:H2'.
        -- destruct Hlk_spec as [v [Hv Hmr]]. rewrite Hmr.
           apply map_lookup_In in H1'; [| exact Hs1]. apply map_lookup_In in H2'; [| exact Hs2].
           rewrite Forall_forall in Hf1, Hf2.
           eapply iv_widen_sound; [exact (proj1 (proj2 (Hf1 _ H1'))) | exact (proj1 (proj2 (Hf2 _ H2'))) | exact Hv | exact Hgam].
        -- rewrite Hlk_spec. destruct Hgam; [assumption | contradiction].
        -- rewrite Hlk_spec. destruct Hgam; [contradiction | assumption].
        -- destruct Hgam; contradiction.
      * specialize (Hlk_spec base_null).
        destruct (map_lookup base_null (p1 :: r1)) as [iv1|] eqn:H1',
                 (map_lookup base_null (p2 :: r2)) as [iv2|] eqn:H2'.
        -- destruct Hlk_spec as [v [Hv Hmr]]. rewrite Hmr.
           apply map_lookup_In in H1'; [| exact Hs1]. apply map_lookup_In in H2'; [| exact Hs2].
           rewrite Forall_forall in Hf1, Hf2.
           eapply iv_widen_sound; [exact (proj1 (proj2 (Hf1 _ H1'))) | exact (proj1 (proj2 (Hf2 _ H2'))) | exact Hv | exact Hgam].
        -- rewrite Hlk_spec. destruct Hgam; [assumption | contradiction].
        -- rewrite Hlk_spec. destruct Hgam; [contradiction | assumption].
        -- destruct Hgam; contradiction.
      * specialize (Hlk_spec base_null).
        destruct (map_lookup base_null (p1 :: r1)) as [iv1|] eqn:H1',
                 (map_lookup base_null (p2 :: r2)) as [iv2|] eqn:H2'.
        -- destruct Hlk_spec as [v [Hv Hmr]]. rewrite Hmr.
           apply map_lookup_In in H1'; [| exact Hs1]. apply map_lookup_In in H2'; [| exact Hs2].
           rewrite Forall_forall in Hf1, Hf2.
           eapply iv_widen_sound; [exact (proj1 (proj2 (Hf1 _ H1'))) | exact (proj1 (proj2 (Hf2 _ H2'))) | exact Hv | exact Hgam].
        -- rewrite Hlk_spec. destruct Hgam; [assumption | contradiction].
        -- rewrite Hlk_spec. destruct Hgam; [contradiction | assumption].
        -- destruct Hgam; contradiction.
      * specialize (Hlk_spec b).
        destruct (map_lookup b (p1 :: r1)) as [iv1|] eqn:H1',
                 (map_lookup b (p2 :: r2)) as [iv2|] eqn:H2'.
        -- destruct Hlk_spec as [v [Hv Hmr]]. rewrite Hmr.
           destruct Hgam as [[Hb Hg] | [Hb Hg]];
           apply map_lookup_In in H1'; try exact Hs1; apply map_lookup_In in H2'; try exact Hs2;
           rewrite Forall_forall in Hf1, Hf2;
           split; [exact Hb | exact (iv_widen_sound sc hints iv1 iv2 v (proj1 (proj2 (Hf1 _ H1'))) (proj1 (proj2 (Hf2 _ H2'))) Hv (CSInt ofs) (or_introl Hg))
                  | exact Hb | exact (iv_widen_sound sc hints iv1 iv2 v (proj1 (proj2 (Hf1 _ H1'))) (proj1 (proj2 (Hf2 _ H2'))) Hv (CSInt ofs) (or_intror Hg))].
        -- rewrite Hlk_spec. destruct Hgam as [[Hb Hg] | [_ []]]; split; assumption.
        -- rewrite Hlk_spec. destruct Hgam as [[_ []] | [Hb Hg]]; split; assumption.
        -- destruct Hgam as [[_ []] | [_ []]].
    + destruct c as [z | f | f | b ofs | bs']; simpl in *; try exact I; try (destruct Hgam; contradiction).
      destruct Hgam as [[Hb Hlk] | [Hb Hlk]].
      * destruct (map_lookup b (p1 :: r1)) as [iv|] eqn:Hfind; [| contradiction].
        split; [exact Hb |]. rewrite bs_union_mem by (apply cv_map_bases_wf; assumption).
        left. rewrite cv_map_bases_mem by exact Hs1. split; [exact Hb | exists iv; exact Hfind].
      * destruct (map_lookup b (p2 :: r2)) as [iv|] eqn:Hfind; [| contradiction].
        split; [exact Hb |]. rewrite bs_union_mem by (apply cv_map_bases_wf; assumption).
        right. rewrite cv_map_bases_mem by exact Hs2. split; [exact Hb | exists iv; exact Hfind].
Qed.

(** ========================================================================= *)
(** Part 4: Offsetmap_lattice_with_isotropy.S bit-slice operations on cval    *)
(** ========================================================================= *)

Definition cv_is_zero (v : cval) : bool :=
  match v with
  | CVMap [(b, ISet [z])] => Z.eqb b base_null && Z.eqb z 0
  | _ => false
  end.

Definition cv_anisotropic_cast (size : Z) (v : cval) : cval :=
  if cv_is_isotropic v then v
  else if Z.leb size 0 then cv_topify_with_origin 0 v
  else
    match v with
    | CVMap [(b, IFloat32 _)] =>
        if Z.eqb b base_null && Z.eqb size 32 then v
        else cv_topify_with_origin 0 v
    | CVMap [(b, IFloat64 _)] =>
        if Z.eqb b base_null && Z.eqb size 64 then v
        else cv_topify_with_origin 0 v
    | _ => v
    end.

Definition cv_extract_bits (le : bool) (start stop size : Z) (v : cval) : cval :=
  if cv_is_isotropic v then v
  else if le && Z.leb 0 start && Z.leb start stop then
    match v with
    | CVMap [(b, iv)] =>
        if Z.eqb b base_null && ival_is_int_only_b iv then
          CVMap [(base_null, ITop (IvalBitwise.extract_bits start stop (ival_to_itv_over iv)))]
        else cv_topify_with_origin 0 v
    | _ => cv_topify_with_origin 0 v
    end
  else cv_topify_with_origin 0 v.

Definition cv_shift_bits (shift : Z) (v : cval) : cval :=
  if Z.eqb shift 0 then v
  else if cv_is_isotropic v then v
  else if Z.ltb 0 shift then
    match v with
    | CVMap [(b, iv)] =>
        if Z.eqb b base_null && ival_is_int_only_b iv then
          match IvalBitwise.shift_left (ival_to_itv_over iv) (IvalSpec.inject_singleton shift) with
          | IvalSpec.Bottom => cv_bottom
          | IvalSpec.Value res => CVMap [(base_null, ITop res)]
          end
        else cv_topify_with_origin 0 v
    | _ => cv_topify_with_origin 0 v
    end
  else cv_topify_with_origin 0 v.

Definition cv_merge_neutral_element : cval := cv_singleton_zero.

Definition cv_merge_distinct_bits (le : bool) (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else if cv_is_zero v1 then v2
  else if cv_is_zero v2 then v1
  else
    match v1, v2 with
    | CVMap [(b1, iv1)], CVMap [(b2, iv2)] =>
        if Z.eqb b1 base_null && Z.eqb b2 base_null &&
           ival_is_int_only_b iv1 && ival_is_int_only_b iv2
        then CVMap [(base_null, ITop (IvalBitwise.bitwise_or (ival_to_itv_over iv1)
                                                             (ival_to_itv_over iv2)))]
        else cv_join default_small_cardinal (cv_topify_with_origin 0 v1) (cv_topify_with_origin 0 v2)
    | _, _ =>
        cv_join default_small_cardinal (cv_topify_with_origin 0 v1) (cv_topify_with_origin 0 v2)
    end.

(** Offsetmap_lattice_with_isotropy.S laws and soundness theorems. *)

Theorem cv_anisotropic_cast_wf : forall sc size v,
  wf_cval sc v -> wf_cval sc (cv_anisotropic_cast size v).
Proof.
  intros sc size v Hwf. unfold cv_anisotropic_cast.
  destruct (cv_is_isotropic v); [exact Hwf |].
  destruct (Z.leb size 0); [apply cv_topify_with_origin_wf; exact Hwf |].
  destruct v as [bs org | [| [b [s | fv | fv | iv]] [| p ps]]]; try exact Hwf.
  - destruct (Z.eqb b base_null && Z.eqb size 32); [exact Hwf | apply cv_topify_with_origin_wf; exact Hwf].
  - destruct (Z.eqb b base_null && Z.eqb size 64); [exact Hwf | apply cv_topify_with_origin_wf; exact Hwf].
Qed.

Theorem cv_anisotropic_cast_isotropic : forall size v,
  cv_is_isotropic v = true -> cv_anisotropic_cast size v = v.
Proof.
  intros size v Hiso. unfold cv_anisotropic_cast. rewrite Hiso. reflexivity.
Qed.

Theorem cv_anisotropic_cast_sound : forall sc size v c,
  wf_cval sc v ->
  gamma_cval v c ->
  gamma_cval (cv_anisotropic_cast size v) c.
Proof.
  intros sc size v c Hwf Hgam. unfold cv_anisotropic_cast.
  destruct (cv_is_isotropic v); [exact Hgam |].
  destruct (Z.leb size 0); [apply (cv_topify_with_origin_sound sc); assumption |].
  destruct v as [bs org | [| [b [s | fv | fv | iv]] [| p ps]]]; try exact Hgam.
  - destruct (Z.eqb b base_null && Z.eqb size 32); [exact Hgam | apply (cv_topify_with_origin_sound sc); assumption].
  - destruct (Z.eqb b base_null && Z.eqb size 64); [exact Hgam | apply (cv_topify_with_origin_sound sc); assumption].
Qed.

Theorem cv_extract_bits_wf : forall sc le start stop size v,
  wf_cval sc v -> wf_cval sc (cv_extract_bits le start stop size v).
Proof.
  intros sc le start stop size v Hwf. unfold cv_extract_bits.
  destruct (cv_is_isotropic v); [exact Hwf |].
  destruct (le && Z.leb 0 start && Z.leb start stop); [| apply cv_topify_with_origin_wf; exact Hwf].
  destruct v as [bs org | [| [b iv] [| p ps]]]; try (apply cv_topify_with_origin_wf; exact Hwf).
  destruct (Z.eqb b base_null && ival_is_int_only_b iv); [| apply cv_topify_with_origin_wf; exact Hwf].
  destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
  destruct Hkv as (_ & Hiv_wf & _ & _). simpl in Hiv_wf.
  simpl. split; [unfold sorted_strict; exact I |]. constructor; [| constructor].
  unfold wf_cval_entry, base_null; simpl.
  split; [lia | split; [| split; [exact I | intro; lia]]].
  apply IvalBitwise.extract_bits_wf. apply (ival_to_itv_over_wf sc); exact Hiv_wf.
Qed.

Theorem cv_extract_bits_isotropic : forall le start stop size v,
  cv_is_isotropic v = true -> cv_extract_bits le start stop size v = v.
Proof.
  intros le start stop size v Hiso. unfold cv_extract_bits. rewrite Hiso. reflexivity.
Qed.

Lemma z_extract_bits_zero : forall start stop,
  0 <= start -> start <= stop ->
  IvalBitwise.z_extract_bits start stop 0 = 0.
Proof.
  intros start stop Hs Hle. unfold IvalBitwise.z_extract_bits.
  rewrite Z.shiftr_0_l. apply Z.mod_0_l.
  pose proof (Z.pow_pos_nonneg 2 (stop - start + 1) ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem cv_extract_bits_sound_int : forall sc start stop size v z,
  wf_cval sc v ->
  0 <= start -> start <= stop ->
  gamma_cval v (CCInt z) ->
  gamma_cval (cv_extract_bits true start stop size v)
             (CCInt (IvalBitwise.z_extract_bits start stop z)).
Proof.
  intros sc start stop size v z Hwf Hs Hle Hgam. unfold cv_extract_bits.
  destruct (cv_is_isotropic v) eqn:Hiso.
  - destruct (cv_is_isotropic_spec v Hiso) as [[bs [org ->]] | [-> | Hzero]].
    + simpl; exact I.
    + exfalso; eapply cv_bottom_sound; eauto.
    + specialize (Hzero (CCInt z) Hgam).
      destruct Hzero as [Heq | [Heq | Heq]]; try discriminate.
      inversion Heq; subst z. rewrite z_extract_bits_zero by lia. exact Hgam.
  - assert (Hcond : (true && Z.leb 0 start && Z.leb start stop) = true).
    { rewrite !andb_true_iff, !Z.leb_le. repeat split; lia. }
    rewrite Hcond.
    destruct v as [bs org | [| [b iv] [| p ps]]]; try (simpl; exact I).
    + exfalso; eapply cv_bottom_sound; eauto.
    + destruct (Z.eqb b base_null && ival_is_int_only_b iv) eqn:Hbiv;
        [| simpl; exact I].
      rewrite andb_true_iff, Z.eqb_eq in Hbiv. destruct Hbiv as [-> _].
      destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
      destruct Hkv as (_ & Hiv_wf & _ & _). simpl in Hiv_wf, Hgam.
      simpl. apply IvalBitwise.extract_bits_sound; try assumption.
      * apply (ival_to_itv_over_wf sc); exact Hiv_wf.
      * apply (ival_to_itv_over_sound sc); assumption.
Qed.

Theorem cv_shift_bits_wf : forall sc shift v,
  wf_cval sc v -> wf_cval sc (cv_shift_bits shift v).
Proof.
  intros sc shift v Hwf. unfold cv_shift_bits.
  destruct (Z.eqb shift 0); [exact Hwf |].
  destruct (cv_is_isotropic v); [exact Hwf |].
  destruct (Z.ltb 0 shift); [| apply cv_topify_with_origin_wf; exact Hwf].
  destruct v as [bs org | [| [b iv] [| p ps]]]; try (apply cv_topify_with_origin_wf; exact Hwf).
  destruct (Z.eqb b base_null && ival_is_int_only_b iv); [| apply cv_topify_with_origin_wf; exact Hwf].
  destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
  destruct Hkv as (_ & Hiv_wf & _ & _). simpl in Hiv_wf.
  destruct (IvalBitwise.shift_left (ival_to_itv_over iv) (IvalSpec.inject_singleton shift)) as [| res] eqn:E.
  - apply cv_bottom_wf.
  - simpl. split; [exact I |]. constructor; [| constructor].
    unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [| split; [exact I | intro; lia]]].
    eapply IvalBitwise.shift_left_wf; [apply (ival_to_itv_over_wf sc); exact Hiv_wf | apply IvalSpec.inject_singleton_wf | exact E].
Qed.

Theorem cv_shift_bits_isotropic : forall shift v,
  cv_is_isotropic v = true -> cv_shift_bits shift v = v.
Proof.
  intros shift v Hiso. unfold cv_shift_bits.
  destruct (Z.eqb shift 0); [reflexivity | rewrite Hiso; reflexivity].
Qed.

Theorem cv_shift_bits_sound_int : forall sc shift v z,
  wf_cval sc v ->
  0 <= shift ->
  gamma_cval v (CCInt z) ->
  gamma_cval (cv_shift_bits shift v) (CCInt (Z.shiftl z shift)).
Proof.
  intros sc shift v z Hwf Hsh Hgam. unfold cv_shift_bits.
  destruct (Z.eqb_spec shift 0) as [-> | Hnz].
  - rewrite Z.shiftl_0_r. exact Hgam.
  - destruct (cv_is_isotropic v) eqn:Hiso.
    + destruct (cv_is_isotropic_spec v Hiso) as [[bs [org ->]] | [-> | Hzero]].
      * simpl; exact I.
      * exfalso; eapply cv_bottom_sound; eauto.
      * specialize (Hzero (CCInt z) Hgam).
        destruct Hzero as [Heq | [Heq | Heq]]; try discriminate.
        inversion Heq; subst z. rewrite Z.shiftl_0_l. exact Hgam.
    + destruct (Z.ltb_spec 0 shift) as [Hpos | Hnpos]; [| lia].
      destruct v as [bs org | [| [b iv] [| p ps]]]; try (simpl; exact I).
      * exfalso; eapply cv_bottom_sound; eauto.
      * destruct (Z.eqb b base_null && ival_is_int_only_b iv) eqn:Hbiv; [| simpl; exact I].
        rewrite andb_true_iff, Z.eqb_eq in Hbiv. destruct Hbiv as [-> _].
        destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
        destruct Hkv as (_ & Hiv_wf & _ & _). simpl in Hiv_wf, Hgam.
        destruct (IvalBitwise.shift_left_sound
                    (ival_to_itv_over iv) (IvalSpec.inject_singleton shift)
                    (ival_to_itv_over_wf sc iv Hiv_wf)
                    (IvalSpec.inject_singleton_wf shift)
                    z shift
                    (ival_to_itv_over_sound sc iv z Hiv_wf Hgam)
                    (proj2 (IvalSpec.inject_singleton_sound shift shift) eq_refl)
                    Hsh) as [res [Hsl Hres]].
        rewrite Hsl. simpl. exact Hres.
Qed.

Theorem cv_merge_neutral_element_wf : forall sc,
  1 <= sc -> wf_cval sc cv_merge_neutral_element.
Proof.
  intros sc Hsc. apply cv_singleton_zero_wf; exact Hsc.
Qed.

Theorem cv_merge_neutral_element_isotropic :
  cv_is_isotropic cv_merge_neutral_element = true.
Proof.
  reflexivity.
Qed.

Theorem cv_merge_distinct_bits_neutral_l : forall le v,
  cv_merge_distinct_bits le cv_merge_neutral_element v = v.
Proof.
  intros le [bs org | [| p rest]]; reflexivity.
Qed.

Theorem cv_merge_distinct_bits_neutral_r : forall le v,
  cv_merge_distinct_bits le v cv_merge_neutral_element = v.
Proof.
  intros le [bs org | [| [b [[| z [| z2 zs]] | fv | fv | it]] [| p ps]]]; try reflexivity.
  unfold cv_merge_distinct_bits, cv_merge_neutral_element, cv_singleton_zero. simpl.
  destruct (Z.eqb_spec b base_null) as [-> | Hne]; simpl; [| reflexivity].
  destruct (Z.eqb_spec z 0) as [-> | Hnz]; simpl; reflexivity.
Qed.

Theorem cv_merge_distinct_bits_wf : forall sc le v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_merge_distinct_bits le v1 v2).
Proof.
  intros sc le v1 v2 H1 H2. unfold cv_merge_distinct_bits.
  destruct (cv_is_bottom v1 || cv_is_bottom v2); [apply cv_bottom_wf |].
  destruct (cv_is_zero v1); [exact H2 |].
  destruct (cv_is_zero v2); [exact H1 |].
  assert (Htop : wf_cval sc (cv_join default_small_cardinal (cv_topify_with_origin 0 v1) (cv_topify_with_origin 0 v2))).
  { destruct v1 as [bs1 o1 | [| p1 r1]], v2 as [bs2 o2 | [| p2 r2]]; cbn [cv_topify_with_origin cv_join wf_cval] in *;
      try apply cv_bottom_wf;
      try exact H1; try exact H2;
      try (apply bs_union_wf; try exact H1; try exact H2; apply cv_map_bases_wf; tauto);
      try (destruct H1 as [Hs1 _]; apply cv_map_bases_wf; exact Hs1);
      try (destruct H2 as [Hs2 _]; apply cv_map_bases_wf; exact Hs2). }
  destruct v1 as [bs1 o1 | [| [b1 iv1] [| p1 r1]]]; try exact Htop.
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; try exact Htop.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null &&
            ival_is_int_only_b iv1 && ival_is_int_only_b iv2); [| exact Htop].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst.
  inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  simpl. split; [unfold sorted_strict; exact I |]. constructor; [| constructor].
  unfold wf_cval_entry, base_null; simpl.
  split; [lia | split; [| split; [exact I | intro; lia]]].
  apply IvalBitwise.bitwise_or_wf; apply (ival_to_itv_over_wf sc); assumption.
Qed.

Lemma cv_is_zero_int : forall v z,
  cv_is_zero v = true -> gamma_cval v (CCInt z) -> z = 0.
Proof.
  intros [bs org | [| [b [[| x [| y ys]] | fv | fv | it]] [| p ps]]] z Hz Hgam; simpl in *; try discriminate.
  rewrite andb_true_iff, !Z.eqb_eq in Hz. destruct Hz as [-> ->].
  simpl in Hgam. destruct Hgam as [-> | []]; reflexivity.
Qed.

Theorem cv_merge_distinct_bits_sound_int : forall sc le v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_merge_distinct_bits le v1 v2) (CCInt (Z.lor z1 z2)).
Proof.
  intros sc le v1 v2 z1 z2 H1 H2 Hg1 Hg2. unfold cv_merge_distinct_bits.
  destruct (cv_is_bottom v1) eqn:Hb1.
  - exfalso. eapply cv_is_bottom_sound; eauto.
  - destruct (cv_is_bottom v2) eqn:Hb2.
    + exfalso. eapply cv_is_bottom_sound; eauto.
    + simpl. destruct (cv_is_zero v1) eqn:Hz1.
      * pose proof (cv_is_zero_int v1 z1 Hz1 Hg1) as ->.
        rewrite Z.lor_0_l. exact Hg2.
      * destruct (cv_is_zero v2) eqn:Hz2.
        -- pose proof (cv_is_zero_int v2 z2 Hz2 Hg2) as ->.
           rewrite Z.lor_0_r. exact Hg1.
        -- assert (Htop : gamma_cval (cv_join default_small_cardinal (cv_topify_with_origin 0 v1) (cv_topify_with_origin 0 v2))
                                     (CCInt (Z.lor z1 z2))).
           { destruct v1 as [bs1 o1 | [| p1 r1]], v2 as [bs2 o2 | [| p2 r2]];
               try (simpl; exact I);
               try (exfalso; eapply cv_bottom_sound; eauto). }
           destruct v1 as [bs1 o1 | [| [b1 iv1] [| p1 r1]]]; try exact Htop.
           destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; try exact Htop.
           destruct (Z.eqb b1 base_null && Z.eqb b2 base_null &&
                     ival_is_int_only_b iv1 && ival_is_int_only_b iv2) eqn:Hc; [| exact Htop].
           rewrite !andb_true_iff, !Z.eqb_eq in Hc.
           destruct Hc as [[[-> ->] _] _].
           destruct H1 as [_ Hf1], H2 as [_ Hf2].
           inversion Hf1 as [| ? ? Hkv1 _]; subst.
           inversion Hf2 as [| ? ? Hkv2 _]; subst.
           destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _).
           simpl in Hw1, Hw2, Hg1, Hg2.
           simpl. apply IvalBitwise.bitwise_or_sound;
             try (apply (ival_to_itv_over_wf sc); assumption);
             apply (ival_to_itv_over_sound sc); assumption.
Qed.
