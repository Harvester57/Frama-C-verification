From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import BitVal TrOffset VOrUninit.
Import ListNotations.
Open Scope Z_scope.

(** Core periodic slice-list Offsetmap representation, canonical well-formedness,
    bit-level memory concretization, and constructors/shape operations. *)

Record slice : Type := mk_slice {
  sl_lo   : Z;          (* inclusive start bit *)
  sl_hi   : Z;          (* inclusive end bit, sl_lo <= sl_hi *)
  sl_rem  : Z;          (* alignment offset relative to sl_lo, 0 <= sl_rem < sl_modu *)
  sl_modu : Z;          (* value period/size in bits, sl_modu > 0 *)
  sl_val  : v_or_uninit
}.

Definition offsetmap : Type := list slice.

(** Absolute periodic alignment of a slice: (sl_lo + sl_rem) mod sl_modu. *)

Definition abs_rem (s : slice) : Z :=
  (sl_lo s + sl_rem s) mod sl_modu s.

Definition mk_norm_slice (lo hi rem modu : Z) (v : v_or_uninit) : slice :=
  if vou_is_isotropic v then mk_slice lo hi 0 1 v
  else if modu <=? 0 then mk_slice lo hi 0 1 (vou_topify v)
  else mk_slice lo hi (rem mod modu) modu v.

Definition slice_restrict (s : slice) (a b : Z) : slice :=
  if vou_is_isotropic (sl_val s) then mk_slice a b 0 1 (sl_val s)
  else mk_slice a b ((sl_lo s + sl_rem s - a) mod sl_modu s) (sl_modu s) (sl_val s).

Definition slice_shift (delta : Z) (s : slice) : slice :=
  mk_slice (sl_lo s + delta) (sl_hi s + delta) (sl_rem s) (sl_modu s) (sl_val s).

(** Well-formedness of a slice and canonical contiguous slice lists. *)

Definition wf_slice (s : slice) : Prop :=
  sl_lo s <= sl_hi s /\
  0 < sl_modu s /\
  0 <= sl_rem s < sl_modu s /\
  wf_vou (sl_val s) /\
  (vou_is_isotropic (sl_val s) = true -> sl_rem s = 0 /\ sl_modu s = 1).

(** Adjacent slices coalesce when they share value, period, and alignment,
    and the boundary lies on a period boundary (sl_rem s2 = 0), which holds
    automatically for all isotropic slices and all aligned periodic arrays. *)

Definition slices_can_coalesce (s1 s2 : slice) : bool :=
  vou_eqb (sl_val s1) (sl_val s2) &&
  Z.eqb (sl_modu s1) (sl_modu s2) &&
  Z.eqb (abs_rem s1) (abs_rem s2) &&
  Z.eqb (sl_rem s2) 0.

Fixpoint wf_slices_from (start : Z) (m : offsetmap) : Prop :=
  match m with
  | [] => True
  | s :: tl =>
      wf_slice s /\
      sl_lo s = start /\
      (match tl with
       | [] => True
       | s2 :: _ => slices_can_coalesce s s2 = false
       end) /\
      wf_slices_from (sl_hi s + 1) tl
  end.

Definition wf_offsetmap (m : offsetmap) : Prop :=
  wf_slices_from 0 m.

(** Concrete memory concretization. *)

Definition gamma_slice (le : bool) (s : slice) (M : mem) : Prop :=
  forall w0,
    w0 mod sl_modu s = abs_rem s ->
    w0 <= sl_hi s ->
    sl_lo s < w0 + sl_modu s ->
    exists cw,
      gamma_v le (sl_modu s) (sl_val s) cw /\
      forall p,
        Z.max (sl_lo s) w0 <= p <= Z.min (sl_hi s) (w0 + sl_modu s - 1) ->
        M p = cw (p - w0).

Definition gamma_offsetmap (le : bool) (m : offsetmap) (M : mem) : Prop :=
  Forall (fun s => gamma_slice le s M) m.

(** Coalescing constructor and normalization. *)

Definition cons_coalesce (s : slice) (tl : offsetmap) : offsetmap :=
  match tl with
  | [] => [s]
  | s2 :: tl' =>
      if Z.eqb (sl_hi s + 1) (sl_lo s2) && slices_can_coalesce s s2 then
        mk_slice (sl_lo s) (sl_hi s2) (sl_rem s) (sl_modu s) (sl_val s) :: tl'
      else
        s :: tl
  end.

Fixpoint om_normalize (m : offsetmap) : offsetmap :=
  match m with
  | [] => []
  | s :: tl => cons_coalesce s (om_normalize tl)
  end.

(** Size and bounds helpers. *)

Fixpoint om_last_hi (m : offsetmap) : Z :=
  match m with
  | [] => -1
  | [s] => sl_hi s
  | _ :: tl => om_last_hi tl
  end.

Definition om_size (m : offsetmap) : Z :=
  om_last_hi m + 1.

Definition om_bounds (m : offsetmap) : option (Z * Z) :=
  match m with
  | [] => None
  | s :: _ => Some (sl_lo s, om_last_hi m)
  end.

(** Constructors and shape predicates. *)

Definition om_empty : offsetmap := [].

Definition om_create (size : Z) (v : v_or_uninit) (size_v : Z) : offsetmap :=
  if size <=? 0 then []
  else [mk_norm_slice 0 (size - 1) 0 size_v v].

Definition om_create_isotropic (size : Z) (v : v_or_uninit) : offsetmap :=
  if size <=? 0 then []
  else [mk_slice 0 (size - 1) 0 1 (if vou_is_isotropic v then v else vou_topify v)].

Definition om_is_single_interval (m : offsetmap) : bool :=
  match m with
  | [_] => true
  | _ => false
  end.

Definition om_single_interval_value (m : offsetmap) : option v_or_uninit :=
  match m with
  | [s] => Some (sl_val s)
  | _ => None
  end.

Definition om_is_same_value (m : offsetmap) (v : v_or_uninit) : bool :=
  forallb (fun s => vou_eqb (sl_val s) v) m.

Definition om_cardinal_zero_or_one (m : offsetmap) : bool :=
  forallb (fun s => vou_cardinal_zero_or_one (sl_val s)) m.

(** ========================================================================= *)
(** Fundamental lemmas on slices, abs_rem, and gamma_slice                    *)
(** ========================================================================= *)

Lemma abs_rem_bounds : forall s,
  0 < sl_modu s -> 0 <= abs_rem s < sl_modu s.
Proof.
  intros s Hm. unfold abs_rem. apply Z.mod_pos_bound; exact Hm.
Qed.

Lemma abs_rem_shift : forall lo rem modu delta,
  0 < modu ->
  (lo + delta + rem) mod modu = ((lo + rem) mod modu + delta) mod modu.
Proof.
  intros lo rem modu delta Hm.
  symmetry.
  rewrite Z.add_mod by lia.
  rewrite Z.mod_mod by lia.
  rewrite <- Z.add_mod by lia.
  f_equal. lia.
Qed.

Lemma mk_norm_slice_wf : forall lo hi rem modu v,
  lo <= hi -> wf_vou v ->
  wf_slice (mk_norm_slice lo hi rem modu v).
Proof.
  intros lo hi rem modu v Hlh Hwf.
  unfold mk_norm_slice.
  destruct (vou_is_isotropic v) eqn:Hiso.
  - unfold wf_slice; simpl.
    split; [exact Hlh | split; [lia | split; [lia | split; [exact Hwf | intros _; split; reflexivity]]]].
  - destruct (modu <=? 0) eqn:Hm.
    + unfold wf_slice; simpl.
      split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_topify_wf; exact Hwf | intros _; split; reflexivity]]]].
    + apply Z.leb_gt in Hm.
      unfold wf_slice; simpl.
      pose proof (Z.mod_pos_bound rem modu Hm).
      split; [exact Hlh | split; [exact Hm | split; [lia | split; [exact Hwf | intro Hc; congruence]]]].
Qed.

Lemma slice_restrict_wf : forall s a b,
  wf_slice s -> a <= b ->
  wf_slice (slice_restrict s a b).
Proof.
  intros s a b (Hlh & Hm & Hr & Hwv & Hiso) Hab.
  unfold slice_restrict.
  destruct (vou_is_isotropic (sl_val s)) eqn:Ei.
  - unfold wf_slice; simpl.
    split; [exact Hab | split; [lia | split; [lia | split; [exact Hwv | intros _; split; reflexivity]]]].
  - unfold wf_slice; simpl.
    pose proof (Z.mod_pos_bound (sl_lo s + sl_rem s - a) (sl_modu s) Hm).
    split; [exact Hab | split; [exact Hm | split; [lia | split; [exact Hwv | intro Hc; congruence]]]].
Qed.

Lemma slice_restrict_abs_rem : forall s a b,
  wf_slice s ->
  abs_rem (slice_restrict s a b) = abs_rem s.
Proof.
  intros s a b (Hlh & Hm & Hr & Hwv & Hiso).
  unfold slice_restrict, abs_rem.
  destruct (vou_is_isotropic (sl_val s)) eqn:Ei.
  - destruct (Hiso eq_refl) as [Hr0 Hm1].
    simpl. rewrite Hm1, !Z.mod_1_r. reflexivity.
  - simpl. rewrite Z.add_mod by lia.
    rewrite Z.mod_mod by lia.
    rewrite <- Z.add_mod by lia.
    f_equal. lia.
Qed.

Lemma slice_restrict_lo : forall s a b, sl_lo (slice_restrict s a b) = a.
Proof.
  intros s a b. unfold slice_restrict. destruct (vou_is_isotropic (sl_val s)); reflexivity.
Qed.

Lemma slice_restrict_hi : forall s a b, sl_hi (slice_restrict s a b) = b.
Proof.
  intros s a b. unfold slice_restrict. destruct (vou_is_isotropic (sl_val s)); reflexivity.
Qed.

Lemma slice_restrict_val : forall s a b, sl_val (slice_restrict s a b) = sl_val s.
Proof.
  intros s a b. unfold slice_restrict. destruct (vou_is_isotropic (sl_val s)); reflexivity.
Qed.

Lemma slice_restrict_modu : forall s a b,
  wf_slice s -> sl_modu (slice_restrict s a b) = sl_modu s.
Proof.
  intros s a b (_ & _ & _ & _ & Hiso).
  unfold slice_restrict.
  destruct (vou_is_isotropic (sl_val s)) eqn:Ei; [| reflexivity].
  destruct (Hiso eq_refl) as [_ Hm1]. simpl. lia.
Qed.

Lemma slice_shift_wf : forall delta s,
  wf_slice s -> wf_slice (slice_shift delta s).
Proof.
  intros delta s (Hlh & Hm & Hr & Hwv & Hiso).
  unfold wf_slice, slice_shift; simpl.
  split; [lia | split; [exact Hm | split; [exact Hr | split; [exact Hwv | exact Hiso]]]].
Qed.

Lemma gamma_slice_ext : forall le s M1 M2,
  (forall p, sl_lo s <= p <= sl_hi s -> M1 p = M2 p) ->
  gamma_slice le s M1 ->
  gamma_slice le s M2.
Proof.
  intros le s M1 M2 Hext Hg w0 Hmod Hle Hlt.
  destruct (Hg w0 Hmod Hle Hlt) as [cw [Hcw Hp]].
  exists cw. split; [exact Hcw |].
  intros p Hpr. rewrite <- Hext by lia. apply Hp; exact Hpr.
Qed.

Lemma gamma_slice_implies_bit : forall le s M p,
  wf_slice s ->
  gamma_slice le s M ->
  sl_lo s <= p <= sl_hi s ->
  gamma_bit (sl_val s) (M p).
Proof.
  intros le s M p (Hlh & Hm & Hr & Hwv & _) Hg Hp.
  set (w0 := round_down_mod p (abs_rem s) (sl_modu s)).
  assert (Har : 0 <= abs_rem s < sl_modu s) by (apply abs_rem_bounds; exact Hm).
  assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hm).
  assert (Hw0_gt : p - sl_modu s < w0) by (apply round_down_mod_gt; exact Hm).
  assert (Hw0_mod : w0 mod sl_modu s = abs_rem s) by (apply round_down_mod_mod; assumption).
  destruct (Hg w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Heq]].
  rewrite Heq by lia.
  eapply gamma_v_implies_bits; [exact Hcw | lia].
Qed.

Lemma gamma_slice_isotropic_iff : forall le s M,
  wf_slice s ->
  vou_is_isotropic (sl_val s) = true ->
  (gamma_slice le s M <-> forall p, sl_lo s <= p <= sl_hi s -> gamma_bit (sl_val s) (M p)).
Proof.
  intros le s M Hwf Hiso.
  split.
  - intros Hg p Hp. eapply gamma_slice_implies_bit; eassumption.
  - intros Hbits w0 Hmod Hle Hlt.
    destruct Hwf as (Hlh & Hm & Hr & Hwv & Hiso_norm).
    destruct (Hiso_norm Hiso) as [Hr0 Hm1].
    set (p0 := Z.max (sl_lo s) w0).
    assert (Hp0 : sl_lo s <= p0 <= sl_hi s) by (unfold p0; lia).
    exists (fun _ => M p0).
    split.
    + rewrite gamma_v_isotropic_iff by exact Hiso.
      intros k _. apply Hbits; exact Hp0.
    + intros p Hpr. f_equal. unfold p0. lia.
Qed.

Lemma gamma_slice_isotropic_any_modu : forall le s M,
  sl_lo s <= sl_hi s ->
  0 < sl_modu s ->
  vou_is_isotropic (sl_val s) = true ->
  (forall p, sl_lo s <= p <= sl_hi s -> gamma_bit (sl_val s) (M p)) ->
  gamma_slice le s M.
Proof.
  intros le s M Hlh Hm Hiso Hbits w0 Hmod Hle Hlt.
  set (p0 := Z.max (sl_lo s) w0).
  assert (Hp0 : sl_lo s <= p0 <= sl_hi s) by (unfold p0; lia).
  exists (fun k => if (sl_lo s <=? w0 + k) && (w0 + k <=? sl_hi s) then M (w0 + k) else M p0).
  split.
  - rewrite gamma_v_isotropic_iff by exact Hiso.
    intros k Hk.
    destruct ((sl_lo s <=? w0 + k) && (w0 + k <=? sl_hi s)) eqn:Hin.
    + apply andb_true_iff in Hin; destruct Hin as [H1 H2].
      apply Z.leb_le in H1; apply Z.leb_le in H2.
      apply Hbits; lia.
    + apply Hbits; exact Hp0.
  - intros p Hpr.
    replace (w0 + (p - w0)) with p by lia.
    replace ((sl_lo s <=? p) && (p <=? sl_hi s)) with true.
    + reflexivity.
    + symmetry. apply andb_true_iff; split; apply Z.leb_le; lia.
Qed.

Lemma gamma_slice_restrict : forall le s a b M,
  wf_slice s ->
  sl_lo s <= a -> a <= b -> b <= sl_hi s ->
  gamma_slice le s M ->
  gamma_slice le (slice_restrict s a b) M.
Proof.
  intros le s a b M Hwf Hla Hab Hbh Hg w0 Hmod Hle Hlt.
  rewrite slice_restrict_abs_rem in Hmod by exact Hwf.
  rewrite slice_restrict_modu in * by exact Hwf.
  rewrite slice_restrict_lo in Hlt.
  rewrite slice_restrict_hi in Hle.
  rewrite slice_restrict_val.
  destruct (Hg w0 Hmod (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Hp]].
  exists cw. split; [exact Hcw |].
  intros p Hpr. rewrite slice_restrict_lo, slice_restrict_hi in Hpr.
  apply Hp; lia.
Qed.

Lemma gamma_slice_topify : forall le s M,
  wf_slice s ->
  gamma_slice le s M ->
  gamma_slice le (mk_slice (sl_lo s) (sl_hi s) 0 1 (vou_topify (sl_val s))) M.
Proof.
  intros le s M Hwf Hg.
  apply gamma_slice_isotropic_iff.
  - destruct Hwf as (Hlh & _ & _ & Hwv & _).
    unfold wf_slice; simpl.
    split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_topify_wf; exact Hwv | intros _; split; reflexivity]]]].
  - simpl. apply vou_topify_isotropic.
  - simpl. intros p Hp.
    pose proof (gamma_slice_implies_bit le s M p Hwf Hg Hp) as Hb.
    destruct (sl_val s) as [f [| | lo hi r m |]]; simpl in *; exact Hb.
Qed.

Lemma gamma_slice_val_incl : forall le s v' M,
  wf_slice s -> wf_vou v' ->
  vou_is_included (sl_val s) v' = true ->
  gamma_slice le s M ->
  gamma_slice le (mk_norm_slice (sl_lo s) (sl_hi s) (sl_rem s) (sl_modu s) v') M.
Proof.
  intros le s v' M Hwf Hwv' Hinc Hg.
  destruct Hwf as (Hlh & Hm & Hr & Hwv & Hiso).
  unfold mk_norm_slice.
  destruct (vou_is_isotropic v') eqn:Hiso'.
  - apply gamma_slice_isotropic_iff.
    + unfold wf_slice; simpl.
      split; [exact Hlh | split; [lia | split; [lia | split; [exact Hwv' | intros _; split; reflexivity]]]].
    + exact Hiso'.
    + simpl. intros p Hp.
      set (w0 := round_down_mod p (abs_rem s) (sl_modu s)).
      assert (Har : 0 <= abs_rem s < sl_modu s) by (apply abs_rem_bounds; exact Hm).
      assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hm).
      assert (Hw0_gt : p - sl_modu s < w0) by (apply round_down_mod_gt; exact Hm).
      assert (Hw0_mod : w0 mod sl_modu s = abs_rem s) by (apply round_down_mod_mod; assumption).
      destruct (Hg w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Heq]].
      pose proof (vou_is_included_sound le (sl_modu s) (sl_val s) v' cw Hwv Hwv' Hm Hinc Hcw) as Hcw'.
      rewrite Heq by lia.
      eapply gamma_v_implies_bits; [exact Hcw' | lia].
  - replace (sl_modu s <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hm).
    rewrite Z.mod_small by exact Hr.
    intros w0 Hmod Hle Hlt. unfold abs_rem in Hmod; simpl in *.
    destruct (Hg w0 Hmod Hle Hlt) as [cw [Hcw Hp]].
    exists cw. split; [| exact Hp].
    exact (vou_is_included_sound le (sl_modu s) (sl_val s) v' cw Hwv Hwv' Hm Hinc Hcw).
Qed.

Lemma gamma_slice_shift_iff : forall le delta s M,
  wf_slice s ->
  (gamma_slice le (slice_shift delta s) M <->
   gamma_slice le s (fun p => M (p + delta))).
Proof.
  intros le delta s M (Hlh & Hm & Hr & Hwv & _).
  split; intros Hg w0 Hmod Hle Hlt.
  - set (w0' := w0 + delta).
    assert (Hmod' : w0' mod sl_modu (slice_shift delta s) = abs_rem (slice_shift delta s)).
    { unfold w0', slice_shift, abs_rem; simpl.
      rewrite Z.add_mod by lia. rewrite Hmod.
      unfold abs_rem. rewrite <- Z.add_mod by lia. f_equal. lia. }
    destruct (Hg w0' Hmod' (ltac:(simpl; lia)) (ltac:(simpl; lia))) as [cw [Hcw Hp]].
    exists cw. split; [exact Hcw |].
    intros p Hpr.
    replace (p - w0) with ((p + delta) - w0') by (unfold w0'; lia).
    apply Hp. unfold w0', slice_shift; simpl; lia.
  - set (w0' := w0 - delta).
    assert (Hmod' : w0' mod sl_modu s = abs_rem s).
    { unfold w0', abs_rem. unfold slice_shift, abs_rem in Hmod; simpl in Hmod.
      rewrite Zminus_mod, Hmod, <- Zminus_mod. f_equal. lia. }
    destruct (Hg w0' Hmod' (ltac:(simpl in *; lia)) (ltac:(simpl in *; lia))) as [cw [Hcw Hp]].
    exists cw. split; [exact Hcw |].
    intros p Hpr.
    replace p with ((p - delta) + delta) at 1 by lia.
    replace (p - w0) with ((p - delta) - w0') by (unfold w0'; lia).
    apply Hp. unfold w0'; simpl in *; lia.
Qed.

Lemma gamma_slice_not_bottom : forall le s M,
  wf_slice s ->
  gamma_slice le s M ->
  vou_is_bottom (sl_val s) = false.
Proof.
  intros le s M Hwf Hg.
  destruct (vou_is_bottom (sl_val s)) eqn:Hb; [| reflexivity].
  exfalso.
  destruct Hwf as (Hlh & Hm & Hr & _).
  set (w0 := round_down_mod (sl_lo s) (abs_rem s) (sl_modu s)).
  assert (Har : 0 <= abs_rem s < sl_modu s) by (apply abs_rem_bounds; exact Hm).
  assert (Hw0_le : w0 <= sl_lo s) by (apply round_down_mod_le; exact Hm).
  assert (Hw0_gt : sl_lo s - sl_modu s < w0) by (apply round_down_mod_gt; exact Hm).
  assert (Hw0_mod : w0 mod sl_modu s = abs_rem s) by (apply round_down_mod_mod; assumption).
  destruct (Hg w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw [Hcw _]].
  exact (vou_is_bottom_empty (sl_val s) le (sl_modu s) cw Hm Hb Hcw).
Qed.

(** Coalescing soundness and exactness. *)

Lemma slices_can_coalesce_spec : forall s1 s2,
  slices_can_coalesce s1 s2 = true <->
  (sl_val s1 = sl_val s2 /\ sl_modu s1 = sl_modu s2 /\ abs_rem s1 = abs_rem s2 /\ sl_rem s2 = 0).
Proof.
  intros s1 s2. unfold slices_can_coalesce.
  rewrite !andb_true_iff, vou_eqb_iff, !Z.eqb_eq.
  tauto.
Qed.

Lemma gamma_slice_coalesce_iff : forall le s1 s2 M,
  wf_slice s1 -> wf_slice s2 ->
  sl_hi s1 + 1 = sl_lo s2 ->
  slices_can_coalesce s1 s2 = true ->
  (gamma_slice le (mk_slice (sl_lo s1) (sl_hi s2) (sl_rem s1) (sl_modu s1) (sl_val s1)) M <->
   gamma_slice le s1 M /\ gamma_slice le s2 M).
Proof.
  intros le s1 s2 M Hwf1 Hwf2 Hadj Hcoal.
  apply slices_can_coalesce_spec in Hcoal.
  destruct Hcoal as (Hval & Hmodu & Har & Hr2).
  destruct Hwf1 as (Hlh1 & Hm1 & Hr1 & Hwv1 & _).
  destruct Hwf2 as (Hlh2 & Hm2 & _ & _ & _).
  assert (Hlo2_mod : sl_lo s2 mod sl_modu s1 = abs_rem s1).
  { rewrite Har. unfold abs_rem. rewrite Hr2, Z.add_0_r, Hmodu. reflexivity. }
  split.
  - intro Hg. split; intros w0 Hwmod Hwle Hwlt.
    + destruct (Hg w0 Hwmod (ltac:(simpl; lia)) (ltac:(simpl; lia))) as [cw [Hcw Hp]].
      exists cw. split; [exact Hcw |].
      intros p Hpr. apply Hp; simpl; lia.
    + rewrite <- Hmodu, <- Har in Hwmod.
      destruct (Hg w0 Hwmod (ltac:(simpl; lia)) (ltac:(simpl; lia))) as [cw [Hcw Hp]].
      exists cw. split; [rewrite <- Hmodu, <- Hval; exact Hcw |].
      intros p Hpr. apply Hp; simpl; lia.
  - intros [Hg1 Hg2] w0 Hwmod Hwle Hwlt. unfold abs_rem in Hwmod; simpl in *.
    assert (Hwmod1 : w0 mod sl_modu s1 = abs_rem s1) by exact Hwmod.
    assert (Hdiff_mod : (sl_lo s2 - w0) mod sl_modu s1 = 0).
    { rewrite Zminus_mod, Hlo2_mod, Hwmod1.
      replace (abs_rem s1 - abs_rem s1) with 0 by lia. apply Z.mod_0_l; lia. }
    pose proof (Z.div_mod (sl_lo s2 - w0) (sl_modu s1) (ltac:(lia))) as Hdm.
    rewrite Hdiff_mod, Z.add_0_r in Hdm.
    set (q := (sl_lo s2 - w0) / sl_modu s1) in *.
    destruct (Z_le_gt_dec 1 q) as [Hq1 | Hq0].
    + assert (Hw_hi : w0 + sl_modu s1 - 1 <= sl_hi s1) by nia.
      destruct (Hg1 w0 Hwmod (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Hp]].
      exists cw. split; [exact Hcw |].
      intros p Hpr. apply Hp; lia.
    + assert (Hw_lo : sl_lo s2 <= w0) by nia.
      assert (Hwmod2 : w0 mod sl_modu s2 = abs_rem s2) by (rewrite <- Hmodu, <- Har; exact Hwmod).
      destruct (Hg2 w0 Hwmod2 (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Hp]].
      exists cw. split; [rewrite Hmodu, Hval; exact Hcw |].
      intros p Hpr. apply Hp; lia.
Qed.

(** Lemmas on cons_coalesce, om_normalize, wf_slices_from, and om_size. *)

Lemma cons_coalesce_wf : forall s tl,
  wf_slice s ->
  wf_slices_from (sl_hi s + 1) tl ->
  wf_slices_from (sl_lo s) (cons_coalesce s tl).
Proof.
  intros s [| s2 tl'] Hwfs Hwftl; unfold cons_coalesce.
  - simpl. split; [exact Hwfs | split; [reflexivity | split; exact I]].
  - destruct Hwftl as (Hwfs2 & Hlo2 & Hnext & Hrest).
    replace (sl_hi s + 1 =? sl_lo s2) with true by (symmetry; apply Z.eqb_eq; lia).
    simpl andb.
    destruct (slices_can_coalesce s s2) eqn:Hcoal.
    + pose proof Hcoal as Hcoal'.
      apply slices_can_coalesce_spec in Hcoal'.
      destruct Hcoal' as (Hval & Hmodu & Har & Hr2).
      destruct Hwfs as (Hlh1 & Hm1 & Hr1 & Hwv1 & Hiso1).
      destruct Hwfs2 as (Hlh2 & Hm2 & _ & _ & _).
      simpl. split.
      * unfold wf_slice; simpl.
        split; [lia | split; [exact Hm1 | split; [exact Hr1 | split; [exact Hwv1 | exact Hiso1]]]].
      * split; [reflexivity | split; [| exact Hrest]].
        destruct tl' as [| s3 tl'']; [exact I |].
        replace (slices_can_coalesce (mk_slice (sl_lo s) (sl_hi s2) (sl_rem s) (sl_modu s) (sl_val s)) s3)
           with (slices_can_coalesce s2 s3); [exact Hnext |].
        unfold slices_can_coalesce, abs_rem; simpl.
        unfold abs_rem in Har. rewrite Har, Hval, Hmodu. reflexivity.
    + simpl.
      split; [exact Hwfs | split; [reflexivity | split; [exact Hcoal |]]].
      split; [exact Hwfs2 | split; [exact Hlo2 | split; [exact Hnext | exact Hrest]]].
Qed.

Lemma cons_coalesce_gamma_iff : forall le s tl M,
  wf_slice s ->
  wf_slices_from (sl_hi s + 1) tl ->
  (gamma_offsetmap le (cons_coalesce s tl) M <->
   gamma_slice le s M /\ gamma_offsetmap le tl M).
Proof.
  intros le s [| s2 tl'] M Hwfs Hwftl; unfold cons_coalesce, gamma_offsetmap.
  - split; intro H.
    + inversion H; subst. split; [assumption | constructor].
    + destruct H as [Hs _]. constructor; [exact Hs | constructor].
  - destruct Hwftl as (Hwfs2 & Hlo2 & _ & _).
    replace (sl_hi s + 1 =? sl_lo s2) with true by (symmetry; apply Z.eqb_eq; lia).
    simpl andb.
    destruct (slices_can_coalesce s s2) eqn:Hcoal.
    + split; intro H.
      * inversion H as [| ? ? H12 Htl']; subst.
        apply (gamma_slice_coalesce_iff le s s2 M Hwfs Hwfs2 (eq_sym Hlo2) Hcoal) in H12.
        destruct H12 as [H1 H2]. split; [exact H1 | constructor; assumption].
      * destruct H as [H1 H23]. inversion H23 as [| ? ? H2 Htl']; subst.
        constructor; [| exact Htl'].
        apply (gamma_slice_coalesce_iff le s s2 M Hwfs Hwfs2 (eq_sym Hlo2) Hcoal).
        split; assumption.
    + split; intro H.
      * inversion H; subst. split; assumption.
      * destruct H as [H1 H23]. constructor; assumption.
Qed.

Lemma cons_coalesce_last_hi : forall s tl,
  wf_slices_from (sl_hi s + 1) tl ->
  om_last_hi (cons_coalesce s tl) = match tl with [] => sl_hi s | _ => om_last_hi tl end.
Proof.
  intros s [| s2 tl'] Hwftl; unfold cons_coalesce.
  - reflexivity.
  - destruct Hwftl as (_ & Hlo2 & _ & _).
    replace (sl_hi s + 1 =? sl_lo s2) with true by (symmetry; apply Z.eqb_eq; lia).
    simpl andb.
    destruct (slices_can_coalesce s s2).
    + destruct tl'; reflexivity.
    + destruct tl'; reflexivity.
Qed.

Lemma wf_slices_from_nonneg_hi : forall start m,
  wf_slices_from start m -> m <> [] ->
  start <= om_last_hi m.
Proof.
  intros start m. revert start.
  induction m as [| s tl IH]; intros start Hwf Hne; [congruence |].
  destruct Hwf as (Hwfs & Hlo & _ & Hrest).
  destruct Hwfs as (Hlh & _).
  destruct tl as [| s2 tl'].
  - simpl. lia.
  - change (start <= om_last_hi (s2 :: tl')).
    specialize (IH (sl_hi s + 1) Hrest (ltac:(discriminate))). lia.
Qed.

Lemma wf_offsetmap_size_nonneg : forall m,
  wf_offsetmap m -> 0 <= om_size m.
Proof.
  intros [| s tl] Hwf.
  - unfold om_size; simpl; lia.
  - unfold om_size. pose proof (wf_slices_from_nonneg_hi 0 (s :: tl) Hwf (ltac:(discriminate))). lia.
Qed.

Lemma wf_offsetmap_empty_iff_size_0 : forall m,
  wf_offsetmap m -> (m = [] <-> om_size m = 0).
Proof.
  intros [| s tl] Hwf; unfold om_size.
  - simpl; split; lia || reflexivity.
  - pose proof (wf_slices_from_nonneg_hi 0 (s :: tl) Hwf (ltac:(discriminate))).
    split; [discriminate | lia].
Qed.

Lemma wf_slices_from_find_bit : forall start m p,
  wf_slices_from start m ->
  m <> [] ->
  start <= p <= om_last_hi m ->
  exists s, In s m /\ sl_lo s <= p <= sl_hi s.
Proof.
  intros start m. revert start.
  induction m as [| s tl IH]; intros start p Hwf Hne Hp; [congruence |].
  destruct Hwf as (Hwfs & Hlo & _ & Hrest).
  destruct Hwfs as (Hlh & _).
  destruct (Z_le_gt_dec p (sl_hi s)) as [Hle | Hgt].
  - exists s. split; [left; reflexivity | lia].
  - destruct tl as [| s2 tl'].
    + simpl in Hp; lia.
    + destruct (IH (sl_hi s + 1) p Hrest (ltac:(discriminate)) (ltac:(simpl in *; lia))) as [s' [Hin Hpr]].
      exists s'. split; [right; exact Hin | exact Hpr].
Qed.

Lemma wf_slices_from_in_bounds : forall start m s,
  wf_slices_from start m ->
  In s m ->
  wf_slice s /\ start <= sl_lo s /\ sl_hi s <= om_last_hi m.
Proof.
  intros start m. revert start.
  induction m as [| s1 tl IH]; intros start s Hwf Hin; [simpl in Hin; contradiction |].
  destruct Hwf as (Hwfs1 & Hlo1 & _ & Hrest).
  destruct Hin as [<- | Hin].
  - split; [exact Hwfs1 | split; [lia |]].
    destruct tl as [| s2 tl']; [simpl; lia |].
    pose proof (wf_slices_from_nonneg_hi (sl_hi s1 + 1) (s2 :: tl') Hrest (ltac:(discriminate))).
    change (sl_hi s1 <= om_last_hi (s2 :: tl')). lia.
  - destruct (IH (sl_hi s1 + 1) s Hrest Hin) as (Hwfs & Hlo & Hhi).
    destruct tl as [| s2 tl']; [simpl in Hin; contradiction |].
    destruct Hwfs1 as (Hlh1 & _).
    split; [exact Hwfs | split; [lia |]].
    change (sl_hi s <= om_last_hi (s2 :: tl')). exact Hhi.
Qed.

Lemma wf_offsetmap_in_wf : forall m s,
  wf_offsetmap m -> In s m -> wf_slice s.
Proof.
  intros m s Hwf Hin. exact (proj1 (wf_slices_from_in_bounds 0 m s Hwf Hin)).
Qed.

Lemma gamma_offsetmap_find_bit : forall le m M p,
  wf_offsetmap m ->
  0 <= p < om_size m ->
  gamma_offsetmap le m M ->
  exists s, In s m /\ wf_slice s /\ sl_lo s <= p <= sl_hi s /\ gamma_slice le s M.
Proof.
  intros le m M p Hwf Hp Hg.
  destruct m as [| s0 tl]; [unfold om_size in Hp; simpl in Hp; lia |].
  destruct (wf_slices_from_find_bit 0 (s0 :: tl) p Hwf (ltac:(discriminate)) (ltac:(unfold om_size in Hp; lia)))
    as [s [Hin Hpr]].
  exists s. split; [exact Hin | split; [eapply wf_offsetmap_in_wf; eassumption | split; [exact Hpr |]]].
  unfold gamma_offsetmap in Hg. rewrite Forall_forall in Hg. apply Hg; exact Hin.
Qed.

Lemma om_normalize_wf_from : forall start m,
  (fix raw_wf (st : Z) (l : offsetmap) : Prop :=
     match l with
     | [] => True
     | s :: tl => wf_slice s /\ sl_lo s = st /\ raw_wf (sl_hi s + 1) tl
     end) start m ->
  wf_slices_from start (om_normalize m) /\
  (m <> [] -> om_normalize m <> [] /\ om_last_hi (om_normalize m) = om_last_hi m).
Proof.
  intros start m. revert start.
  induction m as [| s tl IH]; intros start Hraw; simpl in *.
  - split; [exact I | intro H; congruence].
  - destruct Hraw as (Hwfs & Hlo & Hrest).
    destruct (IH (sl_hi s + 1) Hrest) as [Hwf_n Hne_n].
    split.
    + rewrite <- Hlo. apply cons_coalesce_wf; assumption.
    + intros _.
      pose proof (cons_coalesce_last_hi s (om_normalize tl) Hwf_n) as Hhi.
      destruct tl as [| s2 tl'].
      * simpl. split; [discriminate | reflexivity].
      * destruct (Hne_n (ltac:(discriminate))) as [Hne2 Hhi2].
        split.
        -- unfold cons_coalesce. destruct (om_normalize (s2 :: tl')); [congruence |].
           destruct ((sl_hi s + 1 =? sl_lo s0) && slices_can_coalesce s s0); discriminate.
        -- rewrite Hhi. destruct (om_normalize (s2 :: tl')); [congruence | exact Hhi2].
Qed.

(** ========================================================================= *)
(** Well-formedness and soundness of constructors and shape operations        *)
(** ========================================================================= *)

Theorem om_empty_wf : wf_offsetmap om_empty.
Proof. exact I. Qed.

Theorem om_empty_sound : forall le M, gamma_offsetmap le om_empty M.
Proof. intros le M. constructor. Qed.

Theorem om_create_wf : forall size v size_v,
  wf_vou v -> wf_offsetmap (om_create size v size_v).
Proof.
  intros size v size_v Hwv. unfold om_create.
  destruct (size <=? 0) eqn:Hsz; [exact I |].
  apply Z.leb_gt in Hsz.
  unfold wf_offsetmap; simpl.
  split; [apply mk_norm_slice_wf; [lia | exact Hwv] | split; [| split; exact I]].
  unfold mk_norm_slice. destruct (vou_is_isotropic v); [reflexivity |].
  destruct (size_v <=? 0); reflexivity.
Qed.

Theorem om_create_size : forall size v size_v,
  0 <= size -> om_size (om_create size v size_v) = size.
Proof.
  intros size v size_v Hsz. unfold om_create, om_size.
  destruct (size <=? 0) eqn:E; [apply Z.leb_le in E; simpl; lia |].
  unfold mk_norm_slice.
  destruct (vou_is_isotropic v); simpl; [lia |].
  destruct (size_v <=? 0); simpl; lia.
Qed.

Theorem om_create_sound : forall le size v size_v M,
  wf_vou v -> 0 < size -> 0 < size_v ->
  (forall w0, w0 mod size_v = 0 -> w0 <= size - 1 -> 0 < w0 + size_v ->
     exists cw, gamma_v le size_v v cw /\
       forall p, Z.max 0 w0 <= p <= Z.min (size - 1) (w0 + size_v - 1) -> M p = cw (p - w0)) ->
  gamma_offsetmap le (om_create size v size_v) M.
Proof.
  intros le size v size_v M Hwv Hsz Hsv Hper.
  unfold om_create.
  replace (size <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hsz).
  constructor; [| constructor].
  unfold mk_norm_slice.
  destruct (vou_is_isotropic v) eqn:Hiso.
  - apply gamma_slice_isotropic_iff; [unfold wf_slice; simpl; split; [lia | split; [lia | split; [lia | split; [exact Hwv | intros _; split; reflexivity]]]] | exact Hiso |].
    simpl. intros p Hp.
    set (w0 := round_down_mod p 0 size_v).
    assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hsv).
    assert (Hw0_gt : p - size_v < w0) by (apply round_down_mod_gt; exact Hsv).
    assert (Hw0_mod : w0 mod size_v = 0) by (apply round_down_mod_mod; lia).
    destruct (Hper w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Heq]].
    rewrite Heq by lia.
    eapply gamma_v_implies_bits; [exact Hcw | lia].
  - replace (size_v <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hsv).
    rewrite Z.mod_0_l by lia.
    intros w0 Hmod Hle Hlt. unfold abs_rem in Hmod; simpl in *.
    rewrite Z.mod_0_l in Hmod by lia.
    apply Hper; assumption.
Qed.

Theorem om_create_single_word_sound : forall le size v M,
  wf_vou v -> 0 < size ->
  gamma_v le size v (mem_read_slice M 0) ->
  gamma_offsetmap le (om_create size v size) M.
Proof.
  intros le size v M Hwv Hsz Hgv.
  apply om_create_sound; try assumption.
  intros w0 Hmod Hle Hlt.
  pose proof (Z.div_mod w0 size (ltac:(lia))) as Hdm.
  rewrite Hmod, Z.add_0_r in Hdm.
  set (q := w0 / size) in *.
  assert (Hq0 : q = 0) by (destruct (Z_le_gt_dec 1 q); [nia | destruct (Z_le_gt_dec q (-1)); nia]).
  assert (Hw0 : w0 = 0) by nia.
  clear Hdm Hq0 q. subst w0. exists (mem_read_slice M 0). split; [exact Hgv |].
  intros p Hpr. unfold mem_read_slice. f_equal. lia.
Qed.

Theorem om_create_isotropic_wf : forall size v,
  wf_vou v -> wf_offsetmap (om_create_isotropic size v).
Proof.
  intros size v Hwv. unfold om_create_isotropic.
  destruct (size <=? 0) eqn:Hsz; [exact I |].
  apply Z.leb_gt in Hsz.
  unfold wf_offsetmap; simpl.
  split; [| split; [reflexivity | split; [exact I | exact I]]].
  unfold wf_slice; simpl.
  split; [lia | split; [lia | split; [lia | split]]].
  - destruct (vou_is_isotropic v); [exact Hwv | apply vou_topify_wf; exact Hwv].
  - intros _; split; reflexivity.
Qed.

Theorem om_create_isotropic_sound : forall le size v M,
  wf_vou v -> 0 < size ->
  (forall p, 0 <= p < size -> gamma_bit v (M p)) ->
  gamma_offsetmap le (om_create_isotropic size v) M.
Proof.
  intros le size v M Hwv Hsz Hbits.
  unfold om_create_isotropic.
  replace (size <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hsz).
  constructor; [| constructor].
  destruct (vou_is_isotropic v) eqn:Hiso.
  - apply gamma_slice_isotropic_iff; [unfold wf_slice; simpl; split; [lia | split; [lia | split; [lia | split; [exact Hwv | intros _; split; reflexivity]]]] | exact Hiso |].
    simpl. intros p Hp. apply Hbits; lia.
  - apply gamma_slice_isotropic_iff.
    + unfold wf_slice; simpl.
      split; [lia | split; [lia | split; [lia | split; [apply vou_topify_wf; exact Hwv | intros _; split; reflexivity]]]].
    + simpl. apply vou_topify_isotropic.
    + simpl. intros p Hp.
      specialize (Hbits p (ltac:(lia))).
      destruct v as [f [| | lo hi r m |]]; simpl in *; exact Hbits.
Qed.

Theorem om_bounds_spec : forall m,
  wf_offsetmap m ->
  match om_bounds m with
  | None => m = [] /\ om_size m = 0
  | Some (lo, hi) => m <> [] /\ lo = 0 /\ hi = om_size m - 1 /\ lo <= hi
  end.
Proof.
  intros [| s tl] Hwf; simpl.
  - split; [reflexivity | unfold om_size; simpl; lia].
  - destruct Hwf as (Hwfs & Hlo & _ & Hrest).
    unfold om_size.
    destruct tl as [| s2 tl'].
    + simpl. destruct Hwfs as (Hlh & _). repeat split; try discriminate; lia.
    + pose proof (wf_slices_from_nonneg_hi (sl_hi s + 1) (s2 :: tl') Hrest (ltac:(discriminate))).
      destruct Hwfs as (Hlh & _).
      change (om_last_hi (s :: s2 :: tl')) with (om_last_hi (s2 :: tl')).
      repeat split; try discriminate; lia.
Qed.

Theorem om_is_single_interval_spec : forall m,
  om_is_single_interval m = true <-> exists s, m = [s].
Proof.
  intros [| s [| s2 tl]]; simpl; split; intro H; try discriminate.
  - destruct H as [? ?]; discriminate.
  - exists s; reflexivity.
  - reflexivity.
  - destruct H as [? ?]; discriminate.
Qed.

Theorem om_single_interval_value_spec : forall m v,
  om_single_interval_value m = Some v ->
  exists s, m = [s] /\ sl_val s = v.
Proof.
  intros [| s [| s2 tl]] v H; simpl in H; try discriminate.
  inversion H; subst. exists s; auto.
Qed.

Theorem om_is_same_value_spec : forall m v,
  om_is_same_value m v = true <-> Forall (fun s => sl_val s = v) m.
Proof.
  intros m v. unfold om_is_same_value.
  rewrite forallb_forall, Forall_forall.
  split; intros H s Hin; specialize (H s Hin); apply vou_eqb_iff; exact H.
Qed.

Theorem om_cardinal_zero_or_one_spec : forall le m M1 M2,
  wf_offsetmap m ->
  om_cardinal_zero_or_one m = true ->
  gamma_offsetmap le m M1 ->
  gamma_offsetmap le m M2 ->
  forall p, 0 <= p < om_size m -> M1 p = M2 p.
Proof.
  intros le m M1 M2 Hwf Hcard Hg1 Hg2 p Hp.
  destruct (gamma_offsetmap_find_bit le m M1 p Hwf Hp Hg1) as (s & Hin & Hwfs & Hpr & Hgs1).
  unfold gamma_offsetmap in Hg2. rewrite Forall_forall in Hg2.
  pose proof (Hg2 s Hin) as Hgs2.
  unfold om_cardinal_zero_or_one in Hcard. rewrite forallb_forall in Hcard.
  pose proof (Hcard s Hin) as Hcs.
  destruct Hwfs as (Hlh & Hm & Hr & Hwv & _).
  set (w0 := round_down_mod p (abs_rem s) (sl_modu s)).
  assert (Har : 0 <= abs_rem s < sl_modu s) by (apply abs_rem_bounds; exact Hm).
  assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hm).
  assert (Hw0_gt : p - sl_modu s < w0) by (apply round_down_mod_gt; exact Hm).
  assert (Hw0_mod : w0 mod sl_modu s = abs_rem s) by (apply round_down_mod_mod; assumption).
  destruct (Hgs1 w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw1 [Hcw1 Heq1]].
  destruct (Hgs2 w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw2 [Hcw2 Heq2]].
  rewrite Heq1, Heq2 by lia.
  apply (vou_cardinal_zero_or_one_spec (sl_val s) le (sl_modu s) cw1 cw2 Hwv Hm Hcs Hcw1 Hcw2).
  lia.
Qed.
