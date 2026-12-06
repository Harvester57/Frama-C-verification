(** * SubdivSplit: Abstract Value Splitting and Disjunct Generation

    Formalizes abstract value splitting for Frama-C 34.0~beta Eva's
    subdivided evaluation and reduction by enumeration, composed on
    [IvalVerified], [FvalVerified], and [CvalueVerified]:
    - [split_itv]: congruence-preserving splitting of integer intervals;
    - [split_int_set]: midpoint splitting of finite sorted integer sets;
    - [split_fval]: IEEE-754 float interval splitting handling [NaN],
      [-inf], [+inf], [-0.0] / [+0.0] separation, and finite midpoints;
    - [split_ival]: unified [CvalTypes.ival] splitting;
    - [split_cval]: [CvalTypes.cval] splitting across multi-base pointers
      and scalar values;
    - [split_env_list]: multi-variable Cartesian disjunct generation
      (non-dependent counterpart of Frama-C's GADT [Hypotheses.split]);
    - [enumerate_cval]: finite/bounded enumeration for [reduce_by_enumeration].

    Every theorem in this file is purely discrete ([Closed under the global
    context]) and every definition is non-dependent for clean OCaml extraction. *)

From Stdlib Require Import ZArith List Bool Lia.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From CvalueVerified Require Import CvalTypes CvalSpec CvalLattice.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: List and Sorted-List Splitting Helpers                         *)
(** ========================================================================= *)

Lemma sorted_strict_app_l : forall l1 l2,
  sorted_strict (l1 ++ l2) -> sorted_strict l1.
Proof.
  induction l1 as [| x xs IH]; intros l2 H; simpl in *; [exact I |].
  destruct xs as [| y ys]; simpl in *; [exact I |].
  destruct H as [Hxy Hrest]. split; [exact Hxy | apply (IH l2 Hrest)].
Qed.

Lemma sorted_strict_app_r : forall l1 l2,
  sorted_strict (l1 ++ l2) -> sorted_strict l2.
Proof.
  induction l1 as [| x xs IH]; intros l2 H; simpl in *; [exact H |].
  apply IH. eapply sorted_strict_tail. exact H.
Qed.

Lemma firstn_skipn_in : forall {A : Type} (n : nat) (l : list A) (x : A),
  In x l <-> In x (firstn n l) \/ In x (skipn n l).
Proof.
  intros A n l x. rewrite <- in_app_iff, firstn_skipn. tauto.
Qed.

Lemma firstn_Forall : forall {A : Type} (P : A -> Prop) (n : nat) (l : list A),
  Forall P l -> Forall P (firstn n l).
Proof.
  intros A P n l H. rewrite Forall_forall in *. intros x Hx.
  apply H. apply (proj2 (firstn_skipn_in n l x)). left. exact Hx.
Qed.

Lemma skipn_Forall : forall {A : Type} (P : A -> Prop) (n : nat) (l : list A),
  Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n l H. rewrite Forall_forall in *. intros x Hx.
  apply H. apply (proj2 (firstn_skipn_in n l x)). right. exact Hx.
Qed.

Lemma length_skipn_eq : forall {A : Type} (n : nat) (l : list A),
  length (skipn n l) = (length l - n)%nat.
Proof.
  intros A n l. revert n. induction l as [| x xs IH]; intros [| n]; simpl; try lia.
  apply IH.
Qed.

Lemma firstn_map : forall {A B : Type} (f : A -> B) (n : nat) (l : list A),
  firstn n (map f l) = map f (firstn n l).
Proof.
  intros A B f n l. revert n. induction l as [| x xs IH]; intros [| n]; simpl; try reflexivity.
  f_equal. apply IH.
Qed.

Lemma skipn_map : forall {A B : Type} (f : A -> B) (n : nat) (l : list A),
  skipn n (map f l) = map f (skipn n l).
Proof.
  intros A B f n l. revert n. induction l as [| x xs IH]; intros [| n]; simpl; try reflexivity.
  apply IH.
Qed.

(** ========================================================================= *)
(** Section 2: Splitting Integer Sets ([int_set])                             *)
(** ========================================================================= *)

Definition split_int_set (s : int_set) : option (int_set * int_set) :=
  if (length s <=? 1)%nat then None
  else Some (firstn (Nat.div (length s) 2) s, skipn (Nat.div (length s) 2) s).

Theorem split_int_set_wf : forall sc s s1 s2,
  wf_int_set sc s ->
  split_int_set s = Some (s1, s2) ->
  wf_int_set sc s1 /\ wf_int_set sc s2 /\ s1 <> [] /\ s2 <> [].
Proof.
  intros sc s s1 s2 [Hsort Hlen] H.
  unfold split_int_set in H.
  destruct (Nat.leb_spec (length s) 1) as [Hle | Hgt]; [discriminate H |].
  injection H as <- <-.
  assert (Hk_pos : (1 <= Nat.div (length s) 2)%nat) by (apply Nat.div_le_lower_bound; lia).
  assert (Hk_lt : (Nat.div (length s) 2 < length s)%nat) by (apply Nat.div_lt; lia).
  rewrite <- (firstn_skipn (Nat.div (length s) 2) s) in Hsort.
  unfold wf_int_set.
  repeat split.
  - eapply sorted_strict_app_l; eauto.
  - rewrite length_firstn. lia.
  - eapply sorted_strict_app_r; eauto.
  - rewrite length_skipn_eq. lia.
  - intro E. apply (f_equal (@length Z)) in E. rewrite length_firstn in E. cbn [length] in E. unfold Nat.div in Hk_pos, Hk_lt. lia.
  - intro E. apply (f_equal (@length Z)) in E. rewrite length_skipn_eq in E. cbn [length] in E. unfold Nat.div in Hk_pos, Hk_lt. lia.
Qed.

Theorem split_int_set_cover : forall s s1 s2 z,
  split_int_set s = Some (s1, s2) ->
  (gamma_int_set s z <-> gamma_int_set s1 z \/ gamma_int_set s2 z).
Proof.
  intros s s1 s2 z H. unfold split_int_set in H.
  destruct (Nat.leb_spec (length s) 1); [discriminate H |].
  injection H as <- <-.
  unfold gamma_int_set. apply firstn_skipn_in.
Qed.

Theorem split_int_set_strict_decrease : forall s s1 s2,
  split_int_set s = Some (s1, s2) ->
  (length s1 < length s)%nat /\ (length s2 < length s)%nat.
Proof.
  intros s s1 s2 H. unfold split_int_set in H.
  destruct (Nat.leb_spec (length s) 1) as [Hle | Hgt]; [discriminate H |].
  injection H as <- <-.
  assert (Hk_pos : (1 <= Nat.div (length s) 2)%nat) by (apply Nat.div_le_lower_bound; lia).
  assert (Hk_lt : (Nat.div (length s) 2 < length s)%nat) by (apply Nat.div_lt; lia).
  rewrite length_firstn, length_skipn_eq. unfold Nat.div in Hk_pos, Hk_lt. lia.
Qed.

(** ========================================================================= *)
(** Section 3: Splitting Congruence Integer Intervals ([IvalSpec.itv])        *)
(** ========================================================================= *)

Definition split_itv (t : IvalSpec.itv) : option (IvalSpec.itv * IvalSpec.itv) :=
  let r := t.(IvalSpec.rem) in
  let m := t.(IvalSpec.modu) in
  match t.(IvalSpec.min), t.(IvalSpec.max) with
  | Some a, Some b =>
      if a <? b then
        let mid := Z.div (a + b) 2 in
        let hi1 := round_down_to_r mid r m in
        Some (mk_itv (Some a) (Some hi1) r m,
              mk_itv (Some (hi1 + m)) (Some b) r m)
      else None
  | Some a, None =>
      Some (mk_itv (Some a) (Some a) r m,
            mk_itv (Some (a + m)) None r m)
  | None, Some b =>
      Some (mk_itv None (Some (b - m)) r m,
            mk_itv (Some b) (Some b) r m)
  | None, None =>
      Some (mk_itv None (Some (r - m)) r m,
            mk_itv (Some r) None r m)
  end.

Lemma mod_add_step : forall x m,
  0 < m -> (x + m) mod m = x mod m.
Proof.
  intros x m Hm. rewrite Z.add_mod by lia.
  rewrite Z_mod_same_full, Z.add_0_r, Z.mod_mod by lia. reflexivity.
Qed.

Lemma mod_sub_step : forall x m,
  0 < m -> (x - m) mod m = x mod m.
Proof.
  intros x m Hm. replace (x - m) with (x + (-1) * m) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma same_mod_lt_step : forall x y m,
  0 < m -> x mod m = y mod m -> x < y -> x + m <= y.
Proof.
  intros x y m Hm Hmod Hlt.
  pose proof (Z.div_mod x m ltac:(lia)) as Hx.
  pose proof (Z.div_mod y m ltac:(lia)) as Hy.
  assert (Hq : x / m < y / m) by nia.
  nia.
Qed.

Theorem split_itv_wf : forall t t1 t2,
  IvalSpec.wf t ->
  split_itv t = Some (t1, t2) ->
  IvalSpec.wf t1 /\ IvalSpec.wf t2.
Proof.
  intros [mn mx r m] t1 t2 [Hm [Hr [Hmn [Hmx Hord]]]] H.
  unfold split_itv in H. cbn [IvalSpec.min IvalSpec.max IvalSpec.rem IvalSpec.modu] in *.
  destruct mn as [a|], mx as [b|].
  - destruct (Z.ltb_spec a b) as [Hab | Hge]; [| discriminate H].
    injection H as <- <-.
    set (mid := (a + b) / 2).
    set (hi1 := round_down_to_r mid r m).
    assert (Ha_mid : a <= mid).
    { unfold mid. pose proof (Z.div_mod (a + b) 2 ltac:(lia)).
      pose proof (Z.mod_pos_bound (a + b) 2 ltac:(lia)). lia. }
    assert (Hmid_b : mid < b).
    { unfold mid. pose proof (Z.div_mod (a + b) 2 ltac:(lia)).
      pose proof (Z.mod_pos_bound (a + b) 2 ltac:(lia)). lia. }
    pose proof (round_down_to_r_bounds mid r m Hm) as [Hhi1_lo Hhi1_hi].
    pose proof (round_down_to_r_mod mid r m Hm Hr) as Hhi1_mod.
    pose proof (round_down_to_r_greatest mid r m a Hm Hr Ha_mid Hmn) as Ha_hi1.
    fold hi1 in Hhi1_lo, Hhi1_hi, Hhi1_mod, Ha_hi1.
    assert (Hhi1_b : hi1 + m <= b).
    { apply same_mod_lt_step; [exact Hm | congruence | lia]. }
    split; repeat split; simpl; try assumption; try lia.
    rewrite mod_add_step by exact Hm. exact Hhi1_mod.
  - injection H as <- <-.
    split; repeat split; simpl; try assumption; try lia.
    rewrite mod_add_step by exact Hm. exact Hmn.
  - injection H as <- <-.
    split; repeat split; simpl; try assumption; try lia.
    rewrite mod_sub_step by exact Hm. exact Hmx.
  - injection H as <- <-.
    assert (Hrmod : r mod m = r) by (apply Z.mod_small; exact Hr).
    split; repeat split; simpl; try assumption; try lia.
    rewrite mod_sub_step by exact Hm. exact Hrmod.
Qed.

Theorem split_itv_cover : forall t t1 t2 x,
  IvalSpec.wf t ->
  split_itv t = Some (t1, t2) ->
  (IvalSpec.gamma t x <-> IvalSpec.gamma t1 x \/ IvalSpec.gamma t2 x).
Proof.
  intros [mn mx r m] t1 t2 x [Hm [Hr [Hmn [Hmx Hord]]]] H.
  unfold split_itv in H. cbn [IvalSpec.min IvalSpec.max IvalSpec.rem IvalSpec.modu] in *.
  destruct mn as [a|], mx as [b|].
  - destruct (Z.ltb_spec a b) as [Hab | Hge]; [| discriminate H].
    injection H as <- <-.
    set (mid := (a + b) / 2).
    set (hi1 := round_down_to_r mid r m).
    assert (Ha_mid : a <= mid) by (unfold mid; pose proof (Z.div_mod (a + b) 2 ltac:(lia)); pose proof (Z.mod_pos_bound (a + b) 2 ltac:(lia)); lia).
    assert (Hmid_b : mid < b) by (unfold mid; pose proof (Z.div_mod (a + b) 2 ltac:(lia)); pose proof (Z.mod_pos_bound (a + b) 2 ltac:(lia)); lia).
    pose proof (round_down_to_r_bounds mid r m Hm) as [_ Hhi1_hi].
    pose proof (round_down_to_r_mod mid r m Hm Hr) as Hhi1_mod.
    pose proof (round_down_to_r_greatest mid r m a Hm Hr Ha_mid Hmn) as Ha_hi1.
    fold hi1 in Hhi1_hi, Hhi1_mod, Ha_hi1.
    unfold IvalSpec.gamma, bound_le, bound_ge; simpl.
    split.
    + intros [Hax [Hxb Hxmod]].
      destruct (Z_le_gt_dec x hi1) as [Hle | Hgt].
      * left. repeat split; assumption.
      * right. repeat split; try assumption.
        apply same_mod_lt_step; [exact Hm | congruence | lia].
    + intros [[Hax [Hxhi Hxmod]] | [Hhix [Hxb Hxmod]]]; repeat split; try assumption; lia.
  - injection H as <- <-.
    unfold IvalSpec.gamma, bound_le, bound_ge; simpl.
    split.
    + intros [Hax [_ Hxmod]].
      destruct (Z.eq_dec x a) as [-> | Hneq].
      * left. repeat split; lia || assumption.
      * right. repeat split; try exact I; try assumption.
        apply same_mod_lt_step; [exact Hm | congruence | lia].
    + intros [[Hax [Hxa Hxmod]] | [Hax [_ Hxmod]]]; repeat split; try exact I; try assumption; lia.
  - injection H as <- <-.
    unfold IvalSpec.gamma, bound_le, bound_ge; simpl.
    split.
    + intros [_ [Hxb Hxmod]].
      destruct (Z.eq_dec x b) as [-> | Hneq].
      * right. repeat split; lia || assumption.
      * left. repeat split; try exact I; try assumption.
        pose proof (same_mod_lt_step x b m Hm (eq_trans Hxmod (eq_sym Hmx)) ltac:(lia)). lia.
    + intros [[_ [Hxb Hxmod]] | [Hbx [Hxb Hxmod]]]; repeat split; try exact I; try assumption; lia.
  - injection H as <- <-.
    unfold IvalSpec.gamma, bound_le, bound_ge; simpl.
    assert (Hrmod : r mod m = r) by (apply Z.mod_small; exact Hr).
    split.
    + intros [_ [_ Hxmod]].
      destruct (Z_le_gt_dec r x) as [Hle | Hgt].
      * right. repeat split; try exact I; assumption.
      * left. repeat split; try exact I; try assumption.
        pose proof (same_mod_lt_step x r m Hm (eq_trans Hxmod (eq_sym Hrmod)) ltac:(lia)). lia.
    + intros [[_ [_ Hxmod]] | [_ [_ Hxmod]]]; repeat split; try exact I; assumption.
Qed.

Theorem split_itv_bounded_decrease : forall t a b t1 t2,
  IvalSpec.wf t ->
  t.(IvalSpec.min) = Some a ->
  t.(IvalSpec.max) = Some b ->
  split_itv t = Some (t1, t2) ->
  exists a1 b1 a2 b2,
    t1.(IvalSpec.min) = Some a1 /\ t1.(IvalSpec.max) = Some b1 /\
    t2.(IvalSpec.min) = Some a2 /\ t2.(IvalSpec.max) = Some b2 /\
    b1 - a1 < b - a /\ b2 - a2 < b - a.
Proof.
  intros [mn mx r m] a b t1 t2 [Hm [Hr [Hmn [Hmx Hord]]]] Ea Eb H.
  simpl in Ea, Eb. subst mn mx.
  unfold split_itv in H. simpl in H.
  destruct (Z.ltb_spec a b) as [Hab | Hge]; [| discriminate H].
  injection H as <- <-.
  set (mid := (a + b) / 2).
  set (hi1 := round_down_to_r mid r m).
  assert (Ha_mid : a <= mid) by (unfold mid; pose proof (Z.div_mod (a + b) 2 ltac:(lia)); pose proof (Z.mod_pos_bound (a + b) 2 ltac:(lia)); lia).
  assert (Hmid_b : mid < b) by (unfold mid; pose proof (Z.div_mod (a + b) 2 ltac:(lia)); pose proof (Z.mod_pos_bound (a + b) 2 ltac:(lia)); lia).
  pose proof (round_down_to_r_bounds mid r m Hm) as [_ Hhi1_hi].
  pose proof (round_down_to_r_greatest mid r m a Hm Hr Ha_mid Hmn) as Ha_hi1.
  fold hi1 in Hhi1_hi, Ha_hi1.
  exists a, hi1, (hi1 + m), b.
  simpl in *. repeat split; try reflexivity; lia.
Qed.

(** ========================================================================= *)
(** Section 4: Splitting IEEE-754 Float Intervals ([FvalSpec.fval])           *)
(** ========================================================================= *)

(** Exact midpoint helper using only audited [Float_shim] primitives
    (never matches on [binary_float], so extraction has zero stubs). *)
Definition flt_midpoint (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (lo hi : flt prec emax) : flt prec emax :=
  let half := flt_div prec emax Hprec Hmax mode_NE
                (flt_of_Z prec emax Hprec Hmax mode_NE 1)
                (flt_of_Z prec emax Hprec Hmax mode_NE 2) in
  flt_add prec emax Hprec Hmax mode_NE
    (flt_mul prec emax Hprec Hmax mode_NE lo half)
    (flt_mul prec emax Hprec Hmax mode_NE hi half).

(** Splitting an IEEE-754 float interval:
    1. [FNaN]: singleton NaN, cannot split.
    2. [FItv lo hi true]: peel off [FNaN] from [FItv lo hi false].
    3. [FItv lo hi false] with [lo = hi]: singleton, cannot split.
    4. [lo = -inf]: peel off [-inf] from [[flt_next (-inf), hi]].
    5. [hi = +inf]: peel off [+inf] from [[lo, flt_prev (+inf)]].
    6. [lo <= -0.0] and [+0.0 <= hi]: split cleanly at [-0.0] / [+0.0].
    7. Finite same-sign [lo < hi]: split at [flt_midpoint lo hi] if strictly
       inside [[lo, hi)], else peel off [lo] via [flt_next lo]. *)
Definition split_fval (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v : FvalSpec.fval prec emax)
  : option (FvalSpec.fval prec emax * FvalSpec.fval prec emax) :=
  match v with
  | FNaN => None
  | FItv lo hi true =>
      Some (FNaN, FItv lo hi false)
  | FItv lo hi false =>
      if negb (flt_ltb prec emax lo hi) then None
      else if flt_eqb prec emax lo (flt_neg_inf prec emax) then
        Some (FItv lo lo false,
              FItv (flt_next prec emax Hprec Hmax lo) hi false)
      else if flt_eqb prec emax hi (flt_pos_inf prec emax) then
        Some (FItv lo (flt_prev prec emax Hprec Hmax hi) false,
              FItv hi hi false)
      else if flt_leb prec emax lo (flt_neg_zero prec emax) &&
              flt_leb prec emax (flt_pos_zero prec emax) hi then
        Some (FItv lo (flt_neg_zero prec emax) false,
              FItv (flt_pos_zero prec emax) hi false)
      else
        let m := flt_midpoint prec emax Hprec Hmax lo hi in
        if negb (flt_is_nan prec emax m) &&
           flt_leb prec emax lo m && flt_ltb prec emax m hi then
          Some (FItv lo m false,
                FItv (flt_next prec emax Hprec Hmax m) hi false)
        else
          Some (FItv lo lo false,
                FItv (flt_next prec emax Hprec Hmax lo) hi false)
  end.

Lemma flt_leb_true_le : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  flt_leb prec emax x y = true -> flt_le x y.
Proof.
  intros prec emax x y Hprec Hmax Hx Hy H.
  apply (proj1 (flt_leb_le prec emax x y Hprec Hmax Hx Hy) H).
Qed.

Lemma flt_ltb_true_lt : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  flt_ltb prec emax x y = true -> flt_lt x y.
Proof.
  intros prec emax x y Hprec Hmax Hx Hy H.
  apply (proj1 (flt_ltb_lt prec emax x y Hprec Hmax Hx Hy) H).
Qed.

Lemma flt_partition_at : forall prec emax Hprec Hmax (lo m hi x : flt prec emax),
  flt_le lo m -> flt_lt m hi ->
  flt_is_nan prec emax x = false ->
  flt_le lo x -> flt_le x hi ->
  (flt_le lo x /\ flt_le x m) \/
  (flt_le (flt_next prec emax Hprec Hmax m) x /\ flt_le x hi).
Proof.
  intros prec emax Hprec Hmax lo m hi x Hlom Hmhi Hx Hlox Hxhi.
  destruct (flt_le_total prec emax x m Hprec Hmax Hx (proj1 (proj2 Hlom))) as [Hxm | Hmx].
  - left. split; assumption.
  - destruct (flt_le_rank_iff prec emax m x Hprec Hmax) as [Hmr _].
    destruct (Hmr Hmx) as [Hm_nn [Hx_nn Hrk]].
    destruct (Z.eq_dec (flt_rank prec emax m) (flt_rank prec emax x)) as [Heq | Hneq].
    + left. split; [exact Hlox |].
      apply flt_le_rank_iff; try assumption. repeat split; try assumption; lia.
    + right. split; [| exact Hxhi].
      apply flt_next_adjacent; try assumption.
      apply flt_lt_rank_iff; try assumption. repeat split; try assumption; lia.
Qed.

Lemma flt_partition_prev : forall prec emax Hprec Hmax (lo hi x : flt prec emax),
  flt_lt lo hi ->
  flt_is_nan prec emax x = false ->
  flt_le lo x -> flt_le x hi ->
  (flt_le lo x /\ flt_le x (flt_prev prec emax Hprec Hmax hi)) \/
  (flt_le hi x /\ flt_le x hi).
Proof.
  intros prec emax Hprec Hmax lo hi x Hlohi Hx Hlox Hxhi.
  apply flt_lt_rank_iff in Hlohi; try assumption.
  destruct Hlohi as [Hlo_nn [Hhi_nn Hrk_lohi]].
  apply flt_le_rank_iff in Hxhi; try assumption.
  destruct Hxhi as [_ [_ Hrk_xhi]].
  pose proof (flt_prev_rank prec emax Hprec Hmax hi Hhi_nn) as [Hp_nn Hp_rk].
  destruct (Z.eq_dec (flt_rank prec emax x) (flt_rank prec emax hi)) as [Heq | Hneq].
  - right. split; apply flt_le_rank_iff; try assumption; repeat split; try assumption; lia.
  - left. split; [exact Hlox |].
    apply flt_le_rank_iff; try assumption. repeat split; try assumption.
    pose proof (flt_rank_bounds prec emax lo Hprec Hmax Hlo_nn).
    pose proof (flt_rank_bounds prec emax hi Hprec Hmax Hhi_nn).
    lia.
Qed.

Theorem split_fval_wf : forall prec emax Hprec Hmax (v v1 v2 : FvalSpec.fval prec emax),
  FvalSpec.wf v ->
  split_fval prec emax Hprec Hmax v = Some (v1, v2) ->
  FvalSpec.wf v1 /\ FvalSpec.wf v2.
Proof.
  intros prec emax Hprec Hmax v v1 v2 Hwf H.
  destruct v as [| lo hi [|]]; unfold split_fval in H; [discriminate H | |].
  - injection H as <- <-. split; [exact I | exact Hwf].
  - destruct (flt_ltb prec emax lo hi) eqn:Elt; simpl in H; [| discriminate H].
    apply flt_ltb_true_lt in Elt; try assumption; [| exact (proj1 Hwf) | exact (proj1 (proj2 Hwf))].
    destruct (flt_eqb prec emax lo (flt_neg_inf prec emax)) eqn:Eni.
    + injection H as <- <-. simpl. split.
      * apply flt_le_refl; try assumption. exact (proj1 Hwf).
      * apply flt_next_adjacent; assumption.
    + destruct (flt_eqb prec emax hi (flt_pos_inf prec emax)) eqn:Epi.
      * injection H as <- <-. simpl. split.
        -- apply flt_lt_rank_iff in Elt; try assumption.
           destruct Elt as [Hlo [Hhi Hrk]].
           pose proof (flt_prev_rank prec emax Hprec Hmax hi Hhi) as [Hp_nn Hp_rk].
           pose proof (flt_rank_bounds prec emax lo Hprec Hmax Hlo).
           apply flt_le_rank_iff; try assumption. repeat split; try assumption; lia.
        -- apply flt_le_refl; try assumption. exact (proj1 (proj2 Hwf)).
      * destruct (flt_leb prec emax lo (flt_neg_zero prec emax) &&
                  flt_leb prec emax (flt_pos_zero prec emax) hi) eqn:Ez.
        -- apply andb_true_iff in Ez. destruct Ez as [Ez1 Ez2].
           injection H as <- <-. simpl. split; apply flt_leb_true_le; try assumption; try reflexivity;
             [exact (proj1 Hwf) | exact (proj1 (proj2 Hwf))].
        -- set (m := flt_midpoint prec emax Hprec Hmax lo hi) in *.
           destruct (negb (flt_is_nan prec emax m) && flt_leb prec emax lo m && flt_ltb prec emax m hi) eqn:Em.
           ++ rewrite !andb_true_iff in Em. destruct Em as [[Hmn Em1] Em2].
              apply negb_true_iff in Hmn.
              injection H as <- <-. simpl. split.
              ** apply flt_leb_true_le; try assumption; exact (proj1 Hwf).
              ** apply flt_next_adjacent; try assumption. apply flt_ltb_true_lt; try assumption; exact (proj1 (proj2 Hwf)).
           ++ injection H as <- <-. simpl. split.
              ** apply flt_le_refl; try assumption. exact (proj1 Hwf).
              ** apply flt_next_adjacent; assumption.
Qed.

Theorem split_fval_cover : forall prec emax Hprec Hmax (v v1 v2 : FvalSpec.fval prec emax) x,
  FvalSpec.wf v ->
  split_fval prec emax Hprec Hmax v = Some (v1, v2) ->
  (FvalSpec.gamma v x <-> FvalSpec.gamma v1 x \/ FvalSpec.gamma v2 x).
Proof.
  intros prec emax Hprec Hmax v v1 v2 x Hwf H.
  destruct v as [| lo hi [|]]; unfold split_fval in H; [discriminate H | |].
  - injection H as <- <-. unfold FvalSpec.gamma.
    destruct (flt_is_nan prec emax x) eqn:Hx; intuition discriminate.
  - destruct (flt_ltb prec emax lo hi) eqn:Elt; simpl in H; [| discriminate H].
    apply flt_ltb_true_lt in Elt; try assumption; [| exact (proj1 Hwf) | exact (proj1 (proj2 Hwf))].
    destruct (flt_eqb prec emax lo (flt_neg_inf prec emax)) eqn:Eni.
    + injection H as <- <-. unfold FvalSpec.gamma.
      destruct (flt_is_nan prec emax x) eqn:Hx; [intuition discriminate |].
      split.
      * intros [Hlox Hxhi].
        eapply flt_partition_at with (m := lo); try assumption.
        apply flt_le_refl; try assumption; exact (proj1 Hwf).
      * intros [[H1 H2] | [H1 H2]]; split; try assumption.
        -- eapply flt_le_trans; [exact Hprec | exact Hmax | exact H2 | exact Hwf].
        -- pose proof (flt_lt_le_weak prec emax _ _ Hprec Hmax Elt).
           eapply flt_le_trans; [exact Hprec | exact Hmax | | exact H1].
           apply flt_lt_le_weak; try assumption.
           apply flt_next_gt; try assumption; [exact (proj1 Hwf) |].
           intro E. rewrite E in Elt.
           apply flt_lt_rank_iff in Elt; try assumption.
           pose proof (flt_rank_bounds prec emax hi Hprec Hmax (proj1 (proj2 Hwf))).
           cbn [flt_pos_inf flt_inf flt_rank] in Elt. lia.
    + destruct (flt_eqb prec emax hi (flt_pos_inf prec emax)) eqn:Epi.
      * injection H as <- <-. unfold FvalSpec.gamma.
        destruct (flt_is_nan prec emax x) eqn:Hx; [intuition discriminate |].
        split.
        -- intros [Hlox Hxhi].
           eapply flt_partition_prev; eassumption.
        -- intros [[H1 H2] | [H1 H2]]; split; try assumption.
           ++ apply flt_le_rank_iff in H2; try assumption.
              apply flt_lt_rank_iff in Elt; try assumption.
              pose proof (flt_rank_bounds prec emax lo Hprec Hmax (proj1 Hwf)).
              pose proof (flt_prev_rank prec emax Hprec Hmax hi (proj1 (proj2 Hwf))) as [Hp_nn Hp_rk].
              apply flt_le_rank_iff; try assumption.
              repeat split; try assumption; [exact (proj1 (proj2 Hwf)) | lia].
           ++ eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hwf | exact H1].
      * destruct (flt_leb prec emax lo (flt_neg_zero prec emax) &&
                  flt_leb prec emax (flt_pos_zero prec emax) hi) eqn:Ez.
        -- apply andb_true_iff in Ez. destruct Ez as [Ez1 Ez2].
           apply flt_leb_true_le in Ez1; try assumption; try reflexivity; [| exact (proj1 Hwf)].
           apply flt_leb_true_le in Ez2; try assumption; try reflexivity; [| exact (proj1 (proj2 Hwf))].
           injection H as <- <-. unfold FvalSpec.gamma.
           destruct (flt_is_nan prec emax x) eqn:Hx; [intuition discriminate |].
           split.
           ++ intros [Hlox Hxhi].
              rewrite <- (flt_next_neg_zero prec emax Hprec Hmax).
              eapply flt_partition_at with (m := flt_neg_zero prec emax); try assumption.
              apply flt_lt_rank_iff; try assumption.
              apply flt_le_rank_iff in Ez2; try assumption.
              repeat split; try reflexivity; [exact (proj1 (proj2 Hwf)) |].
              cbn [flt_neg_zero flt_pos_zero flt_zero flt_rank] in *. lia.
           ++ intros [[H1 H2] | [H1 H2]]; split; try assumption.
              ** eapply flt_le_trans; [exact Hprec | exact Hmax | exact H2 |].
                 eapply flt_le_trans; [exact Hprec | exact Hmax | | exact Ez2].
                 apply flt_lt_le_weak; try assumption.
                 apply flt_neg_zero_lt_pos_zero; assumption.
              ** eapply flt_le_trans; [exact Hprec | exact Hmax | exact Ez1 |].
                 eapply flt_le_trans; [exact Hprec | exact Hmax | | exact H1].
                 apply flt_lt_le_weak; try assumption.
                 apply flt_neg_zero_lt_pos_zero; assumption.
        -- set (m := flt_midpoint prec emax Hprec Hmax lo hi) in *.
           destruct (negb (flt_is_nan prec emax m) && flt_leb prec emax lo m && flt_ltb prec emax m hi) eqn:Em.
           ++ rewrite !andb_true_iff in Em. destruct Em as [[Hmn Em1] Em2].
              apply negb_true_iff in Hmn.
              apply flt_leb_true_le in Em1; [| exact Hprec | exact Hmax | exact (proj1 Hwf) | exact Hmn].
              apply flt_ltb_true_lt in Em2; [| exact Hprec | exact Hmax | exact Hmn | exact (proj1 (proj2 Hwf))].
              injection H as <- <-. unfold FvalSpec.gamma.
              destruct (flt_is_nan prec emax x) eqn:Hx; [intuition discriminate |].
              split.
              ** intros [Hlox Hxhi]. eapply flt_partition_at; eassumption.
              ** intros [[H1 H2] | [H1 H2]]; split; try assumption.
                 --- eapply flt_le_trans; [exact Hprec | exact Hmax | exact H2 |].
                     apply flt_lt_le_weak; assumption.
                 --- eapply flt_le_trans; [exact Hprec | exact Hmax | exact Em1 |].
                     eapply flt_le_trans; [exact Hprec | exact Hmax | | exact H1].
                     apply flt_lt_le_weak; try assumption.
                     apply flt_next_gt; try assumption.
                     intro E. rewrite E in Em2.
                     apply flt_lt_rank_iff in Em2; try assumption.
                     pose proof (flt_rank_bounds prec emax hi Hprec Hmax (proj1 (proj2 Hwf))).
                     cbn [flt_pos_inf flt_inf flt_rank] in Em2. lia.
           ++ injection H as <- <-. unfold FvalSpec.gamma.
              destruct (flt_is_nan prec emax x) eqn:Hx; [intuition discriminate |].
              split.
              ** intros [Hlox Hxhi].
                 eapply flt_partition_at with (m := lo); try assumption.
                 apply flt_le_refl; try assumption; exact (proj1 Hwf).
              ** intros [[H1 H2] | [H1 H2]]; split; try assumption.
                 --- eapply flt_le_trans; [exact Hprec | exact Hmax | exact H2 | exact Hwf].
                 --- eapply flt_le_trans; [exact Hprec | exact Hmax | | exact H1].
                     apply flt_lt_le_weak; try assumption.
                     apply flt_next_gt; try assumption; [exact (proj1 Hwf) |].
                     intro E. rewrite E in Elt.
                     apply flt_lt_rank_iff in Elt; try assumption.
                     pose proof (flt_rank_bounds prec emax hi Hprec Hmax (proj1 (proj2 Hwf))).
                     cbn [flt_pos_inf flt_inf flt_rank] in Elt. lia.
Qed.

(** Termination measure on [fval]: rank width + 1 if [has_nan = true], 0 for [FNaN]. *)
Definition fval_measure (prec emax : Z) (v : FvalSpec.fval prec emax) : Z :=
  match v with
  | FNaN => 0
  | FItv lo hi has_nan =>
      (flt_rank prec emax hi - flt_rank prec emax lo) + (if has_nan then 1 else 0)
  end.

Theorem split_fval_strict_decrease : forall prec emax Hprec Hmax (v v1 v2 : FvalSpec.fval prec emax),
  FvalSpec.wf v ->
  split_fval prec emax Hprec Hmax v = Some (v1, v2) ->
  0 <= fval_measure prec emax v1 < fval_measure prec emax v /\
  0 <= fval_measure prec emax v2 < fval_measure prec emax v.
Proof.
  intros prec emax Hprec Hmax v v1 v2 Hwf H.
  destruct v as [| lo hi [|]]; unfold split_fval in H; [discriminate H | |].
  - injection H as <- <-. simpl in Hwf.
    apply flt_le_rank_iff in Hwf; try assumption.
    unfold fval_measure. lia.
  - destruct (flt_ltb prec emax lo hi) eqn:Elt; simpl in H; [| discriminate H].
    apply flt_ltb_true_lt in Elt; try assumption; [| exact (proj1 Hwf) | exact (proj1 (proj2 Hwf))].
    apply flt_lt_rank_iff in Elt; try assumption.
    destruct Elt as [Hlo_nn [Hhi_nn Hrk]].
    pose proof (flt_rank_bounds prec emax lo Hprec Hmax Hlo_nn) as Hbl.
    pose proof (flt_rank_bounds prec emax hi Hprec Hmax Hhi_nn) as Hbh.
    destruct (flt_eqb prec emax lo (flt_neg_inf prec emax)) eqn:Eni.
    + injection H as <- <-. unfold fval_measure.
      pose proof (flt_next_rank prec emax Hprec Hmax lo Hlo_nn) as [_ Hnr].
      lia.
    + destruct (flt_eqb prec emax hi (flt_pos_inf prec emax)) eqn:Epi.
      * injection H as <- <-. unfold fval_measure.
        pose proof (flt_prev_rank prec emax Hprec Hmax hi Hhi_nn) as [_ Hpr].
        lia.
      * destruct (flt_leb prec emax lo (flt_neg_zero prec emax) &&
                  flt_leb prec emax (flt_pos_zero prec emax) hi) eqn:Ez.
        -- apply andb_true_iff in Ez. destruct Ez as [Ez1 Ez2].
           apply flt_leb_true_le in Ez1; try assumption; try reflexivity.
           apply flt_leb_true_le in Ez2; try assumption; try reflexivity.
           apply flt_le_rank_iff in Ez1; try assumption.
           apply flt_le_rank_iff in Ez2; try assumption.
           injection H as <- <-. unfold fval_measure.
           cbn [flt_neg_zero flt_pos_zero flt_zero flt_rank] in *. lia.
        -- set (m := flt_midpoint prec emax Hprec Hmax lo hi) in *.
           destruct (negb (flt_is_nan prec emax m) && flt_leb prec emax lo m && flt_ltb prec emax m hi) eqn:Em.
           ++ rewrite !andb_true_iff in Em. destruct Em as [[Hmn Em1] Em2].
              apply negb_true_iff in Hmn.
              apply flt_leb_true_le in Em1; try assumption.
              apply flt_ltb_true_lt in Em2; try assumption.
              apply flt_le_rank_iff in Em1; try assumption.
              apply flt_lt_rank_iff in Em2; try assumption.
              destruct Em1 as [_ [Hm_nn Hrk1]]. destruct Em2 as [_ [_ Hrk2]].
              pose proof (flt_next_rank prec emax Hprec Hmax m Hm_nn) as [_ Hnr].
              pose proof (flt_rank_bounds prec emax m Hprec Hmax Hm_nn).
              injection H as <- <-. unfold fval_measure. lia.
           ++ injection H as <- <-. unfold fval_measure.
              pose proof (flt_next_rank prec emax Hprec Hmax lo Hlo_nn) as [_ Hnr].
              lia.
Qed.

(** ========================================================================= *)
(** Section 5: Splitting Unified [CvalTypes.ival] and [CvalTypes.cval]        *)
(** ========================================================================= *)

Definition split_ival (v : CvalTypes.ival) : option (CvalTypes.ival * CvalTypes.ival) :=
  match v with
  | ISet s =>
      match split_int_set s with
      | Some (s1, s2) => Some (ISet s1, ISet s2)
      | None => None
      end
  | ITop t =>
      match split_itv t with
      | Some (t1, t2) => Some (ITop t1, ITop t2)
      | None => None
      end
  | IFloat32 fv =>
      match split_fval 24 128 f32_prec_gt_1 f32_prec_lt_emax fv with
      | Some (fv1, fv2) => Some (IFloat32 fv1, IFloat32 fv2)
      | None => None
      end
  | IFloat64 fv =>
      match split_fval 53 1024 f64_prec_gt_1 f64_prec_lt_emax fv with
      | Some (fv1, fv2) => Some (IFloat64 fv1, IFloat64 fv2)
      | None => None
      end
  end.

Theorem split_ival_wf : forall sc v v1 v2,
  wf_ival sc v ->
  split_ival v = Some (v1, v2) ->
  wf_ival sc v1 /\ wf_ival sc v2 /\
  ival_non_bottom v1 /\ ival_non_bottom v2 /\
  (ival_is_int_only v -> ival_is_int_only v1 /\ ival_is_int_only v2).
Proof.
  intros sc v v1 v2 Hwf H.
  destruct v as [s | fv | fv | t]; simpl in H.
  - destruct (split_int_set s) as [[s1 s2]|] eqn:Es; [| discriminate H].
    injection H as <- <-.
    destruct (split_int_set_wf sc s s1 s2 Hwf Es) as [W1 [W2 [N1 N2]]].
    split; [exact W1 | split; [exact W2 | split; [destruct s1; [congruence | exact I] | split; [destruct s2; [congruence | exact I] | intros _; split; exact I]]]].
  - destruct (split_fval 24 128 f32_prec_gt_1 f32_prec_lt_emax fv) as [[f1 f2]|] eqn:Ef; [| discriminate H].
    injection H as <- <-.
    destruct (split_fval_wf 24 128 f32_prec_gt_1 f32_prec_lt_emax fv f1 f2 Hwf Ef) as [W1 W2].
    split; [exact W1 | split; [exact W2 | split; [exact I | split; [exact I | intros []]]]].
  - destruct (split_fval 53 1024 f64_prec_gt_1 f64_prec_lt_emax fv) as [[f1 f2]|] eqn:Ef; [| discriminate H].
    injection H as <- <-.
    destruct (split_fval_wf 53 1024 f64_prec_gt_1 f64_prec_lt_emax fv f1 f2 Hwf Ef) as [W1 W2].
    split; [exact W1 | split; [exact W2 | split; [exact I | split; [exact I | intros []]]]].
  - destruct (split_itv t) as [[t1 t2]|] eqn:Et; [| discriminate H].
    injection H as <- <-.
    destruct (split_itv_wf t t1 t2 Hwf Et) as [W1 W2].
    split; [exact W1 | split; [exact W2 | split; [exact I | split; [exact I | intros _; split; exact I]]]].
Qed.

Theorem split_ival_cover : forall sc v v1 v2 c,
  wf_ival sc v ->
  split_ival v = Some (v1, v2) ->
  (gamma_ival v c <-> gamma_ival v1 c \/ gamma_ival v2 c).
Proof.
  intros sc v v1 v2 c Hwf H.
  destruct v as [s | fv | fv | t]; simpl in H.
  - destruct (split_int_set s) as [[s1 s2]|] eqn:Es; [| discriminate H].
    injection H as <- <-.
    destruct c as [z | f | f]; simpl.
    + apply (split_int_set_cover s s1 s2 z Es).
    + pose proof (split_int_set_cover s s1 s2 0 Es) as H0. unfold gamma_int_set in H0. tauto.
    + pose proof (split_int_set_cover s s1 s2 0 Es) as H0. unfold gamma_int_set in H0. tauto.
  - destruct (split_fval 24 128 f32_prec_gt_1 f32_prec_lt_emax fv) as [[f1 f2]|] eqn:Ef; [| discriminate H].
    injection H as <- <-.
    destruct c as [z | f | f]; simpl; [tauto | | tauto].
    apply (split_fval_cover 24 128 f32_prec_gt_1 f32_prec_lt_emax fv f1 f2 f Hwf Ef).
  - destruct (split_fval 53 1024 f64_prec_gt_1 f64_prec_lt_emax fv) as [[f1 f2]|] eqn:Ef; [| discriminate H].
    injection H as <- <-.
    destruct c as [z | f | f]; simpl; [tauto | tauto |].
    apply (split_fval_cover 53 1024 f64_prec_gt_1 f64_prec_lt_emax fv f1 f2 f Hwf Ef).
  - destruct (split_itv t) as [[t1 t2]|] eqn:Et; [| discriminate H].
    injection H as <- <-.
    destruct c as [z | f | f]; simpl.
    + apply (split_itv_cover t t1 t2 z Hwf Et).
    + pose proof (split_itv_cover t t1 t2 0 Hwf Et) as H0. tauto.
    + pose proof (split_itv_cover t t1 t2 0 Hwf Et) as H0. tauto.
Qed.

(** Splitting [CvalTypes.cval]:
    - [CVTop]: imprecise / garbled mix, cannot split.
    - [CVMap []]: bottom, cannot split.
    - [CVMap [(b, iv)]]: single base (scalar or single-base pointer), split [iv].
    - [CVMap m] with [length m >= 2]: multi-base pointer (or int+ptr union),
      split the sorted base map in half. *)
Definition split_cval (v : CvalTypes.cval) : option (CvalTypes.cval * CvalTypes.cval) :=
  match v with
  | CVTop _ _ => None
  | CVMap [] => None
  | CVMap [(b, iv)] =>
      match split_ival iv with
      | Some (iv1, iv2) => Some (CVMap [(b, iv1)], CVMap [(b, iv2)])
      | None => None
      end
  | CVMap m =>
      let k := Nat.div (length m) 2 in
      Some (CVMap (firstn k m), CVMap (skipn k m))
  end.

Definition can_subdivide_cval (v : CvalTypes.cval) : bool :=
  match split_cval v with
  | Some _ => true
  | None => false
  end.

Theorem split_cval_wf : forall sc v v1 v2,
  wf_cval sc v ->
  split_cval v = Some (v1, v2) ->
  wf_cval sc v1 /\ wf_cval sc v2.
Proof.
  intros sc v v1 v2 Hwf H.
  destruct v as [bs org | [| [b iv] [| p r]]]; cbn [split_cval] in H; try discriminate H.
  - destruct (split_ival iv) as [[iv1 iv2]|] eqn:Eiv; [| discriminate H].
    injection H as <- <-.
    destruct Hwf as [_ Hf]. inversion Hf as [| ? ? [Hb [Wiv [Niv Hint]]] _]; subst.
    simpl in Hb, Wiv, Niv, Hint.
    destruct (split_ival_wf sc iv iv1 iv2 Wiv Eiv) as [W1 [W2 [N1 [N2 Hio]]]].
    split; (split; [exact I | constructor; [| constructor]; repeat split; simpl; try assumption; intro Hp; apply Hio; auto]).
  - injection H as <- <-.
    set (m := (b, iv) :: p :: r) in *.
    set (k := Nat.div (length m) 2).
    destruct Hwf as [Hsort Hf].
    assert (Hmap_eq : map fst m = map fst (firstn k m) ++ map fst (skipn k m)).
    { rewrite <- map_app, firstn_skipn. reflexivity. }
    rewrite Hmap_eq in Hsort.
    split; split.
    + eapply sorted_strict_app_l; exact Hsort.
    + apply firstn_Forall; exact Hf.
    + eapply sorted_strict_app_r; exact Hsort.
    + apply skipn_Forall; exact Hf.
Qed.

Lemma map_lookup_split : forall m k b,
  sorted_strict (map fst m) ->
  forall iv,
    map_lookup b m = Some iv <->
    map_lookup b (firstn k m) = Some iv \/ map_lookup b (skipn k m) = Some iv.
Proof.
  intros m k b Hsort iv.
  assert (Hsort1 : sorted_strict (map fst (firstn k m))).
  { rewrite <- (firstn_skipn k m), map_app in Hsort. eapply sorted_strict_app_l; exact Hsort. }
  assert (Hsort2 : sorted_strict (map fst (skipn k m))).
  { rewrite <- (firstn_skipn k m), map_app in Hsort. eapply sorted_strict_app_r; exact Hsort. }
  rewrite !map_lookup_In by assumption.
  apply firstn_skipn_in.
Qed.

Lemma gamma_cval_map_split : forall m k c,
  sorted_strict (map fst m) ->
  (gamma_cval (CVMap m) c <->
   gamma_cval (CVMap (firstn k m)) c \/ gamma_cval (CVMap (skipn k m)) c).
Proof.
  intros m k c Hsort.
  assert (Hlu : forall b P,
    (match map_lookup b m with Some iv => P iv | None => Logic.False end) <->
    (match map_lookup b (firstn k m) with Some iv => P iv | None => Logic.False end \/
     match map_lookup b (skipn k m) with Some iv => P iv | None => Logic.False end)).
  { intros b P.
    destruct (map_lookup b m) as [iv0|] eqn:E0.
    - pose proof (proj1 (map_lookup_split m k b Hsort iv0) E0) as [E1 | E2].
      + rewrite E1. destruct (map_lookup b (skipn k m)) as [iv'|] eqn:E2; [| tauto].
        pose proof (proj2 (map_lookup_split m k b Hsort iv') (or_intror E2)).
        assert (iv' = iv0) by congruence. subst. tauto.
      + rewrite E2. destruct (map_lookup b (firstn k m)) as [iv'|] eqn:E1; [| tauto].
        pose proof (proj2 (map_lookup_split m k b Hsort iv') (or_introl E1)).
        assert (iv' = iv0) by congruence. subst. tauto.
    - destruct (map_lookup b (firstn k m)) as [iv1|] eqn:E1.
      + pose proof (proj2 (map_lookup_split m k b Hsort iv1) (or_introl E1)). congruence.
      + destruct (map_lookup b (skipn k m)) as [iv2|] eqn:E2; [| tauto].
        pose proof (proj2 (map_lookup_split m k b Hsort iv2) (or_intror E2)). congruence. }
  destruct c as [z | f | f | b' ofs | bs']; cbn [gamma_cval]; try tauto.
  - apply Hlu.
  - apply Hlu.
  - apply Hlu.
  - pose proof (Hlu b' (fun iv => gamma_ival iv (CSInt ofs))). tauto.
Qed.

Theorem split_cval_cover : forall sc v v1 v2 c,
  wf_cval sc v ->
  split_cval v = Some (v1, v2) ->
  (gamma_cval v c <-> gamma_cval v1 c \/ gamma_cval v2 c).
Proof.
  intros sc v v1 v2 c Hwf H.
  destruct v as [bs org | [| [b iv] [| p r]]]; cbn [split_cval] in H; try discriminate H.
  - destruct (split_ival iv) as [[iv1 iv2]|] eqn:Eiv; [| discriminate H].
    injection H as <- <-.
    destruct Hwf as [_ Hf]. inversion Hf as [| ? ? [_ [Wiv _]] _]; subst. simpl in Wiv.
    destruct c as [z | f | f | b' ofs | bs']; simpl; try tauto.
    + destruct (Z.eqb b base_null); [apply (split_ival_cover sc iv iv1 iv2 (CSInt z) Wiv Eiv) | destruct (Z.ltb base_null b); tauto].
    + destruct (Z.eqb b base_null); [apply (split_ival_cover sc iv iv1 iv2 (CSFloat32 f) Wiv Eiv) | destruct (Z.ltb base_null b); tauto].
    + destruct (Z.eqb b base_null); [apply (split_ival_cover sc iv iv1 iv2 (CSFloat64 f) Wiv Eiv) | destruct (Z.ltb base_null b); tauto].
    + destruct (Z.eqb b b'); [pose proof (split_ival_cover sc iv iv1 iv2 (CSInt ofs) Wiv Eiv); tauto | destruct (Z.ltb b' b); tauto].
  - cbv zeta in H. injection H as <- <-.
    apply gamma_cval_map_split. exact (proj1 Hwf).
Qed.

(** ========================================================================= *)
(** Section 6: Multi-Variable Splitting / Disjunct Generation                 *)
(** ========================================================================= *)

Fixpoint split_env_list_raw (vs : list CvalTypes.cval) : list (list CvalTypes.cval) :=
  match vs with
  | [] => [[]]
  | v :: rest =>
      let tails := split_env_list_raw rest in
      match split_cval v with
      | Some (v1, v2) =>
          map (cons v1) tails ++ map (cons v2) tails
      | None =>
          map (cons v) tails
      end
  end.

(** Returns [None] if no variable in [vs] could be split (i.e. at most 1
    disjunct generated), matching Frama-C's [Hypotheses.split]. *)
Definition split_env_list (vs : list CvalTypes.cval) : option (list (list CvalTypes.cval)) :=
  let res := split_env_list_raw vs in
  if (length res <=? 1)%nat then None else Some res.

Lemma split_env_list_raw_wf : forall sc vs,
  Forall (wf_cval sc) vs ->
  Forall (fun ts => length ts = length vs /\ Forall (wf_cval sc) ts) (split_env_list_raw vs).
Proof.
  intros sc vs. induction vs as [| v rest IH]; intros Hwf; simpl.
  - constructor; [split; [reflexivity | constructor] | constructor].
  - inversion Hwf as [| ? ? Hv Hrest]; subst.
    specialize (IH Hrest).
    destruct (split_cval v) as [[v1 v2]|] eqn:Ev.
    + destruct (split_cval_wf sc v v1 v2 Hv Ev) as [W1 W2].
      apply Forall_app. split.
      * rewrite Forall_map. eapply Forall_impl; [| exact IH].
        intros ts [Hlen Hts]; simpl; split; [lia | constructor; assumption].
      * rewrite Forall_map. eapply Forall_impl; [| exact IH].
        intros ts [Hlen Hts]; simpl; split; [lia | constructor; assumption].
    + rewrite Forall_map. eapply Forall_impl; [| exact IH].
      intros ts [Hlen Hts]; simpl; split; [lia | constructor; assumption].
Qed.

Lemma split_env_list_raw_cover : forall sc vs cs,
  Forall (wf_cval sc) vs ->
  Forall2 gamma_cval vs cs ->
  exists ts, In ts (split_env_list_raw vs) /\ Forall2 gamma_cval ts cs.
Proof.
  intros sc vs cs Hwf Hgam.
  induction Hgam as [| v c rest cs Hv Hrest IH]; simpl.
  - exists []. split; [left; reflexivity | constructor].
  - inversion Hwf as [| ? ? Wv Wrest]; subst.
    destruct (IH Wrest) as [ts [Hin Hts]].
    destruct (split_cval v) as [[v1 v2]|] eqn:Ev.
    + pose proof (proj1 (split_cval_cover sc v v1 v2 c Wv Ev) Hv) as [H1 | H2].
      * exists (v1 :: ts). split.
        -- apply in_or_app. left. apply in_map. exact Hin.
        -- constructor; assumption.
      * exists (v2 :: ts). split.
        -- apply in_or_app. right. apply in_map. exact Hin.
        -- constructor; assumption.
    + exists (v :: ts). split.
      * apply in_map. exact Hin.
      * constructor; assumption.
Qed.

Lemma split_env_list_raw_length_bound : forall vs,
  (1 <= length (split_env_list_raw vs) <= Nat.pow 2 (length vs))%nat.
Proof.
  induction vs as [| v rest IH]; simpl; [lia |].
  destruct (split_cval v) as [[v1 v2]|];
    rewrite ?length_app, ?length_map; lia.
Qed.

Theorem split_env_list_wf : forall sc vs res,
  Forall (wf_cval sc) vs ->
  split_env_list vs = Some res ->
  Forall (fun ts => length ts = length vs /\ Forall (wf_cval sc) ts) res.
Proof.
  intros sc vs res Hwf H. unfold split_env_list in H.
  destruct (Nat.leb_spec (length (split_env_list_raw vs)) 1); [discriminate H |].
  injection H as <-. apply split_env_list_raw_wf. exact Hwf.
Qed.

Theorem split_env_list_cover : forall sc vs cs res,
  Forall (wf_cval sc) vs ->
  Forall2 gamma_cval vs cs ->
  split_env_list vs = Some res ->
  exists ts, In ts res /\ Forall2 gamma_cval ts cs.
Proof.
  intros sc vs cs res Hwf Hgam H. unfold split_env_list in H.
  destruct (Nat.leb_spec (length (split_env_list_raw vs)) 1); [discriminate H |].
  injection H as <-. eapply split_env_list_raw_cover; eassumption.
Qed.

Theorem split_env_list_length_bound : forall vs res,
  split_env_list vs = Some res ->
  (2 <= length res <= Nat.pow 2 (length vs))%nat.
Proof.
  intros vs res H. unfold split_env_list in H.
  destruct (Nat.leb_spec (length (split_env_list_raw vs)) 1); [discriminate H |].
  injection H as <-.
  pose proof (split_env_list_raw_length_bound vs). lia.
Qed.

(** ========================================================================= *)
(** Section 7: Finite / Bounded Enumeration ([enumerate_cval])                *)
(** ========================================================================= *)

(** Enumerate integers [a, a + m, a + 2*m, ...] up to [b] with fuel [n]. *)
Fixpoint enum_itv_step (fuel : nat) (cur b m : Z) : list Z :=
  match fuel with
  | O => []
  | S fuel' =>
      if cur <=? b then cur :: enum_itv_step fuel' (cur + m) b m
      else []
  end.

Lemma enum_itv_step_In : forall fuel cur b m x,
  0 < m ->
  cur <= x <= b ->
  x mod m = cur mod m ->
  x < cur + Z.of_nat fuel * m ->
  In x (enum_itv_step fuel cur b m).
Proof.
  induction fuel as [| fuel' IH]; intros cur b m x Hm Hrng Hmod Hlim; [lia |].
  simpl. destruct (Z.leb_spec cur b) as [Hcb | Hgt]; [| lia].
  destruct (Z.eq_dec x cur) as [-> | Hneq].
  - left. reflexivity.
  - right. apply IH; try assumption.
    + split; [apply same_mod_lt_step; [exact Hm | symmetry; exact Hmod | lia] | lia].
    + rewrite mod_add_step by exact Hm. exact Hmod.
    + lia.
Qed.

(** Exact enumeration of an [ival] when its cardinality is at most [upto],
    otherwise falls back to a sound cover (e.g., splitting or singleton list). *)
Definition enumerate_ival (upto : nat) (iv : CvalTypes.ival) : list CvalTypes.ival :=
  match iv with
  | ISet s =>
      if (length s <=? upto)%nat then map (fun z => ISet [z]) s
      else [iv]
  | ITop t =>
      match t.(IvalSpec.min), t.(IvalSpec.max) with
      | Some a, Some b =>
          let m := t.(IvalSpec.modu) in
          let count := Z.div (b - a) m + 1 in
          if (0 <? m) && (count <=? Z.of_nat upto) then
            map (fun z => ISet [z]) (enum_itv_step (Z.to_nat count) a b m)
          else [iv]
      | _, _ => [iv]
      end
  | IFloat32 _ | IFloat64 _ => [iv]
  end.

Theorem enumerate_ival_wf : forall sc upto iv,
  1 <= sc ->
  wf_ival sc iv ->
  ival_non_bottom iv ->
  Forall (fun iv' => wf_ival sc iv' /\ ival_non_bottom iv' /\
                     (ival_is_int_only iv -> ival_is_int_only iv'))
         (enumerate_ival upto iv).
Proof.
  intros sc upto iv Hsc Hwf Hnb.
  destruct iv as [s | fv | fv | t]; simpl.
  - destruct (Nat.leb_spec (length s) upto).
    + rewrite Forall_map, Forall_forall. intros z _.
      split; [split; [exact I | simpl; lia] | split; [exact I | intros _; exact I]].
    + constructor; [split; [exact Hwf | split; [exact Hnb | auto]] | constructor].
  - constructor; [split; [exact Hwf | split; [exact Hnb | auto]] | constructor].
  - constructor; [split; [exact Hwf | split; [exact Hnb | auto]] | constructor].
  - destruct t as [mn mx r m]; simpl in *.
    destruct mn as [a|], mx as [b|]; try (constructor; [split; [exact Hwf | split; [exact Hnb | auto]] | constructor]).
    destruct ((0 <? m) && ((b - a) / m + 1 <=? Z.of_nat upto)) eqn:E.
    + rewrite Forall_map, Forall_forall. intros z _.
      split; [split; [exact I | simpl; lia] | split; [exact I | intros _; exact I]].
    + constructor; [split; [exact Hwf | split; [exact Hnb | auto]] | constructor].
Qed.

Theorem enumerate_ival_cover : forall sc upto iv c,
  wf_ival sc iv ->
  gamma_ival iv c ->
  exists iv', In iv' (enumerate_ival upto iv) /\ gamma_ival iv' c.
Proof.
  intros sc upto iv c Hwf Hgam.
  destruct iv as [s | fv | fv | t]; simpl in *.
  - destruct (Nat.leb_spec (length s) upto).
    + destruct c as [z | f | f]; simpl in Hgam.
      * exists (ISet [z]). split; [apply (in_map (fun x => ISet [x])); exact Hgam | left; reflexivity].
      * destruct Hgam as [H0 ->]. exists (ISet [0]).
        split; [apply (in_map (fun x => ISet [x])); exact H0 | split; [left; reflexivity | reflexivity]].
      * destruct Hgam as [H0 ->]. exists (ISet [0]).
        split; [apply (in_map (fun x => ISet [x])); exact H0 | split; [left; reflexivity | reflexivity]].
    + exists (ISet s). split; [left; reflexivity | exact Hgam].
  - exists (IFloat32 fv). split; [left; reflexivity | exact Hgam].
  - exists (IFloat64 fv). split; [left; reflexivity | exact Hgam].
  - destruct t as [mn mx r m]; simpl in *.
    destruct Hwf as [Hm [Hr [Hmn [Hmx Hord]]]].
    cbn [IvalSpec.min IvalSpec.max IvalSpec.rem IvalSpec.modu] in Hm, Hr, Hmn, Hmx, Hord.
    destruct mn as [a|], mx as [b|];
      [| eexists; split; [left; reflexivity | exact Hgam]
       | eexists; split; [left; reflexivity | exact Hgam]
       | eexists; split; [left; reflexivity | exact Hgam]].
    simpl in Hmn, Hmx, Hord.
    destruct ((0 <? m) && ((b - a) / m + 1 <=? Z.of_nat upto)) eqn:E.
    + apply andb_true_iff in E. destruct E as [_ Hcnt].
      apply Z.leb_le in Hcnt.
      assert (Hq_nonneg : 0 <= (b - a) / m).
      { pose proof (Z.div_mod (b - a) m ltac:(lia)).
        pose proof (Z.mod_pos_bound (b - a) m Hm). nia. }
      assert (Hba_mod : (b - a) mod m = 0).
      { rewrite Zminus_mod, Hmx, Hmn, Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
      assert (Hba_eq : b - a = m * ((b - a) / m)).
      { pose proof (Z.div_mod (b - a) m ltac:(lia)). lia. }
      assert (Hfuel : Z.of_nat (Z.to_nat ((b - a) / m + 1)) = (b - a) / m + 1) by lia.
      destruct c as [z | f | f]; simpl in Hgam;
        unfold IvalSpec.gamma, bound_le, bound_ge in Hgam; simpl in Hgam.
      * destruct Hgam as [Haz [Hzb Hzmod]].
        exists (ISet [z]). split; [| left; reflexivity].
        apply (in_map (fun x => ISet [x])). apply enum_itv_step_In; [exact Hm | lia | congruence | rewrite Hfuel; nia].
      * destruct Hgam as [[Ha0 [H0b H0mod]] ->].
        exists (ISet [0]). split; [| split; [left; reflexivity | reflexivity]].
        apply (in_map (fun x => ISet [x])). apply enum_itv_step_In; [exact Hm | lia | congruence | rewrite Hfuel; nia].
      * destruct Hgam as [[Ha0 [H0b H0mod]] ->].
        exists (ISet [0]). split; [| split; [left; reflexivity | reflexivity]].
        apply (in_map (fun x => ISet [x])). apply enum_itv_step_In; [exact Hm | lia | congruence | rewrite Hfuel; nia].
    + exists (ITop (mk_itv (Some a) (Some b) r m)).
      split; [left; reflexivity | exact Hgam].
Qed.

(** Enumerate a [cval] across all bases in [CVMap m] (or return [[v]] for [CVTop]). *)
Definition enumerate_cval (upto : nat) (v : CvalTypes.cval) : list CvalTypes.cval :=
  match v with
  | CVTop _ _ => [v]
  | CVMap m =>
      flat_map (fun kv =>
        map (fun iv' => CVMap [(fst kv, iv')]) (enumerate_ival upto (snd kv))) m
  end.

Theorem enumerate_cval_wf : forall sc upto v,
  1 <= sc ->
  wf_cval sc v ->
  Forall (wf_cval sc) (enumerate_cval upto v).
Proof.
  intros sc upto v Hsc Hwf.
  destruct v as [bs org | m]; simpl.
  - constructor; [exact Hwf | constructor].
  - destruct Hwf as [_ Hf].
    rewrite Forall_forall. intros v' Hin.
    apply in_flat_map in Hin. destruct Hin as [[b iv] [Hin_m Hin_iv]].
    apply in_map_iff in Hin_iv. destruct Hin_iv as [iv' [<- Hin_e]].
    rewrite Forall_forall in Hf.
    destruct (Hf (b, iv) Hin_m) as [Hb [Wiv [Niv Hio]]]. simpl in Hb, Wiv, Niv, Hio.
    pose proof (enumerate_ival_wf sc upto iv Hsc Wiv Niv) as Hfe.
    rewrite Forall_forall in Hfe.
    destruct (Hfe iv' Hin_e) as [Wiv' [Niv' Hio']].
    split; [exact I | constructor; [| constructor]].
    repeat split; simpl; auto.
Qed.

Theorem enumerate_cval_cover : forall sc upto v c,
  wf_cval sc v ->
  gamma_cval v c ->
  exists v', In v' (enumerate_cval upto v) /\ gamma_cval v' c.
Proof.
  intros sc upto v c Hwf Hgam.
  destruct v as [bs org | m]; simpl in *.
  - exists (CVTop bs org). split; [left; reflexivity | exact Hgam].
  - destruct Hwf as [Hsort Hf].
    rewrite Forall_forall in Hf.
    destruct c as [z | f | f | b ofs | bs']; simpl in Hgam; try contradiction.
    + destruct (map_lookup base_null m) as [iv|] eqn:E; [| contradiction].
      pose proof (proj1 (map_lookup_In m base_null iv Hsort) E) as Hin_m.
      destruct (Hf (base_null, iv) Hin_m) as [_ [Wiv _]]. simpl in Wiv.
      destruct (enumerate_ival_cover sc upto iv (CSInt z) Wiv Hgam) as [iv' [Hin_e Hgam']].
      exists (CVMap [(base_null, iv')]). split.
      * apply in_flat_map. exists (base_null, iv). split; [exact Hin_m |].
        apply (in_map (fun iv0 => CVMap [(base_null, iv0)])). exact Hin_e.
      * simpl. exact Hgam'.
    + destruct (map_lookup base_null m) as [iv|] eqn:E; [| contradiction].
      pose proof (proj1 (map_lookup_In m base_null iv Hsort) E) as Hin_m.
      destruct (Hf (base_null, iv) Hin_m) as [_ [Wiv _]]. simpl in Wiv.
      destruct (enumerate_ival_cover sc upto iv (CSFloat32 f) Wiv Hgam) as [iv' [Hin_e Hgam']].
      exists (CVMap [(base_null, iv')]). split.
      * apply in_flat_map. exists (base_null, iv). split; [exact Hin_m |].
        apply (in_map (fun iv0 => CVMap [(base_null, iv0)])). exact Hin_e.
      * simpl. exact Hgam'.
    + destruct (map_lookup base_null m) as [iv|] eqn:E; [| contradiction].
      pose proof (proj1 (map_lookup_In m base_null iv Hsort) E) as Hin_m.
      destruct (Hf (base_null, iv) Hin_m) as [_ [Wiv _]]. simpl in Wiv.
      destruct (enumerate_ival_cover sc upto iv (CSFloat64 f) Wiv Hgam) as [iv' [Hin_e Hgam']].
      exists (CVMap [(base_null, iv')]). split.
      * apply in_flat_map. exists (base_null, iv). split; [exact Hin_m |].
        apply (in_map (fun iv0 => CVMap [(base_null, iv0)])). exact Hin_e.
      * simpl. exact Hgam'.
    + destruct Hgam as [Hb Hlu].
      destruct (map_lookup b m) as [iv|] eqn:E; [| contradiction].
      pose proof (proj1 (map_lookup_In m b iv Hsort) E) as Hin_m.
      destruct (Hf (b, iv) Hin_m) as [_ [Wiv _]]. simpl in Wiv.
      destruct (enumerate_ival_cover sc upto iv (CSInt ofs) Wiv Hlu) as [iv' [Hin_e Hgam']].
      exists (CVMap [(b, iv')]). split.
      * apply in_flat_map. exists (b, iv). split; [exact Hin_m |].
        apply (in_map (fun iv0 => CVMap [(b, iv0)])). exact Hin_e.
      * simpl. rewrite Z.eqb_refl. split; assumption.
Qed.
