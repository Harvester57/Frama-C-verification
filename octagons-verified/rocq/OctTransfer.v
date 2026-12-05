From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith IvalBackward.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalArith FvalBackward.
From OctagonsVerified Require Import OctTypes OctDiamond OctLattice.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Octagon transfer functions mirroring Frama-C 34.0~beta                    *)
(** [src/plugins/eva/domains/octagons.ml] ([Rewriting], [Intervals], [State]) *)
(** with well-formedness and discrete integer soundness proofs                *)
(** ([Closed under the global context]).                                      *)
(** ========================================================================= *)

(** Concrete integer store update. *)
Definition env_update_Z (e : var_id -> Z) (x : var_id) (z : Z) : var_id -> Z :=
  fun v => if Z.eqb v x then z else e v.

(** Concrete general store update. *)
Definition env_update (e : env) (x : var_id) (c : cval) : env :=
  fun v => if Z.eqb v x then c else e v.

(** Comparison range interval for [x op c] over Z. *)
Definition comparison_range (op : oct_rel_op) (c : Z) : IvalSpec.itv :=
  match op with
  | RLt => IvalSpec.inject_range None (Some (c - 1))
  | RLe => IvalSpec.inject_range None (Some c)
  | RGt => IvalSpec.inject_range (Some (c + 1)) None
  | RGe => IvalSpec.inject_range (Some c) None
  | REq => IvalSpec.inject_singleton c
  | RNe => IvalSpec.top
  end.

Definition oct_truth_neg (t : oct_truth) : oct_truth :=
  match t with
  | OTrue => OFalse
  | OFalse => OTrue
  | OUnknown => OUnknown
  end.

Definition fval_rel_of_oct_rel (op : oct_rel_op) : FvalFloat.relation :=
  match op with
  | RLt => FvalFloat.Lt
  | RLe => FvalFloat.Le
  | RGt => FvalFloat.Gt
  | RGe => FvalFloat.Ge
  | REq => FvalFloat.Eq
  | RNe => FvalFloat.Ne
  end.

Definition oct_truth_of_fval_truth (t : FvalSpec.truth) : oct_truth :=
  match t with
  | FvalSpec.True => OTrue
  | FvalSpec.False => OFalse
  | FvalSpec.Unknown => OUnknown
  end.

Definition eval_rel_op_Z_bool (op : oct_rel_op) (x y : Z) : bool :=
  match op with
  | RLt => Z.ltb x y
  | RLe => Z.leb x y
  | RGt => Z.gtb x y
  | RGe => Z.geb x y
  | REq => Z.eqb x y
  | RNe => negb (Z.eqb x y)
  end.

Lemma eval_rel_op_Z_bool_iff : forall op x y,
  eval_rel_op_Z_bool op x y = true <-> eval_rel_op_Z op x y.
Proof.
  intros [] x y; simpl.
  - apply Z.ltb_lt.
  - apply Z.leb_le.
  - rewrite Z.gtb_ltb, Z.ltb_lt. lia.
  - rewrite Z.geb_leb, Z.leb_le. lia.
  - apply Z.eqb_eq.
  - rewrite negb_true_iff, Z.eqb_neq. reflexivity.
Qed.

Lemma comparison_range_wf : forall op c,
  IvalSpec.wf (comparison_range op c).
Proof.
  intros [] c; unfold comparison_range.
  - apply IvalSpec.inject_range_wf. exact I.
  - apply IvalSpec.inject_range_wf. exact I.
  - apply IvalSpec.inject_range_wf. exact I.
  - apply IvalSpec.inject_range_wf. exact I.
  - apply IvalSpec.inject_singleton_wf.
  - apply IvalSpec.top_wf.
Qed.

Lemma comparison_range_gamma : forall op c z,
  op <> RNe ->
  (IvalSpec.gamma (comparison_range op c) z <-> eval_rel_op_Z op z c).
Proof.
  intros [] c z Hne; try (exfalso; apply Hne; reflexivity);
    unfold comparison_range, IvalSpec.inject_range, IvalSpec.inject_singleton,
           IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl;
    rewrite Z.mod_1_r; lia.
Qed.

(** ========================================================================= *)
(** Discrete integer helper lemmas over [gamma_oct_int] (ZERO axioms)         *)
(** ========================================================================= *)

Lemma itv_find_wf_int : forall v t st,
  wf_oct st -> itv_find v st = Some (OVInt t) -> IvalSpec.wf t.
Proof.
  intros v t st [_ [_ [_ [Hif _]]]] Hf.
  apply itv_find_aux_In in Hf.
  rewrite Forall_forall in Hif.
  exact (Hif _ Hf).
Qed.

Lemma oct_find_wf : forall p d st,
  wf_oct st -> oct_find p st = Some d -> wf_diamond d.
Proof.
  intros p d st [_ [Hof _]] Hf.
  apply oct_find_aux_In in Hf.
  rewrite Forall_forall in Hof.
  destruct (Hof _ Hf) as [_ [Hwd _]]. exact Hwd.
Qed.

Lemma oct_find_int_only : forall p d st,
  int_only_oct st -> oct_find p st = Some d -> diamond_kind d = VKInt.
Proof.
  intros p d st [Ho _] Hf.
  apply oct_find_aux_In in Hf.
  rewrite Forall_forall in Ho.
  exact (Ho _ Hf).
Qed.

Lemma itv_find_int_only : forall v ov st,
  int_only_oct st -> itv_find v st = Some ov -> ov_kind ov = VKInt.
Proof.
  intros v ov st [_ Hi] Hf.
  apply itv_find_aux_In in Hf.
  rewrite Forall_forall in Hi.
  exact (Hi _ Hf).
Qed.

Lemma oct_set_interval_int_only : forall v t st,
  int_only_oct st ->
  int_only_oct (oct_set_interval v (OVInt t) st).
Proof.
  intros v t st [Ho Hi].
  unfold oct_set_interval, int_only_oct; simpl.
  split; [exact Ho |].
  destruct (itv_is_top t).
  - rewrite Forall_forall in *. intros e Hin.
    apply Hi. eapply itv_remove_In; exact Hin.
  - rewrite Forall_forall in *. intros e Hin.
    apply itv_insert_In in Hin. destruct Hin as [-> | Hin']; [reflexivity | exact (Hi _ Hin')].
Qed.

Lemma oct_set_interval_sound_discrete : forall v t st e,
  wf_oct st ->
  gamma_oct_int st e ->
  IvalSpec.gamma t (e v) ->
  gamma_oct_int (oct_set_interval v (OVInt t) st) e.
Proof.
  intros v t st e [_ [_ [His _]]] [Ho Hi] Ht.
  unfold oct_set_interval, gamma_oct_int, oct_find, itv_find in *; simpl.
  split; [exact Ho |].
  intros w ov Hf.
  destruct (itv_is_top t).
  - rewrite itv_find_remove in Hf by exact His.
    destruct (Z.eqb w v); [discriminate | exact (Hi w ov Hf)].
  - rewrite itv_find_insert in Hf by exact His.
    destruct (Z.eqb_spec w v) as [-> | Hne].
    + inversion Hf; subst. exact Ht.
    + exact (Hi w ov Hf).
Qed.

Lemma oct_narrow_interval_int_only : forall v t st st',
  int_only_oct st ->
  oct_narrow_interval v (OVInt t) st = OVal st' ->
  int_only_oct st'.
Proof.
  intros v t st st' Hint Heq.
  unfold oct_narrow_interval in Heq.
  destruct (itv_find v st) as [ov0 |] eqn:Hf.
  - destruct ov0 as [t0 | f0]; simpl in Heq; [| discriminate].
    destruct (IvalLattice.narrow t0 t) as [| t'] eqn:Hn; [discriminate |].
    inversion Heq; subst. apply oct_set_interval_int_only; exact Hint.
  - inversion Heq; subst. apply oct_set_interval_int_only; exact Hint.
Qed.

Lemma oct_narrow_interval_sound_discrete : forall v t st e,
  wf_oct st -> int_only_oct st -> IvalSpec.wf t ->
  gamma_oct_int st e ->
  IvalSpec.gamma t (e v) ->
  exists st', oct_narrow_interval v (OVInt t) st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros v t st e Hwf Hint Ht Hg Htv.
  unfold oct_narrow_interval.
  destruct (itv_find v st) as [ov0 |] eqn:Hf.
  - pose proof (itv_find_int_only v ov0 st Hint Hf) as Hk.
    destruct ov0 as [t0 | f0]; simpl in Hk; [| discriminate].
    pose proof (itv_find_wf_int v t0 st Hwf Hf) as Hwt0.
    destruct Hg as [Ho Hi].
    pose proof (Hi v (OVInt t0) Hf) as Ht0v.
    pose proof (IvalLattice.narrow_sound t0 t Hwt0 Ht (e v) Ht0v Htv) as [t' [Hn Ht'v]].
    unfold ov_narrow. rewrite Hn.
    exists (oct_set_interval v (OVInt t') st). split; [reflexivity |].
    apply oct_set_interval_sound_discrete; [exact Hwf | split; assumption | exact Ht'v].
  - exists (oct_set_interval v (OVInt t) st). split; [reflexivity |].
    apply oct_set_interval_sound_discrete; assumption.
Qed.

Lemma oct_forget_var_int_only : forall x st,
  int_only_oct st -> int_only_oct (oct_forget_var x st).
Proof.
  intros x st [Ho Hi].
  unfold oct_forget_var, int_only_oct; simpl.
  split; rewrite Forall_forall in *.
  - intros e Hin. apply filter_In in Hin. exact (Ho _ (proj1 Hin)).
  - intros e Hin. apply Hi. eapply itv_remove_In; exact Hin.
Qed.

Lemma oct_related_diamonds_aux_sound_discrete : forall x adj st z d e,
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  In (z, d) (oct_related_diamonds_aux x adj st) ->
  wf_diamond d /\
  diamond_kind d = VKInt /\
  gamma_diamond_int d (e x) (e z).
Proof.
  intros x adj st.
  induction adj as [| a rest IH]; intros z d e Hwf Hint Hg Hin; simpl in Hin; [contradiction |].
  destruct (make_pair x a) as [[p sw] |] eqn:Hmp; [| apply IH; assumption].
  destruct (oct_find p st) as [d0 |] eqn:Hf; [| apply IH; assumption].
  destruct Hin as [Heq | Hin']; [| apply IH; assumption].
  inversion Heq; subst a d.
  pose proof (oct_find_wf p d0 st Hwf Hf) as Hwd0.
  pose proof (oct_find_int_only p d0 st Hint Hf) as Hkd0.
  pose proof (make_pair_spec x z p sw Hmp) as Hps.
  destruct d0 as [[a0 | f0] [s0 | fs0]]; destruct Hwd0 as [Hk0 [Ha0 Hs0]];
    unfold diamond_kind in *; simpl in *; try discriminate.
  split; [| split].
  - apply diamond_swap_wf. split; [reflexivity | split; assumption].
  - destruct sw; reflexivity.
  - destruct Hg as [Ho _]. pose proof (Ho p _ Hf) as Hgd0.
    destruct Hps as [[-> [-> _]] | [-> [-> _]]]; simpl in *.
    + exact Hgd0.
    + apply (diamond_swap_sound_discrete true a0 s0 (e x) (e z) Ha0 Hs0 Hgd0).
Qed.

Lemma oct_add_diamond_nosat_sound_discrete : forall p a s st e,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf a -> IvalSpec.wf s ->
  gamma_oct_int st e ->
  gamma_diamond_int (mk_diamond (OVInt a) (OVInt s)) (e p.(vp_fst)) (e p.(vp_snd)) ->
  exists st',
    oct_add_diamond_nosat p (mk_diamond (OVInt a) (OVInt s)) st = OVal st' /\
    gamma_oct_int st' e.
Proof.
  intros p a s st e Hwf Hint Ha Hs Hg Hgd.
  unfold oct_add_diamond_nosat.
  destruct (diamond_is_top (mk_diamond (OVInt a) (OVInt s))).
  - exists st. split; [reflexivity | exact Hg].
  - destruct Hwf as [Hos [Hof [His [Hif _]]]].
    destruct (oct_find p st) as [d0 |] eqn:Hf.
    + apply oct_find_aux_In in Hf as Hin0.
      rewrite Forall_forall in Hof. destruct (Hof _ Hin0) as [_ [Hwd0 _]].
      destruct Hint as [Ho_i _]. rewrite Forall_forall in Ho_i. specialize (Ho_i _ Hin0).
      destruct d0 as [[a0 | ?] [s0 | ?]]; destruct Hwd0 as [Hk0 [Ha0 Hs0]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hg as [Ho Hi].
      pose proof (Ho p _ Hf) as Hgd0.
      destruct (diamond_narrow_sound_discrete a0 s0 a s Ha0 Hs0 Ha Hs _ _ Hgd0 Hgd)
        as [d' [Hn Hgd']].
      rewrite Hn.
      eexists. split; [reflexivity |].
      unfold gamma_oct_int, oct_find, itv_find; simpl. split; [| exact Hi].
      intros q dq Hfq.
      rewrite oct_find_insert in Hfq by exact Hos.
      destruct (pair_eqb q p) eqn:Heq.
      * apply pair_eqb_eq in Heq; subst q. inversion Hfq; subst dq. exact Hgd'.
      * exact (Ho q dq Hfq).
    + eexists. split; [reflexivity |].
      destruct Hg as [Ho Hi].
      unfold gamma_oct_int, oct_find, itv_find; simpl. split; [| exact Hi].
      intros q dq Hfq.
      rewrite oct_find_insert in Hfq by exact Hos.
      destruct (pair_eqb q p) eqn:Heq.
      * apply pair_eqb_eq in Heq; subst q. inversion Hfq; subst dq. exact Hgd.
      * exact (Ho q dq Hfq).
Qed.

Lemma oct_saturate_list_sound_discrete : forall src mid a s adj st e,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf a -> IvalSpec.wf s ->
  gamma_oct_int st e ->
  gamma_diamond_int (mk_diamond (OVInt a) (OVInt s)) (e src) (e mid) ->
  Forall (fun zd => wf_diamond (snd zd) /\ diamond_kind (snd zd) = VKInt /\
                    gamma_diamond_int (snd zd) (e mid) (e (fst zd))) adj ->
  exists st',
    oct_saturate_list src (mk_diamond (OVInt a) (OVInt s)) adj st = OVal st' /\
    gamma_oct_int st' e.
Proof.
  intros src mid a s adj.
  induction adj as [| [z dz] rest IH]; intros st e Hwf Hint Ha Hs Hg Hgd Hadj; simpl.
  - exists st. split; [reflexivity | exact Hg].
  - inversion Hadj as [| ? ? [Hwdz [Hkdz Hgdz]] Hrest]; subst; simpl in *.
    destruct (make_pair src z) as [[p sw] |] eqn:Hmp.
    + rewrite Hkdz. simpl.
      destruct dz as [[az | ?] [sz | ?]]; destruct Hwdz as [? [Haz Hsz]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct (diamond_transitive_sound_discrete a s az sz Ha Hs Haz Hsz _ _ _ Hgd Hgdz)
        as [d_sz [Htr Hg_sz]].
      rewrite Htr.
      pose proof (diamond_transitive_wf (mk_diamond (OVInt a) (OVInt s))
                    (mk_diamond (OVInt az) (OVInt sz)) d_sz
                    (conj eq_refl (conj Ha Hs)) (conj eq_refl (conj Haz Hsz)) Htr) as Hwd_sz.
      assert (Hkd_sz : diamond_kind d_sz = VKInt).
      { unfold diamond_transitive in Htr; simpl in Htr.
        destruct (IvalLattice.narrow (IvalArith.sub a sz) (IvalArith.add s az)); [discriminate |].
        destruct (IvalLattice.narrow (IvalArith.sub a az) (IvalArith.add s sz)); [discriminate |].
        inversion Htr; reflexivity. }
      destruct d_sz as [[asz | ?] [ssz | ?]]; destruct Hwd_sz as [? [Hasz Hssz]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      pose proof (make_pair_spec src z p sw Hmp) as Hps.
      pose proof (diamond_swap_wf sw (mk_diamond (OVInt asz) (OVInt ssz)) (conj eq_refl (conj Hasz Hssz))) as Hwsw.
      assert (Hgsw : gamma_diamond_int (diamond_swap sw (mk_diamond (OVInt asz) (OVInt ssz)))
                                       (e p.(vp_fst)) (e p.(vp_snd))).
      { destruct Hps as [[-> [-> _]] | [-> [-> _]]]; simpl in *.
        - exact Hg_sz.
        - apply (diamond_swap_sound_discrete true asz ssz (e z) (e src) Hasz Hssz Hg_sz). }
      assert (Hsw_eq : exists a' s',
                diamond_swap sw (mk_diamond (OVInt asz) (OVInt ssz)) = mk_diamond (OVInt a') (OVInt s') /\
                IvalSpec.wf a' /\ IvalSpec.wf s').
      { destruct sw; simpl.
        - exists asz, (IvalArith.neg ssz). split; [reflexivity | split; [exact Hasz | apply IvalArith.neg_wf; exact Hssz]].
        - exists asz, ssz. split; [reflexivity | split; assumption]. }
      destruct Hsw_eq as [a' [s' [Heqsw [Ha' Hs']]]].
      rewrite Heqsw in Hgsw |- *.
      destruct (oct_add_diamond_nosat_sound_discrete p a' s' st e Hwf Hint Ha' Hs' Hg Hgsw)
        as [st1 [Hadd1 Hg1]].
      rewrite Hadd1.
      assert (Hwf1 : wf_oct st1).
      { eapply oct_add_diamond_nosat_wf; [exact Hwf | apply (make_pair_wf _ _ _ _ Hmp) | | exact Hadd1].
        split; [reflexivity | split; assumption]. }
      assert (Hint1 : int_only_oct st1)
        by exact (oct_add_diamond_nosat_int_only p (mk_diamond (OVInt a') (OVInt s')) st st1 Hint eq_refl Hadd1).
      apply IH; assumption.
    + apply IH; assumption.
Qed.

Lemma oct_add_diamond_int_only : forall saturate x y d st st',
  int_only_oct st ->
  diamond_kind d = VKInt ->
  oct_add_diamond saturate x y d st = OVal st' ->
  int_only_oct st'.
Proof.
  intros saturate x y d st st' Hint Hkd Heq.
  unfold oct_add_diamond in Heq.
  destruct (make_pair x y) as [[p sw] |] eqn:Hmp.
  - destruct (oct_add_diamond_nosat p (diamond_swap sw d) st) as [| st1] eqn:Hadd1; [discriminate |].
    assert (Hksw : diamond_kind (diamond_swap sw d) = VKInt).
    { destruct sw; unfold diamond_swap, diamond_kind in *; simpl; exact Hkd. }
    pose proof (oct_add_diamond_nosat_int_only p _ st st1 Hint Hksw Hadd1) as Hint1.
    destruct saturate.
    + destruct (oct_saturate_list x d (oct_related_diamonds y st1) st1) as [| st2] eqn:Hsat1; [discriminate |].
      pose proof (oct_saturate_list_int_only x d _ st1 st2 Hint1 Hkd Hsat1) as Hint2.
      assert (Hkdt : diamond_kind (diamond_swap true d) = VKInt).
      { unfold diamond_swap, diamond_kind in *; simpl; exact Hkd. }
      eapply oct_saturate_list_int_only; [exact Hint2 | exact Hkdt | exact Heq].
    + inversion Heq; subst; exact Hint1.
  - inversion Heq; subst; exact Hint.
Qed.

Lemma oct_add_int_only : forall saturate x y op t st st',
  int_only_oct st ->
  oct_add saturate x y op (OVInt t) st = OVal st' ->
  int_only_oct st'.
Proof.
  intros saturate x y op t st st' Hint Heq.
  apply (oct_add_diamond_int_only saturate x y (diamond_make op (OVInt t)) st st' Hint);
    [destruct op; reflexivity | exact Heq].
Qed.

Lemma oct_add_diamond_sound_discrete : forall saturate x y a s st e,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf a -> IvalSpec.wf s ->
  gamma_oct_int st e ->
  gamma_diamond_int (mk_diamond (OVInt a) (OVInt s)) (e x) (e y) ->
  exists st',
    oct_add_diamond saturate x y (mk_diamond (OVInt a) (OVInt s)) st = OVal st' /\
    gamma_oct_int st' e.
Proof.
  intros saturate x y a s st e Hwf Hint Ha Hs Hg Hgd.
  unfold oct_add_diamond.
  destruct (make_pair x y) as [[p sw] |] eqn:Hmp.
  - pose proof (make_pair_spec x y p sw Hmp) as Hps.
    assert (Hgsw : gamma_diamond_int (diamond_swap sw (mk_diamond (OVInt a) (OVInt s)))
                                     (e p.(vp_fst)) (e p.(vp_snd))).
    { destruct Hps as [[-> [-> _]] | [-> [-> _]]]; simpl in *.
      - exact Hgd.
      - apply (diamond_swap_sound_discrete true a s (e y) (e x) Ha Hs Hgd). }
    assert (Hsw_eq : exists a' s',
              diamond_swap sw (mk_diamond (OVInt a) (OVInt s)) = mk_diamond (OVInt a') (OVInt s') /\
              IvalSpec.wf a' /\ IvalSpec.wf s').
    { destruct sw; simpl.
      - exists a, (IvalArith.neg s). split; [reflexivity | split; [exact Ha | apply IvalArith.neg_wf; exact Hs]].
      - exists a, s. split; [reflexivity | split; assumption]. }
    destruct Hsw_eq as [a' [s' [Heqsw [Ha' Hs']]]].
    rewrite Heqsw in Hgsw |- *.
    destruct (oct_add_diamond_nosat_sound_discrete p a' s' st e Hwf Hint Ha' Hs' Hg Hgsw)
      as [st1 [Hadd1 Hg1]].
    rewrite Hadd1.
    destruct saturate.
    + assert (Hwf1 : wf_oct st1).
      { eapply oct_add_diamond_nosat_wf; [exact Hwf | apply (make_pair_wf _ _ _ _ Hmp) | | exact Hadd1].
        split; [reflexivity | split; assumption]. }
      assert (Hint1 : int_only_oct st1)
        by exact (oct_add_diamond_nosat_int_only p (mk_diamond (OVInt a') (OVInt s')) st st1 Hint eq_refl Hadd1).
      assert (Hadj_y : Forall (fun zd => wf_diamond (snd zd) /\ diamond_kind (snd zd) = VKInt /\
                                         gamma_diamond_int (snd zd) (e y) (e (fst zd)))
                              (oct_related_diamonds y st1)).
      { rewrite Forall_forall. intros [z dz] Hin. simpl.
        eapply oct_related_diamonds_aux_sound_discrete; [exact Hwf1 | exact Hint1 | exact Hg1 | exact Hin]. }
      destruct (oct_saturate_list_sound_discrete x y a s _ st1 e Hwf1 Hint1 Ha Hs Hg1 Hgd Hadj_y)
        as [st2 [Hsat1 Hg2]].
      rewrite Hsat1.
      assert (Hwf2 : wf_oct st2).
      { apply (oct_saturate_list_wf x (mk_diamond (OVInt a) (OVInt s)) (oct_related_diamonds y st1) st1 st2 Hwf1).
        - split; [reflexivity | split; assumption].
        - rewrite Forall_forall in *. intros zd Hin. exact (proj1 (Hadj_y zd Hin)).
        - exact Hsat1. }
      assert (Hint2 : int_only_oct st2)
        by exact (oct_saturate_list_int_only x (mk_diamond (OVInt a) (OVInt s)) _ st1 st2 Hint1 eq_refl Hsat1).
      assert (Hadj_x : Forall (fun zd => wf_diamond (snd zd) /\ diamond_kind (snd zd) = VKInt /\
                                         gamma_diamond_int (snd zd) (e x) (e (fst zd)))
                              (oct_related_diamonds x st2)).
      { rewrite Forall_forall. intros [z dz] Hin. simpl.
        eapply oct_related_diamonds_aux_sound_discrete; [exact Hwf2 | exact Hint2 | exact Hg2 | exact Hin]. }
      simpl.
      apply (oct_saturate_list_sound_discrete y x a (IvalArith.neg s) _ st2 e
               Hwf2 Hint2 Ha (IvalArith.neg_wf s Hs) Hg2).
      * apply (diamond_swap_sound_discrete true a s (e y) (e x) Ha Hs Hgd).
      * exact Hadj_x.
    + exists st1. split; [reflexivity | exact Hg1].
  - exists st. split; [reflexivity | exact Hg].
Qed.

Lemma oct_add_sound_discrete : forall saturate x y op t st e,
  wf_oct st -> int_only_oct st -> IvalSpec.wf t ->
  gamma_oct_int st e ->
  IvalSpec.gamma t (match op with OpAdd => e x + e y | OpSub => e x - e y end) ->
  exists st', oct_add saturate x y op (OVInt t) st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros saturate x y op t st e Hwf Hint Ht Hg Hrel.
  unfold oct_add. destruct op; simpl.
  - apply oct_add_diamond_sound_discrete; [exact Hwf | exact Hint | exact Ht | apply IvalSpec.top_wf | exact Hg |].
    unfold gamma_diamond_int; simpl. split; [exact Hrel | apply IvalSpec.top_sound].
  - apply oct_add_diamond_sound_discrete; [exact Hwf | exact Hint | apply IvalSpec.top_wf | exact Ht | exact Hg |].
    unfold gamma_diamond_int; simpl. split; [apply IvalSpec.top_sound | exact Hrel].
Qed.

(** ========================================================================= *)
(** 1. Forward Evaluation Transfer Functions                                  *)
(** ========================================================================= *)

(** Narrow [v1] with [v2], keeping [v1] on bottom (vacuously sound when state is bottom). *)
Definition ov_narrow_or_left (v1 v2 : oct_val) : oct_val :=
  match ov_narrow v1 v2 with
  | OBot => v1
  | OVal v => v
  end.

Lemma ov_narrow_or_left_wf : forall v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 -> wf_oct_val (ov_narrow_or_left v1 v2).
Proof.
  intros v1 v2 H1 H2. unfold ov_narrow_or_left.
  destruct (ov_narrow v1 v2) as [| v] eqn:Hn; [exact H1 |].
  exact (ov_narrow_wf v1 v2 v H1 H2 Hn).
Qed.

Lemma ov_narrow_or_left_kind : forall v1 v2 k,
  ov_kind v1 = k -> ov_kind v2 = k -> ov_kind (ov_narrow_or_left v1 v2) = k.
Proof.
  intros [t1 | f1] [t2 | f2] k H1 H2; simpl in *; try congruence; subst; unfold ov_narrow_or_left, ov_narrow.
  - destruct (IvalLattice.narrow t1 t2); reflexivity.
  - destruct (fval_narrow_real f1 f2); reflexivity.
Qed.

Lemma ov_narrow_or_left_sound_int : forall t1 t2 z,
  IvalSpec.wf t1 -> IvalSpec.wf t2 ->
  IvalSpec.gamma t1 z -> IvalSpec.gamma t2 z ->
  exists t, ov_narrow_or_left (OVInt t1) (OVInt t2) = OVInt t /\ IvalSpec.gamma t z.
Proof.
  intros t1 t2 z H1 H2 Hg1 Hg2.
  unfold ov_narrow_or_left, ov_narrow.
  destruct (IvalLattice.narrow_sound t1 t2 H1 H2 z Hg1 Hg2) as [t [Hn Hgt]].
  rewrite Hn. exists t. split; [reflexivity | exact Hgt].
Qed.

(** Forward evaluation of [x + y]. *)
Definition oct_eval_add (x y : var_id) (k : var_kind) (st : oct_state) : oct_val :=
  let v_oct :=
    match make_pair x y with
    | None => ov_top k
    | Some (p, _) =>
        match oct_find p st with
        | Some d => if var_kind_eqb (diamond_kind d) k then d.(d_add) else ov_top k
        | None => ov_top k
        end
    end in
  match itv_find x st, itv_find y st with
  | Some vx, Some vy =>
      if var_kind_eqb (ov_kind vx) k && var_kind_eqb (ov_kind vy) k then
        ov_narrow_or_left v_oct (ov_add vx vy)
      else v_oct
  | _, _ => v_oct
  end.

(** Forward evaluation of [x - y]. *)
Definition oct_eval_sub (x y : var_id) (k : var_kind) (st : oct_state) : oct_val :=
  match make_pair x y with
  | None =>
      match k with
      | VKInt => ov_singleton_int 0
      | VKFloat => ov_top VKFloat
      end
  | Some (p, sw) =>
      let v_oct :=
        match oct_find p st with
        | Some d =>
            if var_kind_eqb (diamond_kind d) k then (diamond_swap sw d).(d_sub)
            else ov_top k
        | None => ov_top k
        end in
      match itv_find x st, itv_find y st with
      | Some vx, Some vy =>
          if var_kind_eqb (ov_kind vx) k && var_kind_eqb (ov_kind vy) k then
            ov_narrow_or_left v_oct (ov_sub vx vy)
          else v_oct
      | _, _ => v_oct
      end
  end.

(** Forward evaluation of comparison [x op y]. *)
Definition oct_eval_cmp (op : oct_rel_op) (x y : var_id) (k : var_kind) (st : oct_state)
  : oct_truth :=
  match k with
  | VKInt =>
      let v := oct_eval_sub x y VKInt st in
      match op with
      | RNe =>
          let r := OVInt (comparison_range REq 0) in
          if ov_is_included v r then OFalse
          else match ov_narrow v r with
               | OBot => OTrue
               | OVal _ => OUnknown
               end
      | _ =>
          let r := OVInt (comparison_range op 0) in
          if ov_is_included v r then OTrue
          else match ov_narrow v r with
               | OBot => OFalse
               | OVal _ => OUnknown
               end
      end
  | VKFloat =>
      match itv_find x st, itv_find y st with
      | Some (OVFloat fx), Some (OVFloat fy) =>
          oct_truth_of_fval_truth
            (FvalBackward.forward_comp prec64 emax64 (fval_rel_of_oct_rel op) fx fy)
      | _, _ => OUnknown
      end
  end.

(** Auxiliary fold for [oct_infer_var_interval]. *)
Fixpoint oct_infer_var_aux (k : var_kind) (acc : oct_val)
  (rels : list (var_id * diamond)) (st : oct_state) : oct_val :=
  match rels with
  | [] => acc
  | (y, d) :: rest =>
      let acc' :=
        if var_kind_eqb (diamond_kind d) k then
          match itv_find y st with
          | Some vy =>
              if var_kind_eqb (ov_kind vy) k then
                let acc1 := ov_narrow_or_left acc (ov_sub d.(d_add) vy) in
                ov_narrow_or_left acc1 (ov_add d.(d_sub) vy)
              else acc
          | None => acc
          end
        else acc in
      oct_infer_var_aux k acc' rest st
  end.

(** Infer narrowed interval for [x] from all octagon neighbors [y] (Frama-C [reduce_further]). *)
Definition oct_infer_var_interval (x : var_id) (k : var_kind) (st : oct_state) : oct_val :=
  let init :=
    match itv_find x st with
    | Some vx => if var_kind_eqb (ov_kind vx) k then vx else ov_top k
    | None => ov_top k
    end in
  oct_infer_var_aux k init (oct_related_diamonds x st) st.

(** ========================================================================= *)
(** 2. Backward Guard Reduction Transfer Functions                            *)
(** ========================================================================= *)

(** Assume [2 * x cmp c] on integer variable [x]. *)
Definition oct_assume_double (x : var_id) (cmp : oct_rel_op) (c : Z) (st : oct_state)
  : oct_result oct_state :=
  match cmp with
  | RLt => oct_narrow_interval x (ov_range_int None (Some (Z.div (c - 1) 2))) st
  | RLe => oct_narrow_interval x (ov_range_int None (Some (Z.div c 2))) st
  | RGt => oct_narrow_interval x (ov_range_int (Some (Z.div (c + 2) 2)) None) st
  | RGe => oct_narrow_interval x (ov_range_int (Some (Z.div (c + 1) 2)) None) st
  | REq =>
      if Z.odd c then OBot
      else oct_narrow_interval x (ov_singleton_int (Z.div c 2)) st
  | RNe =>
      if Z.even c then
        match itv_find x st with
        | Some (OVInt tx) =>
            match IvalBackward.diff_if_one tx (IvalSpec.inject_singleton (Z.div c 2)) with
            | IvalSpec.Bottom => OBot
            | IvalSpec.Value tx' => OVal (oct_set_interval x (OVInt tx') st)
            end
        | _ => OVal st
        end
      else OVal st
  end.

(** Assume [x +/- y cmp c] on integer octagons. *)
Definition oct_assume_rel (saturate : bool) (x y : var_id) (op_arith : operation)
  (cmp : oct_rel_op) (c : Z) (st : oct_state) : oct_result oct_state :=
  if Z.eqb x y then
    match op_arith with
    | OpSub => if eval_rel_op_Z_bool cmp 0 c then OVal st else OBot
    | OpAdd => oct_assume_double x cmp c st
    end
  else
    match cmp with
    | RNe =>
        let cur :=
          match op_arith with
          | OpAdd => oct_eval_add x y VKInt st
          | OpSub => oct_eval_sub x y VKInt st
          end in
        match cur with
        | OVInt t =>
            match IvalBackward.diff_if_one t (IvalSpec.inject_singleton c) with
            | IvalSpec.Bottom => OBot
            | IvalSpec.Value t' => oct_add saturate x y op_arith (OVInt t') st
            end
        | OVFloat _ => OVal st
        end
    | _ =>
        oct_add saturate x y op_arith (OVInt (comparison_range cmp c)) st
    end.

(** Assume [x cmp y] (i.e. [x - y cmp 0]) on integer octagons. *)
Definition oct_assume_cmp (saturate : bool) (x y : var_id) (cmp : oct_rel_op)
  (st : oct_state) : oct_result oct_state :=
  oct_assume_rel saturate x y OpSub cmp 0 st.

(** Propagate [vx] bounding [x] across related diamonds [(y, d)] to narrow each [y]. *)
Fixpoint oct_reduce_from_intervals_aux (k : var_kind) (vx : oct_val)
  (rels : list (var_id * diamond)) (st : oct_state) : oct_result oct_state :=
  match rels with
  | [] => OVal st
  | (y, d) :: rest =>
      if var_kind_eqb (diamond_kind d) k then
        match oct_narrow_interval y (ov_sub d.(d_add) vx) st with
        | OBot => OBot
        | OVal st1 =>
            match oct_narrow_interval y (ov_sub vx d.(d_sub)) st1 with
            | OBot => OBot
            | OVal st2 => oct_reduce_from_intervals_aux k vx rest st2
            end
        end
      else oct_reduce_from_intervals_aux k vx rest st
  end.

Definition oct_reduce_from_intervals (x : var_id) (k : var_kind) (st : oct_state)
  : oct_result oct_state :=
  match itv_find x st with
  | Some vx =>
      if var_kind_eqb (ov_kind vx) k then
        oct_reduce_from_intervals_aux k vx (oct_related_diamonds x st) st
      else OVal st
  | None => OVal st
  end.

(** ========================================================================= *)
(** 3. Assignment Transfer Functions (including C99 width-checked assignment) *)
(** ========================================================================= *)

(** Kill [x] (assign unknown value). *)
Definition oct_assign_unknown (x : var_id) (st : oct_state) : oct_state :=
  oct_forget_var x st.

(** Assign constant/interval [x := c]. *)
Definition oct_assign_const (x : var_id) (c : oct_val) (st : oct_state) : oct_state :=
  oct_set_interval x c (oct_forget_var x st).

(** Self-shift diamond update for [x' := +/-x - delta] on canonical pair [(a, b)].
    - [is_fst = true]: [x = a], [b] unchanged:
      - [neg_x = false]: [x'+b = (a+b)-delta], [x'-b = (a-b)-delta]
      - [neg_x = true]:  [x'+b = -(a-b)-delta], [x'-b = -(a+b)-delta]
    - [is_fst = false]: [x = b], [a] unchanged:
      - [neg_x = false]: [a+x' = (a+b)-delta], [a-x' = (a-b)+delta]
      - [neg_x = true]:  [a+x' = (a-b)-delta], [a-x' = (a+b)+delta] *)
Definition diamond_self_shift (is_fst neg_x : bool) (delta : oct_val) (d : diamond) : diamond :=
  if var_kind_eqb (diamond_kind d) (ov_kind delta) then
    if is_fst then
      if neg_x then
        mk_diamond (ov_sub (ov_neg d.(d_sub)) delta) (ov_sub (ov_neg d.(d_add)) delta)
      else
        mk_diamond (ov_sub d.(d_add) delta) (ov_sub d.(d_sub) delta)
    else
      if neg_x then
        mk_diamond (ov_sub d.(d_sub) delta) (ov_add d.(d_add) delta)
      else
        mk_diamond (ov_sub d.(d_add) delta) (ov_add d.(d_sub) delta)
  else
    diamond_top (diamond_kind d).

Definition oct_self_shift_entry (x : var_id) (neg_x : bool) (delta : oct_val)
  (e : oct_entry) : oct_entry :=
  if Z.eqb e.(oe_pair).(vp_fst) x then
    mk_oct_entry e.(oe_pair) (diamond_self_shift true neg_x delta e.(oe_diamond))
  else if Z.eqb e.(oe_pair).(vp_snd) x then
    mk_oct_entry e.(oe_pair) (diamond_self_shift false neg_x delta e.(oe_diamond))
  else e.

(** Self-shift assignment [x' := +/-x - delta], mirroring Frama-C [State.sub_delta ~inverse]. *)
Definition oct_assign_self_shift (x : var_id) (neg_x : bool) (delta : oct_val)
  (st : oct_state) : oct_state :=
  let octs' := map (oct_self_shift_entry x neg_x delta) st.(os_octs) in
  let st_octs := mk_oct_state octs' st.(os_itvs) st.(os_rels) st.(os_deps) in
  match itv_find x st with
  | Some vx =>
      if var_kind_eqb (ov_kind vx) (ov_kind delta) then
        let vx' := if neg_x then ov_sub (ov_neg vx) delta else ov_sub vx delta in
        oct_set_interval x vx' st_octs
      else
        mk_oct_state octs' (itv_remove x st.(os_itvs)) st.(os_rels) st.(os_deps)
  | None => st_octs
  end.

(** Copy-offset assignment [x := +/-y + c]. *)
Definition oct_assign_copy_offset (saturate : bool) (x y : var_id) (neg_y : bool)
  (c : oct_val) (st : oct_state) : oct_result oct_state :=
  if Z.eqb x y then
    OVal (oct_assign_self_shift x neg_y (ov_neg c) st)
  else
    let st1 := oct_forget_var x st in
    let st2 :=
      match itv_find y st with
      | Some vy =>
          if var_kind_eqb (ov_kind vy) (ov_kind c) then
            let vx := if neg_y then ov_add (ov_neg vy) c else ov_add vy c in
            oct_set_interval x vx st1
          else st1
      | None => st1
      end in
    let rel_op := if neg_y then OpAdd else OpSub in
    oct_add saturate x y rel_op c st2.

(** C99 integer bounds for [(bits, signed)] with [bits >= 1]. *)
Definition int_min_bound (bits : Z) (signed : bool) : Z :=
  if signed then - Z.pow 2 (bits - 1) else 0.

Definition int_max_bound (bits : Z) (signed : bool) : Z :=
  if signed then Z.pow 2 (bits - 1) - 1 else Z.pow 2 bits - 1.

Definition itv_fits_bounds (bits : Z) (signed : bool) (t : IvalSpec.itv) : bool :=
  Z.leb 1 bits &&
  match t.(IvalSpec.min), t.(IvalSpec.max) with
  | Some lo, Some hi =>
      Z.leb (int_min_bound bits signed) lo && Z.leb hi (int_max_bound bits signed)
  | _, _ => false
  end.

(** C99 width-checked assignment [x := z_cast bits signed (+/-y + c)].
    If the mathematical result is guaranteed to fit in [[min_bound, max_bound]],
    preserves the relational octagon constraint; otherwise soundly forgets [x]
    and sets [itv(x)] to the C99 wrapped interval. *)
Definition oct_assign_int_checked (saturate : bool) (bits : Z) (signed : bool)
  (x y : var_id) (neg_y : bool) (c : Z) (st : oct_state) : oct_result oct_state :=
  let res_itv :=
    match itv_find y st with
    | Some (OVInt ty) =>
        if neg_y then IvalArith.add_singleton_int c (IvalArith.neg ty)
        else IvalArith.add_singleton_int c ty
    | _ => IvalSpec.top
    end in
  if itv_fits_bounds bits signed res_itv then
    oct_assign_copy_offset saturate x y neg_y (ov_singleton_int c) st
  else
    let wrapped :=
      if Z.leb 1 bits then OVInt (IvalArith.cast bits signed res_itv)
      else ov_top VKInt in
    OVal (oct_assign_const x wrapped st).

(** ========================================================================= *)
(** Well-Formedness & Soundness Proofs: Forward Evaluation                    *)
(** ========================================================================= *)

Theorem oct_eval_add_wf : forall x y k st,
  wf_oct st ->
  wf_oct_val (oct_eval_add x y k st) /\ ov_kind (oct_eval_add x y k st) = k.
Proof.
  intros x y k st Hwf.
  unfold oct_eval_add.
  set (v_oct := match make_pair x y with
                | None => ov_top k
                | Some (p, _) =>
                    match oct_find p st with
                    | Some d => if var_kind_eqb (diamond_kind d) k then d.(d_add) else ov_top k
                    | None => ov_top k
                    end
                end).
  assert (Hvoct : wf_oct_val v_oct /\ ov_kind v_oct = k).
  { subst v_oct.
    destruct (make_pair x y) as [[p sw] |] eqn:Hmp.
    - destruct (oct_find p st) as [d |] eqn:Hf.
      + destruct (var_kind_eqb (diamond_kind d) k) eqn:Hk.
        * apply var_kind_eqb_eq in Hk.
          pose proof (oct_find_wf p d st Hwf Hf) as [_ [Hwa _]].
          split; [exact Hwa | exact Hk].
        * split; [apply ov_top_wf | apply ov_top_kind].
      + split; [apply ov_top_wf | apply ov_top_kind].
    - split; [apply ov_top_wf | apply ov_top_kind]. }
  destruct Hvoct as [Hwo Hko].
  destruct (itv_find x st) as [vx |] eqn:Hfx;
    destruct (itv_find y st) as [vy |] eqn:Hfy; try (split; assumption).
  destruct (var_kind_eqb (ov_kind vx) k) eqn:Hkx;
    destruct (var_kind_eqb (ov_kind vy) k) eqn:Hky; simpl; try (split; assumption).
  apply var_kind_eqb_eq in Hkx, Hky.
  destruct Hwf as [_ [_ [_ [Hif _]]]].
  apply itv_find_aux_In in Hfx, Hfy. rewrite Forall_forall in Hif.
  pose proof (Hif _ Hfx) as Hwx. pose proof (Hif _ Hfy) as Hwy. simpl in Hwx, Hwy.
  assert (Hwa : wf_oct_val (ov_add vx vy) /\ ov_kind (ov_add vx vy) = k).
  { split; [apply ov_add_wf; assumption |].
    destruct vx, vy; simpl in *; congruence. }
  destruct Hwa as [Hwa1 Hka1].
  split.
  - apply ov_narrow_or_left_wf; assumption.
  - apply ov_narrow_or_left_kind; assumption.
Qed.

Theorem oct_eval_add_sound_discrete : forall x y st e,
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  exists t, oct_eval_add x y VKInt st = OVInt t /\ IvalSpec.gamma t (e x + e y).
Proof.
  intros x y st e Hwf Hint Hg.
  unfold oct_eval_add.
  set (v_oct := match make_pair x y with
                | None => ov_top VKInt
                | Some (p, _) =>
                    match oct_find p st with
                    | Some d => if var_kind_eqb (diamond_kind d) VKInt then d.(d_add) else ov_top VKInt
                    | None => ov_top VKInt
                    end
                end).
  assert (Hvoct : exists t0, v_oct = OVInt t0 /\ IvalSpec.wf t0 /\ IvalSpec.gamma t0 (e x + e y)).
  { subst v_oct.
    destruct (make_pair x y) as [[p sw] |] eqn:Hmp.
    - destruct (oct_find p st) as [d |] eqn:Hf.
      + pose proof (oct_find_wf p d st Hwf Hf) as Hwd.
        pose proof (oct_find_int_only p d st Hint Hf) as Hkd.
        rewrite Hkd. simpl.
        destruct d as [[a | ?] [s | ?]]; destruct Hwd as [? [Ha Hs]];
          unfold diamond_kind in *; simpl in *; try discriminate.
        destruct Hg as [Ho _]. pose proof (Ho p _ Hf) as [Hga _].
        pose proof (make_pair_spec x y p sw Hmp) as Hps.
        exists a. split; [reflexivity | split; [exact Ha |]].
        destruct Hps as [[_ [-> _]] | [_ [-> _]]]; simpl in Hga;
          [exact Hga | rewrite Z.add_comm; exact Hga].
      + exists IvalSpec.top. split; [reflexivity | split; [apply IvalSpec.top_wf | apply IvalSpec.top_sound]].
    - exists IvalSpec.top. split; [reflexivity | split; [apply IvalSpec.top_wf | apply IvalSpec.top_sound]]. }
  destruct Hvoct as [t0 [Hv0 [Hwt0 Hgt0]]].
  rewrite Hv0.
  destruct (itv_find x st) as [vx |] eqn:Hfx;
    destruct (itv_find y st) as [vy |] eqn:Hfy;
    try (exists t0; split; [reflexivity | exact Hgt0]).
  pose proof (itv_find_int_only x vx st Hint Hfx) as Hkx.
  pose proof (itv_find_int_only y vy st Hint Hfy) as Hky.
  destruct vx as [tx | ?]; destruct vy as [ty | ?]; simpl in *; try discriminate.
  pose proof (itv_find_wf_int x tx st Hwf Hfx) as Hwtx.
  pose proof (itv_find_wf_int y ty st Hwf Hfy) as Hwty.
  destruct Hg as [_ Hi].
  pose proof (Hi x _ Hfx) as Hgx. pose proof (Hi y _ Hfy) as Hgy.
  apply ov_narrow_or_left_sound_int.
  - exact Hwt0.
  - apply IvalArith.add_wf; assumption.
  - exact Hgt0.
  - apply IvalArith.add_sound; assumption.
Qed.

Theorem oct_eval_sub_wf : forall x y k st,
  wf_oct st ->
  wf_oct_val (oct_eval_sub x y k st) /\ ov_kind (oct_eval_sub x y k st) = k.
Proof.
  intros x y k st Hwf.
  unfold oct_eval_sub.
  destruct (make_pair x y) as [[p sw] |] eqn:Hmp.
  - set (v_oct := match oct_find p st with
                  | Some d =>
                      if var_kind_eqb (diamond_kind d) k then (diamond_swap sw d).(d_sub)
                      else ov_top k
                  | None => ov_top k
                  end).
    assert (Hvoct : wf_oct_val v_oct /\ ov_kind v_oct = k).
    { subst v_oct.
      destruct (oct_find p st) as [d |] eqn:Hf.
      - destruct (var_kind_eqb (diamond_kind d) k) eqn:Hk.
        + apply var_kind_eqb_eq in Hk.
          pose proof (diamond_swap_wf sw d (oct_find_wf p d st Hwf Hf)) as [Hks [_ Hws]].
          split; [exact Hws |].
          rewrite <- Hks. destruct sw; exact Hk.
        + split; [apply ov_top_wf | apply ov_top_kind].
      - split; [apply ov_top_wf | apply ov_top_kind]. }
    destruct Hvoct as [Hwo Hko].
    destruct (itv_find x st) as [vx |] eqn:Hfx;
      destruct (itv_find y st) as [vy |] eqn:Hfy; try (split; assumption).
    destruct (var_kind_eqb (ov_kind vx) k) eqn:Hkx;
      destruct (var_kind_eqb (ov_kind vy) k) eqn:Hky; simpl; try (split; assumption).
    apply var_kind_eqb_eq in Hkx, Hky.
    destruct Hwf as [_ [_ [_ [Hif _]]]].
    apply itv_find_aux_In in Hfx, Hfy. rewrite Forall_forall in Hif.
    pose proof (Hif _ Hfx) as Hwx. pose proof (Hif _ Hfy) as Hwy. simpl in Hwx, Hwy.
    assert (Hws : wf_oct_val (ov_sub vx vy) /\ ov_kind (ov_sub vx vy) = k).
    { split; [apply ov_sub_wf; assumption |].
      destruct vx, vy; simpl in *; congruence. }
    destruct Hws as [Hws1 Hks1].
    split; [apply ov_narrow_or_left_wf; assumption | apply ov_narrow_or_left_kind; assumption].
  - destruct k.
    + split; [apply ov_singleton_int_wf | reflexivity].
    + split; [apply ov_top_wf | reflexivity].
Qed.

Theorem oct_eval_sub_sound_discrete : forall x y st e,
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  exists t, oct_eval_sub x y VKInt st = OVInt t /\ IvalSpec.gamma t (e x - e y).
Proof.
  intros x y st e Hwf Hint Hg.
  unfold oct_eval_sub.
  destruct (make_pair x y) as [[p sw] |] eqn:Hmp.
  - set (v_oct := match oct_find p st with
                  | Some d =>
                      if var_kind_eqb (diamond_kind d) VKInt then (diamond_swap sw d).(d_sub)
                      else ov_top VKInt
                  | None => ov_top VKInt
                  end).
    assert (Hvoct : exists t0, v_oct = OVInt t0 /\ IvalSpec.wf t0 /\ IvalSpec.gamma t0 (e x - e y)).
    { subst v_oct.
      destruct (oct_find p st) as [d |] eqn:Hf.
      - pose proof (oct_find_wf p d st Hwf Hf) as Hwd.
        pose proof (oct_find_int_only p d st Hint Hf) as Hkd.
        rewrite Hkd. simpl.
        destruct d as [[a | ?] [s | ?]]; destruct Hwd as [? [Ha Hs]];
          unfold diamond_kind in *; simpl in *; try discriminate.
        destruct Hg as [Ho _]. pose proof (Ho p _ Hf) as Hgd.
        pose proof (make_pair_spec x y p sw Hmp) as Hps.
        destruct Hps as [[-> [-> _]] | [-> [-> _]]]; simpl in *.
        + exists s. split; [reflexivity | split; [exact Hs | exact (proj2 Hgd)]].
        + exists (IvalArith.neg s). split; [reflexivity | split; [apply IvalArith.neg_wf; exact Hs |]].
          replace (e x - e y) with (- (e y - e x)) by lia.
          apply IvalArith.neg_sound; [exact Hs | exact (proj2 Hgd)].
      - exists IvalSpec.top. split; [reflexivity | split; [apply IvalSpec.top_wf | apply IvalSpec.top_sound]]. }
    destruct Hvoct as [t0 [Hv0 [Hwt0 Hgt0]]].
    rewrite Hv0.
    destruct (itv_find x st) as [vx |] eqn:Hfx;
      destruct (itv_find y st) as [vy |] eqn:Hfy;
      try (exists t0; split; [reflexivity | exact Hgt0]).
    pose proof (itv_find_int_only x vx st Hint Hfx) as Hkx.
    pose proof (itv_find_int_only y vy st Hint Hfy) as Hky.
    destruct vx as [tx | ?]; destruct vy as [ty | ?]; simpl in *; try discriminate.
    pose proof (itv_find_wf_int x tx st Hwf Hfx) as Hwtx.
    pose proof (itv_find_wf_int y ty st Hwf Hfy) as Hwty.
    destruct Hg as [_ Hi].
    pose proof (Hi x _ Hfx) as Hgx. pose proof (Hi y _ Hfy) as Hgy.
    apply ov_narrow_or_left_sound_int.
    + exact Hwt0.
    + apply IvalArith.sub_wf; assumption.
    + exact Hgt0.
    + apply IvalArith.sub_sound; assumption.
  - apply make_pair_none_iff in Hmp; subst y.
    exists (IvalSpec.inject_singleton 0). split; [reflexivity |].
    replace (e x - e x) with 0 by lia.
    apply IvalSpec.inject_singleton_sound; reflexivity.
Qed.

Theorem oct_eval_cmp_sound_discrete : forall op x y st e,
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  (oct_eval_cmp op x y VKInt st = OTrue -> eval_rel_op_Z op (e x) (e y)) /\
  (oct_eval_cmp op x y VKInt st = OFalse -> ~ eval_rel_op_Z op (e x) (e y)).
Proof.
  intros op x y st e Hwf Hint Hg.
  destruct (oct_eval_sub_sound_discrete x y st e Hwf Hint Hg) as [t [Hsub Hgt]].
  pose proof (proj1 (oct_eval_sub_wf x y VKInt st Hwf)) as Hwt.
  rewrite Hsub in Hwt. simpl in Hwt.
  unfold oct_eval_cmp. rewrite Hsub.
  assert (Hrel_sub : forall op', eval_rel_op_Z op' (e x - e y) 0 <-> eval_rel_op_Z op' (e x) (e y)).
  { intros []; simpl; lia. }
  assert (Hnon_ne : forall op', op' <> RNe ->
    let r := comparison_range op' 0 in
    ((if ov_is_included (OVInt t) (OVInt r) then OTrue
      else match ov_narrow (OVInt t) (OVInt r) with OBot => OFalse | OVal _ => OUnknown end) = OTrue ->
      eval_rel_op_Z op' (e x) (e y)) /\
    ((if ov_is_included (OVInt t) (OVInt r) then OTrue
      else match ov_narrow (OVInt t) (OVInt r) with OBot => OFalse | OVal _ => OUnknown end) = OFalse ->
      ~ eval_rel_op_Z op' (e x) (e y))).
  { intros op' Hne r.
    pose proof (comparison_range_wf op' 0) as Hwr.
    destruct (ov_is_included (OVInt t) (OVInt r)) eqn:Hinc.
    - split; [intros _ | discriminate].
      apply Hrel_sub. apply (proj1 (comparison_range_gamma op' 0 (e x - e y) Hne)).
      exact (ov_is_included_sound_int t r Hwt Hwr Hinc (e x - e y) Hgt).
    - destruct (ov_narrow (OVInt t) (OVInt r)) as [| v'] eqn:Hn.
      + split; [discriminate | intros _ Hrel].
        apply Hrel_sub in Hrel.
        apply (proj2 (comparison_range_gamma op' 0 (e x - e y) Hne)) in Hrel.
        destruct (IvalLattice.narrow_sound t r Hwt Hwr (e x - e y) Hgt Hrel) as [t' [Hn' _]].
        unfold ov_narrow in Hn; rewrite Hn' in Hn; discriminate.
      + split; discriminate. }
  destruct op; try (apply Hnon_ne; discriminate).
  - (* RNe *)
    set (r := comparison_range REq 0).
    pose proof (comparison_range_wf REq 0) as Hwr.
    destruct (ov_is_included (OVInt t) (OVInt r)) eqn:Hinc.
    + split; [discriminate | intros _ Hne].
      pose proof (ov_is_included_sound_int t r Hwt Hwr Hinc (e x - e y) Hgt) as Hgr.
      apply (proj1 (comparison_range_gamma REq 0 (e x - e y) ltac:(discriminate))) in Hgr.
      simpl in Hgr, Hne. lia.
    + destruct (ov_narrow (OVInt t) (OVInt r)) as [| v'] eqn:Hn.
      * split; [intros _ | discriminate].
        simpl. intro Heq.
        assert (Hgr : IvalSpec.gamma r (e x - e y)).
        { apply (proj2 (comparison_range_gamma REq 0 (e x - e y) ltac:(discriminate))). simpl. lia. }
        destruct (IvalLattice.narrow_sound t r Hwt Hwr (e x - e y) Hgt Hgr) as [t' [Hn' _]].
        unfold ov_narrow in Hn; rewrite Hn' in Hn; discriminate.
      * split; discriminate.
Qed.

Lemma oct_infer_var_aux_wf : forall k rels acc st,
  wf_oct st ->
  wf_oct_val acc -> ov_kind acc = k ->
  Forall (fun zd => wf_diamond (snd zd)) rels ->
  wf_oct_val (oct_infer_var_aux k acc rels st) /\
  ov_kind (oct_infer_var_aux k acc rels st) = k.
Proof.
  intros k rels. induction rels as [| [y d] rest IH]; intros acc st Hwf Hwa Hka Hrels; simpl.
  - split; assumption.
  - inversion Hrels as [| ? ? Hwd Hrest]; clear Hrels; simpl in Hwd.
    apply IH; [exact Hwf | | | exact Hrest].
    + destruct (var_kind_eqb (diamond_kind d) k) eqn:Hkd; [| exact Hwa].
      apply var_kind_eqb_eq in Hkd.
      destruct (itv_find y st) as [vy |] eqn:Hfy; [| exact Hwa].
      destruct (var_kind_eqb (ov_kind vy) k) eqn:Hky; [| exact Hwa].
      apply var_kind_eqb_eq in Hky.
      destruct Hwf as [_ [_ [_ [Hif _]]]].
      apply itv_find_aux_In in Hfy. rewrite Forall_forall in Hif.
      pose proof (Hif _ Hfy) as Hwy. simpl in Hwy.
      destruct Hwd as [Hkds [Hwda Hwds]].
      apply ov_narrow_or_left_wf.
      * apply ov_narrow_or_left_wf; [exact Hwa | apply ov_sub_wf; assumption].
      * apply ov_add_wf; assumption.
    + destruct (var_kind_eqb (diamond_kind d) k) eqn:Hkd; [| exact Hka].
      apply var_kind_eqb_eq in Hkd.
      destruct (itv_find y st) as [vy |] eqn:Hfy; [| exact Hka].
      destruct (var_kind_eqb (ov_kind vy) k) eqn:Hky; [| exact Hka].
      apply var_kind_eqb_eq in Hky.
      destruct d as [da ds]; destruct Hwd as [Hkds _]; unfold diamond_kind in *; simpl in *.
      assert (Hks1 : ov_kind (ov_sub da vy) = k).
      { destruct da, vy; simpl in *; congruence. }
      assert (Hks2 : ov_kind (ov_add ds vy) = k).
      { destruct ds, vy; simpl in *; congruence. }
      apply ov_narrow_or_left_kind; [apply ov_narrow_or_left_kind; assumption | exact Hks2].
Qed.

Theorem oct_infer_var_interval_wf : forall x k st,
  wf_oct st ->
  wf_oct_val (oct_infer_var_interval x k st) /\
  ov_kind (oct_infer_var_interval x k st) = k.
Proof.
  intros x k st Hwf.
  unfold oct_infer_var_interval.
  apply oct_infer_var_aux_wf; [exact Hwf | | |].
  - destruct (itv_find x st) as [vx |] eqn:Hfx; [| apply ov_top_wf].
    destruct (var_kind_eqb (ov_kind vx) k) eqn:Hkx; [| apply ov_top_wf].
    destruct Hwf as [_ [_ [_ [Hif _]]]].
    apply itv_find_aux_In in Hfx. rewrite Forall_forall in Hif.
    exact (Hif _ Hfx).
  - destruct (itv_find x st) as [vx |] eqn:Hfx; [| apply ov_top_kind].
    destruct (var_kind_eqb (ov_kind vx) k) eqn:Hkx; [apply var_kind_eqb_eq; exact Hkx | apply ov_top_kind].
  - unfold oct_related_diamonds.
    rewrite Forall_forall. intros [z dz] Hin. simpl.
    eapply (proj1 (oct_related_diamonds_aux_spec x (rel_find x st) st z dz Hwf Hin)).
Qed.

Lemma oct_infer_var_aux_sound_discrete : forall x rels tacc st e,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf tacc ->
  gamma_oct_int st e ->
  IvalSpec.gamma tacc (e x) ->
  Forall (fun zd => wf_diamond (snd zd) /\ diamond_kind (snd zd) = VKInt /\
                    gamma_diamond_int (snd zd) (e x) (e (fst zd))) rels ->
  exists t, oct_infer_var_aux VKInt (OVInt tacc) rels st = OVInt t /\ IvalSpec.gamma t (e x).
Proof.
  intros x rels. induction rels as [| [y d] rest IH]; intros tacc st e Hwf Hint Hwa Hg Hga Hrels; simpl.
  - exists tacc. split; [reflexivity | exact Hga].
  - inversion Hrels as [| ? ? [Hwd [Hkd Hgd]] Hrest]; subst; simpl in *.
    rewrite Hkd. simpl.
    destruct (itv_find y st) as [vy |] eqn:Hfy.
    + pose proof (itv_find_int_only y vy st Hint Hfy) as Hky.
      destruct vy as [ty | ?]; simpl in Hky; [| discriminate].
      pose proof (itv_find_wf_int y ty st Hwf Hfy) as Hwty.
      destruct d as [[da | ?] [ds | ?]]; destruct Hwd as [? [Hwda Hwds]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hgd as [Hgda Hgds].
      destruct Hg as [Ho Hi]. pose proof (Hi y _ Hfy) as Hgy.
      assert (Hg1 : IvalSpec.gamma (IvalArith.sub da ty) (e x)).
      { replace (e x) with ((e x + e y) - e y) by lia.
        apply IvalArith.sub_sound; assumption. }
      assert (Hg2 : IvalSpec.gamma (IvalArith.add ds ty) (e x)).
      { replace (e x) with ((e x - e y) + e y) by lia.
        apply IvalArith.add_sound; assumption. }
      destruct (ov_narrow_or_left_sound_int tacc (IvalArith.sub da ty) (e x)
                  Hwa (IvalArith.sub_wf da ty Hwda Hwty) Hga Hg1) as [t1 [Hn1 Hgt1]].
      pose proof (ov_narrow_or_left_wf (OVInt tacc) (OVInt (IvalArith.sub da ty))
                    Hwa (IvalArith.sub_wf da ty Hwda Hwty)) as Hwt1.
      rewrite Hn1 in Hwt1 |- *. simpl in Hwt1.
      destruct (ov_narrow_or_left_sound_int t1 (IvalArith.add ds ty) (e x)
                  Hwt1 (IvalArith.add_wf ds ty Hwds Hwty) Hgt1 Hg2) as [t2 [Hn2 Hgt2]].
      pose proof (ov_narrow_or_left_wf (OVInt t1) (OVInt (IvalArith.add ds ty))
                    Hwt1 (IvalArith.add_wf ds ty Hwds Hwty)) as Hwt2.
      rewrite Hn2 in Hwt2 |- *. simpl in Hwt2.
      apply IH; [exact Hwf | exact Hint | exact Hwt2 | split; assumption | exact Hgt2 | exact Hrest].
    + apply IH; assumption.
Qed.

Theorem oct_infer_var_interval_sound_discrete : forall x st e,
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  exists t, oct_infer_var_interval x VKInt st = OVInt t /\ IvalSpec.gamma t (e x).
Proof.
  intros x st e Hwf Hint Hg.
  unfold oct_infer_var_interval.
  assert (Hrels : Forall (fun zd => wf_diamond (snd zd) /\ diamond_kind (snd zd) = VKInt /\
                                    gamma_diamond_int (snd zd) (e x) (e (fst zd)))
                         (oct_related_diamonds x st)).
  { rewrite Forall_forall. intros [z dz] Hin. simpl.
    eapply oct_related_diamonds_aux_sound_discrete; eassumption. }
  destruct (itv_find x st) as [vx |] eqn:Hfx.
  - pose proof (itv_find_int_only x vx st Hint Hfx) as Hkx.
    destruct vx as [tx | ?]; simpl in Hkx; [| discriminate].
    pose proof (itv_find_wf_int x tx st Hwf Hfx) as Hwtx.
    destruct Hg as [Ho Hi]. pose proof (Hi x _ Hfx) as Hgx.
    apply (oct_infer_var_aux_sound_discrete x _ tx st e Hwf Hint Hwtx (conj Ho Hi) Hgx Hrels).
  - apply (oct_infer_var_aux_sound_discrete x _ IvalSpec.top st e Hwf Hint
             IvalSpec.top_wf Hg (IvalSpec.top_sound (e x)) Hrels).
Qed.

(** ========================================================================= *)
(** Well-Formedness & Soundness Proofs: Backward Guard Reduction              *)
(** ========================================================================= *)

Lemma oct_assume_double_wf : forall x cmp c st st',
  wf_oct st ->
  oct_assume_double x cmp c st = OVal st' ->
  wf_oct st'.
Proof.
  intros x [] c st st' Hwf Heq; simpl in Heq;
    try (eapply oct_narrow_interval_wf; [exact Hwf | | exact Heq]; apply ov_range_int_wf; exact I).
  - destruct (Z.odd c); [discriminate |].
    exact (oct_narrow_interval_wf _ _ _ _ Hwf (ov_singleton_int_wf _) Heq).
  - destruct (Z.even c); [| inversion Heq; subst; exact Hwf].
    destruct (itv_find x st) as [[tx | ?] |] eqn:Hfx;
      try (inversion Heq; subst; exact Hwf).
    destruct (IvalBackward.diff_if_one tx (IvalSpec.inject_singleton (c / 2))) as [| tx'] eqn:Hd;
      [discriminate |].
    inversion Heq; subst.
    apply oct_set_interval_wf; [exact Hwf |].
    eapply IvalBackward.diff_if_one_wf; [eapply itv_find_wf_int; eassumption | exact Hd].
Qed.

Lemma oct_assume_double_sound_discrete : forall x cmp c st e,
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  eval_rel_op_Z cmp (e x + e x) c ->
  exists st', oct_assume_double x cmp c st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros x cmp c st e Hwf Hint Hg Hrel.
  assert (Hdiv2 : forall k, 2 * (k / 2) + k mod 2 = k /\ 0 <= k mod 2 < 2).
  { intro k. split; [pose proof (Z.div_mod k 2 ltac:(lia)); lia | apply Z.mod_pos_bound; lia]. }
  destruct cmp; unfold oct_assume_double; simpl in Hrel.
  - (* RLt: 2 * e x < c -> e x <= (c - 1) / 2 *)
    apply oct_narrow_interval_sound_discrete; [exact Hwf | exact Hint | apply IvalSpec.inject_range_wf; exact I | exact Hg |].
    unfold IvalSpec.inject_range, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    rewrite Z.mod_1_r. pose proof (Hdiv2 (c - 1)). lia.
  - (* RLe: 2 * e x <= c -> e x <= c / 2 *)
    apply oct_narrow_interval_sound_discrete; [exact Hwf | exact Hint | apply IvalSpec.inject_range_wf; exact I | exact Hg |].
    unfold IvalSpec.inject_range, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    rewrite Z.mod_1_r. pose proof (Hdiv2 c). lia.
  - (* RGt: 2 * e x > c -> e x >= (c + 2) / 2 *)
    apply oct_narrow_interval_sound_discrete; [exact Hwf | exact Hint | apply IvalSpec.inject_range_wf; exact I | exact Hg |].
    unfold IvalSpec.inject_range, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    rewrite Z.mod_1_r. pose proof (Hdiv2 (c + 2)). lia.
  - (* RGe: 2 * e x >= c -> e x >= (c + 1) / 2 *)
    apply oct_narrow_interval_sound_discrete; [exact Hwf | exact Hint | apply IvalSpec.inject_range_wf; exact I | exact Hg |].
    unfold IvalSpec.inject_range, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    rewrite Z.mod_1_r. pose proof (Hdiv2 (c + 1)). lia.
  - (* REq: 2 * e x = c *)
    destruct (Z.odd c) eqn:Hodd.
    + apply Z.odd_spec in Hodd. destruct Hodd as [k Hk]. lia.
    + apply oct_narrow_interval_sound_discrete; [exact Hwf | exact Hint | apply IvalSpec.inject_singleton_wf | exact Hg |].
      unfold IvalSpec.inject_singleton, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
      rewrite Z.mod_1_r. pose proof (Hdiv2 c). lia.
  - (* RNe: 2 * e x <> c *)
    destruct (Z.even c) eqn:Hev; [| exists st; split; [reflexivity | exact Hg]].
    destruct (itv_find x st) as [[tx | ?] |] eqn:Hfx;
      try (exists st; split; [reflexivity | exact Hg]).
    pose proof (itv_find_wf_int x tx st Hwf Hfx) as Hwtx.
    destruct Hg as [Ho Hi]. pose proof (Hi x _ Hfx) as Hgx.
    apply Z.even_spec in Hev. destruct Hev as [k Hk].
    assert (Hne : e x <> c / 2).
    { pose proof (Hdiv2 c). lia. }
    assert (Hgs : IvalSpec.gamma (IvalSpec.inject_singleton (c / 2)) (c / 2)).
    { apply IvalSpec.inject_singleton_sound; reflexivity. }
    pose proof (IvalBackward.backward_comp_left_sound IvalSpec.Ne tx
                  (IvalSpec.inject_singleton (c / 2)) Hwtx (IvalSpec.inject_singleton_wf (c / 2))
                  (e x) (c / 2) Hgx Hgs Hne) as [tx' [Hd Hgx']].
    simpl in Hd. rewrite Hd.
    exists (oct_set_interval x (OVInt tx') st). split; [reflexivity |].
    apply oct_set_interval_sound_discrete; [exact Hwf | split; assumption | exact Hgx'].
Qed.

Theorem oct_assume_rel_wf : forall saturate x y op_arith cmp c st st',
  wf_oct st ->
  oct_assume_rel saturate x y op_arith cmp c st = OVal st' ->
  wf_oct st'.
Proof.
  intros saturate x y op_arith cmp c st st' Hwf Heq.
  unfold oct_assume_rel in Heq.
  destruct (Z.eqb x y).
  - destruct op_arith.
    + eapply oct_assume_double_wf; eassumption.
    + destruct (eval_rel_op_Z_bool cmp 0 c); [inversion Heq; subst; exact Hwf | discriminate].
  - destruct cmp;
      try (eapply oct_add_wf; [exact Hwf | | exact Heq]; apply comparison_range_wf).
    set (cur := match op_arith with
                | OpAdd => oct_eval_add x y VKInt st
                | OpSub => oct_eval_sub x y VKInt st
                end) in Heq.
    assert (Hwcur : wf_oct_val cur).
    { subst cur. destruct op_arith;
        [exact (proj1 (oct_eval_add_wf x y VKInt st Hwf))
        | exact (proj1 (oct_eval_sub_wf x y VKInt st Hwf))]. }
    destruct cur as [t | f]; [| inversion Heq; subst; exact Hwf].
    destruct (IvalBackward.diff_if_one t (IvalSpec.inject_singleton c)) as [| t'] eqn:Hd;
      [discriminate |].
    eapply oct_add_wf; [exact Hwf | | exact Heq].
    eapply IvalBackward.diff_if_one_wf; [exact Hwcur | exact Hd].
Qed.

Theorem oct_assume_rel_sound_discrete : forall saturate x y op_arith cmp c st e,
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  eval_rel_op_Z cmp (match op_arith with OpAdd => e x + e y | OpSub => e x - e y end) c ->
  exists st', oct_assume_rel saturate x y op_arith cmp c st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros saturate x y op_arith cmp c st e Hwf Hint Hg Hrel.
  unfold oct_assume_rel.
  destruct (Z.eqb_spec x y) as [-> | Hne].
  - destruct op_arith.
    + apply oct_assume_double_sound_discrete; assumption.
    + replace (e y - e y) with 0 in Hrel by lia.
      rewrite (proj2 (eval_rel_op_Z_bool_iff cmp 0 c) Hrel).
      exists st. split; [reflexivity | exact Hg].
  - destruct cmp;
      try (apply oct_add_sound_discrete;
           [exact Hwf | exact Hint | apply comparison_range_wf | exact Hg
           | apply comparison_range_gamma; [discriminate | exact Hrel]]).
    (* RNe *)
    assert (Hcur : exists t,
              (match op_arith with
               | OpAdd => oct_eval_add x y VKInt st
               | OpSub => oct_eval_sub x y VKInt st
               end) = OVInt t /\
              IvalSpec.wf t /\
              IvalSpec.gamma t (match op_arith with OpAdd => e x + e y | OpSub => e x - e y end)).
    { destruct op_arith.
      - destruct (oct_eval_add_sound_discrete x y st e Hwf Hint Hg) as [t [Heq Hgt]].
        pose proof (proj1 (oct_eval_add_wf x y VKInt st Hwf)) as Hwt.
        rewrite Heq in Hwt. exists t. split; [exact Heq | split; assumption].
      - destruct (oct_eval_sub_sound_discrete x y st e Hwf Hint Hg) as [t [Heq Hgt]].
        pose proof (proj1 (oct_eval_sub_wf x y VKInt st Hwf)) as Hwt.
        rewrite Heq in Hwt. exists t. split; [exact Heq | split; assumption]. }
    destruct Hcur as [t [Hceq [Hwt Hgt]]].
    rewrite Hceq.
    pose proof (IvalBackward.backward_comp_left_sound IvalSpec.Ne t
                  (IvalSpec.inject_singleton c) Hwt (IvalSpec.inject_singleton_wf c)
                  _ c Hgt (proj2 (IvalSpec.inject_singleton_sound c c) eq_refl) Hrel) as [t' [Hd Hgt']].
    simpl in Hd. rewrite Hd.
    apply oct_add_sound_discrete;
      [exact Hwf | exact Hint | eapply IvalBackward.diff_if_one_wf; eassumption | exact Hg | exact Hgt'].
Qed.

Theorem oct_assume_cmp_wf : forall saturate x y cmp st st',
  wf_oct st ->
  oct_assume_cmp saturate x y cmp st = OVal st' ->
  wf_oct st'.
Proof.
  intros saturate x y cmp st st' Hwf Heq.
  eapply oct_assume_rel_wf; eassumption.
Qed.

Theorem oct_assume_cmp_sound_discrete : forall saturate x y cmp st e,
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  eval_rel_op_Z cmp (e x) (e y) ->
  exists st', oct_assume_cmp saturate x y cmp st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros saturate x y cmp st e Hwf Hint Hg Hrel.
  unfold oct_assume_cmp.
  apply oct_assume_rel_sound_discrete; [exact Hwf | exact Hint | exact Hg |].
  destruct cmp; simpl in *; lia.
Qed.

Lemma oct_reduce_from_intervals_aux_wf : forall k vx rels st st',
  wf_oct st -> wf_oct_val vx ->
  Forall (fun zd => wf_diamond (snd zd)) rels ->
  oct_reduce_from_intervals_aux k vx rels st = OVal st' ->
  wf_oct st'.
Proof.
  intros k vx rels.
  induction rels as [| [y d] rest IH]; intros st st' Hwf Hwvx Hrels Heq; simpl in Heq.
  - inversion Heq; subst; exact Hwf.
  - inversion Hrels as [| ? ? Hwd Hrest]; clear Hrels; simpl in Hwd.
    destruct (var_kind_eqb (diamond_kind d) k).
    + destruct (oct_narrow_interval y (ov_sub (d_add d) vx) st) as [| st1] eqn:Hn1; [discriminate |].
      destruct Hwd as [_ [Hwda Hwds]].
      pose proof (oct_narrow_interval_wf y _ st st1 Hwf (ov_sub_wf _ _ Hwda Hwvx) Hn1) as Hwf1.
      destruct (oct_narrow_interval y (ov_sub vx (d_sub d)) st1) as [| st2] eqn:Hn2; [discriminate |].
      pose proof (oct_narrow_interval_wf y _ st1 st2 Hwf1 (ov_sub_wf _ _ Hwvx Hwds) Hn2) as Hwf2.
      eapply IH; eassumption.
    + eapply IH; eassumption.
Qed.

Theorem oct_reduce_from_intervals_wf : forall x k st st',
  wf_oct st ->
  oct_reduce_from_intervals x k st = OVal st' ->
  wf_oct st'.
Proof.
  intros x k st st' Hwf Heq.
  unfold oct_reduce_from_intervals in Heq.
  destruct (itv_find x st) as [vx |] eqn:Hfx; [| inversion Heq; subst; exact Hwf].
  destruct (var_kind_eqb (ov_kind vx) k); [| inversion Heq; subst; exact Hwf].
  eapply oct_reduce_from_intervals_aux_wf; [exact Hwf | | | exact Heq].
  - destruct Hwf as [_ [_ [_ [Hif _]]]].
    apply itv_find_aux_In in Hfx. rewrite Forall_forall in Hif. exact (Hif _ Hfx).
  - rewrite Forall_forall. intros [z dz] Hin. simpl.
    eapply (proj1 (oct_related_diamonds_aux_spec x (rel_find x st) st z dz Hwf Hin)).
Qed.

Lemma oct_reduce_from_intervals_aux_sound_discrete : forall x tx rels st e,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf tx ->
  gamma_oct_int st e ->
  IvalSpec.gamma tx (e x) ->
  Forall (fun zd => wf_diamond (snd zd) /\ diamond_kind (snd zd) = VKInt /\
                    gamma_diamond_int (snd zd) (e x) (e (fst zd))) rels ->
  exists st',
    oct_reduce_from_intervals_aux VKInt (OVInt tx) rels st = OVal st' /\
    gamma_oct_int st' e.
Proof.
  intros x tx rels.
  induction rels as [| [y d] rest IH]; intros st e Hwf Hint Hwtx Hg Hgx Hrels; simpl.
  - exists st. split; [reflexivity | exact Hg].
  - inversion Hrels as [| ? ? [Hwd [Hkd Hgd]] Hrest]; subst; simpl in *.
    rewrite Hkd. simpl.
    destruct d as [[da | ?] [ds | ?]]; destruct Hwd as [? [Hwda Hwds]];
      unfold diamond_kind in *; simpl in *; try discriminate.
    destruct Hgd as [Hgda Hgds].
    assert (Hgy1 : IvalSpec.gamma (IvalArith.sub da tx) (e y)).
    { replace (e y) with ((e x + e y) - e x) by lia.
      apply IvalArith.sub_sound; assumption. }
    assert (Hgy2 : IvalSpec.gamma (IvalArith.sub tx ds) (e y)).
    { replace (e y) with (e x - (e x - e y)) by lia.
      apply IvalArith.sub_sound; assumption. }
    destruct (oct_narrow_interval_sound_discrete y (IvalArith.sub da tx) st e
                Hwf Hint (IvalArith.sub_wf da tx Hwda Hwtx) Hg Hgy1) as [st1 [Hn1 Hg1]].
    rewrite Hn1.
    pose proof (oct_narrow_interval_wf y (OVInt (IvalArith.sub da tx)) st st1 Hwf (IvalArith.sub_wf da tx Hwda Hwtx) Hn1) as Hwf1.
    pose proof (oct_narrow_interval_int_only y _ st st1 Hint Hn1) as Hint1.
    destruct (oct_narrow_interval_sound_discrete y (IvalArith.sub tx ds) st1 e
                Hwf1 Hint1 (IvalArith.sub_wf tx ds Hwtx Hwds) Hg1 Hgy2) as [st2 [Hn2 Hg2]].
    rewrite Hn2.
    pose proof (oct_narrow_interval_wf y (OVInt (IvalArith.sub tx ds)) st1 st2 Hwf1 (IvalArith.sub_wf tx ds Hwtx Hwds) Hn2) as Hwf2.
    pose proof (oct_narrow_interval_int_only y _ st1 st2 Hint1 Hn2) as Hint2.
    apply IH; assumption.
Qed.

Theorem oct_reduce_from_intervals_sound_discrete : forall x st e,
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  exists st', oct_reduce_from_intervals x VKInt st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros x st e Hwf Hint Hg.
  unfold oct_reduce_from_intervals.
  destruct (itv_find x st) as [vx |] eqn:Hfx; [| exists st; split; [reflexivity | exact Hg]].
  pose proof (itv_find_int_only x vx st Hint Hfx) as Hkx.
  destruct vx as [tx | ?]; simpl in Hkx; [| discriminate].
  pose proof (itv_find_wf_int x tx st Hwf Hfx) as Hwtx.
  destruct Hg as [Ho Hi]. pose proof (Hi x _ Hfx) as Hgx.
  apply (oct_reduce_from_intervals_aux_sound_discrete x tx _ st e Hwf Hint Hwtx (conj Ho Hi) Hgx).
  rewrite Forall_forall. intros [z dz] Hin. simpl.
  eapply oct_related_diamonds_aux_sound_discrete; [exact Hwf | exact Hint | split; assumption | exact Hin].
Qed.

(** ========================================================================= *)
(** Well-Formedness & Soundness Proofs: Assignments                           *)
(** ========================================================================= *)

Theorem oct_assign_unknown_wf : forall x st,
  wf_oct st -> wf_oct (oct_assign_unknown x st).
Proof.
  intros x st Hwf. apply oct_forget_var_wf; exact Hwf.
Qed.

Theorem oct_assign_unknown_sound_discrete : forall x st e z,
  wf_oct st ->
  gamma_oct_int st e ->
  gamma_oct_int (oct_assign_unknown x st) (env_update_Z e x z).
Proof.
  intros x st e z Hwf Hg.
  apply oct_forget_var_sound_discrete; assumption.
Qed.

Theorem oct_assign_unknown_sound : forall x st e c,
  wf_oct st ->
  gamma_oct st e ->
  gamma_oct (oct_assign_unknown x st) (env_update e x c).
Proof.
  intros x st e c Hwf Hg.
  apply oct_forget_var_sound; assumption.
Qed.

Theorem oct_assign_const_wf : forall x c st,
  wf_oct st -> wf_oct_val c -> wf_oct (oct_assign_const x c st).
Proof.
  intros x c st Hwf Hwc.
  unfold oct_assign_const.
  apply oct_set_interval_wf; [apply oct_forget_var_wf; exact Hwf | exact Hwc].
Qed.

Theorem oct_assign_const_sound_discrete : forall x t st e z,
  wf_oct st ->
  gamma_oct_int st e ->
  IvalSpec.gamma t z ->
  gamma_oct_int (oct_assign_const x (OVInt t) st) (env_update_Z e x z).
Proof.
  intros x t st e z Hwf Hg Htz.
  unfold oct_assign_const.
  apply oct_set_interval_sound_discrete.
  - apply oct_forget_var_wf; exact Hwf.
  - apply oct_forget_var_sound_discrete; assumption.
  - unfold env_update_Z. rewrite Z.eqb_refl. exact Htz.
Qed.

Theorem oct_assign_const_sound : forall x c st e cv,
  wf_oct st -> wf_oct_val c ->
  gamma_oct st e ->
  gamma_oct_val c cv ->
  gamma_oct (oct_assign_const x c st) (env_update e x cv).
Proof.
  intros x c st e cv Hwf Hwc Hg Hcv.
  unfold oct_assign_const.
  apply oct_set_interval_sound.
  - apply oct_forget_var_wf; exact Hwf.
  - apply oct_forget_var_sound; assumption.
  - unfold env_update. rewrite Z.eqb_refl. exact Hcv.
Qed.

Lemma diamond_self_shift_wf : forall is_fst neg_x delta d,
  wf_diamond d -> wf_oct_val delta ->
  wf_diamond (diamond_self_shift is_fst neg_x delta d).
Proof.
  intros is_fst neg_x delta d Hwd Hwdel.
  unfold diamond_self_shift.
  destruct (var_kind_eqb (diamond_kind d) (ov_kind delta)) eqn:Hk;
    [| apply diamond_top_wf].
  apply var_kind_eqb_eq in Hk.
  destruct Hwd as [Hkd [Hwda Hwds]].
  destruct d as [[da | fa] [ds | fs]]; destruct delta as [td | fd];
    unfold diamond_kind in *; simpl in Hk, Hkd; try discriminate;
    destruct is_fst, neg_x; (split; [reflexivity | split]);
    repeat (apply ov_sub_wf || apply ov_add_wf || apply ov_neg_wf || assumption).
Qed.

Lemma map_oct_self_shift_sorted : forall x neg_x delta l,
  oct_entries_sorted l ->
  oct_entries_sorted (map (oct_self_shift_entry x neg_x delta) l).
Proof.
  intros x neg_x delta l.
  induction l as [| e es IH]; intro Hs; simpl in *; [exact I |].
  destruct es as [| e2 es']; simpl in *; [exact I |].
  destruct Hs as [Hlt Hs'].
  split.
  - unfold oct_self_shift_entry.
    destruct (Z.eqb (vp_fst (oe_pair e)) x);
      destruct (Z.eqb (vp_snd (oe_pair e)) x);
      destruct (Z.eqb (vp_fst (oe_pair e2)) x);
      destruct (Z.eqb (vp_snd (oe_pair e2)) x); exact Hlt.
  - apply IH; exact Hs'.
Qed.

Lemma oct_self_shift_entry_pair : forall x neg_x delta e,
  (oct_self_shift_entry x neg_x delta e).(oe_pair) = e.(oe_pair).
Proof.
  intros x neg_x delta e. unfold oct_self_shift_entry.
  destruct (Z.eqb (vp_fst (oe_pair e)) x); [reflexivity |].
  destruct (Z.eqb (vp_snd (oe_pair e)) x); reflexivity.
Qed.

Lemma oct_find_map_self_shift : forall x neg_x delta l p,
  oct_find_aux p (map (oct_self_shift_entry x neg_x delta) l) =
  match oct_find_aux p l with
  | None => None
  | Some d =>
      Some (if Z.eqb p.(vp_fst) x then diamond_self_shift true neg_x delta d
            else if Z.eqb p.(vp_snd) x then diamond_self_shift false neg_x delta d
            else d)
  end.
Proof.
  intros x neg_x delta l p.
  induction l as [| [p0 d0] es IH]; simpl; [reflexivity |].
  rewrite oct_self_shift_entry_pair; simpl.
  destruct (pair_compare p p0) eqn:Hc; [| reflexivity | exact IH].
  apply pair_compare_eq in Hc; subst p0.
  unfold oct_self_shift_entry; simpl.
  destruct (Z.eqb (vp_fst p) x); [reflexivity |].
  destruct (Z.eqb (vp_snd p) x); reflexivity.
Qed.

Theorem oct_assign_self_shift_wf : forall x neg_x delta st,
  wf_oct st -> wf_oct_val delta ->
  wf_oct (oct_assign_self_shift x neg_x delta st).
Proof.
  intros x neg_x delta st Hwf Hwdel.
  assert (Hwf_octs : wf_oct (mk_oct_state (map (oct_self_shift_entry x neg_x delta) st.(os_octs))
                                          st.(os_itvs) st.(os_rels) st.(os_deps))).
  { destruct Hwf as [Hos [Hof [His [Hif [Hrs [Hrf [Hds Hdf]]]]]]].
    unfold wf_oct; simpl. repeat split; try assumption.
    - apply map_oct_self_shift_sorted; exact Hos.
    - rewrite Forall_forall in *. intros e' Hin.
      apply in_map_iff in Hin. destruct Hin as [e [<- Hine]].
      destruct (Hof e Hine) as [Hwp [Hwd [Hm1 Hm2]]].
      rewrite oct_self_shift_entry_pair.
      split; [exact Hwp | split; [| split; assumption]].
      unfold oct_self_shift_entry; simpl.
      destruct (Z.eqb (vp_fst (oe_pair e)) x); [apply diamond_self_shift_wf; assumption |].
      destruct (Z.eqb (vp_snd (oe_pair e)) x); [apply diamond_self_shift_wf; assumption | exact Hwd]. }
  unfold oct_assign_self_shift.
  destruct (itv_find x st) as [vx |] eqn:Hfx; [| exact Hwf_octs].
  destruct (var_kind_eqb (ov_kind vx) (ov_kind delta)).
  - apply oct_set_interval_wf; [exact Hwf_octs |].
    destruct Hwf as [_ [_ [_ [Hif _]]]].
    apply itv_find_aux_In in Hfx. rewrite Forall_forall in Hif.
    pose proof (Hif _ Hfx) as Hwvx. simpl in Hwvx.
    destruct neg_x; [apply ov_sub_wf; [apply ov_neg_wf; exact Hwvx | exact Hwdel]
                    | apply ov_sub_wf; assumption].
  - destruct Hwf_octs as [Hos [Hof [His [Hif [Hrs [Hrf [Hds Hdf]]]]]]].
    unfold wf_oct in *; simpl in *. repeat split; try assumption.
    + apply itv_remove_sorted; exact His.
    + rewrite Forall_forall in *. intros e Hin. apply Hif. eapply itv_remove_In; exact Hin.
Qed.

Theorem oct_assign_self_shift_sound_discrete : forall x (neg_x : bool) td st e dval,
  wf_oct st -> int_only_oct st -> IvalSpec.wf td ->
  gamma_oct_int st e ->
  IvalSpec.gamma td dval ->
  let x' := (if neg_x then - e x else e x) - dval in
  gamma_oct_int (oct_assign_self_shift x neg_x (OVInt td) st) (env_update_Z e x x').
Proof.
  intros x neg_x td st e dval Hwf Hint Hwtd Hg Hgd x'.
  assert (Hbase : gamma_oct_int
                    (mk_oct_state (map (oct_self_shift_entry x neg_x (OVInt td)) st.(os_octs))
                                  (itv_remove x st.(os_itvs)) st.(os_rels) st.(os_deps))
                    (env_update_Z e x x')).
  { destruct Hwf as [Hos [Hof [His [Hif _]]]].
    destruct Hg as [Ho Hi].
    unfold gamma_oct_int, oct_find, itv_find; simpl. split.
    - intros p d' Hf. rewrite oct_find_map_self_shift in Hf.
      destruct (oct_find_aux p (os_octs st)) as [d0 |] eqn:Hf0; [| discriminate].
      inversion Hf; subst d'.
      apply oct_find_aux_In in Hf0 as Hin0.
      rewrite Forall_forall in Hof. destruct (Hof _ Hin0) as [Hwp [Hwd0 _]].
      pose proof (oct_find_int_only p d0 st Hint Hf0) as Hkd0.
      destruct d0 as [[da | ?] [ds | ?]]; destruct Hwd0 as [? [Hwda Hwds]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      pose proof (Ho p _ Hf0) as [Hgda Hgds].
      unfold env_update_Z, wf_pair in *.
      destruct (Z.eqb_spec (vp_fst p) x) as [Hfst | Hnfst].
      + assert (Hsnd : Z.eqb (vp_snd p) x = false) by (apply Z.eqb_neq; lia).
        rewrite Hsnd. subst x'. rewrite <- Hfst. unfold diamond_self_shift; simpl.
        destruct neg_x; unfold gamma_diamond_int; simpl; split.
        * replace (- e (vp_fst p) - dval + e (vp_snd p))
            with (- (e (vp_fst p) - e (vp_snd p)) - dval) by lia.
          apply IvalArith.sub_sound; [apply IvalArith.neg_wf; exact Hwds | exact Hwtd | | exact Hgd].
          apply IvalArith.neg_sound; assumption.
        * replace (- e (vp_fst p) - dval - e (vp_snd p))
            with (- (e (vp_fst p) + e (vp_snd p)) - dval) by lia.
          apply IvalArith.sub_sound; [apply IvalArith.neg_wf; exact Hwda | exact Hwtd | | exact Hgd].
          apply IvalArith.neg_sound; assumption.
        * replace (e (vp_fst p) - dval + e (vp_snd p))
            with ((e (vp_fst p) + e (vp_snd p)) - dval) by lia.
          apply IvalArith.sub_sound; assumption.
        * replace (e (vp_fst p) - dval - e (vp_snd p))
            with ((e (vp_fst p) - e (vp_snd p)) - dval) by lia.
          apply IvalArith.sub_sound; assumption.
      + destruct (Z.eqb_spec (vp_snd p) x) as [Hsnd | Hnsnd].
        * subst x'. rewrite <- Hsnd. unfold diamond_self_shift; simpl.
          destruct neg_x; unfold gamma_diamond_int; simpl; split.
          -- replace (e (vp_fst p) + (- e (vp_snd p) - dval))
               with ((e (vp_fst p) - e (vp_snd p)) - dval) by lia.
             apply IvalArith.sub_sound; assumption.
          -- replace (e (vp_fst p) - (- e (vp_snd p) - dval))
               with ((e (vp_fst p) + e (vp_snd p)) + dval) by lia.
             apply IvalArith.add_sound; assumption.
          -- replace (e (vp_fst p) + (e (vp_snd p) - dval))
               with ((e (vp_fst p) + e (vp_snd p)) - dval) by lia.
             apply IvalArith.sub_sound; assumption.
          -- replace (e (vp_fst p) - (e (vp_snd p) - dval))
               with ((e (vp_fst p) - e (vp_snd p)) + dval) by lia.
             apply IvalArith.add_sound; assumption.
        * split; assumption.
    - intros v ov Hf. rewrite itv_find_remove in Hf by exact His.
      unfold env_update_Z. destruct (Z.eqb v x); [discriminate | exact (Hi v ov Hf)]. }
  unfold oct_assign_self_shift.
  destruct (itv_find x st) as [vx |] eqn:Hfx.
  - pose proof (itv_find_int_only x vx st Hint Hfx) as Hkx.
    destruct vx as [tx | ?]; simpl in Hkx; [| discriminate].
    pose proof (itv_find_wf_int x tx st Hwf Hfx) as Hwtx.
    destruct Hg as [_ Hi]. pose proof (Hi x _ Hfx) as Hgx.
    destruct Hbase as [Hbo Hbi].
    destruct Hwf as [_ [_ [His _]]].
    unfold oct_set_interval, gamma_oct_int, oct_find, itv_find in *; simpl in *.
    split; [exact Hbo |].
    intros w ov Hf.
    destruct neg_x; simpl in Hf.
    + destruct (itv_is_top (IvalArith.sub (IvalArith.neg tx) td)).
      * rewrite itv_find_remove in Hf by exact His.
        destruct (Z.eqb w x) eqn:Hwx; [discriminate |].
        unfold env_update_Z; rewrite Hwx. exact (Hi w ov Hf).
      * rewrite itv_find_insert in Hf by exact His.
        destruct (Z.eqb_spec w x) as [-> | Hne].
        -- inversion Hf; subst ov. unfold env_update_Z. rewrite Z.eqb_refl.
           subst x'. apply IvalArith.sub_sound;
             [apply IvalArith.neg_wf; exact Hwtx | exact Hwtd | apply IvalArith.neg_sound; assumption | exact Hgd].
        -- unfold env_update_Z. rewrite (proj2 (Z.eqb_neq w x) Hne). exact (Hi w ov Hf).
    + destruct (itv_is_top (IvalArith.sub tx td)).
      * rewrite itv_find_remove in Hf by exact His.
        destruct (Z.eqb w x) eqn:Hwx; [discriminate |].
        unfold env_update_Z; rewrite Hwx. exact (Hi w ov Hf).
      * rewrite itv_find_insert in Hf by exact His.
        destruct (Z.eqb_spec w x) as [-> | Hne].
        -- inversion Hf; subst ov. unfold env_update_Z. rewrite Z.eqb_refl.
           subst x'. apply IvalArith.sub_sound; assumption.
        -- unfold env_update_Z. rewrite (proj2 (Z.eqb_neq w x) Hne). exact (Hi w ov Hf).
  - destruct Hbase as [Hbo _].
    destruct Hg as [_ Hi].
    unfold gamma_oct_int, oct_find, itv_find in *; simpl in *.
    split; [exact Hbo |].
    intros w ov Hf.
    unfold env_update_Z. destruct (Z.eqb_spec w x) as [-> | Hne].
    + rewrite Hfx in Hf; discriminate.
    + exact (Hi w ov Hf).
Qed.

Theorem oct_assign_copy_offset_wf : forall saturate x y neg_y c st st',
  wf_oct st -> wf_oct_val c ->
  oct_assign_copy_offset saturate x y neg_y c st = OVal st' ->
  wf_oct st'.
Proof.
  intros saturate x y neg_y c st st' Hwf Hwc Heq.
  unfold oct_assign_copy_offset in Heq.
  destruct (Z.eqb x y).
  - inversion Heq; subst.
    apply oct_assign_self_shift_wf; [exact Hwf | apply ov_neg_wf; exact Hwc].
  - set (st1 := oct_forget_var x st) in Heq.
    assert (Hwf1 : wf_oct st1) by (apply oct_forget_var_wf; exact Hwf).
    set (st2 := match itv_find y st with
                | Some vy =>
                    if var_kind_eqb (ov_kind vy) (ov_kind c) then
                      let vx := if neg_y then ov_add (ov_neg vy) c else ov_add vy c in
                      oct_set_interval x vx st1
                    else st1
                | None => st1
                end) in Heq.
    assert (Hwf2 : wf_oct st2).
    { subst st2.
      destruct (itv_find y st) as [vy |] eqn:Hfy; [| exact Hwf1].
      destruct (var_kind_eqb (ov_kind vy) (ov_kind c)); [| exact Hwf1].
      destruct Hwf as [_ [_ [_ [Hif _]]]].
      apply itv_find_aux_In in Hfy. rewrite Forall_forall in Hif.
      pose proof (Hif _ Hfy) as Hwy. simpl in Hwy.
      apply oct_set_interval_wf; [exact Hwf1 |].
      destruct neg_y; [apply ov_add_wf; [apply ov_neg_wf; exact Hwy | exact Hwc]
                      | apply ov_add_wf; assumption]. }
    eapply oct_add_wf; [exact Hwf2 | exact Hwc | exact Heq].
Qed.

Theorem oct_assign_copy_offset_sound_discrete : forall saturate x y (neg_y : bool) tc st e cval,
  wf_oct st -> int_only_oct st -> IvalSpec.wf tc ->
  gamma_oct_int st e ->
  IvalSpec.gamma tc cval ->
  let x' := (if neg_y then - e y else e y) + cval in
  exists st',
    oct_assign_copy_offset saturate x y neg_y (OVInt tc) st = OVal st' /\
    gamma_oct_int st' (env_update_Z e x x').
Proof.
  intros saturate x y neg_y tc st e cval Hwf Hint Hwtc Hg Hgc x'.
  unfold oct_assign_copy_offset.
  destruct (Z.eqb_spec x y) as [-> | Hne].
  - eexists. split; [reflexivity |].
    pose proof (oct_assign_self_shift_sound_discrete y neg_y (IvalArith.neg tc) st e (- cval)
                  Hwf Hint (IvalArith.neg_wf tc Hwtc) Hg
                  (IvalArith.neg_sound tc Hwtc cval Hgc)) as Hs.
    replace ((if neg_y then - e y else e y) - - cval) with x' in Hs by (subst x'; destruct neg_y; lia).
    exact Hs.
  - set (st1 := oct_forget_var x st).
    assert (Hwf1 : wf_oct st1) by (apply oct_forget_var_wf; exact Hwf).
    assert (Hint1 : int_only_oct st1) by (apply oct_forget_var_int_only; exact Hint).
    assert (Hg1 : gamma_oct_int st1 (env_update_Z e x x'))
      by (apply oct_forget_var_sound_discrete; assumption).
    set (st2 := match itv_find y st with
                | Some vy =>
                    if var_kind_eqb (ov_kind vy) (ov_kind (OVInt tc)) then
                      let vx := if neg_y then ov_add (ov_neg vy) (OVInt tc) else ov_add vy (OVInt tc) in
                      oct_set_interval x vx st1
                    else st1
                | None => st1
                end).
    assert (Hst2 : wf_oct st2 /\ int_only_oct st2 /\ gamma_oct_int st2 (env_update_Z e x x')).
    { subst st2.
      destruct (itv_find y st) as [vy |] eqn:Hfy; [| split; [exact Hwf1 | split; [exact Hint1 | exact Hg1]]].
      pose proof (itv_find_int_only y vy st Hint Hfy) as Hky.
      destruct vy as [ty | ?]; simpl in Hky; [| discriminate].
      pose proof (itv_find_wf_int y ty st Hwf Hfy) as Hwty.
      destruct Hg as [_ Hi]. pose proof (Hi y _ Hfy) as Hgy.
      set (tx := if neg_y then IvalArith.add (IvalArith.neg ty) tc else IvalArith.add ty tc).
      assert (Hwtx : IvalSpec.wf tx).
      { subst tx; destruct neg_y;
          [apply IvalArith.add_wf; [apply IvalArith.neg_wf; exact Hwty | exact Hwtc]
          | apply IvalArith.add_wf; assumption]. }
      assert (Hgtx : IvalSpec.gamma tx (env_update_Z e x x' x)).
      { unfold env_update_Z. rewrite Z.eqb_refl. subst tx x'.
        destruct neg_y;
          [apply IvalArith.add_sound; [apply IvalArith.neg_wf; exact Hwty | exact Hwtc | apply IvalArith.neg_sound; assumption | exact Hgc]
          | apply IvalArith.add_sound; assumption]. }
      assert (Hvx_eq : (if neg_y then OVInt (IvalArith.add (IvalArith.neg ty) tc)
                        else OVInt (IvalArith.add ty tc)) = OVInt tx)
        by (destruct neg_y; reflexivity).
      simpl. rewrite Hvx_eq.
      split; [| split].
      - apply oct_set_interval_wf; [exact Hwf1 | exact Hwtx].
      - apply oct_set_interval_int_only; exact Hint1.
      - apply oct_set_interval_sound_discrete; assumption. }
    destruct Hst2 as [Hwf2 [Hint2 Hg2]].
    apply oct_add_sound_discrete; [exact Hwf2 | exact Hint2 | exact Hwtc | exact Hg2 |].
    unfold env_update_Z. rewrite Z.eqb_refl.
    rewrite (proj2 (Z.eqb_neq y x) ltac:(lia)).
    subst x'. destruct neg_y.
    + replace (- e y + cval + e y) with cval by lia. exact Hgc.
    + replace (e y + cval - e y) with cval by lia. exact Hgc.
Qed.

Lemma z_cast_identity_in_bounds : forall bits signed v,
  1 <= bits ->
  int_min_bound bits signed <= v <= int_max_bound bits signed ->
  IvalSpec.z_cast bits signed v = v.
Proof.
  intros bits signed v Hbits [Hlo Hhi].
  unfold int_min_bound, int_max_bound, IvalSpec.z_cast in *.
  assert (Hpos : 0 < Z.pow 2 (bits - 1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hfac : Z.pow 2 bits = 2 * Z.pow 2 (bits - 1)).
  { replace bits with (Z.succ (bits - 1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. reflexivity. }
  destruct signed.
  - rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. reflexivity.
Qed.

Theorem oct_assign_int_checked_wf : forall saturate bits signed x y neg_y c st st',
  wf_oct st ->
  oct_assign_int_checked saturate bits signed x y neg_y c st = OVal st' ->
  wf_oct st'.
Proof.
  intros saturate bits signed x y neg_y c st st' Hwf Heq.
  unfold oct_assign_int_checked in Heq.
  set (res_itv := match itv_find y st with
                  | Some (OVInt ty) =>
                      if neg_y then IvalArith.add_singleton_int c (IvalArith.neg ty)
                      else IvalArith.add_singleton_int c ty
                  | _ => IvalSpec.top
                  end) in Heq.
  assert (Hwres : IvalSpec.wf res_itv).
  { subst res_itv.
    destruct (itv_find y st) as [[ty | ?] |] eqn:Hfy; try apply IvalSpec.top_wf.
    pose proof (itv_find_wf_int y ty st Hwf Hfy) as Hwty.
    destruct neg_y; [apply IvalArith.add_singleton_int_wf; apply IvalArith.neg_wf; exact Hwty
                    | apply IvalArith.add_singleton_int_wf; exact Hwty]. }
  destruct (itv_fits_bounds bits signed res_itv).
  - eapply oct_assign_copy_offset_wf; [exact Hwf | apply ov_singleton_int_wf | exact Heq].
  - inversion Heq; subst.
    apply oct_assign_const_wf; [exact Hwf |].
    destruct (Z.leb_spec 1 bits) as [Hb | _]; [| apply IvalSpec.top_wf].
    simpl. apply IvalArith.cast_wf; assumption.
Qed.

Theorem oct_assign_int_checked_sound_discrete : forall saturate bits signed x y (neg_y : bool) c st e,
  1 <= bits ->
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  let v_math := (if neg_y then - e y else e y) + c in
  let v_c99 := IvalSpec.z_cast bits signed v_math in
  exists st',
    oct_assign_int_checked saturate bits signed x y neg_y c st = OVal st' /\
    gamma_oct_int st' (env_update_Z e x v_c99).
Proof.
  intros saturate bits signed x y neg_y c st e Hbits Hwf Hint Hg v_math v_c99.
  unfold oct_assign_int_checked.
  set (res_itv := match itv_find y st with
                  | Some (OVInt ty) =>
                      if neg_y then IvalArith.add_singleton_int c (IvalArith.neg ty)
                      else IvalArith.add_singleton_int c ty
                  | _ => IvalSpec.top
                  end).
  assert (Hres : IvalSpec.wf res_itv /\ IvalSpec.gamma res_itv v_math).
  { subst res_itv v_math.
    destruct (itv_find y st) as [[ty | ?] |] eqn:Hfy;
      try (split; [apply IvalSpec.top_wf | apply IvalSpec.top_sound]).
    pose proof (itv_find_wf_int y ty st Hwf Hfy) as Hwty.
    destruct Hg as [_ Hi]. pose proof (Hi y _ Hfy) as Hgy.
    destruct neg_y.
    - split; [apply IvalArith.add_singleton_int_wf; apply IvalArith.neg_wf; exact Hwty |].
      replace (- e y + c) with (c + - e y) by lia.
      apply IvalArith.add_singleton_int_sound; [apply IvalArith.neg_wf; exact Hwty |].
      apply IvalArith.neg_sound; assumption.
    - split; [apply IvalArith.add_singleton_int_wf; exact Hwty |].
      replace (e y + c) with (c + e y) by lia.
      apply IvalArith.add_singleton_int_sound; assumption. }
  destruct Hres as [Hwres Hgres].
  destruct (itv_fits_bounds bits signed res_itv) eqn:Hfits.
  - unfold itv_fits_bounds in Hfits.
    rewrite andb_true_iff in Hfits. destruct Hfits as [_ Hbm].
    destruct (IvalSpec.min res_itv) as [lo |] eqn:Hlo;
      destruct (IvalSpec.max res_itv) as [hi |] eqn:Hhi; try discriminate.
    rewrite andb_true_iff, !Z.leb_le in Hbm. destruct Hbm as [Hmin Hmax].
    destruct Hgres as [Hvglo [Hvghi _]].
    rewrite Hlo in Hvglo; rewrite Hhi in Hvghi; simpl in Hvglo, Hvghi.
    assert (Hvc : v_c99 = v_math).
    { subst v_c99. apply z_cast_identity_in_bounds; [exact Hbits | lia]. }
    rewrite Hvc.
    apply oct_assign_copy_offset_sound_discrete;
      [exact Hwf | exact Hint | apply IvalSpec.inject_singleton_wf | exact Hg | apply IvalSpec.inject_singleton_sound; reflexivity].
  - destruct (Z.leb_spec 1 bits) as [_ | Hbad]; [| lia].
    eexists. split; [reflexivity |].
    apply oct_assign_const_sound_discrete; [exact Hwf | exact Hg |].
    apply IvalArith.cast_sound; assumption.
Qed.
