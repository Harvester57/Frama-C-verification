From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptSet.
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
  intros v t st Hwf Hf.
  exact (wf_oct_itv_inv st v (OVInt t) Hwf Hf).
Qed.

Lemma oct_find_wf : forall p d st,
  wf_oct st -> oct_find p st = Some d -> wf_diamond d.
Proof.
  intros p d st Hwf Hf.
  destruct (wf_oct_find_inv st p d Hwf Hf) as [_ [Hwd _]]. exact Hwd.
Qed.

Lemma oct_find_int_only : forall p d st,
  int_only_oct st -> oct_find p st = Some d -> diamond_kind d = VKInt.
Proof.
  intros p d st [Ho _] Hf.
  exact (Ho p d Hf).
Qed.

Lemma itv_find_int_only : forall v ov st,
  int_only_oct st -> itv_find v st = Some ov -> ov_kind ov = VKInt.
Proof.
  intros v ov st [_ Hi] Hf.
  exact (Hi v ov Hf).
Qed.

Lemma oct_set_interval_hc_int_only : forall hc v t st,
  wf_oct_hc_hooks hc ->
  wf_oct st ->
  int_only_oct st ->
  int_only_oct (oct_set_interval_hc hc v (OVInt t) st).
Proof.
  intros hc v t st Hhc Hwf [Ho Hi].
  split.
  - intros p d Hf. exact (Ho p d Hf).
  - intros w ov Hf.
    rewrite itv_find_set_interval_hc in Hf by assumption.
    destruct (Z.eqb w v).
    + destruct (ov_is_top (OVInt t)); [discriminate | inversion Hf; reflexivity].
    + exact (Hi w ov Hf).
Qed.

Lemma oct_set_interval_int_only : forall v t st,
  wf_oct st ->
  int_only_oct st ->
  int_only_oct (oct_set_interval v (OVInt t) st).
Proof.
  intros v t st Hwf Hint.
  apply oct_set_interval_hc_int_only; [exact oct_hc_default_wf | exact Hwf | exact Hint].
Qed.

Lemma oct_set_interval_hc_sound_discrete : forall hc v t st e,
  wf_oct_hc_hooks hc ->
  wf_oct st ->
  gamma_oct_int st e ->
  IvalSpec.gamma t (e v) ->
  gamma_oct_int (oct_set_interval_hc hc v (OVInt t) st) e.
Proof.
  intros hc v t st e Hhc Hwf [Ho Hi] Ht.
  split; [exact Ho |].
  intros w ov Hf.
  rewrite itv_find_set_interval_hc in Hf by assumption.
  destruct (Z.eqb_spec w v) as [-> | Hne].
  - destruct (ov_is_top (OVInt t)); [discriminate | inversion Hf; subst; exact Ht].
  - exact (Hi w ov Hf).
Qed.

Lemma oct_set_interval_sound_discrete : forall v t st e,
  wf_oct st ->
  gamma_oct_int st e ->
  IvalSpec.gamma t (e v) ->
  gamma_oct_int (oct_set_interval v (OVInt t) st) e.
Proof.
  intros v t st e.
  apply oct_set_interval_hc_sound_discrete. exact oct_hc_default_wf.
Qed.

Lemma oct_narrow_interval_hc_int_only : forall hc v t st st',
  wf_oct_hc_hooks hc ->
  wf_oct st ->
  int_only_oct st ->
  oct_narrow_interval_hc hc v (OVInt t) st = OVal st' ->
  int_only_oct st'.
Proof.
  intros hc v t st st' Hhc Hwf Hint Heq.
  unfold oct_narrow_interval_hc in Heq.
  destruct (itv_find v st) as [ov0 |] eqn:Hf.
  - destruct (hc_val_eq_ov hc ov0 (OVInt t)); [inversion Heq; subst; exact Hint |].
    destruct ov0 as [t0 | f0]; simpl in Heq; [| discriminate].
    destruct (IvalLattice.narrow t0 t) as [| t'] eqn:Hn; [discriminate |].
    inversion Heq; subst. apply oct_set_interval_hc_int_only; assumption.
  - inversion Heq; subst. apply oct_set_interval_hc_int_only; assumption.
Qed.

Lemma oct_narrow_interval_int_only : forall v t st st',
  wf_oct st ->
  int_only_oct st ->
  oct_narrow_interval v (OVInt t) st = OVal st' ->
  int_only_oct st'.
Proof.
  intros v t st st'. apply oct_narrow_interval_hc_int_only. exact oct_hc_default_wf.
Qed.

Lemma oct_narrow_interval_hc_sound_discrete : forall hc v t st e,
  wf_oct_hc_hooks hc ->
  wf_oct st -> int_only_oct st -> IvalSpec.wf t ->
  gamma_oct_int st e ->
  IvalSpec.gamma t (e v) ->
  exists st', oct_narrow_interval_hc hc v (OVInt t) st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros hc v t st e Hhc Hwf Hint Ht Hg Htv.
  unfold oct_narrow_interval_hc.
  destruct (itv_find v st) as [ov0 |] eqn:Hf.
  - destruct (hc_val_eq_ov hc ov0 (OVInt t)); [exists st; split; [reflexivity | exact Hg] |].
    pose proof (itv_find_int_only v ov0 st Hint Hf) as Hk.
    destruct ov0 as [t0 | f0]; simpl in Hk; [| discriminate].
    pose proof (itv_find_wf_int v t0 st Hwf Hf) as Hwt0.
    destruct Hg as [Ho Hi].
    pose proof (Hi v (OVInt t0) Hf) as Ht0v.
    pose proof (IvalLattice.narrow_sound t0 t Hwt0 Ht (e v) Ht0v Htv) as [t' [Hn Ht'v]].
    unfold ov_narrow. rewrite Hn.
    exists (oct_set_interval_hc hc v (OVInt t') st). split; [reflexivity |].
    apply oct_set_interval_hc_sound_discrete; [exact Hhc | exact Hwf | split; assumption | exact Ht'v].
  - exists (oct_set_interval_hc hc v (OVInt t) st). split; [reflexivity |].
    apply oct_set_interval_hc_sound_discrete; assumption.
Qed.

Lemma oct_narrow_interval_sound_discrete : forall v t st e,
  wf_oct st -> int_only_oct st -> IvalSpec.wf t ->
  gamma_oct_int st e ->
  IvalSpec.gamma t (e v) ->
  exists st', oct_narrow_interval v (OVInt t) st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros v t st e. apply oct_narrow_interval_hc_sound_discrete. exact oct_hc_default_wf.
Qed.

Lemma oct_forget_var_hc_int_only : forall hc x st,
  wf_oct_hc_hooks hc -> wf_oct st ->
  int_only_oct st -> int_only_oct (oct_forget_var_hc hc x st).
Proof.
  intros hc x st Hhc Hwf [Ho Hi].
  destruct (oct_forget_var_hc_spec hc x st Hhc Hwf) as [_ [Hfo [Hfi _]]].
  split.
  - intros p d Hf. rewrite Hfo in Hf.
    destruct (Z.eqb (vp_fst p) x || Z.eqb (vp_snd p) x); [discriminate | exact (Ho p d Hf)].
  - intros v ov Hf. rewrite Hfi in Hf.
    destruct (Z.eqb v x); [discriminate | exact (Hi v ov Hf)].
Qed.

Lemma oct_forget_var_int_only : forall x st,
  wf_oct st -> int_only_oct st -> int_only_oct (oct_forget_var x st).
Proof.
  intros x st. apply oct_forget_var_hc_int_only. exact oct_hc_default_wf.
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

Lemma oct_add_diamond_nosat_hc_sound_discrete : forall hc p a s st e,
  wf_oct_hc_hooks hc ->
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf a -> IvalSpec.wf s ->
  gamma_oct_int st e ->
  gamma_diamond_int (mk_diamond (OVInt a) (OVInt s)) (e p.(vp_fst)) (e p.(vp_snd)) ->
  exists st',
    oct_add_diamond_nosat_hc hc p (mk_diamond (OVInt a) (OVInt s)) st = OVal st' /\
    gamma_oct_int st' e.
Proof.
  intros hc p a s st e Hhc Hwf Hint Ha Hs Hg Hgd.
  unfold oct_add_diamond_nosat_hc.
  destruct (diamond_is_top (mk_diamond (OVInt a) (OVInt s))).
  - exists st. split; [reflexivity | exact Hg].
  - destruct (oct_find p st) as [d0 |] eqn:Hf.
    + destruct (hc_val_eq_diam hc d0 (mk_diamond (OVInt a) (OVInt s)));
        [exists st; split; [reflexivity | exact Hg] |].
      pose proof (oct_find_wf p d0 st Hwf Hf) as Hwd0.
      pose proof (oct_find_int_only p d0 st Hint Hf) as Hkd0.
      destruct d0 as [[a0 | ?] [s0 | ?]]; destruct Hwd0 as [Hk0 [Ha0 Hs0]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hg as [Ho Hi].
      pose proof (Ho p _ Hf) as Hgd0.
      destruct (diamond_narrow_sound_discrete a0 s0 a s Ha0 Hs0 Ha Hs _ _ Hgd0 Hgd)
        as [d' [Hn Hgd']].
      rewrite Hn.
      eexists. split; [reflexivity |].
      unfold gamma_oct_int; split; [| exact Hi].
      intros q dq Hfq.
      assert (Hins : wf_ptree (os_octs st) /\ (forall k r, pt_find k (os_octs st) = Some r -> wf_ptree r /\ r <> Empty)).
      { destruct Hwf as [Hw1 [Hw2 _]]. split; [exact Hw1 | intros k r Hr; destruct (Hw2 k r Hr) as [H1 [H2 _]]; split; assumption]. }
      destruct (oct_insert_hc_spec hc p d' (os_octs st) Hhc (proj1 Hins) (proj2 Hins)) as [_ [_ Hfind]].
      unfold oct_find in Hfq; cbn [os_octs] in Hfq.
      rewrite Hfind in Hfq.
      destruct (pair_eqb q p) eqn:Heq.
      * apply pair_eqb_eq in Heq; subst q. inversion Hfq; subst dq. exact Hgd'.
      * exact (Ho q dq Hfq).
    + eexists. split; [reflexivity |].
      destruct Hg as [Ho Hi].
      unfold gamma_oct_int; split; [| exact Hi].
      intros q dq Hfq.
      assert (Hins : wf_ptree (os_octs st) /\ (forall k r, pt_find k (os_octs st) = Some r -> wf_ptree r /\ r <> Empty)).
      { destruct Hwf as [Hw1 [Hw2 _]]. split; [exact Hw1 | intros k r Hr; destruct (Hw2 k r Hr) as [H1 [H2 _]]; split; assumption]. }
      destruct (oct_insert_hc_spec hc p (mk_diamond (OVInt a) (OVInt s)) (os_octs st) Hhc (proj1 Hins) (proj2 Hins))
        as [_ [_ Hfind]].
      unfold oct_find in Hfq; cbn [os_octs] in Hfq.
      rewrite Hfind in Hfq.
      destruct (pair_eqb q p) eqn:Heq.
      * apply pair_eqb_eq in Heq; subst q. inversion Hfq; subst dq. exact Hgd.
      * exact (Ho q dq Hfq).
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
  intros p a s st e. apply oct_add_diamond_nosat_hc_sound_discrete. exact oct_hc_default_wf.
Qed.

Lemma oct_saturate_list_hc_sound_discrete : forall hc src mid a s adj st e,
  wf_oct_hc_hooks hc ->
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf a -> IvalSpec.wf s ->
  gamma_oct_int st e ->
  gamma_diamond_int (mk_diamond (OVInt a) (OVInt s)) (e src) (e mid) ->
  Forall (fun zd => wf_diamond (snd zd) /\ diamond_kind (snd zd) = VKInt /\
                    gamma_diamond_int (snd zd) (e mid) (e (fst zd))) adj ->
  exists st',
    oct_saturate_list_hc hc src (mk_diamond (OVInt a) (OVInt s)) adj st = OVal st' /\
    gamma_oct_int st' e.
Proof.
  intros hc src mid a s adj.
  induction adj as [| [z dz] rest IH]; intros st e Hhc Hwf Hint Ha Hs Hg Hgd Hadj; simpl.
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
      destruct (oct_add_diamond_nosat_hc_sound_discrete hc p a' s' st e Hhc Hwf Hint Ha' Hs' Hg Hgsw)
        as [st1 [Hadd1 Hg1]].
      rewrite Hadd1.
      assert (Hwf1 : wf_oct st1).
      { eapply oct_add_diamond_nosat_hc_wf; [exact Hhc | exact Hwf | apply (make_pair_wf _ _ _ _ Hmp) | | exact Hadd1].
        split; [reflexivity | split; assumption]. }
      assert (Hint1 : int_only_oct st1)
        by exact (oct_add_diamond_nosat_hc_int_only hc p (mk_diamond (OVInt a') (OVInt s')) st st1 Hhc Hwf Hint eq_refl Hadd1).
      apply IH; assumption.
    + apply IH; assumption.
Qed.

Lemma oct_saturate_list_sound_discrete : forall src mid a s adj st e,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf a -> IvalSpec.wf s ->
  gamma_oct_int st e ->
  gamma_diamond_int (mk_diamond (OVInt a) (OVInt s)) (e src) (e mid) ->
  Forall (fun zd => wf_diamond (snd zd) /\ diamond_kind (snd zd) = VKInt /\
                    gamma_diamond_int (snd zd) (e mid) (e (fst zd))) adj ->
  exists st',
    oct_saturate_list_hc oct_hc_default src (mk_diamond (OVInt a) (OVInt s)) adj st = OVal st' /\
    gamma_oct_int st' e.
Proof.
  intros src mid a s adj st e.
  apply oct_saturate_list_hc_sound_discrete. exact oct_hc_default_wf.
Qed.

Lemma oct_add_diamond_hc_int_only : forall hc saturate x y d st st',
  wf_oct_hc_hooks hc -> wf_oct st ->
  int_only_oct st ->
  wf_diamond d ->
  diamond_kind d = VKInt ->
  oct_add_diamond_hc hc saturate x y d st = OVal st' ->
  int_only_oct st'.
Proof.
  intros hc saturate x y d st st' Hhc Hwf Hint Hwd Hkd Heq.
  unfold oct_add_diamond_hc in Heq.
  destruct (make_pair x y) as [[p sw] |] eqn:Hmp.
  - destruct (oct_add_diamond_nosat_hc hc p (diamond_swap sw d) st) as [| st1] eqn:Hadd1; [discriminate |].
    assert (Hksw : diamond_kind (diamond_swap sw d) = VKInt).
    { destruct sw; unfold diamond_swap, diamond_kind in *; simpl; exact Hkd. }
    pose proof (oct_add_diamond_nosat_hc_wf hc p _ st st1 Hhc Hwf (make_pair_wf _ _ _ _ Hmp)
                  (diamond_swap_wf sw d Hwd) Hadd1) as Hwf1.
    pose proof (oct_add_diamond_nosat_hc_int_only hc p _ st st1 Hhc Hwf Hint Hksw Hadd1) as Hint1.
    destruct saturate.
    + destruct (oct_saturate_list_hc hc x d (oct_related_diamonds y st1) st1) as [| st2] eqn:Hsat1; [discriminate |].
      assert (Hadj1 : Forall (fun zd => wf_diamond (snd zd)) (oct_related_diamonds y st1)).
      { rewrite Forall_forall. intros [z dz] Hin. simpl.
        exact (proj1 (oct_related_diamonds_aux_spec y (rel_find y st1) st1 z dz Hwf1 Hin)). }
      pose proof (oct_saturate_list_hc_wf hc x d _ st1 st2 Hhc Hwf1 Hwd Hadj1 Hsat1) as Hwf2.
      pose proof (oct_saturate_list_hc_int_only hc x d _ st1 st2 Hhc Hwf1 Hwd Hadj1 Hint1 Hkd Hsat1) as Hint2.
      assert (Hkdt : diamond_kind (diamond_swap true d) = VKInt).
      { unfold diamond_swap, diamond_kind in *; simpl; exact Hkd. }
      assert (Hadj2 : Forall (fun zd => wf_diamond (snd zd)) (oct_related_diamonds x st2)).
      { rewrite Forall_forall. intros [z dz] Hin. simpl.
        exact (proj1 (oct_related_diamonds_aux_spec x (rel_find x st2) st2 z dz Hwf2 Hin)). }
      eapply oct_saturate_list_hc_int_only;
        [exact Hhc | exact Hwf2 | apply diamond_swap_wf; exact Hwd | exact Hadj2 | exact Hint2 | exact Hkdt | exact Heq].
    + inversion Heq; subst; exact Hint1.
  - inversion Heq; subst; exact Hint.
Qed.

Lemma oct_add_diamond_int_only : forall saturate x y d st st',
  wf_oct st ->
  int_only_oct st ->
  wf_diamond d ->
  diamond_kind d = VKInt ->
  oct_add_diamond saturate x y d st = OVal st' ->
  int_only_oct st'.
Proof.
  intros saturate x y d st st'. apply oct_add_diamond_hc_int_only. exact oct_hc_default_wf.
Qed.

Lemma oct_add_hc_int_only : forall hc saturate x y op t st st',
  wf_oct_hc_hooks hc -> wf_oct st ->
  int_only_oct st -> IvalSpec.wf t ->
  oct_add_hc hc saturate x y op (OVInt t) st = OVal st' ->
  int_only_oct st'.
Proof.
  intros hc saturate x y op t st st' Hhc Hwf Hint Hwt Heq.
  apply (oct_add_diamond_hc_int_only hc saturate x y (diamond_make op (OVInt t)) st st' Hhc Hwf Hint);
    [apply diamond_make_wf; exact Hwt | destruct op; reflexivity | exact Heq].
Qed.

Lemma oct_add_int_only : forall saturate x y op t st st',
  wf_oct st ->
  int_only_oct st -> IvalSpec.wf t ->
  oct_add saturate x y op (OVInt t) st = OVal st' ->
  int_only_oct st'.
Proof.
  intros saturate x y op t st st'. apply oct_add_hc_int_only. exact oct_hc_default_wf.
Qed.

Lemma oct_add_diamond_hc_sound_discrete : forall hc saturate x y a s st e,
  wf_oct_hc_hooks hc ->
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf a -> IvalSpec.wf s ->
  gamma_oct_int st e ->
  gamma_diamond_int (mk_diamond (OVInt a) (OVInt s)) (e x) (e y) ->
  exists st',
    oct_add_diamond_hc hc saturate x y (mk_diamond (OVInt a) (OVInt s)) st = OVal st' /\
    gamma_oct_int st' e.
Proof.
  intros hc saturate x y a s st e Hhc Hwf Hint Ha Hs Hg Hgd.
  unfold oct_add_diamond_hc.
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
    destruct (oct_add_diamond_nosat_hc_sound_discrete hc p a' s' st e Hhc Hwf Hint Ha' Hs' Hg Hgsw)
      as [st1 [Hadd1 Hg1]].
    rewrite Hadd1.
    destruct saturate.
    + assert (Hwf1 : wf_oct st1).
      { eapply oct_add_diamond_nosat_hc_wf; [exact Hhc | exact Hwf | apply (make_pair_wf _ _ _ _ Hmp) | | exact Hadd1].
        split; [reflexivity | split; assumption]. }
      assert (Hint1 : int_only_oct st1)
        by exact (oct_add_diamond_nosat_hc_int_only hc p (mk_diamond (OVInt a') (OVInt s')) st st1 Hhc Hwf Hint eq_refl Hadd1).
      assert (Hadj_y : Forall (fun zd => wf_diamond (snd zd) /\ diamond_kind (snd zd) = VKInt /\
                                         gamma_diamond_int (snd zd) (e y) (e (fst zd)))
                              (oct_related_diamonds y st1)).
      { rewrite Forall_forall. intros [z dz] Hin. simpl.
        eapply oct_related_diamonds_aux_sound_discrete; [exact Hwf1 | exact Hint1 | exact Hg1 | exact Hin]. }
      destruct (oct_saturate_list_hc_sound_discrete hc x y a s _ st1 e Hhc Hwf1 Hint1 Ha Hs Hg1 Hgd Hadj_y)
        as [st2 [Hsat1 Hg2]].
      rewrite Hsat1.
      assert (Hadj_ywf : Forall (fun zd => wf_diamond (snd zd)) (oct_related_diamonds y st1)).
      { rewrite Forall_forall in *. intros zd Hin. exact (proj1 (Hadj_y zd Hin)). }
      assert (Hwf2 : wf_oct st2).
      { apply (oct_saturate_list_hc_wf hc x (mk_diamond (OVInt a) (OVInt s)) (oct_related_diamonds y st1) st1 st2 Hhc Hwf1);
          [split; [reflexivity | split; assumption] | exact Hadj_ywf | exact Hsat1]. }
      assert (Hint2 : int_only_oct st2)
        by exact (oct_saturate_list_hc_int_only hc x (mk_diamond (OVInt a) (OVInt s)) _ st1 st2 Hhc Hwf1
                    (conj eq_refl (conj Ha Hs)) Hadj_ywf Hint1 eq_refl Hsat1).
      assert (Hadj_x : Forall (fun zd => wf_diamond (snd zd) /\ diamond_kind (snd zd) = VKInt /\
                                         gamma_diamond_int (snd zd) (e x) (e (fst zd)))
                              (oct_related_diamonds x st2)).
      { rewrite Forall_forall. intros [z dz] Hin. simpl.
        eapply oct_related_diamonds_aux_sound_discrete; [exact Hwf2 | exact Hint2 | exact Hg2 | exact Hin]. }
      simpl.
      apply (oct_saturate_list_hc_sound_discrete hc y x a (IvalArith.neg s) _ st2 e
               Hhc Hwf2 Hint2 Ha (IvalArith.neg_wf s Hs) Hg2).
      * apply (diamond_swap_sound_discrete true a s (e y) (e x) Ha Hs Hgd).
      * exact Hadj_x.
    + exists st1. split; [reflexivity | exact Hg1].
  - exists st. split; [reflexivity | exact Hg].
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
  intros saturate x y a s st e. apply oct_add_diamond_hc_sound_discrete. exact oct_hc_default_wf.
Qed.

Lemma oct_add_hc_sound_discrete : forall hc saturate x y op t st e,
  wf_oct_hc_hooks hc ->
  wf_oct st -> int_only_oct st -> IvalSpec.wf t ->
  gamma_oct_int st e ->
  IvalSpec.gamma t (match op with OpAdd => e x + e y | OpSub => e x - e y end) ->
  exists st', oct_add_hc hc saturate x y op (OVInt t) st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros hc saturate x y op t st e Hhc Hwf Hint Ht Hg Hrel.
  unfold oct_add_hc. destruct op; simpl.
  - apply oct_add_diamond_hc_sound_discrete; [exact Hhc | exact Hwf | exact Hint | exact Ht | apply IvalSpec.top_wf | exact Hg |].
    unfold gamma_diamond_int; simpl. split; [exact Hrel | apply IvalSpec.top_sound].
  - apply oct_add_diamond_hc_sound_discrete; [exact Hhc | exact Hwf | exact Hint | apply IvalSpec.top_wf | exact Ht | exact Hg |].
    unfold gamma_diamond_int; simpl. split; [apply IvalSpec.top_sound | exact Hrel].
Qed.

Lemma oct_add_sound_discrete : forall saturate x y op t st e,
  wf_oct st -> int_only_oct st -> IvalSpec.wf t ->
  gamma_oct_int st e ->
  IvalSpec.gamma t (match op with OpAdd => e x + e y | OpSub => e x - e y end) ->
  exists st', oct_add saturate x y op (OVInt t) st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros saturate x y op t st e. apply oct_add_hc_sound_discrete. exact oct_hc_default_wf.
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

(** Assume [2 * x cmp c] on integer variable [x] (hash-consed). *)
Definition oct_assume_double_hc (hc : oct_hc_hooks) (x : var_id) (cmp : oct_rel_op) (c : Z) (st : oct_state)
  : oct_result oct_state :=
  match cmp with
  | RLt => oct_narrow_interval_hc hc x (ov_range_int None (Some (Z.div (c - 1) 2))) st
  | RLe => oct_narrow_interval_hc hc x (ov_range_int None (Some (Z.div c 2))) st
  | RGt => oct_narrow_interval_hc hc x (ov_range_int (Some (Z.div (c + 2) 2)) None) st
  | RGe => oct_narrow_interval_hc hc x (ov_range_int (Some (Z.div (c + 1) 2)) None) st
  | REq =>
      if Z.odd c then OBot
      else oct_narrow_interval_hc hc x (ov_singleton_int (Z.div c 2)) st
  | RNe =>
      if Z.even c then
        match itv_find x st with
        | Some (OVInt tx) =>
            match IvalBackward.diff_if_one tx (IvalSpec.inject_singleton (Z.div c 2)) with
            | IvalSpec.Bottom => OBot
            | IvalSpec.Value tx' => OVal (oct_set_interval_hc hc x (OVInt tx') st)
            end
        | _ => OVal st
        end
      else OVal st
  end.

Definition oct_assume_double (x : var_id) (cmp : oct_rel_op) (c : Z) (st : oct_state)
  : oct_result oct_state :=
  oct_assume_double_hc oct_hc_default x cmp c st.

(** Assume [x +/- y cmp c] on integer octagons (hash-consed). *)
Definition oct_assume_rel_hc (hc : oct_hc_hooks) (saturate : bool) (x y : var_id) (op_arith : operation)
  (cmp : oct_rel_op) (c : Z) (st : oct_state) : oct_result oct_state :=
  if Z.eqb x y then
    match op_arith with
    | OpSub => if eval_rel_op_Z_bool cmp 0 c then OVal st else OBot
    | OpAdd => oct_assume_double_hc hc x cmp c st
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
            | IvalSpec.Value t' => oct_add_hc hc saturate x y op_arith (OVInt t') st
            end
        | OVFloat _ => OVal st
        end
    | _ =>
        oct_add_hc hc saturate x y op_arith (OVInt (comparison_range cmp c)) st
    end.

Definition oct_assume_rel (saturate : bool) (x y : var_id) (op_arith : operation)
  (cmp : oct_rel_op) (c : Z) (st : oct_state) : oct_result oct_state :=
  oct_assume_rel_hc oct_hc_default saturate x y op_arith cmp c st.

(** Assume [x cmp y] (i.e. [x - y cmp 0]) on integer octagons (hash-consed). *)
Definition oct_assume_cmp_hc (hc : oct_hc_hooks) (saturate : bool) (x y : var_id) (cmp : oct_rel_op)
  (st : oct_state) : oct_result oct_state :=
  oct_assume_rel_hc hc saturate x y OpSub cmp 0 st.

Definition oct_assume_cmp (saturate : bool) (x y : var_id) (cmp : oct_rel_op)
  (st : oct_state) : oct_result oct_state :=
  oct_assume_cmp_hc oct_hc_default saturate x y cmp st.

(** Propagate [vx] bounding [x] across related diamonds [(y, d)] to narrow each [y]. *)
Fixpoint oct_reduce_from_intervals_aux_hc (hc : oct_hc_hooks) (k : var_kind) (vx : oct_val)
  (rels : list (var_id * diamond)) (st : oct_state) : oct_result oct_state :=
  match rels with
  | [] => OVal st
  | (y, d) :: rest =>
      if var_kind_eqb (diamond_kind d) k then
        match oct_narrow_interval_hc hc y (ov_sub d.(d_add) vx) st with
        | OBot => OBot
        | OVal st1 =>
            match oct_narrow_interval_hc hc y (ov_sub vx d.(d_sub)) st1 with
            | OBot => OBot
            | OVal st2 => oct_reduce_from_intervals_aux_hc hc k vx rest st2
            end
        end
      else oct_reduce_from_intervals_aux_hc hc k vx rest st
  end.

Definition oct_reduce_from_intervals_hc (hc : oct_hc_hooks) (x : var_id) (k : var_kind) (st : oct_state)
  : oct_result oct_state :=
  match itv_find x st with
  | Some vx =>
      if var_kind_eqb (ov_kind vx) k then
        oct_reduce_from_intervals_aux_hc hc k vx (oct_related_diamonds x st) st
      else OVal st
  | None => OVal st
  end.

Definition oct_reduce_from_intervals (x : var_id) (k : var_kind) (st : oct_state)
  : oct_result oct_state :=
  oct_reduce_from_intervals_hc oct_hc_default x k st.

(** ========================================================================= *)
(** 3. Assignment Transfer Functions (including C99 width-checked assignment) *)
(** ========================================================================= *)

(** Kill [x] (assign unknown value). *)
Definition oct_assign_unknown_hc (hc : oct_hc_hooks) (x : var_id) (st : oct_state) : oct_state :=
  oct_forget_var_hc hc x st.

Definition oct_assign_unknown (x : var_id) (st : oct_state) : oct_state :=
  oct_assign_unknown_hc oct_hc_default x st.

(** Assign constant/interval [x := c]. *)
Definition oct_assign_const_hc (hc : oct_hc_hooks) (x : var_id) (c : oct_val) (st : oct_state) : oct_state :=
  oct_set_interval_hc hc x c (oct_forget_var_hc hc x st).

Definition oct_assign_const (x : var_id) (c : oct_val) (st : oct_state) : oct_state :=
  oct_assign_const_hc oct_hc_default x c st.

(** Self-shift diamond update for [x' := +/-x - delta] on canonical pair [(a, b)]. *)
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

Definition oct_self_shift_col_hc (hc : oct_hc_hooks) (x : var_id) (neg_x : bool)
  (delta : oct_val) (a : var_id) (octs : oct_map) : oct_map :=
  if Z.ltb a x then
    match pt_find a octs with
    | Some r =>
        match pt_find x r with
        | Some d =>
            let r' := pt_add_hc hc.(hc_intern_row) x (diamond_self_shift false neg_x delta d) r in
            pt_add_hc hc.(hc_intern_oct) a r' octs
        | None => octs
        end
    | None => octs
    end
  else octs.

Definition oct_self_shift_octs_hc (hc : oct_hc_hooks) (x : var_id) (neg_x : bool)
  (delta : oct_val) (st : oct_state) : oct_map :=
  let octs1 :=
    match pt_find x st.(os_octs) with
    | Some r =>
        let r' := pt_map_hc hc.(hc_intern_row) (diamond_self_shift true neg_x delta) r in
        pt_add_hc hc.(hc_intern_oct) x r' st.(os_octs)
    | None => st.(os_octs)
    end in
  ps_fold (oct_self_shift_col_hc hc x neg_x delta) (rel_find_set x st) octs1.

(** Self-shift assignment [x' := +/-x - delta], O(deg(x) * log N). *)
Definition oct_assign_self_shift_hc (hc : oct_hc_hooks) (x : var_id) (neg_x : bool)
  (delta : oct_val) (st : oct_state) : oct_state :=
  let octs' := oct_self_shift_octs_hc hc x neg_x delta st in
  let st_octs := mk_oct_state octs' st.(os_itvs) st.(os_rels) st.(os_deps) in
  match itv_find x st with
  | Some vx =>
      if var_kind_eqb (ov_kind vx) (ov_kind delta) then
        let vx' := if neg_x then ov_sub (ov_neg vx) delta else ov_sub vx delta in
        oct_set_interval_hc hc x vx' st_octs
      else
        mk_oct_state octs' (pt_remove_hc hc.(hc_intern_itv) x st.(os_itvs)) st.(os_rels) st.(os_deps)
  | None => st_octs
  end.

Definition oct_assign_self_shift (x : var_id) (neg_x : bool) (delta : oct_val)
  (st : oct_state) : oct_state :=
  oct_assign_self_shift_hc oct_hc_default x neg_x delta st.

(** Copy-offset assignment [x := +/-y + c]. *)
Definition oct_assign_copy_offset_hc (hc : oct_hc_hooks) (saturate : bool) (x y : var_id)
  (neg_y : bool) (c : oct_val) (st : oct_state) : oct_result oct_state :=
  if Z.eqb x y then
    OVal (oct_assign_self_shift_hc hc x neg_y (ov_neg c) st)
  else
    let st1 := oct_forget_var_hc hc x st in
    let st2 :=
      match itv_find y st with
      | Some vy =>
          if var_kind_eqb (ov_kind vy) (ov_kind c) then
            let vx := if neg_y then ov_add (ov_neg vy) c else ov_add vy c in
            oct_set_interval_hc hc x vx st1
          else st1
      | None => st1
      end in
    let rel_op := if neg_y then OpAdd else OpSub in
    oct_add_hc hc saturate x y rel_op c st2.

Definition oct_assign_copy_offset (saturate : bool) (x y : var_id) (neg_y : bool)
  (c : oct_val) (st : oct_state) : oct_result oct_state :=
  oct_assign_copy_offset_hc oct_hc_default saturate x y neg_y c st.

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

(** C99 width-checked assignment [x := z_cast bits signed (+/-y + c)]. *)
Definition oct_assign_int_checked_hc (hc : oct_hc_hooks) (saturate : bool) (bits : Z) (signed : bool)
  (x y : var_id) (neg_y : bool) (c : Z) (st : oct_state) : oct_result oct_state :=
  let res_itv :=
    match itv_find y st with
    | Some (OVInt ty) =>
        if neg_y then IvalArith.add_singleton_int c (IvalArith.neg ty)
        else IvalArith.add_singleton_int c ty
    | _ => IvalSpec.top
    end in
  if itv_fits_bounds bits signed res_itv then
    oct_assign_copy_offset_hc hc saturate x y neg_y (ov_singleton_int c) st
  else
    let wrapped :=
      if Z.leb 1 bits then OVInt (IvalArith.cast bits signed res_itv)
      else ov_top VKInt in
    OVal (oct_assign_const_hc hc x wrapped st).

Definition oct_assign_int_checked (saturate : bool) (bits : Z) (signed : bool)
  (x y : var_id) (neg_y : bool) (c : Z) (st : oct_state) : oct_result oct_state :=
  oct_assign_int_checked_hc oct_hc_default saturate bits signed x y neg_y c st.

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
  pose proof (wf_oct_itv_inv st x vx Hwf Hfx) as Hwx.
  pose proof (wf_oct_itv_inv st y vy Hwf Hfy) as Hwy.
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
    pose proof (wf_oct_itv_inv st x vx Hwf Hfx) as Hwx.
    pose proof (wf_oct_itv_inv st y vy Hwf Hfy) as Hwy.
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
      pose proof (wf_oct_itv_inv st y vy Hwf Hfy) as Hwy.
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
    exact (wf_oct_itv_inv st x vx Hwf Hfx).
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

Lemma oct_assume_double_hc_wf : forall hc x cmp c st st',
  wf_oct_hc_hooks hc -> wf_oct st ->
  oct_assume_double_hc hc x cmp c st = OVal st' ->
  wf_oct st'.
Proof.
  intros hc x [] c st st' Hhc Hwf Heq; simpl in Heq;
    try (eapply oct_narrow_interval_hc_wf; [exact Hhc | exact Hwf | | exact Heq]; apply ov_range_int_wf; exact I).
  - destruct (Z.odd c); [discriminate |].
    exact (oct_narrow_interval_hc_wf _ _ _ _ _ Hhc Hwf (ov_singleton_int_wf _) Heq).
  - destruct (Z.even c); [| inversion Heq; subst; exact Hwf].
    destruct (itv_find x st) as [[tx | ?] |] eqn:Hfx;
      try (inversion Heq; subst; exact Hwf).
    destruct (IvalBackward.diff_if_one tx (IvalSpec.inject_singleton (c / 2))) as [| tx'] eqn:Hd;
      [discriminate |].
    inversion Heq; subst.
    apply oct_set_interval_hc_wf; [exact Hhc | exact Hwf |].
    eapply IvalBackward.diff_if_one_wf; [eapply itv_find_wf_int; eassumption | exact Hd].
Qed.

Lemma oct_assume_double_wf : forall x cmp c st st',
  wf_oct st ->
  oct_assume_double x cmp c st = OVal st' ->
  wf_oct st'.
Proof.
  intros x cmp c st st'. apply oct_assume_double_hc_wf. exact oct_hc_default_wf.
Qed.

Lemma oct_assume_double_hc_sound_discrete : forall hc x cmp c st e,
  wf_oct_hc_hooks hc ->
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  eval_rel_op_Z cmp (e x + e x) c ->
  exists st', oct_assume_double_hc hc x cmp c st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros hc x cmp c st e Hhc Hwf Hint Hg Hrel.
  assert (Hdiv2 : forall k, 2 * (k / 2) + k mod 2 = k /\ 0 <= k mod 2 < 2).
  { intro k. split; [pose proof (Z.div_mod k 2 ltac:(lia)); lia | apply Z.mod_pos_bound; lia]. }
  destruct cmp; unfold oct_assume_double_hc; simpl in Hrel.
  - (* RLt *)
    apply oct_narrow_interval_hc_sound_discrete; [exact Hhc | exact Hwf | exact Hint | apply IvalSpec.inject_range_wf; exact I | exact Hg |].
    unfold IvalSpec.inject_range, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    rewrite Z.mod_1_r. pose proof (Hdiv2 (c - 1)). lia.
  - (* RLe *)
    apply oct_narrow_interval_hc_sound_discrete; [exact Hhc | exact Hwf | exact Hint | apply IvalSpec.inject_range_wf; exact I | exact Hg |].
    unfold IvalSpec.inject_range, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    rewrite Z.mod_1_r. pose proof (Hdiv2 c). lia.
  - (* RGt *)
    apply oct_narrow_interval_hc_sound_discrete; [exact Hhc | exact Hwf | exact Hint | apply IvalSpec.inject_range_wf; exact I | exact Hg |].
    unfold IvalSpec.inject_range, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    rewrite Z.mod_1_r. pose proof (Hdiv2 (c + 2)). lia.
  - (* RGe *)
    apply oct_narrow_interval_hc_sound_discrete; [exact Hhc | exact Hwf | exact Hint | apply IvalSpec.inject_range_wf; exact I | exact Hg |].
    unfold IvalSpec.inject_range, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    rewrite Z.mod_1_r. pose proof (Hdiv2 (c + 1)). lia.
  - (* REq *)
    destruct (Z.odd c) eqn:Hodd.
    + apply Z.odd_spec in Hodd. destruct Hodd as [k Hk]. lia.
    + apply oct_narrow_interval_hc_sound_discrete; [exact Hhc | exact Hwf | exact Hint | apply IvalSpec.inject_singleton_wf | exact Hg |].
      unfold IvalSpec.inject_singleton, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
      rewrite Z.mod_1_r. pose proof (Hdiv2 c). lia.
  - (* RNe *)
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
    exists (oct_set_interval_hc hc x (OVInt tx') st). split; [reflexivity |].
    apply oct_set_interval_hc_sound_discrete; [exact Hhc | exact Hwf | split; assumption | exact Hgx'].
Qed.

Lemma oct_assume_double_sound_discrete : forall x cmp c st e,
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  eval_rel_op_Z cmp (e x + e x) c ->
  exists st', oct_assume_double x cmp c st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros x cmp c st e. apply oct_assume_double_hc_sound_discrete. exact oct_hc_default_wf.
Qed.

Theorem oct_assume_rel_hc_wf : forall hc saturate x y op_arith cmp c st st',
  wf_oct_hc_hooks hc -> wf_oct st ->
  oct_assume_rel_hc hc saturate x y op_arith cmp c st = OVal st' ->
  wf_oct st'.
Proof.
  intros hc saturate x y op_arith cmp c st st' Hhc Hwf Heq.
  unfold oct_assume_rel_hc in Heq.
  destruct (Z.eqb x y).
  - destruct op_arith.
    + eapply oct_assume_double_hc_wf; eassumption.
    + destruct (eval_rel_op_Z_bool cmp 0 c); [inversion Heq; subst; exact Hwf | discriminate].
  - destruct cmp;
      try (eapply oct_add_hc_wf; [exact Hhc | exact Hwf | | exact Heq]; apply comparison_range_wf).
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
    eapply oct_add_hc_wf; [exact Hhc | exact Hwf | | exact Heq].
    eapply IvalBackward.diff_if_one_wf; [exact Hwcur | exact Hd].
Qed.

Theorem oct_assume_rel_wf : forall saturate x y op_arith cmp c st st',
  wf_oct st ->
  oct_assume_rel saturate x y op_arith cmp c st = OVal st' ->
  wf_oct st'.
Proof.
  intros saturate x y op_arith cmp c st st'. apply oct_assume_rel_hc_wf. exact oct_hc_default_wf.
Qed.

Theorem oct_assume_rel_hc_sound_discrete : forall hc saturate x y op_arith cmp c st e,
  wf_oct_hc_hooks hc ->
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  eval_rel_op_Z cmp (match op_arith with OpAdd => e x + e y | OpSub => e x - e y end) c ->
  exists st', oct_assume_rel_hc hc saturate x y op_arith cmp c st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros hc saturate x y op_arith cmp c st e Hhc Hwf Hint Hg Hrel.
  unfold oct_assume_rel_hc.
  destruct (Z.eqb_spec x y) as [-> | Hne].
  - destruct op_arith.
    + apply oct_assume_double_hc_sound_discrete; assumption.
    + replace (e y - e y) with 0 in Hrel by lia.
      rewrite (proj2 (eval_rel_op_Z_bool_iff cmp 0 c) Hrel).
      exists st. split; [reflexivity | exact Hg].
  - destruct cmp;
      try (apply oct_add_hc_sound_discrete;
           [exact Hhc | exact Hwf | exact Hint | apply comparison_range_wf | exact Hg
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
    apply oct_add_hc_sound_discrete;
      [exact Hhc | exact Hwf | exact Hint | eapply IvalBackward.diff_if_one_wf; eassumption | exact Hg | exact Hgt'].
Qed.

Theorem oct_assume_rel_sound_discrete : forall saturate x y op_arith cmp c st e,
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  eval_rel_op_Z cmp (match op_arith with OpAdd => e x + e y | OpSub => e x - e y end) c ->
  exists st', oct_assume_rel saturate x y op_arith cmp c st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros saturate x y op_arith cmp c st e. apply oct_assume_rel_hc_sound_discrete. exact oct_hc_default_wf.
Qed.

Theorem oct_assume_cmp_hc_wf : forall hc saturate x y cmp st st',
  wf_oct_hc_hooks hc -> wf_oct st ->
  oct_assume_cmp_hc hc saturate x y cmp st = OVal st' ->
  wf_oct st'.
Proof.
  intros hc saturate x y cmp st st' Hhc Hwf Heq.
  eapply oct_assume_rel_hc_wf; eassumption.
Qed.

Theorem oct_assume_cmp_wf : forall saturate x y cmp st st',
  wf_oct st ->
  oct_assume_cmp saturate x y cmp st = OVal st' ->
  wf_oct st'.
Proof.
  intros saturate x y cmp st st'. apply oct_assume_cmp_hc_wf. exact oct_hc_default_wf.
Qed.

Theorem oct_assume_cmp_hc_sound_discrete : forall hc saturate x y cmp st e,
  wf_oct_hc_hooks hc ->
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  eval_rel_op_Z cmp (e x) (e y) ->
  exists st', oct_assume_cmp_hc hc saturate x y cmp st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros hc saturate x y cmp st e Hhc Hwf Hint Hg Hrel.
  unfold oct_assume_cmp_hc.
  apply oct_assume_rel_hc_sound_discrete; [exact Hhc | exact Hwf | exact Hint | exact Hg |].
  destruct cmp; simpl in *; lia.
Qed.

Theorem oct_assume_cmp_sound_discrete : forall saturate x y cmp st e,
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  eval_rel_op_Z cmp (e x) (e y) ->
  exists st', oct_assume_cmp saturate x y cmp st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros saturate x y cmp st e. apply oct_assume_cmp_hc_sound_discrete. exact oct_hc_default_wf.
Qed.

Lemma oct_reduce_from_intervals_aux_hc_wf : forall hc k vx rels st st',
  wf_oct_hc_hooks hc ->
  wf_oct st -> wf_oct_val vx ->
  Forall (fun zd => wf_diamond (snd zd)) rels ->
  oct_reduce_from_intervals_aux_hc hc k vx rels st = OVal st' ->
  wf_oct st'.
Proof.
  intros hc k vx rels.
  induction rels as [| [y d] rest IH]; intros st st' Hhc Hwf Hwvx Hrels Heq; simpl in Heq.
  - inversion Heq; subst; exact Hwf.
  - inversion Hrels as [| ? ? Hwd Hrest]; clear Hrels; simpl in Hwd.
    destruct (var_kind_eqb (diamond_kind d) k).
    + destruct (oct_narrow_interval_hc hc y (ov_sub (d_add d) vx) st) as [| st1] eqn:Hn1; [discriminate |].
      destruct Hwd as [_ [Hwda Hwds]].
      pose proof (oct_narrow_interval_hc_wf hc y _ st st1 Hhc Hwf (ov_sub_wf _ _ Hwda Hwvx) Hn1) as Hwf1.
      destruct (oct_narrow_interval_hc hc y (ov_sub vx (d_sub d)) st1) as [| st2] eqn:Hn2; [discriminate |].
      pose proof (oct_narrow_interval_hc_wf hc y _ st1 st2 Hhc Hwf1 (ov_sub_wf _ _ Hwvx Hwds) Hn2) as Hwf2.
      eapply IH; eassumption.
    + eapply IH; eassumption.
Qed.

Theorem oct_reduce_from_intervals_hc_wf : forall hc x k st st',
  wf_oct_hc_hooks hc -> wf_oct st ->
  oct_reduce_from_intervals_hc hc x k st = OVal st' ->
  wf_oct st'.
Proof.
  intros hc x k st st' Hhc Hwf Heq.
  unfold oct_reduce_from_intervals_hc in Heq.
  destruct (itv_find x st) as [vx |] eqn:Hfx; [| inversion Heq; subst; exact Hwf].
  destruct (var_kind_eqb (ov_kind vx) k); [| inversion Heq; subst; exact Hwf].
  eapply oct_reduce_from_intervals_aux_hc_wf; [exact Hhc | exact Hwf | | | exact Heq].
  - exact (wf_oct_itv_inv st x vx Hwf Hfx).
  - rewrite Forall_forall. intros [z dz] Hin. simpl.
    eapply (proj1 (oct_related_diamonds_aux_spec x (rel_find x st) st z dz Hwf Hin)).
Qed.

Theorem oct_reduce_from_intervals_wf : forall x k st st',
  wf_oct st ->
  oct_reduce_from_intervals x k st = OVal st' ->
  wf_oct st'.
Proof.
  intros x k st st'. apply oct_reduce_from_intervals_hc_wf. exact oct_hc_default_wf.
Qed.

Lemma oct_reduce_from_intervals_aux_hc_sound_discrete : forall hc x tx rels st e,
  wf_oct_hc_hooks hc ->
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf tx ->
  gamma_oct_int st e ->
  IvalSpec.gamma tx (e x) ->
  Forall (fun zd => wf_diamond (snd zd) /\ diamond_kind (snd zd) = VKInt /\
                    gamma_diamond_int (snd zd) (e x) (e (fst zd))) rels ->
  exists st',
    oct_reduce_from_intervals_aux_hc hc VKInt (OVInt tx) rels st = OVal st' /\
    gamma_oct_int st' e.
Proof.
  intros hc x tx rels.
  induction rels as [| [y d] rest IH]; intros st e Hhc Hwf Hint Hwtx Hg Hgx Hrels; simpl.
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
    destruct (oct_narrow_interval_hc_sound_discrete hc y (IvalArith.sub da tx) st e
                Hhc Hwf Hint (IvalArith.sub_wf da tx Hwda Hwtx) Hg Hgy1) as [st1 [Hn1 Hg1]].
    rewrite Hn1.
    pose proof (oct_narrow_interval_hc_wf hc y (OVInt (IvalArith.sub da tx)) st st1 Hhc Hwf (IvalArith.sub_wf da tx Hwda Hwtx) Hn1) as Hwf1.
    pose proof (oct_narrow_interval_hc_int_only hc y _ st st1 Hhc Hwf Hint Hn1) as Hint1.
    destruct (oct_narrow_interval_hc_sound_discrete hc y (IvalArith.sub tx ds) st1 e
                Hhc Hwf1 Hint1 (IvalArith.sub_wf tx ds Hwtx Hwds) Hg1 Hgy2) as [st2 [Hn2 Hg2]].
    rewrite Hn2.
    pose proof (oct_narrow_interval_hc_wf hc y (OVInt (IvalArith.sub tx ds)) st1 st2 Hhc Hwf1 (IvalArith.sub_wf tx ds Hwtx Hwds) Hn2) as Hwf2.
    pose proof (oct_narrow_interval_hc_int_only hc y _ st1 st2 Hhc Hwf1 Hint1 Hn2) as Hint2.
    apply IH; assumption.
Qed.

Theorem oct_reduce_from_intervals_hc_sound_discrete : forall hc x st e,
  wf_oct_hc_hooks hc ->
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  exists st', oct_reduce_from_intervals_hc hc x VKInt st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros hc x st e Hhc Hwf Hint Hg.
  unfold oct_reduce_from_intervals_hc.
  destruct (itv_find x st) as [vx |] eqn:Hfx; [| exists st; split; [reflexivity | exact Hg]].
  pose proof (itv_find_int_only x vx st Hint Hfx) as Hkx.
  destruct vx as [tx | ?]; simpl in Hkx; [| discriminate].
  pose proof (itv_find_wf_int x tx st Hwf Hfx) as Hwtx.
  destruct Hg as [Ho Hi]. pose proof (Hi x _ Hfx) as Hgx.
  apply (oct_reduce_from_intervals_aux_hc_sound_discrete hc x tx _ st e Hhc Hwf Hint Hwtx (conj Ho Hi) Hgx).
  rewrite Forall_forall. intros [z dz] Hin. simpl.
  eapply oct_related_diamonds_aux_sound_discrete; [exact Hwf | exact Hint | split; assumption | exact Hin].
Qed.

Theorem oct_reduce_from_intervals_sound_discrete : forall x st e,
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  exists st', oct_reduce_from_intervals x VKInt st = OVal st' /\ gamma_oct_int st' e.
Proof.
  intros x st e. apply oct_reduce_from_intervals_hc_sound_discrete. exact oct_hc_default_wf.
Qed.

(** ========================================================================= *)
(** Well-Formedness & Soundness Proofs: Assignments                           *)
(** ========================================================================= *)

Theorem oct_assign_unknown_hc_wf : forall hc x st,
  wf_oct_hc_hooks hc -> wf_oct st -> wf_oct (oct_assign_unknown_hc hc x st).
Proof.
  intros hc x st Hhc Hwf. apply oct_forget_var_hc_wf; assumption.
Qed.

Theorem oct_assign_unknown_wf : forall x st,
  wf_oct st -> wf_oct (oct_assign_unknown x st).
Proof.
  intros x st. apply oct_assign_unknown_hc_wf. exact oct_hc_default_wf.
Qed.

Theorem oct_assign_unknown_hc_sound_discrete : forall hc x st e z,
  wf_oct_hc_hooks hc -> wf_oct st ->
  gamma_oct_int st e ->
  gamma_oct_int (oct_assign_unknown_hc hc x st) (env_update_Z e x z).
Proof.
  intros hc x st e z Hhc Hwf Hg.
  apply oct_forget_var_hc_sound_discrete; assumption.
Qed.

Theorem oct_assign_unknown_sound_discrete : forall x st e z,
  wf_oct st ->
  gamma_oct_int st e ->
  gamma_oct_int (oct_assign_unknown x st) (env_update_Z e x z).
Proof.
  intros x st e z. apply oct_assign_unknown_hc_sound_discrete. exact oct_hc_default_wf.
Qed.

Theorem oct_assign_unknown_hc_sound : forall hc x st e c,
  wf_oct_hc_hooks hc -> wf_oct st ->
  gamma_oct st e ->
  gamma_oct (oct_assign_unknown_hc hc x st) (env_update e x c).
Proof.
  intros hc x st e c Hhc Hwf Hg.
  apply oct_forget_var_hc_sound; assumption.
Qed.

Theorem oct_assign_unknown_sound : forall x st e c,
  wf_oct st ->
  gamma_oct st e ->
  gamma_oct (oct_assign_unknown x st) (env_update e x c).
Proof.
  intros x st e c. apply oct_assign_unknown_hc_sound. exact oct_hc_default_wf.
Qed.

Theorem oct_assign_const_hc_wf : forall hc x c st,
  wf_oct_hc_hooks hc -> wf_oct st -> wf_oct_val c -> wf_oct (oct_assign_const_hc hc x c st).
Proof.
  intros hc x c st Hhc Hwf Hwc.
  unfold oct_assign_const_hc.
  apply oct_set_interval_hc_wf; [exact Hhc | apply oct_forget_var_hc_wf; assumption | exact Hwc].
Qed.

Theorem oct_assign_const_wf : forall x c st,
  wf_oct st -> wf_oct_val c -> wf_oct (oct_assign_const x c st).
Proof.
  intros x c st. apply oct_assign_const_hc_wf. exact oct_hc_default_wf.
Qed.

Theorem oct_assign_const_hc_sound_discrete : forall hc x t st e z,
  wf_oct_hc_hooks hc -> wf_oct st ->
  gamma_oct_int st e ->
  IvalSpec.gamma t z ->
  gamma_oct_int (oct_assign_const_hc hc x (OVInt t) st) (env_update_Z e x z).
Proof.
  intros hc x t st e z Hhc Hwf Hg Htz.
  unfold oct_assign_const_hc.
  apply oct_set_interval_hc_sound_discrete.
  - exact Hhc.
  - apply oct_forget_var_hc_wf; assumption.
  - apply oct_forget_var_hc_sound_discrete; assumption.
  - unfold env_update_Z. rewrite Z.eqb_refl. exact Htz.
Qed.

Theorem oct_assign_const_sound_discrete : forall x t st e z,
  wf_oct st ->
  gamma_oct_int st e ->
  IvalSpec.gamma t z ->
  gamma_oct_int (oct_assign_const x (OVInt t) st) (env_update_Z e x z).
Proof.
  intros x t st e z. apply oct_assign_const_hc_sound_discrete. exact oct_hc_default_wf.
Qed.

Theorem oct_assign_const_hc_sound : forall hc x c st e cv,
  wf_oct_hc_hooks hc -> wf_oct st -> wf_oct_val c ->
  gamma_oct st e ->
  gamma_oct_val c cv ->
  gamma_oct (oct_assign_const_hc hc x c st) (env_update e x cv).
Proof.
  intros hc x c st e cv Hhc Hwf Hwc Hg Hcv.
  unfold oct_assign_const_hc.
  apply oct_set_interval_hc_sound.
  - exact Hhc.
  - apply oct_forget_var_hc_wf; assumption.
  - apply oct_forget_var_hc_sound; assumption.
  - unfold env_update. rewrite Z.eqb_refl. exact Hcv.
Qed.

Theorem oct_assign_const_sound : forall x c st e cv,
  wf_oct st -> wf_oct_val c ->
  gamma_oct st e ->
  gamma_oct_val c cv ->
  gamma_oct (oct_assign_const x c st) (env_update e x cv).
Proof.
  intros x c st e cv. apply oct_assign_const_hc_sound. exact oct_hc_default_wf.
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

Lemma oct_self_shift_col_hc_spec : forall hc x neg_x delta a octs,
  wf_oct_hc_hooks hc ->
  wf_ptree octs ->
  (forall k r, pt_find k octs = Some r -> wf_ptree r) ->
  let octs' := oct_self_shift_col_hc hc x neg_x delta a octs in
  wf_ptree octs' /\
  (forall k r, pt_find k octs' = Some r -> wf_ptree r) /\
  (forall k, pt_find k octs' = None <-> pt_find k octs = None) /\
  (forall k b,
     (match pt_find k octs' with Some r => pt_find b r | None => None end) =
     match pt_find k octs with
     | Some r =>
         match pt_find b r with
         | Some d =>
             if Z.ltb a x && Z.eqb k a && Z.eqb b x then
               Some (diamond_self_shift false neg_x delta d)
             else Some d
         | None => None
         end
     | None => None
     end).
Proof.
  intros hc x neg_x delta a octs Hhc Hwo Hrows octs'.
  destruct Hhc as (Hir & _ & _ & Hio & _).
  unfold octs', oct_self_shift_col_hc, oct_map, oct_row in *.
  destruct (Z.ltb a x) eqn:Hlt.
  - destruct (pt_find a octs) as [ra|] eqn:Hfa.
    + destruct (pt_find x ra) as [dx|] eqn:Hfx.
      * pose proof (Hrows a ra Hfa) as Hwra.
        set (r' := pt_add_hc (hc_intern_row hc) x (diamond_self_shift false neg_x delta dx) ra).
        assert (Hwr' : wf_ptree r') by (apply wf_pt_add_hc; [exact Hir | exact Hwra]).
        assert (Hwo' : wf_ptree (pt_add_hc (hc_intern_oct hc) a r' octs))
          by (apply wf_pt_add_hc; [exact Hio | exact Hwo]).
        split; [exact Hwo' | split; [| split]].
        -- intros k r Hfk.
           unfold oct_map, oct_row in *.
           rewrite pt_find_add_hc in Hfk by (exact Hio || exact Hwo).
           destruct (Z.eqb k a); [inversion Hfk; subst; exact Hwr' | exact (Hrows k r Hfk)].
        -- intro k. unfold oct_map, oct_row in *.
           rewrite pt_find_add_hc by (exact Hio || exact Hwo).
           destruct (Z.eqb_spec k a) as [-> | Hne]; [rewrite Hfa; split; discriminate | reflexivity].
        -- intros k b. unfold oct_map, oct_row in *.
           rewrite pt_find_add_hc by (exact Hio || exact Hwo).
           destruct (Z.eqb_spec k a) as [-> | Hne].
           ++ rewrite Hfa. unfold r'.
              rewrite pt_find_add_hc by (exact Hir || exact Hwra).
              destruct (Z.eqb_spec b x) as [-> | Hnb]; [rewrite Hfx; reflexivity | destruct (pt_find b ra); reflexivity].
           ++ simpl. destruct (pt_find k octs) as [rk|]; [destruct (pt_find b rk); reflexivity | reflexivity].
      * split; [exact Hwo | split; [exact Hrows | split; [intro k; reflexivity |]]].
        intros k b. destruct (pt_find k octs) as [rk|] eqn:Hfk; [| reflexivity].
        destruct (pt_find b rk) as [d|] eqn:Hfb; [| reflexivity].
        simpl. destruct (Z.eqb_spec k a) as [-> | Hne]; [| reflexivity].
        destruct (Z.eqb_spec b x) as [-> | Hnb]; [| reflexivity].
        rewrite Hfa in Hfk; inversion Hfk; subst rk. rewrite Hfx in Hfb; discriminate.
    + split; [exact Hwo | split; [exact Hrows | split; [intro k; reflexivity |]]].
      intros k b. destruct (pt_find k octs) as [rk|] eqn:Hfk; [| reflexivity].
      destruct (pt_find b rk) as [d|] eqn:Hfb; [| reflexivity].
      simpl. destruct (Z.eqb_spec k a) as [-> | Hne]; [rewrite Hfa in Hfk; discriminate | reflexivity].
  - split; [exact Hwo | split; [exact Hrows | split; [intro k; reflexivity |]]].
    intros k b. destruct (pt_find k octs) as [rk|]; [destruct (pt_find b rk); reflexivity | reflexivity].
Qed.

Lemma ps_fold_self_shift_col_hc_spec : forall hc x neg_x delta s octs,
  wf_oct_hc_hooks hc ->
  wf_pset s ->
  wf_ptree octs ->
  (forall k r, pt_find k octs = Some r -> wf_ptree r) ->
  let octs' := ps_fold (oct_self_shift_col_hc hc x neg_x delta) s octs in
  wf_ptree octs' /\
  (forall k r, pt_find k octs' = Some r -> wf_ptree r) /\
  (forall k, pt_find k octs' = None <-> pt_find k octs = None) /\
  (forall k b,
     (match pt_find k octs' with Some r => pt_find b r | None => None end) =
     match pt_find k octs with
     | Some r =>
         match pt_find b r with
         | Some d =>
             if ps_mem k s && Z.ltb k x && Z.eqb b x then
               Some (diamond_self_shift false neg_x delta d)
             else Some d
         | None => None
         end
     | None => None
     end).
Proof.
  intros hc x neg_x delta s octs Hhc Hs.
  cbv zeta. unfold oct_map, oct_row in *. revert octs.
  destruct Hs as [| s Hne].
  - intros octs Hwo Hrows. unfold ps_fold; simpl.
    split; [exact Hwo | split; [exact Hrows | split; [intro k; reflexivity |]]].
    intros k b. change (ps_mem k Empty) with false. simpl.
    destruct (pt_find k octs) as [rk|]; [destruct (pt_find b rk); reflexivity | reflexivity].
  - induction Hne as [k0 v0 | p m l r Hm Hp Hmp Hl IHl Hr IHr Hbl Hbr Hpl Hpr Htl Htr]; intros octs Hwo Hrows.
    + unfold ps_fold; simpl.
      destruct (oct_self_shift_col_hc_spec hc x neg_x delta k0 octs Hhc Hwo Hrows)
        as [Hwo' [Hrows' [Hnone Hfind]]].
      split; [exact Hwo' | split; [exact Hrows' | split; [exact Hnone |]]].
      intros k b. rewrite Hfind.
      destruct (pt_find k octs) as [rk|]; [| reflexivity].
      destruct (pt_find b rk) as [d|]; [| reflexivity].
      unfold ps_mem, pt_mem, pt_find; simpl.
      destruct (Z.eqb_spec k k0) as [-> | Hne]; [destruct (Z.ltb k0 x); reflexivity |].
      rewrite andb_false_r; reflexivity.
    + unfold ps_fold in *; simpl.
      destruct (IHl octs Hwo Hrows) as [Hwo1 [Hrows1 [Hnone1 Hfind1]]].
      destruct (IHr _ Hwo1 Hrows1) as [Hwo2 [Hrows2 [Hnone2 Hfind2]]].
      split; [exact Hwo2 | split; [exact Hrows2 | split]].
      * intro k. rewrite Hnone2, Hnone1. reflexivity.
      * intros k b. rewrite Hfind2.
        assert (Hmem_br : ps_mem k (Branch p m l r) =
                          if Z.testbit (encode_key k) m then ps_mem k r else ps_mem k l).
        { unfold ps_mem, pt_mem, pt_find; simpl. destruct (Z.testbit (encode_key k) m); reflexivity. }
        rewrite Hmem_br.
        assert (Hdisj : Z.testbit (encode_key k) m = true -> ps_mem k l = false).
        { intro Hbit. destruct (ps_mem k l) eqn:Hmlk; [| reflexivity].
          apply ps_mem_find_iff in Hmlk.
          assert (Hbr' : wf_ne (Branch p m l r)) by (constructor; assumption).
          pose proof (proj2 (wf_ne_find_l p m l r Hbr' k tt Hmlk)) as Hf.
          rewrite Hbit in Hf; discriminate. }
        assert (Hdisjr : Z.testbit (encode_key k) m = false -> ps_mem k r = false).
        { intro Hbit. destruct (ps_mem k r) eqn:Hmrk; [| reflexivity].
          apply ps_mem_find_iff in Hmrk.
          assert (Hbr' : wf_ne (Branch p m l r)) by (constructor; assumption).
          pose proof (proj2 (wf_ne_find_r p m l r Hbr' k tt Hmrk)) as Hf.
          rewrite Hbit in Hf; discriminate. }
        specialize (Hfind1 k b).
        match type of Hfind1 with
        | (match ?e with Some _ => _ | None => _ end) = _ => destruct e as [rk1|] eqn:Hfk1
        end.
        -- destruct (pt_find b rk1) as [d1|] eqn:Hfb1.
           ++ destruct (pt_find k octs) as [rk0|] eqn:Hfk0; [| discriminate].
              destruct (pt_find b rk0) as [d0|] eqn:Hfb0; [| discriminate].
              destruct (Z.testbit (encode_key k) m) eqn:Hbit.
              ** rewrite (Hdisj eq_refl) in Hfind1. simpl in Hfind1. inversion Hfind1; subst d1. reflexivity.
              ** rewrite (Hdisjr eq_refl). simpl. exact Hfind1.
           ++ destruct (pt_find k octs) as [rk0|] eqn:Hfk0; [| reflexivity].
              destruct (pt_find b rk0) as [d0|] eqn:Hfb0; [| reflexivity].
              destruct (ps_mem k l && Z.ltb k x && Z.eqb b x); discriminate.
        -- apply Hnone1 in Hfk1. rewrite Hfk1. reflexivity.
Qed.

Lemma oct_self_shift_octs_hc_spec : forall hc x neg_x delta st,
  wf_oct_hc_hooks hc -> wf_oct st ->
  let octs' := oct_self_shift_octs_hc hc x neg_x delta st in
  wf_ptree octs' /\
  (forall k r, pt_find k octs' = Some r -> wf_ptree r /\ r <> Empty) /\
  (forall p,
     (match pt_find p.(vp_fst) octs' with Some r => pt_find p.(vp_snd) r | None => None end) =
     match oct_find p st with
     | Some d =>
         Some (if Z.eqb p.(vp_fst) x then diamond_self_shift true neg_x delta d
               else if Z.eqb p.(vp_snd) x then diamond_self_shift false neg_x delta d
               else d)
     | None => None
     end).
Proof.
  intros hc x neg_x delta st Hhc Hwf octs'.
  unfold octs', oct_self_shift_octs_hc.
  destruct Hwf as [Hwo [Hrows [Hwi [Hif [Hwr [Hrf [Hwd Hdf]]]]]]].
  assert (Hrows_wf : forall k r, pt_find k (os_octs st) = Some r -> wf_ptree r).
  { intros k r Hk. exact (proj1 (Hrows k r Hk)). }
  set (octs1 := match pt_find x (os_octs st) with
                | Some r =>
                    pt_add_hc (hc_intern_oct hc) x
                      (pt_map_hc (hc_intern_row hc) (diamond_self_shift true neg_x delta) r)
                      (os_octs st)
                | None => os_octs st
                end).
  assert (Hocts1 : wf_ptree octs1 /\
                   (forall k r, pt_find k octs1 = Some r -> wf_ptree r) /\
                   (forall k, pt_find k octs1 = None <-> pt_find k (os_octs st) = None) /\
                   (forall a b,
                      (match pt_find a octs1 with Some r => pt_find b r | None => None end) =
                      match pt_find a (os_octs st) with
                      | Some r =>
                          match pt_find b r with
                          | Some d =>
                              Some (if Z.eqb a x then diamond_self_shift true neg_x delta d else d)
                          | None => None
                          end
                      | None => None
                      end)).
  { subst octs1. unfold oct_map, oct_row in *.
    assert (Hir : forall t, hc_intern_row hc t = t) by (destruct Hhc as (Hir & _); exact Hir).
    assert (Hio : forall t, hc_intern_oct hc t = t) by (destruct Hhc as (_ & _ & _ & Hio & _); exact Hio).
    match goal with
    | |- context [match ?e with Some _ => _ | None => _ end] => destruct e as [rx|] eqn:Hfx
    end.
    - pose proof (Hrows_wf x rx Hfx) as Hwrx.
      set (rx' := pt_map_hc (hc_intern_row hc) (diamond_self_shift true neg_x delta) rx).
      assert (Hwrx' : wf_ptree rx') by (apply wf_pt_mapi_hc; [exact Hir | exact Hwrx]).
      split; [apply wf_pt_add_hc; [exact Hio | exact Hwo] | split; [| split]].
      + intros k r Hfk. unfold oct_map, oct_row in *.
        rewrite pt_find_add_hc in Hfk by (exact Hio || exact Hwo).
        destruct (Z.eqb k x); [inversion Hfk; subst; exact Hwrx' | exact (Hrows_wf k r Hfk)].
      + intro k. unfold oct_map, oct_row in *.
        rewrite pt_find_add_hc by (exact Hio || exact Hwo).
        destruct (Z.eqb_spec k x) as [-> | Hne]; [rewrite Hfx; split; discriminate | reflexivity].
      + intros a b. unfold oct_map, oct_row in *.
        rewrite pt_find_add_hc by (exact Hio || exact Hwo).
        destruct (Z.eqb_spec a x) as [-> | Hne].
        * rewrite Hfx. unfold rx', pt_map_hc.
          rewrite pt_find_mapi_hc by (exact Hir).
          destruct (pt_find b rx); reflexivity.
        * change (@pt_find (ptree diamond) a (os_octs st)) with (@pt_find oct_row a (os_octs st)).
          destruct (@pt_find oct_row a (os_octs st)) as [ra|]; [destruct (pt_find b ra); reflexivity | reflexivity].
    - split; [exact Hwo | split; [exact Hrows_wf | split; [intro k; reflexivity |]]].
      intros a b. change (@pt_find (ptree diamond) a (os_octs st)) with (@pt_find oct_row a (os_octs st)).
      destruct (@pt_find oct_row a (os_octs st)) as [ra|] eqn:Hfa; [| reflexivity].
      destruct (pt_find b ra) as [d|]; [| reflexivity].
      destruct (Z.eqb_spec a x) as [-> | Hne]; [change (@pt_find (ptree diamond)) with (@pt_find oct_row) in Hfx; rewrite Hfx in Hfa; discriminate | reflexivity]. }
  destruct Hocts1 as [Hwo1 [Hrows1 [Hnone1 Hfind1]]].
  assert (Hrel_wf : wf_pset (rel_find_set x st)).
  { unfold rel_find_set. destruct (pt_find x (os_rels st)) as [rs|] eqn:Hfr;
      [exact (Hrf x rs Hfr) | constructor]. }
  destruct (ps_fold_self_shift_col_hc_spec hc x neg_x delta (rel_find_set x st) octs1 Hhc Hrel_wf Hwo1 Hrows1)
    as [Hwo2 [Hrows2 [Hnone2 Hfind2]]].
  change (@pt_find (ptree diamond)) with (@pt_find oct_row) in *.
  fold octs1.
  split; [exact Hwo2 | split].
  - intros k r Hfk. split; [exact (Hrows2 k r Hfk) |].
    intro Hemp; subst r.
    assert (Horig_some : exists r0, pt_find k (os_octs st) = Some r0).
    { destruct (pt_find k (os_octs st)) as [r0|] eqn:Horig; [exists r0; reflexivity |].
      apply Hnone1 in Horig. apply Hnone2 in Horig. rewrite Horig in Hfk; discriminate. }
    destruct Horig_some as [r0 Hfr0].
    destruct (Hrows k r0 Hfr0) as [Hwr0 [Hne0 _]].
    assert (Hex : exists b d0, pt_find b r0 = Some d0).
    { clear - Hwr0 Hne0. destruct Hwr0 as [| t Hnet]; [contradiction |].
      clear Hne0. induction Hnet as [kb db | p0 b0 l0 r0' ? ? ? ? IHl0 ? ? ? ? ? ? ? ?].
      - exists kb, db. unfold pt_find; simpl. rewrite Z.eqb_refl. reflexivity.
      - destruct IHl0 as [kb [db Hkb]]. exists kb, db.
        assert (Hbr' : wf_ne (Branch p0 b0 l0 r0')) by (constructor; assumption).
        pose proof (proj2 (wf_ne_find_l p0 b0 l0 r0' Hbr' kb db Hkb)) as Hbit.
        unfold pt_find; simpl. rewrite Hbit. exact Hkb. }
    destruct Hex as [b [d0 Hbd0]].
    specialize (Hfind2 k b). rewrite Hfk in Hfind2. simpl in Hfind2.
    specialize (Hfind1 k b). rewrite Hfr0, Hbd0 in Hfind1.
    destruct (pt_find k octs1) as [rk1|] eqn:Hfk1; [| discriminate].
    destruct (pt_find b rk1) as [d1|] eqn:Hfb1; [| discriminate].
    destruct (ps_mem k (rel_find_set x st) && Z.ltb k x && Z.eqb b x); discriminate.
  - intros [a b]. simpl. unfold oct_find; simpl.
    change (@pt_find (ptree diamond)) with (@pt_find oct_row) in *.
    rewrite Hfind2.
    specialize (Hfind1 a b).
    destruct (pt_find a octs1) as [ra1|] eqn:Hfa1.
    + destruct (pt_find b ra1) as [d1|] eqn:Hfb1.
      * destruct (pt_find a (os_octs st)) as [ra0|] eqn:Hfa0; [| discriminate].
        destruct (pt_find b ra0) as [d0|] eqn:Hfb0; [| discriminate].
        destruct (Hrows a ra0 Hfa0) as [_ [_ Hent]].
        destruct (Hent b d0 Hfb0) as [Hab [_ [_ Hma]]].
        inversion Hfind1; subst d1.
        destruct (Z.eqb_spec a x) as [-> | Hna].
        -- assert (Hbx : Z.eqb b x = false) by (apply Z.eqb_neq; lia).
           rewrite Hbx, andb_false_r. reflexivity.
        -- destruct (Z.eqb_spec b x) as [-> | Hnb].
           ++ rewrite Hma. rewrite (proj2 (Z.ltb_lt a x) Hab). reflexivity.
           ++ rewrite andb_false_r. reflexivity.
      * destruct (pt_find a (os_octs st)) as [ra0|] eqn:Hfa0; [| reflexivity].
        destruct (pt_find b ra0) as [d0|] eqn:Hfb0; [discriminate | reflexivity].
    + apply Hnone1 in Hfa1. rewrite Hfa1. reflexivity.
Qed.

Theorem oct_assign_self_shift_hc_wf : forall hc x neg_x delta st,
  wf_oct_hc_hooks hc -> wf_oct st -> wf_oct_val delta ->
  wf_oct (oct_assign_self_shift_hc hc x neg_x delta st).
Proof.
  intros hc x neg_x delta st Hhc Hwf Hwdel.
  assert (Hwf_octs : wf_oct (mk_oct_state (oct_self_shift_octs_hc hc x neg_x delta st)
                                          st.(os_itvs) st.(os_rels) st.(os_deps))).
  { destruct (oct_self_shift_octs_hc_spec hc x neg_x delta st Hhc Hwf) as [Hwo' [Hrows' Hfind']].
    destruct Hwf as [Hwo [Hrows [Hwi [Hif [Hwr [Hrf [Hwd Hdf]]]]]]].
    split; [exact Hwo' | split; [| split; [exact Hwi | split; [exact Hif | split; [exact Hwr | split; [exact Hrf | split; [exact Hwd | exact Hdf]]]]]]].
    intros a r Hfa. cbn [os_octs] in Hfa.
    destruct (Hrows' a r Hfa) as [Hwr' Hne'].
    split; [exact Hwr' | split; [exact Hne' |]].
    intros b d Hfb.
    specialize (Hfind' (mk_pair a b)). simpl in Hfind'.
    rewrite Hfa, Hfb in Hfind'.
    unfold oct_find in Hfind'; simpl in Hfind'.
    destruct (pt_find a (os_octs st)) as [r0|] eqn:Hfa0; [| discriminate].
    destruct (pt_find b r0) as [d0|] eqn:Hfb0; [| discriminate].
    inversion Hfind'; subst d.
    destruct (Hrows a r0 Hfa0) as [_ [_ Hent]].
    destruct (Hent b d0 Hfb0) as [Hab [Hwd0 [Hmb Hma]]].
    split; [exact Hab | split; [| split; assumption]].
    destruct (Z.eqb a x); [apply diamond_self_shift_wf; assumption |].
    destruct (Z.eqb b x); [apply diamond_self_shift_wf; assumption | exact Hwd0]. }
  unfold oct_assign_self_shift_hc.
  destruct (itv_find x st) as [vx |] eqn:Hfx; [| exact Hwf_octs].
  destruct (var_kind_eqb (ov_kind vx) (ov_kind delta)).
  - apply oct_set_interval_hc_wf; [exact Hhc | exact Hwf_octs |].
    pose proof (wf_oct_itv_inv st x vx Hwf Hfx) as Hwvx.
    destruct neg_x; [apply ov_sub_wf; [apply ov_neg_wf; exact Hwvx | exact Hwdel]
                    | apply ov_sub_wf; assumption].
  - destruct Hwf_octs as [Hwo [Hrows [Hwi [Hif [Hwr [Hrf [Hwd Hdf]]]]]]].
    assert (Hii : forall t, hc_intern_itv hc t = t) by (destruct Hhc as (_ & _ & _ & _ & _ & Hii & _); exact Hii).
    split; [exact Hwo | split; [exact Hrows | split; [| split; [| split; [exact Hwr | split; [exact Hrf | split; [exact Hwd | exact Hdf]]]]]]].
    + apply wf_pt_remove_hc; [exact Hii | exact Hwi].
    + intros v ov Hfv. cbn [os_itvs] in Hfv. unfold itv_map in *.
      rewrite pt_find_remove_hc in Hfv by (exact Hii || exact Hwi).
      destruct (Z.eqb v x); [discriminate | exact (Hif v ov Hfv)].
Qed.

Theorem oct_assign_self_shift_wf : forall x neg_x delta st,
  wf_oct st -> wf_oct_val delta ->
  wf_oct (oct_assign_self_shift x neg_x delta st).
Proof.
  intros x neg_x delta st. apply oct_assign_self_shift_hc_wf. exact oct_hc_default_wf.
Qed.

Theorem oct_assign_self_shift_hc_sound_discrete : forall hc x (neg_x : bool) td st e dval,
  wf_oct_hc_hooks hc ->
  wf_oct st -> int_only_oct st -> IvalSpec.wf td ->
  gamma_oct_int st e ->
  IvalSpec.gamma td dval ->
  let x' := (if neg_x then - e x else e x) - dval in
  gamma_oct_int (oct_assign_self_shift_hc hc x neg_x (OVInt td) st) (env_update_Z e x x').
Proof.
  intros hc x neg_x td st e dval Hhc Hwf Hint Hwtd Hg Hgd x'.
  destruct (oct_self_shift_octs_hc_spec hc x neg_x (OVInt td) st Hhc Hwf) as [_ [_ Hfind']].
  assert (Hbase_oct : forall p d',
            (match pt_find p.(vp_fst) (oct_self_shift_octs_hc hc x neg_x (OVInt td) st) with
             | Some r => pt_find p.(vp_snd) r | None => None end) = Some d' ->
            gamma_diamond_int d' (env_update_Z e x x' p.(vp_fst)) (env_update_Z e x x' p.(vp_snd))).
  { intros p d' Hf. rewrite Hfind' in Hf.
    destruct (oct_find p st) as [d0 |] eqn:Hf0; [| discriminate].
    inversion Hf; subst d'.
    destruct (wf_oct_find_inv st p d0 Hwf Hf0) as [Hwp [Hwd0 _]].
    pose proof (oct_find_int_only p d0 st Hint Hf0) as Hkd0.
    destruct d0 as [[da | ?] [ds | ?]]; destruct Hwd0 as [? [Hwda Hwds]];
      unfold diamond_kind in *; simpl in *; try discriminate.
    destruct Hg as [Ho _]. pose proof (Ho p _ Hf0) as [Hgda Hgds].
    unfold env_update_Z, wf_pair in *.
    destruct (Z.eqb_spec (vp_fst p) x) as [Hfst | Hnfst].
    - assert (Hsnd : Z.eqb (vp_snd p) x = false) by (apply Z.eqb_neq; lia).
      rewrite Hsnd. subst x'. rewrite <- Hfst. unfold diamond_self_shift; simpl.
      destruct neg_x; unfold gamma_diamond_int; simpl; split.
      + replace (- e (vp_fst p) - dval + e (vp_snd p))
          with (- (e (vp_fst p) - e (vp_snd p)) - dval) by lia.
        apply IvalArith.sub_sound; [apply IvalArith.neg_wf; exact Hwds | exact Hwtd | | exact Hgd].
        apply IvalArith.neg_sound; assumption.
      + replace (- e (vp_fst p) - dval - e (vp_snd p))
          with (- (e (vp_fst p) + e (vp_snd p)) - dval) by lia.
        apply IvalArith.sub_sound; [apply IvalArith.neg_wf; exact Hwda | exact Hwtd | | exact Hgd].
        apply IvalArith.neg_sound; assumption.
      + replace (e (vp_fst p) - dval + e (vp_snd p))
          with ((e (vp_fst p) + e (vp_snd p)) - dval) by lia.
        apply IvalArith.sub_sound; assumption.
      + replace (e (vp_fst p) - dval - e (vp_snd p))
          with ((e (vp_fst p) - e (vp_snd p)) - dval) by lia.
        apply IvalArith.sub_sound; assumption.
    - destruct (Z.eqb_spec (vp_snd p) x) as [Hsnd | Hnsnd].
      + subst x'. rewrite <- Hsnd. unfold diamond_self_shift; simpl.
        destruct neg_x; unfold gamma_diamond_int; simpl; split.
        * replace (e (vp_fst p) + (- e (vp_snd p) - dval))
            with ((e (vp_fst p) - e (vp_snd p)) - dval) by lia.
          apply IvalArith.sub_sound; assumption.
        * replace (e (vp_fst p) - (- e (vp_snd p) - dval))
            with ((e (vp_fst p) + e (vp_snd p)) + dval) by lia.
          apply IvalArith.add_sound; assumption.
        * replace (e (vp_fst p) + (e (vp_snd p) - dval))
            with ((e (vp_fst p) + e (vp_snd p)) - dval) by lia.
          apply IvalArith.sub_sound; assumption.
        * replace (e (vp_fst p) - (e (vp_snd p) - dval))
            with ((e (vp_fst p) - e (vp_snd p)) + dval) by lia.
          apply IvalArith.add_sound; assumption.
      + split; assumption. }
  unfold oct_assign_self_shift_hc.
  destruct (itv_find x st) as [vx |] eqn:Hfx.
  - pose proof (itv_find_int_only x vx st Hint Hfx) as Hkx.
    destruct vx as [tx | ?]; simpl in Hkx; [| discriminate].
    pose proof (itv_find_wf_int x tx st Hwf Hfx) as Hwtx.
    destruct Hg as [_ Hi]. pose proof (Hi x _ Hfx) as Hgx.
    destruct Hwf as [_ [_ [Hwi _]]].
    assert (Hii : forall t, hc_intern_itv hc t = t) by (destruct Hhc as (_ & _ & _ & _ & _ & Hii & _); exact Hii).
    unfold oct_set_interval_hc, gamma_oct_int, oct_find, itv_find in *; simpl in *.
    split; [exact Hbase_oct |].
    intros w ov Hf.
    destruct neg_x; simpl in Hf.
    + destruct (itv_is_top (IvalArith.sub (IvalArith.neg tx) td)).
      * unfold itv_map in *.
        rewrite pt_find_remove_hc in Hf by (exact Hii || exact Hwi).
        destruct (Z.eqb w x) eqn:Hwx; [discriminate |].
        unfold env_update_Z; rewrite Hwx. exact (Hi w ov Hf).
      * unfold itv_map in *.
        rewrite pt_find_add_hc in Hf by (exact Hii || exact Hwi).
        destruct (Z.eqb_spec w x) as [-> | Hne].
        -- inversion Hf; subst ov. unfold env_update_Z. rewrite Z.eqb_refl.
           subst x'. apply IvalArith.sub_sound;
             [apply IvalArith.neg_wf; exact Hwtx | exact Hwtd | apply IvalArith.neg_sound; assumption | exact Hgd].
        -- unfold env_update_Z. rewrite (proj2 (Z.eqb_neq w x) Hne). exact (Hi w ov Hf).
    + destruct (itv_is_top (IvalArith.sub tx td)).
      * unfold itv_map in *.
        rewrite pt_find_remove_hc in Hf by (exact Hii || exact Hwi).
        destruct (Z.eqb w x) eqn:Hwx; [discriminate |].
        unfold env_update_Z; rewrite Hwx. exact (Hi w ov Hf).
      * unfold itv_map in *.
        rewrite pt_find_add_hc in Hf by (exact Hii || exact Hwi).
        destruct (Z.eqb_spec w x) as [-> | Hne].
        -- inversion Hf; subst ov. unfold env_update_Z. rewrite Z.eqb_refl.
           subst x'. apply IvalArith.sub_sound; assumption.
        -- unfold env_update_Z. rewrite (proj2 (Z.eqb_neq w x) Hne). exact (Hi w ov Hf).
  - destruct Hg as [_ Hi].
    unfold gamma_oct_int, oct_find, itv_find in *; simpl in *.
    split; [exact Hbase_oct |].
    intros w ov Hf.
    unfold env_update_Z. destruct (Z.eqb_spec w x) as [-> | Hne].
    + rewrite Hfx in Hf; discriminate.
    + exact (Hi w ov Hf).
Qed.

Theorem oct_assign_self_shift_sound_discrete : forall x (neg_x : bool) td st e dval,
  wf_oct st -> int_only_oct st -> IvalSpec.wf td ->
  gamma_oct_int st e ->
  IvalSpec.gamma td dval ->
  let x' := (if neg_x then - e x else e x) - dval in
  gamma_oct_int (oct_assign_self_shift x neg_x (OVInt td) st) (env_update_Z e x x').
Proof.
  intros x neg_x td st e dval. apply oct_assign_self_shift_hc_sound_discrete. exact oct_hc_default_wf.
Qed.

Theorem oct_assign_copy_offset_hc_wf : forall hc saturate x y neg_y c st st',
  wf_oct_hc_hooks hc -> wf_oct st -> wf_oct_val c ->
  oct_assign_copy_offset_hc hc saturate x y neg_y c st = OVal st' ->
  wf_oct st'.
Proof.
  intros hc saturate x y neg_y c st st' Hhc Hwf Hwc Heq.
  unfold oct_assign_copy_offset_hc in Heq.
  destruct (Z.eqb x y).
  - inversion Heq; subst.
    apply oct_assign_self_shift_hc_wf; [exact Hhc | exact Hwf | apply ov_neg_wf; exact Hwc].
  - set (st1 := oct_forget_var_hc hc x st) in Heq.
    assert (Hwf1 : wf_oct st1) by (apply oct_forget_var_hc_wf; assumption).
    set (st2 := match itv_find y st with
                | Some vy =>
                    if var_kind_eqb (ov_kind vy) (ov_kind c) then
                      let vx := if neg_y then ov_add (ov_neg vy) c else ov_add vy c in
                      oct_set_interval_hc hc x vx st1
                    else st1
                | None => st1
                end) in Heq.
    assert (Hwf2 : wf_oct st2).
    { subst st2.
      destruct (itv_find y st) as [vy |] eqn:Hfy; [| exact Hwf1].
      destruct (var_kind_eqb (ov_kind vy) (ov_kind c)); [| exact Hwf1].
      pose proof (wf_oct_itv_inv st y vy Hwf Hfy) as Hwy.
      apply oct_set_interval_hc_wf; [exact Hhc | exact Hwf1 |].
      destruct neg_y; [apply ov_add_wf; [apply ov_neg_wf; exact Hwy | exact Hwc]
                      | apply ov_add_wf; assumption]. }
    eapply oct_add_hc_wf; [exact Hhc | exact Hwf2 | exact Hwc | exact Heq].
Qed.

Theorem oct_assign_copy_offset_wf : forall saturate x y neg_y c st st',
  wf_oct st -> wf_oct_val c ->
  oct_assign_copy_offset saturate x y neg_y c st = OVal st' ->
  wf_oct st'.
Proof.
  intros saturate x y neg_y c st st'. apply oct_assign_copy_offset_hc_wf. exact oct_hc_default_wf.
Qed.

Theorem oct_assign_copy_offset_hc_sound_discrete : forall hc saturate x y (neg_y : bool) tc st e cval,
  wf_oct_hc_hooks hc ->
  wf_oct st -> int_only_oct st -> IvalSpec.wf tc ->
  gamma_oct_int st e ->
  IvalSpec.gamma tc cval ->
  let x' := (if neg_y then - e y else e y) + cval in
  exists st',
    oct_assign_copy_offset_hc hc saturate x y neg_y (OVInt tc) st = OVal st' /\
    gamma_oct_int st' (env_update_Z e x x').
Proof.
  intros hc saturate x y neg_y tc st e cval Hhc Hwf Hint Hwtc Hg Hgc x'.
  unfold oct_assign_copy_offset_hc.
  destruct (Z.eqb_spec x y) as [-> | Hne].
  - eexists. split; [reflexivity |].
    pose proof (oct_assign_self_shift_hc_sound_discrete hc y neg_y (IvalArith.neg tc) st e (- cval)
                  Hhc Hwf Hint (IvalArith.neg_wf tc Hwtc) Hg
                  (IvalArith.neg_sound tc Hwtc cval Hgc)) as Hs.
    replace ((if neg_y then - e y else e y) - - cval) with x' in Hs by (subst x'; destruct neg_y; lia).
    exact Hs.
  - set (st1 := oct_forget_var_hc hc x st).
    assert (Hwf1 : wf_oct st1) by (apply oct_forget_var_hc_wf; assumption).
    assert (Hint1 : int_only_oct st1) by (apply oct_forget_var_hc_int_only; assumption).
    assert (Hg1 : gamma_oct_int st1 (env_update_Z e x x'))
      by (apply oct_forget_var_hc_sound_discrete; assumption).
    set (st2 := match itv_find y st with
                | Some vy =>
                    if var_kind_eqb (ov_kind vy) (ov_kind (OVInt tc)) then
                      let vx := if neg_y then ov_add (ov_neg vy) (OVInt tc) else ov_add vy (OVInt tc) in
                      oct_set_interval_hc hc x vx st1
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
      - apply oct_set_interval_hc_wf; [exact Hhc | exact Hwf1 | exact Hwtx].
      - apply oct_set_interval_hc_int_only; assumption.
      - apply oct_set_interval_hc_sound_discrete; assumption. }
    destruct Hst2 as [Hwf2 [Hint2 Hg2]].
    apply oct_add_hc_sound_discrete; [exact Hhc | exact Hwf2 | exact Hint2 | exact Hwtc | exact Hg2 |].
    unfold env_update_Z. rewrite Z.eqb_refl.
    rewrite (proj2 (Z.eqb_neq y x) ltac:(lia)).
    subst x'. destruct neg_y.
    + replace (- e y + cval + e y) with cval by lia. exact Hgc.
    + replace (e y + cval - e y) with cval by lia. exact Hgc.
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
  intros saturate x y neg_y tc st e cval.
  apply oct_assign_copy_offset_hc_sound_discrete. exact oct_hc_default_wf.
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

Theorem oct_assign_int_checked_hc_wf : forall hc saturate bits signed x y neg_y c st st',
  wf_oct_hc_hooks hc -> wf_oct st ->
  oct_assign_int_checked_hc hc saturate bits signed x y neg_y c st = OVal st' ->
  wf_oct st'.
Proof.
  intros hc saturate bits signed x y neg_y c st st' Hhc Hwf Heq.
  unfold oct_assign_int_checked_hc in Heq.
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
  - eapply oct_assign_copy_offset_hc_wf; [exact Hhc | exact Hwf | apply ov_singleton_int_wf | exact Heq].
  - inversion Heq; subst.
    apply oct_assign_const_hc_wf; [exact Hhc | exact Hwf |].
    destruct (Z.leb_spec 1 bits) as [Hb | _]; [| apply IvalSpec.top_wf].
    simpl. apply IvalArith.cast_wf; assumption.
Qed.

Theorem oct_assign_int_checked_wf : forall saturate bits signed x y neg_y c st st',
  wf_oct st ->
  oct_assign_int_checked saturate bits signed x y neg_y c st = OVal st' ->
  wf_oct st'.
Proof.
  intros saturate bits signed x y neg_y c st st'.
  apply oct_assign_int_checked_hc_wf. exact oct_hc_default_wf.
Qed.

Theorem oct_assign_int_checked_hc_sound_discrete : forall hc saturate bits signed x y (neg_y : bool) c st e,
  wf_oct_hc_hooks hc ->
  1 <= bits ->
  wf_oct st -> int_only_oct st ->
  gamma_oct_int st e ->
  let v_math := (if neg_y then - e y else e y) + c in
  let v_c99 := IvalSpec.z_cast bits signed v_math in
  exists st',
    oct_assign_int_checked_hc hc saturate bits signed x y neg_y c st = OVal st' /\
    gamma_oct_int st' (env_update_Z e x v_c99).
Proof.
  intros hc saturate bits signed x y neg_y c st e Hhc Hbits Hwf Hint Hg v_math v_c99.
  unfold oct_assign_int_checked_hc.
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
    apply oct_assign_copy_offset_hc_sound_discrete;
      [exact Hhc | exact Hwf | exact Hint | apply IvalSpec.inject_singleton_wf | exact Hg | apply IvalSpec.inject_singleton_sound; reflexivity].
  - destruct (Z.leb_spec 1 bits) as [_ | Hbad]; [| lia].
    eexists. split; [reflexivity |].
    apply oct_assign_const_hc_sound_discrete; [exact Hhc | exact Hwf | exact Hg |].
    apply IvalArith.cast_sound; assumption.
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
  intros saturate bits signed x y neg_y c st e.
  apply oct_assign_int_checked_hc_sound_discrete. exact oct_hc_default_wf.
Qed.
