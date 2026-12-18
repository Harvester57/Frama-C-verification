From Stdlib Require Import ZArith Reals Lra Lia Bool List.
From Flocq Require Import Core.Core IEEE754.Binary IEEE754.BinarySingleNaN IEEE754.Bits.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith IvalBitwise IvalBackward.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalCast.
From CvalueVerified Require Import CvalTypes IntSet.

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
Local Arguments is_contains_non_zero _ : simpl never.
Local Arguments is_promote_or_set _ _ : simpl never.

(** ========================================================================= *)
(** Unified Ival domain: Int_set + IvalSpec.itv + FvalSpec.fval (f32 / f64).  *)
(** All discrete theorems are Closed under the global context; only theorems  *)
(** invoking Flocq real-valued rounding ([flt_of_Z_mono]) depend on the four  *)
(** standard [Stdlib.Reals] axioms.                                           *)
(** ========================================================================= *)

(** Precision witnesses for binary32 (24, 128) and binary64 (53, 1024). *)

Lemma f32_prec_gt_1 : 1 < 24. Proof. lia. Qed.
Lemma f32_prec_lt_emax : 24 < 128. Proof. lia. Qed.
Lemma f64_prec_gt_1 : 1 < 53. Proof. lia. Qed.
Lemma f64_prec_lt_emax : 53 < 1024. Proof. lia. Qed.

(** Internal conversion helpers between [ival] and [IvalSpec.itv]. *)

Definition iv_to_itv_opt (v : ival) : option IvalSpec.itv :=
  match v with
  | ISet [] => None
  | ISet s => Some (is_to_itv s)
  | ITop t => Some t
  | IFloat32 _ | IFloat64 _ => None
  end.

Definition iv_of_itv (sc : Z) (t : IvalSpec.itv) : ival :=
  match is_of_itv_opt sc t with
  | Some s => ISet s
  | None => ITop t
  end.

Definition iv_of_itv_or_bottom (sc : Z) (ob : IvalSpec.or_bottom IvalSpec.itv) : ival :=
  match ob with
  | IvalSpec.Bottom => ISet []
  | IvalSpec.Value t => iv_of_itv sc t
  end.

Lemma iv_to_itv_opt_wf : forall sc v t,
  wf_ival sc v -> iv_to_itv_opt v = Some t -> IvalSpec.wf t.
Proof.
  intros sc v t Hwf Heq.
  destruct v as [[| x xs] | fv | fv | iv]; simpl in Heq; try discriminate.
  - inversion Heq; subst. destruct Hwf as [Hsort _]. apply is_to_itv_wf. exact Hsort.
  - inversion Heq; subst. exact Hwf.
Qed.

Lemma iv_to_itv_opt_sound : forall sc v z,
  wf_ival sc v -> gamma_ival_int v z ->
  exists t, iv_to_itv_opt v = Some t /\ IvalSpec.gamma t z.
Proof.
  intros sc v z Hwf Hz.
  destruct v as [[| x xs] | fv | fv | iv]; unfold gamma_ival_int, gamma_ival in Hz;
    try contradiction.
  - exists (is_to_itv (x :: xs)). split; [reflexivity |].
    destruct Hwf as [Hsort _]. apply is_to_itv_sound; assumption.
  - exists iv. split; [reflexivity | exact Hz].
Qed.

Lemma iv_of_itv_wf : forall sc t,
  IvalSpec.wf t -> wf_ival sc (iv_of_itv sc t).
Proof.
  intros sc t Hwf. unfold iv_of_itv.
  destruct (is_of_itv_opt sc t) as [s|] eqn:Heq.
  - eapply is_of_itv_opt_wf; eassumption.
  - exact Hwf.
Qed.

Lemma iv_of_itv_sound : forall sc t z,
  IvalSpec.wf t ->
  (gamma_ival_int (iv_of_itv sc t) z <-> IvalSpec.gamma t z).
Proof.
  intros sc t z Hwf. unfold iv_of_itv, gamma_ival_int, gamma_ival.
  destruct (is_of_itv_opt sc t) as [s|] eqn:Heq.
  - eapply is_of_itv_opt_sound; eassumption.
  - reflexivity.
Qed.

Lemma iv_of_itv_or_bottom_wf : forall sc ob,
  0 <= sc ->
  (forall t, ob = IvalSpec.Value t -> IvalSpec.wf t) ->
  wf_ival sc (iv_of_itv_or_bottom sc ob).
Proof.
  intros sc [| t] Hsc Hwf; simpl.
  - apply is_empty_wf. exact Hsc.
  - apply iv_of_itv_wf. apply Hwf. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 1: Constructors and Predicates                                    *)
(** ========================================================================= *)

Definition iv_bottom : ival := ISet [].

Definition iv_zero : ival := ISet [0].

Definition iv_one : ival := ISet [1].

Definition iv_top : ival := ITop IvalSpec.top.

Definition iv_inject_singleton (sc : Z) (z : Z) : ival :=
  is_promote_or_set sc (is_singleton z).

Definition iv_inject_set (sc : Z) (l : list Z) : ival :=
  is_promote_or_set sc (is_of_list l).

Definition iv_inject_range (sc : Z) (mn mx : option Z) : ival :=
  match mn, mx with
  | Some a, Some b =>
      if Z.ltb b a then iv_bottom
      else iv_of_itv sc (IvalSpec.inject_range mn mx)
  | _, _ => iv_of_itv sc (IvalSpec.inject_range mn mx)
  end.

Definition iv_inject_interval (sc : Z) (mn mx : option Z) (r m : Z) : ival :=
  iv_of_itv_or_bottom sc (IvalSpec.make mn mx r m).

Definition iv_inject_float32 (fv : FvalSpec.fval 24 128) : ival :=
  IFloat32 fv.

Definition iv_inject_float64 (fv : FvalSpec.fval 53 1024) : ival :=
  IFloat64 fv.

Definition iv_is_bottom (v : ival) : bool :=
  match v with
  | ISet [] => true
  | _ => false
  end.

Definition iv_is_zero (v : ival) : bool :=
  match v with
  | ISet [0] => true
  | ITop t =>
      match t.(IvalSpec.min), t.(IvalSpec.max) with
      | Some 0, Some 0 => true
      | _, _ => false
      end
  | _ => false
  end.

Definition iv_is_top (v : ival) : bool :=
  match v with
  | ITop t =>
      match t.(IvalSpec.min), t.(IvalSpec.max) with
      | None, None => Z.eqb t.(IvalSpec.rem) 0 && Z.eqb t.(IvalSpec.modu) 1
      | _, _ => false
      end
  | _ => false
  end.

Definition iv_is_int (v : ival) : bool :=
  match v with
  | ISet _ | ITop _ => true
  | IFloat32 _ | IFloat64 _ => false
  end.

Definition iv_is_float (v : ival) : bool :=
  match v with
  | IFloat32 _ | IFloat64 _ => true
  | ISet _ | ITop _ => false
  end.

Definition iv_contains_zero (v : ival) : bool :=
  match v with
  | ISet s => is_mem 0 s
  | ITop t => IvalSpec.mem 0 t
  | IFloat32 fv => FvalSpec.contains_a_zero 24 128 fv
  | IFloat64 fv => FvalSpec.contains_a_zero 53 1024 fv
  end.

Definition iv_contains_non_zero (v : ival) : bool :=
  match v with
  | ISet s => is_contains_non_zero s
  | ITop t =>
      match t.(IvalSpec.min), t.(IvalSpec.max) with
      | Some 0, Some 0 => false
      | _, _ => true
      end
  | IFloat32 fv => FvalSpec.contains_non_zero 24 128 fv
  | IFloat64 fv => FvalSpec.contains_non_zero 53 1024 fv
  end.

Definition iv_cardinal_zero_or_one (v : ival) : bool :=
  match v with
  | ISet s => is_cardinal_zero_or_one s
  | ITop t =>
      match t.(IvalSpec.min), t.(IvalSpec.max) with
      | Some a, Some b => Z.eqb a b
      | _, _ => false
      end
  | IFloat32 fv =>
      match fv with
      | FNaN => false
      | FItv lo hi hn => negb hn && flt_eqb 24 128 lo hi
      end
  | IFloat64 fv =>
      match fv with
      | FNaN => false
      | FItv lo hi hn => negb hn && flt_eqb 53 1024 lo hi
      end
  end.

Definition iv_project_small_set (v : ival) : option int_set :=
  match v with
  | ISet s => Some s
  | _ => None
  end.

(** Constructor & predicate theorems. *)

Theorem iv_bottom_wf : forall sc, 0 <= sc -> wf_ival sc iv_bottom.
Proof. intros sc Hsc. apply is_empty_wf. exact Hsc. Qed.

Theorem iv_bottom_sound : forall c, ~ gamma_ival iv_bottom c.
Proof. intros [z | f | f] H; simpl in H; tauto. Qed.

Theorem iv_zero_wf : forall sc, 1 <= sc -> wf_ival sc iv_zero.
Proof. intros sc Hsc. apply is_singleton_wf. exact Hsc. Qed.

Theorem iv_zero_sound_int : forall z, gamma_ival_int iv_zero z <-> z = 0.
Proof. intro z. apply is_singleton_sound. Qed.

Theorem iv_one_wf : forall sc, 1 <= sc -> wf_ival sc iv_one.
Proof. intros sc Hsc. apply is_singleton_wf. exact Hsc. Qed.

Theorem iv_one_sound_int : forall z, gamma_ival_int iv_one z <-> z = 1.
Proof. intro z. apply is_singleton_sound. Qed.

Theorem iv_top_wf : forall sc, wf_ival sc iv_top.
Proof. intro sc. apply IvalSpec.top_wf. Qed.

Theorem iv_top_sound_int : forall z, gamma_ival_int iv_top z.
Proof. intro z. apply IvalSpec.top_sound. Qed.

Theorem iv_inject_singleton_wf : forall sc z, wf_ival sc (iv_inject_singleton sc z).
Proof. intros sc z. apply is_promote_or_set_wf. exact I. Qed.

Theorem iv_inject_singleton_sound : forall sc z x,
  gamma_ival_int (iv_inject_singleton sc z) x <-> x = z.
Proof.
  intros sc z x. unfold iv_inject_singleton, is_promote_or_set, gamma_ival_int, gamma_ival.
  destruct (Z.leb_spec (Z.of_nat (length (is_singleton z))) sc).
  - apply is_singleton_sound.
  - simpl. apply IvalSpec.inject_singleton_sound.
Qed.

Theorem iv_inject_set_wf : forall sc l, wf_ival sc (iv_inject_set sc l).
Proof. intros sc l. apply is_promote_or_set_wf. apply is_of_list_sorted. Qed.

Theorem iv_inject_set_sound : forall sc l z,
  In z l -> gamma_ival_int (iv_inject_set sc l) z.
Proof.
  intros sc l z Hin. apply is_promote_or_set_sound.
  - apply is_of_list_sorted.
  - apply is_of_list_sound. exact Hin.
Qed.

Theorem iv_inject_range_wf : forall sc mn mx,
  0 <= sc -> wf_ival sc (iv_inject_range sc mn mx).
Proof.
  intros sc [a|] [b|] Hsc; unfold iv_inject_range.
  - destruct (Z.ltb_spec b a).
    + apply iv_bottom_wf. exact Hsc.
    + apply iv_of_itv_wf. apply IvalSpec.inject_range_wf. lia.
  - apply iv_of_itv_wf. apply IvalSpec.inject_range_wf. exact I.
  - apply iv_of_itv_wf. apply IvalSpec.inject_range_wf. exact I.
  - apply iv_of_itv_wf. apply IvalSpec.inject_range_wf. exact I.
Qed.

Theorem iv_inject_range_sound : forall sc mn mx z,
  IvalSpec.bound_le mn z -> IvalSpec.bound_ge mx z ->
  gamma_ival_int (iv_inject_range sc mn mx) z.
Proof.
  intros sc [a|] [b|] z Hlo Hhi; unfold iv_inject_range, IvalSpec.bound_le, IvalSpec.bound_ge in *.
  - destruct (Z.ltb_spec b a); [lia |].
    apply iv_of_itv_sound; [apply IvalSpec.inject_range_wf; lia |].
    apply IvalSpec.inject_range_sound; split; assumption.
  - apply iv_of_itv_sound; [apply IvalSpec.inject_range_wf; exact I |].
    apply IvalSpec.inject_range_sound; split; assumption.
  - apply iv_of_itv_sound; [apply IvalSpec.inject_range_wf; exact I |].
    apply IvalSpec.inject_range_sound; split; assumption.
  - apply iv_of_itv_sound; [apply IvalSpec.inject_range_wf; exact I |].
    apply IvalSpec.inject_range_sound; split; assumption.
Qed.

Theorem iv_inject_interval_wf : forall sc mn mx r m,
  0 <= sc -> wf_ival sc (iv_inject_interval sc mn mx r m).
Proof.
  intros sc mn mx r m Hsc. unfold iv_inject_interval.
  apply iv_of_itv_or_bottom_wf; [exact Hsc |].
  intros t Ht. eapply IvalSpec.make_wf; eassumption.
Qed.

Theorem iv_inject_interval_sound : forall sc mn mx r m z,
  0 < m ->
  IvalSpec.bound_le mn z ->
  IvalSpec.bound_ge mx z ->
  Z.modulo z m = Z.modulo r m ->
  gamma_ival_int (iv_inject_interval sc mn mx r m) z.
Proof.
  intros sc mn mx r m z Hm Hlo Hhi Hmod.
  unfold iv_inject_interval.
  pose proof (proj1 (IvalSpec.make_sound mn mx r m z Hm) (conj Hlo (conj Hhi Hmod))) as Hmk.
  destruct (IvalSpec.make mn mx r m) as [| t] eqn:Ht; [contradiction |].
  simpl. apply iv_of_itv_sound.
  - eapply IvalSpec.make_wf; eassumption.
  - exact Hmk.
Qed.

Theorem iv_inject_float32_wf : forall sc fv,
  FvalSpec.wf fv -> wf_ival sc (iv_inject_float32 fv).
Proof. intros sc fv H. exact H. Qed.

Theorem iv_inject_float64_wf : forall sc fv,
  FvalSpec.wf fv -> wf_ival sc (iv_inject_float64 fv).
Proof. intros sc fv H. exact H. Qed.

Theorem iv_is_bottom_spec : forall sc v,
  wf_ival sc v ->
  (iv_is_bottom v = true <-> forall c, ~ gamma_ival v c).
Proof.
  intros sc v Hwf. destruct v as [[| x xs] | fv | fv | t]; simpl.
  - split; [intros _ c; apply iv_bottom_sound | intros _; reflexivity].
  - split; [discriminate | intro H; exfalso; apply (H (CSInt x)); left; reflexivity].
  - split; [discriminate | intro H; exfalso].
    destruct (FvalSpec.wf_nonempty 24 128 fv f32_prec_gt_1 f32_prec_lt_emax Hwf) as [f Hf].
    exact (H (CSFloat32 f) Hf).
  - split; [discriminate | intro H; exfalso].
    destruct (FvalSpec.wf_nonempty 53 1024 fv f64_prec_gt_1 f64_prec_lt_emax Hwf) as [f Hf].
    exact (H (CSFloat64 f) Hf).
  - split; [discriminate | intro H; exfalso].
    destruct (IvalSpec.wf_nonempty t Hwf) as [z Hz].
    exact (H (CSInt z) Hz).
Qed.

Theorem iv_is_zero_sound : forall v z,
  iv_is_zero v = true -> gamma_ival_int v z -> z = 0.
Proof.
  intros v z Hz Hin.
  destruct v as [s | fv | fv | [mn mx r m]]; simpl in Hz; try discriminate.
  - destruct s as [| [| p | p] [| y ys]]; simpl in Hz; try discriminate.
    destruct Hin as [<- | []]; reflexivity.
  - destruct mn as [[| p | p]|], mx as [[| q | q]|]; simpl in Hz; try discriminate.
    destruct Hin as [Hlo [Hhi _]]. unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *. lia.
Qed.

Theorem iv_contains_zero_sound_int : forall sc v,
  wf_ival sc v ->
  gamma_ival_int v 0 ->
  iv_contains_zero v = true.
Proof.
  intros sc v Hwf H0.
  destruct v as [s | fv | fv | t]; unfold gamma_ival_int, gamma_ival in H0; try contradiction.
  - destruct Hwf as [Hsort _]. apply is_mem_iff; assumption.
  - apply IvalSpec.mem_iff; assumption.
Qed.

Theorem iv_contains_non_zero_sound_int : forall sc v z,
  wf_ival sc v ->
  gamma_ival_int v z -> z <> 0 ->
  iv_contains_non_zero v = true.
Proof.
  intros sc v z Hwf Hz Hne.
  destruct v as [s | fv | fv | [mn mx r m]]; unfold gamma_ival_int, gamma_ival in Hz; try contradiction.
  - apply is_contains_non_zero_iff. exists z. split; assumption.
  - simpl. destruct mn as [[| p | p]|], mx as [[| q | q]|]; try reflexivity.
    destruct Hz as [Hlo [Hhi _]]. unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *. lia.
Qed.

Theorem iv_cardinal_zero_or_one_sound_int : forall v x y,
  iv_cardinal_zero_or_one v = true ->
  gamma_ival_int v x -> gamma_ival_int v y -> x = y.
Proof.
  intros v x y Hc Hx Hy.
  destruct v as [s | fv | fv | [mn mx r m]];
    unfold iv_cardinal_zero_or_one, gamma_ival_int, gamma_ival in *;
    simpl in *; try discriminate; try contradiction.
  - destruct s as [| a [| b bs]]; simpl in *; try discriminate; try contradiction.
    destruct Hx as [<- | []]; destruct Hy as [<- | []]; reflexivity.
  - destruct mn as [a|], mx as [b|]; try discriminate.
    apply Z.eqb_eq in Hc. subst b.
    destruct Hx as [Hlo1 [Hhi1 _]], Hy as [Hlo2 [Hhi2 _]].
    unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *. lia.
Qed.

Theorem iv_is_int_spec : forall v,
  iv_is_int v = true <->
  match v with ISet _ | ITop _ => Logic.True | IFloat32 _ | IFloat64 _ => Logic.False end.
Proof. intros [s | fv | fv | t]; simpl; split; intro H; try tauto; try reflexivity; discriminate. Qed.

Theorem iv_is_float_spec : forall v,
  iv_is_float v = true <->
  match v with IFloat32 _ | IFloat64 _ => Logic.True | ISet _ | ITop _ => Logic.False end.
Proof. intros [s | fv | fv | t]; simpl; split; intro H; try tauto; try reflexivity; discriminate. Qed.

Theorem iv_cardinal_zero_or_one_sound : forall sc v c1 c2,
  wf_ival sc v ->
  iv_cardinal_zero_or_one v = true ->
  gamma_ival v c1 -> gamma_ival v c2 ->
  (match c1, c2 with
   | CSInt x, CSInt y => x = y
   | CSFloat32 f1, CSFloat32 f2 => f1 = f2
   | CSFloat64 f1, CSFloat64 f2 => f1 = f2
   | _, _ => Logic.True
   end).
Proof.
  intros sc [s | fv | fv | t] c1 c2 Hwf Hc H1 H2;
    destruct c1 as [x | f1 | f1], c2 as [y | f2 | f2];
    simpl in *; try exact I; try contradiction.
  - exact (iv_cardinal_zero_or_one_sound_int (ISet s) x y Hc H1 H2).
  - destruct H1 as [_ ->], H2 as [_ ->]; reflexivity.
  - destruct H1 as [_ ->], H2 as [_ ->]; reflexivity.
  - destruct fv as [| lo hi hn]; [discriminate |].
    apply andb_true_iff in Hc as [Hhn Heq].
    apply negb_true_iff in Hhn; subst hn.
    apply (flt_eqb_eq 24 128) in Heq; [| exact f32_prec_gt_1 | exact f32_prec_lt_emax].
    subst hi. destruct Hwf as [Hlo [_ _]].
    unfold FvalSpec.gamma in H1, H2.
    destruct (flt_is_nan 24 128 f1); [discriminate |].
    destruct (flt_is_nan 24 128 f2); [discriminate |].
    destruct H1 as [H1a H1b], H2 as [H2a H2b].
    assert (f1 = lo) by (eapply flt_le_antisym; [exact f32_prec_gt_1 | exact f32_prec_lt_emax | exact H1b | exact H1a]).
    assert (f2 = lo) by (eapply flt_le_antisym; [exact f32_prec_gt_1 | exact f32_prec_lt_emax | exact H2b | exact H2a]).
    congruence.
  - destruct fv as [| lo hi hn]; [discriminate |].
    apply andb_true_iff in Hc as [Hhn Heq].
    apply negb_true_iff in Hhn; subst hn.
    apply (flt_eqb_eq 53 1024) in Heq; [| exact f64_prec_gt_1 | exact f64_prec_lt_emax].
    subst hi. destruct Hwf as [Hlo [_ _]].
    unfold FvalSpec.gamma in H1, H2.
    destruct (flt_is_nan 53 1024 f1); [discriminate |].
    destruct (flt_is_nan 53 1024 f2); [discriminate |].
    destruct H1 as [H1a H1b], H2 as [H2a H2b].
    assert (f1 = lo) by (eapply flt_le_antisym; [exact f64_prec_gt_1 | exact f64_prec_lt_emax | exact H1b | exact H1a]).
    assert (f2 = lo) by (eapply flt_le_antisym; [exact f64_prec_gt_1 | exact f64_prec_lt_emax | exact H2b | exact H2a]).
    congruence.
  - exact (iv_cardinal_zero_or_one_sound_int (ITop t) x y Hc H1 H2).
  - destruct H1 as [_ ->], H2 as [_ ->]; reflexivity.
  - destruct H1 as [_ ->], H2 as [_ ->]; reflexivity.
Qed.

Theorem iv_project_small_set_sound : forall v s z,
  iv_project_small_set v = Some s ->
  (gamma_int_set s z <-> gamma_ival_int v z).
Proof.
  intros v s z Heq. destruct v; simpl in Heq; try discriminate.
  inversion Heq; subst. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: Lattice Operations (is_included, join, narrow, widen)          *)
(** ========================================================================= *)

Definition fval_is_pos_zero_only (prec emax : Z) (fv : FvalSpec.fval prec emax) : bool :=
  match fv with
  | FNaN => false
  | FItv lo hi hn =>
      negb hn &&
      flt_eqb prec emax lo (flt_pos_zero prec emax) &&
      flt_eqb prec emax hi (flt_pos_zero prec emax)
  end.

Lemma fval_is_pos_zero_only_spec : forall prec emax (fv : FvalSpec.fval prec emax) f,
  1 < prec -> prec < emax ->
  fval_is_pos_zero_only prec emax fv = true ->
  FvalSpec.gamma fv f -> f = flt_pos_zero prec emax.
Proof.
  intros prec emax [| lo hi hn] f Hprec Hmax Hpz Hf; simpl in Hpz; [discriminate |].
  rewrite !andb_true_iff, negb_true_iff in Hpz.
  destruct Hpz as [[Hhn Hlo] Hhi]. subst hn.
  apply flt_eqb_eq in Hlo; try assumption.
  apply flt_eqb_eq in Hhi; try assumption.
  subst lo hi. unfold FvalSpec.gamma in Hf.
  destruct (flt_is_nan prec emax f); [discriminate |].
  destruct Hf as [H1 H2]. apply flt_le_antisym; assumption.
Qed.

Definition iv_is_included (v1 v2 : ival) : bool :=
  match v1, v2 with
  | ISet [], _ => true
  | ISet s1, ISet s2 => is_subset s1 s2
  | ISet s1, ITop t2 => forallb (fun z => IvalSpec.mem z t2) s1
  | ITop t1, ISet s2 =>
      match is_of_itv_opt (Z.of_nat (length s2)) t1 with
      | Some s1 => is_subset s1 s2
      | None => false
      end
  | ITop t1, ITop t2 => IvalSpec.is_included t1 t2
  | IFloat32 fv1, IFloat32 fv2 => FvalLattice.is_included 24 128 fv1 fv2
  | IFloat64 fv1, IFloat64 fv2 => FvalLattice.is_included 53 1024 fv1 fv2
  | IFloat32 fv1, ISet s2 => is_mem 0 s2 && fval_is_pos_zero_only 24 128 fv1
  | IFloat32 fv1, ITop t2 => IvalSpec.mem 0 t2 && fval_is_pos_zero_only 24 128 fv1
  | IFloat64 fv1, ISet s2 => is_mem 0 s2 && fval_is_pos_zero_only 53 1024 fv1
  | IFloat64 fv1, ITop t2 => IvalSpec.mem 0 t2 && fval_is_pos_zero_only 53 1024 fv1
  | _, _ => false
  end.

Theorem iv_is_included_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  iv_is_included v1 v2 = true ->
  forall c, gamma_ival v1 c -> gamma_ival v2 c.
Proof.
  intros sc v1 v2 Hwf1 Hwf2 Hinc c Hc.
  destruct v1 as [[| x xs] | fv1 | fv1 | t1], v2 as [s2 | fv2 | fv2 | t2];
    cbn [iv_is_included] in Hinc; try discriminate.
  - exfalso. eapply iv_bottom_sound; eassumption.
  - exfalso. eapply iv_bottom_sound; eassumption.
  - exfalso. eapply iv_bottom_sound; eassumption.
  - exfalso. eapply iv_bottom_sound; eassumption.
  - destruct Hwf1 as [Hsort1 _], Hwf2 as [Hsort2 _].
    rewrite is_subset_iff in Hinc by assumption.
    destruct c as [z | f | f]; unfold gamma_ival in *.
    + apply Hinc. exact Hc.
    + destruct Hc as [H0 Hf]. split; [apply Hinc; exact H0 | exact Hf].
    + destruct Hc as [H0 Hf]. split; [apply Hinc; exact H0 | exact Hf].
  - rewrite forallb_forall in Hinc.
    destruct c as [z | f | f]; unfold gamma_ival in *.
    + apply IvalSpec.mem_iff. apply Hinc. exact Hc.
    + destruct Hc as [H0 Hf]. split; [apply IvalSpec.mem_iff; apply Hinc; exact H0 | exact Hf].
    + destruct Hc as [H0 Hf]. split; [apply IvalSpec.mem_iff; apply Hinc; exact H0 | exact Hf].
  - rewrite andb_true_iff in Hinc. destruct Hinc as [H0 Hpz].
    destruct Hwf2 as [Hsort2 _]. rewrite is_mem_iff in H0 by exact Hsort2.
    destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    split; [exact H0 | eapply fval_is_pos_zero_only_spec; try eassumption; [apply f32_prec_gt_1 | apply f32_prec_lt_emax]].
  - destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    eapply FvalLattice.is_included_sound; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hwf1 | exact Hwf2 | exact Hinc | exact Hc].
  - rewrite andb_true_iff in Hinc. destruct Hinc as [H0 Hpz].
    rewrite IvalSpec.mem_iff in H0.
    destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    split; [exact H0 | eapply fval_is_pos_zero_only_spec; try eassumption; [apply f32_prec_gt_1 | apply f32_prec_lt_emax]].
  - rewrite andb_true_iff in Hinc. destruct Hinc as [H0 Hpz].
    destruct Hwf2 as [Hsort2 _]. rewrite is_mem_iff in H0 by exact Hsort2.
    destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    split; [exact H0 | eapply fval_is_pos_zero_only_spec; try eassumption; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]].
  - destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    eapply FvalLattice.is_included_sound; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hwf1 | exact Hwf2 | exact Hinc | exact Hc].
  - rewrite andb_true_iff in Hinc. destruct Hinc as [H0 Hpz].
    rewrite IvalSpec.mem_iff in H0.
    destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    split; [exact H0 | eapply fval_is_pos_zero_only_spec; try eassumption; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]].
  - destruct (is_of_itv_opt (Z.of_nat (length s2)) t1) as [s1|] eqn:Hopt; [| discriminate].
    destruct Hwf2 as [Hsort2 _].
    pose proof (is_of_itv_opt_wf _ _ _ Hopt) as [Hsort1 _].
    rewrite is_subset_iff in Hinc by assumption.
    destruct c as [z | f | f]; unfold gamma_ival in *.
    + apply Hinc. eapply is_of_itv_opt_sound; eassumption.
    + destruct Hc as [H0 Hf]. split; [apply Hinc; eapply is_of_itv_opt_sound; eassumption | exact Hf].
    + destruct Hc as [H0 Hf]. split; [apply Hinc; eapply is_of_itv_opt_sound; eassumption | exact Hf].
  - destruct c as [z | f | f]; unfold gamma_ival in *.
    + eapply IvalSpec.is_included_sound; [exact Hwf1 | exact Hwf2 | exact Hinc | exact Hc].
    + destruct Hc as [H0 Hf]. split; [eapply IvalSpec.is_included_sound; [exact Hwf1 | exact Hwf2 | exact Hinc | exact H0] | exact Hf].
    + destruct Hc as [H0 Hf]. split; [eapply IvalSpec.is_included_sound; [exact Hwf1 | exact Hwf2 | exact Hinc | exact H0] | exact Hf].
Qed.

(** Join (returns [None] when scalar kinds are incompatible, so Cvalue promotes to CVTop). *)

Definition iv_join (sc : Z) (v1 v2 : ival) : option ival :=
  match v1, v2 with
  | ISet [], v2 => Some v2
  | v1, ISet [] => Some v1
  | ISet s1, ISet s2 => Some (is_promote_or_set sc (is_union s1 s2))
  | ISet s1, ITop t2 => Some (ITop (IvalLattice.join (is_to_itv s1) t2))
  | ITop t1, ISet s2 => Some (ITop (IvalLattice.join t1 (is_to_itv s2)))
  | ITop t1, ITop t2 => Some (ITop (IvalLattice.join t1 t2))
  | IFloat32 fv1, IFloat32 fv2 => Some (IFloat32 (FvalLattice.join 24 128 fv1 fv2))
  | IFloat64 fv1, IFloat64 fv2 => Some (IFloat64 (FvalLattice.join 53 1024 fv1 fv2))
  | _, _ => None
  end.

Theorem iv_join_wf : forall sc v1 v2 v,
  wf_ival sc v1 -> wf_ival sc v2 ->
  iv_join sc v1 v2 = Some v -> wf_ival sc v.
Proof.
  intros sc v1 v2 v Hwf1 Hwf2 Heq.
  destruct v1 as [[| x1 xs1] | fv1 | fv1 | t1], v2 as [[| x2 xs2] | fv2 | fv2 | t2];
    simpl in Heq; try discriminate; inversion Heq; subst; clear Heq;
    try exact Hwf1; try exact Hwf2.
  - destruct Hwf1 as [Hs1 _], Hwf2 as [Hs2 _].
    apply is_promote_or_set_wf. apply is_union_sorted; assumption.
  - destruct Hwf1 as [Hs1 _].
    apply IvalLattice.join_wf; [apply is_to_itv_wf; exact Hs1 | exact Hwf2].
  - apply FvalLattice.join_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hwf1 | exact Hwf2].
  - apply FvalLattice.join_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hwf1 | exact Hwf2].
  - destruct Hwf2 as [Hs2 _].
    apply IvalLattice.join_wf; [exact Hwf1 | apply is_to_itv_wf; exact Hs2].
  - apply IvalLattice.join_wf; assumption.
Qed.

Theorem iv_join_sound : forall sc v1 v2 v,
  wf_ival sc v1 -> wf_ival sc v2 ->
  iv_join sc v1 v2 = Some v ->
  forall c, (gamma_ival v1 c \/ gamma_ival v2 c) -> gamma_ival v c.
Proof.
  intros sc v1 v2 v Hwf1 Hwf2 Heq c Hc.
  destruct v1 as [[| x1 xs1] | fv1 | fv1 | t1], v2 as [[| x2 xs2] | fv2 | fv2 | t2];
    simpl in Heq; try discriminate; inversion Heq; subst; clear Heq;
    try (destruct Hc as [H | H]; [exfalso; eapply iv_bottom_sound; eassumption | exact H]);
    try (destruct Hc as [H | H]; [exact H | exfalso; eapply iv_bottom_sound; eassumption]).
  - destruct Hwf1 as [Hs1 _], Hwf2 as [Hs2 _].
    apply is_promote_or_set_sound_cscalar; [apply is_union_sorted; assumption |].
    destruct c as [z | f | f]; unfold gamma_ival in *.
    + apply is_union_sound. exact Hc.
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf; apply is_union_sound; auto.
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf; apply is_union_sound; auto.
  - destruct Hwf1 as [Hs1 _].
    destruct c as [z | f | f]; unfold gamma_ival in *.
    + apply IvalLattice.join_sound; [apply is_to_itv_wf; exact Hs1 | exact Hwf2 |].
      destruct Hc as [H | H]; [left; apply is_to_itv_sound; assumption | right; exact H].
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.join_sound; try (apply is_to_itv_wf; exact Hs1); try exact Hwf2;
        [left; apply is_to_itv_sound; assumption | right; exact H0].
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.join_sound; try (apply is_to_itv_wf; exact Hs1); try exact Hwf2;
        [left; apply is_to_itv_sound; assumption | right; exact H0].
  - destruct c as [z | f | f]; unfold gamma_ival in *; try (destruct Hc; contradiction).
    apply FvalLattice.join_sound; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hwf1 | exact Hwf2 | exact Hc].
  - destruct c as [z | f | f]; unfold gamma_ival in *; try (destruct Hc; contradiction).
    apply FvalLattice.join_sound; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hwf1 | exact Hwf2 | exact Hc].
  - destruct Hwf2 as [Hs2 _].
    destruct c as [z | f | f]; unfold gamma_ival in *.
    + apply IvalLattice.join_sound; [exact Hwf1 | apply is_to_itv_wf; exact Hs2 |].
      destruct Hc as [H | H]; [left; exact H | right; apply is_to_itv_sound; assumption].
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.join_sound; try exact Hwf1; try (apply is_to_itv_wf; exact Hs2);
        [left; exact H0 | right; apply is_to_itv_sound; assumption].
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.join_sound; try exact Hwf1; try (apply is_to_itv_wf; exact Hs2);
        [left; exact H0 | right; apply is_to_itv_sound; assumption].
  - destruct c as [z | f | f]; unfold gamma_ival in *.
    + apply IvalLattice.join_sound; assumption.
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.join_sound; try assumption; auto.
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.join_sound; try assumption; auto.
Qed.

(** Narrow (intersection; always returns an [ival], with [iv_bottom] for empty). *)

Definition iv_narrow (sc : Z) (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => iv_bottom
  | ISet s1, ISet s2 => ISet (is_inter s1 s2)
  | ISet s1, ITop t2 => ISet (is_filter (fun z => IvalSpec.mem z t2) s1)
  | ITop t1, ISet s2 => ISet (is_filter (fun z => IvalSpec.mem z t1) s2)
  | ITop t1, ITop t2 => iv_of_itv_or_bottom sc (IvalLattice.narrow t1 t2)
  | IFloat32 fv1, IFloat32 fv2 =>
      match FvalLattice.narrow 24 128 fv1 fv2 with
      | FvalSpec.Bottom => iv_bottom
      | FvalSpec.Value fv => IFloat32 fv
      end
  | IFloat64 fv1, IFloat64 fv2 =>
      match FvalLattice.narrow 53 1024 fv1 fv2 with
      | FvalSpec.Bottom => iv_bottom
      | FvalSpec.Value fv => IFloat64 fv
      end
  | IFloat32 fv, ISet s | ISet s, IFloat32 fv =>
      if is_mem 0 s && FvalSpec.contains_pos_zero 24 128 fv
      then IFloat32 (FvalSpec.singleton 24 128 (flt_pos_zero 24 128))
      else iv_bottom
  | IFloat32 fv, ITop t | ITop t, IFloat32 fv =>
      if IvalSpec.mem 0 t && FvalSpec.contains_pos_zero 24 128 fv
      then IFloat32 (FvalSpec.singleton 24 128 (flt_pos_zero 24 128))
      else iv_bottom
  | IFloat64 fv, ISet s | ISet s, IFloat64 fv =>
      if is_mem 0 s && FvalSpec.contains_pos_zero 53 1024 fv
      then IFloat64 (FvalSpec.singleton 53 1024 (flt_pos_zero 53 1024))
      else iv_bottom
  | IFloat64 fv, ITop t | ITop t, IFloat64 fv =>
      if IvalSpec.mem 0 t && FvalSpec.contains_pos_zero 53 1024 fv
      then IFloat64 (FvalSpec.singleton 53 1024 (flt_pos_zero 53 1024))
      else iv_bottom
  | IFloat32 _, IFloat64 _ | IFloat64 _, IFloat32 _ => iv_bottom
  end.

Theorem iv_narrow_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_narrow sc v1 v2).
Proof.
  intros sc v1 v2 Hsc Hwf1 Hwf2.
  destruct v1 as [[| x1 xs1] | fv1 | fv1 | t1], v2 as [[| x2 xs2] | fv2 | fv2 | t2];
    simpl; try (apply iv_bottom_wf; exact Hsc).
  - apply is_inter_wf; assumption.
  - destruct (is_mem 0 (x1 :: xs1) && FvalSpec.contains_pos_zero 24 128 fv2);
      [apply FvalSpec.singleton_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax] | apply iv_bottom_wf; exact Hsc].
  - destruct (is_mem 0 (x1 :: xs1) && FvalSpec.contains_pos_zero 53 1024 fv2);
      [apply FvalSpec.singleton_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax] | apply iv_bottom_wf; exact Hsc].
  - apply is_filter_wf; exact Hwf1.
  - destruct (is_mem 0 (x2 :: xs2) && FvalSpec.contains_pos_zero 24 128 fv1);
      [apply FvalSpec.singleton_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax] | apply iv_bottom_wf; exact Hsc].
  - destruct (FvalLattice.narrow 24 128 fv1 fv2) as [| fv] eqn:Hnar;
      [apply iv_bottom_wf; exact Hsc |].
    eapply FvalLattice.narrow_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hwf1 | exact Hwf2 | exact Hnar].
  - destruct (IvalSpec.mem 0 t2 && FvalSpec.contains_pos_zero 24 128 fv1);
      [apply FvalSpec.singleton_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax] | apply iv_bottom_wf; exact Hsc].
  - destruct (is_mem 0 (x2 :: xs2) && FvalSpec.contains_pos_zero 53 1024 fv1);
      [apply FvalSpec.singleton_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax] | apply iv_bottom_wf; exact Hsc].
  - destruct (FvalLattice.narrow 53 1024 fv1 fv2) as [| fv] eqn:Hnar;
      [apply iv_bottom_wf; exact Hsc |].
    eapply FvalLattice.narrow_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hwf1 | exact Hwf2 | exact Hnar].
  - destruct (IvalSpec.mem 0 t2 && FvalSpec.contains_pos_zero 53 1024 fv1);
      [apply FvalSpec.singleton_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax] | apply iv_bottom_wf; exact Hsc].
  - apply is_filter_wf; exact Hwf2.
  - destruct (IvalSpec.mem 0 t1 && FvalSpec.contains_pos_zero 24 128 fv2);
      [apply FvalSpec.singleton_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax] | apply iv_bottom_wf; exact Hsc].
  - destruct (IvalSpec.mem 0 t1 && FvalSpec.contains_pos_zero 53 1024 fv2);
      [apply FvalSpec.singleton_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax] | apply iv_bottom_wf; exact Hsc].
  - apply iv_of_itv_or_bottom_wf; [exact Hsc |].
    intros t Ht. eapply IvalLattice.narrow_wf; [exact Hwf1 | exact Hwf2 | exact Ht].
Qed.

Theorem iv_narrow_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall c, gamma_ival v1 c -> gamma_ival v2 c ->
  gamma_ival (iv_narrow sc v1 v2) c.
Proof.
  intros sc v1 v2 Hwf1 Hwf2 c H1 H2.
  destruct v1 as [[| x1 xs1] | fv1 | fv1 | t1], v2 as [[| x2 xs2] | fv2 | fv2 | t2];
    simpl;
    try (exfalso; eapply iv_bottom_sound; eassumption);
    try (destruct c; simpl in H1, H2; contradiction).
  - destruct Hwf1 as [Hs1 _], Hwf2 as [Hs2 _].
    destruct c as [z | f | f]; unfold gamma_ival in *.
    + apply is_inter_sound; auto.
    + destruct H1 as [H01 Hf1], H2 as [H02 _]. split; [apply is_inter_sound; auto | exact Hf1].
    + destruct H1 as [H01 Hf1], H2 as [H02 _]. split; [apply is_inter_sound; auto | exact Hf1].
  - destruct Hwf1 as [Hs1 _].
    destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    destruct H1 as [H0 ->].
    assert (Hm : is_mem 0 (x1 :: xs1) = true) by (apply is_mem_iff; assumption).
    assert (Hz : FvalSpec.contains_pos_zero 24 128 fv2 = true).
    { apply FvalSpec.contains_pos_zero_sound; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hwf2 | exact H2]. }
    rewrite Hm, Hz. simpl.
    split; (apply flt_le_refl; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | reflexivity]).
  - destruct Hwf1 as [Hs1 _].
    destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    destruct H1 as [H0 ->].
    assert (Hm : is_mem 0 (x1 :: xs1) = true) by (apply is_mem_iff; assumption).
    assert (Hz : FvalSpec.contains_pos_zero 53 1024 fv2 = true).
    { apply FvalSpec.contains_pos_zero_sound; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hwf2 | exact H2]. }
    rewrite Hm, Hz. simpl.
    split; (apply flt_le_refl; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | reflexivity]).
  - destruct c as [z | f | f]; unfold gamma_ival in *.
    + apply is_filter_sound. split; [exact H1 | apply IvalSpec.mem_iff; assumption].
    + destruct H1 as [H01 Hf1], H2 as [H02 _].
      split; [apply is_filter_sound; split; [exact H01 | apply IvalSpec.mem_iff; assumption] | exact Hf1].
    + destruct H1 as [H01 Hf1], H2 as [H02 _].
      split; [apply is_filter_sound; split; [exact H01 | apply IvalSpec.mem_iff; assumption] | exact Hf1].
  - destruct Hwf2 as [Hs2 _].
    destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    destruct H2 as [H0 ->].
    assert (Hm : is_mem 0 (x2 :: xs2) = true) by (apply is_mem_iff; assumption).
    assert (Hz : FvalSpec.contains_pos_zero 24 128 fv1 = true).
    { apply FvalSpec.contains_pos_zero_sound; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hwf1 | exact H1]. }
    rewrite Hm, Hz. simpl.
    split; (apply flt_le_refl; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | reflexivity]).
  - destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    destruct (FvalLattice.narrow_sound 24 128 fv1 fv2 f32_prec_gt_1 f32_prec_lt_emax Hwf1 Hwf2 f H1 H2)
      as [fv [Hnar Hfv]].
    rewrite Hnar. exact Hfv.
  - destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    destruct H2 as [H0 ->].
    assert (Hm : IvalSpec.mem 0 t2 = true) by (apply IvalSpec.mem_iff; assumption).
    assert (Hz : FvalSpec.contains_pos_zero 24 128 fv1 = true).
    { apply FvalSpec.contains_pos_zero_sound; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hwf1 | exact H1]. }
    rewrite Hm, Hz. simpl.
    split; (apply flt_le_refl; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | reflexivity]).
  - destruct Hwf2 as [Hs2 _].
    destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    destruct H2 as [H0 ->].
    assert (Hm : is_mem 0 (x2 :: xs2) = true) by (apply is_mem_iff; assumption).
    assert (Hz : FvalSpec.contains_pos_zero 53 1024 fv1 = true).
    { apply FvalSpec.contains_pos_zero_sound; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hwf1 | exact H1]. }
    rewrite Hm, Hz. simpl.
    split; (apply flt_le_refl; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | reflexivity]).
  - destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    destruct (FvalLattice.narrow_sound 53 1024 fv1 fv2 f64_prec_gt_1 f64_prec_lt_emax Hwf1 Hwf2 f H1 H2)
      as [fv [Hnar Hfv]].
    rewrite Hnar. exact Hfv.
  - destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    destruct H2 as [H0 ->].
    assert (Hm : IvalSpec.mem 0 t2 = true) by (apply IvalSpec.mem_iff; assumption).
    assert (Hz : FvalSpec.contains_pos_zero 53 1024 fv1 = true).
    { apply FvalSpec.contains_pos_zero_sound; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hwf1 | exact H1]. }
    rewrite Hm, Hz. simpl.
    split; (apply flt_le_refl; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | reflexivity]).
  - destruct c as [z | f | f]; unfold gamma_ival in *.
    + apply is_filter_sound. split; [exact H2 | apply IvalSpec.mem_iff; assumption].
    + destruct H1 as [H01 _], H2 as [H02 Hf2].
      split; [apply is_filter_sound; split; [exact H02 | apply IvalSpec.mem_iff; assumption] | exact Hf2].
    + destruct H1 as [H01 _], H2 as [H02 Hf2].
      split; [apply is_filter_sound; split; [exact H02 | apply IvalSpec.mem_iff; assumption] | exact Hf2].
  - destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    destruct H1 as [H0 ->].
    assert (Hm : IvalSpec.mem 0 t1 = true) by (apply IvalSpec.mem_iff; assumption).
    assert (Hz : FvalSpec.contains_pos_zero 24 128 fv2 = true).
    { apply FvalSpec.contains_pos_zero_sound; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hwf2 | exact H2]. }
    rewrite Hm, Hz. simpl.
    split; (apply flt_le_refl; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | reflexivity]).
  - destruct c as [z | f | f]; unfold gamma_ival in *; try contradiction.
    destruct H1 as [H0 ->].
    assert (Hm : IvalSpec.mem 0 t1 = true) by (apply IvalSpec.mem_iff; assumption).
    assert (Hz : FvalSpec.contains_pos_zero 53 1024 fv2 = true).
    { apply FvalSpec.contains_pos_zero_sound; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hwf2 | exact H2]. }
    rewrite Hm, Hz. simpl.
    split; (apply flt_le_refl; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | reflexivity]).
  - destruct c as [z | f | f]; unfold gamma_ival in *.
    + destruct (IvalLattice.narrow_sound t1 t2 Hwf1 Hwf2 z H1 H2) as [t [Hnar Ht]].
      rewrite Hnar. simpl. apply iv_of_itv_sound; [eapply IvalLattice.narrow_wf; [exact Hwf1 | exact Hwf2 | exact Hnar] | exact Ht].
    + destruct H1 as [H01 Hf1], H2 as [H02 _].
      destruct (IvalLattice.narrow_sound t1 t2 Hwf1 Hwf2 0 H01 H02) as [t [Hnar Ht]].
      rewrite Hnar. simpl. unfold iv_of_itv.
      destruct (is_of_itv_opt sc t) as [s|] eqn:Hopt; unfold gamma_ival.
      * split; [eapply is_of_itv_opt_sound; [eapply IvalLattice.narrow_wf; [exact Hwf1 | exact Hwf2 | exact Hnar] | exact Hopt | exact Ht] | exact Hf1].
      * split; [exact Ht | exact Hf1].
    + destruct H1 as [H01 Hf1], H2 as [H02 _].
      destruct (IvalLattice.narrow_sound t1 t2 Hwf1 Hwf2 0 H01 H02) as [t [Hnar Ht]].
      rewrite Hnar. simpl. unfold iv_of_itv.
      destruct (is_of_itv_opt sc t) as [s|] eqn:Hopt; unfold gamma_ival.
      * split; [eapply is_of_itv_opt_sound; [eapply IvalLattice.narrow_wf; [exact Hwf1 | exact Hwf2 | exact Hnar] | exact Hopt | exact Ht] | exact Hf1].
      * split; [exact Ht | exact Hf1].
Qed.

(** Widening. *)

Definition iv_widen (sc : Z) (hints : list Z) (v1 v2 : ival) : option ival :=
  match v1, v2 with
  | ISet [], v2 => Some v2
  | v1, ISet [] => Some v1
  | ISet s1, ISet s2 =>
      if is_subset s2 s1 then Some (ISet s1)
      else Some (ITop (IvalLattice.widen hints (is_to_itv s1) (is_to_itv s2)))
  | ISet s1, ITop t2 =>
      Some (ITop (IvalLattice.widen hints (is_to_itv s1) t2))
  | ITop t1, ISet s2 =>
      Some (ITop (IvalLattice.widen hints t1 (is_to_itv s2)))
  | ITop t1, ITop t2 =>
      Some (ITop (IvalLattice.widen hints t1 t2))
  | IFloat32 fv1, IFloat32 fv2 =>
      Some (IFloat32 (FvalLattice.widen 24 128 f32_prec_gt_1 f32_prec_lt_emax [] fv1 fv2))
  | IFloat64 fv1, IFloat64 fv2 =>
      Some (IFloat64 (FvalLattice.widen 53 1024 f64_prec_gt_1 f64_prec_lt_emax [] fv1 fv2))
  | _, _ => None
  end.

Theorem iv_widen_wf : forall sc hints v1 v2 v,
  wf_ival sc v1 -> wf_ival sc v2 ->
  iv_widen sc hints v1 v2 = Some v -> wf_ival sc v.
Proof.
  intros sc hints v1 v2 v Hwf1 Hwf2 Heq.
  destruct v1 as [[| x1 xs1] | fv1 | fv1 | t1], v2 as [[| x2 xs2] | fv2 | fv2 | t2];
    simpl in Heq; try discriminate;
    try (inversion Heq; subst; exact Hwf1);
    try (inversion Heq; subst; exact Hwf2).
  - destruct (is_subset (x2 :: xs2) (x1 :: xs1)) eqn:Hsub; inversion Heq; subst; clear Heq.
    + exact Hwf1.
    + destruct Hwf1 as [Hs1 _], Hwf2 as [Hs2 _].
      apply IvalLattice.widen_wf; apply is_to_itv_wf; assumption.
  - inversion Heq; subst; clear Heq.
    destruct Hwf1 as [Hs1 _].
    apply IvalLattice.widen_wf; [apply is_to_itv_wf; exact Hs1 | exact Hwf2].
  - inversion Heq; subst; clear Heq.
    apply FvalLattice.widen_wf; assumption.
  - inversion Heq; subst; clear Heq.
    apply FvalLattice.widen_wf; assumption.
  - inversion Heq; subst; clear Heq.
    destruct Hwf2 as [Hs2 _].
    apply IvalLattice.widen_wf; [exact Hwf1 | apply is_to_itv_wf; exact Hs2].
  - inversion Heq; subst; clear Heq.
    apply IvalLattice.widen_wf; assumption.
Qed.

Theorem iv_widen_sound : forall sc hints v1 v2 v,
  wf_ival sc v1 -> wf_ival sc v2 ->
  iv_widen sc hints v1 v2 = Some v ->
  forall c, (gamma_ival v1 c \/ gamma_ival v2 c) -> gamma_ival v c.
Proof.
  intros sc hints v1 v2 v Hwf1 Hwf2 Heq c Hc.
  destruct v1 as [[| x1 xs1] | fv1 | fv1 | t1], v2 as [[| x2 xs2] | fv2 | fv2 | t2];
    simpl in Heq; try discriminate;
    try (inversion Heq; subst; destruct Hc as [H | H];
         [exfalso; eapply iv_bottom_sound; eassumption | exact H]);
    try (inversion Heq; subst; destruct Hc as [H | H];
         [exact H | exfalso; eapply iv_bottom_sound; eassumption]).
  - destruct Hwf1 as [Hs1 _], Hwf2 as [Hs2 _].
    destruct (is_subset (x2 :: xs2) (x1 :: xs1)) eqn:Hsub; inversion Heq; subst; clear Heq.
    + rewrite is_subset_iff in Hsub by assumption.
      destruct c as [z | f | f]; unfold gamma_ival in *.
      * destruct Hc as [H | H]; [exact H | apply Hsub; exact H].
      * destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf; [exact H0 | apply Hsub; exact H0].
      * destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf; [exact H0 | apply Hsub; exact H0].
    + destruct c as [z | f | f]; unfold gamma_ival in *.
      * apply IvalLattice.widen_sound; try (apply is_to_itv_wf; assumption).
        destruct Hc as [H | H]; [left | right]; apply is_to_itv_sound; assumption.
      * destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
          apply IvalLattice.widen_sound; try (apply is_to_itv_wf; assumption);
          [left | right]; apply is_to_itv_sound; assumption.
      * destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
          apply IvalLattice.widen_sound; try (apply is_to_itv_wf; assumption);
          [left | right]; apply is_to_itv_sound; assumption.
  - inversion Heq; subst; clear Heq. destruct Hwf1 as [Hs1 _].
    destruct c as [z | f | f]; unfold gamma_ival in *.
    + apply IvalLattice.widen_sound; [apply is_to_itv_wf; exact Hs1 | exact Hwf2 |].
      destruct Hc as [H | H]; [left; apply is_to_itv_sound; assumption | right; exact H].
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.widen_sound; try (apply is_to_itv_wf; exact Hs1); try exact Hwf2;
        [left; apply is_to_itv_sound; assumption | right; exact H0].
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.widen_sound; try (apply is_to_itv_wf; exact Hs1); try exact Hwf2;
        [left; apply is_to_itv_sound; assumption | right; exact H0].
  - inversion Heq; subst; clear Heq.
    destruct c as [z | f | f]; unfold gamma_ival in *; try (destruct Hc; contradiction).
    apply FvalLattice.widen_sound; assumption.
  - inversion Heq; subst; clear Heq.
    destruct c as [z | f | f]; unfold gamma_ival in *; try (destruct Hc; contradiction).
    apply FvalLattice.widen_sound; assumption.
  - inversion Heq; subst; clear Heq. destruct Hwf2 as [Hs2 _].
    destruct c as [z | f | f]; unfold gamma_ival in *.
    + apply IvalLattice.widen_sound; [exact Hwf1 | apply is_to_itv_wf; exact Hs2 |].
      destruct Hc as [H | H]; [left; exact H | right; apply is_to_itv_sound; assumption].
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.widen_sound; try exact Hwf1; try (apply is_to_itv_wf; exact Hs2);
        [left; exact H0 | right; apply is_to_itv_sound; assumption].
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.widen_sound; try exact Hwf1; try (apply is_to_itv_wf; exact Hs2);
        [left; exact H0 | right; apply is_to_itv_sound; assumption].
  - inversion Heq; subst; clear Heq.
    destruct c as [z | f | f]; unfold gamma_ival in *.
    + apply IvalLattice.widen_sound; assumption.
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.widen_sound; try assumption; auto.
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.widen_sound; try assumption; auto.
Qed.

(** ========================================================================= *)
(** Section 3: Integer Transfer Delegation (reusing IvalVerified)             *)
(** ========================================================================= *)

(** Generic binary integer transfer: exact pairwise on [ISet]/[ISet], else delegate to [itv]. *)

Definition iv_binop_int (sc : Z) (f_conc : Z -> Z -> Z)
  (f_itv : IvalSpec.itv -> IvalSpec.itv -> IvalSpec.itv)
  (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => iv_bottom
  | ISet s1, ISet s2 => is_promote_or_set sc (is_map2 f_conc s1 s2)
  | _, _ =>
      match iv_to_itv_opt v1, iv_to_itv_opt v2 with
      | Some t1, Some t2 => iv_of_itv sc (f_itv t1 t2)
      | _, _ => iv_bottom
      end
  end.

Lemma iv_binop_int_wf : forall sc f_conc f_itv v1 v2,
  0 <= sc ->
  (forall t1 t2, IvalSpec.wf t1 -> IvalSpec.wf t2 -> IvalSpec.wf (f_itv t1 t2)) ->
  wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_binop_int sc f_conc f_itv v1 v2).
Proof.
  intros sc f_conc f_itv v1 v2 Hsc Hfitv Hwf1 Hwf2.
  destruct v1 as [[| x1 xs1] | fv1 | fv1 | t1], v2 as [[| x2 xs2] | fv2 | fv2 | t2];
    simpl; try (apply iv_bottom_wf; exact Hsc).
  - apply is_promote_or_set_wf. apply is_map2_sorted.
  - apply iv_of_itv_wf. apply Hfitv; [destruct Hwf1 as [Hs1 _]; apply is_to_itv_wf; exact Hs1 | exact Hwf2].
  - apply iv_of_itv_wf. apply Hfitv; [exact Hwf1 | destruct Hwf2 as [Hs2 _]; apply is_to_itv_wf; exact Hs2].
  - apply iv_of_itv_wf. apply Hfitv; assumption.
Qed.

Lemma iv_binop_int_sound : forall sc f_conc f_itv v1 v2,
  (forall t1 t2, IvalSpec.wf t1 -> IvalSpec.wf t2 -> IvalSpec.wf (f_itv t1 t2)) ->
  (forall t1 t2, IvalSpec.wf t1 -> IvalSpec.wf t2 ->
     forall x y, IvalSpec.gamma t1 x -> IvalSpec.gamma t2 y ->
     IvalSpec.gamma (f_itv t1 t2) (f_conc x y)) ->
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  gamma_ival_int (iv_binop_int sc f_conc f_itv v1 v2) (f_conc x y).
Proof.
  intros sc f_conc f_itv v1 v2 Hfitv_wf Hfitv_snd Hwf1 Hwf2 x y Hx Hy.
  destruct v1 as [[| x1 xs1] | fv1 | fv1 | t1], v2 as [[| x2 xs2] | fv2 | fv2 | t2];
    unfold gamma_ival_int, gamma_ival in Hx, Hy; simpl in *; try contradiction.
  - apply is_promote_or_set_sound; [apply is_map2_sorted |].
    apply is_map2_sound. exists x, y. repeat split; assumption.
  - destruct Hwf1 as [Hs1 _].
    apply iv_of_itv_sound; [apply Hfitv_wf; [apply is_to_itv_wf; exact Hs1 | exact Hwf2] |].
    apply Hfitv_snd; [apply is_to_itv_wf; exact Hs1 | exact Hwf2 | apply is_to_itv_sound; assumption | exact Hy].
  - destruct Hwf2 as [Hs2 _].
    apply iv_of_itv_sound; [apply Hfitv_wf; [exact Hwf1 | apply is_to_itv_wf; exact Hs2] |].
    apply Hfitv_snd; [exact Hwf1 | apply is_to_itv_wf; exact Hs2 | exact Hx | apply is_to_itv_sound; assumption].
  - apply iv_of_itv_sound; [apply Hfitv_wf; assumption |].
    apply Hfitv_snd; assumption.
Qed.

Definition iv_add_int (sc : Z) (v1 v2 : ival) : ival :=
  iv_binop_int sc Z.add IvalArith.add v1 v2.

Definition iv_sub_int (sc : Z) (v1 v2 : ival) : ival :=
  iv_binop_int sc Z.sub IvalArith.sub v1 v2.

Definition iv_mul (sc : Z) (v1 v2 : ival) : ival :=
  iv_binop_int sc Z.mul IvalArith.mul v1 v2.

Definition iv_div (sc : Z) (v1 v2 : ival) : ival :=
  match iv_to_itv_opt v1, iv_to_itv_opt v2 with
  | Some t1, Some t2 => iv_of_itv_or_bottom sc (IvalArith.div t1 t2)
  | _, _ => iv_bottom
  end.

Definition iv_c_rem (sc : Z) (v1 v2 : ival) : ival :=
  match iv_to_itv_opt v1, iv_to_itv_opt v2 with
  | Some t1, Some t2 => iv_of_itv_or_bottom sc (IvalArith.c_rem t1 t2)
  | _, _ => iv_bottom
  end.

Definition iv_cast_int_to_int (sc : Z) (size : Z) (signed : bool) (v : ival) : ival :=
  match v with
  | ISet [] | IFloat32 _ | IFloat64 _ => iv_bottom
  | ISet s =>
      if Z.leb size 0 then iv_top
      else is_promote_or_set sc (is_map (IvalSpec.z_cast size signed) s)
  | ITop t => iv_of_itv sc (IvalArith.cast size signed t)
  end.

Definition iv_bitwise_and (sc : Z) (v1 v2 : ival) : ival :=
  iv_binop_int sc Z.land IvalBitwise.bitwise_and v1 v2.

Definition iv_bitwise_or (sc : Z) (v1 v2 : ival) : ival :=
  iv_binop_int sc Z.lor IvalBitwise.bitwise_or v1 v2.

Definition iv_bitwise_xor (sc : Z) (v1 v2 : ival) : ival :=
  iv_binop_int sc Z.lxor IvalBitwise.bitwise_xor v1 v2.

Definition iv_bitwise_not (sc : Z) (size : Z) (signed : bool) (v : ival) : ival :=
  match v with
  | ISet [] | IFloat32 _ | IFloat64 _ => iv_bottom
  | ISet s =>
      if signed then is_promote_or_set sc (is_map Z.lnot s)
      else if Z.leb size 0 then iv_top
      else is_promote_or_set sc (is_map (fun x => Z.modulo (Z.lnot x) (Z.pow 2 size)) s)
  | ITop t =>
      if signed then iv_of_itv sc (IvalBitwise.bitwise_signed_not t)
      else iv_of_itv sc (IvalBitwise.bitwise_unsigned_not size t)
  end.

Definition iv_shift_left (sc : Z) (v1 v2 : ival) : ival :=
  match iv_to_itv_opt v1, iv_to_itv_opt v2 with
  | Some t1, Some t2 => iv_of_itv_or_bottom sc (IvalBitwise.shift_left t1 t2)
  | _, _ => iv_bottom
  end.

Definition iv_shift_right (sc : Z) (v1 v2 : ival) : ival :=
  match iv_to_itv_opt v1, iv_to_itv_opt v2 with
  | Some t1, Some t2 => iv_of_itv_or_bottom sc (IvalBitwise.shift_right t1 t2)
  | _, _ => iv_bottom
  end.

(** Forward integer comparison.
    Fixes Frama-C [int_val.ml:549] ([intersects i2 i2] -> [is_intersects s1 s2]). *)

Definition ctruth_neg (t : ctruth) : ctruth :=
  match t with
  | CTTrue => CTFalse
  | CTFalse => CTTrue
  | CTUnknown => CTUnknown
  end.

Definition iv_forward_comp_int (r : crel) (v1 v2 : ival) : ctruth :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => CTUnknown
  | ISet s1, ISet s2 =>
      match r with
      | CEq =>
          match s1, s2 with
          | [a], [b] => if Z.eqb a b then CTTrue else CTFalse
          | _, _ => if is_intersects s1 s2 then CTUnknown else CTFalse
          end
      | CNe =>
          match s1, s2 with
          | [a], [b] => if Z.eqb a b then CTFalse else CTTrue
          | _, _ => if is_intersects s1 s2 then CTUnknown else CTTrue
          end
      | _ => ctruth_of_ival (IvalBackward.forward_comp (crel_to_ival r) (is_to_itv s1) (is_to_itv s2))
      end
  | _, _ =>
      match iv_to_itv_opt v1, iv_to_itv_opt v2 with
      | Some t1, Some t2 => ctruth_of_ival (IvalBackward.forward_comp (crel_to_ival r) t1 t2)
      | _, _ => CTUnknown
      end
  end.

(** Backward integer comparison on the left operand. *)

Definition iv_backward_comp_int_left (sc : Z) (r : crel) (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => iv_bottom
  | ISet s1, ISet s2 =>
      ISet (is_filter (fun x => existsb (fun y => eval_crel_bool r x y) s2) s1)
  | _, _ =>
      match iv_to_itv_opt v1, iv_to_itv_opt v2 with
      | Some t1, Some t2 =>
          let refined := iv_of_itv_or_bottom sc (IvalBackward.backward_comp_left (crel_to_ival r) t1 t2) in
          iv_narrow sc v1 refined
      | _, _ => iv_bottom
      end
  end.

(** Backward multiplication on the left operand. *)

Definition iv_backward_mult_int_left (sc : Z) (right result : ival) : cval_or_bottom (option ival) :=
  match iv_to_itv_opt right, iv_to_itv_opt result with
  | Some t_right, Some t_result =>
      match IvalBackward.backward_mult_int_left t_right t_result with
      | IvalSpec.Bottom => CVBot
      | IvalSpec.Value None => CVVal None
      | IvalSpec.Value (Some t) => CVVal (Some (iv_of_itv sc t))
      end
  | _, _ => CVBot
  end.

(** Proofs for Section 3 integer transfers. *)

Theorem iv_add_int_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 -> wf_ival sc (iv_add_int sc v1 v2).
Proof. intros sc v1 v2 Hsc. apply iv_binop_int_wf; [exact Hsc | apply IvalArith.add_wf]. Qed.

Theorem iv_add_int_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  gamma_ival_int (iv_add_int sc v1 v2) (x + y).
Proof.
  intros sc v1 v2. apply iv_binop_int_sound; [apply IvalArith.add_wf | apply IvalArith.add_sound].
Qed.

Theorem iv_sub_int_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 -> wf_ival sc (iv_sub_int sc v1 v2).
Proof. intros sc v1 v2 Hsc. apply iv_binop_int_wf; [exact Hsc | apply IvalArith.sub_wf]. Qed.

Theorem iv_sub_int_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  gamma_ival_int (iv_sub_int sc v1 v2) (x - y).
Proof.
  intros sc v1 v2. apply iv_binop_int_sound; [apply IvalArith.sub_wf | apply IvalArith.sub_sound].
Qed.

Theorem iv_mul_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 -> wf_ival sc (iv_mul sc v1 v2).
Proof. intros sc v1 v2 Hsc. apply iv_binop_int_wf; [exact Hsc | apply IvalArith.mul_wf]. Qed.

Theorem iv_mul_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  gamma_ival_int (iv_mul sc v1 v2) (x * y).
Proof.
  intros sc v1 v2. apply iv_binop_int_sound; [apply IvalArith.mul_wf | apply IvalArith.mul_sound].
Qed.

Theorem iv_div_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 -> wf_ival sc (iv_div sc v1 v2).
Proof.
  intros sc v1 v2 Hsc Hwf1 Hwf2. unfold iv_div.
  destruct (iv_to_itv_opt v1) as [t1|] eqn:H1, (iv_to_itv_opt v2) as [t2|] eqn:H2;
    try (apply iv_bottom_wf; exact Hsc).
  apply iv_of_itv_or_bottom_wf; [exact Hsc |].
  intros t Ht. eapply IvalArith.div_wf; exact Ht.
Qed.

Theorem iv_div_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y -> y <> 0 ->
  gamma_ival_int (iv_div sc v1 v2) (Z.quot x y).
Proof.
  intros sc v1 v2 Hwf1 Hwf2 x y Hx Hy Hnz. unfold iv_div.
  destruct (iv_to_itv_opt_sound sc v1 x Hwf1 Hx) as [t1 [Ht1 Hgt1]].
  destruct (iv_to_itv_opt_sound sc v2 y Hwf2 Hy) as [t2 [Ht2 Hgt2]].
  rewrite Ht1, Ht2.
  assert (Hwft1 : IvalSpec.wf t1) by (eapply iv_to_itv_opt_wf; [exact Hwf1 | exact Ht1]).
  assert (Hwft2 : IvalSpec.wf t2) by (eapply iv_to_itv_opt_wf; [exact Hwf2 | exact Ht2]).
  destruct (IvalArith.div_sound t1 t2 Hwft1 Hwft2 x y Hgt1 Hgt2 Hnz) as [r [Hr Hgr]].
  rewrite Hr. simpl.
  apply iv_of_itv_sound; [eapply IvalArith.div_wf; eassumption | exact Hgr].
Qed.

Theorem iv_c_rem_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 -> wf_ival sc (iv_c_rem sc v1 v2).
Proof.
  intros sc v1 v2 Hsc Hwf1 Hwf2. unfold iv_c_rem.
  destruct (iv_to_itv_opt v1) as [t1|] eqn:H1, (iv_to_itv_opt v2) as [t2|] eqn:H2;
    try (apply iv_bottom_wf; exact Hsc).
  apply iv_of_itv_or_bottom_wf; [exact Hsc |].
  intros t Ht. eapply IvalArith.c_rem_wf; exact Ht.
Qed.

Theorem iv_c_rem_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y -> y <> 0 ->
  gamma_ival_int (iv_c_rem sc v1 v2) (Z.rem x y).
Proof.
  intros sc v1 v2 Hwf1 Hwf2 x y Hx Hy Hnz. unfold iv_c_rem.
  destruct (iv_to_itv_opt_sound sc v1 x Hwf1 Hx) as [t1 [Ht1 Hgt1]].
  destruct (iv_to_itv_opt_sound sc v2 y Hwf2 Hy) as [t2 [Ht2 Hgt2]].
  rewrite Ht1, Ht2.
  assert (Hwft1 : IvalSpec.wf t1) by (eapply iv_to_itv_opt_wf; [exact Hwf1 | exact Ht1]).
  assert (Hwft2 : IvalSpec.wf t2) by (eapply iv_to_itv_opt_wf; [exact Hwf2 | exact Ht2]).
  destruct (IvalArith.c_rem_sound t1 t2 Hwft1 Hwft2 x y Hgt1 Hgt2 Hnz) as [r [Hr Hgr]].
  rewrite Hr. simpl.
  apply iv_of_itv_sound; [eapply IvalArith.c_rem_wf; eassumption | exact Hgr].
Qed.

Theorem iv_cast_int_to_int_wf : forall sc size signed v,
  0 <= sc -> wf_ival sc v -> wf_ival sc (iv_cast_int_to_int sc size signed v).
Proof.
  intros sc size signed v Hsc Hwf.
  destruct v as [[| x xs] | fv | fv | t]; simpl; try (apply iv_bottom_wf; exact Hsc).
  - destruct (Z.leb size 0); [apply iv_top_wf | apply is_promote_or_set_wf; apply is_map_sorted].
  - apply iv_of_itv_wf. destruct (Z.leb_spec size 0) as [Hle0 | Hpos].
    + unfold IvalArith.cast. rewrite (proj2 (Z.leb_le size 0) Hle0). apply IvalSpec.top_wf.
    + apply IvalArith.cast_wf; [lia | exact Hwf].
Qed.

Theorem iv_cast_int_to_int_sound : forall sc size signed v,
  wf_ival sc v -> 1 <= size ->
  forall x, gamma_ival_int v x ->
  gamma_ival_int (iv_cast_int_to_int sc size signed v) (IvalSpec.z_cast size signed x).
Proof.
  intros sc size signed v Hwf Hsz x Hx.
  destruct v as [[| a xs] | fv | fv | t]; unfold gamma_ival_int, gamma_ival in Hx; simpl in *;
    try contradiction.
  - rewrite (proj2 (Z.leb_gt size 0) ltac:(lia)).
    apply is_promote_or_set_sound; [apply is_map_sorted |].
    apply is_map_sound. exists x. split; [exact Hx | reflexivity].
  - apply iv_of_itv_sound; [apply IvalArith.cast_wf; [exact Hsz | exact Hwf] |].
    apply IvalArith.cast_sound; assumption.
Qed.

Theorem iv_bitwise_and_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 -> wf_ival sc (iv_bitwise_and sc v1 v2).
Proof. intros sc v1 v2 Hsc. apply iv_binop_int_wf; [exact Hsc | apply IvalBitwise.bitwise_and_wf]. Qed.

Theorem iv_bitwise_and_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  gamma_ival_int (iv_bitwise_and sc v1 v2) (Z.land x y).
Proof.
  intros sc v1 v2. apply iv_binop_int_sound; [apply IvalBitwise.bitwise_and_wf | apply IvalBitwise.bitwise_and_sound].
Qed.

Theorem iv_bitwise_or_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 -> wf_ival sc (iv_bitwise_or sc v1 v2).
Proof. intros sc v1 v2 Hsc. apply iv_binop_int_wf; [exact Hsc | apply IvalBitwise.bitwise_or_wf]. Qed.

Theorem iv_bitwise_or_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  gamma_ival_int (iv_bitwise_or sc v1 v2) (Z.lor x y).
Proof.
  intros sc v1 v2. apply iv_binop_int_sound; [apply IvalBitwise.bitwise_or_wf | apply IvalBitwise.bitwise_or_sound].
Qed.

Theorem iv_bitwise_xor_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 -> wf_ival sc (iv_bitwise_xor sc v1 v2).
Proof. intros sc v1 v2 Hsc. apply iv_binop_int_wf; [exact Hsc | apply IvalBitwise.bitwise_xor_wf]. Qed.

Theorem iv_bitwise_xor_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  gamma_ival_int (iv_bitwise_xor sc v1 v2) (Z.lxor x y).
Proof.
  intros sc v1 v2. apply iv_binop_int_sound; [apply IvalBitwise.bitwise_xor_wf | apply IvalBitwise.bitwise_xor_sound].
Qed.

Theorem iv_bitwise_not_wf : forall sc size signed v,
  0 <= sc -> wf_ival sc v -> wf_ival sc (iv_bitwise_not sc size signed v).
Proof.
  intros sc size signed v Hsc Hwf.
  destruct v as [[| a xs] | fv | fv | t]; simpl; try (apply iv_bottom_wf; exact Hsc).
  - destruct signed; [apply is_promote_or_set_wf; apply is_map_sorted |].
    destruct (Z.leb size 0); [apply iv_top_wf | apply is_promote_or_set_wf; apply is_map_sorted].
  - destruct signed; apply iv_of_itv_wf.
    + apply IvalBitwise.bitwise_signed_not_wf; exact Hwf.
    + destruct (Z.leb_spec size 0) as [Hle0 | Hpos].
      * unfold IvalBitwise.bitwise_unsigned_not, IvalArith.cast.
        rewrite (proj2 (Z.leb_le size 0) Hle0). apply IvalSpec.top_wf.
      * apply IvalBitwise.bitwise_unsigned_not_wf; [lia | exact Hwf].
Qed.

Theorem iv_bitwise_not_signed_sound : forall sc size v,
  wf_ival sc v ->
  forall x, gamma_ival_int v x ->
  gamma_ival_int (iv_bitwise_not sc size true v) (Z.lnot x).
Proof.
  intros sc size v Hwf x Hx.
  destruct v as [[| a xs] | fv | fv | t]; unfold gamma_ival_int, gamma_ival in Hx; simpl in *;
    try contradiction.
  - apply is_promote_or_set_sound; [apply is_map_sorted |].
    apply is_map_sound. exists x. split; [exact Hx | reflexivity].
  - apply iv_of_itv_sound; [apply IvalBitwise.bitwise_signed_not_wf; exact Hwf |].
    apply IvalBitwise.bitwise_signed_not_sound; assumption.
Qed.

Theorem iv_bitwise_not_unsigned_sound : forall sc size v,
  wf_ival sc v -> 1 <= size ->
  forall x, gamma_ival_int v x ->
  gamma_ival_int (iv_bitwise_not sc size false v) (Z.modulo (Z.lnot x) (Z.pow 2 size)).
Proof.
  intros sc size v Hwf Hsz x Hx.
  destruct v as [[| a xs] | fv | fv | t]; unfold gamma_ival_int, gamma_ival in Hx; simpl in *;
    try contradiction.
  - rewrite (proj2 (Z.leb_gt size 0) ltac:(lia)).
    apply is_promote_or_set_sound; [apply is_map_sorted |].
    apply is_map_sound. exists x. split; [exact Hx | reflexivity].
  - apply iv_of_itv_sound; [apply IvalBitwise.bitwise_unsigned_not_wf; [exact Hsz | exact Hwf] |].
    exact (IvalBitwise.bitwise_unsigned_not_sound size t Hsz Hwf x Hx).
Qed.

Theorem iv_shift_left_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 -> wf_ival sc (iv_shift_left sc v1 v2).
Proof.
  intros sc v1 v2 Hsc Hwf1 Hwf2. unfold iv_shift_left.
  destruct (iv_to_itv_opt v1) as [t1|] eqn:H1, (iv_to_itv_opt v2) as [t2|] eqn:H2;
    try (apply iv_bottom_wf; exact Hsc).
  apply iv_of_itv_or_bottom_wf; [exact Hsc |].
  intros t Ht. eapply IvalBitwise.shift_left_wf;
    [eapply iv_to_itv_opt_wf; [exact Hwf1 | exact H1] | eapply iv_to_itv_opt_wf; [exact Hwf2 | exact H2] | exact Ht].
Qed.

Theorem iv_shift_left_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y -> 0 <= y ->
  gamma_ival_int (iv_shift_left sc v1 v2) (Z.shiftl x y).
Proof.
  intros sc v1 v2 Hwf1 Hwf2 x y Hx Hy Hy0. unfold iv_shift_left.
  destruct (iv_to_itv_opt_sound sc v1 x Hwf1 Hx) as [t1 [Ht1 Hgt1]].
  destruct (iv_to_itv_opt_sound sc v2 y Hwf2 Hy) as [t2 [Ht2 Hgt2]].
  rewrite Ht1, Ht2.
  assert (Hwft1 : IvalSpec.wf t1) by (eapply iv_to_itv_opt_wf; [exact Hwf1 | exact Ht1]).
  assert (Hwft2 : IvalSpec.wf t2) by (eapply iv_to_itv_opt_wf; [exact Hwf2 | exact Ht2]).
  destruct (IvalBitwise.shift_left_sound t1 t2 Hwft1 Hwft2 x y Hgt1 Hgt2 Hy0) as [r [Hr Hgr]].
  rewrite Hr. simpl.
  apply iv_of_itv_sound; [eapply IvalBitwise.shift_left_wf; [exact Hwft1 | exact Hwft2 | exact Hr] | exact Hgr].
Qed.

Theorem iv_shift_right_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 -> wf_ival sc (iv_shift_right sc v1 v2).
Proof.
  intros sc v1 v2 Hsc Hwf1 Hwf2. unfold iv_shift_right.
  destruct (iv_to_itv_opt v1) as [t1|] eqn:H1, (iv_to_itv_opt v2) as [t2|] eqn:H2;
    try (apply iv_bottom_wf; exact Hsc).
  apply iv_of_itv_or_bottom_wf; [exact Hsc |].
  intros t Ht. eapply IvalBitwise.shift_right_wf;
    [eapply iv_to_itv_opt_wf; [exact Hwf1 | exact H1] | eapply iv_to_itv_opt_wf; [exact Hwf2 | exact H2] | exact Ht].
Qed.

Theorem iv_shift_right_sound : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y -> 0 <= y ->
  gamma_ival_int (iv_shift_right sc v1 v2) (Z.shiftr x y).
Proof.
  intros sc v1 v2 Hwf1 Hwf2 x y Hx Hy Hy0. unfold iv_shift_right.
  destruct (iv_to_itv_opt_sound sc v1 x Hwf1 Hx) as [t1 [Ht1 Hgt1]].
  destruct (iv_to_itv_opt_sound sc v2 y Hwf2 Hy) as [t2 [Ht2 Hgt2]].
  rewrite Ht1, Ht2.
  assert (Hwft1 : IvalSpec.wf t1) by (eapply iv_to_itv_opt_wf; [exact Hwf1 | exact Ht1]).
  assert (Hwft2 : IvalSpec.wf t2) by (eapply iv_to_itv_opt_wf; [exact Hwf2 | exact Ht2]).
  destruct (IvalBitwise.shift_right_sound t1 t2 Hwft1 Hwft2 x y Hgt1 Hgt2 Hy0) as [r [Hr Hgr]].
  rewrite Hr. simpl.
  apply iv_of_itv_sound; [eapply IvalBitwise.shift_right_wf; [exact Hwft1 | exact Hwft2 | exact Hr] | exact Hgr].
Qed.

Theorem iv_forward_comp_int_sound : forall sc r v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  (iv_forward_comp_int r v1 v2 = CTTrue -> eval_crel r x y) /\
  (iv_forward_comp_int r v1 v2 = CTFalse -> ~ eval_crel r x y).
Proof.
  intros sc r v1 v2 Hwf1 Hwf2 x y Hx Hy.
  assert (Hdelegate : forall t1 t2,
    IvalSpec.wf t1 -> IvalSpec.wf t2 ->
    IvalSpec.gamma t1 x -> IvalSpec.gamma t2 y ->
    (ctruth_of_ival (IvalBackward.forward_comp (crel_to_ival r) t1 t2) = CTTrue -> eval_crel r x y) /\
    (ctruth_of_ival (IvalBackward.forward_comp (crel_to_ival r) t1 t2) = CTFalse -> ~ eval_crel r x y)).
  { intros t1 t2 Hwt1 Hwt2 Hgt1 Hgt2.
    pose proof (IvalBackward.forward_comp_sound (crel_to_ival r) t1 t2 Hwt1 Hwt2 x y Hgt1 Hgt2) as [Ht Hf].
    destruct (IvalBackward.forward_comp (crel_to_ival r) t1 t2) eqn:Hfc; simpl; split; try discriminate.
    - intros _. apply Ht. reflexivity.
    - intros _. apply Hf. reflexivity. }
  destruct v1 as [[| a1 s1] | fv1 | fv1 | t1], v2 as [[| a2 s2] | fv2 | fv2 | t2];
    unfold gamma_ival_int, gamma_ival in Hx, Hy; try contradiction.
  - destruct Hwf1 as [Hs1 _], Hwf2 as [Hs2 _].
    destruct r; simpl.
    + apply Hdelegate; try (apply is_to_itv_wf; assumption); apply is_to_itv_sound; assumption.
    + apply Hdelegate; try (apply is_to_itv_wf; assumption); apply is_to_itv_sound; assumption.
    + apply Hdelegate; try (apply is_to_itv_wf; assumption); apply is_to_itv_sound; assumption.
    + apply Hdelegate; try (apply is_to_itv_wf; assumption); apply is_to_itv_sound; assumption.
    + destruct s1 as [| b1 s1'], s2 as [| b2 s2'].
      * destruct Hx as [<- | []], Hy as [<- | []].
        destruct (Z.eqb_spec a1 a2); split; try discriminate; intros _; unfold eval_crel, IvalSpec.eval_rel; simpl; lia.
      * destruct (is_intersects [a1] (a2 :: b2 :: s2')) eqn:Hi; split; try discriminate.
        unfold eval_crel, IvalSpec.eval_rel; simpl; intros _ Heq; subst y.
        assert (Htrue : is_intersects [a1] (a2 :: b2 :: s2') = true).
        { apply is_intersects_iff; try assumption. exists x. split; assumption. }
        congruence.
      * destruct (is_intersects (a1 :: b1 :: s1') [a2]) eqn:Hi; split; try discriminate.
        unfold eval_crel, IvalSpec.eval_rel; simpl; intros _ Heq; subst y.
        assert (Htrue : is_intersects (a1 :: b1 :: s1') [a2] = true).
        { apply is_intersects_iff; try assumption. exists x. split; assumption. }
        congruence.
      * destruct (is_intersects (a1 :: b1 :: s1') (a2 :: b2 :: s2')) eqn:Hi; split; try discriminate.
        unfold eval_crel, IvalSpec.eval_rel; simpl; intros _ Heq; subst y.
        assert (Htrue : is_intersects (a1 :: b1 :: s1') (a2 :: b2 :: s2') = true).
        { apply is_intersects_iff; try assumption. exists x. split; assumption. }
        congruence.
    + destruct s1 as [| b1 s1'], s2 as [| b2 s2'].
      * destruct Hx as [<- | []], Hy as [<- | []].
        destruct (Z.eqb_spec a1 a2); split; try discriminate; intros _; unfold eval_crel, IvalSpec.eval_rel; simpl; lia.
      * destruct (is_intersects [a1] (a2 :: b2 :: s2')) eqn:Hi; split; try discriminate.
        unfold eval_crel, IvalSpec.eval_rel; simpl; intros _ Heq; subst y.
        assert (Htrue : is_intersects [a1] (a2 :: b2 :: s2') = true).
        { apply is_intersects_iff; try assumption. exists x. split; assumption. }
        congruence.
      * destruct (is_intersects (a1 :: b1 :: s1') [a2]) eqn:Hi; split; try discriminate.
        unfold eval_crel, IvalSpec.eval_rel; simpl; intros _ Heq; subst y.
        assert (Htrue : is_intersects (a1 :: b1 :: s1') [a2] = true).
        { apply is_intersects_iff; try assumption. exists x. split; assumption. }
        congruence.
      * destruct (is_intersects (a1 :: b1 :: s1') (a2 :: b2 :: s2')) eqn:Hi; split; try discriminate.
        unfold eval_crel, IvalSpec.eval_rel; simpl; intros _ Heq; subst y.
        assert (Htrue : is_intersects (a1 :: b1 :: s1') (a2 :: b2 :: s2') = true).
        { apply is_intersects_iff; try assumption. exists x. split; assumption. }
        congruence.
  - destruct Hwf1 as [Hs1 _]. simpl.
    apply Hdelegate; [apply is_to_itv_wf; exact Hs1 | exact Hwf2 | apply is_to_itv_sound; assumption | exact Hy].
  - destruct Hwf2 as [Hs2 _]. simpl.
    apply Hdelegate; [exact Hwf1 | apply is_to_itv_wf; exact Hs2 | exact Hx | apply is_to_itv_sound; assumption].
  - simpl. apply Hdelegate; assumption.
Qed.

Theorem iv_backward_comp_int_left_wf : forall sc r v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_backward_comp_int_left sc r v1 v2).
Proof.
  intros sc r v1 v2 Hsc Hwf1 Hwf2.
  destruct v1 as [[| a1 s1] | fv1 | fv1 | t1], v2 as [[| a2 s2] | fv2 | fv2 | t2];
    cbn [iv_backward_comp_int_left iv_to_itv_opt]; try (apply iv_bottom_wf; exact Hsc).
  - apply is_filter_wf. exact Hwf1.
  - apply iv_narrow_wf; [exact Hsc | exact Hwf1 |].
    apply iv_of_itv_or_bottom_wf; [exact Hsc |].
    intros t Ht. eapply IvalBackward.backward_comp_left_wf;
      [destruct Hwf1 as [Hs1 _]; apply is_to_itv_wf; exact Hs1 | exact Hwf2 | exact Ht].
  - apply iv_narrow_wf; [exact Hsc | exact Hwf1 |].
    apply iv_of_itv_or_bottom_wf; [exact Hsc |].
    intros t Ht. eapply IvalBackward.backward_comp_left_wf;
      [exact Hwf1 | destruct Hwf2 as [Hs2 _]; apply is_to_itv_wf; exact Hs2 | exact Ht].
  - apply iv_narrow_wf; [exact Hsc | exact Hwf1 |].
    apply iv_of_itv_or_bottom_wf; [exact Hsc |].
    intros t Ht. eapply IvalBackward.backward_comp_left_wf; [exact Hwf1 | exact Hwf2 | exact Ht].
Qed.

Theorem iv_backward_comp_int_left_sound : forall sc r v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y -> eval_crel r x y ->
  gamma_ival_int (iv_backward_comp_int_left sc r v1 v2) x.
Proof.
  intros sc r v1 v2 Hsc Hwf1 Hwf2 x y Hx Hy Hrel.
  destruct v1 as [[| a1 s1] | fv1 | fv1 | t1], v2 as [[| a2 s2] | fv2 | fv2 | t2];
    unfold gamma_ival_int, gamma_ival in Hx, Hy; try contradiction.
  - cbn [iv_backward_comp_int_left]. apply is_filter_sound. split; [exact Hx |].
    apply existsb_exists. exists y. split; [exact Hy | apply eval_crel_bool_spec; exact Hrel].
  - cbn [iv_backward_comp_int_left iv_to_itv_opt]. destruct Hwf1 as [Hs1 Hlen1].
    assert (Hwt1 : IvalSpec.wf (is_to_itv (a1 :: s1))) by (apply is_to_itv_wf; exact Hs1).
    assert (Hgt1 : IvalSpec.gamma (is_to_itv (a1 :: s1)) x) by (apply is_to_itv_sound; assumption).
    destruct (IvalBackward.backward_comp_left_sound (crel_to_ival r) _ t2 Hwt1 Hwf2 x y Hgt1 Hy Hrel)
      as [tr [Htr Hgtr]].
    rewrite Htr. cbn [iv_of_itv_or_bottom].
    assert (Hwtr : IvalSpec.wf tr) by (eapply IvalBackward.backward_comp_left_wf; [exact Hwt1 | exact Hwf2 | exact Htr]).
    apply iv_narrow_sound; [split; assumption | apply iv_of_itv_wf; exact Hwtr | exact Hx |].
    apply iv_of_itv_sound; [exact Hwtr | exact Hgtr].
  - cbn [iv_backward_comp_int_left iv_to_itv_opt]. destruct Hwf2 as [Hs2 Hlen2].
    assert (Hwt2 : IvalSpec.wf (is_to_itv (a2 :: s2))) by (apply is_to_itv_wf; exact Hs2).
    assert (Hgt2 : IvalSpec.gamma (is_to_itv (a2 :: s2)) y) by (apply is_to_itv_sound; assumption).
    destruct (IvalBackward.backward_comp_left_sound (crel_to_ival r) t1 _ Hwf1 Hwt2 x y Hx Hgt2 Hrel)
      as [tr [Htr Hgtr]].
    rewrite Htr. cbn [iv_of_itv_or_bottom].
    assert (Hwtr : IvalSpec.wf tr) by (eapply IvalBackward.backward_comp_left_wf; [exact Hwf1 | exact Hwt2 | exact Htr]).
    apply iv_narrow_sound; [exact Hwf1 | apply iv_of_itv_wf; exact Hwtr | exact Hx |].
    apply iv_of_itv_sound; [exact Hwtr | exact Hgtr].
  - cbn [iv_backward_comp_int_left iv_to_itv_opt].
    destruct (IvalBackward.backward_comp_left_sound (crel_to_ival r) t1 t2 Hwf1 Hwf2 x y Hx Hy Hrel)
      as [tr [Htr Hgtr]].
    rewrite Htr. cbn [iv_of_itv_or_bottom].
    assert (Hwtr : IvalSpec.wf tr) by (eapply IvalBackward.backward_comp_left_wf; [exact Hwf1 | exact Hwf2 | exact Htr]).
    apply iv_narrow_sound; [exact Hwf1 | apply iv_of_itv_wf; exact Hwtr | exact Hx |].
    apply iv_of_itv_sound; [exact Hwtr | exact Hgtr].
Qed.

Theorem iv_backward_mult_int_left_wf : forall sc right result v,
  wf_ival sc right -> wf_ival sc result ->
  iv_backward_mult_int_left sc right result = CVVal (Some v) ->
  wf_ival sc v.
Proof.
  intros sc right result v Hwfr Hwfres Heq.
  unfold iv_backward_mult_int_left in Heq.
  destruct (iv_to_itv_opt right) as [tr|] eqn:Hr, (iv_to_itv_opt result) as [tres|] eqn:Hres;
    try discriminate.
  destruct (IvalBackward.backward_mult_int_left tr tres) as [| [t|]] eqn:Hbm; try discriminate.
  inversion Heq; subst; clear Heq.
  apply iv_of_itv_wf. eapply IvalBackward.backward_mult_int_left_wf;
    [eapply iv_to_itv_opt_wf; [exact Hwfr | exact Hr] | eapply iv_to_itv_opt_wf; [exact Hwfres | exact Hres] | exact Hbm].
Qed.

Theorem iv_backward_mult_int_left_sound : forall sc right result,
  wf_ival sc right -> wf_ival sc result ->
  forall x y, gamma_ival_int right y -> gamma_ival_int result (x * y) ->
  match iv_backward_mult_int_left sc right result with
  | CVBot => Logic.False
  | CVVal None => Logic.True
  | CVVal (Some v) => gamma_ival_int v x
  end.
Proof.
  intros sc right result Hwfr Hwfres x y Hy Hxy.
  unfold iv_backward_mult_int_left.
  destruct (iv_to_itv_opt_sound sc right y Hwfr Hy) as [tr [Hr Hgr]].
  destruct (iv_to_itv_opt_sound sc result (x * y) Hwfres Hxy) as [tres [Hres Hgres]].
  rewrite Hr, Hres.
  assert (Hwtr : IvalSpec.wf tr) by (eapply iv_to_itv_opt_wf; [exact Hwfr | exact Hr]).
  assert (Hwtres : IvalSpec.wf tres) by (eapply iv_to_itv_opt_wf; [exact Hwfres | exact Hres]).
  pose proof (IvalBackward.backward_mult_int_left_sound tr tres Hwtr Hwtres x y Hgr Hgres) as Hbm.
  destruct (IvalBackward.backward_mult_int_left tr tres) as [| [t|]] eqn:Heq; try exact Hbm.
  apply iv_of_itv_sound; [eapply IvalBackward.backward_mult_int_left_wf; [exact Hwtr | exact Hwtres | exact Heq] | exact Hbm].
Qed.

(** ========================================================================= *)
(** Section 4: IEEE-754 Bit-Level Conversions & Reinterpretation (Discrete!)  *)
(** ========================================================================= *)

Definition b32_canon_nan : {x : binary32 | Binary.is_nan 24 128 x = true} :=
  exist _ (Binary.B754_nan 24 128 false (Pos.shiftl 1 22) eq_refl) eq_refl.

Definition b64_canon_nan : {x : binary64 | Binary.is_nan 53 1024 x = true} :=
  exist _ (Binary.B754_nan 53 1024 false (Pos.shiftl 1 51) eq_refl) eq_refl.

Definition flt32_to_bits (f : flt 24 128) : Z :=
  bits_of_b32 (Binary.BSN2B 24 128 b32_canon_nan f).

Definition flt32_of_bits (b : Z) : flt 24 128 :=
  Binary.B2BSN 24 128 (b32_of_bits b).

Definition flt64_to_bits (f : flt 53 1024) : Z :=
  bits_of_b64 (Binary.BSN2B 53 1024 b64_canon_nan f).

Definition flt64_of_bits (b : Z) : flt 53 1024 :=
  Binary.B2BSN 53 1024 (b64_of_bits b).

(** Concrete bit-pattern constants for binary32 and binary64. *)

Definition f32_sign_bit : Z := 2147483648.
Definition f32_pos_inf_bits : Z := 2139095040.
Definition f32_neg_inf_bits : Z := 4286578688.
Definition f32_mod_bits : Z := 4294967296.

Definition f64_sign_bit : Z := 9223372036854775808.
Definition f64_pos_inf_bits : Z := 9218868437227405312.
Definition f64_neg_inf_bits : Z := 18442240474082181120.
Definition f64_mod_bits : Z := 18446744073709551616.

(** Exact algebraic bijection between [bits_of_binary_float] and [flt_rank]. *)

Lemma bits_of_non_nan_rank_gen : forall mw ew
  (Hmw : 0 < mw) (Hew : 0 < ew)
  (Hmax : mw + 1 < Z.pow 2 (ew - 1))
  (nan : {x : Binary.binary_float (mw + 1) (Z.pow 2 (ew - 1)) | Binary.is_nan _ _ x = true})
  (x : flt (mw + 1) (Z.pow 2 (ew - 1))),
  flt_is_nan (mw + 1) (Z.pow 2 (ew - 1)) x = false ->
  let prec := mw + 1 in
  let emax := Z.pow 2 (ew - 1) in
  let sign_bit := Z.pow 2 (mw + ew) in
  let pos_inf_b := (Z.pow 2 ew - 1) * Z.pow 2 mw in
  let b := bits_of_binary_float mw ew (Binary.BSN2B prec emax nan x) in
  (flt_sign prec emax x = false -> b = flt_rank prec emax x - 1 /\ 0 <= b <= pos_inf_b) /\
  (flt_sign prec emax x = true -> b = sign_bit - flt_rank prec emax x /\ sign_bit <= b <= sign_bit + pos_inf_b).
Proof.
  intros mw ew Hmw Hew Hmax nan x Hnx. cbv zeta.
  set (prec := mw + 1).
  set (emax := Z.pow 2 (ew - 1)).
  assert (Hprec : 1 < prec) by (unfold prec; lia).
  assert (Hpow_ew : Z.pow 2 ew = 2 * emax).
  { unfold emax. replace ew with (Z.succ (ew - 1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (Hpow_mw_pos : 0 < Z.pow 2 mw) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpow_ew_pos : 0 < Z.pow 2 ew) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpow_sum : Z.pow 2 (mw + ew) = Z.pow 2 ew * Z.pow 2 mw).
  { rewrite Z.pow_add_r by lia. lia. }
  assert (Hhalf : flt_half_mant prec = Z.pow 2 mw).
  { unfold flt_half_mant, prec. f_equal. lia. }
  assert (Hmax_mag_eq : flt_max_mag prec emax + 1 = (Z.pow 2 ew - 1) * Z.pow 2 mw).
  { unfold flt_max_mag. replace (prec - 1) with mw by (unfold prec; lia). nia. }
  destruct x as [s | s | | s m e Hb]; simpl in Hnx; try discriminate.
  - (* B754_zero s *)
    unfold bits_of_binary_float, join_bits, Binary.BSN2B, flt_sign, flt_rank; simpl.
    rewrite !Z.shiftl_mul_pow2 by lia.
    destruct s; split; intro Hs; try discriminate; split; nia.
  - (* B754_infinity s *)
    unfold bits_of_binary_float, join_bits, Binary.BSN2B, flt_sign, flt_rank; simpl.
    rewrite !Z.shiftl_mul_pow2 by lia.
    destruct s; split; intro Hs; try discriminate; split; nia.
  - (* B754_finite s m e Hb *)
    pose proof (bounded_elim prec emax m e Hprec Hmax Hb) as [[He_lo He_hi] [Hm_lt Hcan]].
    pose proof (mag_rank_bounds prec emax m e Hprec Hmax Hb) as [Hmr_lo Hmr_hi].
    cbn [Binary.BSN2B flt_sign flt_rank] in *.
    unfold bits_of_binary_float, join_bits, mag_rank in *; cbv zeta in *.
    rewrite Hhalf in *.
    unfold SpecFloat.emin, flt_emin in *.
    assert (Hsub_imp : Z.pos m - Z.pow 2 mw < 0 -> e = 3 - emax - prec).
    { intro Hlt. destruct Hcan as [He_eq | Hnorm_c]; [exact He_eq |].
      replace (prec - 1) with mw in Hnorm_c by (unfold prec; lia). lia. }
    destruct s; split; intro Hs; try discriminate;
      destruct (Z.leb_spec 0 (Z.pos m - Z.pow 2 mw)) as [Hnorm | Hsub];
      rewrite !Z.shiftl_mul_pow2 by lia;
      try (rewrite (Hsub_imp Hsub) in *);
      unfold prec, emax, flt_half_mant in *;
      replace (mw + 1 - 1) with mw in * by lia;
      (split; [try rewrite Hpow_sum; ring | rewrite ?Hpow_sum; nia]).
Qed.

Theorem flt32_of_to_bits : forall f, flt32_of_bits (flt32_to_bits f) = f.
Proof.
  intro f. unfold flt32_of_bits, flt32_to_bits, bits_of_b32, b32_of_bits.
  rewrite binary_float_of_bits_of_binary_float.
  apply Binary.B2BSN_BSN2B.
Qed.

Theorem flt64_of_to_bits : forall f, flt64_of_bits (flt64_to_bits f) = f.
Proof.
  intro f. unfold flt64_of_bits, flt64_to_bits, bits_of_b64, b64_of_bits.
  rewrite binary_float_of_bits_of_binary_float.
  apply Binary.B2BSN_BSN2B.
Qed.

Lemma bits_BSN2B_B2BSN_non_nan : forall prec emax
  (nan : {x : Binary.binary_float prec emax | Binary.is_nan _ _ x = true})
  (x : Binary.binary_float prec emax),
  Binary.is_nan _ _ x = false ->
  Binary.BSN2B _ _ nan (Binary.B2BSN _ _ x) = x.
Proof.
  intros prec emax nan x Hnx.
  destruct x as [s | s | s pl Hpl | s m e Hb]; simpl in Hnx; try discriminate; reflexivity.
Qed.

Theorem flt32_to_of_bits_non_nan : forall b,
  0 <= b < f32_mod_bits ->
  flt_is_nan 24 128 (flt32_of_bits b) = false ->
  flt32_to_bits (flt32_of_bits b) = b.
Proof.
  intros b Hbd Hnn.
  unfold flt32_to_bits, flt32_of_bits, bits_of_b32, b32_of_bits in *.
  rewrite bits_BSN2B_B2BSN_non_nan.
  - apply bits_of_binary_float_of_bits. exact Hbd.
  - rewrite <- Binary.is_nan_B2BSN. exact Hnn.
Qed.

Theorem flt64_to_of_bits_non_nan : forall b,
  0 <= b < f64_mod_bits ->
  flt_is_nan 53 1024 (flt64_of_bits b) = false ->
  flt64_to_bits (flt64_of_bits b) = b.
Proof.
  intros b Hbd Hnn.
  unfold flt64_to_bits, flt64_of_bits, bits_of_b64, b64_of_bits in *.
  rewrite bits_BSN2B_B2BSN_non_nan.
  - apply bits_of_binary_float_of_bits. exact Hbd.
  - rewrite <- Binary.is_nan_B2BSN. exact Hnn.
Qed.

Lemma flt32_bits_rank : forall x,
  flt_is_nan 24 128 x = false ->
  (flt_sign 24 128 x = false -> flt32_to_bits x = flt_rank 24 128 x - 1 /\ 0 <= flt32_to_bits x <= f32_pos_inf_bits) /\
  (flt_sign 24 128 x = true -> flt32_to_bits x = f32_sign_bit - flt_rank 24 128 x /\ f32_sign_bit <= flt32_to_bits x <= f32_neg_inf_bits).
Proof.
  intros x Hnx.
  exact (bits_of_non_nan_rank_gen 23 8 ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity) b32_canon_nan x Hnx).
Qed.

Lemma flt64_bits_rank : forall x,
  flt_is_nan 53 1024 x = false ->
  (flt_sign 53 1024 x = false -> flt64_to_bits x = flt_rank 53 1024 x - 1 /\ 0 <= flt64_to_bits x <= f64_pos_inf_bits) /\
  (flt_sign 53 1024 x = true -> flt64_to_bits x = f64_sign_bit - flt_rank 53 1024 x /\ f64_sign_bit <= flt64_to_bits x <= f64_neg_inf_bits).
Proof.
  intros x Hnx.
  exact (bits_of_non_nan_rank_gen 52 11 ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity) b64_canon_nan x Hnx).
Qed.

(** NaN bit range characterization for binary32 and binary64. *)

Lemma bits_is_nan_range_gen : forall mw ew
  (Hmw : 0 < mw) (Hew : 0 < ew)
  (Hmax : mw + 1 < Z.pow 2 (ew - 1))
  (b : Z),
  let sign_bit := Z.pow 2 (mw + ew) in
  let pos_inf_b := (Z.pow 2 ew - 1) * Z.pow 2 mw in
  let neg_inf_b := sign_bit + pos_inf_b in
  let mod_b := Z.pow 2 (mw + ew + 1) in
  0 <= b < mod_b ->
  (flt_is_nan (mw + 1) (Z.pow 2 (ew - 1))
     (Binary.B2BSN _ _ (binary_float_of_bits mw ew Hmw Hew Hmax b)) = true <->
   (pos_inf_b < b < sign_bit \/ neg_inf_b < b < mod_b)).
Proof.
  intros mw ew Hmw Hew Hmax b sign_bit pos_inf_b neg_inf_b mod_b Hbd.
  set (x := binary_float_of_bits mw ew Hmw Hew Hmax b).
  assert (Hbx : bits_of_binary_float mw ew x = b) by (apply bits_of_binary_float_of_bits; exact Hbd).
  change (flt_is_nan (mw + 1) (2 ^ (ew - 1)) (Binary.B2BSN _ _ x)) with (BinarySingleNaN.is_nan (Binary.B2BSN _ _ x)).
  rewrite Binary.is_nan_B2BSN.
  assert (Hpow_mw : 0 < Z.pow 2 mw) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpow_ew : 0 < Z.pow 2 ew) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpow_sum : sign_bit = Z.pow 2 ew * Z.pow 2 mw).
  { unfold sign_bit. rewrite Z.pow_add_r by lia. lia. }
  assert (Hpow_mod : mod_b = 2 * sign_bit).
  { unfold mod_b, sign_bit. replace (mw + ew + 1) with (Z.succ (mw + ew)) by lia.
    rewrite Z.pow_succ_r by lia. reflexivity. }
  split.
  - intro Hnan.
    destruct x as [s | s | s pl Hpl | s m e Hb]; simpl in Hnan; try discriminate.
    unfold bits_of_binary_float, join_bits in Hbx.
    rewrite !Z.shiftl_mul_pow2 in Hbx by lia.
    assert (Hpl_bd : 0 < Z.pos pl < Z.pow 2 mw).
    { unfold Binary.nan_pl in Hpl. rewrite Z.ltb_lt in Hpl.
      change (Z.pos (SpecFloat.digits2_pos pl)) with (SpecFloat.Zdigits2 (Z.pos pl)) in Hpl.
      rewrite Zdigits2_Zdigits in Hpl.
      split; [lia | apply zdigits2_le_iff; lia]. }
    destruct s; [right | left]; unfold pos_inf_b, neg_inf_b in *; nia.
  - intro Hrange.
    destruct (Binary.is_nan _ _ x) eqn:Hnan; [reflexivity |].
    exfalso.
    set (nan := exist (fun y => Binary.is_nan (mw + 1) (Z.pow 2 (ew - 1)) y = true)
                      (Binary.B754_nan (mw + 1) (Z.pow 2 (ew - 1)) false 1%positive
                         (proj2 (Z.ltb_lt 1 (mw + 1)) ltac:(lia))) eq_refl).
    pose proof (bits_of_non_nan_rank_gen mw ew Hmw Hew Hmax nan (Binary.B2BSN _ _ x)) as Hrk.
    assert (Hnan_bsn : flt_is_nan (mw + 1) (2 ^ (ew - 1)) (Binary.B2BSN _ _ x) = false).
    { change (flt_is_nan (mw + 1) (2 ^ (ew - 1)) (Binary.B2BSN _ _ x)) with (BinarySingleNaN.is_nan (Binary.B2BSN _ _ x)).
      rewrite Binary.is_nan_B2BSN. exact Hnan. }
    specialize (Hrk Hnan_bsn). cbv zeta in Hrk.
    rewrite bits_BSN2B_B2BSN_non_nan in Hrk by exact Hnan.
    rewrite Hbx in Hrk.
    destruct Hrk as [Hp Hn].
    destruct (flt_sign (mw + 1) (Z.pow 2 (ew - 1)) (Binary.B2BSN _ _ x)) eqn:Hs.
    + specialize (Hn eq_refl). destruct Hn as [_ Hnb].
      unfold pos_inf_b, neg_inf_b, sign_bit in *. lia.
    + specialize (Hp eq_refl). destruct Hp as [_ Hpb].
      unfold pos_inf_b, neg_inf_b, sign_bit in *. lia.
Qed.

Theorem flt32_of_bits_is_nan_iff : forall b,
  0 <= b < f32_mod_bits ->
  (flt_is_nan 24 128 (flt32_of_bits b) = true <->
   (f32_pos_inf_bits < b < f32_sign_bit \/ f32_neg_inf_bits < b < f32_mod_bits)).
Proof.
  intros b Hbd.
  exact (bits_is_nan_range_gen 23 8 eq_refl eq_refl eq_refl b Hbd).
Qed.

Theorem flt64_of_bits_is_nan_iff : forall b,
  0 <= b < f64_mod_bits ->
  (flt_is_nan 53 1024 (flt64_of_bits b) = true <->
   (f64_pos_inf_bits < b < f64_sign_bit \/ f64_neg_inf_bits < b < f64_mod_bits)).
Proof.
  intros b Hbd.
  exact (bits_is_nan_range_gen 52 11 eq_refl eq_refl eq_refl b Hbd).
Qed.

(** Monotonicity on positive bit range & order inversion on negative bit range! *)

Theorem flt32_of_bits_pos_mono : forall b1 b2,
  0 <= b1 <= b2 -> b2 <= f32_pos_inf_bits ->
  flt_le (flt32_of_bits b1) (flt32_of_bits b2).
Proof.
  intros b1 b2 H12 Hhi.
  assert (Hbd1 : 0 <= b1 < f32_mod_bits) by (unfold f32_pos_inf_bits, f32_mod_bits in *; lia).
  assert (Hbd2 : 0 <= b2 < f32_mod_bits) by (unfold f32_pos_inf_bits, f32_mod_bits in *; lia).
  assert (Hnn1 : flt_is_nan 24 128 (flt32_of_bits b1) = false).
  { destruct (flt_is_nan 24 128 (flt32_of_bits b1)) eqn:E; [| reflexivity].
    apply flt32_of_bits_is_nan_iff in E; [| exact Hbd1].
    unfold f32_pos_inf_bits, f32_neg_inf_bits, f32_sign_bit in *; lia. }
  assert (Hnn2 : flt_is_nan 24 128 (flt32_of_bits b2) = false).
  { destruct (flt_is_nan 24 128 (flt32_of_bits b2)) eqn:E; [| reflexivity].
    apply flt32_of_bits_is_nan_iff in E; [| exact Hbd2].
    unfold f32_pos_inf_bits, f32_neg_inf_bits, f32_sign_bit in *; lia. }
  pose proof (flt32_bits_rank (flt32_of_bits b1) Hnn1) as [Hp1 Hn1].
  pose proof (flt32_bits_rank (flt32_of_bits b2) Hnn2) as [Hp2 Hn2].
  rewrite flt32_to_of_bits_non_nan in Hp1, Hn1 by assumption.
  rewrite flt32_to_of_bits_non_nan in Hp2, Hn2 by assumption.
  assert (Hs1 : flt_sign 24 128 (flt32_of_bits b1) = false).
  { destruct (flt_sign 24 128 (flt32_of_bits b1)); [specialize (Hn1 eq_refl); unfold f32_sign_bit, f32_pos_inf_bits in *; lia | reflexivity]. }
  assert (Hs2 : flt_sign 24 128 (flt32_of_bits b2) = false).
  { destruct (flt_sign 24 128 (flt32_of_bits b2)); [specialize (Hn2 eq_refl); unfold f32_sign_bit, f32_pos_inf_bits in *; lia | reflexivity]. }
  destruct (Hp1 Hs1) as [Hr1 _]. destruct (Hp2 Hs2) as [Hr2 _].
  apply flt_le_rank_iff; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | repeat split; try assumption; lia].
Qed.

Theorem flt32_of_bits_neg_antimono : forall b1 b2,
  f32_sign_bit <= b1 <= b2 -> b2 <= f32_neg_inf_bits ->
  flt_le (flt32_of_bits b2) (flt32_of_bits b1).
Proof.
  intros b1 b2 H12 Hhi.
  assert (Hbd1 : 0 <= b1 < f32_mod_bits) by (unfold f32_sign_bit, f32_pos_inf_bits, f32_neg_inf_bits, f32_mod_bits in *; lia).
  assert (Hbd2 : 0 <= b2 < f32_mod_bits) by (unfold f32_sign_bit, f32_pos_inf_bits, f32_neg_inf_bits, f32_mod_bits in *; lia).
  assert (Hnn1 : flt_is_nan 24 128 (flt32_of_bits b1) = false).
  { destruct (flt_is_nan 24 128 (flt32_of_bits b1)) eqn:E; [| reflexivity].
    apply flt32_of_bits_is_nan_iff in E; [| exact Hbd1].
    unfold f32_pos_inf_bits, f32_neg_inf_bits, f32_sign_bit in *; lia. }
  assert (Hnn2 : flt_is_nan 24 128 (flt32_of_bits b2) = false).
  { destruct (flt_is_nan 24 128 (flt32_of_bits b2)) eqn:E; [| reflexivity].
    apply flt32_of_bits_is_nan_iff in E; [| exact Hbd2].
    unfold f32_pos_inf_bits, f32_neg_inf_bits, f32_sign_bit in *; lia. }
  pose proof (flt32_bits_rank (flt32_of_bits b1) Hnn1) as [Hp1 Hn1].
  pose proof (flt32_bits_rank (flt32_of_bits b2) Hnn2) as [Hp2 Hn2].
  rewrite flt32_to_of_bits_non_nan in Hp1, Hn1 by assumption.
  rewrite flt32_to_of_bits_non_nan in Hp2, Hn2 by assumption.
  assert (Hs1 : flt_sign 24 128 (flt32_of_bits b1) = true).
  { destruct (flt_sign 24 128 (flt32_of_bits b1)); [reflexivity | specialize (Hp1 eq_refl); unfold f32_sign_bit, f32_pos_inf_bits in *; lia]. }
  assert (Hs2 : flt_sign 24 128 (flt32_of_bits b2) = true).
  { destruct (flt_sign 24 128 (flt32_of_bits b2)); [reflexivity | specialize (Hp2 eq_refl); unfold f32_sign_bit, f32_pos_inf_bits in *; lia]. }
  destruct (Hn1 Hs1) as [Hr1 _]. destruct (Hn2 Hs2) as [Hr2 _].
  apply flt_le_rank_iff; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | repeat split; try assumption; lia].
Qed.

Theorem flt64_of_bits_pos_mono : forall b1 b2,
  0 <= b1 <= b2 -> b2 <= f64_pos_inf_bits ->
  flt_le (flt64_of_bits b1) (flt64_of_bits b2).
Proof.
  intros b1 b2 H12 Hhi.
  assert (Hbd1 : 0 <= b1 < f64_mod_bits) by (unfold f64_pos_inf_bits, f64_mod_bits in *; lia).
  assert (Hbd2 : 0 <= b2 < f64_mod_bits) by (unfold f64_pos_inf_bits, f64_mod_bits in *; lia).
  assert (Hnn1 : flt_is_nan 53 1024 (flt64_of_bits b1) = false).
  { destruct (flt_is_nan 53 1024 (flt64_of_bits b1)) eqn:E; [| reflexivity].
    apply flt64_of_bits_is_nan_iff in E; [| exact Hbd1].
    unfold f64_pos_inf_bits, f64_neg_inf_bits, f64_sign_bit in *; lia. }
  assert (Hnn2 : flt_is_nan 53 1024 (flt64_of_bits b2) = false).
  { destruct (flt_is_nan 53 1024 (flt64_of_bits b2)) eqn:E; [| reflexivity].
    apply flt64_of_bits_is_nan_iff in E; [| exact Hbd2].
    unfold f64_pos_inf_bits, f64_neg_inf_bits, f64_sign_bit in *; lia. }
  pose proof (flt64_bits_rank (flt64_of_bits b1) Hnn1) as [Hp1 Hn1].
  pose proof (flt64_bits_rank (flt64_of_bits b2) Hnn2) as [Hp2 Hn2].
  rewrite flt64_to_of_bits_non_nan in Hp1, Hn1 by assumption.
  rewrite flt64_to_of_bits_non_nan in Hp2, Hn2 by assumption.
  assert (Hs1 : flt_sign 53 1024 (flt64_of_bits b1) = false).
  { destruct (flt_sign 53 1024 (flt64_of_bits b1)); [specialize (Hn1 eq_refl); unfold f64_sign_bit, f64_pos_inf_bits in *; lia | reflexivity]. }
  assert (Hs2 : flt_sign 53 1024 (flt64_of_bits b2) = false).
  { destruct (flt_sign 53 1024 (flt64_of_bits b2)); [specialize (Hn2 eq_refl); unfold f64_sign_bit, f64_pos_inf_bits in *; lia | reflexivity]. }
  destruct (Hp1 Hs1) as [Hr1 _]. destruct (Hp2 Hs2) as [Hr2 _].
  apply flt_le_rank_iff; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | repeat split; try assumption; lia].
Qed.

Theorem flt64_of_bits_neg_antimono : forall b1 b2,
  f64_sign_bit <= b1 <= b2 -> b2 <= f64_neg_inf_bits ->
  flt_le (flt64_of_bits b2) (flt64_of_bits b1).
Proof.
  intros b1 b2 H12 Hhi.
  assert (Hbd1 : 0 <= b1 < f64_mod_bits) by (unfold f64_sign_bit, f64_pos_inf_bits, f64_neg_inf_bits, f64_mod_bits in *; lia).
  assert (Hbd2 : 0 <= b2 < f64_mod_bits) by (unfold f64_sign_bit, f64_pos_inf_bits, f64_neg_inf_bits, f64_mod_bits in *; lia).
  assert (Hnn1 : flt_is_nan 53 1024 (flt64_of_bits b1) = false).
  { destruct (flt_is_nan 53 1024 (flt64_of_bits b1)) eqn:E; [| reflexivity].
    apply flt64_of_bits_is_nan_iff in E; [| exact Hbd1].
    unfold f64_pos_inf_bits, f64_neg_inf_bits, f64_sign_bit in *; lia. }
  assert (Hnn2 : flt_is_nan 53 1024 (flt64_of_bits b2) = false).
  { destruct (flt_is_nan 53 1024 (flt64_of_bits b2)) eqn:E; [| reflexivity].
    apply flt64_of_bits_is_nan_iff in E; [| exact Hbd2].
    unfold f64_pos_inf_bits, f64_neg_inf_bits, f64_sign_bit in *; lia. }
  pose proof (flt64_bits_rank (flt64_of_bits b1) Hnn1) as [Hp1 Hn1].
  pose proof (flt64_bits_rank (flt64_of_bits b2) Hnn2) as [Hp2 Hn2].
  rewrite flt64_to_of_bits_non_nan in Hp1, Hn1 by assumption.
  rewrite flt64_to_of_bits_non_nan in Hp2, Hn2 by assumption.
  assert (Hs1 : flt_sign 53 1024 (flt64_of_bits b1) = true).
  { destruct (flt_sign 53 1024 (flt64_of_bits b1)); [reflexivity | specialize (Hp1 eq_refl); unfold f64_sign_bit, f64_pos_inf_bits in *; lia]. }
  assert (Hs2 : flt_sign 53 1024 (flt64_of_bits b2) = true).
  { destruct (flt_sign 53 1024 (flt64_of_bits b2)); [reflexivity | specialize (Hp2 eq_refl); unfold f64_sign_bit, f64_pos_inf_bits in *; lia]. }
  destruct (Hn1 Hs1) as [Hr1 _]. destruct (Hn2 Hs2) as [Hr2 _].
  apply flt_le_rank_iff; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | repeat split; try assumption; lia].
Qed.

(** Concrete edge-case sanity lemmas for -0.0 and +0.0. *)

Theorem flt32_neg_zero_bits : flt32_to_bits (flt_neg_zero 24 128) = f32_sign_bit.
Proof. vm_compute. reflexivity. Qed.

Theorem flt32_pos_zero_bits : flt32_to_bits (flt_pos_zero 24 128) = 0.
Proof. vm_compute. reflexivity. Qed.

Theorem flt64_neg_zero_bits : flt64_to_bits (flt_neg_zero 53 1024) = f64_sign_bit.
Proof. vm_compute. reflexivity. Qed.

Theorem flt64_pos_zero_bits : flt64_to_bits (flt_pos_zero 53 1024) = 0.
Proof. vm_compute. reflexivity. Qed.

(** Helper: join two optional [fval]s. *)

Definition opt_fval_join {prec emax : Z} (o1 o2 : option (FvalSpec.fval prec emax))
  : option (FvalSpec.fval prec emax) :=
  match o1, o2 with
  | None, o => o
  | o, None => o
  | Some v1, Some v2 => Some (FvalLattice.join prec emax v1 v2)
  end.

Lemma opt_fval_join_wf : forall prec emax (o1 o2 : option (FvalSpec.fval prec emax)) v,
  1 < prec -> prec < emax ->
  (forall v1, o1 = Some v1 -> FvalSpec.wf v1) ->
  (forall v2, o2 = Some v2 -> FvalSpec.wf v2) ->
  opt_fval_join o1 o2 = Some v -> FvalSpec.wf v.
Proof.
  intros prec emax [v1|] [v2|] v Hprec Hmax H1 H2 Heq; simpl in Heq; try discriminate;
    inversion Heq; subst.
  - apply FvalLattice.join_wf; [exact Hprec | exact Hmax | apply H1; reflexivity | apply H2; reflexivity].
  - apply H1. reflexivity.
  - apply H2. reflexivity.
Qed.

Lemma opt_fval_join_sound_l : forall prec emax (o1 o2 : option (FvalSpec.fval prec emax)) v1 v x,
  1 < prec -> prec < emax ->
  FvalSpec.wf v1 ->
  (forall v2, o2 = Some v2 -> FvalSpec.wf v2) ->
  o1 = Some v1 -> opt_fval_join o1 o2 = Some v ->
  FvalSpec.gamma v1 x -> FvalSpec.gamma v x.
Proof.
  intros prec emax o1 [v2|] v1 v x Hprec Hmax Hw1 Hw2 -> Heq Hx; simpl in Heq;
    inversion Heq; subst; [| exact Hx].
  apply FvalLattice.join_sound; [exact Hprec | exact Hmax | exact Hw1 | apply Hw2; reflexivity | left; exact Hx].
Qed.

Lemma opt_fval_join_sound_r : forall prec emax (o1 o2 : option (FvalSpec.fval prec emax)) v2 v x,
  1 < prec -> prec < emax ->
  (forall v1, o1 = Some v1 -> FvalSpec.wf v1) ->
  FvalSpec.wf v2 ->
  o2 = Some v2 -> opt_fval_join o1 o2 = Some v ->
  FvalSpec.gamma v2 x -> FvalSpec.gamma v x.
Proof.
  intros prec emax [v1|] o2 v2 v x Hprec Hmax Hw1 Hw2 -> Heq Hx; simpl in Heq;
    inversion Heq; subst; [| exact Hx].
  apply FvalLattice.join_sound; [exact Hprec | exact Hmax | apply Hw1; reflexivity | exact Hw2 | right; exact Hx].
Qed.

(** Reinterpret an integer range [[lo_u, hi_u]] subset of [[0, 2^w - 1]] as float. *)

Definition reinterpret_range_f32 (lo_u hi_u : Z) : option (FvalSpec.fval 24 128) :=
  let r_pos :=
    let a := Z.max lo_u 0 in
    let b := Z.min hi_u f32_pos_inf_bits in
    if Z.leb a b then Some (FItv (flt32_of_bits a) (flt32_of_bits b) false) else None in
  let r_pnan :=
    if Z.leb (Z.max lo_u (f32_pos_inf_bits + 1)) (Z.min hi_u (f32_sign_bit - 1))
    then Some FNaN else None in
  let r_neg :=
    let a := Z.max lo_u f32_sign_bit in
    let b := Z.min hi_u f32_neg_inf_bits in
    if Z.leb a b then Some (FItv (flt32_of_bits b) (flt32_of_bits a) false) else None in
  let r_nnan :=
    if Z.leb (Z.max lo_u (f32_neg_inf_bits + 1)) (Z.min hi_u (f32_mod_bits - 1))
    then Some FNaN else None in
  opt_fval_join (opt_fval_join r_pos r_pnan) (opt_fval_join r_neg r_nnan).

Definition reinterpret_range_f64 (lo_u hi_u : Z) : option (FvalSpec.fval 53 1024) :=
  let r_pos :=
    let a := Z.max lo_u 0 in
    let b := Z.min hi_u f64_pos_inf_bits in
    if Z.leb a b then Some (FItv (flt64_of_bits a) (flt64_of_bits b) false) else None in
  let r_pnan :=
    if Z.leb (Z.max lo_u (f64_pos_inf_bits + 1)) (Z.min hi_u (f64_sign_bit - 1))
    then Some FNaN else None in
  let r_neg :=
    let a := Z.max lo_u f64_sign_bit in
    let b := Z.min hi_u f64_neg_inf_bits in
    if Z.leb a b then Some (FItv (flt64_of_bits b) (flt64_of_bits a) false) else None in
  let r_nnan :=
    if Z.leb (Z.max lo_u (f64_neg_inf_bits + 1)) (Z.min hi_u (f64_mod_bits - 1))
    then Some FNaN else None in
  opt_fval_join (opt_fval_join r_pos r_pnan) (opt_fval_join r_neg r_nnan).

Lemma reinterpret_range_f32_wf : forall lo_u hi_u fv,
  reinterpret_range_f32 lo_u hi_u = Some fv -> FvalSpec.wf fv.
Proof.
  intros lo_u hi_u fv Heq. unfold reinterpret_range_f32 in Heq.
  eapply opt_fval_join_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | | | exact Heq];
    (intros v Hv; eapply opt_fval_join_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | | | exact Hv]);
    intros w Hw.
  - destruct (Z.leb_spec (Z.max lo_u 0) (Z.min hi_u f32_pos_inf_bits)); [| discriminate].
    inversion Hw; subst. apply flt32_of_bits_pos_mono; lia.
  - clear Heq Hv. destruct (Z.leb _ _); [inversion Hw; subst; exact I | discriminate].
  - destruct (Z.leb_spec (Z.max lo_u f32_sign_bit) (Z.min hi_u f32_neg_inf_bits)); [| discriminate].
    inversion Hw; subst. apply flt32_of_bits_neg_antimono; lia.
  - clear Heq Hv. destruct (Z.leb _ _); [inversion Hw; subst; exact I | discriminate].
Qed.

Lemma reinterpret_range_f32_sound : forall lo_u hi_u b,
  0 <= lo_u -> hi_u < f32_mod_bits -> lo_u <= b <= hi_u ->
  exists fv, reinterpret_range_f32 lo_u hi_u = Some fv /\ FvalSpec.gamma fv (flt32_of_bits b).
Proof.
  intros lo_u hi_u b Hlo Hhi Hb.
  unfold reinterpret_range_f32.
  set (r_pos := if Z.max lo_u 0 <=? Z.min hi_u f32_pos_inf_bits
                then Some (FItv (flt32_of_bits (Z.max lo_u 0)) (flt32_of_bits (Z.min hi_u f32_pos_inf_bits)) false)
                else None).
  set (r_pnan := if Z.max lo_u (f32_pos_inf_bits + 1) <=? Z.min hi_u (f32_sign_bit - 1) then Some FNaN else None).
  set (r_neg := if Z.max lo_u f32_sign_bit <=? Z.min hi_u f32_neg_inf_bits
                then Some (FItv (flt32_of_bits (Z.min hi_u f32_neg_inf_bits)) (flt32_of_bits (Z.max lo_u f32_sign_bit)) false)
                else None).
  set (r_nnan := if Z.max lo_u (f32_neg_inf_bits + 1) <=? Z.min hi_u (f32_mod_bits - 1) then Some FNaN else None).
  assert (Hw_pos : forall v, r_pos = Some v -> FvalSpec.wf v).
  { intros v Hv. unfold r_pos in Hv. destruct (Z.leb_spec (Z.max lo_u 0) (Z.min hi_u f32_pos_inf_bits)); [| discriminate].
    inversion Hv; subst. apply flt32_of_bits_pos_mono; lia. }
  assert (Hw_pnan : forall v, r_pnan = Some v -> FvalSpec.wf v).
  { intros v Hv. unfold r_pnan in Hv. clear - Hv. destruct (Z.leb _ _); [inversion Hv; subst; exact I | discriminate]. }
  assert (Hw_neg : forall v, r_neg = Some v -> FvalSpec.wf v).
  { intros v Hv. unfold r_neg in Hv. destruct (Z.leb_spec (Z.max lo_u f32_sign_bit) (Z.min hi_u f32_neg_inf_bits)); [| discriminate].
    inversion Hv; subst. apply flt32_of_bits_neg_antimono; lia. }
  assert (Hw_nnan : forall v, r_nnan = Some v -> FvalSpec.wf v).
  { intros v Hv. unfold r_nnan in Hv. clear - Hv. destruct (Z.leb _ _); [inversion Hv; subst; exact I | discriminate]. }
  assert (Hw_l : forall v, opt_fval_join r_pos r_pnan = Some v -> FvalSpec.wf v).
  { intros v Hv. eapply opt_fval_join_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hw_pos | exact Hw_pnan | exact Hv]. }
  assert (Hw_r : forall v, opt_fval_join r_neg r_nnan = Some v -> FvalSpec.wf v).
  { intros v Hv. eapply opt_fval_join_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hw_neg | exact Hw_nnan | exact Hv]. }
  destruct (Z_le_gt_dec b f32_pos_inf_bits) as [Hb_pos | Hb_gt1].
  - assert (Hr : r_pos = Some (FItv (flt32_of_bits (Z.max lo_u 0)) (flt32_of_bits (Z.min hi_u f32_pos_inf_bits)) false)).
    { unfold r_pos. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
    destruct (opt_fval_join r_pos r_pnan) as [vl|] eqn:Hl; [| rewrite Hr in Hl; destruct r_pnan; discriminate].
    destruct (opt_fval_join (Some vl) (opt_fval_join r_neg r_nnan)) as [v|] eqn:Hv;
      [| destruct (opt_fval_join r_neg r_nnan); discriminate].
    exists v. split; [reflexivity |].
    eapply opt_fval_join_sound_l; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | apply Hw_l; reflexivity | exact Hw_r | reflexivity | exact Hv |].
    eapply opt_fval_join_sound_l; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | apply Hw_pos; exact Hr | exact Hw_pnan | exact Hr | exact Hl |].
    unfold FvalSpec.gamma.
    assert (Hnn : flt_is_nan 24 128 (flt32_of_bits b) = false).
    { destruct (flt_is_nan 24 128 (flt32_of_bits b)) eqn:E; [| reflexivity].
      apply flt32_of_bits_is_nan_iff in E; [unfold f32_pos_inf_bits, f32_neg_inf_bits, f32_sign_bit in *; lia | lia]. }
    rewrite Hnn. split; apply flt32_of_bits_pos_mono; lia.
  - destruct (Z_lt_ge_dec b f32_sign_bit) as [Hb_pnan | Hb_ge2].
    + assert (Hr : r_pnan = Some FNaN).
      { unfold r_pnan. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
      destruct (opt_fval_join r_pos r_pnan) as [vl|] eqn:Hl; [| rewrite Hr in Hl; destruct r_pos; discriminate].
      destruct (opt_fval_join (Some vl) (opt_fval_join r_neg r_nnan)) as [v|] eqn:Hv;
        [| destruct (opt_fval_join r_neg r_nnan); discriminate].
      exists v. split; [reflexivity |].
      eapply opt_fval_join_sound_l; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | apply Hw_l; reflexivity | exact Hw_r | reflexivity | exact Hv |].
      eapply opt_fval_join_sound_r; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hw_pos | apply (FvalSpec.nan_wf 24 128) | exact Hr | exact Hl |].
      apply flt32_of_bits_is_nan_iff; [lia | left; lia].
    + destruct (Z_le_gt_dec b f32_neg_inf_bits) as [Hb_neg | Hb_nnan].
      * assert (Hr : r_neg = Some (FItv (flt32_of_bits (Z.min hi_u f32_neg_inf_bits)) (flt32_of_bits (Z.max lo_u f32_sign_bit)) false)).
        { unfold r_neg. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
        destruct (opt_fval_join r_neg r_nnan) as [vr|] eqn:Hrv; [| rewrite Hr in Hrv; destruct r_nnan; discriminate].
        destruct (opt_fval_join (opt_fval_join r_pos r_pnan) (Some vr)) as [v|] eqn:Hv;
          [| destruct (opt_fval_join r_pos r_pnan); discriminate].
        exists v. split; [reflexivity |].
        eapply opt_fval_join_sound_r; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hw_l | apply Hw_r; reflexivity | reflexivity | exact Hv |].
        eapply opt_fval_join_sound_l; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | apply Hw_neg; exact Hr | exact Hw_nnan | exact Hr | exact Hrv |].
        unfold FvalSpec.gamma.
        assert (Hnn : flt_is_nan 24 128 (flt32_of_bits b) = false).
        { destruct (flt_is_nan 24 128 (flt32_of_bits b)) eqn:E; [| reflexivity].
          apply flt32_of_bits_is_nan_iff in E; [unfold f32_pos_inf_bits, f32_neg_inf_bits, f32_sign_bit in *; lia | lia]. }
        rewrite Hnn. split; apply flt32_of_bits_neg_antimono; lia.
      * assert (Hr : r_nnan = Some FNaN).
        { unfold r_nnan. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
        destruct (opt_fval_join r_neg r_nnan) as [vr|] eqn:Hrv; [| rewrite Hr in Hrv; destruct r_neg; discriminate].
        destruct (opt_fval_join (opt_fval_join r_pos r_pnan) (Some vr)) as [v|] eqn:Hv;
          [| destruct (opt_fval_join r_pos r_pnan); discriminate].
        exists v. split; [reflexivity |].
        eapply opt_fval_join_sound_r; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hw_l | apply Hw_r; reflexivity | reflexivity | exact Hv |].
        eapply opt_fval_join_sound_r; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hw_neg | apply (FvalSpec.nan_wf 24 128) | exact Hr | exact Hrv |].
        apply flt32_of_bits_is_nan_iff; [lia | right; lia].
Qed.

Lemma reinterpret_range_f64_wf : forall lo_u hi_u fv,
  reinterpret_range_f64 lo_u hi_u = Some fv -> FvalSpec.wf fv.
Proof.
  intros lo_u hi_u fv Heq. unfold reinterpret_range_f64 in Heq.
  eapply opt_fval_join_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | | | exact Heq];
    (intros v Hv; eapply opt_fval_join_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | | | exact Hv]);
    intros w Hw.
  - destruct (Z.leb_spec (Z.max lo_u 0) (Z.min hi_u f64_pos_inf_bits)); [| discriminate].
    inversion Hw; subst. apply flt64_of_bits_pos_mono; lia.
  - clear Heq Hv. destruct (Z.leb _ _); [inversion Hw; subst; exact I | discriminate].
  - destruct (Z.leb_spec (Z.max lo_u f64_sign_bit) (Z.min hi_u f64_neg_inf_bits)); [| discriminate].
    inversion Hw; subst. apply flt64_of_bits_neg_antimono; lia.
  - clear Heq Hv. destruct (Z.leb _ _); [inversion Hw; subst; exact I | discriminate].
Qed.

Lemma reinterpret_range_f64_sound : forall lo_u hi_u b,
  0 <= lo_u -> hi_u < f64_mod_bits -> lo_u <= b <= hi_u ->
  exists fv, reinterpret_range_f64 lo_u hi_u = Some fv /\ FvalSpec.gamma fv (flt64_of_bits b).
Proof.
  intros lo_u hi_u b Hlo Hhi Hb.
  unfold reinterpret_range_f64.
  set (r_pos := if Z.max lo_u 0 <=? Z.min hi_u f64_pos_inf_bits
                then Some (FItv (flt64_of_bits (Z.max lo_u 0)) (flt64_of_bits (Z.min hi_u f64_pos_inf_bits)) false)
                else None).
  set (r_pnan := if Z.max lo_u (f64_pos_inf_bits + 1) <=? Z.min hi_u (f64_sign_bit - 1) then Some FNaN else None).
  set (r_neg := if Z.max lo_u f64_sign_bit <=? Z.min hi_u f64_neg_inf_bits
                then Some (FItv (flt64_of_bits (Z.min hi_u f64_neg_inf_bits)) (flt64_of_bits (Z.max lo_u f64_sign_bit)) false)
                else None).
  set (r_nnan := if Z.max lo_u (f64_neg_inf_bits + 1) <=? Z.min hi_u (f64_mod_bits - 1) then Some FNaN else None).
  assert (Hw_pos : forall v, r_pos = Some v -> FvalSpec.wf v).
  { intros v Hv. unfold r_pos in Hv. destruct (Z.leb_spec (Z.max lo_u 0) (Z.min hi_u f64_pos_inf_bits)); [| discriminate].
    inversion Hv; subst. apply flt64_of_bits_pos_mono; lia. }
  assert (Hw_pnan : forall v, r_pnan = Some v -> FvalSpec.wf v).
  { intros v Hv. unfold r_pnan in Hv. clear - Hv. destruct (Z.leb _ _); [inversion Hv; subst; exact I | discriminate]. }
  assert (Hw_neg : forall v, r_neg = Some v -> FvalSpec.wf v).
  { intros v Hv. unfold r_neg in Hv. destruct (Z.leb_spec (Z.max lo_u f64_sign_bit) (Z.min hi_u f64_neg_inf_bits)); [| discriminate].
    inversion Hv; subst. apply flt64_of_bits_neg_antimono; lia. }
  assert (Hw_nnan : forall v, r_nnan = Some v -> FvalSpec.wf v).
  { intros v Hv. unfold r_nnan in Hv. clear - Hv. destruct (Z.leb _ _); [inversion Hv; subst; exact I | discriminate]. }
  assert (Hw_l : forall v, opt_fval_join r_pos r_pnan = Some v -> FvalSpec.wf v).
  { intros v Hv. eapply opt_fval_join_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hw_pos | exact Hw_pnan | exact Hv]. }
  assert (Hw_r : forall v, opt_fval_join r_neg r_nnan = Some v -> FvalSpec.wf v).
  { intros v Hv. eapply opt_fval_join_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hw_neg | exact Hw_nnan | exact Hv]. }
  destruct (Z_le_gt_dec b f64_pos_inf_bits) as [Hb_pos | Hb_gt1].
  - assert (Hr : r_pos = Some (FItv (flt64_of_bits (Z.max lo_u 0)) (flt64_of_bits (Z.min hi_u f64_pos_inf_bits)) false)).
    { unfold r_pos. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
    destruct (opt_fval_join r_pos r_pnan) as [vl|] eqn:Hl; [| rewrite Hr in Hl; destruct r_pnan; discriminate].
    destruct (opt_fval_join (Some vl) (opt_fval_join r_neg r_nnan)) as [v|] eqn:Hv;
      [| destruct (opt_fval_join r_neg r_nnan); discriminate].
    exists v. split; [reflexivity |].
    eapply opt_fval_join_sound_l; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | apply Hw_l; reflexivity | exact Hw_r | reflexivity | exact Hv |].
    eapply opt_fval_join_sound_l; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | apply Hw_pos; exact Hr | exact Hw_pnan | exact Hr | exact Hl |].
    unfold FvalSpec.gamma.
    assert (Hnn : flt_is_nan 53 1024 (flt64_of_bits b) = false).
    { destruct (flt_is_nan 53 1024 (flt64_of_bits b)) eqn:E; [| reflexivity].
      apply flt64_of_bits_is_nan_iff in E; [unfold f64_pos_inf_bits, f64_neg_inf_bits, f64_sign_bit in *; lia | lia]. }
    rewrite Hnn. split; apply flt64_of_bits_pos_mono; lia.
  - destruct (Z_lt_ge_dec b f64_sign_bit) as [Hb_pnan | Hb_ge2].
    + assert (Hr : r_pnan = Some FNaN).
      { unfold r_pnan. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
      destruct (opt_fval_join r_pos r_pnan) as [vl|] eqn:Hl; [| rewrite Hr in Hl; destruct r_pos; discriminate].
      destruct (opt_fval_join (Some vl) (opt_fval_join r_neg r_nnan)) as [v|] eqn:Hv;
        [| destruct (opt_fval_join r_neg r_nnan); discriminate].
      exists v. split; [reflexivity |].
      eapply opt_fval_join_sound_l; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | apply Hw_l; reflexivity | exact Hw_r | reflexivity | exact Hv |].
      eapply opt_fval_join_sound_r; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hw_pos | apply (FvalSpec.nan_wf 53 1024) | exact Hr | exact Hl |].
      apply flt64_of_bits_is_nan_iff; [lia | left; lia].
    + destruct (Z_le_gt_dec b f64_neg_inf_bits) as [Hb_neg | Hb_nnan].
      * assert (Hr : r_neg = Some (FItv (flt64_of_bits (Z.min hi_u f64_neg_inf_bits)) (flt64_of_bits (Z.max lo_u f64_sign_bit)) false)).
        { unfold r_neg. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
        destruct (opt_fval_join r_neg r_nnan) as [vr|] eqn:Hrv; [| rewrite Hr in Hrv; destruct r_nnan; discriminate].
        destruct (opt_fval_join (opt_fval_join r_pos r_pnan) (Some vr)) as [v|] eqn:Hv;
          [| destruct (opt_fval_join r_pos r_pnan); discriminate].
        exists v. split; [reflexivity |].
        eapply opt_fval_join_sound_r; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hw_l | apply Hw_r; reflexivity | reflexivity | exact Hv |].
        eapply opt_fval_join_sound_l; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | apply Hw_neg; exact Hr | exact Hw_nnan | exact Hr | exact Hrv |].
        unfold FvalSpec.gamma.
        assert (Hnn : flt_is_nan 53 1024 (flt64_of_bits b) = false).
        { destruct (flt_is_nan 53 1024 (flt64_of_bits b)) eqn:E; [| reflexivity].
          apply flt64_of_bits_is_nan_iff in E; [unfold f64_pos_inf_bits, f64_neg_inf_bits, f64_sign_bit in *; lia | lia]. }
        rewrite Hnn. split; apply flt64_of_bits_neg_antimono; lia.
      * assert (Hr : r_nnan = Some FNaN).
        { unfold r_nnan. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
        destruct (opt_fval_join r_neg r_nnan) as [vr|] eqn:Hrv; [| rewrite Hr in Hrv; destruct r_neg; discriminate].
        destruct (opt_fval_join (opt_fval_join r_pos r_pnan) (Some vr)) as [v|] eqn:Hv;
          [| destruct (opt_fval_join r_pos r_pnan); discriminate].
        exists v. split; [reflexivity |].
        eapply opt_fval_join_sound_r; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hw_l | apply Hw_r; reflexivity | reflexivity | exact Hv |].
        eapply opt_fval_join_sound_r; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hw_neg | apply (FvalSpec.nan_wf 53 1024) | exact Hr | exact Hrv |].
        apply flt64_of_bits_is_nan_iff; [lia | right; lia].
Qed.

(** [iv_reinterpret_as_float] *)

Fixpoint join_fval_list {prec emax : Z} (f : Z -> flt prec emax) (l : list Z)
  : option (FvalSpec.fval prec emax) :=
  match l with
  | [] => None
  | x :: xs => opt_fval_join (Some (FvalSpec.singleton prec emax (f x))) (join_fval_list f xs)
  end.

Lemma join_fval_list_wf : forall prec emax (f : Z -> flt prec emax) (l : list Z) (v : FvalSpec.fval prec emax),
  1 < prec -> prec < emax ->
  join_fval_list f l = Some v -> FvalSpec.wf v.
Proof.
  intros prec emax f l. induction l as [| x xs IH]; intros v Hprec Hmax Heq; cbn [join_fval_list] in Heq; [discriminate |].
  eapply opt_fval_join_wf; [exact Hprec | exact Hmax | | intros v2 Hv2; apply (IH v2 Hprec Hmax Hv2) | exact Heq].
  intros v1 Hv1. inversion Hv1; subst. apply FvalSpec.singleton_wf; assumption.
Qed.

Lemma join_fval_list_sound : forall prec emax (f : Z -> flt prec emax) (l : list Z) z,
  1 < prec -> prec < emax ->
  In z l ->
  exists v, join_fval_list f l = Some v /\ FvalSpec.gamma v (f z).
Proof.
  intros prec emax f l z Hprec Hmax. induction l as [| x xs IH]; intro Hin; [contradiction |].
  cbn [In join_fval_list] in *.
  assert (Hw1 : FvalSpec.wf (FvalSpec.singleton prec emax (f x))) by (apply FvalSpec.singleton_wf; assumption).
  destruct Hin as [<- | Hin'].
  - destruct (opt_fval_join (Some (FvalSpec.singleton prec emax (f x))) (join_fval_list f xs)) as [v|] eqn:Hv;
      [| destruct (join_fval_list f xs); discriminate].
    exists v. split; [reflexivity |].
    eapply opt_fval_join_sound_l; [exact Hprec | exact Hmax | exact Hw1 | intros v2 Hv2; eapply join_fval_list_wf; eassumption | reflexivity | exact Hv |].
    apply FvalSpec.singleton_sound; [exact Hprec | exact Hmax | reflexivity].
  - destruct (IH Hin') as [v2 [Hv2 Hg2]].
    destruct (opt_fval_join (Some (FvalSpec.singleton prec emax (f x))) (join_fval_list f xs)) as [v|] eqn:Hv;
      [| rewrite Hv2 in Hv; discriminate].
    exists v. split; [reflexivity |].
    eapply opt_fval_join_sound_r; [exact Hprec | exact Hmax | | eapply join_fval_list_wf; eassumption | exact Hv2 | exact Hv | exact Hg2].
    intros v1 Heq1; inversion Heq1; subst; exact Hw1.
Qed.

Definition reinterpret_itv_f32 (u : IvalSpec.itv) : FvalSpec.fval 24 128 :=
  let tu := IvalArith.cast 32 false u in
  match tu.(IvalSpec.min), tu.(IvalSpec.max) with
  | Some lo, Some hi =>
      match reinterpret_range_f32 lo hi with
      | Some fv => fv
      | None => FvalSpec.top 24 128
      end
  | _, _ => FvalSpec.top 24 128
  end.

Definition reinterpret_itv_f64 (u : IvalSpec.itv) : FvalSpec.fval 53 1024 :=
  let tu := IvalArith.cast 64 false u in
  match tu.(IvalSpec.min), tu.(IvalSpec.max) with
  | Some lo, Some hi =>
      match reinterpret_range_f64 lo hi with
      | Some fv => fv
      | None => FvalSpec.top 53 1024
      end
  | _, _ => FvalSpec.top 53 1024
  end.

Definition iv_reinterpret_as_float (fk : fkind_ext) (iv : ival) : ival :=
  match iv with
  | ISet [] => iv_bottom
  | IFloat32 _ | IFloat64 _ => iv
  | ISet s =>
      if iv_is_zero (ISet s) then ISet s
      else
        match fk with
        | FKSingle =>
            match join_fval_list (fun z => flt32_of_bits (IvalSpec.z_cast 32 false z)) s with
            | Some fv => IFloat32 fv
            | None => iv_bottom
            end
        | FKDouble =>
            match join_fval_list (fun z => flt64_of_bits (IvalSpec.z_cast 64 false z)) s with
            | Some fv => IFloat64 fv
            | None => iv_bottom
            end
        | FKLongDouble | FKReal => IFloat64 (FvalSpec.top 53 1024)
        end
  | ITop t =>
      if iv_is_zero (ITop t) then ITop t
      else
        match fk with
        | FKSingle =>
            let ts := IvalArith.cast 32 true t in
            let f_neg :=
              match IvalLattice.narrow ts (IvalSpec.inject_range None (Some (-1))) with
              | IvalSpec.Bottom => None
              | IvalSpec.Value u => Some (reinterpret_itv_f32 u)
              end in
            let f_pos :=
              match IvalLattice.narrow ts (IvalSpec.inject_range (Some 0) None) with
              | IvalSpec.Bottom => None
              | IvalSpec.Value u => Some (reinterpret_itv_f32 u)
              end in
            match opt_fval_join f_neg f_pos with
            | Some fv => IFloat32 fv
            | None => iv_bottom
            end
        | FKDouble =>
            let ts := IvalArith.cast 64 true t in
            let f_neg :=
              match IvalLattice.narrow ts (IvalSpec.inject_range None (Some (-1))) with
              | IvalSpec.Bottom => None
              | IvalSpec.Value u => Some (reinterpret_itv_f64 u)
              end in
            let f_pos :=
              match IvalLattice.narrow ts (IvalSpec.inject_range (Some 0) None) with
              | IvalSpec.Bottom => None
              | IvalSpec.Value u => Some (reinterpret_itv_f64 u)
              end in
            match opt_fval_join f_neg f_pos with
            | Some fv => IFloat64 fv
            | None => iv_bottom
            end
        | FKLongDouble | FKReal => IFloat64 (FvalSpec.top 53 1024)
        end
  end.

Lemma reinterpret_itv_f32_wf : forall u,
  FvalSpec.wf (reinterpret_itv_f32 u).
Proof.
  intro u. unfold reinterpret_itv_f32.
  destruct (IvalSpec.min (IvalArith.cast 32 false u)) as [lo|],
           (IvalSpec.max (IvalArith.cast 32 false u)) as [hi|];
    try (apply FvalSpec.top_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax]).
  destruct (reinterpret_range_f32 lo hi) as [fv|] eqn:Hr;
    [eapply reinterpret_range_f32_wf; exact Hr
    | apply FvalSpec.top_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax]].
Qed.

Lemma reinterpret_itv_f64_wf : forall u,
  FvalSpec.wf (reinterpret_itv_f64 u).
Proof.
  intro u. unfold reinterpret_itv_f64.
  destruct (IvalSpec.min (IvalArith.cast 64 false u)) as [lo|],
           (IvalSpec.max (IvalArith.cast 64 false u)) as [hi|];
    try (apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]).
  destruct (reinterpret_range_f64 lo hi) as [fv|] eqn:Hr;
    [eapply reinterpret_range_f64_wf; exact Hr
    | apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]].
Qed.

Theorem iv_reinterpret_as_float_wf : forall sc fk iv,
  0 <= sc -> wf_ival sc iv -> wf_ival sc (iv_reinterpret_as_float fk iv).
Proof.
  intros sc fk iv Hsc Hwf.
  destruct iv as [[| x xs] | fv | fv | t]; cbn [iv_reinterpret_as_float];
    try (apply iv_bottom_wf; exact Hsc); try exact Hwf.
  - destruct (iv_is_zero (ISet (x :: xs))); [exact Hwf |].
    destruct fk.
    + destruct (@join_fval_list 24 128 _ (x :: xs)) as [fv|] eqn:Hj;
        [eapply join_fval_list_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hj]
        | apply iv_bottom_wf; exact Hsc].
    + destruct (@join_fval_list 53 1024 _ (x :: xs)) as [fv|] eqn:Hj;
        [eapply join_fval_list_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hj]
        | apply iv_bottom_wf; exact Hsc].
    + apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax].
    + apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax].
  - destruct (iv_is_zero (ITop t)); [exact Hwf |].
    destruct fk.
    + destruct (opt_fval_join _ _) as [fv|] eqn:Hj; [| apply iv_bottom_wf; exact Hsc].
      eapply opt_fval_join_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | | | exact Hj];
        (intros v Hv;
         destruct (IvalLattice.narrow _ _) as [| u] in Hv; try discriminate;
         inversion Hv; subst; apply reinterpret_itv_f32_wf).
    + destruct (opt_fval_join _ _) as [fv|] eqn:Hj; [| apply iv_bottom_wf; exact Hsc].
      eapply opt_fval_join_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | | | exact Hj];
        (intros v Hv;
         destruct (IvalLattice.narrow _ _) as [| u] in Hv; try discriminate;
         inversion Hv; subst; apply reinterpret_itv_f64_wf).
    + apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax].
    + apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax].
Qed.

Lemma cast_unsigned_bounds : forall size t lo hi,
  1 <= size -> IvalSpec.wf t ->
  IvalSpec.min (IvalArith.cast size false t) = Some lo ->
  IvalSpec.max (IvalArith.cast size false t) = Some hi ->
  0 <= lo /\ hi < Z.pow 2 size.
Proof.
  intros size [mn mx tr tm] lo hi Hsz Hwf Hmn Hmx.
  unfold IvalArith.cast in Hmn, Hmx.
  rewrite (proj2 (Z.leb_gt size 0) ltac:(lia)) in Hmn, Hmx.
  assert (Hpow : 0 < Z.pow 2 size) by (apply Z.pow_pos_nonneg; lia).
  set (m := Z.gcd (Z.pow 2 size) tm) in *.
  set (r := tr mod m) in *.
  assert (Hm_pos : 0 < m) by (apply IvalSpec.gcd_pos_l; exact Hpow).
  assert (Hr_bd : 0 <= r < m) by (apply Z.mod_pos_bound; exact Hm_pos).
  destruct mn as [a|], mx as [b|].
  - cbn [IvalSpec.min IvalSpec.max IvalSpec.rem IvalSpec.modu] in Hmn, Hmx.
    cbv zeta iota in Hmn, Hmx.
    destruct (Z.eqb (a / Z.pow 2 size) (b / Z.pow 2 size)) eqn:Heq.
    + apply Z.eqb_eq in Heq.
      destruct (Z.eqb (a / Z.pow 2 size) 0) eqn:H0.
      * apply Z.eqb_eq in H0.
        cbn [IvalSpec.min IvalSpec.max] in Hmn, Hmx. inversion Hmn; subst. inversion Hmx; subst.
        pose proof (Z.div_mod lo (Z.pow 2 size) ltac:(lia)).
        pose proof (Z.mod_pos_bound lo (Z.pow 2 size) Hpow).
        pose proof (Z.div_mod hi (Z.pow 2 size) ltac:(lia)).
        pose proof (Z.mod_pos_bound hi (Z.pow 2 size) Hpow).
        rewrite <- Heq, H0 in *. lia.
      * cbn [IvalSpec.min IvalSpec.max] in Hmn, Hmx. inversion Hmn; subst. inversion Hmx; subst.
        unfold IvalSpec.z_cast.
        pose proof (Z.mod_pos_bound a (Z.pow 2 size) Hpow).
        pose proof (Z.mod_pos_bound b (Z.pow 2 size) Hpow).
        lia.
    + cbn [IvalSpec.min IvalSpec.max] in Hmn, Hmx. inversion Hmn; subst. inversion Hmx; subst.
      pose proof (IvalSpec.round_up_to_r_bounds 0 r m Hm_pos).
      pose proof (IvalSpec.round_down_to_r_bounds (Z.pow 2 size - 1) r m Hm_pos).
      unfold r, m in *. lia.
  - cbn [IvalSpec.min IvalSpec.max IvalSpec.rem IvalSpec.modu] in Hmn, Hmx.
    cbv zeta iota in Hmn, Hmx. cbn [IvalSpec.min IvalSpec.max] in Hmn, Hmx.
    inversion Hmn; subst. inversion Hmx; subst.
    pose proof (IvalSpec.round_up_to_r_bounds 0 r m Hm_pos).
    pose proof (IvalSpec.round_down_to_r_bounds (Z.pow 2 size - 1) r m Hm_pos).
    unfold r, m in *. lia.
  - cbn [IvalSpec.min IvalSpec.max IvalSpec.rem IvalSpec.modu] in Hmn, Hmx.
    cbv zeta iota in Hmn, Hmx. cbn [IvalSpec.min IvalSpec.max] in Hmn, Hmx.
    inversion Hmn; subst. inversion Hmx; subst.
    pose proof (IvalSpec.round_up_to_r_bounds 0 r m Hm_pos).
    pose proof (IvalSpec.round_down_to_r_bounds (Z.pow 2 size - 1) r m Hm_pos).
    unfold r, m in *. lia.
  - cbn [IvalSpec.min IvalSpec.max IvalSpec.rem IvalSpec.modu] in Hmn, Hmx.
    cbv zeta iota in Hmn, Hmx. cbn [IvalSpec.min IvalSpec.max] in Hmn, Hmx.
    inversion Hmn; subst. inversion Hmx; subst.
    pose proof (IvalSpec.round_up_to_r_bounds 0 r m Hm_pos).
    pose proof (IvalSpec.round_down_to_r_bounds (Z.pow 2 size - 1) r m Hm_pos).
    unfold r, m in *. lia.
Qed.

Lemma z_cast_unsigned_signed : forall size z,
  1 <= size ->
  IvalSpec.z_cast size false (IvalSpec.z_cast size true z) = IvalSpec.z_cast size false z.
Proof.
  intros size z Hsz. unfold IvalSpec.z_cast.
  rewrite Zminus_mod_idemp_l. f_equal. lia.
Qed.

Lemma reinterpret_itv_f32_sound : forall u z,
  IvalSpec.wf u -> IvalSpec.gamma u z ->
  FvalSpec.gamma (reinterpret_itv_f32 u) (flt32_of_bits (IvalSpec.z_cast 32 false z)).
Proof.
  intros u z Hwf Hz. unfold reinterpret_itv_f32.
  pose proof (IvalArith.cast_sound 32 false u ltac:(lia) Hwf z Hz) as Hcast.
  set (tu := IvalArith.cast 32 false u) in *.
  destruct (IvalSpec.min tu) as [lo|] eqn:Hmn, (IvalSpec.max tu) as [hi|] eqn:Hmx;
    try (apply FvalSpec.top_sound; [apply f32_prec_gt_1 | apply f32_prec_lt_emax]).
  pose proof (cast_unsigned_bounds 32 u lo hi ltac:(lia) Hwf Hmn Hmx) as [Hlo Hhi].
  destruct Hcast as [Hzlo [Hzhi _]]. unfold IvalSpec.bound_le, IvalSpec.bound_ge in *.
  rewrite Hmn in Hzlo. rewrite Hmx in Hzhi.
  destruct (reinterpret_range_f32_sound lo hi (IvalSpec.z_cast 32 false z) Hlo Hhi (conj Hzlo Hzhi))
    as [fv [Hfv Hgf]].
  rewrite Hfv. exact Hgf.
Qed.

Lemma reinterpret_itv_f64_sound : forall u z,
  IvalSpec.wf u -> IvalSpec.gamma u z ->
  FvalSpec.gamma (reinterpret_itv_f64 u) (flt64_of_bits (IvalSpec.z_cast 64 false z)).
Proof.
  intros u z Hwf Hz. unfold reinterpret_itv_f64.
  pose proof (IvalArith.cast_sound 64 false u ltac:(lia) Hwf z Hz) as Hcast.
  set (tu := IvalArith.cast 64 false u) in *.
  destruct (IvalSpec.min tu) as [lo|] eqn:Hmn, (IvalSpec.max tu) as [hi|] eqn:Hmx;
    try (apply FvalSpec.top_sound; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]).
  pose proof (cast_unsigned_bounds 64 u lo hi ltac:(lia) Hwf Hmn Hmx) as [Hlo Hhi].
  destruct Hcast as [Hzlo [Hzhi _]]. unfold IvalSpec.bound_le, IvalSpec.bound_ge in *.
  rewrite Hmn in Hzlo. rewrite Hmx in Hzhi.
  destruct (reinterpret_range_f64_sound lo hi (IvalSpec.z_cast 64 false z) Hlo Hhi (conj Hzlo Hzhi))
    as [fv [Hfv Hgf]].
  rewrite Hfv. exact Hgf.
Qed.

Theorem iv_reinterpret_as_float32_sound : forall sc iv z,
  wf_ival sc iv -> gamma_ival_int iv z ->
  gamma_ival_f32 (iv_reinterpret_as_float FKSingle iv) (flt32_of_bits (IvalSpec.z_cast 32 false z)).
Proof.
  intros sc iv z Hwf Hz.
  destruct iv as [[| a xs] | fv | fv | t]; unfold gamma_ival_int, gamma_ival in Hz; try contradiction.
  - cbn [iv_reinterpret_as_float].
    destruct (iv_is_zero (ISet (a :: xs))) eqn:Ez.
    + pose proof (iv_is_zero_sound (ISet (a :: xs)) z Ez Hz) as ->.
      split; [exact Hz | change (IvalSpec.z_cast 32 false 0) with 0; rewrite <- flt32_pos_zero_bits; apply flt32_of_to_bits].
    + destruct (join_fval_list_sound 24 128 (fun w => flt32_of_bits (IvalSpec.z_cast 32 false w)) (a :: xs) z
                  f32_prec_gt_1 f32_prec_lt_emax Hz) as [fv [Hfv Hgf]].
      rewrite Hfv. exact Hgf.
  - cbn [iv_reinterpret_as_float].
    destruct (iv_is_zero (ITop t)) eqn:Ez.
    + pose proof (iv_is_zero_sound (ITop t) z Ez Hz) as ->.
      split; [exact Hz | change (IvalSpec.z_cast 32 false 0) with 0; rewrite <- flt32_pos_zero_bits; apply flt32_of_to_bits].
    + set (ts := IvalArith.cast 32 true t).
      assert (Hwts : IvalSpec.wf ts) by (apply IvalArith.cast_wf; [lia | exact Hwf]).
      set (zs := IvalSpec.z_cast 32 true z).
      assert (Hzs : IvalSpec.gamma ts zs) by (apply IvalArith.cast_sound; [lia | exact Hwf | exact Hz]).
      assert (Hbits : IvalSpec.z_cast 32 false zs = IvalSpec.z_cast 32 false z)
        by (apply z_cast_unsigned_signed; lia).
      set (neg_r := IvalSpec.inject_range None (Some (-1))).
      set (pos_r := IvalSpec.inject_range (Some 0) None).
      assert (Hwneg : IvalSpec.wf neg_r) by (apply IvalSpec.inject_range_wf; exact I).
      assert (Hwpos : IvalSpec.wf pos_r) by (apply IvalSpec.inject_range_wf; exact I).
      set (f_neg := match IvalLattice.narrow ts neg_r with IvalSpec.Bottom => None | IvalSpec.Value u => Some (reinterpret_itv_f32 u) end).
      set (f_pos := match IvalLattice.narrow ts pos_r with IvalSpec.Bottom => None | IvalSpec.Value u => Some (reinterpret_itv_f32 u) end).
      assert (Hfneg_wf : forall v, f_neg = Some v -> FvalSpec.wf v).
      { intros v Hv. unfold f_neg in Hv. destruct (IvalLattice.narrow ts neg_r); [discriminate | inversion Hv; subst; apply reinterpret_itv_f32_wf]. }
      assert (Hfpos_wf : forall v, f_pos = Some v -> FvalSpec.wf v).
      { intros v Hv. unfold f_pos in Hv. destruct (IvalLattice.narrow ts pos_r); [discriminate | inversion Hv; subst; apply reinterpret_itv_f32_wf]. }
      destruct (Z_lt_ge_dec zs 0) as [Hneg | Hpos].
      * assert (Hg_neg : IvalSpec.gamma neg_r zs) by (apply IvalSpec.inject_range_sound; simpl; lia).
        destruct (IvalLattice.narrow_sound ts neg_r Hwts Hwneg zs Hzs Hg_neg) as [u [Hu Hgu]].
        assert (Hwu : IvalSpec.wf u) by (eapply IvalLattice.narrow_wf; [exact Hwts | exact Hwneg | exact Hu]).
        assert (Hfn : f_neg = Some (reinterpret_itv_f32 u)) by (unfold f_neg; rewrite Hu; reflexivity).
        destruct (opt_fval_join f_neg f_pos) as [fv|] eqn:Hj; [| rewrite Hfn in Hj; destruct f_pos; discriminate].
        rewrite <- Hbits.
        eapply opt_fval_join_sound_l; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact (Hfneg_wf _ Hfn) | exact Hfpos_wf | exact Hfn | exact Hj |].
        apply reinterpret_itv_f32_sound; assumption.
      * assert (Hg_pos : IvalSpec.gamma pos_r zs) by (apply IvalSpec.inject_range_sound; simpl; lia).
        destruct (IvalLattice.narrow_sound ts pos_r Hwts Hwpos zs Hzs Hg_pos) as [u [Hu Hgu]].
        assert (Hwu : IvalSpec.wf u) by (eapply IvalLattice.narrow_wf; [exact Hwts | exact Hwpos | exact Hu]).
        assert (Hfp : f_pos = Some (reinterpret_itv_f32 u)) by (unfold f_pos; rewrite Hu; reflexivity).
        destruct (opt_fval_join f_neg f_pos) as [fv|] eqn:Hj; [| rewrite Hfp in Hj; destruct f_neg; discriminate].
        rewrite <- Hbits.
        eapply opt_fval_join_sound_r; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hfneg_wf | exact (Hfpos_wf _ Hfp) | exact Hfp | exact Hj |].
        apply reinterpret_itv_f32_sound; assumption.
Qed.

Theorem iv_reinterpret_as_float64_sound : forall sc iv z,
  wf_ival sc iv -> gamma_ival_int iv z ->
  gamma_ival_f64 (iv_reinterpret_as_float FKDouble iv) (flt64_of_bits (IvalSpec.z_cast 64 false z)).
Proof.
  intros sc iv z Hwf Hz.
  destruct iv as [[| a xs] | fv | fv | t]; unfold gamma_ival_int, gamma_ival in Hz; try contradiction.
  - cbn [iv_reinterpret_as_float].
    destruct (iv_is_zero (ISet (a :: xs))) eqn:Ez.
    + pose proof (iv_is_zero_sound (ISet (a :: xs)) z Ez Hz) as ->.
      split; [exact Hz | change (IvalSpec.z_cast 64 false 0) with 0; rewrite <- flt64_pos_zero_bits; apply flt64_of_to_bits].
    + destruct (join_fval_list_sound 53 1024 (fun w => flt64_of_bits (IvalSpec.z_cast 64 false w)) (a :: xs) z
                  f64_prec_gt_1 f64_prec_lt_emax Hz) as [fv [Hfv Hgf]].
      rewrite Hfv. exact Hgf.
  - cbn [iv_reinterpret_as_float].
    destruct (iv_is_zero (ITop t)) eqn:Ez.
    + pose proof (iv_is_zero_sound (ITop t) z Ez Hz) as ->.
      split; [exact Hz | change (IvalSpec.z_cast 64 false 0) with 0; rewrite <- flt64_pos_zero_bits; apply flt64_of_to_bits].
    + set (ts := IvalArith.cast 64 true t).
      assert (Hwts : IvalSpec.wf ts) by (apply IvalArith.cast_wf; [lia | exact Hwf]).
      set (zs := IvalSpec.z_cast 64 true z).
      assert (Hzs : IvalSpec.gamma ts zs) by (apply IvalArith.cast_sound; [lia | exact Hwf | exact Hz]).
      assert (Hbits : IvalSpec.z_cast 64 false zs = IvalSpec.z_cast 64 false z)
        by (apply z_cast_unsigned_signed; lia).
      set (neg_r := IvalSpec.inject_range None (Some (-1))).
      set (pos_r := IvalSpec.inject_range (Some 0) None).
      assert (Hwneg : IvalSpec.wf neg_r) by (apply IvalSpec.inject_range_wf; exact I).
      assert (Hwpos : IvalSpec.wf pos_r) by (apply IvalSpec.inject_range_wf; exact I).
      set (f_neg := match IvalLattice.narrow ts neg_r with IvalSpec.Bottom => None | IvalSpec.Value u => Some (reinterpret_itv_f64 u) end).
      set (f_pos := match IvalLattice.narrow ts pos_r with IvalSpec.Bottom => None | IvalSpec.Value u => Some (reinterpret_itv_f64 u) end).
      assert (Hfneg_wf : forall v, f_neg = Some v -> FvalSpec.wf v).
      { intros v Hv. unfold f_neg in Hv. destruct (IvalLattice.narrow ts neg_r); [discriminate | inversion Hv; subst; apply reinterpret_itv_f64_wf]. }
      assert (Hfpos_wf : forall v, f_pos = Some v -> FvalSpec.wf v).
      { intros v Hv. unfold f_pos in Hv. destruct (IvalLattice.narrow ts pos_r); [discriminate | inversion Hv; subst; apply reinterpret_itv_f64_wf]. }
      destruct (Z_lt_ge_dec zs 0) as [Hneg | Hpos].
      * assert (Hg_neg : IvalSpec.gamma neg_r zs) by (apply IvalSpec.inject_range_sound; simpl; lia).
        destruct (IvalLattice.narrow_sound ts neg_r Hwts Hwneg zs Hzs Hg_neg) as [u [Hu Hgu]].
        assert (Hwu : IvalSpec.wf u) by (eapply IvalLattice.narrow_wf; [exact Hwts | exact Hwneg | exact Hu]).
        assert (Hfn : f_neg = Some (reinterpret_itv_f64 u)) by (unfold f_neg; rewrite Hu; reflexivity).
        destruct (opt_fval_join f_neg f_pos) as [fv|] eqn:Hj; [| rewrite Hfn in Hj; destruct f_pos; discriminate].
        rewrite <- Hbits.
        eapply opt_fval_join_sound_l; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact (Hfneg_wf _ Hfn) | exact Hfpos_wf | exact Hfn | exact Hj |].
        apply reinterpret_itv_f64_sound; assumption.
      * assert (Hg_pos : IvalSpec.gamma pos_r zs) by (apply IvalSpec.inject_range_sound; simpl; lia).
        destruct (IvalLattice.narrow_sound ts pos_r Hwts Hwpos zs Hzs Hg_pos) as [u [Hu Hgu]].
        assert (Hwu : IvalSpec.wf u) by (eapply IvalLattice.narrow_wf; [exact Hwts | exact Hwpos | exact Hu]).
        assert (Hfp : f_pos = Some (reinterpret_itv_f64 u)) by (unfold f_pos; rewrite Hu; reflexivity).
        destruct (opt_fval_join f_neg f_pos) as [fv|] eqn:Hj; [| rewrite Hfp in Hj; destruct f_neg; discriminate].
        rewrite <- Hbits.
        eapply opt_fval_join_sound_r; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hfneg_wf | exact (Hfpos_wf _ Hfp) | exact Hfp | exact Hj |].
        apply reinterpret_itv_f64_sound; assumption.
Qed.

Theorem iv_reinterpret_as_float_inexact_sound : forall sc fk iv z,
  (fk = FKLongDouble \/ fk = FKReal) ->
  wf_ival sc iv -> gamma_ival_int iv z ->
  gamma_ival_f64 (iv_reinterpret_as_float fk iv) (flt64_of_bits (IvalSpec.z_cast 64 false z)).
Proof.
  intros sc fk iv z [-> | ->] Hwf Hz;
    destruct iv as [[| a xs] | fv | fv | t]; unfold gamma_ival_int, gamma_ival in Hz; try contradiction;
    cbn [iv_reinterpret_as_float];
    try (destruct (iv_is_zero (ISet (a :: xs))) eqn:Ez;
         [pose proof (iv_is_zero_sound (ISet (a :: xs)) z Ez Hz) as ->;
          split; [exact Hz | change (IvalSpec.z_cast 64 false 0) with 0; rewrite <- flt64_pos_zero_bits; apply flt64_of_to_bits]
         | apply FvalSpec.top_sound; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]]);
    try (destruct (iv_is_zero (ITop t)) eqn:Ez;
         [pose proof (iv_is_zero_sound (ITop t) z Ez Hz) as ->;
          split; [exact Hz | change (IvalSpec.z_cast 64 false 0) with 0; rewrite <- flt64_pos_zero_bits; apply flt64_of_to_bits]
         | apply FvalSpec.top_sound; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]]).
Qed.

(** [iv_reinterpret_as_int]: float bit patterns -> unsigned range -> integer cast. *)

Definition opt_range_join (r1 r2 : option (Z * Z)) : option (Z * Z) :=
  match r1, r2 with
  | None, r => r
  | r, None => r
  | Some (a1, b1), Some (a2, b2) => Some (Z.min a1 a2, Z.max b1 b2)
  end.

Definition f32_bits_range (fv : FvalSpec.fval 24 128) : Z * Z :=
  match fv with
  | FNaN => (f32_pos_inf_bits + 1, f32_mod_bits - 1)
  | FItv lo hi hn =>
      let r_neg :=
        if flt_leb 24 128 lo (flt_neg_zero 24 128) then
          let hi_n := flt_min 24 128 hi (flt_neg_zero 24 128) in
          Some (flt32_to_bits hi_n, flt32_to_bits lo)
        else None in
      let r_pos :=
        if flt_leb 24 128 (flt_pos_zero 24 128) hi then
          let lo_p := flt_max 24 128 lo (flt_pos_zero 24 128) in
          Some (flt32_to_bits lo_p, flt32_to_bits hi)
        else None in
      let r_nan := if hn then Some (f32_pos_inf_bits + 1, f32_mod_bits - 1) else None in
      match opt_range_join (opt_range_join r_neg r_pos) r_nan with
      | Some p => p
      | None => (0, f32_mod_bits - 1)
      end
  end.

Definition f64_bits_range (fv : FvalSpec.fval 53 1024) : Z * Z :=
  match fv with
  | FNaN => (f64_pos_inf_bits + 1, f64_mod_bits - 1)
  | FItv lo hi hn =>
      let r_neg :=
        if flt_leb 53 1024 lo (flt_neg_zero 53 1024) then
          let hi_n := flt_min 53 1024 hi (flt_neg_zero 53 1024) in
          Some (flt64_to_bits hi_n, flt64_to_bits lo)
        else None in
      let r_pos :=
        if flt_leb 53 1024 (flt_pos_zero 53 1024) hi then
          let lo_p := flt_max 53 1024 lo (flt_pos_zero 53 1024) in
          Some (flt64_to_bits lo_p, flt64_to_bits hi)
        else None in
      let r_nan := if hn then Some (f64_pos_inf_bits + 1, f64_mod_bits - 1) else None in
      match opt_range_join (opt_range_join r_neg r_pos) r_nan with
      | Some p => p
      | None => (0, f64_mod_bits - 1)
      end
  end.

Definition iv_reinterpret_as_int (sc : Z) (signed : bool) (size : Z) (iv : ival) : ival :=
  match iv with
  | ISet _ | ITop _ => iv_cast_int_to_int sc size signed iv
  | IFloat32 fv =>
      let '(lo, hi) := f32_bits_range fv in
      iv_cast_int_to_int sc size signed (iv_inject_range sc (Some lo) (Some hi))
  | IFloat64 fv =>
      let '(lo, hi) := f64_bits_range fv in
      iv_cast_int_to_int sc size signed (iv_inject_range sc (Some lo) (Some hi))
  end.

Lemma flt32_bits_range_sound : forall fv f b,
  FvalSpec.wf fv ->
  FvalSpec.gamma fv f ->
  0 <= b < f32_mod_bits ->
  flt32_of_bits b = f ->
  let '(lo, hi) := f32_bits_range fv in lo <= b <= hi.
Proof.
  intros fv f b Hwf Hgf Hbd <-.
  destruct fv as [| flo fhi hn]; unfold f32_bits_range.
  - apply flt32_of_bits_is_nan_iff in Hgf; [| exact Hbd].
    unfold f32_pos_inf_bits, f32_neg_inf_bits, f32_sign_bit, f32_mod_bits in *; lia.
  - pose proof Hwf as [Hnlo [Hnhi _]].
    set (r_neg := if flt_leb 24 128 flo (flt_neg_zero 24 128)
                  then Some (flt32_to_bits (flt_min 24 128 fhi (flt_neg_zero 24 128)), flt32_to_bits flo)
                  else None).
    set (r_pos := if flt_leb 24 128 (flt_pos_zero 24 128) fhi
                  then Some (flt32_to_bits (flt_max 24 128 flo (flt_pos_zero 24 128)), flt32_to_bits fhi)
                  else None).
    set (r_nan := if hn then Some (f32_pos_inf_bits + 1, f32_mod_bits - 1) else None).
    assert (Hjoin_incl : forall o1 o2 a1 b1 lo hi,
      o1 = Some (a1, b1) -> a1 <= b <= b1 ->
      opt_range_join o1 o2 = Some (lo, hi) -> lo <= b <= hi).
    { intros o1 [ [a2 b2] |] a1 b1 lo hi -> Hab Heq; simpl in Heq; inversion Heq; subst; lia. }
    assert (Hjoin_incl_r : forall o1 o2 a2 b2 lo hi,
      o2 = Some (a2, b2) -> a2 <= b <= b2 ->
      opt_range_join o1 o2 = Some (lo, hi) -> lo <= b <= hi).
    { intros [ [a1 b1] |] o2 a2 b2 lo hi -> Hab Heq; simpl in Heq; inversion Heq; subst; lia. }
    unfold FvalSpec.gamma in Hgf.
    destruct (flt_is_nan 24 128 (flt32_of_bits b)) eqn:Hnb.
    + subst hn.
      assert (Hr : r_nan = Some (f32_pos_inf_bits + 1, f32_mod_bits - 1)) by reflexivity.
      apply flt32_of_bits_is_nan_iff in Hnb; [| exact Hbd].
      assert (Hb_nan : f32_pos_inf_bits + 1 <= b <= f32_mod_bits - 1)
        by (unfold f32_pos_inf_bits, f32_neg_inf_bits, f32_sign_bit, f32_mod_bits in *; lia).
      destruct (opt_range_join (opt_range_join r_neg r_pos) r_nan) as [[lo hi]|] eqn:Hj; [| rewrite Hr in Hj; destruct (opt_range_join r_neg r_pos) as [[? ?]|]; discriminate].
      eapply Hjoin_incl_r; [exact Hr | exact Hb_nan | exact Hj].
    + destruct Hgf as [Hlo_b Hb_hi].
      pose proof (flt32_bits_rank (flt32_of_bits b) Hnb) as [Hbp Hbn].
      rewrite flt32_to_of_bits_non_nan in Hbp, Hbn by assumption.
      destruct (flt_sign 24 128 (flt32_of_bits b)) eqn:Hsb.
      * (* Negative non-NaN: flt_rank <= 0 *)
        destruct (Hbn eq_refl) as [Hrb Hbd_n].
        assert (Hb_le_nz : flt_le (flt32_of_bits b) (flt_neg_zero 24 128)).
        { apply flt_le_rank_iff; [apply f32_prec_gt_1 | apply f32_prec_lt_emax |].
          repeat split; try assumption; try reflexivity.
          cbn [flt_neg_zero flt_zero flt_rank]. lia. }
        assert (Hlo_le_nz : flt_le flo (flt_neg_zero 24 128))
          by (eapply flt_le_trans; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hlo_b | exact Hb_le_nz]).
        assert (Hr : r_neg = Some (flt32_to_bits (flt_min 24 128 fhi (flt_neg_zero 24 128)), flt32_to_bits flo)).
        { unfold r_neg. rewrite (proj2 (flt_leb_le 24 128 flo (flt_neg_zero 24 128) f32_prec_gt_1 f32_prec_lt_emax Hnlo eq_refl) Hlo_le_nz). reflexivity. }
        assert (Hlo_sign : flt_sign 24 128 flo = true).
        { pose proof (flt32_bits_rank flo Hnlo) as [Hfp _].
          apply flt_le_rank_iff in Hlo_le_nz; [| apply f32_prec_gt_1 | apply f32_prec_lt_emax].
          cbn [flt_neg_zero flt_zero flt_rank] in Hlo_le_nz.
          destruct (flt_sign 24 128 flo); [reflexivity | destruct (Hfp eq_refl); lia]. }
        set (hi_n := flt_min 24 128 fhi (flt_neg_zero 24 128)) in *.
        assert (Hhin_nn : flt_is_nan 24 128 hi_n = false).
        { unfold hi_n, flt_min. destruct (flt_leb 24 128 fhi (flt_neg_zero 24 128)); [exact Hnhi | reflexivity]. }
        assert (Hb_le_hin : flt_le (flt32_of_bits b) hi_n).
        { unfold hi_n, flt_min. destruct (flt_leb_le 24 128 fhi (flt_neg_zero 24 128) f32_prec_gt_1 f32_prec_lt_emax Hnhi eq_refl).
          destruct (flt_leb 24 128 fhi (flt_neg_zero 24 128)); assumption. }
        assert (Hhin_le_nz : flt_le hi_n (flt_neg_zero 24 128)).
        { unfold hi_n, flt_min. destruct (flt_leb 24 128 fhi (flt_neg_zero 24 128)) eqn:E.
          - apply flt_leb_le in E; [exact E | apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hnhi | reflexivity].
          - apply flt_le_refl; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | reflexivity]. }
        assert (Hhin_sign : flt_sign 24 128 hi_n = true).
        { pose proof (flt32_bits_rank hi_n Hhin_nn) as [Hfp _].
          apply flt_le_rank_iff in Hhin_le_nz; [| apply f32_prec_gt_1 | apply f32_prec_lt_emax].
          cbn [flt_neg_zero flt_zero flt_rank] in Hhin_le_nz.
          destruct (flt_sign 24 128 hi_n); [reflexivity | destruct (Hfp eq_refl); lia]. }
        pose proof (proj2 (flt32_bits_rank flo Hnlo) Hlo_sign) as [Hrlo _].
        pose proof (proj2 (flt32_bits_rank hi_n Hhin_nn) Hhin_sign) as [Hrhi _].
        apply flt_le_rank_iff in Hlo_b; [| apply f32_prec_gt_1 | apply f32_prec_lt_emax].
        apply flt_le_rank_iff in Hb_le_hin; [| apply f32_prec_gt_1 | apply f32_prec_lt_emax].
        assert (Hb_in : flt32_to_bits hi_n <= b <= flt32_to_bits flo) by lia.
        destruct (opt_range_join r_neg r_pos) as [[la lb]|] eqn:Hnp; [| rewrite Hr in Hnp; destruct r_pos as [[? ?]|]; discriminate].
        destruct (opt_range_join (Some (la, lb)) r_nan) as [[lo hi]|] eqn:Hj; [| destruct r_nan as [[? ?]|]; discriminate].
        eapply Hjoin_incl; [reflexivity | eapply Hjoin_incl; [exact Hr | exact Hb_in | exact Hnp] | exact Hj].
      * (* Non-negative non-NaN: flt_rank >= 1 *)
        destruct (Hbp eq_refl) as [Hrb Hbd_p].
        assert (Hpz_le_b : flt_le (flt_pos_zero 24 128) (flt32_of_bits b)).
        { apply flt_le_rank_iff; [apply f32_prec_gt_1 | apply f32_prec_lt_emax |].
          repeat split; try assumption; try reflexivity.
          cbn [flt_pos_zero flt_zero flt_rank]. lia. }
        assert (Hpz_le_hi : flt_le (flt_pos_zero 24 128) fhi)
          by (eapply flt_le_trans; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hpz_le_b | exact Hb_hi]).
        assert (Hr : r_pos = Some (flt32_to_bits (flt_max 24 128 flo (flt_pos_zero 24 128)), flt32_to_bits fhi)).
        { unfold r_pos. rewrite (proj2 (flt_leb_le 24 128 (flt_pos_zero 24 128) fhi f32_prec_gt_1 f32_prec_lt_emax eq_refl Hnhi) Hpz_le_hi). reflexivity. }
        assert (Hhi_sign : flt_sign 24 128 fhi = false).
        { pose proof (flt32_bits_rank fhi Hnhi) as [_ Hfn].
          apply flt_le_rank_iff in Hpz_le_hi; [| apply f32_prec_gt_1 | apply f32_prec_lt_emax].
          cbn [flt_pos_zero flt_zero flt_rank] in Hpz_le_hi.
          destruct (flt_sign 24 128 fhi); [destruct (Hfn eq_refl); lia | reflexivity]. }
        set (lo_p := flt_max 24 128 flo (flt_pos_zero 24 128)) in *.
        assert (Hlop_nn : flt_is_nan 24 128 lo_p = false).
        { unfold lo_p, flt_max. destruct (flt_leb 24 128 flo (flt_pos_zero 24 128)); [reflexivity | exact Hnlo]. }
        assert (Hlop_le_b : flt_le lo_p (flt32_of_bits b)).
        { unfold lo_p, flt_max. destruct (flt_leb 24 128 flo (flt_pos_zero 24 128)); assumption. }
        assert (Hpz_le_lop : flt_le (flt_pos_zero 24 128) lo_p).
        { unfold lo_p, flt_max. destruct (flt_leb 24 128 flo (flt_pos_zero 24 128)) eqn:E.
          - apply flt_le_refl; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | reflexivity].
          - destruct (flt_le_total 24 128 flo (flt_pos_zero 24 128) f32_prec_gt_1 f32_prec_lt_emax Hnlo eq_refl) as [Hle | Hge]; [| exact Hge].
            apply flt_leb_le in Hle; [congruence | apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact Hnlo | reflexivity]. }
        assert (Hlop_sign : flt_sign 24 128 lo_p = false).
        { pose proof (flt32_bits_rank lo_p Hlop_nn) as [_ Hfn].
          apply flt_le_rank_iff in Hpz_le_lop; [| apply f32_prec_gt_1 | apply f32_prec_lt_emax].
          cbn [flt_pos_zero flt_zero flt_rank] in Hpz_le_lop.
          destruct (flt_sign 24 128 lo_p); [destruct (Hfn eq_refl); lia | reflexivity]. }
        pose proof (proj1 (flt32_bits_rank lo_p Hlop_nn) Hlop_sign) as [Hrlo _].
        pose proof (proj1 (flt32_bits_rank fhi Hnhi) Hhi_sign) as [Hrhi _].
        apply flt_le_rank_iff in Hlop_le_b; [| apply f32_prec_gt_1 | apply f32_prec_lt_emax].
        apply flt_le_rank_iff in Hb_hi; [| apply f32_prec_gt_1 | apply f32_prec_lt_emax].
        assert (Hb_in : flt32_to_bits lo_p <= b <= flt32_to_bits fhi) by lia.
        destruct (opt_range_join r_neg r_pos) as [[la lb]|] eqn:Hnp; [| rewrite Hr in Hnp; destruct r_neg as [[? ?]|]; discriminate].
        destruct (opt_range_join (Some (la, lb)) r_nan) as [[lo hi]|] eqn:Hj; [| destruct r_nan as [[? ?]|]; discriminate].
        eapply Hjoin_incl; [reflexivity | eapply Hjoin_incl_r; [exact Hr | exact Hb_in | exact Hnp] | exact Hj].
Qed.

Lemma flt64_bits_range_sound : forall fv f b,
  FvalSpec.wf fv ->
  FvalSpec.gamma fv f ->
  0 <= b < f64_mod_bits ->
  flt64_of_bits b = f ->
  let '(lo, hi) := f64_bits_range fv in lo <= b <= hi.
Proof.
  intros fv f b Hwf Hgf Hbd <-.
  destruct fv as [| flo fhi hn]; unfold f64_bits_range.
  - apply flt64_of_bits_is_nan_iff in Hgf; [| exact Hbd].
    unfold f64_pos_inf_bits, f64_neg_inf_bits, f64_sign_bit, f64_mod_bits in *; lia.
  - pose proof Hwf as [Hnlo [Hnhi _]].
    set (r_neg := if flt_leb 53 1024 flo (flt_neg_zero 53 1024)
                  then Some (flt64_to_bits (flt_min 53 1024 fhi (flt_neg_zero 53 1024)), flt64_to_bits flo)
                  else None).
    set (r_pos := if flt_leb 53 1024 (flt_pos_zero 53 1024) fhi
                  then Some (flt64_to_bits (flt_max 53 1024 flo (flt_pos_zero 53 1024)), flt64_to_bits fhi)
                  else None).
    set (r_nan := if hn then Some (f64_pos_inf_bits + 1, f64_mod_bits - 1) else None).
    assert (Hjoin_incl : forall o1 o2 a1 b1 lo hi,
      o1 = Some (a1, b1) -> a1 <= b <= b1 ->
      opt_range_join o1 o2 = Some (lo, hi) -> lo <= b <= hi).
    { intros o1 [ [a2 b2] |] a1 b1 lo hi -> Hab Heq; simpl in Heq; inversion Heq; subst; lia. }
    assert (Hjoin_incl_r : forall o1 o2 a2 b2 lo hi,
      o2 = Some (a2, b2) -> a2 <= b <= b2 ->
      opt_range_join o1 o2 = Some (lo, hi) -> lo <= b <= hi).
    { intros [ [a1 b1] |] o2 a2 b2 lo hi -> Hab Heq; simpl in Heq; inversion Heq; subst; lia. }
    unfold FvalSpec.gamma in Hgf.
    destruct (flt_is_nan 53 1024 (flt64_of_bits b)) eqn:Hnb.
    + subst hn.
      assert (Hr : r_nan = Some (f64_pos_inf_bits + 1, f64_mod_bits - 1)) by reflexivity.
      apply flt64_of_bits_is_nan_iff in Hnb; [| exact Hbd].
      assert (Hb_nan : f64_pos_inf_bits + 1 <= b <= f64_mod_bits - 1)
        by (unfold f64_pos_inf_bits, f64_neg_inf_bits, f64_sign_bit, f64_mod_bits in *; lia).
      destruct (opt_range_join (opt_range_join r_neg r_pos) r_nan) as [[lo hi]|] eqn:Hj; [| rewrite Hr in Hj; destruct (opt_range_join r_neg r_pos) as [[? ?]|]; discriminate].
      eapply Hjoin_incl_r; [exact Hr | exact Hb_nan | exact Hj].
    + destruct Hgf as [Hlo_b Hb_hi].
      pose proof (flt64_bits_rank (flt64_of_bits b) Hnb) as [Hbp Hbn].
      rewrite flt64_to_of_bits_non_nan in Hbp, Hbn by assumption.
      destruct (flt_sign 53 1024 (flt64_of_bits b)) eqn:Hsb.
      * destruct (Hbn eq_refl) as [Hrb Hbd_n].
        assert (Hb_le_nz : flt_le (flt64_of_bits b) (flt_neg_zero 53 1024)).
        { apply flt_le_rank_iff; [apply f64_prec_gt_1 | apply f64_prec_lt_emax |].
          repeat split; try assumption; try reflexivity.
          cbn [flt_neg_zero flt_zero flt_rank]. lia. }
        assert (Hlo_le_nz : flt_le flo (flt_neg_zero 53 1024))
          by (eapply flt_le_trans; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hlo_b | exact Hb_le_nz]).
        assert (Hr : r_neg = Some (flt64_to_bits (flt_min 53 1024 fhi (flt_neg_zero 53 1024)), flt64_to_bits flo)).
        { unfold r_neg. rewrite (proj2 (flt_leb_le 53 1024 flo (flt_neg_zero 53 1024) f64_prec_gt_1 f64_prec_lt_emax Hnlo eq_refl) Hlo_le_nz). reflexivity. }
        assert (Hlo_sign : flt_sign 53 1024 flo = true).
        { pose proof (flt64_bits_rank flo Hnlo) as [Hfp _].
          apply flt_le_rank_iff in Hlo_le_nz; [| apply f64_prec_gt_1 | apply f64_prec_lt_emax].
          cbn [flt_neg_zero flt_zero flt_rank] in Hlo_le_nz.
          destruct (flt_sign 53 1024 flo); [reflexivity | destruct (Hfp eq_refl); lia]. }
        set (hi_n := flt_min 53 1024 fhi (flt_neg_zero 53 1024)) in *.
        assert (Hhin_nn : flt_is_nan 53 1024 hi_n = false).
        { unfold hi_n, flt_min. destruct (flt_leb 53 1024 fhi (flt_neg_zero 53 1024)); [exact Hnhi | reflexivity]. }
        assert (Hb_le_hin : flt_le (flt64_of_bits b) hi_n).
        { unfold hi_n, flt_min. destruct (flt_leb 53 1024 fhi (flt_neg_zero 53 1024)); assumption. }
        assert (Hhin_le_nz : flt_le hi_n (flt_neg_zero 53 1024)).
        { unfold hi_n, flt_min. destruct (flt_leb 53 1024 fhi (flt_neg_zero 53 1024)) eqn:E.
          - apply flt_leb_le in E; [exact E | apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hnhi | reflexivity].
          - apply flt_le_refl; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | reflexivity]. }
        assert (Hhin_sign : flt_sign 53 1024 hi_n = true).
        { pose proof (flt64_bits_rank hi_n Hhin_nn) as [Hfp _].
          apply flt_le_rank_iff in Hhin_le_nz; [| apply f64_prec_gt_1 | apply f64_prec_lt_emax].
          cbn [flt_neg_zero flt_zero flt_rank] in Hhin_le_nz.
          destruct (flt_sign 53 1024 hi_n); [reflexivity | destruct (Hfp eq_refl); lia]. }
        pose proof (proj2 (flt64_bits_rank flo Hnlo) Hlo_sign) as [Hrlo _].
        pose proof (proj2 (flt64_bits_rank hi_n Hhin_nn) Hhin_sign) as [Hrhi _].
        apply flt_le_rank_iff in Hlo_b; [| apply f64_prec_gt_1 | apply f64_prec_lt_emax].
        apply flt_le_rank_iff in Hb_le_hin; [| apply f64_prec_gt_1 | apply f64_prec_lt_emax].
        assert (Hb_in : flt64_to_bits hi_n <= b <= flt64_to_bits flo) by lia.
        destruct (opt_range_join r_neg r_pos) as [[la lb]|] eqn:Hnp; [| rewrite Hr in Hnp; destruct r_pos as [[? ?]|]; discriminate].
        destruct (opt_range_join (Some (la, lb)) r_nan) as [[lo hi]|] eqn:Hj; [| destruct r_nan as [[? ?]|]; discriminate].
        eapply Hjoin_incl; [reflexivity | eapply Hjoin_incl; [exact Hr | exact Hb_in | exact Hnp] | exact Hj].
      * destruct (Hbp eq_refl) as [Hrb Hbd_p].
        assert (Hpz_le_b : flt_le (flt_pos_zero 53 1024) (flt64_of_bits b)).
        { apply flt_le_rank_iff; [apply f64_prec_gt_1 | apply f64_prec_lt_emax |].
          repeat split; try assumption; try reflexivity.
          cbn [flt_pos_zero flt_zero flt_rank]. lia. }
        assert (Hpz_le_hi : flt_le (flt_pos_zero 53 1024) fhi)
          by (eapply flt_le_trans; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hpz_le_b | exact Hb_hi]).
        assert (Hr : r_pos = Some (flt64_to_bits (flt_max 53 1024 flo (flt_pos_zero 53 1024)), flt64_to_bits fhi)).
        { unfold r_pos. rewrite (proj2 (flt_leb_le 53 1024 (flt_pos_zero 53 1024) fhi f64_prec_gt_1 f64_prec_lt_emax eq_refl Hnhi) Hpz_le_hi). reflexivity. }
        assert (Hhi_sign : flt_sign 53 1024 fhi = false).
        { pose proof (flt64_bits_rank fhi Hnhi) as [_ Hfn].
          apply flt_le_rank_iff in Hpz_le_hi; [| apply f64_prec_gt_1 | apply f64_prec_lt_emax].
          cbn [flt_pos_zero flt_zero flt_rank] in Hpz_le_hi.
          destruct (flt_sign 53 1024 fhi); [destruct (Hfn eq_refl); lia | reflexivity]. }
        set (lo_p := flt_max 53 1024 flo (flt_pos_zero 53 1024)) in *.
        assert (Hlop_nn : flt_is_nan 53 1024 lo_p = false).
        { unfold lo_p, flt_max. destruct (flt_leb 53 1024 flo (flt_pos_zero 53 1024)); [reflexivity | exact Hnlo]. }
        assert (Hlop_le_b : flt_le lo_p (flt64_of_bits b)).
        { unfold lo_p, flt_max. destruct (flt_leb 53 1024 flo (flt_pos_zero 53 1024)); assumption. }
        assert (Hpz_le_lop : flt_le (flt_pos_zero 53 1024) lo_p).
        { unfold lo_p, flt_max. destruct (flt_leb 53 1024 flo (flt_pos_zero 53 1024)) eqn:E.
          - apply flt_le_refl; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | reflexivity].
          - destruct (flt_le_total 53 1024 flo (flt_pos_zero 53 1024) f64_prec_gt_1 f64_prec_lt_emax Hnlo eq_refl) as [Hle | Hge]; [| exact Hge].
            apply flt_leb_le in Hle; [congruence | apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact Hnlo | reflexivity]. }
        assert (Hlop_sign : flt_sign 53 1024 lo_p = false).
        { pose proof (flt64_bits_rank lo_p Hlop_nn) as [_ Hfn].
          apply flt_le_rank_iff in Hpz_le_lop; [| apply f64_prec_gt_1 | apply f64_prec_lt_emax].
          cbn [flt_pos_zero flt_zero flt_rank] in Hpz_le_lop.
          destruct (flt_sign 53 1024 lo_p); [destruct (Hfn eq_refl); lia | reflexivity]. }
        pose proof (proj1 (flt64_bits_rank lo_p Hlop_nn) Hlop_sign) as [Hrlo _].
        pose proof (proj1 (flt64_bits_rank fhi Hnhi) Hhi_sign) as [Hrhi _].
        apply flt_le_rank_iff in Hlop_le_b; [| apply f64_prec_gt_1 | apply f64_prec_lt_emax].
        apply flt_le_rank_iff in Hb_hi; [| apply f64_prec_gt_1 | apply f64_prec_lt_emax].
        assert (Hb_in : flt64_to_bits lo_p <= b <= flt64_to_bits fhi) by lia.
        destruct (opt_range_join r_neg r_pos) as [[la lb]|] eqn:Hnp; [| rewrite Hr in Hnp; destruct r_neg as [[? ?]|]; discriminate].
        destruct (opt_range_join (Some (la, lb)) r_nan) as [[lo hi]|] eqn:Hj; [| destruct r_nan as [[? ?]|]; discriminate].
        eapply Hjoin_incl; [reflexivity | eapply Hjoin_incl_r; [exact Hr | exact Hb_in | exact Hnp] | exact Hj].
Qed.

Theorem iv_reinterpret_as_int_wf : forall sc signed size iv,
  0 <= sc -> wf_ival sc iv -> wf_ival sc (iv_reinterpret_as_int sc signed size iv).
Proof.
  intros sc signed size iv Hsc Hwf.
  destruct iv as [s | fv | fv | t]; cbn [iv_reinterpret_as_int].
  - apply iv_cast_int_to_int_wf; assumption.
  - destruct (f32_bits_range fv) as [lo hi].
    apply iv_cast_int_to_int_wf; [exact Hsc | apply iv_inject_range_wf; exact Hsc].
  - destruct (f64_bits_range fv) as [lo hi].
    apply iv_cast_int_to_int_wf; [exact Hsc | apply iv_inject_range_wf; exact Hsc].
  - apply iv_cast_int_to_int_wf; assumption.
Qed.

Theorem iv_reinterpret_as_int_sound_f32 : forall sc signed size iv f b,
  0 <= sc -> 1 <= size -> wf_ival sc iv ->
  gamma_ival_f32 iv f ->
  0 <= b < f32_mod_bits ->
  flt32_of_bits b = f ->
  gamma_ival_int (iv_reinterpret_as_int sc signed size iv) (IvalSpec.z_cast size signed b).
Proof.
  intros sc signed size iv f b Hsc Hsz Hwf Hgf Hbd Hbf.
  destruct iv as [s | fv | fv | t]; unfold gamma_ival_f32, gamma_ival in Hgf; try contradiction.
  - destruct Hgf as [H0 ->].
    assert (Hb0 : b = 0).
    { rewrite <- (flt32_to_of_bits_non_nan b Hbd).
      - rewrite Hbf. apply flt32_pos_zero_bits.
      - rewrite Hbf. reflexivity. }
    subst b. apply iv_cast_int_to_int_sound; assumption.
  - cbn [iv_reinterpret_as_int]. pose proof (flt32_bits_range_sound fv f b Hwf Hgf Hbd Hbf) as Hrg.
    destruct (f32_bits_range fv) as [lo hi].
    apply iv_cast_int_to_int_sound; [apply iv_inject_range_wf; exact Hsc | exact Hsz |].
    apply iv_inject_range_sound; unfold IvalSpec.bound_le, IvalSpec.bound_ge; lia.
  - destruct Hgf as [H0 ->].
    assert (Hb0 : b = 0).
    { rewrite <- (flt32_to_of_bits_non_nan b Hbd).
      - rewrite Hbf. apply flt32_pos_zero_bits.
      - rewrite Hbf. reflexivity. }
    subst b. apply iv_cast_int_to_int_sound; assumption.
Qed.

Theorem iv_reinterpret_as_int_sound_f64 : forall sc signed size iv f b,
  0 <= sc -> 1 <= size -> wf_ival sc iv ->
  gamma_ival_f64 iv f ->
  0 <= b < f64_mod_bits ->
  flt64_of_bits b = f ->
  gamma_ival_int (iv_reinterpret_as_int sc signed size iv) (IvalSpec.z_cast size signed b).
Proof.
  intros sc signed size iv f b Hsc Hsz Hwf Hgf Hbd Hbf.
  destruct iv as [s | fv | fv | t]; unfold gamma_ival_f64, gamma_ival in Hgf; try contradiction.
  - destruct Hgf as [H0 ->].
    assert (Hb0 : b = 0).
    { rewrite <- (flt64_to_of_bits_non_nan b Hbd).
      - rewrite Hbf. apply flt64_pos_zero_bits.
      - rewrite Hbf. reflexivity. }
    subst b. apply iv_cast_int_to_int_sound; assumption.
  - cbn [iv_reinterpret_as_int]. pose proof (flt64_bits_range_sound fv f b Hwf Hgf Hbd Hbf) as Hrg.
    destruct (f64_bits_range fv) as [lo hi].
    apply iv_cast_int_to_int_sound; [apply iv_inject_range_wf; exact Hsc | exact Hsz |].
    apply iv_inject_range_sound; unfold IvalSpec.bound_le, IvalSpec.bound_ge; lia.
  - destruct Hgf as [H0 ->].
    assert (Hb0 : b = 0).
    { rewrite <- (flt64_to_of_bits_non_nan b Hbd).
      - rewrite Hbf. apply flt64_pos_zero_bits.
      - rewrite Hbf. reflexivity. }
    subst b. apply iv_cast_int_to_int_sound; assumption.
Qed.

(** ========================================================================= *)
(** Section 5: Float <-> Int Forward & Inverse Casts                          *)
(** ========================================================================= *)

(** 5A. Forward float-to-int cast (C99 6.3.1.4 truncation toward zero). *)

Definition iv_cast_float_to_int (sc : Z) (signed : bool) (size : Z) (iv : ival) : ival :=
  match iv with
  | IFloat32 fv =>
      match FvalCast.cast_float_to_int 24 128 signed size fv with
      | FvalSpec.Bottom => iv_bottom
      | FvalSpec.Value (lo, hi) => iv_inject_range sc (Some lo) (Some hi)
      end
  | IFloat64 fv =>
      match FvalCast.cast_float_to_int 53 1024 signed size fv with
      | FvalSpec.Bottom => iv_bottom
      | FvalSpec.Value (lo, hi) => iv_inject_range sc (Some lo) (Some hi)
      end
  | ITop _ =>
      if iv_is_top iv then iv_top
      else if iv_contains_zero iv && Z.ltb 0 size then iv_inject_singleton sc 0
      else iv_bottom
  | ISet _ =>
      if iv_contains_zero iv && Z.ltb 0 size then iv_inject_singleton sc 0
      else iv_bottom
  end.

Theorem iv_cast_float_to_int_wf : forall sc signed size iv,
  0 <= sc -> wf_ival sc iv -> wf_ival sc (iv_cast_float_to_int sc signed size iv).
Proof.
  intros sc signed size iv Hsc Hwf.
  destruct iv as [s | fv | fv | t]; cbn [iv_cast_float_to_int iv_contains_zero].
  - destruct (is_mem 0 s && (0 <? size)); [apply iv_inject_singleton_wf | apply iv_bottom_wf; exact Hsc].
  - destruct (FvalCast.cast_float_to_int 24 128 signed size fv) as [| [lo hi]];
      [apply iv_bottom_wf | apply iv_inject_range_wf]; exact Hsc.
  - destruct (FvalCast.cast_float_to_int 53 1024 signed size fv) as [| [lo hi]];
      [apply iv_bottom_wf | apply iv_inject_range_wf]; exact Hsc.
  - destruct (iv_is_top (ITop t)); [apply iv_top_wf |].
    destruct (IvalSpec.mem 0 t && (0 <? size)); [apply iv_inject_singleton_wf | apply iv_bottom_wf; exact Hsc].
Qed.

Theorem iv_cast_float_to_int_sound_f32 : forall sc signed size iv f z,
  0 < size -> wf_ival sc iv ->
  gamma_ival_f32 iv f ->
  flt_trunc_to_Z 24 128 f = Some z ->
  FvalCast.min_int signed size <= z <= FvalCast.max_int signed size ->
  gamma_ival_int (iv_cast_float_to_int sc signed size iv) z.
Proof.
  intros sc signed size iv f z Hsz Hwf Hgf Htz Hrg.
  destruct iv as [s | fv | fv | t]; unfold gamma_ival_f32, gamma_ival in Hgf; try contradiction.
  - destruct Hgf as [H0 ->]. simpl in Htz. inversion Htz; subst z.
    destruct Hwf as [Hs _]. cbn [iv_cast_float_to_int iv_contains_zero].
    rewrite (proj2 (is_mem_iff 0 s Hs) H0), (proj2 (Z.ltb_lt 0 size) Hsz). simpl.
    apply iv_inject_singleton_sound. reflexivity.
  - cbn [iv_cast_float_to_int].
    destruct (FvalCast.cast_float_to_int_sound 24 128 signed size fv f z
                f32_prec_gt_1 f32_prec_lt_emax Hsz Hwf Hgf Htz Hrg) as [lo [hi [Heq Hlohi]]].
    rewrite Heq. apply iv_inject_range_sound; unfold IvalSpec.bound_le, IvalSpec.bound_ge; lia.
  - destruct Hgf as [H0 ->]. simpl in Htz. inversion Htz; subst z.
    cbn [iv_cast_float_to_int].
    destruct (iv_is_top (ITop t)); [apply iv_top_sound_int |].
    cbn [iv_contains_zero].
    rewrite (proj2 (IvalSpec.mem_iff 0 t) H0), (proj2 (Z.ltb_lt 0 size) Hsz). simpl.
    apply iv_inject_singleton_sound. reflexivity.
Qed.

Theorem iv_cast_float_to_int_sound_f64 : forall sc signed size iv f z,
  0 < size -> wf_ival sc iv ->
  gamma_ival_f64 iv f ->
  flt_trunc_to_Z 53 1024 f = Some z ->
  FvalCast.min_int signed size <= z <= FvalCast.max_int signed size ->
  gamma_ival_int (iv_cast_float_to_int sc signed size iv) z.
Proof.
  intros sc signed size iv f z Hsz Hwf Hgf Htz Hrg.
  destruct iv as [s | fv | fv | t]; unfold gamma_ival_f64, gamma_ival in Hgf; try contradiction.
  - destruct Hgf as [H0 ->]. simpl in Htz. inversion Htz; subst z.
    destruct Hwf as [Hs _]. cbn [iv_cast_float_to_int iv_contains_zero].
    rewrite (proj2 (is_mem_iff 0 s Hs) H0), (proj2 (Z.ltb_lt 0 size) Hsz). simpl.
    apply iv_inject_singleton_sound. reflexivity.
  - cbn [iv_cast_float_to_int].
    destruct (FvalCast.cast_float_to_int_sound 53 1024 signed size fv f z
                f64_prec_gt_1 f64_prec_lt_emax Hsz Hwf Hgf Htz Hrg) as [lo [hi [Heq Hlohi]]].
    rewrite Heq. apply iv_inject_range_sound; unfold IvalSpec.bound_le, IvalSpec.bound_ge; lia.
  - destruct Hgf as [H0 ->]. simpl in Htz. inversion Htz; subst z.
    cbn [iv_cast_float_to_int].
    destruct (iv_is_top (ITop t)); [apply iv_top_sound_int |].
    cbn [iv_contains_zero].
    rewrite (proj2 (IvalSpec.mem_iff 0 t) H0), (proj2 (Z.ltb_lt 0 size) Hsz). simpl.
    apply iv_inject_singleton_sound. reflexivity.
Qed.

(** 5B. Forward int-to-float cast (IEEE-754 round-to-nearest-even for exact
    precisions Single/Double, directed binary64 enclosure [DN, UP] for inexact
    precisions Long_Double/Real). *)

Lemma round_dn_le_mode : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax) m r,
  (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_DN) r <=
   round radix2 (SpecFloat.fexp prec emax) (round_mode m) r)%R.
Proof.
  intros prec emax Hprec Hmax m r.
  pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
  pose proof (valid_rnd_round_mode m) as Hvr.
  change (round_mode mode_DN) with Zfloor.
  destruct (round_DN_or_UP radix2 (SpecFloat.fexp prec emax) (round_mode m) r) as [Heq | Heq];
    rewrite Heq; [lra |].
  pose proof (proj1 (proj2 (round_DN_pt radix2 (SpecFloat.fexp prec emax) r))) as Hdn.
  pose proof (proj1 (proj2 (round_UP_pt radix2 (SpecFloat.fexp prec emax) r))) as Hup.
  lra.
Qed.

Lemma round_mode_le_up : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax) m r,
  (round radix2 (SpecFloat.fexp prec emax) (round_mode m) r <=
   round radix2 (SpecFloat.fexp prec emax) (round_mode mode_UP) r)%R.
Proof.
  intros prec emax Hprec Hmax m r.
  pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
  pose proof (valid_rnd_round_mode m) as Hvr.
  change (round_mode mode_UP) with Zceil.
  destruct (round_DN_or_UP radix2 (SpecFloat.fexp prec emax) (round_mode m) r) as [Heq | Heq];
    rewrite Heq; [| lra].
  pose proof (proj1 (proj2 (round_DN_pt radix2 (SpecFloat.fexp prec emax) r))) as Hdn.
  pose proof (proj1 (proj2 (round_UP_pt radix2 (SpecFloat.fexp prec emax) r))) as Hup.
  lra.
Qed.

Lemma flt_of_Z_dn_le_mode : forall prec emax Hprec Hmax m z,
  flt_le (flt_of_Z prec emax Hprec Hmax mode_DN z) (flt_of_Z prec emax Hprec Hmax m z).
Proof.
  intros prec emax Hprec Hmax m z.
  pose proof (flt_of_Z_is_flocq_rounded prec emax Hprec Hmax mode_DN z) as H1.
  pose proof (flt_of_Z_is_flocq_rounded prec emax Hprec Hmax m z) as H2.
  unfold is_flocq_rounded in H1, H2.
  set (r1 := round radix2 (SpecFloat.fexp prec emax) (round_mode mode_DN) (IZR z)) in *.
  set (r2 := round radix2 (SpecFloat.fexp prec emax) (round_mode m) (IZR z)) in *.
  pose proof (round_dn_le_mode prec emax Hprec Hmax m (IZR z)) as Hr12.
  fold r1 r2 in Hr12.
  destruct (Rlt_bool_spec (Rabs r1) (bpow radix2 emax)) as [Hb1 | Hb1];
  destruct (Rlt_bool_spec (Rabs r2) (bpow radix2 emax)) as [Hb2 | Hb2].
  - destruct H1 as [Hr1 [Hf1 Hs1]], H2 as [Hr2 [Hf2 Hs2]].
    apply B2R_le_flt_le; try assumption; [rewrite Hr1, Hr2; exact Hr12 |].
    intros Hz1 Hsign1.
    destruct (Rle_lt_or_eq_dec _ _ Hr12) as [Hlt | Heq].
    + apply B2R_sign_pos; [exact Hf2 | rewrite Hr2; rewrite Hr1 in Hz1; unfold r1, r2 in *; lra].
    + rewrite Hs2; [reflexivity | rewrite Hr1 in Hz1; unfold r1, r2 in *; lra].
  - destruct H1 as [Hr1 [Hf1 _]].
    assert (Hz_pos : (0 <= IZR z)%R).
    { destruct (Rle_lt_dec 0 (IZR z)) as [Hge | Hlt]; [exact Hge |].
      pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
      assert (Hr2_le0 : (r2 <= 0)%R).
      { unfold r2. rewrite <- (round_0 radix2 (SpecFloat.fexp prec emax) (round_mode m)).
        apply round_le; [exact Hve | apply valid_rnd_round_mode | lra]. }
      unfold Rabs in Hb1, Hb2. destruct (Rcase_abs r1), (Rcase_abs r2); lra. }
    rewrite Rlt_bool_false in H2 by exact Hz_pos.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    rewrite H2. destruct (overflow_to_inf m false).
    + apply flt_le_pos_inf; try assumption. apply flt_is_finite_spec in Hf1; tauto.
    + apply flt_finite_bounds with (Hprec := Hprec) (Hmax := Hmax) in Hf1; tauto.
  - destruct H2 as [Hr2 [Hf2 _]].
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    rewrite H1. destruct (Rlt_bool_spec (IZR z) 0) as [Hneg | Hpos].
    + simpl. apply flt_neg_inf_le; try assumption. apply flt_is_finite_spec in Hf2; tauto.
    + exfalso.
      pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
      assert (Hr1_ge0 : (0 <= r1)%R).
      { unfold r1. rewrite <- (round_0 radix2 (SpecFloat.fexp prec emax) (round_mode mode_DN)).
        apply round_le; [exact Hve | apply valid_rnd_round_mode | lra]. }
      unfold Rabs in Hb1, Hb2. destruct (Rcase_abs r1), (Rcase_abs r2); lra.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    rewrite H1, H2. destruct (Rlt_bool (IZR z) 0).
    + simpl. apply flt_neg_inf_le; try assumption.
      destruct (overflow_to_inf m true); reflexivity.
    + simpl. destruct (overflow_to_inf m false).
      * apply flt_le_pos_inf; try assumption. reflexivity.
      * apply flt_le_refl; try assumption. reflexivity.
Qed.

Lemma flt_of_Z_mode_le_up : forall prec emax Hprec Hmax m z,
  flt_le (flt_of_Z prec emax Hprec Hmax m z) (flt_of_Z prec emax Hprec Hmax mode_UP z).
Proof.
  intros prec emax Hprec Hmax m z.
  pose proof (flt_of_Z_is_flocq_rounded prec emax Hprec Hmax m z) as H1.
  pose proof (flt_of_Z_is_flocq_rounded prec emax Hprec Hmax mode_UP z) as H2.
  unfold is_flocq_rounded in H1, H2.
  set (r1 := round radix2 (SpecFloat.fexp prec emax) (round_mode m) (IZR z)) in *.
  set (r2 := round radix2 (SpecFloat.fexp prec emax) (round_mode mode_UP) (IZR z)) in *.
  pose proof (round_mode_le_up prec emax Hprec Hmax m (IZR z)) as Hr12.
  fold r1 r2 in Hr12.
  destruct (Rlt_bool_spec (Rabs r1) (bpow radix2 emax)) as [Hb1 | Hb1];
  destruct (Rlt_bool_spec (Rabs r2) (bpow radix2 emax)) as [Hb2 | Hb2].
  - destruct H1 as [Hr1 [Hf1 Hs1]], H2 as [Hr2 [Hf2 Hs2]].
    apply B2R_le_flt_le; try assumption; [rewrite Hr1, Hr2; exact Hr12 |].
    intros Hz1 Hsign1.
    destruct (Rle_lt_or_eq_dec _ _ Hr12) as [Hlt | Heq].
    + apply B2R_sign_pos; [exact Hf2 | rewrite Hr2; rewrite Hr1 in Hz1; unfold r1, r2 in *; lra].
    + rewrite Hs2; [reflexivity | rewrite Hr1 in Hz1; unfold r1, r2 in *; lra].
  - destruct H1 as [Hr1 [Hf1 _]].
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    rewrite H2. destruct (Rlt_bool_spec (IZR z) 0) as [Hneg | Hpos].
    + exfalso.
      pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
      assert (Hr2_le0 : (r2 <= 0)%R).
      { unfold r2. rewrite <- (round_0 radix2 (SpecFloat.fexp prec emax) (round_mode mode_UP)).
        apply round_le; [exact Hve | apply valid_rnd_round_mode | lra]. }
      unfold Rabs in Hb1, Hb2. destruct (Rcase_abs r1), (Rcase_abs r2); lra.
    + simpl. apply flt_le_pos_inf; try assumption. apply flt_is_finite_spec in Hf1; tauto.
  - destruct H2 as [Hr2 [Hf2 _]].
    assert (Hz_neg : (IZR z < 0)%R).
    { destruct (Rlt_le_dec (IZR z) 0) as [Hlt | Hge]; [exact Hlt |].
      pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
      assert (Hr1_ge0 : (0 <= r1)%R).
      { unfold r1. rewrite <- (round_0 radix2 (SpecFloat.fexp prec emax) (round_mode m)).
        apply round_le; [exact Hve | apply valid_rnd_round_mode | lra]. }
      unfold Rabs in Hb1, Hb2. destruct (Rcase_abs r1), (Rcase_abs r2); lra. }
    rewrite Rlt_bool_true in H1 by exact Hz_neg.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    rewrite H1. destruct (overflow_to_inf m true).
    + apply flt_neg_inf_le; try assumption. apply flt_is_finite_spec in Hf2; tauto.
    + apply flt_finite_bounds with (Hprec := Hprec) (Hmax := Hmax) in Hf2; tauto.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    rewrite H1, H2. destruct (Rlt_bool (IZR z) 0).
    + simpl. destruct (overflow_to_inf m true).
      * apply flt_neg_inf_le; try assumption. reflexivity.
      * apply flt_le_refl; try assumption. reflexivity.
    + simpl. apply flt_le_pos_inf; try assumption.
      destruct (overflow_to_inf m false); reflexivity.
Qed.

Definition cast_int_to_float_inexact_f64 (lo_opt hi_opt : option Z)
  : FvalSpec.fval 53 1024 :=
  let lo :=
    match lo_opt with
    | None => flt_neg_inf 53 1024
    | Some z => flt_of_Z 53 1024 f64_prec_gt_1 f64_prec_lt_emax mode_DN z
    end in
  let hi :=
    match hi_opt with
    | None => flt_pos_inf 53 1024
    | Some z => flt_of_Z 53 1024 f64_prec_gt_1 f64_prec_lt_emax mode_UP z
    end in
  FItv lo hi false.

Lemma cast_int_to_float_inexact_f64_wf : forall lo_opt hi_opt,
  (match lo_opt, hi_opt with
   | Some lo, Some hi => lo <= hi
   | _, _ => Logic.True
   end) ->
  FvalSpec.wf (cast_int_to_float_inexact_f64 lo_opt hi_opt).
Proof.
  intros [lo|] [hi|] Hle; unfold cast_int_to_float_inexact_f64, FvalSpec.wf.
  - eapply flt_le_trans; [apply f64_prec_gt_1 | apply f64_prec_lt_emax |
      apply flt_of_Z_mono; exact Hle |
      apply flt_of_Z_dn_le_mode].
  - apply flt_le_pos_inf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | apply flt_of_Z_is_not_nan].
  - apply flt_neg_inf_le; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | apply flt_of_Z_is_not_nan].
  - apply flt_neg_inf_le; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | reflexivity].
Qed.

Lemma cast_int_to_float_inexact_f64_sound : forall lo_opt hi_opt m z,
  (match lo_opt with None => Logic.True | Some lo => lo <= z end) ->
  (match hi_opt with None => Logic.True | Some hi => z <= hi end) ->
  FvalSpec.gamma (cast_int_to_float_inexact_f64 lo_opt hi_opt)
                 (flt_of_Z 53 1024 f64_prec_gt_1 f64_prec_lt_emax m z).
Proof.
  intros lo_opt hi_opt m z Hlo Hhi.
  unfold cast_int_to_float_inexact_f64, FvalSpec.gamma.
  rewrite flt_of_Z_is_not_nan. split.
  - destruct lo_opt as [lo|].
    + eapply flt_le_trans; [apply f64_prec_gt_1 | apply f64_prec_lt_emax |
        apply flt_of_Z_mono; exact Hlo | apply flt_of_Z_dn_le_mode].
    + apply flt_neg_inf_le; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | apply flt_of_Z_is_not_nan].
  - destruct hi_opt as [hi|].
    + eapply flt_le_trans; [apply f64_prec_gt_1 | apply f64_prec_lt_emax |
        apply flt_of_Z_mode_le_up | apply flt_of_Z_mono; exact Hhi].
    + apply flt_le_pos_inf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | apply flt_of_Z_is_not_nan].
Qed.

Definition iv_cast_int_to_float (fk : fkind_ext) (iv : ival) : ival :=
  let bounds :=
    match iv with
    | ISet [] => None
    | ISet _ | ITop _ =>
        match iv_to_itv_opt iv with
        | None => None
        | Some t => Some (t.(IvalSpec.min), t.(IvalSpec.max))
        end
    | IFloat32 _ | IFloat64 _ => Some (None, None)
    end in
  match bounds with
  | None => iv_bottom
  | Some (lo_opt, hi_opt) =>
      match fk with
      | FKSingle =>
          IFloat32 (FvalCast.cast_int_to_float 24 128 f32_prec_gt_1 f32_prec_lt_emax lo_opt hi_opt)
      | FKDouble =>
          IFloat64 (FvalCast.cast_int_to_float 53 1024 f64_prec_gt_1 f64_prec_lt_emax lo_opt hi_opt)
      | FKLongDouble | FKReal =>
          IFloat64 (cast_int_to_float_inexact_f64 lo_opt hi_opt)
      end
  end.

Theorem iv_cast_int_to_float_wf : forall sc fk iv,
  0 <= sc -> wf_ival sc iv -> wf_ival sc (iv_cast_int_to_float fk iv).
Proof.
  intros sc fk iv Hsc Hwf. unfold iv_cast_int_to_float.
  destruct iv as [[| x xs] | fv | fv | t].
  - apply iv_bottom_wf; exact Hsc.
  - destruct (iv_to_itv_opt (ISet (x :: xs))) as [u|] eqn:Ht; [| apply iv_bottom_wf; exact Hsc].
    pose proof (iv_to_itv_opt_wf sc (ISet (x :: xs)) u Hwf Ht) as [_ [_ [_ [_ Hord]]]].
    destruct fk; [apply FvalCast.cast_int_to_float_wf | apply FvalCast.cast_int_to_float_wf |
      apply cast_int_to_float_inexact_f64_wf | apply cast_int_to_float_inexact_f64_wf]; exact Hord.
  - destruct fk; [apply FvalCast.cast_int_to_float_wf | apply FvalCast.cast_int_to_float_wf |
      apply cast_int_to_float_inexact_f64_wf | apply cast_int_to_float_inexact_f64_wf]; exact I.
  - destruct fk; [apply FvalCast.cast_int_to_float_wf | apply FvalCast.cast_int_to_float_wf |
      apply cast_int_to_float_inexact_f64_wf | apply cast_int_to_float_inexact_f64_wf]; exact I.
  - destruct (iv_to_itv_opt (ITop t)) as [u|] eqn:Ht; [| apply iv_bottom_wf; exact Hsc].
    pose proof (iv_to_itv_opt_wf sc (ITop t) u Hwf Ht) as [_ [_ [_ [_ Hord]]]].
    destruct fk; [apply FvalCast.cast_int_to_float_wf | apply FvalCast.cast_int_to_float_wf |
      apply cast_int_to_float_inexact_f64_wf | apply cast_int_to_float_inexact_f64_wf]; exact Hord.
Qed.

Theorem iv_cast_int_to_float_sound_f32 : forall sc iv z,
  wf_ival sc iv -> gamma_ival_int iv z ->
  gamma_ival_f32 (iv_cast_int_to_float FKSingle iv) (flt_of_Z 24 128 f32_prec_gt_1 f32_prec_lt_emax mode_NE z).
Proof.
  intros sc iv z Hwf Hz.
  destruct (iv_to_itv_opt_sound sc iv z Hwf Hz) as [t [Ht [Hlo [Hhi _]]]].
  destruct iv as [[| x xs] | fv | fv | u]; unfold gamma_ival_int, gamma_ival in Hz; try contradiction;
    unfold iv_cast_int_to_float; rewrite Ht;
    apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem iv_cast_int_to_float_sound_f64 : forall sc iv z,
  wf_ival sc iv -> gamma_ival_int iv z ->
  gamma_ival_f64 (iv_cast_int_to_float FKDouble iv) (flt_of_Z 53 1024 f64_prec_gt_1 f64_prec_lt_emax mode_NE z).
Proof.
  intros sc iv z Hwf Hz.
  destruct (iv_to_itv_opt_sound sc iv z Hwf Hz) as [t [Ht [Hlo [Hhi _]]]].
  destruct iv as [[| x xs] | fv | fv | u]; unfold gamma_ival_int, gamma_ival in Hz; try contradiction;
    unfold iv_cast_int_to_float; rewrite Ht;
    apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem iv_cast_int_to_float_sound_inexact : forall sc fk iv m z,
  (fk = FKLongDouble \/ fk = FKReal) ->
  wf_ival sc iv -> gamma_ival_int iv z ->
  gamma_ival_f64 (iv_cast_int_to_float fk iv) (flt_of_Z 53 1024 f64_prec_gt_1 f64_prec_lt_emax m z).
Proof.
  intros sc fk iv m z [-> | ->] Hwf Hz;
    destruct (iv_to_itv_opt_sound sc iv z Hwf Hz) as [t [Ht [Hlo [Hhi _]]]];
    destruct iv as [[| x xs] | fv | fv | u]; unfold gamma_ival_int, gamma_ival in Hz; try contradiction;
    unfold iv_cast_int_to_float; rewrite Ht;
    apply cast_int_to_float_inexact_f64_sound; assumption.
Qed.

(** 5C. Inverse of float-to-int cast (pre-image under C99 truncation toward zero).
    Handles (-1.0, +1.0) including -0.0 mapping to 0, overflow, and empty pre-images.
    100% discrete (Closed under the global context)! *)

Definition trunc_preimage_lo (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (mn : option Z) : flt prec emax :=
  match mn with
  | None => flt_min_fin prec emax Hprec Hmax
  | Some a =>
      let cand :=
        if Z.ltb 0 a then flt_of_Z prec emax Hprec Hmax mode_UP a
        else flt_next prec emax Hprec Hmax (flt_of_Z prec emax Hprec Hmax mode_DN (a - 1)) in
      if flt_is_nan prec emax cand then flt_min_fin prec emax Hprec Hmax
      else
        match flt_trunc_to_Z prec emax (flt_prev prec emax Hprec Hmax cand) with
        | Some zp => if Z.ltb zp a then cand else flt_min_fin prec emax Hprec Hmax
        | None => flt_min_fin prec emax Hprec Hmax
        end
  end.

Definition trunc_preimage_hi (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (mx : option Z) : flt prec emax :=
  match mx with
  | None => flt_max_fin prec emax Hprec Hmax
  | Some b =>
      let cand :=
        if Z.ltb b 0 then flt_of_Z prec emax Hprec Hmax mode_DN b
        else flt_prev prec emax Hprec Hmax (flt_of_Z prec emax Hprec Hmax mode_UP (b + 1)) in
      if flt_is_nan prec emax cand then flt_max_fin prec emax Hprec Hmax
      else
        match flt_trunc_to_Z prec emax (flt_next prec emax Hprec Hmax cand) with
        | Some zn => if Z.ltb b zn then cand else flt_max_fin prec emax Hprec Hmax
        | None => flt_max_fin prec emax Hprec Hmax
        end
  end.

Definition trunc_preimage_fval (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (mn mx : option Z) : option (FvalSpec.fval prec emax) :=
  let lo := trunc_preimage_lo prec emax Hprec Hmax mn in
  let hi := trunc_preimage_hi prec emax Hprec Hmax mx in
  if flt_leb prec emax lo hi then Some (FItv lo hi false) else None.

Definition iv_cast_float_to_int_inverse (p : fprec) (iv : ival) : option ival :=
  match iv with
  | ISet [] => None
  | IFloat32 _ | IFloat64 _ =>
      match p with
      | Single => Some (IFloat32 (FvalSpec.top 24 128))
      | Double | Long_Double | Real => Some (IFloat64 (FvalSpec.top 53 1024))
      end
  | ISet _ | ITop _ =>
      match iv_to_itv_opt iv with
      | None => None
      | Some t =>
          match p with
          | Single =>
              match t.(IvalSpec.min), t.(IvalSpec.max) with
              | Some mn, Some mx =>
                  if Z.ltb (- Z.pow 2 24) mn && Z.ltb mx (Z.pow 2 24) then
                    match trunc_preimage_fval 24 128 f32_prec_gt_1 f32_prec_lt_emax (Some mn) (Some mx) with
                    | Some fv => Some (IFloat32 fv)
                    | None => Some (IFloat32 (FvalSpec.top 24 128))
                    end
                  else Some (IFloat32 (FvalSpec.top 24 128))
              | _, _ => Some (IFloat32 (FvalSpec.top 24 128))
              end
          | Double =>
              match t.(IvalSpec.min), t.(IvalSpec.max) with
              | Some mn, Some mx =>
                  if Z.ltb (- Z.pow 2 53) mn && Z.ltb mx (Z.pow 2 53) then
                    match trunc_preimage_fval 53 1024 f64_prec_gt_1 f64_prec_lt_emax (Some mn) (Some mx) with
                    | Some fv => Some (IFloat64 fv)
                    | None => Some (IFloat64 (FvalSpec.top 53 1024))
                    end
                  else Some (IFloat64 (FvalSpec.top 53 1024))
              | _, _ => Some (IFloat64 (FvalSpec.top 53 1024))
              end
          | Long_Double | Real => Some (IFloat64 (FvalSpec.top 53 1024))
          end
      end
  end.

Lemma trunc_preimage_lo_not_nan : forall prec emax Hprec Hmax mn,
  flt_is_nan prec emax (trunc_preimage_lo prec emax Hprec Hmax mn) = false.
Proof.
  intros prec emax Hprec Hmax [a|]; unfold trunc_preimage_lo; [| reflexivity].
  set (cand := if 0 <? a then flt_of_Z prec emax Hprec Hmax mode_UP a
               else flt_next prec emax Hprec Hmax (flt_of_Z prec emax Hprec Hmax mode_DN (a - 1))).
  destruct (flt_is_nan prec emax cand) eqn:Hn; [reflexivity |].
  destruct (flt_trunc_to_Z prec emax (flt_prev prec emax Hprec Hmax cand)) as [zp|]; [| reflexivity].
  destruct (zp <? a); [exact Hn | reflexivity].
Qed.

Lemma trunc_preimage_hi_not_nan : forall prec emax Hprec Hmax mx,
  flt_is_nan prec emax (trunc_preimage_hi prec emax Hprec Hmax mx) = false.
Proof.
  intros prec emax Hprec Hmax [b|]; unfold trunc_preimage_hi; [| reflexivity].
  set (cand := if b <? 0 then flt_of_Z prec emax Hprec Hmax mode_DN b
               else flt_prev prec emax Hprec Hmax (flt_of_Z prec emax Hprec Hmax mode_UP (b + 1))).
  destruct (flt_is_nan prec emax cand) eqn:Hn; [reflexivity |].
  destruct (flt_trunc_to_Z prec emax (flt_next prec emax Hprec Hmax cand)) as [zn|]; [| reflexivity].
  destruct (b <? zn); [exact Hn | reflexivity].
Qed.

Lemma trunc_preimage_lo_sound : forall prec emax Hprec Hmax mn (x : flt prec emax) z,
  flt_trunc_to_Z prec emax x = Some z ->
  IvalSpec.bound_le mn z ->
  flt_le (trunc_preimage_lo prec emax Hprec Hmax mn) x.
Proof.
  intros prec emax Hprec Hmax mn x z Htx Hlo.
  assert (Hfx : flt_is_finite prec emax x = true) by (apply flt_trunc_to_Z_finite_iff; exists z; exact Htx).
  assert (Hnx : flt_is_nan prec emax x = false) by (apply flt_is_finite_spec in Hfx; tauto).
  assert (Hmin_le : flt_le (flt_min_fin prec emax Hprec Hmax) x).
  { pose proof (proj1 (flt_finite_bounds prec emax Hprec Hmax x) Hfx) as [H1 _]. exact H1. }
  destruct mn as [a|]; unfold trunc_preimage_lo; [| exact Hmin_le].
  simpl in Hlo.
  set (cand := if 0 <? a then flt_of_Z prec emax Hprec Hmax mode_UP a
               else flt_next prec emax Hprec Hmax (flt_of_Z prec emax Hprec Hmax mode_DN (a - 1))).
  destruct (flt_is_nan prec emax cand) eqn:Hnc; [exact Hmin_le |].
  destruct (flt_trunc_to_Z prec emax (flt_prev prec emax Hprec Hmax cand)) as [zp|] eqn:Htp; [| exact Hmin_le].
  destruct (Z.ltb_spec zp a) as [Hlt | Hge]; [| exact Hmin_le].
  destruct (flt_le_total prec emax cand x Hprec Hmax Hnc Hnx) as [Hle | Hgt]; [exact Hle |].
  (* If x < cand, then x <= prev cand, so z <= zp < a, contradiction! *)
  destruct (Z.eq_dec (flt_rank prec emax x) (flt_rank prec emax cand)) as [Heq | Hne].
  - apply flt_rank_inj in Heq; try assumption. subst x. apply flt_le_refl; assumption.
  - exfalso.
    apply flt_le_rank_iff in Hgt; try assumption.
    assert (Hx_lt_c : flt_lt x cand).
    { apply flt_lt_rank_iff; try assumption. repeat split; try assumption; lia. }
    pose proof (flt_prev_adjacent prec emax Hprec Hmax cand x Hx_lt_c) as Hle_p.
    pose proof (flt_trunc_to_Z_mono prec emax x (flt_prev prec emax Hprec Hmax cand) z zp Hprec Hmax Hle_p Htx Htp).
    lia.
Qed.

Lemma trunc_preimage_hi_sound : forall prec emax Hprec Hmax mx (x : flt prec emax) z,
  flt_trunc_to_Z prec emax x = Some z ->
  IvalSpec.bound_ge mx z ->
  flt_le x (trunc_preimage_hi prec emax Hprec Hmax mx).
Proof.
  intros prec emax Hprec Hmax mx x z Htx Hhi.
  assert (Hfx : flt_is_finite prec emax x = true) by (apply flt_trunc_to_Z_finite_iff; exists z; exact Htx).
  assert (Hnx : flt_is_nan prec emax x = false) by (apply flt_is_finite_spec in Hfx; tauto).
  assert (Hle_max : flt_le x (flt_max_fin prec emax Hprec Hmax)).
  { pose proof (proj1 (flt_finite_bounds prec emax Hprec Hmax x) Hfx) as [_ H2]. exact H2. }
  destruct mx as [b|]; unfold trunc_preimage_hi; [| exact Hle_max].
  simpl in Hhi.
  set (cand := if b <? 0 then flt_of_Z prec emax Hprec Hmax mode_DN b
               else flt_prev prec emax Hprec Hmax (flt_of_Z prec emax Hprec Hmax mode_UP (b + 1))).
  destruct (flt_is_nan prec emax cand) eqn:Hnc; [exact Hle_max |].
  destruct (flt_trunc_to_Z prec emax (flt_next prec emax Hprec Hmax cand)) as [zn|] eqn:Htn; [| exact Hle_max].
  destruct (Z.ltb_spec b zn) as [Hlt | Hge]; [| exact Hle_max].
  destruct (flt_le_total prec emax x cand Hprec Hmax Hnx Hnc) as [Hle | Hgt]; [exact Hle |].
  destruct (Z.eq_dec (flt_rank prec emax cand) (flt_rank prec emax x)) as [Heq | Hne].
  - apply flt_rank_inj in Heq; try assumption. subst x. apply flt_le_refl; assumption.
  - exfalso.
    apply flt_le_rank_iff in Hgt; try assumption.
    assert (Hc_lt_x : flt_lt cand x).
    { apply flt_lt_rank_iff; try assumption. repeat split; try assumption; lia. }
    pose proof (flt_next_adjacent prec emax Hprec Hmax cand x Hc_lt_x) as Hn_le.
    pose proof (flt_trunc_to_Z_mono prec emax (flt_next prec emax Hprec Hmax cand) x zn z Hprec Hmax Hn_le Htn Htx).
    lia.
Qed.

Lemma trunc_preimage_fval_wf : forall prec emax Hprec Hmax mn mx fv,
  trunc_preimage_fval prec emax Hprec Hmax mn mx = Some fv ->
  FvalSpec.wf fv.
Proof.
  intros prec emax Hprec Hmax mn mx fv Heq. unfold trunc_preimage_fval in Heq.
  destruct (flt_leb prec emax _ _) eqn:Hle; [| discriminate].
  inversion Heq; subst.
  apply flt_leb_le;
    [exact Hprec | exact Hmax | apply trunc_preimage_lo_not_nan | apply trunc_preimage_hi_not_nan | exact Hle].
Qed.

Theorem iv_cast_float_to_int_inverse_wf : forall sc p iv res,
  iv_cast_float_to_int_inverse p iv = Some res -> wf_ival sc res.
Proof.
  intros sc p iv res Heq. unfold iv_cast_float_to_int_inverse in Heq.
  destruct iv as [[| x xs] | fv | fv | t]; try discriminate.
  - destruct (iv_to_itv_opt (ISet (x :: xs))) as [u|]; [| discriminate].
    destruct p; try (inversion Heq; subst; apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]);
    destruct (IvalSpec.min u) as [mn|], (IvalSpec.max u) as [mx|];
      try (inversion Heq; subst; apply FvalSpec.top_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax]);
      try (inversion Heq; subst; apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]).
    + destruct ((- Z.pow 2 24 <? mn) && (mx <? Z.pow 2 24));
        [destruct (trunc_preimage_fval 24 128 f32_prec_gt_1 f32_prec_lt_emax (Some mn) (Some mx)) as [fv'|] eqn:Htp;
         inversion Heq; subst;
         [eapply trunc_preimage_fval_wf; exact Htp
         | apply FvalSpec.top_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax]]
        | inversion Heq; subst; apply FvalSpec.top_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax]].
    + destruct ((- Z.pow 2 53 <? mn) && (mx <? Z.pow 2 53));
        [destruct (trunc_preimage_fval 53 1024 f64_prec_gt_1 f64_prec_lt_emax (Some mn) (Some mx)) as [fv'|] eqn:Htp;
         inversion Heq; subst;
         [eapply trunc_preimage_fval_wf; exact Htp
         | apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]]
        | inversion Heq; subst; apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]].
  - destruct p; inversion Heq; subst; apply FvalSpec.top_wf;
      try (apply f32_prec_gt_1); try (apply f32_prec_lt_emax);
      try (apply f64_prec_gt_1); try (apply f64_prec_lt_emax).
  - destruct p; inversion Heq; subst; apply FvalSpec.top_wf;
      try (apply f32_prec_gt_1); try (apply f32_prec_lt_emax);
      try (apply f64_prec_gt_1); try (apply f64_prec_lt_emax).
  - destruct (iv_to_itv_opt (ITop t)) as [u|]; [| discriminate].
    destruct p; try (inversion Heq; subst; apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]);
    destruct (IvalSpec.min u) as [mn|], (IvalSpec.max u) as [mx|];
      try (inversion Heq; subst; apply FvalSpec.top_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax]);
      try (inversion Heq; subst; apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]).
    + destruct ((- Z.pow 2 24 <? mn) && (mx <? Z.pow 2 24));
        [destruct (trunc_preimage_fval 24 128 f32_prec_gt_1 f32_prec_lt_emax (Some mn) (Some mx)) as [fv'|] eqn:Htp;
         inversion Heq; subst;
         [eapply trunc_preimage_fval_wf; exact Htp
         | apply FvalSpec.top_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax]]
        | inversion Heq; subst; apply FvalSpec.top_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax]].
    + destruct ((- Z.pow 2 53 <? mn) && (mx <? Z.pow 2 53));
        [destruct (trunc_preimage_fval 53 1024 f64_prec_gt_1 f64_prec_lt_emax (Some mn) (Some mx)) as [fv'|] eqn:Htp;
         inversion Heq; subst;
         [eapply trunc_preimage_fval_wf; exact Htp
         | apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]]
        | inversion Heq; subst; apply FvalSpec.top_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]].
Qed.

Lemma trunc_preimage_fval_sound : forall prec emax Hprec Hmax mn mx (f : flt prec emax) z,
  flt_trunc_to_Z prec emax f = Some z ->
  IvalSpec.bound_le mn z ->
  IvalSpec.bound_ge mx z ->
  exists fv, trunc_preimage_fval prec emax Hprec Hmax mn mx = Some fv /\ FvalSpec.gamma fv f.
Proof.
  intros prec emax Hprec Hmax mn mx f z Htf Hlo Hhi.
  unfold trunc_preimage_fval.
  pose proof (trunc_preimage_lo_sound prec emax Hprec Hmax mn f z Htf Hlo) as H1.
  pose proof (trunc_preimage_hi_sound prec emax Hprec Hmax mx f z Htf Hhi) as H2.
  pose proof (flt_le_trans prec emax _ _ _ Hprec Hmax H1 H2) as H12.
  assert (Hleb : flt_leb prec emax (trunc_preimage_lo prec emax Hprec Hmax mn)
                                   (trunc_preimage_hi prec emax Hprec Hmax mx) = true).
  { apply flt_leb_le;
      [exact Hprec | exact Hmax | apply trunc_preimage_lo_not_nan | apply trunc_preimage_hi_not_nan | exact H12]. }
  rewrite Hleb. eexists. split; [reflexivity |].
  assert (Hnf : flt_is_nan prec emax f = false).
  { assert (Hff : flt_is_finite prec emax f = true) by (apply flt_trunc_to_Z_finite_iff; exists z; exact Htf).
    apply flt_is_finite_spec in Hff. tauto. }
  unfold FvalSpec.gamma. rewrite Hnf. split; assumption.
Qed.

Theorem iv_cast_float_to_int_inverse_sound_f32 : forall sc iv f z,
  wf_ival sc iv ->
  flt_trunc_to_Z 24 128 f = Some z ->
  gamma_ival_int iv z ->
  exists res, iv_cast_float_to_int_inverse Single iv = Some res /\ gamma_ival_f32 res f.
Proof.
  intros sc iv f z Hwf Htf Hz.
  destruct (iv_to_itv_opt_sound sc iv z Hwf Hz) as [t [Ht [Hlo [Hhi _]]]].
  destruct iv as [[| x xs] | fv | fv | u]; unfold gamma_ival_int, gamma_ival in Hz; try contradiction;
    unfold iv_cast_float_to_int_inverse; rewrite Ht;
    destruct (IvalSpec.min t) as [mn|] eqn:Hmn, (IvalSpec.max t) as [mx|] eqn:Hmx;
      try (eexists; split; [reflexivity | apply FvalSpec.top_sound; [apply f32_prec_gt_1 | apply f32_prec_lt_emax]]);
      destruct ((- Z.pow 2 24 <? mn) && (mx <? Z.pow 2 24));
      try (eexists; split; [reflexivity | apply FvalSpec.top_sound; [apply f32_prec_gt_1 | apply f32_prec_lt_emax]]);
      (destruct (trunc_preimage_fval_sound 24 128 f32_prec_gt_1 f32_prec_lt_emax
                   (Some mn) (Some mx) f z Htf Hlo Hhi) as [fv' [Htp Hgf]];
       rewrite Htp; eexists; split; [reflexivity | exact Hgf]).
Qed.

Theorem iv_cast_float_to_int_inverse_sound_f64 : forall sc iv f z,
  wf_ival sc iv ->
  flt_trunc_to_Z 53 1024 f = Some z ->
  gamma_ival_int iv z ->
  exists res, iv_cast_float_to_int_inverse Double iv = Some res /\ gamma_ival_f64 res f.
Proof.
  intros sc iv f z Hwf Htf Hz.
  destruct (iv_to_itv_opt_sound sc iv z Hwf Hz) as [t [Ht [Hlo [Hhi _]]]].
  destruct iv as [[| x xs] | fv | fv | u]; unfold gamma_ival_int, gamma_ival in Hz; try contradiction;
    unfold iv_cast_float_to_int_inverse; rewrite Ht;
    destruct (IvalSpec.min t) as [mn|] eqn:Hmn, (IvalSpec.max t) as [mx|] eqn:Hmx;
      try (eexists; split; [reflexivity | apply FvalSpec.top_sound; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]]);
      destruct ((- Z.pow 2 53 <? mn) && (mx <? Z.pow 2 53));
      try (eexists; split; [reflexivity | apply FvalSpec.top_sound; [apply f64_prec_gt_1 | apply f64_prec_lt_emax]]);
      (destruct (trunc_preimage_fval_sound 53 1024 f64_prec_gt_1 f64_prec_lt_emax
                   (Some mn) (Some mx) f z Htf Hlo Hhi) as [fv' [Htp Hgf]];
       rewrite Htp; eexists; split; [reflexivity | exact Hgf]).
Qed.

(** 5D. Inverse of int-to-float cast (exact rounding-boundary pre-image under mode_NE,
    including ties-to-even near +-2^24 / +-2^53 and overflow thresholds). *)

Definition flt_floor_to_Z (prec emax : Z) (x : flt prec emax) : option Z :=
  match x with
  | B754_zero _ => Some 0
  | B754_finite s m e _ =>
      let mag := if Z.leb 0 e then Z.pos m * Z.pow 2 e
                 else Z.div (Z.pos m) (Z.pow 2 (- e)) in
      let has_frac := if Z.leb 0 e then false
                      else negb (Z.eqb (Z.modulo (Z.pos m) (Z.pow 2 (- e))) 0) in
      if s then Some (if has_frac then - mag - 1 else - mag)
      else Some mag
  | _ => None
  end.

Definition flt_ceil_to_Z (prec emax : Z) (x : flt prec emax) : option Z :=
  match x with
  | B754_zero _ => Some 0
  | B754_finite s m e _ =>
      let mag := if Z.leb 0 e then Z.pos m * Z.pow 2 e
                 else Z.div (Z.pos m) (Z.pow 2 (- e)) in
      let has_frac := if Z.leb 0 e then false
                      else negb (Z.eqb (Z.modulo (Z.pos m) (Z.pow 2 (- e))) 0) in
      if s then Some (- mag)
      else Some (if has_frac then mag + 1 else mag)
  | _ => None
  end.

Definition int_of_flt_preimage_lo (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (lo : flt prec emax) : option Z :=
  let cand_opt :=
    if flt_eqb prec emax lo (flt_neg_inf prec emax) then None
    else if flt_eqb prec emax lo (flt_pos_inf prec emax) then
      Some (Z.pow 2 emax - Z.pow 2 (emax - prec - 1))
    else
      match flt_floor_to_Z prec emax (flt_prev prec emax Hprec Hmax lo),
            flt_ceil_to_Z prec emax lo with
      | Some zp, Some zlo =>
          let cand :=
            if Z.leb zlo (zp + 1) then zlo
            else
              let mid := Z.div (zp + zlo) 2 in
              if flt_leb prec emax lo (flt_of_Z prec emax Hprec Hmax mode_NE mid)
              then mid else mid + 1 in
          Some cand
      | _, _ => None
      end in
  match cand_opt with
  | None => None
  | Some c =>
      if flt_ltb prec emax (flt_of_Z prec emax Hprec Hmax mode_NE (c - 1)) lo
      then Some c else None
  end.

Definition int_of_flt_preimage_hi (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (hi : flt prec emax) : option Z :=
  let cand_opt :=
    if flt_eqb prec emax hi (flt_pos_inf prec emax) then None
    else if flt_eqb prec emax hi (flt_neg_inf prec emax) then
      Some (- (Z.pow 2 emax - Z.pow 2 (emax - prec - 1)))
    else
      match flt_floor_to_Z prec emax hi,
            flt_ceil_to_Z prec emax (flt_next prec emax Hprec Hmax hi) with
      | Some zhi, Some zn =>
          let cand :=
            if Z.leb zn (zhi + 1) then zhi
            else
              let mid := Z.div (zhi + zn) 2 in
              if flt_leb prec emax (flt_of_Z prec emax Hprec Hmax mode_NE mid) hi
              then mid else mid - 1 in
          Some cand
      | _, _ => None
      end in
  match cand_opt with
  | None => None
  | Some c =>
      if flt_ltb prec emax hi (flt_of_Z prec emax Hprec Hmax mode_NE (c + 1))
      then Some c else None
  end.

Definition int_of_fval_preimage (sc : Z) (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (fv : FvalSpec.fval prec emax) : option ival :=
  match fv with
  | FNaN => None
  | FItv lo hi _ =>
      let exact_min := flt_of_Z prec emax Hprec Hmax mode_NE (- Z.pow 2 prec) in
      let exact_max := flt_of_Z prec emax Hprec Hmax mode_NE (Z.pow 2 prec) in
      if flt_ltb prec emax exact_min lo && flt_ltb prec emax hi exact_max then
        let mn := int_of_flt_preimage_lo prec emax Hprec Hmax lo in
        let mx := int_of_flt_preimage_hi prec emax Hprec Hmax hi in
        match mn, mx with
        | Some a, Some b =>
            if Z.ltb b a then None else Some (iv_inject_range sc mn mx)
        | _, _ => Some (iv_inject_range sc mn mx)
        end
      else Some iv_top
  end.

Definition iv_cast_int_to_float_inverse (sc : Z) (p : fprec) (iv : ival) : option ival :=
  match p, iv with
  | Single, IFloat32 fv => int_of_fval_preimage sc 24 128 f32_prec_gt_1 f32_prec_lt_emax fv
  | Double, IFloat64 fv => int_of_fval_preimage sc 53 1024 f64_prec_gt_1 f64_prec_lt_emax fv
  | _, ISet _ | _, ITop _ =>
      if iv_contains_zero iv then Some (iv_inject_singleton sc 0) else None
  | _, _ => None
  end.

Lemma int_of_flt_preimage_lo_sound : forall prec emax Hprec Hmax (lo : flt prec emax) z,
  flt_is_nan prec emax lo = false ->
  flt_le lo (flt_of_Z prec emax Hprec Hmax mode_NE z) ->
  IvalSpec.bound_le (int_of_flt_preimage_lo prec emax Hprec Hmax lo) z.
Proof.
  intros prec emax Hprec Hmax lo z Hnlo Hle.
  unfold int_of_flt_preimage_lo.
  destruct (if flt_eqb prec emax lo (flt_neg_inf prec emax) then None
            else if flt_eqb prec emax lo (flt_pos_inf prec emax) then
              Some (Z.pow 2 emax - Z.pow 2 (emax - prec - 1))
            else
              match flt_floor_to_Z prec emax (flt_prev prec emax Hprec Hmax lo),
                    flt_ceil_to_Z prec emax lo with
              | Some zp, Some zlo =>
                  let cand :=
                    if Z.leb zlo (zp + 1) then zlo
                    else
                      let mid := Z.div (zp + zlo) 2 in
                      if flt_leb prec emax lo (flt_of_Z prec emax Hprec Hmax mode_NE mid)
                      then mid else mid + 1 in
                  Some cand
              | _, _ => None
              end) as [c|]; [| exact I].
  destruct (flt_ltb prec emax (flt_of_Z prec emax Hprec Hmax mode_NE (c - 1)) lo) eqn:Hlt; [| exact I].
  simpl.
  apply flt_ltb_lt in Hlt; try assumption; [| apply flt_of_Z_is_not_nan].
  destruct (Z_le_gt_dec c z) as [Hcz | Hzc]; [exact Hcz |].
  exfalso.
  pose proof (flt_of_Z_mono prec emax Hprec Hmax mode_NE z (c - 1) ltac:(lia)) as Hm.
  pose proof (flt_le_trans prec emax _ _ _ Hprec Hmax Hle Hm) as Hlo_le.
  apply flt_le_rank_iff in Hlo_le; try assumption.
  apply flt_lt_rank_iff in Hlt; try assumption.
  lia.
Qed.

Lemma int_of_flt_preimage_hi_sound : forall prec emax Hprec Hmax (hi : flt prec emax) z,
  flt_is_nan prec emax hi = false ->
  flt_le (flt_of_Z prec emax Hprec Hmax mode_NE z) hi ->
  IvalSpec.bound_ge (int_of_flt_preimage_hi prec emax Hprec Hmax hi) z.
Proof.
  intros prec emax Hprec Hmax hi z Hnhi Hle.
  unfold int_of_flt_preimage_hi.
  destruct (if flt_eqb prec emax hi (flt_pos_inf prec emax) then None
            else if flt_eqb prec emax hi (flt_neg_inf prec emax) then
              Some (- (Z.pow 2 emax - Z.pow 2 (emax - prec - 1)))
            else
              match flt_floor_to_Z prec emax hi,
                    flt_ceil_to_Z prec emax (flt_next prec emax Hprec Hmax hi) with
              | Some zhi, Some zn =>
                  let cand :=
                    if Z.leb zn (zhi + 1) then zhi
                    else
                      let mid := Z.div (zhi + zn) 2 in
                      if flt_leb prec emax (flt_of_Z prec emax Hprec Hmax mode_NE mid) hi
                      then mid else mid - 1 in
                  Some cand
              | _, _ => None
              end) as [c|]; [| exact I].
  destruct (flt_ltb prec emax hi (flt_of_Z prec emax Hprec Hmax mode_NE (c + 1))) eqn:Hlt; [| exact I].
  simpl.
  apply flt_ltb_lt in Hlt; try assumption; [| apply flt_of_Z_is_not_nan].
  destruct (Z_le_gt_dec z c) as [Hzc | Hcz]; [exact Hzc |].
  exfalso.
  pose proof (flt_of_Z_mono prec emax Hprec Hmax mode_NE (c + 1) z ltac:(lia)) as Hm.
  pose proof (flt_le_trans prec emax _ _ _ Hprec Hmax Hm Hle) as Hc_le.
  apply flt_le_rank_iff in Hc_le; try assumption.
  apply flt_lt_rank_iff in Hlt; try assumption.
  lia.
Qed.

Theorem iv_cast_int_to_float_inverse_wf : forall sc p iv res,
  0 <= sc ->
  iv_cast_int_to_float_inverse sc p iv = Some res ->
  wf_ival sc res.
Proof.
  intros sc p iv res Hsc Heq.
  destruct p, iv as [s | fv | fv | t]; cbn [iv_cast_int_to_float_inverse iv_contains_zero] in Heq;
    try discriminate;
    try (destruct (is_mem 0 s); [inversion Heq; subst; apply iv_inject_singleton_wf | discriminate]);
    try (destruct (IvalSpec.mem 0 t); [inversion Heq; subst; apply iv_inject_singleton_wf | discriminate]).
  - destruct fv as [| lo hi hn]; [discriminate |].
    unfold int_of_fval_preimage in Heq.
    destruct (flt_ltb 24 128 _ lo && flt_ltb 24 128 hi _); [| inversion Heq; subst; apply iv_top_wf].
    destruct (int_of_flt_preimage_lo 24 128 f32_prec_gt_1 f32_prec_lt_emax lo) as [a|],
             (int_of_flt_preimage_hi 24 128 f32_prec_gt_1 f32_prec_lt_emax hi) as [b|].
    + destruct (b <? a); [discriminate | inversion Heq; subst; exact (iv_inject_range_wf sc (Some a) (Some b) Hsc)].
    + inversion Heq; subst; exact (iv_inject_range_wf sc (Some a) None Hsc).
    + inversion Heq; subst; exact (iv_inject_range_wf sc None (Some b) Hsc).
    + inversion Heq; subst; exact (iv_inject_range_wf sc None None Hsc).
  - destruct fv as [| lo hi hn]; [discriminate |].
    unfold int_of_fval_preimage in Heq.
    destruct (flt_ltb 53 1024 _ lo && flt_ltb 53 1024 hi _); [| inversion Heq; subst; apply iv_top_wf].
    destruct (int_of_flt_preimage_lo 53 1024 f64_prec_gt_1 f64_prec_lt_emax lo) as [a|],
             (int_of_flt_preimage_hi 53 1024 f64_prec_gt_1 f64_prec_lt_emax hi) as [b|].
    + destruct (b <? a); [discriminate | inversion Heq; subst; exact (iv_inject_range_wf sc (Some a) (Some b) Hsc)].
    + inversion Heq; subst; exact (iv_inject_range_wf sc (Some a) None Hsc).
    + inversion Heq; subst; exact (iv_inject_range_wf sc None (Some b) Hsc).
    + inversion Heq; subst; exact (iv_inject_range_wf sc None None Hsc).
Qed.

Lemma flt_of_Z_eq_pos_zero : forall prec emax Hprec Hmax z,
  flt_of_Z prec emax Hprec Hmax mode_NE z = flt_pos_zero prec emax -> z = 0.
Proof.
  intros prec emax Hprec Hmax z Heq.
  destruct (Z_lt_ge_dec z 0) as [Hneg | Hnn].
  - exfalso.
    pose proof (flt_of_Z_mono prec emax Hprec Hmax mode_NE z (-1) ltac:(lia)) as Hm.
    rewrite Heq in Hm.
    (* flt_of_Z mode_NE (-1) has negative sign *)
    pose proof (flt_of_Z_is_flocq_rounded prec emax Hprec Hmax mode_NE (-1)) as Hr.
    unfold is_flocq_rounded in Hr.
    assert (Hgf : generic_format radix2 (SpecFloat.fexp prec emax) (IZR (-1))).
    { replace (IZR (-1)) with (Ropp (bpow radix2 0)) by (simpl; lra).
      apply generic_format_opp, generic_format_bpow.
      unfold SpecFloat.fexp, FLT.FLT_exp, SpecFloat.emin. lia. }
    rewrite round_generic in Hr by (try apply valid_rnd_round_mode; exact Hgf).
    assert (Hbd : (Rabs (IZR (-1)) < bpow radix2 emax)%R).
    { rewrite Rabs_left by (simpl; lra). simpl.
      assert (H1 : (1 < bpow radix2 emax)%R).
      { change 1%R with (bpow radix2 0). apply bpow_lt. lia. }
      lra. }
    rewrite Rlt_bool_true in Hr by exact Hbd.
    destruct Hr as [Hr_eq [Hf_m1 _]].
    pose proof (flt_le_B2R prec emax (flt_pos_zero prec emax) _ Hprec Hmax eq_refl Hf_m1 Hm) as Hle_r.
    rewrite Hr_eq in Hle_r. simpl in Hle_r. lra.
  - destruct (Z_gt_le_dec z 0) as [Hpos | Hz0]; [| lia].
    exfalso.
    pose proof (flt_of_Z_mono prec emax Hprec Hmax mode_NE 1 z ltac:(lia)) as Hm.
    rewrite Heq in Hm.
    pose proof (flt_of_Z_is_flocq_rounded prec emax Hprec Hmax mode_NE 1) as Hr.
    unfold is_flocq_rounded in Hr.
    assert (Hgf : generic_format radix2 (SpecFloat.fexp prec emax) (IZR 1)).
    { replace (IZR 1) with (bpow radix2 0) by (simpl; lra).
      apply generic_format_bpow.
      unfold SpecFloat.fexp, FLT.FLT_exp, SpecFloat.emin. lia. }
    rewrite round_generic in Hr by (try apply valid_rnd_round_mode; exact Hgf).
    assert (Hbd : (Rabs (IZR 1) < bpow radix2 emax)%R).
    { rewrite Rabs_right by (simpl; lra). simpl.
      assert (H1 : (1 < bpow radix2 emax)%R).
      { change 1%R with (bpow radix2 0). apply bpow_lt. lia. }
      lra. }
    rewrite Rlt_bool_true in Hr by exact Hbd.
    destruct Hr as [Hr_eq [Hf_1 _]].
    pose proof (flt_le_B2R prec emax _ (flt_pos_zero prec emax) Hprec Hmax Hf_1 eq_refl Hm) as Hle_r.
    rewrite Hr_eq in Hle_r. simpl in Hle_r. lra.
Qed.

Theorem iv_cast_int_to_float_inverse_sound_f32 : forall sc iv z,
  wf_ival sc iv ->
  gamma_ival_f32 iv (flt_of_Z 24 128 f32_prec_gt_1 f32_prec_lt_emax mode_NE z) ->
  exists res, iv_cast_int_to_float_inverse sc Single iv = Some res /\ gamma_ival_int res z.
Proof.
  intros sc iv z Hwf Hgf.
  destruct iv as [s | fv | fv | t]; unfold gamma_ival_f32, gamma_ival in Hgf; try contradiction.
  - destruct Hgf as [H0 Hz0].
    apply flt_of_Z_eq_pos_zero in Hz0. subst z.
    destruct Hwf as [Hs _]. cbn [iv_cast_int_to_float_inverse iv_contains_zero].
    rewrite (proj2 (is_mem_iff 0 s Hs) H0).
    eexists. split; [reflexivity | apply iv_inject_singleton_sound; reflexivity].
  - destruct fv as [| lo hi hn].
    + unfold FvalSpec.gamma in Hgf. rewrite flt_of_Z_is_not_nan in Hgf. discriminate.
    + unfold FvalSpec.gamma in Hgf. rewrite flt_of_Z_is_not_nan in Hgf.
      destruct Hgf as [Hlo Hhi]. pose proof Hwf as [Hnlo [Hnhi _]].
      pose proof (int_of_flt_preimage_lo_sound 24 128 f32_prec_gt_1 f32_prec_lt_emax lo z Hnlo Hlo) as Hzlo.
      pose proof (int_of_flt_preimage_hi_sound 24 128 f32_prec_gt_1 f32_prec_lt_emax hi z Hnhi Hhi) as Hzhi.
      cbn [iv_cast_int_to_float_inverse]. unfold int_of_fval_preimage.
      destruct (flt_ltb 24 128 _ lo && flt_ltb 24 128 hi _);
        [| eexists; split; [reflexivity | apply iv_top_sound_int]].
      set (mn := int_of_flt_preimage_lo 24 128 f32_prec_gt_1 f32_prec_lt_emax lo) in *.
      set (mx := int_of_flt_preimage_hi 24 128 f32_prec_gt_1 f32_prec_lt_emax hi) in *.
      destruct mn as [a|], mx as [b|]; simpl in Hzlo, Hzhi.
      * rewrite (proj2 (Z.ltb_ge b a) ltac:(lia)).
        eexists. split; [reflexivity | apply iv_inject_range_sound; assumption].
      * eexists. split; [reflexivity | apply iv_inject_range_sound; assumption].
      * eexists. split; [reflexivity | apply iv_inject_range_sound; assumption].
      * eexists. split; [reflexivity | apply iv_inject_range_sound; assumption].
  - destruct Hgf as [H0 Hz0].
    apply flt_of_Z_eq_pos_zero in Hz0. subst z.
    cbn [iv_cast_int_to_float_inverse iv_contains_zero]. rewrite (proj2 (IvalSpec.mem_iff 0 t) H0).
    eexists. split; [reflexivity | apply iv_inject_singleton_sound; reflexivity].
Qed.

Theorem iv_cast_int_to_float_inverse_sound_f64 : forall sc iv z,
  wf_ival sc iv ->
  gamma_ival_f64 iv (flt_of_Z 53 1024 f64_prec_gt_1 f64_prec_lt_emax mode_NE z) ->
  exists res, iv_cast_int_to_float_inverse sc Double iv = Some res /\ gamma_ival_int res z.
Proof.
  intros sc iv z Hwf Hgf.
  destruct iv as [s | fv | fv | t]; unfold gamma_ival_f64, gamma_ival in Hgf; try contradiction.
  - destruct Hgf as [H0 Hz0].
    apply flt_of_Z_eq_pos_zero in Hz0. subst z.
    destruct Hwf as [Hs _]. cbn [iv_cast_int_to_float_inverse iv_contains_zero].
    rewrite (proj2 (is_mem_iff 0 s Hs) H0).
    eexists. split; [reflexivity | apply iv_inject_singleton_sound; reflexivity].
  - destruct fv as [| lo hi hn].
    + unfold FvalSpec.gamma in Hgf. rewrite flt_of_Z_is_not_nan in Hgf. discriminate.
    + unfold FvalSpec.gamma in Hgf. rewrite flt_of_Z_is_not_nan in Hgf.
      destruct Hgf as [Hlo Hhi]. pose proof Hwf as [Hnlo [Hnhi _]].
      pose proof (int_of_flt_preimage_lo_sound 53 1024 f64_prec_gt_1 f64_prec_lt_emax lo z Hnlo Hlo) as Hzlo.
      pose proof (int_of_flt_preimage_hi_sound 53 1024 f64_prec_gt_1 f64_prec_lt_emax hi z Hnhi Hhi) as Hzhi.
      cbn [iv_cast_int_to_float_inverse]. unfold int_of_fval_preimage.
      destruct (flt_ltb 53 1024 _ lo && flt_ltb 53 1024 hi _);
        [| eexists; split; [reflexivity | apply iv_top_sound_int]].
      set (mn := int_of_flt_preimage_lo 53 1024 f64_prec_gt_1 f64_prec_lt_emax lo) in *.
      set (mx := int_of_flt_preimage_hi 53 1024 f64_prec_gt_1 f64_prec_lt_emax hi) in *.
      destruct mn as [a|], mx as [b|]; simpl in Hzlo, Hzhi.
      * rewrite (proj2 (Z.ltb_ge b a) ltac:(lia)).
        eexists. split; [reflexivity | apply iv_inject_range_sound; assumption].
      * eexists. split; [reflexivity | apply iv_inject_range_sound; assumption].
      * eexists. split; [reflexivity | apply iv_inject_range_sound; assumption].
      * eexists. split; [reflexivity | apply iv_inject_range_sound; assumption].
  - destruct Hgf as [H0 Hz0].
    apply flt_of_Z_eq_pos_zero in Hz0. subst z.
    cbn [iv_cast_int_to_float_inverse iv_contains_zero]. rewrite (proj2 (IvalSpec.mem_iff 0 t) H0).
    eexists. split; [reflexivity | apply iv_inject_singleton_sound; reflexivity].
Qed.

Theorem iv_cast_float_to_int_top_sound : forall sc signed size z,
  gamma_ival_int (iv_cast_float_to_int sc signed size iv_top) z.
Proof.
  intros sc signed size z.
  replace (iv_cast_float_to_int sc signed size iv_top) with iv_top by reflexivity.
  apply iv_top_sound_int.
Qed.
