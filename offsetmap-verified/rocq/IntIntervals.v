From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import BitVal.
Import ListNotations.
Open Scope Z_scope.

(** Canonical finite-union integer interval domain mirroring Frama-C Int_Intervals. *)

Inductive int_intervals : Type :=
| IItvBot
| IItvTop
| IItvList (l : list (Z * Z)).

Fixpoint wf_itv_list_above (prev_hi : Z) (l : list (Z * Z)) : Prop :=
  match l with
  | [] => True
  | (lo, hi) :: tl => prev_hi + 1 < lo /\ lo <= hi /\ wf_itv_list_above hi tl
  end.

Definition wf_itv_list (l : list (Z * Z)) : Prop :=
  match l with
  | [] => True
  | (lo, hi) :: tl => lo <= hi /\ wf_itv_list_above hi tl
  end.

Definition wf_itvs (s : int_intervals) : Prop :=
  match s with
  | IItvBot => True
  | IItvTop => True
  | IItvList l => l <> [] /\ wf_itv_list l
  end.

Fixpoint in_itv_list (l : list (Z * Z)) (p : Z) : Prop :=
  match l with
  | [] => False
  | (lo, hi) :: tl => (lo <= p <= hi) \/ in_itv_list tl p
  end.

Definition gamma_itvs (s : int_intervals) (p : Z) : Prop :=
  match s with
  | IItvBot => False
  | IItvTop => True
  | IItvList l => in_itv_list l p
  end.

(** Helper lemmas on canonical interval lists. *)

Lemma wf_itv_list_above_weaken : forall p1 p2 l,
  p1 <= p2 -> wf_itv_list_above p2 l -> wf_itv_list_above p1 l.
Proof.
  intros p1 p2 [| [lo hi] tl] Hle Hwf; simpl in *; [exact I | lia || intuition lia].
Qed.

Lemma wf_itv_list_above_wf : forall prev_hi l,
  wf_itv_list_above prev_hi l -> wf_itv_list l.
Proof.
  intros prev_hi [| [lo hi] tl] Hwf; simpl in *; [exact I | tauto].
Qed.

Lemma in_itv_list_above_gt : forall prev_hi l p,
  wf_itv_list_above prev_hi l ->
  in_itv_list l p ->
  prev_hi + 1 < p.
Proof.
  intros prev_hi l. revert prev_hi.
  induction l as [| [lo hi] tl IH]; intros prev_hi p Hwf Hin; simpl in *.
  - contradiction.
  - destruct Hwf as (Hgap & Hle & Htl).
    destruct Hin as [Hcur | Hrec].
    + lia.
    + specialize (IH hi p Htl Hrec). lia.
Qed.

Lemma wf_itv_list_has_upper_bound : forall l,
  wf_itv_list l -> exists M, forall p, in_itv_list l p -> p <= M.
Proof.
  induction l as [| [lo hi] tl IH]; intro Hwf.
  - exists 0. intros p [].
  - destruct Hwf as (Hle & Htl).
    destruct (IH (wf_itv_list_above_wf hi tl Htl)) as [M HM].
    exists (Z.max hi M). intros p [Hcur | Hrec].
    + lia.
    + specialize (HM p Hrec). lia.
Qed.

Lemma wf_itv_list_nonempty_inhabited : forall l,
  l <> [] -> wf_itv_list l -> exists p, in_itv_list l p.
Proof.
  intros [| [lo hi] tl] Hne Hwf.
  - congruence.
  - destruct Hwf as (Hle & _). exists lo. simpl. left. lia.
Qed.

(** Basic constructors and predicates. *)

Definition itv_bottom : int_intervals := IItvBot.
Definition itv_top : int_intervals := IItvTop.

Definition itv_is_top (s : int_intervals) : bool :=
  match s with
  | IItvTop => true
  | _ => false
  end.

Definition itv_is_bottom (s : int_intervals) : bool :=
  match s with
  | IItvBot => true
  | _ => false
  end.

Fixpoint itv_list_mem (p : Z) (l : list (Z * Z)) : bool :=
  match l with
  | [] => false
  | (lo, hi) :: tl =>
      if (lo <=? p) && (p <=? hi) then true
      else if p <? lo then false
      else itv_list_mem p tl
  end.

Definition itv_mem (p : Z) (s : int_intervals) : bool :=
  match s with
  | IItvBot => false
  | IItvTop => true
  | IItvList l => itv_list_mem p l
  end.

Lemma itv_list_mem_iff : forall l p,
  wf_itv_list l -> (itv_list_mem p l = true <-> in_itv_list l p).
Proof.
  induction l as [| [lo hi] tl IH]; intros p Hwf; simpl.
  - split; [discriminate | contradiction].
  - destruct Hwf as (Hle & Htl).
    destruct ((lo <=? p) && (p <=? hi)) eqn:Hin.
    + apply andb_true_iff in Hin; destruct Hin as [H1 H2].
      apply Z.leb_le in H1; apply Z.leb_le in H2.
      split; [intros _; left; lia | intros _; reflexivity].
    + apply andb_false_iff in Hin.
      destruct (p <? lo) eqn:Hlt.
      * apply Z.ltb_lt in Hlt.
        split; [discriminate |].
        intros [Hcur | Hrec]; [lia |].
        pose proof (in_itv_list_above_gt hi tl p Htl Hrec). lia.
      * apply Z.ltb_ge in Hlt.
        rewrite IH by (apply wf_itv_list_above_wf with hi; exact Htl).
        split; [intro H; right; exact H |].
        intros [Hcur | Hrec]; [| exact Hrec].
        destruct Hin as [H1 | H2]; [apply Z.leb_gt in H1 | apply Z.leb_gt in H2]; lia.
Qed.

Theorem itv_bottom_wf : wf_itvs itv_bottom.
Proof. exact I. Qed.

Theorem itv_top_wf : wf_itvs itv_top.
Proof. exact I. Qed.

Theorem itv_is_top_iff : forall s,
  wf_itvs s -> (itv_is_top s = true <-> forall p, gamma_itvs s p).
Proof.
  intros [| | l] Hwf; simpl.
  - split; [discriminate | intro H; exfalso; exact (H 0)].
  - split; intros _ ; [intro p; exact I | reflexivity].
  - destruct Hwf as (_ & Hwl).
    split; [discriminate | intro Hall].
    destruct (wf_itv_list_has_upper_bound l Hwl) as [M HM].
    specialize (HM (M + 1) (Hall (M + 1))). lia.
Qed.

Theorem itv_is_bottom_iff : forall s,
  wf_itvs s -> (itv_is_bottom s = true <-> forall p, ~ gamma_itvs s p).
Proof.
  intros [| | l] Hwf; simpl.
  - split; [intros _ p H; exact H | intros _; reflexivity].
  - split; [discriminate | intro H; exfalso; exact (H 0 I)].
  - destruct Hwf as (Hne & Hwl).
    split; [discriminate | intro Hnone].
    destruct (wf_itv_list_nonempty_inhabited l Hne Hwl) as [p Hp].
    exfalso; exact (Hnone p Hp).
Qed.

Theorem itv_mem_iff : forall p s,
  wf_itvs s -> (itv_mem p s = true <-> gamma_itvs s p).
Proof.
  intros p [| | l] Hwf; simpl.
  - split; [discriminate | contradiction].
  - split; [intros _; exact I | intros _; reflexivity].
  - apply itv_list_mem_iff. exact (proj2 Hwf).
Qed.

(** Canonical interval insertion and list injection. *)

Fixpoint insert_itv (lo hi : Z) (l : list (Z * Z)) : list (Z * Z) :=
  match l with
  | [] => [(lo, hi)]
  | (a, b) :: tl =>
      if hi + 1 <? a then (lo, hi) :: (a, b) :: tl
      else if b + 1 <? lo then (a, b) :: insert_itv lo hi tl
      else insert_itv (Z.min lo a) (Z.max hi b) tl
  end.

Lemma insert_itv_nonempty : forall lo hi l, insert_itv lo hi l <> [].
Proof.
  intros lo hi l. revert lo hi.
  induction l as [| [a b] tl IH]; intros lo hi; simpl.
  - discriminate.
  - destruct (hi + 1 <? a); [discriminate|].
    destruct (b + 1 <? lo); [discriminate|].
    apply IH.
Qed.

Lemma insert_itv_wf_above : forall l prev_hi lo hi,
  prev_hi + 1 < lo -> lo <= hi ->
  wf_itv_list_above prev_hi l ->
  wf_itv_list_above prev_hi (insert_itv lo hi l).
Proof.
  induction l as [| [a b] tl IH]; intros prev_hi lo hi Hgap Hle Hwf; simpl in *.
  - repeat split; lia || exact I.
  - destruct Hwf as (Hga & Hab & Htl).
    destruct (hi + 1 <? a) eqn:H1.
    + apply Z.ltb_lt in H1. simpl. repeat split; try lia; exact Htl.
    + apply Z.ltb_ge in H1.
      destruct (b + 1 <? lo) eqn:H2.
      * apply Z.ltb_lt in H2. simpl.
        repeat split; try lia.
        apply IH; [lia | lia | exact Htl].
      * apply Z.ltb_ge in H2.
        apply IH; [lia | lia |].
        apply wf_itv_list_above_weaken with b; [lia | exact Htl].
Qed.

Lemma insert_itv_wf : forall lo hi l,
  lo <= hi -> wf_itv_list l -> wf_itv_list (insert_itv lo hi l).
Proof.
  intros lo hi [| [a b] tl] Hle Hwf.
  - simpl. split; [exact Hle | exact I].
  - destruct Hwf as (Hab & Htl).
    apply wf_itv_list_above_wf with (Z.min lo a - 2).
    apply insert_itv_wf_above; [lia | exact Hle |].
    simpl. repeat split; try lia; exact Htl.
Qed.

Lemma insert_itv_in_iff : forall l lo hi p,
  lo <= hi -> wf_itv_list l ->
  (in_itv_list (insert_itv lo hi l) p <-> (lo <= p <= hi) \/ in_itv_list l p).
Proof.
  induction l as [| [a b] tl IH]; intros lo hi p Hle Hwf; simpl in *.
  - tauto.
  - destruct Hwf as (Hab & Htl).
    destruct (hi + 1 <? a) eqn:H1.
    + simpl. tauto.
    + apply Z.ltb_ge in H1.
      destruct (b + 1 <? lo) eqn:H2.
      * simpl.
        rewrite IH by (try exact Hle; apply wf_itv_list_above_wf with b; exact Htl).
        tauto.
      * apply Z.ltb_ge in H2.
        rewrite IH by (try lia; apply wf_itv_list_above_wf with b; exact Htl).
        assert (Hmerge : Z.min lo a <= p <= Z.max hi b <-> (lo <= p <= hi) \/ (a <= p <= b)) by lia.
        tauto.
Qed.

Definition itv_inject_bounds (lo hi : Z) : int_intervals :=
  if lo <=? hi then IItvList [(lo, hi)] else IItvBot.

Theorem itv_inject_bounds_wf : forall lo hi, wf_itvs (itv_inject_bounds lo hi).
Proof.
  intros lo hi. unfold itv_inject_bounds.
  destruct (lo <=? hi) eqn:Hle.
  - apply Z.leb_le in Hle. split; [discriminate | simpl; split; [exact Hle | exact I]].
  - exact I.
Qed.

Theorem itv_inject_bounds_iff : forall lo hi p,
  gamma_itvs (itv_inject_bounds lo hi) p <-> lo <= p <= hi.
Proof.
  intros lo hi p. unfold itv_inject_bounds.
  destruct (lo <=? hi) eqn:Hle; simpl.
  - apply Z.leb_le in Hle. tauto.
  - apply Z.leb_gt in Hle. lia.
Qed.

Fixpoint inject_list_aux (l acc : list (Z * Z)) : list (Z * Z) :=
  match l with
  | [] => acc
  | (lo, hi) :: tl =>
      if lo <=? hi then inject_list_aux tl (insert_itv lo hi acc)
      else inject_list_aux tl acc
  end.

Definition itv_of_list (l : list (Z * Z)) : int_intervals :=
  match l with
  | [] => IItvBot
  | _ => IItvList l
  end.

Definition itv_inject_list (l : list (Z * Z)) : int_intervals :=
  itv_of_list (inject_list_aux l []).

Lemma inject_list_aux_wf : forall l acc,
  wf_itv_list acc -> wf_itv_list (inject_list_aux l acc).
Proof.
  induction l as [| [lo hi] tl IH]; intros acc Hwf; simpl.
  - exact Hwf.
  - destruct (lo <=? hi) eqn:Hle.
    + apply Z.leb_le in Hle. apply IH. apply insert_itv_wf; assumption.
    + apply IH. exact Hwf.
Qed.

Lemma inject_list_aux_in_iff : forall l acc p,
  wf_itv_list acc ->
  (in_itv_list (inject_list_aux l acc) p <-> in_itv_list l p \/ in_itv_list acc p).
Proof.
  induction l as [| [lo hi] tl IH]; intros acc p Hwf; simpl.
  - tauto.
  - destruct (lo <=? hi) eqn:Hle.
    + apply Z.leb_le in Hle.
      rewrite IH by (apply insert_itv_wf; assumption).
      rewrite insert_itv_in_iff by assumption.
      tauto.
    + apply Z.leb_gt in Hle.
      rewrite IH by exact Hwf.
      assert (~ (lo <= p <= hi)) by lia. tauto.
Qed.

Lemma itv_of_list_wf : forall l, wf_itv_list l -> wf_itvs (itv_of_list l).
Proof.
  intros [| x tl] Hwf; simpl.
  - exact I.
  - split; [discriminate | exact Hwf].
Qed.

Lemma itv_of_list_iff : forall l p,
  gamma_itvs (itv_of_list l) p <-> in_itv_list l p.
Proof.
  intros [| x tl] p; simpl; tauto.
Qed.

Theorem itv_inject_list_wf : forall l, wf_itvs (itv_inject_list l).
Proof.
  intro l. unfold itv_inject_list.
  apply itv_of_list_wf. apply inject_list_aux_wf. exact I.
Qed.

Theorem itv_inject_list_iff : forall l p,
  gamma_itvs (itv_inject_list l) p <-> in_itv_list l p.
Proof.
  intros l p. unfold itv_inject_list.
  rewrite itv_of_list_iff.
  rewrite inject_list_aux_in_iff by exact I.
  simpl. tauto.
Qed.

(** Inclusion check (sound and exact on canonical intervals). *)

Definition itv_contained_in_list (lo hi : Z) (l : list (Z * Z)) : bool :=
  existsb (fun '(a, b) => (a <=? lo) && (hi <=? b)) l.

Definition itv_list_included (l1 l2 : list (Z * Z)) : bool :=
  forallb (fun '(lo, hi) => itv_contained_in_list lo hi l2) l1.

Definition itv_is_included (s1 s2 : int_intervals) : bool :=
  match s1, s2 with
  | IItvBot, _ => true
  | _, IItvTop => true
  | IItvTop, _ => false
  | IItvList _, IItvBot => false
  | IItvList l1, IItvList l2 => itv_list_included l1 l2
  end.

Lemma itv_contained_in_list_sound : forall lo hi l,
  itv_contained_in_list lo hi l = true ->
  forall p, lo <= p <= hi -> in_itv_list l p.
Proof.
  intros lo hi l. induction l as [| [a b] tl IH]; intros H p Hp; simpl in *.
  - discriminate.
  - apply orb_true_iff in H. destruct H as [H | H].
    + apply andb_true_iff in H; destruct H as [H1 H2].
      apply Z.leb_le in H1; apply Z.leb_le in H2.
      left. lia.
    + right. apply IH; assumption.
Qed.

Lemma itv_contained_in_list_complete : forall l lo hi,
  wf_itv_list l -> lo <= hi ->
  (forall p, lo <= p <= hi -> in_itv_list l p) ->
  itv_contained_in_list lo hi l = true.
Proof.
  induction l as [| [a b] tl IH]; intros lo hi Hwf Hle Hsub; simpl in *.
  - exfalso. exact (Hsub lo (ltac:(lia))).
  - destruct Hwf as (Hab & Htl).
    destruct (Hsub lo (ltac:(lia))) as [Hlo | Htl_lo].
    + assert (Hhi : hi <= b).
      { destruct (Z_le_gt_dec hi b) as [| Hgt]; [exact l |].
        exfalso.
        destruct (Hsub (b + 1) (ltac:(lia))) as [Habs | Habs].
        - lia.
        - pose proof (in_itv_list_above_gt b tl (b + 1) Htl Habs). lia. }
      apply orb_true_iff. left.
      apply andb_true_iff. split; apply Z.leb_le; lia.
    + apply orb_true_iff. right.
      apply IH; [apply wf_itv_list_above_wf with b; exact Htl | exact Hle |].
      intros p Hp.
      pose proof (in_itv_list_above_gt b tl lo Htl Htl_lo).
      destruct (Hsub p Hp) as [Habs | Hrec]; [lia | exact Hrec].
Qed.

Theorem itv_is_included_iff : forall s1 s2,
  wf_itvs s1 -> wf_itvs s2 ->
  (itv_is_included s1 s2 = true <-> forall p, gamma_itvs s1 p -> gamma_itvs s2 p).
Proof.
  intros [| | l1] [| | l2] H1 H2; simpl.
  - split; [intros _ p [] | intros _; reflexivity].
  - split; [intros _ p [] | intros _; reflexivity].
  - split; [intros _ p [] | intros _; reflexivity].
  - split; [discriminate | intro H; exfalso; exact (H 0 I)].
  - split; [intros _ p _; exact I | intros _; reflexivity].
  - destruct H2 as (_ & Hwl2).
    split; [discriminate | intro Hall].
    destruct (wf_itv_list_has_upper_bound l2 Hwl2) as [M HM].
    specialize (HM (M + 1) (Hall (M + 1) I)). lia.
  - destruct H1 as (Hne1 & Hwl1).
    split; [discriminate | intro Hsub].
    destruct (wf_itv_list_nonempty_inhabited l1 Hne1 Hwl1) as [p Hp].
    exfalso; exact (Hsub p Hp).
  - split; [intros _ p _; exact I | intros _; reflexivity].
  - destruct H1 as (_ & Hwl1). destruct H2 as (_ & Hwl2).
    unfold itv_list_included.
    induction l1 as [| [lo hi] tl IH]; simpl in *.
    + split; [intros _ p [] | intros _; reflexivity].
    + destruct Hwl1 as (Hle & Htl).
      rewrite andb_true_iff.
      rewrite IH by (apply wf_itv_list_above_wf with hi; exact Htl).
      split.
      * intros [Hc Hrec] p [Hcur | Hin].
        -- apply (itv_contained_in_list_sound lo hi l2 Hc p Hcur).
        -- apply Hrec; exact Hin.
      * intro Hsub. split.
        -- apply itv_contained_in_list_complete; [exact Hwl2 | exact Hle |].
           intros p Hp. apply Hsub. left; exact Hp.
        -- intros p Hp. apply Hsub. right; exact Hp.
Qed.

(** Intersection test (sound and exact). *)

Definition itv_list_intersects (l1 l2 : list (Z * Z)) : bool :=
  existsb (fun '(a1, b1) =>
    existsb (fun '(a2, b2) => (a1 <=? b2) && (a2 <=? b1)) l2) l1.

Definition itv_intersects (s1 s2 : int_intervals) : bool :=
  match s1, s2 with
  | IItvBot, _ | _, IItvBot => false
  | IItvTop, _ | _, IItvTop => true
  | IItvList l1, IItvList l2 => itv_list_intersects l1 l2
  end.

Lemma itv_list_intersects_iff : forall l1 l2,
  wf_itv_list l1 -> wf_itv_list l2 ->
  (itv_list_intersects l1 l2 = true <-> exists p, in_itv_list l1 p /\ in_itv_list l2 p).
Proof.
  intros l1 l2 H1 H2. unfold itv_list_intersects.
  induction l1 as [| [a1 b1] tl1 IH1]; simpl in *.
  - split; [discriminate | intros [p [[] _]]].
  - destruct H1 as (Hle1 & Htl1).
    rewrite orb_true_iff.
    rewrite IH1 by (apply wf_itv_list_above_wf with b1; exact Htl1).
    assert (Hone : existsb (fun '(a2, b2) => (a1 <=? b2) && (a2 <=? b1)) l2 = true <->
                   exists p, (a1 <= p <= b1) /\ in_itv_list l2 p).
    { clear IH1 Htl1. induction l2 as [| [a2 b2] tl2 IH2]; simpl in *.
      - split; [discriminate | intros [p [_ []]]].
      - destruct H2 as (Hle2 & Htl2).
        rewrite orb_true_iff, andb_true_iff, !Z.leb_le.
        rewrite IH2 by (apply wf_itv_list_above_wf with b2; exact Htl2).
        split.
        + intros [[H12 H21] | [p [Hp1 Hp2]]].
          * exists (Z.max a1 a2). split; [lia | left; lia].
          * exists p. split; [exact Hp1 | right; exact Hp2].
        + intros [p [Hp1 [Hp2 | Hp2]]].
          * left. lia.
          * right. exists p. split; assumption. }
    rewrite Hone.
    split.
    + intros [[p [Hpa Hpb]] | [p [Hpa Hpb]]]; exists p; tauto.
    + intros [p [[Hpa | Hpa] Hpb]]; [left | right]; exists p; tauto.
Qed.

Theorem itv_intersects_iff : forall s1 s2,
  wf_itvs s1 -> wf_itvs s2 ->
  (itv_intersects s1 s2 = true <-> exists p, gamma_itvs s1 p /\ gamma_itvs s2 p).
Proof.
  intros [| | l1] [| | l2] H1 H2; simpl.
  - split; [discriminate | intros [p [[] _]]].
  - split; [discriminate | intros [p [[] _]]].
  - split; [discriminate | intros [p [[] _]]].
  - split; [discriminate | intros [p [_ []]]].
  - split; [intros _; exists 0; tauto | intros _; reflexivity].
  - destruct H2 as (Hne2 & Hwl2).
    split; [intros _; destruct (wf_itv_list_nonempty_inhabited l2 Hne2 Hwl2) as [p Hp]; exists p; tauto
           | intros _; reflexivity].
  - split; [discriminate | intros [p [_ []]]].
  - destruct H1 as (Hne1 & Hwl1).
    split; [intros _; destruct (wf_itv_list_nonempty_inhabited l1 Hne1 Hwl1) as [p Hp]; exists p; tauto
           | intros _; reflexivity].
  - apply itv_list_intersects_iff; [exact (proj2 H1) | exact (proj2 H2)].
Qed.

(** Join (exact union). *)

Fixpoint itv_list_union (l1 l2 : list (Z * Z)) : list (Z * Z) :=
  match l1 with
  | [] => l2
  | (lo, hi) :: tl => itv_list_union tl (insert_itv lo hi l2)
  end.

Lemma itv_list_union_wf : forall l1 l2,
  wf_itv_list l1 -> wf_itv_list l2 -> wf_itv_list (itv_list_union l1 l2).
Proof.
  induction l1 as [| [lo hi] tl IH]; intros l2 H1 H2; simpl in *.
  - exact H2.
  - destruct H1 as (Hle & Htl).
    apply IH; [apply wf_itv_list_above_wf with hi; exact Htl |].
    apply insert_itv_wf; assumption.
Qed.

Lemma itv_list_union_nonempty_r : forall l1 l2,
  l2 <> [] -> itv_list_union l1 l2 <> [].
Proof.
  induction l1 as [| [lo hi] tl IH]; intros l2 Hne; simpl.
  - exact Hne.
  - apply IH. apply insert_itv_nonempty.
Qed.

Lemma itv_list_union_in_iff : forall l1 l2 p,
  wf_itv_list l1 -> wf_itv_list l2 ->
  (in_itv_list (itv_list_union l1 l2) p <-> in_itv_list l1 p \/ in_itv_list l2 p).
Proof.
  induction l1 as [| [lo hi] tl IH]; intros l2 p H1 H2; simpl in *.
  - tauto.
  - destruct H1 as (Hle & Htl).
    rewrite IH by (first [apply wf_itv_list_above_wf with hi; exact Htl | apply insert_itv_wf; assumption]).
    rewrite insert_itv_in_iff by assumption.
    tauto.
Qed.

Definition itv_join (s1 s2 : int_intervals) : int_intervals :=
  match s1, s2 with
  | IItvBot, s | s, IItvBot => s
  | IItvTop, _ | _, IItvTop => IItvTop
  | IItvList l1, IItvList l2 => IItvList (itv_list_union l1 l2)
  end.

Theorem itv_join_wf : forall s1 s2,
  wf_itvs s1 -> wf_itvs s2 -> wf_itvs (itv_join s1 s2).
Proof.
  intros [| | l1] [| | l2] H1 H2; simpl in *; try exact I; try assumption.
  destruct H1 as (Hne1 & Hwl1). destruct H2 as (Hne2 & Hwl2).
  split.
  - apply itv_list_union_nonempty_r; exact Hne2.
  - apply itv_list_union_wf; assumption.
Qed.

Theorem itv_join_iff : forall s1 s2 p,
  wf_itvs s1 -> wf_itvs s2 ->
  (gamma_itvs (itv_join s1 s2) p <-> gamma_itvs s1 p \/ gamma_itvs s2 p).
Proof.
  intros [| | l1] [| | l2] p H1 H2; simpl in *; try tauto.
  apply itv_list_union_in_iff; [exact (proj2 H1) | exact (proj2 H2)].
Qed.

(** Narrow (exact intersection). *)

Fixpoint intersect_one (lo hi : Z) (l : list (Z * Z)) : list (Z * Z) :=
  match l with
  | [] => []
  | (a, b) :: tl =>
      let l' := Z.max lo a in
      let r' := Z.min hi b in
      if l' <=? r' then insert_itv l' r' (intersect_one lo hi tl)
      else intersect_one lo hi tl
  end.

Lemma intersect_one_wf : forall lo hi l, wf_itv_list (intersect_one lo hi l).
Proof.
  intros lo hi. induction l as [| [a b] tl IH]; simpl.
  - exact I.
  - destruct (Z.max lo a <=? Z.min hi b) eqn:Hle.
    + apply Z.leb_le in Hle. apply insert_itv_wf; assumption.
    + exact IH.
Qed.

Lemma intersect_one_in_iff : forall lo hi l p,
  (in_itv_list (intersect_one lo hi l) p <-> (lo <= p <= hi) /\ in_itv_list l p).
Proof.
  intros lo hi. induction l as [| [a b] tl IH]; intro p; simpl.
  - tauto.
  - destruct (Z.max lo a <=? Z.min hi b) eqn:Hle.
    + apply Z.leb_le in Hle.
      rewrite insert_itv_in_iff by (exact Hle || apply intersect_one_wf).
      rewrite IH.
      assert (Z.max lo a <= p <= Z.min hi b <-> (lo <= p <= hi) /\ (a <= p <= b)) by lia.
      tauto.
    + apply Z.leb_gt in Hle.
      rewrite IH.
      assert (~ ((lo <= p <= hi) /\ (a <= p <= b))) by lia.
      tauto.
Qed.

Fixpoint itv_list_inter (l1 l2 : list (Z * Z)) : list (Z * Z) :=
  match l1 with
  | [] => []
  | (lo, hi) :: tl => itv_list_union (intersect_one lo hi l2) (itv_list_inter tl l2)
  end.

Lemma itv_list_inter_wf : forall l1 l2, wf_itv_list (itv_list_inter l1 l2).
Proof.
  induction l1 as [| [lo hi] tl IH]; intro l2; simpl.
  - exact I.
  - apply itv_list_union_wf; [apply intersect_one_wf | apply IH].
Qed.

Lemma itv_list_inter_in_iff : forall l1 l2 p,
  (in_itv_list (itv_list_inter l1 l2) p <-> in_itv_list l1 p /\ in_itv_list l2 p).
Proof.
  induction l1 as [| [lo hi] tl IH]; intros l2 p; simpl.
  - tauto.
  - rewrite itv_list_union_in_iff by (apply intersect_one_wf || apply itv_list_inter_wf).
    rewrite intersect_one_in_iff, IH.
    tauto.
Qed.

Definition itv_narrow (s1 s2 : int_intervals) : int_intervals :=
  match s1, s2 with
  | IItvBot, _ | _, IItvBot => IItvBot
  | IItvTop, s | s, IItvTop => s
  | IItvList l1, IItvList l2 => itv_of_list (itv_list_inter l1 l2)
  end.

Theorem itv_narrow_wf : forall s1 s2,
  wf_itvs s1 -> wf_itvs s2 -> wf_itvs (itv_narrow s1 s2).
Proof.
  intros [| | l1] [| | l2] H1 H2; simpl in *; try exact I; try assumption.
  apply itv_of_list_wf. apply itv_list_inter_wf.
Qed.

Theorem itv_narrow_iff : forall s1 s2 p,
  wf_itvs s1 -> wf_itvs s2 ->
  (gamma_itvs (itv_narrow s1 s2) p <-> gamma_itvs s1 p /\ gamma_itvs s2 p).
Proof.
  intros [| | l1] [| | l2] p H1 H2; simpl in *; try tauto.
  rewrite itv_of_list_iff. apply itv_list_inter_in_iff.
Qed.

(** Difference (exact on finite interval sets; sound over-approximation for Top \ finite). *)

Fixpoint diff_one (a b : Z) (l : list (Z * Z)) : list (Z * Z) :=
  match l with
  | [] => []
  | (lo, hi) :: tl =>
      if (hi <? a) || (b <? lo) then (lo, hi) :: diff_one a b tl
      else
        let rest := diff_one a b tl in
        let with_right := if b <? hi then (b + 1, hi) :: rest else rest in
        if lo <? a then (lo, a - 1) :: with_right else with_right
  end.

Lemma diff_one_wf_above : forall l prev_hi a b,
  a <= b -> wf_itv_list_above prev_hi l -> wf_itv_list_above prev_hi (diff_one a b l).
Proof.
  induction l as [| [lo hi] tl IH]; intros prev_hi a b Hab Hwf; simpl in *.
  - exact I.
  - destruct Hwf as (Hgap & Hle & Htl).
    destruct ((hi <? a) || (b <? lo)) eqn:Hdisj.
    + simpl. repeat split; try lia. apply IH; assumption.
    + apply orb_false_iff in Hdisj; destruct Hdisj as [H1 H2].
      apply Z.ltb_ge in H1; apply Z.ltb_ge in H2.
      specialize (IH hi a b Hab Htl).
      destruct (lo <? a) eqn:Hla; destruct (b <? hi) eqn:Hbh; simpl.
      * apply Z.ltb_lt in Hla; apply Z.ltb_lt in Hbh.
        repeat split; try lia; exact IH.
      * apply Z.ltb_lt in Hla; apply Z.ltb_ge in Hbh.
        repeat split; try lia.
        apply wf_itv_list_above_weaken with hi; [lia | exact IH].
      * apply Z.ltb_ge in Hla; apply Z.ltb_lt in Hbh.
        repeat split; try lia; exact IH.
      * apply Z.ltb_ge in Hla; apply Z.ltb_ge in Hbh.
        apply wf_itv_list_above_weaken with hi; [lia | exact IH].
Qed.

Lemma diff_one_wf : forall a b l,
  a <= b -> wf_itv_list l -> wf_itv_list (diff_one a b l).
Proof.
  intros a b [| [lo hi] tl] Hab Hwf.
  - exact I.
  - destruct Hwf as (Hle & Htl).
    apply wf_itv_list_above_wf with (lo - 2).
    apply diff_one_wf_above; [exact Hab |].
    simpl. repeat split; try lia; exact Htl.
Qed.

Lemma diff_one_in_iff : forall a b l p,
  a <= b ->
  (in_itv_list (diff_one a b l) p <-> in_itv_list l p /\ ~ (a <= p <= b)).
Proof.
  intros a b l p Hab.
  induction l as [| [lo hi] tl IH]; simpl.
  - tauto.
  - destruct ((hi <? a) || (b <? lo)) eqn:Hdisj.
    + apply orb_true_iff in Hdisj.
      simpl. rewrite IH.
      assert (lo <= p <= hi -> ~ (a <= p <= b))
        by (destruct Hdisj as [H | H]; apply Z.ltb_lt in H; lia).
      tauto.
    + apply orb_false_iff in Hdisj; destruct Hdisj as [H1 H2].
      apply Z.ltb_ge in H1; apply Z.ltb_ge in H2.
      destruct (lo <? a) eqn:Hla; destruct (b <? hi) eqn:Hbh; simpl;
        try apply Z.ltb_lt in Hla; try apply Z.ltb_ge in Hla;
        try apply Z.ltb_lt in Hbh; try apply Z.ltb_ge in Hbh;
        rewrite IH.
      * assert ((lo <= p <= a - 1 \/ b + 1 <= p <= hi) <-> (lo <= p <= hi /\ ~ (a <= p <= b))) by lia. tauto.
      * assert ((lo <= p <= a - 1) <-> (lo <= p <= hi /\ ~ (a <= p <= b))) by lia. tauto.
      * assert ((b + 1 <= p <= hi) <-> (lo <= p <= hi /\ ~ (a <= p <= b))) by lia. tauto.
      * assert (~ (lo <= p <= hi /\ ~ (a <= p <= b))) by lia. tauto.
Qed.

Fixpoint itv_list_diff (l1 l2 : list (Z * Z)) : list (Z * Z) :=
  match l2 with
  | [] => l1
  | (a, b) :: tl => itv_list_diff (diff_one a b l1) tl
  end.

Lemma itv_list_diff_wf : forall l2 l1,
  wf_itv_list l1 -> wf_itv_list l2 -> wf_itv_list (itv_list_diff l1 l2).
Proof.
  induction l2 as [| [a b] tl IH]; intros l1 H1 H2; simpl in *.
  - exact H1.
  - destruct H2 as (Hab & Htl).
    apply IH; [apply diff_one_wf; assumption | apply wf_itv_list_above_wf with b; exact Htl].
Qed.

Lemma itv_list_diff_in_iff : forall l2 l1 p,
  wf_itv_list l2 ->
  (in_itv_list (itv_list_diff l1 l2) p <-> in_itv_list l1 p /\ ~ in_itv_list l2 p).
Proof.
  induction l2 as [| [a b] tl IH]; intros l1 p H2; simpl in *.
  - tauto.
  - destruct H2 as (Hab & Htl).
    rewrite IH by (apply wf_itv_list_above_wf with b; exact Htl).
    rewrite diff_one_in_iff by exact Hab.
    tauto.
Qed.

Definition itv_diff (s1 s2 : int_intervals) : int_intervals :=
  match s1, s2 with
  | IItvBot, _ => IItvBot
  | _, IItvTop => IItvBot
  | s, IItvBot => s
  | IItvTop, IItvList _ => IItvTop
  | IItvList l1, IItvList l2 => itv_of_list (itv_list_diff l1 l2)
  end.

Theorem itv_diff_wf : forall s1 s2,
  wf_itvs s1 -> wf_itvs s2 -> wf_itvs (itv_diff s1 s2).
Proof.
  intros [| | l1] [| | l2] H1 H2; simpl in *; try exact I; try assumption.
  apply itv_of_list_wf. apply itv_list_diff_wf; [exact (proj2 H1) | exact (proj2 H2)].
Qed.

Theorem itv_diff_sound : forall s1 s2 p,
  wf_itvs s1 -> wf_itvs s2 ->
  gamma_itvs s1 p -> ~ gamma_itvs s2 p ->
  gamma_itvs (itv_diff s1 s2) p.
Proof.
  intros [| | l1] [| | l2] p H1 H2 Hp1 Hp2; simpl in *; try tauto.
  rewrite itv_of_list_iff.
  rewrite itv_list_diff_in_iff by exact (proj2 H2).
  tauto.
Qed.

Theorem itv_diff_finite_iff : forall l1 l2 p,
  wf_itvs (IItvList l1) -> wf_itvs (IItvList l2) ->
  (gamma_itvs (itv_diff (IItvList l1) (IItvList l2)) p <->
   gamma_itvs (IItvList l1) p /\ ~ gamma_itvs (IItvList l2) p).
Proof.
  intros l1 l2 p H1 H2. simpl.
  rewrite itv_of_list_iff.
  apply itv_list_diff_in_iff. exact (proj2 H2).
Qed.

(** Project single contiguous interval. *)

Definition itv_project_singleton (s : int_intervals) : option (Z * Z) :=
  match s with
  | IItvList [(lo, hi)] => Some (lo, hi)
  | _ => None
  end.

Theorem itv_project_singleton_spec : forall s lo hi,
  wf_itvs s ->
  itv_project_singleton s = Some (lo, hi) ->
  lo <= hi /\ forall p, gamma_itvs s p <-> lo <= p <= hi.
Proof.
  intros [| | [| [a b] [| x xs]]] lo hi Hwf Hproj; simpl in *; try discriminate.
  inversion Hproj; subst.
  destruct Hwf as (_ & Hle & _).
  split; [exact Hle | intro p; tauto].
Qed.

(** Conversion from congruence interval + access size (over- and under-approximations). *)

Definition itv_enum_limit : Z := 64.

Fixpoint enum_strided (cur step sz : Z) (n : nat) : list (Z * Z) :=
  match n with
  | O => [(cur, cur + sz - 1)]
  | S n' => (cur, cur + sz - 1) :: enum_strided (cur + step) step sz n'
  end.

Lemma enum_strided_nonempty : forall cur step sz n,
  enum_strided cur step sz n <> [].
Proof.
  intros cur step sz [| n']; discriminate.
Qed.

Lemma enum_strided_wf_above : forall n cur step sz prev_hi,
  0 < sz -> sz < step -> prev_hi + 1 < cur ->
  wf_itv_list_above prev_hi (enum_strided cur step sz n).
Proof.
  induction n as [| n' IH]; intros cur step sz prev_hi Hsz Hst Hgap; simpl.
  - repeat split; lia || exact I.
  - repeat split; try lia.
    apply IH; lia.
Qed.

Lemma enum_strided_wf : forall n cur step sz,
  0 < sz -> sz < step -> wf_itv_list (enum_strided cur step sz n).
Proof.
  intros n cur step sz Hsz Hst.
  apply wf_itv_list_above_wf with (cur - 2).
  apply enum_strided_wf_above; lia.
Qed.

Lemma enum_strided_in_iff : forall n cur step sz p,
  in_itv_list (enum_strided cur step sz n) p <->
  exists k, 0 <= k <= Z.of_nat n /\ cur + k * step <= p < cur + k * step + sz.
Proof.
  induction n as [| n' IH]; intros cur step sz p; simpl.
  - split.
    + intros [H | []]. exists 0. split; lia.
    + intros [k [Hk Hp]]. left. assert (k = 0) by lia. subst. lia.
  - rewrite IH. split.
    + intros [Hcur | [k [Hk Hp]]].
      * exists 0. split; lia.
      * exists (k + 1). split; [lia |].
        replace (cur + (k + 1) * step) with (cur + step + k * step) by lia.
        exact Hp.
    + intros [k [Hk Hp]].
      destruct (Z.eq_dec k 0) as [-> | Hnz].
      * left. lia.
      * right. exists (k - 1). split; [lia |].
        replace (cur + step + (k - 1) * step) with (cur + k * step) by lia.
        exact Hp.
Qed.

Definition itv_from_ival_size (iv : ival_in) (size : Z) : int_intervals :=
  if size <=? 0 then IItvBot
  else
    match iv with
    | IBot => IItvBot
    | IRange (Some lo) (Some hi) _ modu =>
        if modu <=? size then IItvList [(lo, hi + size - 1)]
        else
          let count := (hi - lo) / modu in
          if count <=? itv_enum_limit then
            IItvList (enum_strided lo modu size (Z.to_nat count))
          else
            IItvList [(lo, hi + size - 1)]
    | IRange _ _ _ _ => IItvTop
    end.

Definition itv_from_ival_size_under (iv : ival_in) (size : Z) : int_intervals :=
  if size <=? 0 then IItvBot
  else
    match iv with
    | IBot => IItvBot
    | IRange (Some lo) (Some hi) _ modu =>
        if modu <=? size then IItvList [(lo, hi + size - 1)]
        else
          let count := (hi - lo) / modu in
          if count <=? itv_enum_limit then
            IItvList (enum_strided lo modu size (Z.to_nat count))
          else
            IItvBot
    | IRange _ _ _ _ => IItvBot
    end.

Theorem itv_from_ival_size_wf : forall iv size,
  wf_ival_in iv -> wf_itvs (itv_from_ival_size iv size).
Proof.
  intros iv size Hwf. unfold itv_from_ival_size.
  destruct (size <=? 0) eqn:Hsz; [exact I |].
  apply Z.leb_gt in Hsz.
  destruct iv as [| [lo|] [hi|] rem modu]; simpl in *; try exact I.
  destruct Hwf as (Hm & Hr & Hlo & Hhi & Hle).
  destruct (modu <=? size) eqn:Hms.
  - split; [discriminate | simpl; split; [lia | exact I]].
  - apply Z.leb_gt in Hms.
    destruct (((hi - lo) / modu) <=? itv_enum_limit).
    + split; [apply enum_strided_nonempty | apply enum_strided_wf; lia].
    + split; [discriminate | simpl; split; [lia | exact I]].
Qed.

Theorem itv_from_ival_size_under_wf : forall iv size,
  wf_ival_in iv -> wf_itvs (itv_from_ival_size_under iv size).
Proof.
  intros iv size Hwf. unfold itv_from_ival_size_under.
  destruct (size <=? 0) eqn:Hsz; [exact I |].
  apply Z.leb_gt in Hsz.
  destruct iv as [| [lo|] [hi|] rem modu]; simpl in *; try exact I.
  destruct Hwf as (Hm & Hr & Hlo & Hhi & Hle).
  destruct (modu <=? size) eqn:Hms.
  - split; [discriminate | simpl; split; [lia | exact I]].
  - apply Z.leb_gt in Hms.
    destruct (((hi - lo) / modu) <=? itv_enum_limit); [| exact I].
    split; [apply enum_strided_nonempty | apply enum_strided_wf; lia].
Qed.

Lemma cong_diff_exact_div : forall lo x rem modu,
  0 < modu -> lo mod modu = rem -> x mod modu = rem ->
  x = lo + ((x - lo) / modu) * modu.
Proof.
  intros lo x rem modu Hm Hlo Hx.
  assert (Hmod : (x - lo) mod modu = 0).
  { rewrite Zminus_mod, Hx, Hlo. replace (rem - rem) with 0 by lia. apply Z.mod_0_l; lia. }
  pose proof (Z.div_mod (x - lo) modu (ltac:(lia))) as Hdm.
  lia.
Qed.

Theorem itv_from_ival_size_sound : forall iv size o p,
  wf_ival_in iv ->
  gamma_ival_in iv o ->
  o <= p < o + size ->
  gamma_itvs (itv_from_ival_size iv size) p.
Proof.
  intros iv size o p Hwf Ho Hp.
  unfold itv_from_ival_size.
  destruct (size <=? 0) eqn:Hsz; [apply Z.leb_le in Hsz; lia |].
  apply Z.leb_gt in Hsz.
  destruct iv as [| [lo|] [hi|] rem modu]; simpl in *; try contradiction; try exact I.
  destruct Hwf as (Hm & Hr & Hlo & Hhi & Hle).
  destruct Ho as (Hlo_o & Ho_hi & Ho_mod).
  destruct (modu <=? size) eqn:Hms.
  - simpl. left. lia.
  - apply Z.leb_gt in Hms.
    destruct (((hi - lo) / modu) <=? itv_enum_limit) eqn:Hcnt.
    + simpl. rewrite enum_strided_in_iff.
      set (k := (o - lo) / modu).
      assert (Ho_eq : o = lo + k * modu) by (apply cong_diff_exact_div with rem; assumption).
      assert (Hhi_eq : hi = lo + ((hi - lo) / modu) * modu) by (apply cong_diff_exact_div with rem; assumption).
      assert (Hk0 : 0 <= k) by (apply Z.div_pos; lia).
      assert (Hkh : k <= (hi - lo) / modu) by (apply Z.div_le_mono; lia).
      exists k. rewrite Z2Nat.id by (apply Z.div_pos; lia).
      split; [lia | lia].
    + simpl. left. lia.
Qed.

Theorem itv_from_ival_size_under_sound : forall iv size p,
  wf_ival_in iv ->
  gamma_itvs (itv_from_ival_size_under iv size) p ->
  exists o, gamma_ival_in iv o /\ o <= p < o + size.
Proof.
  intros iv size p Hwf Hp.
  unfold itv_from_ival_size_under in Hp.
  destruct (size <=? 0) eqn:Hsz; [simpl in Hp; contradiction |].
  apply Z.leb_gt in Hsz.
  destruct iv as [| [lo|] [hi|] rem modu]; simpl in *; try contradiction.
  destruct Hwf as (Hm & Hr & Hlo & Hhi & Hle).
  destruct (modu <=? size) eqn:Hms.
  - apply Z.leb_le in Hms.
    simpl in Hp. destruct Hp as [Hp | []].
    set (r := round_down_mod p rem modu).
    assert (Hr_le : r <= p) by (apply round_down_mod_le; exact Hm).
    assert (Hr_gt : p - modu < r) by (apply round_down_mod_gt; exact Hm).
    assert (Hr_mod : r mod modu = rem) by (apply round_down_mod_mod; assumption).
    assert (Hlo_r : lo <= r) by (apply round_down_mod_greatest; lia || assumption).
    destruct (Z_le_gt_dec r hi) as [Hr_hi | Hr_hi].
    + exists r. repeat split; try lia; exact Hr_mod.
    + exists hi. repeat split; try lia; exact Hhi.
  - apply Z.leb_gt in Hms.
    destruct (((hi - lo) / modu) <=? itv_enum_limit) eqn:Hcnt; [| contradiction].
    simpl in Hp. rewrite enum_strided_in_iff in Hp.
    destruct Hp as [k [Hk Hpk]].
    rewrite Z2Nat.id in Hk by (apply Z.div_pos; lia).
    assert (Hhi_eq : hi = lo + ((hi - lo) / modu) * modu) by (apply cong_diff_exact_div with rem; assumption).
    exists (lo + k * modu).
    repeat split; try lia.
    + nia.
    + rewrite Z.mod_add by lia. exact Hlo.
Qed.
