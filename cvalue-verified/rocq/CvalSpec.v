From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec IvalLattice.
From FvalVerified Require Import FvalFloat FvalSpec.
From CvalueVerified Require Import CvalTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** CvalSpec.v: Base sets, canonical sorted maps, and Cvalue.V constructors,  *)
(** predicates, and base transformations with full soundness proofs.          *)
(** ========================================================================= *)

(** ========================================================================= *)
(** Part 1: Sorted strictly ascending integer list primitives                 *)
(** ========================================================================= *)

Fixpoint sorted_mem_b (x : Z) (l : list Z) : bool :=
  match l with
  | [] => false
  | y :: ys =>
      if Z.eqb x y then true
      else if Z.ltb x y then false
      else sorted_mem_b x ys
  end.

Fixpoint sorted_insert (x : Z) (l : list Z) : list Z :=
  match l with
  | [] => [x]
  | y :: ys =>
      if Z.ltb x y then x :: y :: ys
      else if Z.eqb x y then y :: ys
      else y :: sorted_insert x ys
  end.

Fixpoint sorted_remove (x : Z) (l : list Z) : list Z :=
  match l with
  | [] => []
  | y :: ys =>
      if Z.ltb x y then y :: ys
      else if Z.eqb x y then ys
      else y :: sorted_remove x ys
  end.

Fixpoint sorted_union (l1 l2 : list Z) : list Z :=
  match l1 with
  | [] => l2
  | x :: xs =>
      (fix aux (l2 : list Z) : list Z :=
        match l2 with
        | [] => x :: xs
        | y :: ys =>
            if Z.ltb x y then x :: sorted_union xs (y :: ys)
            else if Z.eqb x y then x :: sorted_union xs ys
            else y :: aux ys
        end) l2
  end.

Fixpoint sorted_inter (l1 l2 : list Z) : list Z :=
  match l1 with
  | [] => []
  | x :: xs =>
      (fix aux (l2 : list Z) : list Z :=
        match l2 with
        | [] => []
        | y :: ys =>
            if Z.ltb x y then sorted_inter xs (y :: ys)
            else if Z.eqb x y then x :: sorted_inter xs ys
            else aux ys
        end) l2
  end.

Fixpoint sorted_subset_b (l1 l2 : list Z) : bool :=
  match l1 with
  | [] => true
  | x :: xs =>
      (fix aux (l2 : list Z) : bool :=
        match l2 with
        | [] => false
        | y :: ys =>
            if Z.ltb x y then false
            else if Z.eqb x y then sorted_subset_b xs ys
            else aux ys
        end) l2
  end.

Lemma sorted_strict_cons_iff : forall x xs,
  sorted_strict (x :: xs) <->
  (sorted_strict xs /\ forall z, In z xs -> x < z).
Proof.
  intros x xs. split.
  - intro H. split.
    + eapply sorted_strict_tail; eauto.
    + intros z Hz. eapply sorted_strict_hd_lt; eauto.
  - intros [Hsort Hlt].
    destruct xs as [| y ys]; simpl; [exact I |].
    split; [apply Hlt; left; reflexivity | exact Hsort].
Qed.

Lemma sorted_mem_b_iff : forall x l,
  sorted_strict l ->
  sorted_mem_b x l = true <-> In x l.
Proof.
  intros x l. induction l as [| y ys IH]; intros Hsort; simpl.
  - split; [discriminate | contradiction].
  - rewrite sorted_strict_cons_iff in Hsort. destruct Hsort as [Hys Hlt].
    destruct (Z.eqb_spec x y) as [Heq | Hne].
    + subst. split; [intros _; left; reflexivity | intros _; reflexivity].
    + destruct (Z.ltb_spec x y) as [Hxy | Hge].
      * split; [discriminate | intros [Heq | Hin]].
        -- lia.
        -- specialize (Hlt x Hin). lia.
      * rewrite IH by exact Hys.
        split; [intro Hin; right; exact Hin | intros [Heq | Hin]; [lia | exact Hin]].
Qed.

Lemma sorted_insert_In : forall x l z,
  In z (sorted_insert x l) <-> z = x \/ In z l.
Proof.
  intros x l. induction l as [| y ys IH]; intros z; simpl.
  - split; intros [H | H]; try contradiction; left; congruence.
  - destruct (Z.ltb_spec x y) as [Hxy | Hge]; simpl.
    + split; [intros [-> | H]; [left; reflexivity | right; exact H]
             | intros [-> | H]; [left; reflexivity | right; exact H]].
    + destruct (Z.eqb_spec x y) as [Heq | Hne]; simpl.
      * subst. split; [intros [-> | H]; [left; reflexivity | right; right; exact H]
                      | intros [-> | [-> | H]]; [left; reflexivity | left; reflexivity | right; exact H]].
      * rewrite IH. tauto.
Qed.

Lemma sorted_insert_sorted : forall x l,
  sorted_strict l -> sorted_strict (sorted_insert x l).
Proof.
  intros x l. induction l as [| y ys IH]; intros Hsort; simpl.
  - exact I.
  - rewrite sorted_strict_cons_iff in Hsort. destruct Hsort as [Hys Hlt].
    destruct (Z.ltb_spec x y) as [Hxy | Hge].
    + rewrite sorted_strict_cons_iff. split.
      * rewrite sorted_strict_cons_iff. split; assumption.
      * intros z [Heq | Hin]; [lia | specialize (Hlt z Hin); lia].
    + destruct (Z.eqb_spec x y) as [Heq | Hne].
      * rewrite sorted_strict_cons_iff. split; assumption.
      * rewrite sorted_strict_cons_iff. split.
        -- apply IH. exact Hys.
        -- intros z Hin. rewrite sorted_insert_In in Hin.
           destruct Hin as [-> | Hin']; [lia | apply Hlt; exact Hin'].
Qed.

Lemma sorted_remove_In : forall x l z,
  sorted_strict l ->
  In z (sorted_remove x l) <-> In z l /\ z <> x.
Proof.
  intros x l. induction l as [| y ys IH]; intros z Hsort; simpl.
  - tauto.
  - rewrite sorted_strict_cons_iff in Hsort. destruct Hsort as [Hys Hlt].
    destruct (Z.ltb_spec x y) as [Hxy | Hge]; simpl.
    + split.
      * intros [Heq | Hin].
        -- subst. split; [left; reflexivity | lia].
        -- specialize (Hlt z Hin). split; [right; exact Hin | lia].
      * tauto.
    + destruct (Z.eqb_spec x y) as [Heq | Hne]; simpl.
      * subst y. split.
        -- intro Hin. specialize (Hlt z Hin). split; [right; exact Hin | lia].
        -- intros [[Heq | Hin] Hnz]; [lia | exact Hin].
      * rewrite IH by exact Hys.
        split; [intros [-> | [Hin Hnz]]; [split; [left; reflexivity | lia] | split; [right; exact Hin | exact Hnz]]
               | intros [[-> | Hin] Hnz]; [left; reflexivity | right; split; assumption]].
Qed.

Lemma sorted_remove_sorted : forall x l,
  sorted_strict l -> sorted_strict (sorted_remove x l).
Proof.
  intros x l. induction l as [| y ys IH]; intros Hsort; simpl.
  - exact I.
  - rewrite sorted_strict_cons_iff in Hsort. destruct Hsort as [Hys Hlt].
    destruct (Z.ltb_spec x y) as [Hxy | Hge].
    + rewrite sorted_strict_cons_iff. split; assumption.
    + destruct (Z.eqb_spec x y) as [Heq | Hne].
      * exact Hys.
      * rewrite sorted_strict_cons_iff. split.
        -- apply IH. exact Hys.
        -- intros z Hin. rewrite sorted_remove_In in Hin by exact Hys.
           apply Hlt. destruct Hin; assumption.
Qed.

Lemma sorted_filter_sorted : forall (p : Z -> bool) l,
  sorted_strict l -> sorted_strict (List.filter p l).
Proof.
  intros p l. induction l as [| x xs IH]; intros Hsort; simpl.
  - exact I.
  - rewrite sorted_strict_cons_iff in Hsort. destruct Hsort as [Hxs Hlt].
    destruct (p x).
    + rewrite sorted_strict_cons_iff. split.
      * apply IH; exact Hxs.
      * intros z Hin. apply filter_In in Hin. apply Hlt; destruct Hin; assumption.
    + apply IH; exact Hxs.
Qed.

Lemma sorted_union_In : forall l1 l2 z,
  In z (sorted_union l1 l2) <-> In z l1 \/ In z l2.
Proof.
  induction l1 as [| x xs IH1]; intros l2 z; simpl.
  - tauto.
  - induction l2 as [| y ys IH2]; simpl.
    + tauto.
    + destruct (Z.ltb_spec x y) as [Hxy | Hge]; simpl.
      * rewrite IH1. simpl. tauto.
      * destruct (Z.eqb_spec x y) as [Heq | Hne]; simpl.
        -- subst y. rewrite IH1. tauto.
        -- rewrite IH2. tauto.
Qed.

Lemma sorted_union_sorted : forall l1 l2,
  sorted_strict l1 -> sorted_strict l2 ->
  sorted_strict (sorted_union l1 l2).
Proof.
  induction l1 as [| x xs IH1]; intros l2 H1 H2; simpl.
  - exact H2.
  - rewrite sorted_strict_cons_iff in H1. destruct H1 as [Hxs Hxlt].
    induction l2 as [| y ys IH2].
    + simpl sorted_union. rewrite sorted_strict_cons_iff. split; assumption.
    + simpl sorted_union. rewrite sorted_strict_cons_iff in H2. destruct H2 as [Hys Hylt].
      destruct (Z.ltb_spec x y) as [Hxy | Hge].
      * rewrite sorted_strict_cons_iff. split.
        -- apply IH1; [exact Hxs | rewrite sorted_strict_cons_iff; split; assumption].
        -- intros z Hin. rewrite sorted_union_In in Hin.
           destruct Hin as [Hin | [Heq | Hin]]; [apply Hxlt; exact Hin | lia | specialize (Hylt z Hin); lia].
      * destruct (Z.eqb_spec x y) as [Heq | Hne].
        -- subst y. rewrite sorted_strict_cons_iff. split.
           ++ apply IH1; assumption.
           ++ intros z Hin. rewrite sorted_union_In in Hin.
              destruct Hin as [Hin | Hin]; [apply Hxlt | apply Hylt]; exact Hin.
        -- rewrite sorted_strict_cons_iff. split.
           ++ apply IH2; exact Hys.
           ++ intros z Hin.
              change (In z (sorted_union (x :: xs) ys)) in Hin.
              rewrite sorted_union_In in Hin.
              destruct Hin as [[Heq | Hin] | Hin]; [lia | specialize (Hxlt z Hin); lia | apply Hylt; exact Hin].
Qed.

Lemma sorted_inter_In : forall l1 l2 z,
  sorted_strict l1 -> sorted_strict l2 ->
  In z (sorted_inter l1 l2) <-> In z l1 /\ In z l2.
Proof.
  induction l1 as [| x xs IH1]; intros l2 z H1 H2; simpl.
  - tauto.
  - rewrite sorted_strict_cons_iff in H1. destruct H1 as [Hxs Hxlt].
    induction l2 as [| y ys IH2]; simpl.
    + tauto.
    + rewrite sorted_strict_cons_iff in H2. destruct H2 as [Hys Hylt].
      destruct (Z.ltb_spec x y) as [Hxy | Hge].
      * rewrite IH1 by (assumption || (rewrite sorted_strict_cons_iff; split; assumption)).
        simpl. split.
        -- intros [Hin1 Hin2]. split; [right; exact Hin1 | exact Hin2].
        -- intros [[Heq | Hin1] [Heq2 | Hin2]]; try (split; [assumption | left; assumption]);
           try (split; [assumption | right; assumption]).
           ++ lia.
           ++ subst z. specialize (Hylt x Hin2). lia.
      * destruct (Z.eqb_spec x y) as [Heq | Hne].
        -- subst y. simpl. rewrite IH1 by assumption.
           split.
           ++ intros [-> | [Hin1 Hin2]]; [split; left; reflexivity | split; right; assumption].
           ++ intros [[-> | Hin1] [Heq2 | Hin2]].
              ** left; reflexivity.
              ** left; reflexivity.
              ** subst z. specialize (Hxlt x Hin1); lia.
              ** right; split; assumption.
        -- rewrite IH2 by exact Hys.
           split.
           ++ intros [Hin1 Hin2]. split; [exact Hin1 | right; exact Hin2].
           ++ intros [[Heq | Hin1] [Heq2 | Hin2]].
              ** lia.
              ** split; [left; exact Heq | exact Hin2].
              ** subst z. specialize (Hxlt y Hin1). lia.
              ** split; [right; exact Hin1 | exact Hin2].
Qed.

Lemma sorted_inter_sorted : forall l1 l2,
  sorted_strict l1 -> sorted_strict l2 ->
  sorted_strict (sorted_inter l1 l2).
Proof.
  induction l1 as [| x xs IH1]; intros l2 H1 H2; simpl.
  - exact I.
  - rewrite sorted_strict_cons_iff in H1. destruct H1 as [Hxs Hxlt].
    induction l2 as [| y ys IH2]; simpl.
    + exact I.
    + rewrite sorted_strict_cons_iff in H2. destruct H2 as [Hys Hylt].
      destruct (Z.ltb_spec x y) as [Hxy | Hge].
      * apply IH1; [exact Hxs | rewrite sorted_strict_cons_iff; split; assumption].
      * destruct (Z.eqb_spec x y) as [Heq | Hne].
        -- subst y. rewrite sorted_strict_cons_iff. split.
           ++ apply IH1; assumption.
           ++ intros z Hin. rewrite sorted_inter_In in Hin by assumption.
              apply Hxlt; destruct Hin; assumption.
        -- apply IH2; exact Hys.
Qed.

Lemma sorted_subset_b_iff : forall l1 l2,
  sorted_strict l1 -> sorted_strict l2 ->
  sorted_subset_b l1 l2 = true <-> (forall z, In z l1 -> In z l2).
Proof.
  induction l1 as [| x xs IH1]; intros l2 H1 H2; simpl.
  - split; [intros _ z H; contradiction | intros _; reflexivity].
  - rewrite sorted_strict_cons_iff in H1. destruct H1 as [Hxs Hxlt].
    induction l2 as [| y ys IH2]; simpl.
    + split; [discriminate | intro H; exfalso; apply (H x); left; reflexivity].
    + rewrite sorted_strict_cons_iff in H2. destruct H2 as [Hys Hylt].
      destruct (Z.ltb_spec x y) as [Hxy | Hge].
      * split; [discriminate | intro H].
        specialize (H x (or_introl eq_refl)).
        destruct H as [Heq | Hin]; [lia | specialize (Hylt x Hin); lia].
      * destruct (Z.eqb_spec x y) as [Heq | Hne].
        -- subst y. rewrite IH1 by assumption. split.
           ++ intros Hsub z [-> | Hin]; [left; reflexivity | right; apply Hsub; exact Hin].
           ++ intros Hsub z Hin.
              specialize (Hsub z (or_intror Hin)).
              destruct Hsub as [Heq | Hin']; [subst z; specialize (Hxlt x Hin); lia | exact Hin'].
        -- rewrite IH2 by exact Hys. split.
           ++ intros Hsub z Hin. right. apply Hsub; exact Hin.
           ++ intros Hsub z Hin.
              specialize (Hsub z Hin).
              destruct Hsub as [Heq | Hin']; [| exact Hin'].
              subst z. destruct Hin as [Heq | Hin]; [lia | specialize (Hxlt y Hin); lia].
Qed.

(** ========================================================================= *)
(** Part 2: Base-set operations                                               *)
(** ========================================================================= *)

Definition bs_empty : base_set := BSFin [].

Definition bs_singleton (b : base_id) : base_set :=
  if Z.ltb 0 b then BSFin [b] else BSFin [].

Definition bs_mem_b (b : base_id) (bs : base_set) : bool :=
  match bs with
  | BSTop => Z.ltb 0 b
  | BSFin l => sorted_mem_b b l
  end.

Definition bs_subset_b (bs1 bs2 : base_set) : bool :=
  match bs1, bs2 with
  | _, BSTop => true
  | BSTop, BSFin _ => false
  | BSFin l1, BSFin l2 => sorted_subset_b l1 l2
  end.

Definition bs_union (bs1 bs2 : base_set) : base_set :=
  match bs1, bs2 with
  | BSTop, _ | _, BSTop => BSTop
  | BSFin l1, BSFin l2 => BSFin (sorted_union l1 l2)
  end.

Definition bs_inter (bs1 bs2 : base_set) : base_set :=
  match bs1, bs2 with
  | BSTop, bs2 => bs2
  | bs1, BSTop => bs1
  | BSFin l1, BSFin l2 => BSFin (sorted_inter l1 l2)
  end.

Definition bs_filter (p : base_id -> bool) (bs : base_set) : base_set :=
  match bs with
  | BSTop => BSTop
  | BSFin l => BSFin (List.filter p l)
  end.

Definition bs_remove (b : base_id) (bs : base_set) : base_set :=
  match bs with
  | BSTop => BSTop
  | BSFin l => BSFin (sorted_remove b l)
  end.

Theorem bs_empty_wf : wf_base_set bs_empty.
Proof. simpl; split; [exact I | constructor]. Qed.

Theorem bs_empty_mem : forall b, ~ base_set_mem b bs_empty.
Proof. intros b H. simpl in H. exact H. Qed.

Theorem bs_singleton_wf : forall b, wf_base_set (bs_singleton b).
Proof.
  intro b. unfold bs_singleton. destruct (Z.ltb_spec 0 b); simpl; split; try exact I;
    constructor; try assumption; constructor.
Qed.

Theorem bs_singleton_mem : forall b x,
  base_set_mem x (bs_singleton b) <-> 0 < b /\ x = b.
Proof.
  intros b x. unfold bs_singleton. destruct (Z.ltb_spec 0 b); simpl.
  - split; [intros [-> | []]; auto | intros [_ ->]; left; reflexivity].
  - split; [contradiction | lia].
Qed.

Theorem bs_mem_b_iff : forall b bs,
  wf_base_set bs ->
  bs_mem_b b bs = true <-> base_set_mem b bs.
Proof.
  intros b [| l] Hwf; simpl in *.
  - apply Z.ltb_lt.
  - destruct Hwf as [Hsort _]. apply sorted_mem_b_iff; exact Hsort.
Qed.

Fixpoint list_max_pos (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => Z.max x (list_max_pos xs)
  end.

Lemma list_max_pos_ge : forall l x, In x l -> x <= list_max_pos l.
Proof.
  induction l as [| y ys IH]; intros x Hin; simpl in *.
  - contradiction.
  - destruct Hin as [-> | Hin]; [lia | specialize (IH x Hin); lia].
Qed.

Lemma list_max_pos_nonneg : forall l, 0 <= list_max_pos l.
Proof.
  induction l as [| y ys IH]; simpl; lia.
Qed.

Theorem bs_subset_b_iff : forall bs1 bs2,
  wf_base_set bs1 -> wf_base_set bs2 ->
  bs_subset_b bs1 bs2 = true <-> base_set_subset bs1 bs2.
Proof.
  intros [| l1] [| l2] H1 H2; unfold base_set_subset; simpl in *.
  - split; [intros _ b Hb; exact Hb | intros _; reflexivity].
  - split; [discriminate | intro Hsub].
    set (m := list_max_pos l2 + 1).
    assert (Hm : 0 < m) by (unfold m; pose proof (list_max_pos_nonneg l2); lia).
    specialize (Hsub m Hm).
    pose proof (list_max_pos_ge l2 m Hsub). unfold m in *; lia.
  - destruct H1 as [_ Hpos].
    split; [intros _ b Hin; rewrite Forall_forall in Hpos; apply Hpos; exact Hin | intros _; reflexivity].
  - destruct H1 as [Hs1 _], H2 as [Hs2 _].
    apply sorted_subset_b_iff; assumption.
Qed.

Theorem bs_union_wf : forall bs1 bs2,
  wf_base_set bs1 -> wf_base_set bs2 -> wf_base_set (bs_union bs1 bs2).
Proof.
  intros [| l1] [| l2] H1 H2; simpl in *; try exact I.
  destruct H1 as [Hs1 Hp1], H2 as [Hs2 Hp2].
  split.
  - apply sorted_union_sorted; assumption.
  - rewrite Forall_forall in *. intros b Hin.
    rewrite sorted_union_In in Hin. destruct Hin; auto.
Qed.

Theorem bs_union_mem : forall bs1 bs2 b,
  wf_base_set bs1 -> wf_base_set bs2 ->
  base_set_mem b (bs_union bs1 bs2) <-> base_set_mem b bs1 \/ base_set_mem b bs2.
Proof.
  intros [| l1] [| l2] b H1 H2; simpl in *.
  - tauto.
  - destruct H2 as [_ Hp2]. rewrite Forall_forall in Hp2.
    split; [left; exact H | intros [H | Hin]; [exact H | apply Hp2; exact Hin]].
  - destruct H1 as [_ Hp1]. rewrite Forall_forall in Hp1.
    split; [right; exact H | intros [Hin | H]; [apply Hp1; exact Hin | exact H]].
  - apply sorted_union_In.
Qed.

Theorem bs_inter_wf : forall bs1 bs2,
  wf_base_set bs1 -> wf_base_set bs2 -> wf_base_set (bs_inter bs1 bs2).
Proof.
  intros [| l1] [| l2] H1 H2; simpl in *; try assumption; try exact I.
  destruct H1 as [Hs1 Hp1], H2 as [Hs2 Hp2].
  split.
  - apply sorted_inter_sorted; assumption.
  - rewrite Forall_forall in *. intros b Hin.
    rewrite sorted_inter_In in Hin by assumption. destruct Hin; auto.
Qed.

Theorem bs_inter_mem : forall bs1 bs2 b,
  wf_base_set bs1 -> wf_base_set bs2 ->
  base_set_mem b (bs_inter bs1 bs2) <-> base_set_mem b bs1 /\ base_set_mem b bs2.
Proof.
  intros [| l1] [| l2] b H1 H2; simpl in *.
  - tauto.
  - destruct H2 as [_ Hp2]. rewrite Forall_forall in Hp2.
    split; [intro Hin; split; [apply Hp2; exact Hin | exact Hin] | tauto].
  - destruct H1 as [_ Hp1]. rewrite Forall_forall in Hp1.
    split; [intro Hin; split; [exact Hin | apply Hp1; exact Hin] | tauto].
  - destruct H1 as [Hs1 _], H2 as [Hs2 _].
    apply sorted_inter_In; assumption.
Qed.

Theorem bs_filter_wf : forall p bs,
  wf_base_set bs -> wf_base_set (bs_filter p bs).
Proof.
  intros p [| l] Hwf; simpl in *; [exact I |].
  destruct Hwf as [Hs Hp]. split.
  - apply sorted_filter_sorted; exact Hs.
  - rewrite Forall_forall in *. intros b Hin. apply filter_In in Hin.
    destruct Hin; auto.
Qed.

Theorem bs_filter_sound : forall p bs b,
  base_set_mem b bs -> p b = true -> base_set_mem b (bs_filter p bs).
Proof.
  intros p [| l] b Hmem Hp; simpl in *; [exact Hmem |].
  apply filter_In; split; assumption.
Qed.

Theorem bs_remove_wf : forall x bs,
  wf_base_set bs -> wf_base_set (bs_remove x bs).
Proof.
  intros x [| l] Hwf; simpl in *; [exact I |].
  destruct Hwf as [Hs Hp]. split.
  - apply sorted_remove_sorted; exact Hs.
  - rewrite Forall_forall in *. intros b Hin.
    rewrite sorted_remove_In in Hin by exact Hs. destruct Hin; auto.
Qed.

Theorem bs_remove_sound : forall x bs b,
  wf_base_set bs ->
  base_set_mem b bs -> b <> x -> base_set_mem b (bs_remove x bs).
Proof.
  intros x [| l] b Hwf Hmem Hne; simpl in *; [exact Hmem |].
  destruct Hwf as [Hs _]. rewrite sorted_remove_In by exact Hs. split; assumption.
Qed.

(** ========================================================================= *)
(** Part 3: Canonical sorted-map helpers                                      *)
(** ========================================================================= *)

Definition cv_map_singleton (b : base_id) (iv : ival) : list (base_id * ival) :=
  [(b, iv)].

Fixpoint cv_map_insert (b : base_id) (iv : ival) (m : list (base_id * ival))
  : list (base_id * ival) :=
  match m with
  | [] => [(b, iv)]
  | (k, v) :: rest =>
      if Z.ltb b k then (b, iv) :: (k, v) :: rest
      else if Z.eqb b k then (b, iv) :: rest
      else (k, v) :: cv_map_insert b iv rest
  end.

Fixpoint cv_map_remove (b : base_id) (m : list (base_id * ival))
  : list (base_id * ival) :=
  match m with
  | [] => []
  | (k, v) :: rest =>
      if Z.ltb b k then (k, v) :: rest
      else if Z.eqb b k then rest
      else (k, v) :: cv_map_remove b rest
  end.

Definition cv_map_filter (p : base_id -> bool) (m : list (base_id * ival))
  : list (base_id * ival) :=
  List.filter (fun kv => p (fst kv)) m.

Fixpoint cv_map_bases_list (m : list (base_id * ival)) : list base_id :=
  match m with
  | [] => []
  | (k, _) :: rest =>
      if Z.ltb 0 k then k :: cv_map_bases_list rest
      else cv_map_bases_list rest
  end.

Definition cv_map_bases (m : list (base_id * ival)) : base_set :=
  BSFin (cv_map_bases_list m).

Lemma cv_map_insert_keys_In : forall b iv m k,
  In k (map fst (cv_map_insert b iv m)) <-> k = b \/ In k (map fst m).
Proof.
  intros b iv m. induction m as [| [k0 v0] rest IH]; intros k; simpl.
  - split; intros [H | H]; try contradiction; left; congruence.
  - destruct (Z.ltb_spec b k0) as [Hbk | Hge]; simpl.
    + split; [intros [-> | Hin]; [left; reflexivity | right; exact Hin]
             | intros [-> | Hin]; [left; reflexivity | right; exact Hin]].
    + destruct (Z.eqb_spec b k0) as [Heq | Hne]; simpl.
      * subst. split; [intros [-> | Hin]; [left; reflexivity | right; right; exact Hin]
                      | intros [-> | [-> | Hin]]; [left; reflexivity | left; reflexivity | right; exact Hin]].
      * rewrite IH; tauto.
Qed.

Lemma cv_map_insert_sorted : forall b iv m,
  sorted_strict (map fst m) ->
  sorted_strict (map fst (cv_map_insert b iv m)).
Proof.
  intros b iv m. induction m as [| [k0 v0] rest IH]; intros Hsort.
  - simpl. exact I.
  - cbn [map fst] in Hsort. rewrite sorted_strict_cons_iff in Hsort.
    destruct Hsort as [Hrest Hlt].
    cbn [cv_map_insert].
    destruct (Z.ltb_spec b k0) as [Hbk | Hge].
    + cbn [map fst]. rewrite sorted_strict_cons_iff. split.
      * rewrite sorted_strict_cons_iff. split; assumption.
      * intros z [<- | Hin]; [lia | specialize (Hlt z Hin); lia].
    + destruct (Z.eqb_spec b k0) as [Heq | Hne].
      * subst k0. cbn [map fst]. rewrite sorted_strict_cons_iff. split; assumption.
      * cbn [map fst]. rewrite sorted_strict_cons_iff. split.
        -- apply IH; exact Hrest.
        -- intros z Hin. rewrite cv_map_insert_keys_In in Hin.
           destruct Hin as [-> | Hin']; [lia | apply Hlt; exact Hin'].
Qed.

Lemma cv_map_insert_Forall : forall P b iv m,
  P (b, iv) -> Forall P m -> Forall P (cv_map_insert b iv m).
Proof.
  intros P b iv m Hp Hm. induction Hm as [| [k0 v0] rest Hkv Hrest IH]; simpl.
  - constructor; [exact Hp | constructor].
  - destruct (Z.ltb b k0).
    + constructor; [exact Hp | constructor; assumption].
    + destruct (Z.eqb b k0).
      * constructor; [exact Hp | exact Hrest].
      * constructor; [exact Hkv | exact IH].
Qed.

Lemma cv_map_insert_lookup : forall b iv m k,
  sorted_strict (map fst m) ->
  map_lookup k (cv_map_insert b iv m) =
  if Z.eqb k b then Some iv else map_lookup k m.
Proof.
  intros b iv m. induction m as [| [k0 v0] rest IH]; intros k Hsort; simpl.
  - destruct (Z.eqb_spec b k), (Z.eqb_spec k b); try lia; try reflexivity.
    destruct (Z.ltb k b); reflexivity.
  - cbn [map fst] in Hsort. rewrite sorted_strict_cons_iff in Hsort.
    destruct Hsort as [Hrest Hlt].
    destruct (Z.ltb_spec b k0) as [Hbk | Hge]; simpl.
    + destruct (Z.eqb_spec b k) as [Heq1 | Hne1];
      destruct (Z.eqb_spec k b) as [Heq2 | Hne2]; try lia; try reflexivity.
      destruct (Z.ltb_spec k b) as [Hkb | Hgb].
      * destruct (Z.eqb_spec k0 k); [lia |].
        destruct (Z.ltb_spec k k0); [reflexivity | lia].
      * reflexivity.
    + destruct (Z.eqb_spec b k0) as [Heq | Hne]; simpl.
      * subst k0.
        destruct (Z.eqb_spec b k); destruct (Z.eqb_spec k b); try lia; reflexivity.
      * destruct (Z.eqb_spec k0 k) as [-> | Hne_k0k].
        -- destruct (Z.eqb_spec k b); [lia | reflexivity].
        -- destruct (Z.ltb_spec k k0) as [Hkk0 | Hgk0].
           ++ destruct (Z.eqb_spec k b); [lia | reflexivity].
           ++ apply IH; exact Hrest.
Qed.

Lemma cv_map_remove_keys_In : forall b m k,
  sorted_strict (map fst m) ->
  In k (map fst (cv_map_remove b m)) <-> In k (map fst m) /\ k <> b.
Proof.
  intros b m. induction m as [| [k0 v0] rest IH]; intros k Hsort; simpl.
  - tauto.
  - cbn [map fst] in Hsort. rewrite sorted_strict_cons_iff in Hsort.
    destruct Hsort as [Hrest Hlt].
    destruct (Z.ltb_spec b k0) as [Hbk | Hge]; simpl.
    + split.
      * intros [<- | Hin]; [split; [left; reflexivity | lia] |].
        specialize (Hlt k Hin). split; [right; exact Hin | lia].
      * tauto.
    + destruct (Z.eqb_spec b k0) as [Heq | Hne]; simpl.
      * subst k0. split.
        -- intro Hin. specialize (Hlt k Hin). split; [right; exact Hin | lia].
        -- intros [[<- | Hin] Hnk]; [lia | exact Hin].
      * rewrite IH by exact Hrest.
        split; [intros [<- | [Hin Hnk]]; [split; [left; reflexivity | lia] | split; [right; exact Hin | exact Hnk]]
               | intros [[<- | Hin] Hnk]; [left; reflexivity | right; split; assumption]].
Qed.

Lemma cv_map_remove_sorted : forall b m,
  sorted_strict (map fst m) ->
  sorted_strict (map fst (cv_map_remove b m)).
Proof.
  intros b m. induction m as [| [k0 v0] rest IH]; intros Hsort.
  - simpl. exact I.
  - cbn [map fst] in Hsort. rewrite sorted_strict_cons_iff in Hsort.
    destruct Hsort as [Hrest Hlt].
    cbn [cv_map_remove].
    destruct (Z.ltb_spec b k0) as [Hbk | Hge].
    + cbn [map fst]. rewrite sorted_strict_cons_iff. split; assumption.
    + destruct (Z.eqb_spec b k0) as [Heq | Hne].
      * exact Hrest.
      * cbn [map fst]. rewrite sorted_strict_cons_iff. split.
        -- apply IH; exact Hrest.
        -- intros z Hin. rewrite cv_map_remove_keys_In in Hin by exact Hrest.
           apply Hlt; destruct Hin; assumption.
Qed.

Lemma cv_map_remove_Forall : forall P b m,
  Forall P m -> Forall P (cv_map_remove b m).
Proof.
  intros P b m Hm. induction Hm as [| [k0 v0] rest Hkv Hrest IH]; simpl.
  - constructor.
  - destruct (Z.ltb b k0).
    + constructor; assumption.
    + destruct (Z.eqb b k0); [exact Hrest | constructor; assumption].
Qed.

Lemma cv_map_remove_lookup : forall b m k,
  sorted_strict (map fst m) ->
  map_lookup k (cv_map_remove b m) =
  if Z.eqb k b then None else map_lookup k m.
Proof.
  intros b m. induction m as [| [k0 v0] rest IH]; intros k Hsort; simpl.
  - destruct (Z.eqb k b); reflexivity.
  - cbn [map fst] in Hsort. rewrite sorted_strict_cons_iff in Hsort.
    destruct Hsort as [Hrest Hlt].
    destruct (Z.ltb_spec b k0) as [Hbk | Hge]; simpl.
    + destruct (Z.eqb_spec k b) as [-> | Hne].
      * destruct (Z.eqb_spec k0 b); [lia |].
        destruct (Z.ltb_spec b k0); [reflexivity | lia].
      * reflexivity.
    + destruct (Z.eqb_spec b k0) as [Heq | Hne]; simpl.
      * subst k0. destruct (Z.eqb_spec k b) as [-> | Hne].
        -- destruct (map_lookup b rest) eqn:Hlk; [| reflexivity].
           apply map_lookup_In in Hlk; [| exact Hrest].
           assert (Hin : In b (map fst rest)) by (apply in_map_iff; exists (b, i); auto).
           specialize (Hlt b Hin). lia.
        -- destruct (Z.eqb_spec b k); [lia |].
           destruct (Z.ltb_spec k b) as [Hkb | Hgb]; [| reflexivity].
           destruct (map_lookup k rest) eqn:Hlk; [| reflexivity].
           apply map_lookup_In in Hlk; [| exact Hrest].
           assert (Hin : In k (map fst rest)) by (apply in_map_iff; exists (k, i); auto).
           specialize (Hlt k Hin). lia.
      * destruct (Z.eqb_spec k0 k) as [-> | Hne_k0k].
        -- destruct (Z.eqb_spec k b); [lia | reflexivity].
        -- destruct (Z.ltb_spec k k0) as [Hkk0 | Hgk0].
           ++ destruct (Z.eqb_spec k b); [lia | reflexivity].
           ++ apply IH; exact Hrest.
Qed.

Lemma cv_map_filter_sorted : forall p m,
  sorted_strict (map fst m) ->
  sorted_strict (map fst (cv_map_filter p m)).
Proof.
  intros p m. induction m as [| [k v] rest IH]; intros Hsort.
  - simpl. exact I.
  - cbn [map fst] in Hsort. rewrite sorted_strict_cons_iff in Hsort. destruct Hsort as [Hrest Hlt].
    unfold cv_map_filter. cbn [List.filter fst].
    destruct (p k).
    + cbn [map fst]. rewrite sorted_strict_cons_iff. split.
      * apply IH; exact Hrest.
      * intros z Hin. apply in_map_iff in Hin.
        destruct Hin as [[k' v'] [Heq Hin']]. simpl in Heq; subst k'.
        apply filter_In in Hin'. destruct Hin' as [Hin' _].
        apply Hlt. apply in_map_iff; exists (z, v'); auto.
    + apply IH; exact Hrest.
Qed.

Lemma cv_map_filter_Forall : forall P p m,
  Forall P m -> Forall P (cv_map_filter p m).
Proof.
  intros P p m Hm. rewrite Forall_forall in *.
  intros x Hin. apply filter_In in Hin. destruct Hin; auto.
Qed.

Lemma cv_map_filter_lookup : forall p m k,
  sorted_strict (map fst m) ->
  map_lookup k (cv_map_filter p m) =
  if p k then map_lookup k m else None.
Proof.
  intros p m k Hsort.
  assert (Hf : sorted_strict (map fst (cv_map_filter p m))) by (apply cv_map_filter_sorted; exact Hsort).
  destruct (map_lookup k (cv_map_filter p m)) eqn:H1;
  destruct (p k) eqn:Hpk;
  destruct (map_lookup k m) eqn:H2; try reflexivity.
  - apply map_lookup_In in H1; [| exact Hf].
    apply map_lookup_In in H2; [| exact Hsort].
    apply filter_In in H1. destruct H1 as [H1 _].
    apply (map_lookup_In m k i Hsort) in H1.
    apply (map_lookup_In m k i0 Hsort) in H2. congruence.
  - apply map_lookup_In in H1; [| exact Hf].
    apply filter_In in H1. destruct H1 as [H1 _].
    apply (map_lookup_In m k i Hsort) in H1. congruence.
  - apply map_lookup_In in H1; [| exact Hf].
    apply filter_In in H1. destruct H1 as [_ Hp]. simpl in Hp. congruence.
  - apply map_lookup_In in H1; [| exact Hf].
    apply filter_In in H1. destruct H1 as [_ Hp]. simpl in Hp. congruence.
  - apply map_lookup_In in H2; [| exact Hsort].
    assert (Hin : In (k, i) (cv_map_filter p m)) by (apply filter_In; split; assumption).
    apply (map_lookup_In _ k i Hf) in Hin. congruence.
Qed.

Lemma cv_map_bases_list_In : forall m b,
  In b (cv_map_bases_list m) <-> 0 < b /\ In b (map fst m).
Proof.
  induction m as [| [k v] rest IH]; intros b; simpl.
  - tauto.
  - destruct (Z.ltb_spec 0 k) as [Hk | Hk]; simpl.
    + rewrite IH. split; [intros [-> | [Hb Hin]]; [split; [lia | left; reflexivity] | split; [exact Hb | right; exact Hin]]
                         | intros [Hb [-> | Hin]]; [left; reflexivity | right; split; assumption]].
    + rewrite IH. split; [intros [Hb Hin]; split; [exact Hb | right; exact Hin]
                         | intros [Hb [-> | Hin]]; [lia | split; assumption]].
Qed.

Lemma cv_map_bases_wf : forall m,
  sorted_strict (map fst m) -> wf_base_set (cv_map_bases m).
Proof.
  intros m Hsort. unfold cv_map_bases. simpl. split.
  - induction m as [| [k v] rest IH].
    + simpl. exact I.
    + cbn [map fst] in Hsort. rewrite sorted_strict_cons_iff in Hsort. destruct Hsort as [Hrest Hlt].
      cbn [cv_map_bases_list].
      destruct (Z.ltb_spec 0 k) as [Hk | Hk].
      * rewrite sorted_strict_cons_iff. split.
        -- apply IH; exact Hrest.
        -- intros z Hin. rewrite cv_map_bases_list_In in Hin.
           apply Hlt; destruct Hin; assumption.
      * apply IH; exact Hrest.
  - rewrite Forall_forall. intros b Hin.
    rewrite cv_map_bases_list_In in Hin. destruct Hin; assumption.
Qed.

Lemma cv_map_bases_mem : forall m b,
  sorted_strict (map fst m) ->
  base_set_mem b (cv_map_bases m) <-> 0 < b /\ exists iv, map_lookup b m = Some iv.
Proof.
  intros m b Hsort. unfold cv_map_bases. simpl.
  rewrite cv_map_bases_list_In. split.
  - intros [Hb Hin]. split; [exact Hb |].
    apply in_map_iff in Hin. destruct Hin as [[k iv] [Heq Hin]]. simpl in Heq; subst k.
    exists iv. apply map_lookup_In; assumption.
  - intros [Hb [iv Hlk]]. split; [exact Hb |].
    apply map_lookup_In in Hlk; [| exact Hsort].
    apply in_map_iff; exists (b, iv); auto.
Qed.

(** ========================================================================= *)
(** Part 4: Internal ival helper predicates (self-contained on CvalTypes)     *)
(** ========================================================================= *)

Definition ival_is_bottom_b (v : ival) : bool :=
  match v with
  | ISet [] => true
  | _ => false
  end.

Definition ival_is_int_only_b (v : ival) : bool :=
  match v with
  | ISet _ | ITop _ => true
  | IFloat32 _ | IFloat64 _ => false
  end.

Definition ival_is_zero_b (v : ival) : bool :=
  match v with
  | ISet [x] => Z.eqb x 0
  | ITop iv =>
      match iv.(IvalSpec.min), iv.(IvalSpec.max) with
      | Some a, Some b => Z.eqb a 0 && Z.eqb b 0
      | _, _ => false
      end
  | _ => false
  end.

Definition ival_contains_zero_b (v : ival) : bool :=
  match v with
  | ISet s => sorted_mem_b 0 s
  | IFloat32 fv => FvalSpec.contains_a_zero 24 128 fv
  | IFloat64 fv => FvalSpec.contains_a_zero 53 1024 fv
  | ITop iv => IvalSpec.mem 0 iv
  end.

Definition ival_contains_non_zero_b (v : ival) : bool :=
  match v with
  | ISet s => existsb (fun z => negb (Z.eqb z 0)) s
  | IFloat32 fv => FvalSpec.contains_non_zero 24 128 fv
  | IFloat64 fv => FvalSpec.contains_non_zero 53 1024 fv
  | ITop iv =>
      match iv.(IvalSpec.min), iv.(IvalSpec.max) with
      | Some 0, Some 0 => false
      | _, _ => true
      end
  end.

Definition ival_cardinal_zero_or_one_b (v : ival) : bool :=
  match v with
  | ISet [] | ISet [_] => true
  | ISet _ => false
  | IFloat32 fv =>
      match fv with
      | FNaN => true
      | FItv lo hi has_nan => negb has_nan && FvalFloat.flt_eqb 24 128 lo hi
      end
  | IFloat64 fv =>
      match fv with
      | FNaN => true
      | FItv lo hi has_nan => negb has_nan && FvalFloat.flt_eqb 53 1024 lo hi
      end
  | ITop iv =>
      match iv.(IvalSpec.min), iv.(IvalSpec.max) with
      | Some a, Some b => Z.eqb a b
      | _, _ => false
      end
  end.

(** Convert any integer-only non-bottom [ival] to a well-formed [IvalSpec.itv]. *)
Fixpoint list_last_Z (d : Z) (l : list Z) : Z :=
  match l with
  | [] => d
  | x :: xs => list_last_Z x xs
  end.

Lemma list_last_Z_bounds : forall x xs z,
  sorted_strict (x :: xs) ->
  In z (x :: xs) -> x <= z <= list_last_Z x xs.
Proof.
  intros x xs. revert x.
  induction xs as [| y ys IH]; intros x z Hsort Hin; simpl in *.
  - destruct Hin as [-> | []]; lia.
  - destruct Hsort as [Hxy Hys].
    destruct Hin as [-> | Hin'].
    + specialize (IH y y Hys (or_introl eq_refl)). lia.
    + specialize (IH y z Hys Hin'). lia.
Qed.

Definition int_set_to_itv (s : int_set) : IvalSpec.itv :=
  match s with
  | [] => IvalSpec.top
  | x :: xs => IvalSpec.inject_range (Some x) (Some (list_last_Z x xs))
  end.

Lemma int_set_to_itv_wf : forall s,
  sorted_strict s -> IvalSpec.wf (int_set_to_itv s).
Proof.
  intros [| x xs] Hsort; simpl.
  - apply IvalSpec.top_wf.
  - apply IvalSpec.inject_range_wf.
    pose proof (list_last_Z_bounds x xs x Hsort (or_introl eq_refl)). lia.
Qed.

Lemma int_set_to_itv_sound : forall s z,
  sorted_strict s -> In z s -> IvalSpec.gamma (int_set_to_itv s) z.
Proof.
  intros [| x xs] z Hsort Hin; simpl in *; [contradiction |].
  rewrite IvalSpec.inject_range_sound. simpl.
  apply list_last_Z_bounds; assumption.
Qed.

Definition ival_to_itv_over (v : ival) : IvalSpec.itv :=
  match v with
  | ISet s => int_set_to_itv s
  | ITop iv => iv
  | IFloat32 _ | IFloat64 _ => IvalSpec.top
  end.

Lemma ival_to_itv_over_wf : forall sc v,
  wf_ival sc v -> IvalSpec.wf (ival_to_itv_over v).
Proof.
  intros sc [s | fv | fv | iv] Hwf; simpl in *.
  - destruct Hwf as [Hs _]. apply int_set_to_itv_wf; exact Hs.
  - apply IvalSpec.top_wf.
  - apply IvalSpec.top_wf.
  - exact Hwf.
Qed.

Lemma ival_to_itv_over_sound : forall sc v z,
  wf_ival sc v ->
  gamma_ival v (CSInt z) ->
  IvalSpec.gamma (ival_to_itv_over v) z.
Proof.
  intros sc [s | fv | fv | iv] z Hwf Hgam; simpl in *; try contradiction.
  - destruct Hwf as [Hs _]. apply int_set_to_itv_sound; assumption.
  - exact Hgam.
Qed.

(** ========================================================================= *)
(** Part 5: Cvalue.V constructors, predicates, and base transforms            *)
(** ========================================================================= *)

Definition cv_bottom : cval := CVMap [].

Definition cv_top : cval := CVTop BSTop 0.

Definition cv_top_int : cval := CVMap [(base_null, ITop IvalSpec.top)].

Definition cv_singleton_zero : cval := CVMap [(base_null, ISet [0])].

Definition cv_inject_int (z : Z) : cval := CVMap [(base_null, ISet [z])].

Definition cv_inject_ival (iv : ival) : cval :=
  if ival_is_bottom_b iv then cv_bottom
  else CVMap [(base_null, iv)].

Definition cv_inject_float32 (fv : FvalSpec.fval 24 128) : cval :=
  CVMap [(base_null, IFloat32 fv)].

Definition cv_inject_float64 (fv : FvalSpec.fval 53 1024) : cval :=
  CVMap [(base_null, IFloat64 fv)].

Definition cv_inject_ptr (b : base_id) (ofs : ival) : cval :=
  if Z.ltb b 0 then cv_bottom
  else if Z.eqb b base_null then cv_inject_ival ofs
  else if ival_is_bottom_b ofs then cv_bottom
  else if ival_is_int_only_b ofs then CVMap [(b, ofs)]
  else CVTop (bs_singleton b) 0.

Definition cv_is_bottom (v : cval) : bool :=
  match v with
  | CVMap [] => true
  | _ => false
  end.

Definition cv_is_arithmetic (v : cval) : bool :=
  match v with
  | CVTop _ _ => false
  | CVMap [] => true
  | CVMap [(b, _)] => Z.eqb b base_null
  | CVMap _ => false
  end.

Definition cv_is_isotropic (v : cval) : bool :=
  match v with
  | CVTop _ _ => true
  | CVMap [] => true
  | CVMap [(b, iv)] => Z.eqb b base_null && ival_is_zero_b iv
  | CVMap _ => false
  end.

Definition cv_contains_zero (v : cval) : bool :=
  match v with
  | CVTop _ _ => true
  | CVMap m =>
      match map_lookup base_null m with
      | Some iv => ival_contains_zero_b iv
      | None => false
      end
  end.

Definition cv_contains_non_zero (v : cval) : bool :=
  match v with
  | CVTop _ _ => true
  | CVMap [] => false
  | CVMap [(b, iv)] =>
      if Z.eqb b base_null then ival_contains_non_zero_b iv else true
  | CVMap _ => true
  end.

Definition cv_cardinal_zero_or_one (v : cval) : bool :=
  match v with
  | CVTop _ _ => false
  | CVMap [] => true
  | CVMap [(_, iv)] => ival_cardinal_zero_or_one_b iv
  | CVMap _ => false
  end.

Definition cv_may_reach (b : base_id) (v : cval) : bool :=
  match v with
  | CVTop bs _ => if Z.eqb b base_null then true else bs_mem_b b bs
  | CVMap m =>
      match map_lookup b m with
      | Some _ => true
      | None => false
      end
  end.

Definition cv_topify_with_origin (org : origin) (v : cval) : cval :=
  match v with
  | CVTop bs _ => CVTop bs org
  | CVMap [] => cv_bottom
  | CVMap m => CVTop (cv_map_bases m) org
  end.

Definition cv_filter_base (p : base_id -> bool) (v : cval) : cval :=
  match v with
  | CVTop bs org => CVTop (bs_filter p bs) org
  | CVMap m => CVMap (cv_map_filter p m)
  end.

Definition cv_remove_escaping_locals (is_local : base_id -> bool) (v : cval) : cval :=
  cv_filter_base (fun b => Z.eqb b base_null || negb (is_local b)) v.

Definition cv_replace_base (b_old b_new : base_id) (v : cval) : cval :=
  if Z.leb b_old 0 || Z.leb b_new 0 || Z.eqb b_old b_new then v
  else
    match v with
    | CVTop bs org =>
        if bs_mem_b b_old bs then
          CVTop (bs_union (bs_remove b_old bs) (bs_singleton b_new)) org
        else CVTop bs org
    | CVMap m =>
        match map_lookup b_old m with
        | None => CVMap m
        | Some iv_old =>
            let m1 := cv_map_remove b_old m in
            match map_lookup b_new m1 with
            | None => CVMap (cv_map_insert b_new iv_old m1)
            | Some iv_new =>
                let iv_joined := ITop (IvalLattice.join (ival_to_itv_over iv_old)
                                                        (ival_to_itv_over iv_new)) in
                CVMap (cv_map_insert b_new iv_joined m1)
            end
        end
    end.

(** ========================================================================= *)
(** Part 6: Well-formedness and soundness theorems                            *)
(** ========================================================================= *)

Theorem cv_bottom_wf : forall sc, wf_cval sc cv_bottom.
Proof. intro sc. simpl; split; [exact I | constructor]. Qed.

Theorem cv_bottom_sound : forall c, ~ gamma_cval cv_bottom c.
Proof. intros [z | f | f | b ofs | bs] H; simpl in H; tauto. Qed.

Theorem cv_top_wf : forall sc, wf_cval sc cv_top.
Proof. intro sc. simpl; exact I. Qed.

Theorem cv_top_sound : forall c,
  match c with
  | CCPtr b _ => 0 < b
  | CCGarbled bs => wf_base_set bs
  | _ => Logic.True
  end ->
  gamma_cval cv_top c.
Proof.
  intros [z | f | f | b ofs | bs] H; simpl in *; try exact I.
  - split; exact H.
  - intros b0 Hb0. destruct bs as [| l]; simpl in *; [exact Hb0 |].
    destruct H as [_ Hp]. rewrite Forall_forall in Hp. apply Hp; exact Hb0.
Qed.

Theorem cv_top_int_wf : forall sc, wf_cval sc cv_top_int.
Proof.
  intro sc. simpl. split; [exact I |].
  constructor; [| constructor].
  unfold wf_cval_entry, base_null; simpl.
  repeat split; try lia; try exact I.
  apply IvalSpec.top_wf.
Qed.

Theorem cv_top_int_sound : forall z, gamma_cval cv_top_int (CCInt z).
Proof.
  intro z. simpl. apply IvalSpec.top_sound.
Qed.

Theorem cv_singleton_zero_wf : forall sc, 1 <= sc -> wf_cval sc cv_singleton_zero.
Proof.
  intros sc Hsc. simpl. split; [exact I |].
  constructor; [| constructor].
  unfold wf_cval_entry, base_null; simpl.
  repeat split; simpl; try lia; try exact I.
Qed.

Theorem cv_singleton_zero_sound_int : forall z,
  gamma_cval cv_singleton_zero (CCInt z) <-> z = 0.
Proof.
  intro z. simpl. split; [intros [-> | []]; reflexivity | intros ->; left; reflexivity].
Qed.

Theorem cv_inject_int_wf : forall sc z, 1 <= sc -> wf_cval sc (cv_inject_int z).
Proof.
  intros sc z Hsc. simpl. split; [exact I |].
  constructor; [| constructor].
  unfold wf_cval_entry, base_null; simpl.
  repeat split; simpl; try lia; try exact I.
Qed.

Theorem cv_inject_int_sound : forall z x,
  gamma_cval (cv_inject_int z) (CCInt x) <-> x = z.
Proof.
  intros z x. simpl. split; [intros [-> | []]; reflexivity | intros ->; left; reflexivity].
Qed.

Theorem cv_inject_ival_wf : forall sc iv,
  wf_ival sc iv -> wf_cval sc (cv_inject_ival iv).
Proof.
  intros sc iv Hwf. unfold cv_inject_ival.
  destruct iv as [[| x xs] | fv | fv | iv]; simpl in *.
  - apply cv_bottom_wf.
  - split; [exact I |]. constructor; [| constructor].
    unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [exact Hwf | split; [exact I | intro; lia]]].
  - split; [exact I |]. constructor; [| constructor].
    unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [exact Hwf | split; [exact I | intro; lia]]].
  - split; [exact I |]. constructor; [| constructor].
    unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [exact Hwf | split; [exact I | intro; lia]]].
  - split; [exact I |]. constructor; [| constructor].
    unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [exact Hwf | split; [exact I | intro; lia]]].
Qed.

Theorem cv_inject_ival_sound_int : forall iv z,
  gamma_cval (cv_inject_ival iv) (CCInt z) <-> gamma_ival iv (CSInt z).
Proof.
  intros [[| x xs] | fv | fv | iv] z; simpl; tauto.
Qed.

Theorem cv_inject_ival_sound_f32 : forall iv f,
  gamma_cval (cv_inject_ival iv) (CCFloat32 f) <-> gamma_ival iv (CSFloat32 f).
Proof.
  intros [[| x xs] | fv | fv | iv] f; simpl; tauto.
Qed.

Theorem cv_inject_ival_sound_f64 : forall iv f,
  gamma_cval (cv_inject_ival iv) (CCFloat64 f) <-> gamma_ival iv (CSFloat64 f).
Proof.
  intros [[| x xs] | fv | fv | iv] f; simpl; tauto.
Qed.

Theorem cv_inject_float32_wf : forall sc fv,
  FvalSpec.wf fv -> wf_cval sc (cv_inject_float32 fv).
Proof.
  intros sc fv Hwf. simpl. split; [exact I |].
  constructor; [| constructor].
  unfold wf_cval_entry, base_null; simpl.
  split; [lia | split; [exact Hwf | split; [exact I | intro; lia]]].
Qed.

Theorem cv_inject_float32_sound : forall fv f,
  gamma_cval (cv_inject_float32 fv) (CCFloat32 f) <-> FvalSpec.gamma fv f.
Proof.
  intros fv f. simpl. tauto.
Qed.

Theorem cv_inject_float64_wf : forall sc fv,
  FvalSpec.wf fv -> wf_cval sc (cv_inject_float64 fv).
Proof.
  intros sc fv Hwf. simpl. split; [exact I |].
  constructor; [| constructor].
  unfold wf_cval_entry, base_null; simpl.
  split; [lia | split; [exact Hwf | split; [exact I | intro; lia]]].
Qed.

Theorem cv_inject_float64_sound : forall fv f,
  gamma_cval (cv_inject_float64 fv) (CCFloat64 f) <-> FvalSpec.gamma fv f.
Proof.
  intros fv f. simpl. tauto.
Qed.

Theorem cv_inject_ptr_wf : forall sc b ofs,
  wf_ival sc ofs -> wf_cval sc (cv_inject_ptr b ofs).
Proof.
  intros sc b ofs Hwf. unfold cv_inject_ptr.
  destruct (Z.ltb_spec b 0) as [Hlt | Hge]; [apply cv_bottom_wf |].
  destruct (Z.eqb_spec b base_null) as [-> | Hne]; [apply cv_inject_ival_wf; exact Hwf |].
  destruct ofs as [[| x xs] | fv | fv | iv]; simpl in *.
  - apply cv_bottom_wf.
  - split; [exact I |]. constructor; [| constructor].
    unfold wf_cval_entry; simpl.
    split; [lia | split; [exact Hwf | split; [exact I | intro; exact I]]].
  - apply bs_singleton_wf.
  - apply bs_singleton_wf.
  - split; [exact I |]. constructor; [| constructor].
    unfold wf_cval_entry; simpl.
    split; [lia | split; [exact Hwf | split; [exact I | intro; exact I]]].
Qed.

Theorem cv_inject_ptr_sound : forall b ofs z,
  0 < b ->
  gamma_ival ofs (CSInt z) ->
  gamma_cval (cv_inject_ptr b ofs) (CCPtr b z).
Proof.
  intros b ofs z Hb Hgam. unfold cv_inject_ptr.
  destruct (Z.ltb_spec b 0); [lia |].
  destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia |].
  destruct ofs as [[| x xs] | fv | fv | iv]; simpl in *; try contradiction.
  - split; [exact Hb |]. rewrite Z.eqb_refl. exact Hgam.
  - split; [exact Hb |]. rewrite Z.eqb_refl. exact Hgam.
Qed.

Theorem cv_is_bottom_sound : forall v,
  cv_is_bottom v = true -> forall c, ~ gamma_cval v c.
Proof.
  intros [bs org | [| [k iv] rest]] H c; simpl in *; try discriminate.
  apply cv_bottom_sound.
Qed.

Theorem cv_is_arithmetic_sound : forall v,
  cv_is_arithmetic v = true ->
  (forall b ofs, ~ gamma_cval v (CCPtr b ofs)) /\
  (forall bs, ~ gamma_cval v (CCGarbled bs)).
Proof.
  intros [bs org | [| [k iv] [| p ps]]] H; simpl in *; try discriminate.
  - split; [intros b ofs [_ Hx]; exact Hx | intros bs Hx; exact Hx].
  - apply Z.eqb_eq in H; subst k.
    split.
    + intros b ofs [Hb Hlk]. unfold base_null in *.
      destruct (Z.eqb_spec 0 b); [lia |].
      destruct (Z.ltb_spec b 0); [lia | exact Hlk].
    + intros bs Hx; exact Hx.
Qed.

Theorem cv_is_isotropic_spec : forall v,
  cv_is_isotropic v = true ->
  (exists bs org, v = CVTop bs org) \/
  v = cv_bottom \/
  (forall c, gamma_cval v c ->
     c = CCInt 0 \/ c = CCFloat32 (flt_pos_zero 24 128) \/ c = CCFloat64 (flt_pos_zero 53 1024)).
Proof.
  intros [bs org | [| [k iv] [| p ps]]] H; simpl in *; try discriminate.
  - left. exists bs, org. reflexivity.
  - right; left. reflexivity.
  - apply andb_true_iff in H. destruct H as [Hk Hzero].
    apply Z.eqb_eq in Hk; subst k.
    right; right. intros [z | f | f | b ofs | bs'] Hgam; simpl in Hgam.
    + destruct iv as [[| x [| y ys]] | fv | fv | it]; simpl in *; try discriminate.
      * apply Z.eqb_eq in Hzero; subst x.
        destruct Hgam as [-> | []]. left; reflexivity.
      * destruct it as [[a|] [b|] r md]; simpl in *; try discriminate.
        apply andb_true_iff in Hzero. destruct Hzero as [Ha Hb].
        apply Z.eqb_eq in Ha; apply Z.eqb_eq in Hb; subst a b.
        destruct Hgam as [H1 [H2 _]]. simpl in *. left; f_equal; lia.
    + destruct iv as [[| x [| y ys]] | fv | fv | iv]; simpl in *; try discriminate.
      * destruct Hgam as [_ ->]. right; left; reflexivity.
      * destruct Hgam as [_ ->]. right; left; reflexivity.
    + destruct iv as [[| x [| y ys]] | fv | fv | iv]; simpl in *; try discriminate.
      * destruct Hgam as [_ ->]. right; right; reflexivity.
      * destruct Hgam as [_ ->]. right; right; reflexivity.
    + destruct Hgam as [Hb Hlk]. unfold base_null in *.
      destruct b; [lia | contradiction | lia].
    + contradiction.
Qed.

Theorem cv_contains_zero_sound_int : forall sc v,
  wf_cval sc v ->
  gamma_cval v (CCInt 0) -> cv_contains_zero v = true.
Proof.
  intros sc [bs org | m] Hwf Hgam; simpl in *; [reflexivity |].
  destruct Hwf as [Hsort Hfor].
  destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
  apply map_lookup_In in Hlk; [| exact Hsort].
  rewrite Forall_forall in Hfor. specialize (Hfor (base_null, iv) Hlk).
  destruct Hfor as (_ & Hiv_wf & _ & _). simpl in Hiv_wf.
  destruct iv as [s | fv | fv | iv]; simpl in *; try contradiction.
  - destruct Hiv_wf as [Hs _]. apply sorted_mem_b_iff; assumption.
  - apply IvalSpec.mem_iff; assumption.
Qed.

Theorem cv_contains_non_zero_sound_int : forall sc v z,
  wf_cval sc v ->
  gamma_cval v (CCInt z) -> z <> 0 -> cv_contains_non_zero v = true.
Proof.
  intros sc [bs org | [| [k iv] [| p ps]]] z Hwf Hgam Hnz; simpl in *; try reflexivity; try contradiction.
  destruct (Z.eqb_spec k base_null) as [-> | Hne]; [| reflexivity].
  simpl in Hgam.
  destruct iv as [s | fv | fv | iv]; simpl in *; try contradiction.
  - apply existsb_exists. exists z. split; [exact Hgam |].
    rewrite negb_true_iff, Z.eqb_neq. exact Hnz.
  - destruct iv as [[[| p1 | p1]|] [[| p2 | p2]|] r md]; simpl in *; try reflexivity.
    destruct Hgam as [H1 [H2 _]]. simpl in *. lia.
Qed.

Theorem cv_contains_non_zero_sound_ptr : forall v b ofs,
  gamma_cval v (CCPtr b ofs) -> cv_contains_non_zero v = true.
Proof.
  intros [bs org | [| [k iv] [| p ps]]] b ofs Hgam; simpl in *; try reflexivity.
  - destruct Hgam as [_ []].
  - destruct Hgam as [Hb Hlk].
    destruct (Z.eqb_spec k base_null) as [-> | Hne]; [| reflexivity].
    unfold base_null in *.
    destruct b; [lia | contradiction | lia].
Qed.

Theorem cv_cardinal_zero_or_one_sound_int : forall v z1 z2,
  cv_cardinal_zero_or_one v = true ->
  gamma_cval v (CCInt z1) ->
  gamma_cval v (CCInt z2) ->
  z1 = z2.
Proof.
  intros [bs org | [| [k iv] [| p ps]]] z1 z2 Hcard H1 H2; simpl in *; try discriminate; try contradiction.
  destruct (Z.eqb_spec k base_null); [| destruct (Z.ltb_spec base_null k); destruct H1].
  destruct iv as [[| x [| y ys]] | fv | fv | iv]; simpl in *; try discriminate; try contradiction.
  - destruct H1 as [-> | []], H2 as [-> | []]. reflexivity.
  - destruct iv as [[a|] [b|] r md]; simpl in *; try discriminate.
    apply Z.eqb_eq in Hcard; subst b.
    destruct H1 as [H1a [H1b _]], H2 as [H2a [H2b _]]. simpl in *. lia.
Qed.

Theorem cv_cardinal_zero_or_one_sound_float : forall sc v c1 c2,
  wf_cval sc v ->
  cv_cardinal_zero_or_one v = true ->
  gamma_cval v c1 -> gamma_cval v c2 ->
  (match c1, c2 with
   | CCFloat32 f1, CCFloat32 f2 => f1 = f2
   | CCFloat64 f1, CCFloat64 f2 => f1 = f2
   | _, _ => Logic.True
   end).
Proof.
  intros sc [bs org | [| [k iv] [| p ps]]] c1 c2 Hwf Hcard H1 H2;
    destruct c1 as [z1 | f1 | f1 | b1 o1 | g1], c2 as [z2 | f2 | f2 | b2 o2 | g2];
    simpl in *; try exact I; try discriminate; try contradiction.
  - destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (Z.ltb base_null k); contradiction].
    destruct Hwf as [_ Hfa]. inversion Hfa as [| ? ? [_ [Hwiv _]] _]; subst.
    destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
    + destruct H1 as [_ ->], H2 as [_ ->]; reflexivity.
    + destruct fv as [| lo hi hn].
      * unfold FvalSpec.gamma in H1, H2.
        apply (FvalFloat.flt_is_nan_iff 24 128) in H1.
        apply (FvalFloat.flt_is_nan_iff 24 128) in H2. congruence.
      * apply andb_true_iff in Hcard as [Hhn Heq].
        apply negb_true_iff in Hhn; subst hn.
        apply (FvalFloat.flt_eqb_eq 24 128) in Heq; [| lia | lia].
        subst hi. unfold FvalSpec.gamma in H1, H2.
        destruct (FvalFloat.flt_is_nan 24 128 f1); [discriminate |].
        destruct (FvalFloat.flt_is_nan 24 128 f2); [discriminate |].
        destruct H1 as [H1a H1b], H2 as [H2a H2b].
        assert (f1 = lo) by (eapply FvalFloat.flt_le_antisym; [lia | lia | exact H1b | exact H1a]).
        assert (f2 = lo) by (eapply FvalFloat.flt_le_antisym; [lia | lia | exact H2b | exact H2a]).
        congruence.
    + destruct H1 as [_ ->], H2 as [_ ->]; reflexivity.
  - destruct (Z.eqb_spec k base_null) as [-> |]; [| destruct (Z.ltb base_null k); contradiction].
    destruct Hwf as [_ Hfa]. inversion Hfa as [| ? ? [_ [Hwiv _]] _]; subst.
    destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
    + destruct H1 as [_ ->], H2 as [_ ->]; reflexivity.
    + destruct fv as [| lo hi hn].
      * unfold FvalSpec.gamma in H1, H2.
        apply (FvalFloat.flt_is_nan_iff 53 1024) in H1.
        apply (FvalFloat.flt_is_nan_iff 53 1024) in H2. congruence.
      * apply andb_true_iff in Hcard as [Hhn Heq].
        apply negb_true_iff in Hhn; subst hn.
        apply (FvalFloat.flt_eqb_eq 53 1024) in Heq; [| lia | lia].
        subst hi. unfold FvalSpec.gamma in H1, H2.
        destruct (FvalFloat.flt_is_nan 53 1024 f1); [discriminate |].
        destruct (FvalFloat.flt_is_nan 53 1024 f2); [discriminate |].
        destruct H1 as [H1a H1b], H2 as [H2a H2b].
        assert (f1 = lo) by (eapply FvalFloat.flt_le_antisym; [lia | lia | exact H1b | exact H1a]).
        assert (f2 = lo) by (eapply FvalFloat.flt_le_antisym; [lia | lia | exact H2b | exact H2a]).
        congruence.
    + destruct H1 as [_ ->], H2 as [_ ->]; reflexivity.
Qed.

Theorem cv_cardinal_zero_or_one_sound_ptr : forall v b1 o1 b2 o2,
  cv_cardinal_zero_or_one v = true ->
  gamma_cval v (CCPtr b1 o1) ->
  gamma_cval v (CCPtr b2 o2) ->
  b1 = b2 /\ o1 = o2.
Proof.
  intros [bs org | [| [k iv] [| p ps]]] b1 o1 b2 o2 Hcard H1 H2; simpl in *; try discriminate.
  - destruct H1 as [_ []].
  - destruct H1 as [Hb1 H1], H2 as [Hb2 H2].
    destruct (Z.eqb_spec k b1) as [<- |]; [| destruct (Z.ltb b1 k); destruct H1].
    destruct (Z.eqb_spec k b2) as [<- |]; [| destruct (Z.ltb b2 k); destruct H2].
    split; [reflexivity |].
    destruct iv as [[| x [| y ys]] | fv | fv | iv]; simpl in *; try discriminate; try contradiction.
    + destruct H1 as [-> | []], H2 as [-> | []]. reflexivity.
    + destruct iv as [[a|] [b|] r md]; simpl in *; try discriminate.
      apply Z.eqb_eq in Hcard; subst b.
      destruct H1 as [H1a [H1b _]], H2 as [H2a [H2b _]]. simpl in *. lia.
Qed.

Theorem cv_may_reach_sound_ptr : forall sc v b ofs,
  wf_cval sc v ->
  gamma_cval v (CCPtr b ofs) ->
  cv_may_reach b v = true.
Proof.
  intros sc [bs org | m] b ofs Hwf Hgam; simpl in *.
  - destruct Hgam as [Hb Hmem].
    destruct (Z.eqb_spec b base_null); [reflexivity |].
    apply bs_mem_b_iff; assumption.
  - destruct Hgam as [_ Hlk].
    destruct (map_lookup b m); [reflexivity | contradiction].
Qed.

Theorem cv_topify_with_origin_wf : forall sc org v,
  wf_cval sc v -> wf_cval sc (cv_topify_with_origin org v).
Proof.
  intros sc org [bs o | [| p rest]] Hwf.
  - exact Hwf.
  - apply cv_bottom_wf.
  - destruct Hwf as [Hsort _]. apply cv_map_bases_wf; exact Hsort.
Qed.

Theorem cv_topify_with_origin_isotropic : forall org v,
  cv_is_isotropic (cv_topify_with_origin org v) = true.
Proof.
  intros org [bs o | [| p rest]]; reflexivity.
Qed.

Theorem cv_topify_with_origin_sound : forall sc org v c,
  wf_cval sc v ->
  gamma_cval v c ->
  gamma_cval (cv_topify_with_origin org v) c.
Proof.
  intros sc org [bs o | [| p rest]] c Hwf Hgam.
  - exact Hgam.
  - exact Hgam.
  - destruct Hwf as [Hsort _].
    destruct c as [z | f | f | b ofs | bs']; cbn [gamma_cval cv_topify_with_origin] in *;
      try exact I; try contradiction.
    destruct Hgam as [Hb Hlk].
    destruct (map_lookup b (p :: rest)) as [iv|] eqn:Hfind; [| contradiction].
    split; [exact Hb |].
    rewrite cv_map_bases_mem by exact Hsort.
    split; [exact Hb | exists iv; exact Hfind].
Qed.

Theorem cv_filter_base_wf : forall sc p v,
  wf_cval sc v -> wf_cval sc (cv_filter_base p v).
Proof.
  intros sc p [bs org | m] Hwf; simpl in *.
  - apply bs_filter_wf; exact Hwf.
  - destruct Hwf as [Hsort Hfor]. split.
    + apply cv_map_filter_sorted; exact Hsort.
    + apply cv_map_filter_Forall; exact Hfor.
Qed.

Theorem cv_filter_base_sound_ptr : forall sc p v b ofs,
  wf_cval sc v ->
  gamma_cval v (CCPtr b ofs) ->
  p b = true ->
  gamma_cval (cv_filter_base p v) (CCPtr b ofs).
Proof.
  intros sc p [bs org | m] b ofs Hwf Hgam Hp; simpl in *.
  - destruct Hgam as [Hb Hmem]. split; [exact Hb |]. apply bs_filter_sound; assumption.
  - destruct Hwf as [Hsort _]. destruct Hgam as [Hb Hlk].
    split; [exact Hb |]. rewrite cv_map_filter_lookup by exact Hsort.
    rewrite Hp. exact Hlk.
Qed.

Theorem cv_filter_base_sound_int : forall sc p v z,
  wf_cval sc v ->
  gamma_cval v (CCInt z) ->
  p base_null = true ->
  gamma_cval (cv_filter_base p v) (CCInt z).
Proof.
  intros sc p [bs org | m] z Hwf Hgam Hp; simpl in *; [exact I |].
  destruct Hwf as [Hsort _]. rewrite cv_map_filter_lookup by exact Hsort.
  rewrite Hp. exact Hgam.
Qed.

Theorem cv_remove_escaping_locals_wf : forall sc is_local v,
  wf_cval sc v -> wf_cval sc (cv_remove_escaping_locals is_local v).
Proof.
  intros sc is_local v Hwf. apply cv_filter_base_wf; exact Hwf.
Qed.

Theorem cv_remove_escaping_locals_sound_int : forall sc is_local v z,
  wf_cval sc v ->
  gamma_cval v (CCInt z) ->
  gamma_cval (cv_remove_escaping_locals is_local v) (CCInt z).
Proof.
  intros sc is_local v z Hwf Hgam.
  eapply cv_filter_base_sound_int; eauto.
Qed.

Theorem cv_remove_escaping_locals_sound_ptr : forall sc is_local v b ofs,
  wf_cval sc v ->
  gamma_cval v (CCPtr b ofs) ->
  is_local b = false ->
  gamma_cval (cv_remove_escaping_locals is_local v) (CCPtr b ofs).
Proof.
  intros sc is_local v b ofs Hwf Hgam Hloc.
  eapply cv_filter_base_sound_ptr; eauto.
  rewrite Hloc. simpl. rewrite orb_true_r. reflexivity.
Qed.

Theorem cv_replace_base_wf : forall sc b_old b_new v,
  wf_cval sc v -> wf_cval sc (cv_replace_base b_old b_new v).
Proof.
  intros sc b_old b_new v Hwf. unfold cv_replace_base.
  destruct (Z.leb_spec b_old 0); simpl; [exact Hwf |].
  destruct (Z.leb_spec b_new 0); simpl; [exact Hwf |].
  destruct (Z.eqb_spec b_old b_new); simpl; [exact Hwf |].
  destruct v as [bs org | m]; simpl in *.
  - destruct (bs_mem_b b_old bs); [| exact Hwf].
    apply bs_union_wf; [apply bs_remove_wf; exact Hwf | apply bs_singleton_wf].
  - destruct Hwf as [Hsort Hfor].
    destruct (map_lookup b_old m) as [iv_old|] eqn:Hlk; [| split; assumption].
    assert (Hsort1 : sorted_strict (map fst (cv_map_remove b_old m)))
      by (apply cv_map_remove_sorted; exact Hsort).
    assert (Hfor1 : Forall (wf_cval_entry sc) (cv_map_remove b_old m))
      by (apply cv_map_remove_Forall; exact Hfor).
    apply map_lookup_In in Hlk; [| exact Hsort].
    rewrite Forall_forall in Hfor.
    pose proof (Hfor (b_old, iv_old) Hlk) as (_ & Hwf_old & Hnb_old & Hio_old).
    simpl in Hwf_old, Hnb_old, Hio_old.
    destruct (map_lookup b_new (cv_map_remove b_old m)) as [iv_new|] eqn:Hlk2.
    + apply map_lookup_In in Hlk2; [| exact Hsort1].
      rewrite Forall_forall in Hfor1.
      pose proof (Hfor1 (b_new, iv_new) Hlk2) as (_ & Hwf_new & _ & _).
      simpl in Hwf_new.
      split.
      * apply cv_map_insert_sorted; exact Hsort1.
      * apply cv_map_insert_Forall; [| rewrite Forall_forall; exact Hfor1].
        unfold wf_cval_entry; simpl.
        split; [lia | split; [| split; [exact I | intro; exact I]]].
        apply IvalLattice.join_wf; apply (ival_to_itv_over_wf sc); assumption.
    + split.
      * apply cv_map_insert_sorted; exact Hsort1.
      * apply cv_map_insert_Forall; [| exact Hfor1].
        unfold wf_cval_entry; simpl.
        split; [lia | split; [exact Hwf_old | split; [exact Hnb_old | intro; apply Hio_old; lia]]].
Qed.

Theorem cv_replace_base_sound_ptr : forall sc b_old b_new v b ofs,
  wf_cval sc v ->
  0 < b_old -> 0 < b_new ->
  gamma_cval v (CCPtr b ofs) ->
  gamma_cval (cv_replace_base b_old b_new v)
             (CCPtr (if Z.eqb b b_old then b_new else b) ofs).
Proof.
  intros sc b_old b_new v b ofs Hwf Hold Hnew Hgam.
  unfold cv_replace_base.
  destruct (Z.leb_spec b_old 0); [lia |].
  destruct (Z.leb_spec b_new 0); [lia |].
  destruct (Z.eqb_spec b_old b_new) as [Heq | Hne]; simpl.
  - subst b_new. destruct (Z.eqb_spec b b_old); [subst; exact Hgam | exact Hgam].
  - destruct v as [bs org | m]; simpl in *.
    + destruct Hgam as [Hb Hmem].
      destruct (Z.eqb_spec b b_old) as [-> | Hnb].
      * assert (Hmem_b : bs_mem_b b_old bs = true) by (apply bs_mem_b_iff; assumption).
        rewrite Hmem_b. split; [exact Hnew |].
        rewrite bs_union_mem by (try apply bs_remove_wf; try apply bs_singleton_wf; exact Hwf).
        right. rewrite bs_singleton_mem. split; [exact Hnew | reflexivity].
      * destruct (bs_mem_b b_old bs); [| split; assumption].
        split; [exact Hb |].
        rewrite bs_union_mem by (try apply bs_remove_wf; try apply bs_singleton_wf; exact Hwf).
        left. apply bs_remove_sound; assumption.
    + destruct Hwf as [Hsort Hfor].
      destruct Hgam as [Hb Hlk].
      assert (Hsort1 : sorted_strict (map fst (cv_map_remove b_old m)))
        by (apply cv_map_remove_sorted; exact Hsort).
      destruct (map_lookup b_old m) as [iv_old|] eqn:Hlk_old.
      * destruct (map_lookup b_new (cv_map_remove b_old m)) as [iv_new|] eqn:Hlk_new.
        -- destruct (Z.eqb_spec b b_old) as [-> | Hnb].
           ++ split; [exact Hnew |].
              rewrite cv_map_insert_lookup by exact Hsort1.
              rewrite Z.eqb_refl.
              rewrite Hlk_old in Hlk.
              apply map_lookup_In in Hlk_old; [| exact Hsort].
              rewrite Forall_forall in Hfor.
              pose proof (Hfor (b_old, iv_old) Hlk_old) as (_ & Hwf_old & _ & _).
              apply map_lookup_In in Hlk_new; [| exact Hsort1].
              assert (Hfor1 : Forall (wf_cval_entry sc) (cv_map_remove b_old m))
                by (apply cv_map_remove_Forall; rewrite Forall_forall; exact Hfor).
              rewrite Forall_forall in Hfor1.
              pose proof (Hfor1 (b_new, iv_new) Hlk_new) as (_ & Hwf_new & _ & _).
              simpl in *.
              apply IvalLattice.join_sound_l; try (apply (ival_to_itv_over_wf sc); assumption).
              apply (ival_to_itv_over_sound sc); assumption.
           ++ split; [exact Hb |].
              rewrite cv_map_insert_lookup by exact Hsort1.
              destruct (Z.eqb_spec b b_new) as [-> | Hnb2].
              ** rewrite cv_map_remove_lookup in Hlk_new by exact Hsort.
                 destruct (Z.eqb_spec b_new b_old); [lia |].
                 rewrite Hlk_new in Hlk.
                 apply map_lookup_In in Hlk_old; [| exact Hsort].
                 apply map_lookup_In in Hlk_new; [| exact Hsort].
                 rewrite Forall_forall in Hfor.
                 pose proof (Hfor (b_old, iv_old) Hlk_old) as (_ & Hwf_old & _ & _).
                 pose proof (Hfor (b_new, iv_new) Hlk_new) as (_ & Hwf_new & _ & _).
                 simpl in *.
                 apply IvalLattice.join_sound_r; try (apply (ival_to_itv_over_wf sc); assumption).
                 apply (ival_to_itv_over_sound sc); assumption.
              ** rewrite cv_map_remove_lookup by exact Hsort.
                 destruct (Z.eqb_spec b b_old); [lia | exact Hlk].
        -- destruct (Z.eqb_spec b b_old) as [-> | Hnb].
           ++ split; [exact Hnew |].
              rewrite cv_map_insert_lookup by exact Hsort1.
              rewrite Z.eqb_refl. rewrite Hlk_old in Hlk. exact Hlk.
           ++ split; [exact Hb |].
              rewrite cv_map_insert_lookup by exact Hsort1.
              destruct (Z.eqb_spec b b_new) as [-> | Hnb2].
              ** rewrite cv_map_remove_lookup in Hlk_new by exact Hsort.
                 destruct (Z.eqb_spec b_new b_old); [lia |].
                 rewrite Hlk_new in Hlk. contradiction.
              ** rewrite cv_map_remove_lookup by exact Hsort.
                 destruct (Z.eqb_spec b b_old); [lia | exact Hlk].
      * destruct (Z.eqb_spec b b_old) as [-> | Hnb].
        -- rewrite Hlk_old in Hlk. contradiction.
        -- split; assumption.
Qed.
