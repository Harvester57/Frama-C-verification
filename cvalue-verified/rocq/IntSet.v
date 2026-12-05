From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require Import IvalSpec.
From CvalueVerified Require Import CvalTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Canonical sorted strictly ascending integer sets (Int_set).               *)
(** 100% discrete; every theorem is Closed under the global context.          *)
(** ========================================================================= *)

(** Helper lemmas on [sorted_strict]. *)

Lemma sorted_strict_cons_iff : forall x xs,
  sorted_strict (x :: xs) <->
  (sorted_strict xs /\ forall z, In z xs -> x < z).
Proof.
  intros x xs. split.
  - intro H. split.
    + eapply sorted_strict_tail; eauto.
    + intros z Hin. eapply sorted_strict_hd_lt; eauto.
  - intros [Hsort Hlt]. destruct xs as [| y ys]; simpl in *.
    + exact I.
    + split; [apply Hlt; left; reflexivity | exact Hsort].
Qed.

Lemma sorted_strict_filter : forall (p : Z -> bool) l,
  sorted_strict l -> sorted_strict (filter p l).
Proof.
  intros p l. induction l as [| x xs IH]; intro Hsort; simpl.
  - exact I.
  - apply sorted_strict_cons_iff in Hsort. destruct Hsort as [Hxs Hlt].
    destruct (p x).
    + apply sorted_strict_cons_iff. split.
      * apply IH. exact Hxs.
      * intros z Hin. apply filter_In in Hin. destruct Hin as [Hin _].
        apply Hlt. exact Hin.
    + apply IH. exact Hxs.
Qed.

Lemma filter_length_le : forall {A : Type} (p : A -> bool) (l : list A),
  (length (filter p l) <= length l)%nat.
Proof.
  intros A p l. induction l as [| x xs IH]; simpl.
  - lia.
  - destruct (p x); simpl; lia.
Qed.

(** ========================================================================= *)
(** Core constructors and membership                                          *)
(** ========================================================================= *)

Definition is_empty : int_set := [].

Definition is_singleton (z : Z) : int_set := [z].

Fixpoint is_insert (z : Z) (s : int_set) : int_set :=
  match s with
  | [] => [z]
  | x :: xs =>
      if Z.ltb z x then z :: x :: xs
      else if Z.eqb z x then x :: xs
      else x :: is_insert z xs
  end.

Fixpoint is_of_list (l : list Z) : int_set :=
  match l with
  | [] => []
  | x :: xs => is_insert x (is_of_list xs)
  end.

Fixpoint is_mem (z : Z) (s : int_set) : bool :=
  match s with
  | [] => false
  | x :: xs =>
      if Z.ltb z x then false
      else if Z.eqb z x then true
      else is_mem z xs
  end.

Fixpoint is_subset_aux (s1 s2 : int_set) : bool :=
  match s1 with
  | [] => true
  | x :: xs =>
      (fix go (l2 : int_set) : bool :=
         match l2 with
         | [] => false
         | y :: ys =>
             if Z.ltb x y then false
             else if Z.eqb x y then is_subset_aux xs ys
             else go ys
         end) s2
  end.

Definition is_subset (s1 s2 : int_set) : bool :=
  is_subset_aux s1 s2.

Fixpoint is_union (s1 : int_set) : int_set -> int_set :=
  match s1 with
  | [] => fun s2 => s2
  | x :: xs =>
      fix go (s2 : int_set) : int_set :=
        match s2 with
        | [] => x :: xs
        | y :: ys =>
            if Z.ltb x y then x :: is_union xs (y :: ys)
            else if Z.eqb x y then x :: is_union xs ys
            else y :: go ys
        end
  end.

Fixpoint is_inter (s1 : int_set) : int_set -> int_set :=
  match s1 with
  | [] => fun _ => []
  | x :: xs =>
      fix go (s2 : int_set) : int_set :=
        match s2 with
        | [] => []
        | y :: ys =>
            if Z.ltb x y then is_inter xs (y :: ys)
            else if Z.eqb x y then x :: is_inter xs ys
            else go ys
        end
  end.

Definition is_filter (p : Z -> bool) (s : int_set) : int_set :=
  filter p s.

Definition is_map (f : Z -> Z) (s : int_set) : int_set :=
  is_of_list (map f s).

Definition is_map2 (f : Z -> Z -> Z) (s1 s2 : int_set) : int_set :=
  is_of_list (flat_map (fun x => map (fun y => f x y) s2) s1).

Definition is_min (s : int_set) : option Z :=
  match s with
  | [] => None
  | x :: _ => Some x
  end.

Fixpoint is_last (d : Z) (l : list Z) : Z :=
  match l with
  | [] => d
  | x :: xs => is_last x xs
  end.

Definition is_max (s : int_set) : option Z :=
  match s with
  | [] => None
  | x :: xs => Some (is_last x xs)
  end.

Definition is_intersects (s1 s2 : int_set) : bool :=
  match is_inter s1 s2 with
  | [] => false
  | _ :: _ => true
  end.

Fixpoint is_eqb (s1 s2 : int_set) : bool :=
  match s1, s2 with
  | [], [] => true
  | x :: xs, y :: ys => Z.eqb x y && is_eqb xs ys
  | _, _ => false
  end.

Definition is_cardinal_zero_or_one (s : int_set) : bool :=
  match s with
  | [] | [_] => true
  | _ => false
  end.

Definition is_contains_non_zero (s : int_set) : bool :=
  existsb (fun z => negb (Z.eqb z 0)) s.

(** ========================================================================= *)
(** Proofs for basic operations                                               *)
(** ========================================================================= *)

Theorem is_empty_wf : forall sc, 0 <= sc -> wf_int_set sc is_empty.
Proof.
  intros sc Hsc. split; [exact I | simpl; lia].
Qed.

Theorem is_empty_sound : forall z, ~ gamma_int_set is_empty z.
Proof.
  intros z Hin. exact Hin.
Qed.

Theorem is_singleton_wf : forall sc z, 1 <= sc -> wf_int_set sc (is_singleton z).
Proof.
  intros sc z Hsc. split; [exact I | simpl; lia].
Qed.

Theorem is_singleton_sound : forall z x,
  gamma_int_set (is_singleton z) x <-> x = z.
Proof.
  intros z x. unfold gamma_int_set, is_singleton. simpl.
  split; [intros [H | []]; symmetry; exact H | intros ->; left; reflexivity].
Qed.

Lemma is_insert_In : forall z s x,
  In x (is_insert z s) <-> x = z \/ In x s.
Proof.
  intros z s. induction s as [| y ys IH]; intro x; simpl.
  - split; [intros [<- | []]; left; reflexivity | intros [-> | []]; left; reflexivity].
  - destruct (Z.ltb_spec z y) as [Hlt | Hge].
    + simpl. split; [intros [<- | [<- | H]]; auto | intros [-> | [<- | H]]; auto].
    + destruct (Z.eqb_spec z y) as [Heq | Hne].
      * subst. simpl. split; [intros [<- | H]; auto | intros [-> | [<- | H]]; auto].
      * simpl. rewrite IH. split; [intros [<- | [-> | H]]; auto | intros [-> | [<- | H]]; auto].
Qed.

Theorem is_insert_sorted : forall z s,
  sorted_strict s -> sorted_strict (is_insert z s).
Proof.
  intros z s. induction s as [| y ys IH]; intro Hsort; simpl.
  - exact I.
  - destruct (Z.ltb_spec z y) as [Hlt | Hge].
    + simpl. split; assumption.
    + destruct (Z.eqb_spec z y) as [Heq | Hne].
      * exact Hsort.
      * apply sorted_strict_cons_iff in Hsort. destruct Hsort as [Hys Hlt_y].
        apply sorted_strict_cons_iff. split.
        -- apply IH. exact Hys.
        -- intros w Hw. apply is_insert_In in Hw.
           destruct Hw as [-> | Hw]; [lia | apply Hlt_y; exact Hw].
Qed.

Lemma is_insert_length : forall z s,
  (length (is_insert z s) <= S (length s))%nat.
Proof.
  intros z s. induction s as [| y ys IH]; simpl.
  - lia.
  - destruct (Z.ltb z y); [simpl; lia |].
    destruct (Z.eqb z y); [simpl; lia |].
    simpl. lia.
Qed.

Theorem is_insert_wf : forall sc z s,
  wf_int_set sc s ->
  Z.of_nat (length (is_insert z s)) <= sc ->
  wf_int_set sc (is_insert z s).
Proof.
  intros sc z s [Hsort _] Hlen.
  split; [apply is_insert_sorted; exact Hsort | exact Hlen].
Qed.

Theorem is_insert_sound : forall z s x,
  gamma_int_set (is_insert z s) x <-> x = z \/ gamma_int_set s x.
Proof.
  intros z s x. apply is_insert_In.
Qed.

Theorem is_of_list_sorted : forall l,
  sorted_strict (is_of_list l).
Proof.
  induction l as [| x xs IH]; simpl.
  - exact I.
  - apply is_insert_sorted. exact IH.
Qed.

Theorem is_of_list_sound : forall l x,
  gamma_int_set (is_of_list l) x <-> In x l.
Proof.
  induction l as [| y ys IH]; intro x; simpl.
  - reflexivity.
  - unfold gamma_int_set in *. rewrite is_insert_In, IH.
    split; intros [H | H]; [left; symmetry; exact H | right; exact H
                         | left; symmetry; exact H | right; exact H].
Qed.

Theorem is_of_list_wf : forall sc l,
  Z.of_nat (length (is_of_list l)) <= sc ->
  wf_int_set sc (is_of_list l).
Proof.
  intros sc l Hlen. split; [apply is_of_list_sorted | exact Hlen].
Qed.

Theorem is_mem_iff : forall z s,
  sorted_strict s ->
  (is_mem z s = true <-> gamma_int_set s z).
Proof.
  intros z s. induction s as [| x xs IH]; intro Hsort; simpl.
  - split; [discriminate | contradiction].
  - apply sorted_strict_cons_iff in Hsort. destruct Hsort as [Hxs Hlt].
    destruct (Z.ltb_spec z x) as [Hzx | Hxz].
    + split; [discriminate |].
      intros [Heq | Hin]; [lia | specialize (Hlt z Hin); lia].
    + destruct (Z.eqb_spec z x) as [Heq | Hne].
      * subst. split; [intros _; left; reflexivity | intros _; reflexivity].
      * rewrite IH by exact Hxs.
        split; [intro H; right; exact H |].
        intros [Heq | Hin]; [lia | exact Hin].
Qed.

Theorem is_subset_iff : forall s1 s2,
  sorted_strict s1 -> sorted_strict s2 ->
  (is_subset s1 s2 = true <-> forall z, gamma_int_set s1 z -> gamma_int_set s2 z).
Proof.
  unfold is_subset, gamma_int_set.
  induction s1 as [| x xs IH1]; intros s2 Hsort1 Hsort2; simpl.
  - split; [intros _ z [] | intros _; reflexivity].
  - apply sorted_strict_cons_iff in Hsort1. destruct Hsort1 as [Hxs Hlt1].
    induction s2 as [| y ys IH2]; simpl.
    + split; [discriminate |].
      intro H. exfalso. apply (H x). left. reflexivity.
    + apply sorted_strict_cons_iff in Hsort2. destruct Hsort2 as [Hys Hlt2].
      destruct (Z.ltb_spec x y) as [Hxy | Hyx].
      * split; [discriminate |].
        intro H. exfalso.
        destruct (H x (or_introl eq_refl)) as [Heq | Hin]; [lia |].
        specialize (Hlt2 x Hin). lia.
      * destruct (Z.eqb_spec x y) as [Heq | Hne].
        -- subst y. rewrite IH1 by assumption.
           split.
           ++ intros Hsub z [Hz | Hz].
              ** left. exact Hz.
              ** right. apply Hsub. exact Hz.
           ++ intros Hsub z Hz.
              destruct (Hsub z (or_intror Hz)) as [Heq | Hin].
              ** subst z. specialize (Hlt1 x Hz). lia.
              ** exact Hin.
        -- rewrite IH2 by exact Hys.
           split.
           ++ intros Hsub z Hz. right. apply Hsub. exact Hz.
           ++ intros Hsub z Hz.
              destruct (Hsub z Hz) as [Heq | Hin].
              ** subst z. destruct Hz as [Heq' | Hin']; [lia |].
                 specialize (Hlt1 y Hin'). lia.
              ** exact Hin.
Qed.

Lemma is_union_In : forall s1 s2 z,
  In z (is_union s1 s2) <-> In z s1 \/ In z s2.
Proof.
  induction s1 as [| x xs IH1]; intros s2 z; simpl.
  - tauto.
  - induction s2 as [| y ys IH2]; simpl.
    + tauto.
    + destruct (Z.ltb_spec x y) as [Hxy | Hyx].
      * simpl. rewrite IH1. simpl. tauto.
      * destruct (Z.eqb_spec x y) as [Heq | Hne].
        -- subst y. simpl. rewrite IH1. tauto.
        -- simpl. rewrite IH2. simpl. tauto.
Qed.

Theorem is_union_sorted : forall s1 s2,
  sorted_strict s1 -> sorted_strict s2 ->
  sorted_strict (is_union s1 s2).
Proof.
  induction s1 as [| x xs IH1]; intros s2 Hsort1 Hsort2; simpl.
  - exact Hsort2.
  - induction s2 as [| y ys IH2]; simpl.
    + exact Hsort1.
    + pose proof Hsort1 as Hsort1'.
      pose proof Hsort2 as Hsort2'.
      apply sorted_strict_cons_iff in Hsort1'. destruct Hsort1' as [Hxs Hlt1].
      apply sorted_strict_cons_iff in Hsort2'. destruct Hsort2' as [Hys Hlt2].
      destruct (Z.ltb_spec x y) as [Hxy | Hyx].
      * apply sorted_strict_cons_iff. split.
        -- apply IH1; assumption.
        -- intros z Hz. apply is_union_In in Hz.
           destruct Hz as [Hz | [Heq | Hz]].
           ++ apply Hlt1; exact Hz.
           ++ lia.
           ++ specialize (Hlt2 z Hz). lia.
      * destruct (Z.eqb_spec x y) as [Heq | Hne].
        -- subst y. apply sorted_strict_cons_iff. split.
           ++ apply IH1; assumption.
           ++ intros z Hz. apply is_union_In in Hz.
              destruct Hz as [Hz | Hz]; [apply Hlt1 | apply Hlt2]; exact Hz.
        -- apply sorted_strict_cons_iff. split.
           ++ apply IH2; exact Hys.
           ++ intros z Hz.
              assert (Hz' : In z (is_union (x :: xs) ys)) by exact Hz.
              apply is_union_In in Hz'.
              destruct Hz' as [[Heq | Hz''] | Hz''].
              ** lia.
              ** specialize (Hlt1 z Hz''). lia.
              ** apply Hlt2; exact Hz''.
Qed.

Theorem is_union_sound : forall s1 s2 z,
  gamma_int_set (is_union s1 s2) z <-> gamma_int_set s1 z \/ gamma_int_set s2 z.
Proof.
  intros s1 s2 z. apply is_union_In.
Qed.

Lemma is_inter_In : forall s1 s2 z,
  sorted_strict s1 -> sorted_strict s2 ->
  (In z (is_inter s1 s2) <-> In z s1 /\ In z s2).
Proof.
  induction s1 as [| x xs IH1]; intros s2 z Hsort1 Hsort2; simpl.
  - tauto.
  - apply sorted_strict_cons_iff in Hsort1. destruct Hsort1 as [Hxs Hlt1].
    induction s2 as [| y ys IH2]; simpl.
    + tauto.
    + pose proof Hsort2 as Hsort2'.
      apply sorted_strict_cons_iff in Hsort2'. destruct Hsort2' as [Hys Hlt2].
      destruct (Z.ltb_spec x y) as [Hxy | Hyx].
      * rewrite IH1 by assumption. simpl.
        split; [intros [H1 H2]; split; [right; exact H1 | exact H2] |].
        intros [[Heq | H1] [Heq2 | H2]].
        -- lia.
        -- subst z. specialize (Hlt2 x H2). lia.
        -- split; [exact H1 | left; exact Heq2].
        -- split; [exact H1 | right; exact H2].
      * destruct (Z.eqb_spec x y) as [Heq | Hne].
        -- subst y. simpl. rewrite IH1 by assumption.
           split.
           ++ intros [Hz | [H1 H2]]; [subst; split; left; reflexivity | split; right; assumption].
           ++ intros [[H1 | H1] [H2 | H2]].
              ** left. exact H1.
              ** subst z. specialize (Hlt2 x H2). lia.
              ** subst z. specialize (Hlt1 x H1). lia.
              ** right. split; assumption.
        -- rewrite IH2 by exact Hys. simpl.
           split; [intros [H1 H2]; split; [exact H1 | right; exact H2] |].
           intros [[Heq | H1] [Heq2 | H2]].
           ++ lia.
           ++ split; [left; exact Heq | exact H2].
           ++ subst z. specialize (Hlt1 y H1). lia.
           ++ split; [right; exact H1 | exact H2].
Qed.

Theorem is_inter_sorted : forall s1 s2,
  sorted_strict s1 -> sorted_strict s2 ->
  sorted_strict (is_inter s1 s2).
Proof.
  induction s1 as [| x xs IH1]; intros s2 Hsort1 Hsort2; simpl.
  - exact I.
  - pose proof Hsort1 as Hsort1'.
    apply sorted_strict_cons_iff in Hsort1'. destruct Hsort1' as [Hxs Hlt1].
    induction s2 as [| y ys IH2]; simpl.
    + exact I.
    + pose proof Hsort2 as Hsort2'.
      apply sorted_strict_cons_iff in Hsort2'. destruct Hsort2' as [Hys Hlt2].
      destruct (Z.ltb_spec x y) as [Hxy | Hyx].
      * apply IH1; assumption.
      * destruct (Z.eqb_spec x y) as [Heq | Hne].
        -- subst y. apply sorted_strict_cons_iff. split.
           ++ apply IH1; assumption.
           ++ intros z Hz. apply is_inter_In in Hz; try assumption.
              destruct Hz as [Hz _]. apply Hlt1. exact Hz.
        -- apply IH2; exact Hys.
Qed.

Lemma is_inter_length_le_l : forall s1 s2,
  (length (is_inter s1 s2) <= length s1)%nat.
Proof.
  induction s1 as [| x xs IH1]; intro s2; simpl.
  - lia.
  - induction s2 as [| y ys IH2]; simpl.
    + lia.
    + destruct (Z.ltb x y).
      * specialize (IH1 (y :: ys)). lia.
      * destruct (Z.eqb x y).
        -- simpl. specialize (IH1 ys). lia.
        -- exact IH2.
Qed.

Theorem is_inter_wf : forall sc s1 s2,
  wf_int_set sc s1 -> wf_int_set sc s2 ->
  wf_int_set sc (is_inter s1 s2).
Proof.
  intros sc s1 s2 [Hsort1 Hlen1] [Hsort2 _].
  split.
  - apply is_inter_sorted; assumption.
  - pose proof (is_inter_length_le_l s1 s2). lia.
Qed.

Theorem is_inter_sound : forall s1 s2 z,
  sorted_strict s1 -> sorted_strict s2 ->
  (gamma_int_set (is_inter s1 s2) z <-> gamma_int_set s1 z /\ gamma_int_set s2 z).
Proof.
  intros s1 s2 z H1 H2. apply is_inter_In; assumption.
Qed.

Theorem is_intersects_iff : forall s1 s2,
  sorted_strict s1 -> sorted_strict s2 ->
  (is_intersects s1 s2 = true <-> exists z, gamma_int_set s1 z /\ gamma_int_set s2 z).
Proof.
  intros s1 s2 H1 H2. unfold is_intersects.
  destruct (is_inter s1 s2) as [| w ws] eqn:Heq.
  - split; [discriminate |].
    intros [z [Hz1 Hz2]].
    assert (Hin : In z (is_inter s1 s2)) by (apply is_inter_In; try assumption; split; assumption).
    rewrite Heq in Hin. contradiction.
  - split; [intros _ | intros _; reflexivity].
    exists w. apply is_inter_In; try assumption.
    rewrite Heq. left. reflexivity.
Qed.

Theorem is_filter_wf : forall sc p s,
  wf_int_set sc s -> wf_int_set sc (is_filter p s).
Proof.
  intros sc p s [Hsort Hlen]. split.
  - apply sorted_strict_filter. exact Hsort.
  - unfold is_filter. pose proof (filter_length_le p s). lia.
Qed.

Theorem is_filter_sound : forall p s z,
  gamma_int_set (is_filter p s) z <-> gamma_int_set s z /\ p z = true.
Proof.
  intros p s z. unfold gamma_int_set, is_filter. apply filter_In.
Qed.

Theorem is_map_sorted : forall f s,
  sorted_strict (is_map f s).
Proof.
  intros f s. apply is_of_list_sorted.
Qed.

Theorem is_map_sound : forall f s z,
  gamma_int_set (is_map f s) z <-> exists x, gamma_int_set s x /\ f x = z.
Proof.
  intros f s z. unfold is_map. rewrite is_of_list_sound, in_map_iff.
  split; intros [x [H1 H2]]; exists x; split; assumption.
Qed.

Theorem is_map2_sorted : forall f s1 s2,
  sorted_strict (is_map2 f s1 s2).
Proof.
  intros f s1 s2. apply is_of_list_sorted.
Qed.

Theorem is_map2_sound : forall f s1 s2 z,
  gamma_int_set (is_map2 f s1 s2) z <->
  exists x y, gamma_int_set s1 x /\ gamma_int_set s2 y /\ f x y = z.
Proof.
  intros f s1 s2 z. unfold is_map2. rewrite is_of_list_sound.
  rewrite in_flat_map. split.
  - intros [x [Hx Hin]]. apply in_map_iff in Hin.
    destruct Hin as [y [Hfy Hy]]. exists x, y. repeat split; assumption.
  - intros [x [y [Hx [Hy Hf]]]]. exists x. split; [exact Hx |].
    apply in_map_iff. exists y. split; assumption.
Qed.

Theorem is_eqb_eq : forall s1 s2,
  is_eqb s1 s2 = true <-> s1 = s2.
Proof.
  induction s1 as [| x xs IH]; intros [| y ys]; simpl.
  - split; reflexivity.
  - split; discriminate.
  - split; discriminate.
  - rewrite andb_true_iff, Z.eqb_eq, IH.
    split; [intros [-> ->]; reflexivity | intro H; inversion H; split; reflexivity].
Qed.

Theorem is_contains_non_zero_iff : forall s,
  is_contains_non_zero s = true <-> exists z, gamma_int_set s z /\ z <> 0.
Proof.
  intro s. unfold is_contains_non_zero, gamma_int_set.
  rewrite existsb_exists. split.
  - intros [z [Hz Hne]]. rewrite negb_true_iff, Z.eqb_neq in Hne.
    exists z. split; assumption.
  - intros [z [Hz Hne]]. exists z. split; [exact Hz |].
    rewrite negb_true_iff, Z.eqb_neq. exact Hne.
Qed.

Lemma is_last_In : forall d l,
  In (is_last d l) (d :: l).
Proof.
  intros d l. revert d. induction l as [| x xs IH]; intro d; simpl.
  - left. reflexivity.
  - right. apply IH.
Qed.

Lemma is_last_ge : forall d l z,
  sorted_strict (d :: l) -> In z (d :: l) -> z <= is_last d l.
Proof.
  intros d l. revert d. induction l as [| x xs IH]; intros d z Hsort Hin; simpl in *.
  - destruct Hin as [<- | []]; lia.
  - destruct Hsort as [Hdx Hsort_xs].
    destruct Hin as [<- | Hin'].
    + assert (Hx : x <= is_last x xs) by (apply IH; [exact Hsort_xs | left; reflexivity]).
      lia.
    + apply IH; assumption.
Qed.

Theorem is_min_spec : forall s a,
  sorted_strict s -> is_min s = Some a ->
  gamma_int_set s a /\ forall z, gamma_int_set s z -> a <= z.
Proof.
  intros [| x xs] a Hsort Heq; simpl in Heq; [discriminate |].
  inversion Heq; subst; clear Heq.
  split; [left; reflexivity |].
  intros z [-> | Hin]; [lia |].
  pose proof (sorted_strict_hd_lt a xs z Hsort Hin). lia.
Qed.

Theorem is_max_spec : forall s b,
  sorted_strict s -> is_max s = Some b ->
  gamma_int_set s b /\ forall z, gamma_int_set s z -> z <= b.
Proof.
  intros [| x xs] b Hsort Heq; simpl in Heq; [discriminate |].
  inversion Heq; subst; clear Heq.
  split; [apply is_last_In | intros z Hz; apply is_last_ge; assumption].
Qed.

(** ========================================================================= *)
(** Exact hull [is_to_itv] with gcd modulus & demotion [is_of_itv_opt]        *)
(** ========================================================================= *)

Fixpoint gcd_diffs (base acc : Z) (l : list Z) : Z :=
  match l with
  | [] => acc
  | y :: ys => gcd_diffs base (Z.gcd acc (y - base)) ys
  end.

Definition is_to_itv (s : int_set) : IvalSpec.itv :=
  match s with
  | [] => IvalSpec.top
  | [x] => IvalSpec.inject_singleton x
  | x :: xs =>
      let mx := is_last x xs in
      let g := gcd_diffs x 0 xs in
      let m := if Z.leb g 0 then 1 else g in
      let r := Z.modulo x m in
      IvalSpec.mk_itv (Some x) (Some mx) r m
  end.

Lemma gcd_diffs_nonneg : forall base acc l,
  0 <= acc -> 0 <= gcd_diffs base acc l.
Proof.
  intros base acc l. revert acc. induction l as [| y ys IH]; intros acc Hacc; simpl.
  - exact Hacc.
  - apply IH. apply Z.gcd_nonneg.
Qed.

Lemma gcd_diffs_pos : forall base acc l,
  0 < acc -> 0 < gcd_diffs base acc l.
Proof.
  intros base acc l. revert acc. induction l as [| y ys IH]; intros acc Hacc; simpl.
  - exact Hacc.
  - apply IH. apply IvalSpec.gcd_pos_l. exact Hacc.
Qed.

Lemma gcd_diffs_divide_acc : forall base acc l,
  Z.divide (gcd_diffs base acc l) acc.
Proof.
  intros base acc l. revert acc. induction l as [| y ys IH]; intros acc; simpl.
  - apply Z.divide_refl.
  - eapply Z.divide_trans; [apply IH | apply Z.gcd_divide_l].
Qed.

Lemma gcd_diffs_divide_In : forall base acc l z,
  In z l -> Z.divide (gcd_diffs base acc l) (z - base).
Proof.
  intros base acc l. revert acc. induction l as [| y ys IH]; intros acc z Hin; simpl in *.
  - contradiction.
  - destruct Hin as [<- | Hin'].
    + eapply Z.divide_trans; [apply gcd_diffs_divide_acc | apply Z.gcd_divide_r].
    + apply IH. exact Hin'.
Qed.

Theorem is_to_itv_wf : forall s,
  sorted_strict s -> IvalSpec.wf (is_to_itv s).
Proof.
  intros [| x [| y ys]] Hsort; simpl.
  - apply IvalSpec.top_wf.
  - apply IvalSpec.inject_singleton_wf.
  - destruct Hsort as [Hxy Hsort_y].
    set (g := gcd_diffs x (Z.abs (y - x)) ys) in *.
    assert (Hg_pos : 0 < g).
    { unfold g. apply gcd_diffs_pos. rewrite Z.abs_eq by lia. lia. }
    destruct (Z.leb_spec g 0); [lia |].
    unfold IvalSpec.wf; simpl.
    pose proof (Z.mod_pos_bound x g Hg_pos) as Hr_bd.
    assert (Hlast_in : In (is_last y ys) (y :: ys)) by apply is_last_In.
    assert (Hlast_ge : x <= is_last y ys).
    { apply is_last_ge with (d := x) (l := y :: ys); [split; assumption | left; reflexivity]. }
    assert (Hdiv : Z.divide g (is_last y ys - x)).
    { change g with (gcd_diffs x 0 (y :: ys)).
      apply gcd_diffs_divide_In. exact Hlast_in. }
    repeat split; try lia; try reflexivity.
    apply IvalSpec.mod_eq_iff_divide; [exact Hg_pos | exact Hdiv].
Qed.

Theorem is_to_itv_sound : forall s z,
  sorted_strict s ->
  gamma_int_set s z ->
  IvalSpec.gamma (is_to_itv s) z.
Proof.
  intros [| x [| y ys]] z Hsort Hin; simpl in *.
  - contradiction.
  - destruct Hin as [<- | []].
    apply IvalSpec.inject_singleton_sound. reflexivity.
  - destruct Hsort as [Hxy Hsort_y].
    set (g := gcd_diffs x (Z.abs (y - x)) ys) in *.
    assert (Hg_pos : 0 < g).
    { unfold g. apply gcd_diffs_pos. rewrite Z.abs_eq by lia. lia. }
    destruct (Z.leb_spec g 0); [lia |].
    unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    assert (Hx_le_z : x <= z).
    { destruct Hin as [<- | Hin']; [lia |].
      pose proof (sorted_strict_hd_lt x (y :: ys) z (conj Hxy Hsort_y) Hin'). lia. }
    assert (Hz_le_last : z <= is_last y ys).
    { apply is_last_ge with (d := x) (l := y :: ys); [split; assumption | exact Hin]. }
    repeat split; try lia.
    apply IvalSpec.mod_eq_iff_divide; [exact Hg_pos |].
    destruct Hin as [<- | Hin'].
    + replace (x - x) with 0 by lia. apply Z.divide_0_r.
    + change g with (gcd_diffs x 0 (y :: ys)).
      apply gcd_diffs_divide_In. exact Hin'.
Qed.

(** Demotion of a small [IvalSpec.itv] to [int_set] when cardinal <= [sc]. *)

Fixpoint gen_arith (n : nat) (cur step : Z) : int_set :=
  match n with
  | O => []
  | S k => cur :: gen_arith k (cur + step) step
  end.

Lemma gen_arith_length : forall n cur step,
  length (gen_arith n cur step) = n.
Proof.
  induction n as [| k IH]; intros cur step; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma gen_arith_In : forall n cur step z,
  0 < step ->
  (In z (gen_arith n cur step) <->
   exists i : Z, 0 <= i < Z.of_nat n /\ z = cur + i * step).
Proof.
  induction n as [| k IH]; intros cur step z Hstep; simpl.
  - split; [contradiction | intros [i [Hi _]]; lia].
  - rewrite IH by exact Hstep. split.
    + intros [<- | [i [Hi ->]]].
      * exists 0. split; lia.
      * exists (i + 1). split; lia.
    + intros [i [Hi ->]].
      destruct (Z.eq_dec i 0) as [-> | Hnz].
      * left. lia.
      * right. exists (i - 1). split; lia.
Qed.

Lemma gen_arith_sorted : forall n cur step,
  0 < step -> sorted_strict (gen_arith n cur step).
Proof.
  induction n as [| k IH]; intros cur step Hstep; simpl.
  - exact I.
  - apply sorted_strict_cons_iff. split.
    + apply IH. exact Hstep.
    + intros z Hz. apply gen_arith_In in Hz; [| exact Hstep].
      destruct Hz as [i [Hi ->]]. nia.
Qed.

Definition is_of_itv_opt (sc : Z) (t : IvalSpec.itv) : option int_set :=
  match t.(IvalSpec.min), t.(IvalSpec.max) with
  | Some a, Some b =>
      let m := t.(IvalSpec.modu) in
      if Z.leb m 0 || Z.ltb b a then None
      else
        let card := Z.div (b - a) m + 1 in
        if Z.leb card sc then Some (gen_arith (Z.to_nat card) a m)
        else None
  | _, _ => None
  end.

Theorem is_of_itv_opt_wf : forall sc t s,
  is_of_itv_opt sc t = Some s -> wf_int_set sc s.
Proof.
  intros sc [mn mx r m] s Heq.
  unfold is_of_itv_opt in Heq; simpl in Heq.
  destruct mn as [a|], mx as [b|]; try discriminate.
  destruct (Z.leb_spec m 0) as [Hm0 | Hmpos]; simpl in Heq; [discriminate |].
  destruct (Z.ltb_spec b a) as [Hba | Hab]; simpl in Heq; [discriminate |].
  set (card := (b - a) / m + 1) in *.
  destruct (Z.leb_spec card sc) as [Hcard |]; [| discriminate].
  inversion Heq; subst; clear Heq.
  assert (Hcard_pos : 0 < card).
  { unfold card. pose proof (Z.div_pos (b - a) m ltac:(lia) Hmpos). lia. }
  split.
  - apply gen_arith_sorted. exact Hmpos.
  - rewrite gen_arith_length. rewrite Z2Nat.id by lia. exact Hcard.
Qed.

Theorem is_of_itv_opt_sound : forall sc t s z,
  IvalSpec.wf t ->
  is_of_itv_opt sc t = Some s ->
  (gamma_int_set s z <-> IvalSpec.gamma t z).
Proof.
  intros sc [mn mx r m] s z Hwf Heq.
  unfold is_of_itv_opt in Heq; simpl in Heq.
  destruct mn as [a|], mx as [b|]; try discriminate.
  destruct Hwf as [Hm [Hr [Ha [Hb Hab]]]]; simpl in *.
  rewrite (proj2 (Z.leb_gt m 0) Hm) in Heq.
  rewrite (proj2 (Z.ltb_ge b a) Hab) in Heq.
  simpl in Heq.
  set (card := (b - a) / m + 1) in *.
  destruct (Z.leb_spec card sc) as [Hcard |]; [| discriminate].
  inversion Heq; subst; clear Heq.
  assert (Hdiv_ba : Z.divide m (b - a)).
  { apply IvalSpec.mod_eq_iff_divide; [exact Hm | congruence]. }
  destruct Hdiv_ba as [q Hq].
  assert (Hq_eq : (b - a) / m = q).
  { rewrite Hq, Z.div_mul by lia. reflexivity. }
  assert (Hq_nn : 0 <= q) by nia.
  assert (Hcard_eq : card = q + 1) by (unfold card; lia).
  unfold gamma_int_set. rewrite gen_arith_In by exact Hm.
  rewrite Hcard_eq, Z2Nat.id by lia.
  unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
  split.
  - intros [i [Hi ->]].
    repeat split; try nia.
    rewrite Z.mod_add by lia. reflexivity.
  - intros [Haz [Hzb Hzm]].
    assert (Hdiv_za : Z.divide m (z - a)).
    { apply IvalSpec.mod_eq_iff_divide; [exact Hm | congruence]. }
    destruct Hdiv_za as [i Hi].
    exists i. split; [nia | lia].
Qed.

(** ========================================================================= *)
(** Promotion [is_promote_or_set]                                             *)
(** ========================================================================= *)

Definition is_promote_or_set (sc : Z) (s : int_set) : ival :=
  if Z.leb (Z.of_nat (length s)) sc then ISet s
  else ITop (is_to_itv s).

Theorem is_promote_or_set_wf : forall sc s,
  sorted_strict s -> wf_ival sc (is_promote_or_set sc s).
Proof.
  intros sc s Hsort. unfold is_promote_or_set.
  destruct (Z.leb_spec (Z.of_nat (length s)) sc) as [Hle | Hgt].
  - split; assumption.
  - apply is_to_itv_wf. exact Hsort.
Qed.

Theorem is_promote_or_set_sound : forall sc s z,
  sorted_strict s ->
  gamma_int_set s z ->
  gamma_ival_int (is_promote_or_set sc s) z.
Proof.
  intros sc s z Hsort Hin. unfold is_promote_or_set, gamma_ival_int, gamma_ival.
  destruct (Z.leb_spec (Z.of_nat (length s)) sc) as [Hle | Hgt].
  - exact Hin.
  - apply is_to_itv_sound; assumption.
Qed.

Theorem is_promote_or_set_sound_cscalar : forall sc s c,
  sorted_strict s ->
  gamma_ival (ISet s) c ->
  gamma_ival (is_promote_or_set sc s) c.
Proof.
  intros sc s [z | f | f] Hsort Hc; unfold is_promote_or_set;
    destruct (Z.leb_spec (Z.of_nat (length s)) sc);
    try exact Hc; unfold gamma_ival in *.
  - apply is_to_itv_sound; assumption.
  - destruct Hc as [H0 Hf]. split; [apply is_to_itv_sound; assumption | exact Hf].
  - destruct Hc as [H0 Hf]. split; [apply is_to_itv_sound; assumption | exact Hf].
Qed.
