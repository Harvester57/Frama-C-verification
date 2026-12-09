From Stdlib Require Import ZArith Bool List Lia.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptLattice.
Import ListNotations.
Open Scope Z_scope.

(** * Verified Patricia Set ([Hptset] Specialization)

    [pset := ptree unit] inherits canonicality, O(log N) lookup/update, and
    parametric O(1) [fast_eq] short-circuiting from [ptree]. *)

Definition pset : Type := ptree unit.

Definition wf_pset (s : pset) : Prop := wf_ptree s.

Definition ps_empty : pset := pt_empty.
Definition ps_is_empty (s : pset) : bool := pt_is_empty s.
Definition ps_singleton_hc (intern : pset -> pset) (k : Z) : pset := pt_singleton_hc intern k tt.
Definition ps_singleton (k : Z) : pset := pt_singleton k tt.

Definition ps_is_singleton (s : pset) : option Z :=
  match pt_is_singleton s with
  | Some (k, _) => Some k
  | None => None
  end.

Definition ps_mem (k : Z) (s : pset) : bool := pt_mem k s.
Definition ps_add_hc (intern : pset -> pset) (k : Z) (s : pset) : pset := pt_add_hc intern k tt s.
Definition ps_add (k : Z) (s : pset) : pset := pt_add k tt s.
Definition ps_remove_hc (intern : pset -> pset) (k : Z) (s : pset) : pset := pt_remove_hc intern k s.
Definition ps_remove (k : Z) (s : pset) : pset := pt_remove k s.

Definition ps_union_hc (intern : pset -> pset) (fast_eq : pset -> pset -> bool)
    (s1 s2 : pset) : pset :=
  pt_join_hc intern fast_eq (fun _ _ => true) (fun _ _ _ => tt) s1 s2.

Definition ps_union (fast_eq : pset -> pset -> bool) (s1 s2 : pset) : pset :=
  ps_union_hc (fun x => x) fast_eq s1 s2.

Definition ps_inter_hc (intern : pset -> pset) (fast_eq : pset -> pset -> bool)
    (s1 s2 : pset) : pset :=
  pt_inter_hc intern fast_eq (fun _ _ => true) (fun _ _ _ => Some tt) s1 s2.

Definition ps_inter (fast_eq : pset -> pset -> bool) (s1 s2 : pset) : pset :=
  ps_inter_hc (fun x => x) fast_eq s1 s2.

Definition ps_diff_hc (intern : pset -> pset) (fast_eq : pset -> pset -> bool)
    (s1 s2 : pset) : pset :=
  pt_diff_hc intern fast_eq s1 s2.

Definition ps_diff (fast_eq : pset -> pset -> bool) (s1 s2 : pset) : pset :=
  ps_diff_hc (fun x => x) fast_eq s1 s2.

Definition ps_subset (fast_eq : pset -> pset -> bool) (s1 s2 : pset) : bool :=
  pt_is_included fast_eq (fun _ _ => true) (fun _ _ => true) s1 s2.

Definition ps_intersects (fast_eq : pset -> pset -> bool) (s1 s2 : pset) : bool :=
  pt_intersects fast_eq s1 s2.

Definition ps_equal (fast_eq : pset -> pset -> bool) (s1 s2 : pset) : bool :=
  pt_equal fast_eq (fun _ _ => true) (fun _ _ => true) s1 s2.

Definition ps_compare (fast_eq : pset -> pset -> bool) (s1 s2 : pset) : comparison :=
  pt_compare fast_eq (fun _ _ => Eq) s1 s2.

Definition ps_cardinal (s : pset) : nat := pt_cardinal s.

Definition ps_min_elt (s : pset) : option Z :=
  match pt_min_binding s with
  | Some (k, _) => Some k
  | None => None
  end.

Definition ps_max_elt (s : pset) : option Z :=
  match pt_max_binding s with
  | Some (k, _) => Some k
  | None => None
  end.

Definition ps_filter_hc (intern : pset -> pset) (pred : Z -> bool) (s : pset) : pset :=
  pt_filter_hc intern (fun k _ => pred k) s.

Definition ps_filter (pred : Z -> bool) (s : pset) : pset :=
  ps_filter_hc (fun x => x) pred s.

Definition ps_fold {A : Type} (f : Z -> A -> A) (s : pset) (acc : A) : A :=
  pt_fold (fun k _ a => f k a) s acc.

Definition ps_fold_rev {A : Type} (f : Z -> A -> A) (s : pset) (acc : A) : A :=
  pt_fold_rev (fun k _ a => f k a) s acc.

Definition ps_elements (s : pset) : list Z :=
  map fst (pt_to_list s).

Fixpoint ps_of_list_hc (intern : pset -> pset) (l : list Z) : pset :=
  match l with
  | [] => ps_empty
  | k :: rest => ps_add_hc intern k (ps_of_list_hc intern rest)
  end.

Definition ps_of_list (l : list Z) : pset :=
  ps_of_list_hc (fun x => x) l.

(** * Well-Formedness and Membership Theorems *)

Lemma unit_eq : forall (u1 u2 : unit), u1 = u2.
Proof. intros [] []. reflexivity. Qed.

Lemma ps_mem_find_iff : forall k s, ps_mem k s = true <-> pt_find k s = Some tt.
Proof.
  intros k s. unfold ps_mem. rewrite pt_mem_iff.
  split; [intros [[] H]; exact H | intro H; exists tt; exact H].
Qed.

Theorem wf_pset_canonical : forall s1 s2,
  wf_pset s1 -> wf_pset s2 ->
  (forall k, ps_mem k s1 = ps_mem k s2) ->
  s1 = s2.
Proof.
  intros s1 s2 H1 H2 Hmem.
  apply wf_ptree_canonical; [exact H1 | exact H2 |].
  intro k. specialize (Hmem k).
  unfold ps_mem, pt_mem in Hmem.
  destruct (pt_find k s1) as [[]|], (pt_find k s2) as [[]|];
    try reflexivity; discriminate.
Qed.

Theorem wf_ps_empty : wf_pset ps_empty.
Proof. constructor. Qed.

Theorem wf_ps_singleton : forall k, wf_pset (ps_singleton k).
Proof. intro k. apply wf_pt_singleton. Qed.

Theorem wf_ps_add : forall k s, wf_pset s -> wf_pset (ps_add k s).
Proof. intros k s Hs. apply wf_pt_add. exact Hs. Qed.

Theorem wf_ps_remove : forall k s, wf_pset s -> wf_pset (ps_remove k s).
Proof. intros k s Hs. apply wf_pt_remove. exact Hs. Qed.

Theorem wf_ps_filter : forall pred s, wf_pset s -> wf_pset (ps_filter pred s).
Proof. intros pred s Hs. apply wf_pt_filter. exact Hs. Qed.

Theorem wf_ps_of_list : forall l, wf_pset (ps_of_list l).
Proof.
  induction l as [| k rest IH]; simpl; [constructor | apply wf_ps_add; exact IH].
Qed.

Theorem ps_mem_empty : forall k, ps_mem k ps_empty = false.
Proof. reflexivity. Qed.

Theorem ps_mem_singleton : forall k k', ps_mem k' (ps_singleton k) = Z.eqb k' k.
Proof.
  intros k k'. unfold ps_mem, pt_mem, ps_singleton. rewrite pt_find_singleton.
  destruct (Z.eqb k' k); reflexivity.
Qed.

Theorem ps_mem_add : forall k s k',
  wf_pset s ->
  ps_mem k' (ps_add k s) = orb (Z.eqb k' k) (ps_mem k' s).
Proof.
  intros k s k' Hs. unfold ps_mem, pt_mem, ps_add.
  rewrite pt_find_add by exact Hs.
  destruct (Z.eqb k' k); reflexivity.
Qed.

Theorem ps_mem_remove : forall k s k',
  wf_pset s ->
  ps_mem k' (ps_remove k s) = andb (negb (Z.eqb k' k)) (ps_mem k' s).
Proof.
  intros k s k' Hs. unfold ps_mem, pt_mem, ps_remove.
  rewrite pt_find_remove by exact Hs.
  destruct (Z.eqb k' k); reflexivity.
Qed.

Theorem ps_mem_filter : forall pred s k,
  wf_pset s ->
  ps_mem k (ps_filter pred s) = andb (ps_mem k s) (pred k).
Proof.
  intros pred s k Hs. unfold ps_mem, pt_mem.
  replace (ps_filter pred s) with (pt_filter (fun k0 _ => pred k0) s) by reflexivity.
  rewrite pt_find_filter by exact Hs.
  destruct (pt_find k s), (pred k); reflexivity.
Qed.

Theorem wf_ps_union : forall fast_eq s1 s2,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s1 -> wf_pset s2 ->
  wf_pset (ps_union fast_eq s1 s2).
Proof.
  intros fast_eq s1 s2 Hfeq H1 H2.
  apply wf_pt_join; [exact Hfeq | intros [] [] _; reflexivity | intros _ []; reflexivity | exact H1 | exact H2].
Qed.

Theorem ps_mem_union : forall fast_eq s1 s2 k,
  (forall a b, fast_eq a b = true -> forall k0, pt_find k0 a = pt_find k0 b) ->
  wf_pset s1 -> wf_pset s2 ->
  ps_mem k (ps_union fast_eq s1 s2) = orb (ps_mem k s1) (ps_mem k s2).
Proof.
  intros fast_eq s1 s2 k Hfeq H1 H2.
  unfold ps_mem, pt_mem.
  replace (ps_union fast_eq s1 s2)
    with (pt_join fast_eq (fun _ _ => true) (fun _ _ _ => tt) s1 s2) by reflexivity.
  rewrite pt_find_join; try assumption; try (intros [] [] _; reflexivity); try (intros _ []; reflexivity).
  destruct (pt_find k s1), (pt_find k s2); reflexivity.
Qed.

Theorem wf_ps_inter : forall fast_eq s1 s2,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s1 -> wf_pset s2 ->
  wf_pset (ps_inter fast_eq s1 s2).
Proof.
  intros fast_eq s1 s2 Hfeq H1 H2.
  apply wf_pt_inter; [exact Hfeq | intros [] [] _; reflexivity | intros _ []; reflexivity | exact H1 | exact H2].
Qed.

Theorem ps_mem_inter : forall fast_eq s1 s2 k,
  (forall a b, fast_eq a b = true -> forall k0, pt_find k0 a = pt_find k0 b) ->
  wf_pset s1 -> wf_pset s2 ->
  ps_mem k (ps_inter fast_eq s1 s2) = andb (ps_mem k s1) (ps_mem k s2).
Proof.
  intros fast_eq s1 s2 k Hfeq H1 H2.
  unfold ps_mem, pt_mem.
  replace (ps_inter fast_eq s1 s2)
    with (pt_inter fast_eq (fun _ _ => true) (fun _ _ _ => Some tt) s1 s2) by reflexivity.
  rewrite pt_find_inter; try assumption; try (intros [] [] _; reflexivity); try (intros _ []; reflexivity).
  destruct (pt_find k s1), (pt_find k s2); reflexivity.
Qed.

Theorem wf_ps_diff : forall fast_eq s1 s2,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s1 -> wf_pset s2 ->
  wf_pset (ps_diff fast_eq s1 s2).
Proof.
  intros fast_eq s1 s2 Hfeq H1 H2. apply wf_pt_diff; assumption.
Qed.

Theorem ps_mem_diff : forall fast_eq s1 s2 k,
  (forall a b, fast_eq a b = true -> forall k0, pt_find k0 a = pt_find k0 b) ->
  wf_pset s1 -> wf_pset s2 ->
  ps_mem k (ps_diff fast_eq s1 s2) = andb (ps_mem k s1) (negb (ps_mem k s2)).
Proof.
  intros fast_eq s1 s2 k Hfeq H1 H2.
  unfold ps_mem, pt_mem.
  replace (ps_diff fast_eq s1 s2) with (pt_diff fast_eq s1 s2) by reflexivity.
  rewrite pt_find_diff; try assumption.
  destruct (pt_find k s1), (pt_find k s2); reflexivity.
Qed.

Theorem ps_subset_iff : forall fast_eq s1 s2,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s1 -> wf_pset s2 ->
  ps_subset fast_eq s1 s2 = true <->
  forall k, ps_mem k s1 = true -> ps_mem k s2 = true.
Proof.
  intros fast_eq s1 s2 Hfeq H1 H2. unfold ps_subset.
  rewrite pt_is_included_iff; try assumption; try (intros [] [] _; reflexivity); try reflexivity.
  split.
  - intros Hinc k Hk. apply ps_mem_find_iff in Hk.
    destruct (Hinc k tt Hk) as [[] [E2 _]]. apply ps_mem_find_iff. exact E2.
  - intros Hsub k [] E1.
    assert (Hm1 : ps_mem k s1 = true) by (apply ps_mem_find_iff; exact E1).
    specialize (Hsub k Hm1). apply ps_mem_find_iff in Hsub.
    exists tt. auto.
Qed.

Theorem ps_intersects_iff : forall fast_eq s1 s2,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s1 -> wf_pset s2 ->
  ps_intersects fast_eq s1 s2 = true <->
  exists k, ps_mem k s1 = true /\ ps_mem k s2 = true.
Proof.
  intros fast_eq s1 s2 Hfeq H1 H2. unfold ps_intersects.
  rewrite pt_intersects_iff; try assumption.
  split.
  - intros [k [[] [[] [E1 E2]]]].
    exists k. split; apply ps_mem_find_iff; assumption.
  - intros [k [M1 M2]]. apply ps_mem_find_iff in M1. apply ps_mem_find_iff in M2.
    exists k, tt, tt. auto.
Qed.

Theorem ps_equal_iff : forall fast_eq s1 s2,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s1 -> wf_pset s2 ->
  ps_equal fast_eq s1 s2 = true <-> s1 = s2.
Proof.
  intros fast_eq s1 s2 Hfeq H1 H2. unfold ps_equal.
  apply pt_equal_iff; try assumption; intros [] []; split; auto.
Qed.

Theorem ps_elements_In_iff : forall s k,
  wf_pset s ->
  In k (ps_elements s) <-> ps_mem k s = true.
Proof.
  intros s k Hs. unfold ps_elements. rewrite in_map_iff.
  split.
  - intros [[k' []] [Heq Hin]]. simpl in Heq. subst k'.
    apply (pt_to_list_In_iff s Hs) in Hin. apply ps_mem_find_iff. exact Hin.
  - intro Hm. apply ps_mem_find_iff in Hm.
    exists (k, tt). split; [reflexivity |].
    apply (pt_to_list_In_iff s Hs). exact Hm.
Qed.

(** * Set Lattice Laws *)

Theorem ps_union_comm : forall fast_eq s1 s2,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s1 -> wf_pset s2 ->
  ps_union fast_eq s1 s2 = ps_union fast_eq s2 s1.
Proof.
  intros fast_eq s1 s2 Hfeq H1 H2.
  apply pt_join_comm; try assumption; intros; apply unit_eq.
Qed.

Theorem ps_union_assoc : forall fast_eq s1 s2 s3,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s1 -> wf_pset s2 -> wf_pset s3 ->
  ps_union fast_eq (ps_union fast_eq s1 s2) s3 =
  ps_union fast_eq s1 (ps_union fast_eq s2 s3).
Proof.
  intros fast_eq s1 s2 s3 Hfeq H1 H2 H3.
  apply pt_join_assoc; try assumption; intros; apply unit_eq.
Qed.

Theorem ps_union_idem : forall fast_eq s,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s ->
  ps_union fast_eq s s = s.
Proof.
  intros fast_eq s Hfeq Hs.
  apply pt_join_idem; try assumption; intros; apply unit_eq.
Qed.

Theorem ps_inter_comm : forall fast_eq s1 s2,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s1 -> wf_pset s2 ->
  ps_inter fast_eq s1 s2 = ps_inter fast_eq s2 s1.
Proof.
  intros fast_eq s1 s2 Hfeq H1 H2.
  apply pt_inter_comm; try assumption; intros; try apply unit_eq; try (f_equal; apply unit_eq).
Qed.

Theorem ps_inter_assoc : forall fast_eq s1 s2 s3,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s1 -> wf_pset s2 -> wf_pset s3 ->
  ps_inter fast_eq (ps_inter fast_eq s1 s2) s3 =
  ps_inter fast_eq s1 (ps_inter fast_eq s2 s3).
Proof.
  intros fast_eq s1 s2 s3 Hfeq H1 H2 H3.
  apply pt_inter_assoc; try assumption; intros; try apply unit_eq; try (f_equal; apply unit_eq).
Qed.

Theorem ps_inter_idem : forall fast_eq s,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s ->
  ps_inter fast_eq s s = s.
Proof.
  intros fast_eq s Hfeq Hs.
  apply pt_inter_idem; try assumption; intros; try apply unit_eq; try (f_equal; apply unit_eq).
Qed.

Theorem ps_subset_refl : forall fast_eq s,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s ->
  ps_subset fast_eq s s = true.
Proof.
  intros fast_eq s Hfeq Hs.
  apply pt_is_included_refl; try assumption; intros; try apply unit_eq; reflexivity.
Qed.

Theorem ps_subset_antisym : forall fast_eq s1 s2,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s1 -> wf_pset s2 ->
  ps_subset fast_eq s1 s2 = true ->
  ps_subset fast_eq s2 s1 = true ->
  s1 = s2.
Proof.
  intros fast_eq s1 s2 Hfeq H1 H2 H12 H21.
  apply (pt_is_included_antisym fast_eq (fun _ _ => true) (fun _ _ => true));
    try assumption; intros; try apply unit_eq; reflexivity.
Qed.

Theorem ps_subset_trans : forall fast_eq s1 s2 s3,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s1 -> wf_pset s2 -> wf_pset s3 ->
  ps_subset fast_eq s1 s2 = true ->
  ps_subset fast_eq s2 s3 = true ->
  ps_subset fast_eq s1 s3 = true.
Proof.
  intros fast_eq s1 s2 s3 Hfeq H1 H2 H3 H12 H23.
  apply (pt_is_included_trans fast_eq (fun _ _ => true) (fun _ _ => true) s1 s2 s3);
    try assumption; intros; try apply unit_eq; reflexivity.
Qed.
