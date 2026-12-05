From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith.
From OctagonsVerified Require Import OctTypes OctDiamond.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Sorted list helpers for [Z], [oct_entry], [itv_entry], [rel_entry],       *)
(** and [dep_entry]                                                           *)
(** ========================================================================= *)

Fixpoint z_insert (x : Z) (l : list Z) : list Z :=
  match l with
  | [] => [x]
  | y :: ys =>
      match Z.compare x y with
      | Datatypes.Lt => x :: y :: ys
      | Datatypes.Eq => y :: ys
      | Datatypes.Gt => y :: z_insert x ys
      end
  end.

Fixpoint z_union (l1 l2 : list Z) : list Z :=
  match l1 with
  | [] => l2
  | x :: xs => z_insert x (z_union xs l2)
  end.

Definition z_sort_dedup (l : list Z) : list Z :=
  fold_right z_insert [] l.

Lemma z_sorted_tail : forall x xs, z_sorted (x :: xs) -> z_sorted xs.
Proof. intros x [| y ys] H; simpl in *; [exact I | destruct H; exact H0]. Qed.

Lemma z_sorted_lt_all : forall x xs,
  z_sorted (x :: xs) -> forall y, In y xs -> x < y.
Proof.
  intros x xs. revert x. induction xs as [| z zs IH]; intros x Hs y Hin; [contradiction |].
  simpl in Hs. destruct Hs as [Hlt Hsz].
  destruct Hin as [<- | Hin']; [exact Hlt |].
  pose proof (IH z Hsz y Hin'). lia.
Qed.

Lemma z_insert_sorted : forall x l,
  z_sorted l -> z_sorted (z_insert x l).
Proof.
  intros x l. induction l as [| y ys IH]; intros Hs; simpl; [exact I |].
  destruct (Z.compare_spec x y) as [Heq | Hlt | Hgt].
  - exact Hs.
  - simpl. split; [exact Hlt | exact Hs].
  - destruct ys as [| z zs].
    + simpl. split; [exact Hgt | exact I].
    + simpl in Hs. destruct Hs as [Hyz Hsz].
      specialize (IH Hsz).
      simpl in *. destruct (Z.compare_spec x z); simpl; split; try lia; exact IH.
Qed.

Lemma z_mem_insert : forall x l y,
  z_sorted l ->
  z_mem y (z_insert x l) = true <-> y = x \/ z_mem y l = true.
Proof.
  intros x l. induction l as [| a l' IH]; intros y Hs; simpl.
  - destruct (Z.compare_spec y x); split; intro Hm; try lia; try discriminate; try reflexivity;
      try (left; lia); destruct Hm; try lia; discriminate.
  - destruct (Z.compare_spec x a) as [Hxa | Hxa | Hxa]; simpl.
    + destruct (Z.compare_spec y a); split; intro Hm; try lia; try discriminate; try reflexivity;
        try (left; lia); try (right; exact Hm); destruct Hm as [-> | Hm]; try lia; try exact Hm.
    + destruct (Z.compare_spec y x); destruct (Z.compare_spec y a);
        split; intro Hm; try lia; try discriminate; try reflexivity;
        try (left; lia); try (right; exact Hm); destruct Hm as [-> | Hm]; try lia; exact Hm.
    + destruct (Z.compare_spec y a) as [Hya | Hya | Hya].
      * split; [intros _; right; reflexivity | intros _; reflexivity].
      * split; [discriminate | intros [-> | Hm]; [lia | discriminate]].
      * apply IH. eapply z_sorted_tail; exact Hs.
Qed.

Lemma z_union_sorted : forall l1 l2,
  z_sorted l2 -> z_sorted (z_union l1 l2).
Proof.
  induction l1 as [| x xs IH]; intros l2 H2; simpl; [exact H2 |].
  apply z_insert_sorted. apply IH. exact H2.
Qed.

Lemma z_sort_dedup_sorted : forall l, z_sorted (z_sort_dedup l).
Proof.
  induction l as [| x xs IH]; simpl; [exact I | apply z_insert_sorted; exact IH].
Qed.

(** Sorted [rel_entry] operations. *)

Fixpoint rel_add_edge (x y : var_id) (rels : list rel_entry) : list rel_entry :=
  match rels with
  | [] => [mk_rel_entry x [y]]
  | e :: es =>
      match Z.compare x e.(re_var) with
      | Datatypes.Lt => mk_rel_entry x [y] :: e :: es
      | Datatypes.Eq => mk_rel_entry e.(re_var) (z_insert y e.(re_adj)) :: es
      | Datatypes.Gt => e :: rel_add_edge x y es
      end
  end.

Lemma rel_entries_sorted_tail : forall e es,
  rel_entries_sorted (e :: es) -> rel_entries_sorted es.
Proof. intros e [| e2 es] H; simpl in *; [exact I | destruct H; exact H0]. Qed.

Lemma rel_add_edge_sorted : forall x y rels,
  rel_entries_sorted rels -> rel_entries_sorted (rel_add_edge x y rels).
Proof.
  intros x y rels. induction rels as [| e es IH]; intros Hs; simpl; [exact I |].
  destruct (Z.compare_spec x e.(re_var)) as [Heq | Hlt | Hgt].
  - destruct es as [| e2 es']; simpl in *; [exact I | exact Hs].
  - simpl. split; [exact Hlt | exact Hs].
  - destruct es as [| e2 es'].
    + simpl. split; [exact Hgt | exact I].
    + simpl in Hs. destruct Hs as [He12 Hs2].
      specialize (IH Hs2).
      simpl in *. destruct (Z.compare_spec x e2.(re_var)); simpl; split; try lia; exact IH.
Qed.

Lemma rel_add_edge_adj_sorted : forall x y rels,
  Forall (fun e => z_sorted e.(re_adj)) rels ->
  Forall (fun e => z_sorted e.(re_adj)) (rel_add_edge x y rels).
Proof.
  intros x y rels. induction rels as [| e es IH]; intros Hf; simpl.
  - constructor; [exact I | constructor].
  - inversion Hf as [| ? ? He Hes]; subst.
    destruct (Z.compare_spec x e.(re_var)).
    + constructor; [simpl; apply z_insert_sorted; exact He | exact Hes].
    + constructor; [exact I | exact Hf].
    + constructor; [exact He | apply IH; exact Hes].
Qed.

Lemma rel_find_add_edge : forall x y rels w,
  rel_entries_sorted rels ->
  rel_find_aux w (rel_add_edge x y rels) =
  if Z.eqb w x then z_insert y (rel_find_aux w rels) else rel_find_aux w rels.
Proof.
  intros x y rels. induction rels as [| e es IH]; intros w Hs; simpl.
  - destruct (Z.compare_spec w x), (Z.eqb_spec w x); try lia; reflexivity.
  - destruct (Z.compare_spec x e.(re_var)) as [Hxe | Hxe | Hxe]; simpl.
    + destruct (Z.compare_spec w e.(re_var)), (Z.eqb_spec w x); try lia; reflexivity.
    + destruct (Z.compare_spec w x), (Z.eqb_spec w x), (Z.compare_spec w e.(re_var));
        try lia; reflexivity.
    + destruct (Z.compare_spec w e.(re_var)), (Z.eqb_spec w x); try lia; try reflexivity.
      * rewrite IH by (eapply rel_entries_sorted_tail; exact Hs).
        destruct (Z.eqb_spec w x); [reflexivity | lia].
      * rewrite IH by (eapply rel_entries_sorted_tail; exact Hs).
        destruct (Z.eqb_spec w x); [lia | reflexivity].
Qed.

Fixpoint rels_from_octs_acc (octs : list oct_entry) (acc : list rel_entry) : list rel_entry :=
  match octs with
  | [] => acc
  | e :: es =>
      let acc1 := rel_add_edge e.(oe_pair).(vp_fst) e.(oe_pair).(vp_snd) acc in
      let acc2 := rel_add_edge e.(oe_pair).(vp_snd) e.(oe_pair).(vp_fst) acc1 in
      rels_from_octs_acc es acc2
  end.

Definition rels_from_octs (octs : list oct_entry) : list rel_entry :=
  rels_from_octs_acc octs [].

Lemma rels_from_octs_acc_wf : forall octs acc,
  rel_entries_sorted acc ->
  Forall (fun e => z_sorted e.(re_adj)) acc ->
  rel_entries_sorted (rels_from_octs_acc octs acc) /\
  Forall (fun e => z_sorted e.(re_adj)) (rels_from_octs_acc octs acc).
Proof.
  induction octs as [| e es IH]; intros acc Hs Hf; simpl; [split; assumption |].
  apply IH;
    [apply rel_add_edge_sorted; apply rel_add_edge_sorted; exact Hs
    | apply rel_add_edge_adj_sorted; apply rel_add_edge_adj_sorted; exact Hf].
Qed.

Lemma rel_find_z_sorted : forall w rels,
  Forall (fun e => z_sorted e.(re_adj)) rels ->
  z_sorted (rel_find_aux w rels).
Proof.
  intros w rels. induction rels as [| e es IH]; intros Hf; simpl; [exact I |].
  inversion Hf as [| ? ? He Hes]; subst.
  destruct (Z.compare w e.(re_var)); [exact He | exact I | apply IH; exact Hes].
Qed.

Lemma rels_from_octs_acc_mono : forall octs acc w z,
  rel_entries_sorted acc ->
  Forall (fun e => z_sorted e.(re_adj)) acc ->
  z_mem z (rel_find_aux w acc) = true ->
  z_mem z (rel_find_aux w (rels_from_octs_acc octs acc)) = true.
Proof.
  induction octs as [| e es IH]; intros acc w z Hs Hf Hmem; simpl; [exact Hmem |].
  set (acc1 := rel_add_edge e.(oe_pair).(vp_fst) e.(oe_pair).(vp_snd) acc).
  set (acc2 := rel_add_edge e.(oe_pair).(vp_snd) e.(oe_pair).(vp_fst) acc1).
  assert (Hs1 : rel_entries_sorted acc1) by (apply rel_add_edge_sorted; exact Hs).
  assert (Hf1 : Forall (fun r => z_sorted r.(re_adj)) acc1) by (apply rel_add_edge_adj_sorted; exact Hf).
  assert (Hs2 : rel_entries_sorted acc2) by (apply rel_add_edge_sorted; exact Hs1).
  assert (Hf2 : Forall (fun r => z_sorted r.(re_adj)) acc2) by (apply rel_add_edge_adj_sorted; exact Hf1).
  apply IH; [exact Hs2 | exact Hf2 |].
  subst acc2. rewrite rel_find_add_edge by exact Hs1.
  assert (Hmem1 : z_mem z (rel_find_aux w acc1) = true).
  { subst acc1. rewrite rel_find_add_edge by exact Hs.
    destruct (Z.eqb w e.(oe_pair).(vp_fst)); [| exact Hmem].
    apply z_mem_insert; [apply rel_find_z_sorted; exact Hf | right; exact Hmem]. }
  destruct (Z.eqb w e.(oe_pair).(vp_snd)); [| exact Hmem1].
  apply z_mem_insert; [apply rel_find_z_sorted; exact Hf1 | right; exact Hmem1].
Qed.

Lemma rels_from_octs_acc_mem : forall octs acc e,
  rel_entries_sorted acc ->
  Forall (fun r => z_sorted r.(re_adj)) acc ->
  In e octs ->
  z_mem e.(oe_pair).(vp_snd) (rel_find_aux e.(oe_pair).(vp_fst) (rels_from_octs_acc octs acc)) = true /\
  z_mem e.(oe_pair).(vp_fst) (rel_find_aux e.(oe_pair).(vp_snd) (rels_from_octs_acc octs acc)) = true.
Proof.
  induction octs as [| e0 es IH]; intros acc e Hs Hf Hin; [contradiction |].
  set (acc1 := rel_add_edge e0.(oe_pair).(vp_fst) e0.(oe_pair).(vp_snd) acc).
  set (acc2 := rel_add_edge e0.(oe_pair).(vp_snd) e0.(oe_pair).(vp_fst) acc1).
  assert (Hs1 : rel_entries_sorted acc1) by (apply rel_add_edge_sorted; exact Hs).
  assert (Hf1 : Forall (fun r => z_sorted r.(re_adj)) acc1) by (apply rel_add_edge_adj_sorted; exact Hf).
  assert (Hs2 : rel_entries_sorted acc2) by (apply rel_add_edge_sorted; exact Hs1).
  assert (Hf2 : Forall (fun r => z_sorted r.(re_adj)) acc2) by (apply rel_add_edge_adj_sorted; exact Hf1).
  simpl. fold acc1 acc2.
  destruct Hin as [-> | Hin'].
  - split; apply rels_from_octs_acc_mono; try exact Hs2; try exact Hf2.
    + subst acc2. rewrite rel_find_add_edge by exact Hs1.
      assert (Hm1 : z_mem e.(oe_pair).(vp_snd) (rel_find_aux e.(oe_pair).(vp_fst) acc1) = true).
      { subst acc1. rewrite rel_find_add_edge by exact Hs.
        rewrite Z.eqb_refl. apply z_mem_insert; [apply rel_find_z_sorted; exact Hf | left; reflexivity]. }
      destruct (Z.eqb e.(oe_pair).(vp_fst) e.(oe_pair).(vp_snd)); [| exact Hm1].
      apply z_mem_insert; [apply rel_find_z_sorted; exact Hf1 | right; exact Hm1].
    + subst acc2. rewrite rel_find_add_edge by exact Hs1.
      rewrite Z.eqb_refl. apply z_mem_insert; [apply rel_find_z_sorted; exact Hf1 | left; reflexivity].
  - apply IH; assumption.
Qed.

Lemma rels_from_octs_wf : forall octs,
  rel_entries_sorted (rels_from_octs octs) /\
  Forall (fun r => z_sorted r.(re_adj)) (rels_from_octs octs).
Proof.
  intros octs. apply rels_from_octs_acc_wf; [exact I | constructor].
Qed.

Lemma rels_from_octs_mem : forall octs e,
  In e octs ->
  z_mem e.(oe_pair).(vp_snd) (rel_find_aux e.(oe_pair).(vp_fst) (rels_from_octs octs)) = true /\
  z_mem e.(oe_pair).(vp_fst) (rel_find_aux e.(oe_pair).(vp_snd) (rels_from_octs octs)) = true.
Proof.
  intros octs e Hin. apply rels_from_octs_acc_mem; [exact I | constructor | exact Hin].
Qed.

(** Sorted [oct_entry] operations. *)

Fixpoint oct_insert (p : var_pair) (d : diamond) (l : list oct_entry) : list oct_entry :=
  match l with
  | [] => [mk_oct_entry p d]
  | e :: es =>
      match pair_compare p e.(oe_pair) with
      | Datatypes.Lt => mk_oct_entry p d :: e :: es
      | Datatypes.Eq => mk_oct_entry p d :: es
      | Datatypes.Gt => e :: oct_insert p d es
      end
  end.

Lemma oct_entries_sorted_tail : forall e es,
  oct_entries_sorted (e :: es) -> oct_entries_sorted es.
Proof. intros e [| e2 es] H; simpl in *; [exact I | destruct H; exact H0]. Qed.

Lemma oct_insert_sorted : forall p d l,
  oct_entries_sorted l -> oct_entries_sorted (oct_insert p d l).
Proof.
  intros p d l. induction l as [| e es IH]; intros Hs; simpl; [exact I |].
  destruct (pair_compare p e.(oe_pair)) eqn:Hc.
  - apply pair_compare_eq in Hc. destruct es as [| e2 es']; simpl in *; [exact I |].
    destruct Hs as [Hlt Hs2]. rewrite Hc. split; assumption.
  - apply pair_compare_lt in Hc. simpl. split; [exact Hc | exact Hs].
  - apply pair_compare_gt in Hc. destruct es as [| e2 es'].
    + simpl. split; [exact Hc | exact I].
    + simpl in Hs. destruct Hs as [Hlt Hs2]. specialize (IH Hs2).
      simpl in *. destruct (pair_compare p e2.(oe_pair)) eqn:Hc2; simpl; split; try exact IH.
      * apply pair_compare_eq in Hc2. rewrite Hc2. exact Hlt.
      * exact Hc.
      * exact Hlt.
Qed.

Lemma oct_insert_In : forall p d l e,
  In e (oct_insert p d l) -> e = mk_oct_entry p d \/ In e l.
Proof.
  intros p d l. induction l as [| e0 es IH]; intros e Hin; simpl in *.
  - destruct Hin as [<- | []]. left; reflexivity.
  - destruct (pair_compare p e0.(oe_pair)); simpl in Hin.
    + destruct Hin as [<- | Hin']; [left; reflexivity | right; right; exact Hin'].
    + destruct Hin as [<- | Hin']; [left; reflexivity | right; exact Hin'].
    + destruct Hin as [<- | Hin']; [right; left; reflexivity |].
      destruct (IH e Hin') as [Heq | Hin'']; [left; exact Heq | right; right; exact Hin''].
Qed.

Lemma oct_find_insert : forall p d l q,
  oct_entries_sorted l ->
  oct_find_aux q (oct_insert p d l) =
  if pair_eqb q p then Some d else oct_find_aux q l.
Proof.
  intros p d l. induction l as [| e es IH]; intros q Hs; simpl.
  - destruct (pair_compare q p) eqn:Hc; destruct (pair_eqb q p) eqn:He.
    + reflexivity.
    + apply pair_compare_eq in Hc. apply (proj2 (pair_eqb_eq q p)) in Hc. congruence.
    + apply pair_eqb_eq in He. subst. rewrite (proj2 (pair_compare_eq p p) eq_refl) in Hc. discriminate.
    + reflexivity.
    + apply pair_eqb_eq in He. subst. rewrite (proj2 (pair_compare_eq p p) eq_refl) in Hc. discriminate.
    + reflexivity.
  - destruct (pair_compare p e.(oe_pair)) eqn:Hpe; simpl.
    + apply pair_compare_eq in Hpe. subst p.
      destruct (pair_compare q e.(oe_pair)) eqn:Hqe; destruct (pair_eqb q e.(oe_pair)) eqn:Heq;
        try reflexivity.
      * apply pair_compare_eq in Hqe. apply (proj2 (pair_eqb_eq _ _)) in Hqe. congruence.
      * apply pair_eqb_eq in Heq. subst. rewrite (proj2 (pair_compare_eq _ _) eq_refl) in Hqe. discriminate.
      * apply pair_eqb_eq in Heq. subst. rewrite (proj2 (pair_compare_eq _ _) eq_refl) in Hqe. discriminate.
    + apply pair_compare_lt in Hpe.
      destruct (pair_compare q p) eqn:Hqp; destruct (pair_eqb q p) eqn:Heq.
      * reflexivity.
      * apply pair_compare_eq in Hqp. apply (proj2 (pair_eqb_eq _ _)) in Hqp. congruence.
      * apply pair_eqb_eq in Heq. subst. rewrite (proj2 (pair_compare_eq _ _) eq_refl) in Hqp. discriminate.
      * apply pair_compare_lt in Hqp.
        rewrite (proj2 (pair_compare_lt q e.(oe_pair)) (pair_lt_trans _ _ _ Hqp Hpe)). reflexivity.
      * apply pair_eqb_eq in Heq. subst. rewrite (proj2 (pair_compare_eq _ _) eq_refl) in Hqp. discriminate.
      * reflexivity.
    + apply pair_compare_gt in Hpe.
      destruct (pair_compare q e.(oe_pair)) eqn:Hqe; destruct (pair_eqb q p) eqn:Heq.
      * apply pair_compare_eq in Hqe. apply pair_eqb_eq in Heq. subst. exfalso. exact (pair_lt_irrefl _ Hpe).
      * reflexivity.
      * apply pair_compare_lt in Hqe. apply pair_eqb_eq in Heq. subst. exfalso. exact (pair_lt_asym _ _ Hpe Hqe).
      * reflexivity.
      * rewrite IH by (eapply oct_entries_sorted_tail; exact Hs). rewrite Heq. reflexivity.
      * rewrite IH by (eapply oct_entries_sorted_tail; exact Hs). rewrite Heq. reflexivity.
Qed.

Lemma oct_filter_sorted : forall f l,
  oct_entries_sorted l -> oct_entries_sorted (filter f l).
Proof.
  intros f l. induction l as [| e es IH]; intros Hs; simpl; [exact I |].
  assert (Htail : oct_entries_sorted es) by (eapply oct_entries_sorted_tail; exact Hs).
  specialize (IH Htail).
  destruct (f e); [| exact IH].
  destruct (filter f es) as [| e2 es'] eqn:Hf; simpl; [exact I |].
  split; [| exact IH].
  assert (Hin : In e2 (filter f es)) by (rewrite Hf; left; reflexivity).
  apply filter_In in Hin. destruct Hin as [Hin _].
  exact (oct_entries_sorted_lt_all e es Hs e2 Hin).
Qed.

(** Sorted [itv_entry] operations. *)

Fixpoint itv_insert (v : var_id) (ov : oct_val) (l : list itv_entry) : list itv_entry :=
  match l with
  | [] => [mk_itv_entry v ov]
  | e :: es =>
      match Z.compare v e.(ie_var) with
      | Datatypes.Lt => mk_itv_entry v ov :: e :: es
      | Datatypes.Eq => mk_itv_entry v ov :: es
      | Datatypes.Gt => e :: itv_insert v ov es
      end
  end.

Fixpoint itv_remove (v : var_id) (l : list itv_entry) : list itv_entry :=
  match l with
  | [] => []
  | e :: es =>
      match Z.compare v e.(ie_var) with
      | Datatypes.Lt => e :: es
      | Datatypes.Eq => es
      | Datatypes.Gt => e :: itv_remove v es
      end
  end.

Lemma itv_entries_sorted_tail : forall e es,
  itv_entries_sorted (e :: es) -> itv_entries_sorted es.
Proof. intros e [| e2 es] H; simpl in *; [exact I | destruct H; exact H0]. Qed.

Lemma itv_insert_sorted : forall v ov l,
  itv_entries_sorted l -> itv_entries_sorted (itv_insert v ov l).
Proof.
  intros v ov l. induction l as [| e es IH]; intros Hs; simpl; [exact I |].
  destruct (Z.compare_spec v e.(ie_var)) as [Heq | Hlt | Hgt].
  - destruct es as [| e2 es']; simpl in *; [exact I |].
    destruct Hs as [H12 Hs2]. split; [lia | exact Hs2].
  - simpl. split; [exact Hlt | exact Hs].
  - destruct es as [| e2 es'].
    + simpl. split; [exact Hgt | exact I].
    + simpl in Hs. destruct Hs as [H12 Hs2]. specialize (IH Hs2).
      simpl in *. destruct (Z.compare_spec v e2.(ie_var)); simpl; split; try lia; exact IH.
Qed.

Lemma itv_insert_In : forall v ov l e,
  In e (itv_insert v ov l) -> e = mk_itv_entry v ov \/ In e l.
Proof.
  intros v ov l. induction l as [| e0 es IH]; intros e Hin; simpl in *.
  - destruct Hin as [<- | []]. left; reflexivity.
  - destruct (Z.compare v e0.(ie_var)); simpl in Hin.
    + destruct Hin as [<- | Hin']; [left; reflexivity | right; right; exact Hin'].
    + destruct Hin as [<- | Hin']; [left; reflexivity | right; exact Hin'].
    + destruct Hin as [<- | Hin']; [right; left; reflexivity |].
      destruct (IH e Hin') as [Heq | Hin'']; [left; exact Heq | right; right; exact Hin''].
Qed.

Lemma itv_find_insert : forall v ov l w,
  itv_entries_sorted l ->
  itv_find_aux w (itv_insert v ov l) =
  if Z.eqb w v then Some ov else itv_find_aux w l.
Proof.
  intros v ov l. induction l as [| e es IH]; intros w Hs; simpl.
  - destruct (Z.compare_spec w v), (Z.eqb_spec w v); try lia; reflexivity.
  - destruct (Z.compare_spec v e.(ie_var)) as [Hve | Hve | Hve]; simpl.
    + destruct (Z.compare_spec w v), (Z.compare_spec w e.(ie_var)), (Z.eqb_spec w v); try lia; reflexivity.
    + destruct (Z.compare_spec w v), (Z.compare_spec w e.(ie_var)), (Z.eqb_spec w v); try lia; reflexivity.
    + destruct (Z.compare_spec w e.(ie_var)), (Z.eqb_spec w v); try lia; try reflexivity.
      * rewrite IH by (eapply itv_entries_sorted_tail; exact Hs).
        destruct (Z.eqb_spec w v); [reflexivity | lia].
      * rewrite IH by (eapply itv_entries_sorted_tail; exact Hs).
        destruct (Z.eqb_spec w v); [lia | reflexivity].
Qed.

Lemma itv_remove_sorted : forall v l,
  itv_entries_sorted l -> itv_entries_sorted (itv_remove v l).
Proof.
  intros v l. induction l as [| e es IH]; intros Hs; simpl; [exact I |].
  destruct (Z.compare_spec v e.(ie_var)) as [Heq | Hlt | Hgt].
  - eapply itv_entries_sorted_tail; exact Hs.
  - exact Hs.
  - assert (Htail : itv_entries_sorted es) by (eapply itv_entries_sorted_tail; exact Hs).
    specialize (IH Htail).
    destruct (itv_remove v es) as [| e2 es'] eqn:Hr; simpl; [exact I |].
    split; [| exact IH].
    assert (Hin : In e2 es).
    { clear - Hr. revert e2 es' Hr. induction es as [| a l' IHl]; intros e2 es' Hr; simpl in *; [discriminate |].
      destruct (Z.compare v a.(ie_var)).
      - subst. right; left; reflexivity.
      - inversion Hr; subst. left; reflexivity.
      - inversion Hr; subst. left; reflexivity. }
    exact (itv_entries_sorted_lt_all e es Hs e2 Hin).
Qed.

Lemma itv_remove_In : forall v l e,
  In e (itv_remove v l) -> In e l.
Proof.
  intros v l. induction l as [| e0 es IH]; intros e Hin; simpl in *; [contradiction |].
  destruct (Z.compare v e0.(ie_var)).
  - right; exact Hin.
  - exact Hin.
  - destruct Hin as [<- | Hin']; [left; reflexivity | right; apply IH; exact Hin'].
Qed.

Lemma itv_find_remove : forall v l w,
  itv_entries_sorted l ->
  itv_find_aux w (itv_remove v l) =
  if Z.eqb w v then None else itv_find_aux w l.
Proof.
  intros v l. induction l as [| e es IH]; intros w Hs; simpl.
  - destruct (Z.eqb w v); reflexivity.
  - destruct (Z.compare_spec v e.(ie_var)) as [Hve | Hve | Hve]; simpl.
    + destruct (Z.compare_spec w e.(ie_var)), (Z.eqb_spec w v); try lia.
      * destruct es as [| e2 es']; [reflexivity |].
        simpl in Hs. destruct Hs as [H12 _]. simpl.
        destruct (Z.compare_spec w e2.(ie_var)); try lia; reflexivity.
      * destruct es as [| e2 es']; [reflexivity |].
        simpl in Hs. destruct Hs as [H12 _]. simpl.
        destruct (Z.compare_spec w e2.(ie_var)); try lia; reflexivity.
      * reflexivity.
    + destruct (Z.compare_spec w e.(ie_var)), (Z.eqb_spec w v); try lia; reflexivity.
    + destruct (Z.compare_spec w e.(ie_var)), (Z.eqb_spec w v); try lia; try reflexivity.
      * rewrite IH by (eapply itv_entries_sorted_tail; exact Hs).
        destruct (Z.eqb_spec w v); [reflexivity | lia].
      * rewrite IH by (eapply itv_entries_sorted_tail; exact Hs).
        destruct (Z.eqb_spec w v); [lia | reflexivity].
Qed.

Lemma itv_filter_sorted : forall f l,
  itv_entries_sorted l -> itv_entries_sorted (filter f l).
Proof.
  intros f l. induction l as [| e es IH]; intros Hs; simpl; [exact I |].
  assert (Htail : itv_entries_sorted es) by (eapply itv_entries_sorted_tail; exact Hs).
  specialize (IH Htail).
  destruct (f e); [| exact IH].
  destruct (filter f es) as [| e2 es'] eqn:Hf; simpl; [exact I |].
  split; [| exact IH].
  assert (Hin : In e2 (filter f es)) by (rewrite Hf; left; reflexivity).
  apply filter_In in Hin. destruct Hin as [Hin _].
  exact (itv_entries_sorted_lt_all e es Hs e2 Hin).
Qed.

(** Sorted [dep_entry] operations. *)

Fixpoint dep_insert (v : var_id) (zs : list zone_id) (l : list dep_entry) : list dep_entry :=
  match l with
  | [] => [mk_dep_entry v zs]
  | e :: es =>
      match Z.compare v e.(de_var) with
      | Datatypes.Lt => mk_dep_entry v zs :: e :: es
      | Datatypes.Eq => mk_dep_entry v zs :: es
      | Datatypes.Gt => e :: dep_insert v zs es
      end
  end.

Fixpoint dep_remove (v : var_id) (l : list dep_entry) : list dep_entry :=
  match l with
  | [] => []
  | e :: es =>
      match Z.compare v e.(de_var) with
      | Datatypes.Lt => e :: es
      | Datatypes.Eq => es
      | Datatypes.Gt => e :: dep_remove v es
      end
  end.

Fixpoint dep_union_aux (l1 l2 : list dep_entry) : list dep_entry :=
  match l1 with
  | [] => l2
  | e :: es =>
      let rest := dep_union_aux es l2 in
      dep_insert e.(de_var) (z_union e.(de_zones) (dep_find_aux e.(de_var) rest)) rest
  end.

Lemma dep_entries_sorted_tail : forall e es,
  dep_entries_sorted (e :: es) -> dep_entries_sorted es.
Proof. intros e [| e2 es] H; simpl in *; [exact I | destruct H; exact H0]. Qed.

Lemma dep_entries_sorted_lt_all : forall e es,
  dep_entries_sorted (e :: es) ->
  forall e', In e' es -> e.(de_var) < e'.(de_var).
Proof.
  intros e es. revert e. induction es as [| e1 es' IH]; intros e Hs e' Hin; [contradiction |].
  simpl in Hs. destruct Hs as [Hlt Hs1].
  destruct Hin as [<- | Hin']; [exact Hlt |].
  pose proof (IH e1 Hs1 e' Hin'). lia.
Qed.

Lemma dep_insert_sorted : forall v zs l,
  dep_entries_sorted l -> dep_entries_sorted (dep_insert v zs l).
Proof.
  intros v zs l. induction l as [| e es IH]; intros Hs; simpl; [exact I |].
  destruct (Z.compare_spec v e.(de_var)) as [Heq | Hlt | Hgt].
  - destruct es as [| e2 es']; simpl in *; [exact I |].
    destruct Hs as [H12 Hs2]. split; [lia | exact Hs2].
  - simpl. split; [exact Hlt | exact Hs].
  - destruct es as [| e2 es'].
    + simpl. split; [exact Hgt | exact I].
    + simpl in Hs. destruct Hs as [H12 Hs2]. specialize (IH Hs2).
      simpl in *. destruct (Z.compare_spec v e2.(de_var)); simpl; split; try lia; exact IH.
Qed.

Lemma dep_insert_zones_sorted : forall v zs l,
  z_sorted zs ->
  Forall (fun e => z_sorted e.(de_zones)) l ->
  Forall (fun e => z_sorted e.(de_zones)) (dep_insert v zs l).
Proof.
  intros v zs l Hzs. induction l as [| e es IH]; intros Hf; simpl.
  - constructor; [exact Hzs | constructor].
  - inversion Hf as [| ? ? He Hes]; subst.
    destruct (Z.compare v e.(de_var)).
    + constructor; [exact Hzs | exact Hes].
    + constructor; [exact Hzs | exact Hf].
    + constructor; [exact He | apply IH; exact Hes].
Qed.

Lemma dep_remove_sorted : forall v l,
  dep_entries_sorted l -> dep_entries_sorted (dep_remove v l).
Proof.
  intros v l. induction l as [| e es IH]; intros Hs; simpl; [exact I |].
  destruct (Z.compare_spec v e.(de_var)) as [Heq | Hlt | Hgt].
  - eapply dep_entries_sorted_tail; exact Hs.
  - exact Hs.
  - assert (Htail : dep_entries_sorted es) by (eapply dep_entries_sorted_tail; exact Hs).
    specialize (IH Htail).
    destruct (dep_remove v es) as [| e2 es'] eqn:Hr; simpl; [exact I |].
    split; [| exact IH].
    assert (Hin : In e2 es).
    { clear - Hr. revert e2 es' Hr. induction es as [| a l' IHl]; intros e2 es' Hr; simpl in *; [discriminate |].
      destruct (Z.compare v a.(de_var)).
      - subst. right; left; reflexivity.
      - inversion Hr; subst. left; reflexivity.
      - inversion Hr; subst. left; reflexivity. }
    exact (dep_entries_sorted_lt_all e es Hs e2 Hin).
Qed.

Lemma dep_remove_zones_sorted : forall v l,
  Forall (fun e => z_sorted e.(de_zones)) l ->
  Forall (fun e => z_sorted e.(de_zones)) (dep_remove v l).
Proof.
  intros v l. induction l as [| e es IH]; intros Hf; simpl; [constructor |].
  inversion Hf as [| ? ? He Hes]; subst.
  destruct (Z.compare v e.(de_var)); [exact Hes | exact Hf | constructor; [exact He | apply IH; exact Hes]].
Qed.

Lemma dep_filter_sorted : forall f l,
  dep_entries_sorted l -> dep_entries_sorted (filter f l).
Proof.
  intros f l. induction l as [| e es IH]; intros Hs; simpl; [exact I |].
  assert (Htail : dep_entries_sorted es) by (eapply dep_entries_sorted_tail; exact Hs).
  specialize (IH Htail).
  destruct (f e); [| exact IH].
  destruct (filter f es) as [| e2 es'] eqn:Hf; simpl; [exact I |].
  split; [| exact IH].
  assert (Hin : In e2 (filter f es)) by (rewrite Hf; left; reflexivity).
  apply filter_In in Hin. destruct Hin as [Hin _].
  exact (dep_entries_sorted_lt_all e es Hs e2 Hin).
Qed.

Lemma dep_find_z_sorted : forall v l,
  Forall (fun e => z_sorted e.(de_zones)) l ->
  z_sorted (dep_find_aux v l).
Proof.
  intros v l. induction l as [| e es IH]; intros Hf; simpl; [exact I |].
  inversion Hf as [| ? ? He Hes]; subst.
  destruct (Z.compare v e.(de_var)); [exact He | exact I | apply IH; exact Hes].
Qed.

Lemma dep_union_wf : forall l1 l2,
  dep_entries_sorted l2 ->
  Forall (fun e => z_sorted e.(de_zones)) l2 ->
  dep_entries_sorted (dep_union_aux l1 l2) /\
  Forall (fun e => z_sorted e.(de_zones)) (dep_union_aux l1 l2).
Proof.
  induction l1 as [| e es IH]; intros l2 Hs2 Hf2; simpl; [split; assumption |].
  destruct (IH l2 Hs2 Hf2) as [Hsr Hfr].
  split.
  - apply dep_insert_sorted; exact Hsr.
  - apply dep_insert_zones_sorted; [apply z_union_sorted; apply dep_find_z_sorted; exact Hfr | exact Hfr].
Qed.

(** ========================================================================= *)
(** State operations                                                          *)
(** ========================================================================= *)

Definition oct_top : oct_state :=
  mk_oct_state [] [] [] [].

Definition oct_is_top (st : oct_state) : bool :=
  match st.(os_octs), st.(os_itvs) with
  | [], [] => true
  | _, _ => false
  end.

Definition oct_set_interval (v : var_id) (ov : oct_val) (st : oct_state) : oct_state :=
  let itvs' :=
    if ov_is_top ov then itv_remove v st.(os_itvs)
    else itv_insert v ov st.(os_itvs)
  in
  mk_oct_state st.(os_octs) itvs' st.(os_rels) st.(os_deps).

Definition oct_narrow_interval (v : var_id) (ov : oct_val) (st : oct_state) : oct_result oct_state :=
  match itv_find v st with
  | None => OVal (oct_set_interval v ov st)
  | Some ov0 =>
      match ov_narrow ov0 ov with
      | OBot => OBot
      | OVal ov' => OVal (oct_set_interval v ov' st)
      end
  end.

Definition oct_set_deps (v : var_id) (zs : list zone_id) (st : oct_state) : oct_state :=
  mk_oct_state st.(os_octs) st.(os_itvs) st.(os_rels)
    (dep_insert v (z_sort_dedup zs) st.(os_deps)).

Definition oct_add_diamond_nosat (p : var_pair) (d : diamond) (st : oct_state) : oct_result oct_state :=
  if diamond_is_top d then OVal st
  else
    match oct_find p st with
    | None =>
        let octs' := oct_insert p d st.(os_octs) in
        let rels1 := rel_add_edge p.(vp_fst) p.(vp_snd) st.(os_rels) in
        let rels2 := rel_add_edge p.(vp_snd) p.(vp_fst) rels1 in
        OVal (mk_oct_state octs' st.(os_itvs) rels2 st.(os_deps))
    | Some d0 =>
        match diamond_narrow d0 d with
        | OBot => OBot
        | OVal d' =>
            let octs' := oct_insert p d' st.(os_octs) in
            let rels1 := rel_add_edge p.(vp_fst) p.(vp_snd) st.(os_rels) in
            let rels2 := rel_add_edge p.(vp_snd) p.(vp_fst) rels1 in
            OVal (mk_oct_state octs' st.(os_itvs) rels2 st.(os_deps))
        end
    end.

Fixpoint oct_related_diamonds_aux (x : var_id) (adj : list var_id) (st : oct_state)
  : list (var_id * diamond) :=
  match adj with
  | [] => []
  | z :: zs =>
      match make_pair x z with
      | None => oct_related_diamonds_aux x zs st
      | Some (p, sw) =>
          match oct_find p st with
          | None => oct_related_diamonds_aux x zs st
          | Some d => (z, diamond_swap sw d) :: oct_related_diamonds_aux x zs st
          end
      end
  end.

Definition oct_related_diamonds (x : var_id) (st : oct_state) : list (var_id * diamond) :=
  oct_related_diamonds_aux x (rel_find x st) st.

Fixpoint oct_saturate_list (src : var_id) (d_src_mid : diamond)
  (adj : list (var_id * diamond)) (st : oct_state) : oct_result oct_state :=
  match adj with
  | [] => OVal st
  | (z, d_mid_z) :: rest =>
      match make_pair src z with
      | None => oct_saturate_list src d_src_mid rest st
      | Some (p, sw) =>
          if var_kind_eqb (diamond_kind d_src_mid) (diamond_kind d_mid_z) then
            match diamond_transitive d_src_mid d_mid_z with
            | OBot => OBot
            | OVal d_src_z =>
                match oct_add_diamond_nosat p (diamond_swap sw d_src_z) st with
                | OBot => OBot
                | OVal st' => oct_saturate_list src d_src_mid rest st'
                end
            end
          else
            oct_saturate_list src d_src_mid rest st
      end
  end.

Definition oct_add_diamond (saturate : bool) (x y : var_id) (d : diamond) (st : oct_state)
  : oct_result oct_state :=
  match make_pair x y with
  | None => OVal st
  | Some (p, sw) =>
      match oct_add_diamond_nosat p (diamond_swap sw d) st with
      | OBot => OBot
      | OVal st1 =>
          if saturate then
            let adj_y := oct_related_diamonds y st1 in
            match oct_saturate_list x d adj_y st1 with
            | OBot => OBot
            | OVal st2 =>
                let adj_x := oct_related_diamonds x st2 in
                oct_saturate_list y (diamond_swap true d) adj_x st2
            end
          else OVal st1
      end
  end.

Definition oct_add (saturate : bool) (x y : var_id) (op : operation) (v : oct_val) (st : oct_state)
  : oct_result oct_state :=
  oct_add_diamond saturate x y (diamond_make op v) st.

(** ========================================================================= *)
(** Lattice operations: [oct_is_included], [oct_join], [oct_narrow],          *)
(** and [oct_widen]                                                           *)
(** ========================================================================= *)

Fixpoint oct_octs_included (st1 : oct_state) (l2 : list oct_entry) : bool :=
  match l2 with
  | [] => true
  | e :: es =>
      match oct_find e.(oe_pair) st1 with
      | None => false
      | Some d1 => diamond_is_included d1 e.(oe_diamond) && oct_octs_included st1 es
      end
  end.

Fixpoint oct_itvs_included (st1 : oct_state) (l2 : list itv_entry) : bool :=
  match l2 with
  | [] => true
  | e :: es =>
      match itv_find e.(ie_var) st1 with
      | None => false
      | Some ov1 => ov_is_included ov1 e.(ie_val) && oct_itvs_included st1 es
      end
  end.

Definition oct_is_included (st1 st2 : oct_state) : bool :=
  oct_octs_included st1 st2.(os_octs) && oct_itvs_included st1 st2.(os_itvs).

Definition infer_diamond_opt (p : var_pair) (st : oct_state) : option diamond :=
  match itv_find p.(vp_fst) st, itv_find p.(vp_snd) st with
  | Some v1, Some v2 =>
      if var_kind_eqb (ov_kind v1) (ov_kind v2) then
        Some (diamond_from_intervals v1 v2)
      else None
  | _, _ => None
  end.

Fixpoint merge_octs_join_like (comb : diamond -> diamond -> diamond)
  (infer_itvs : bool) (st1 st2 : oct_state)
  (l1 : list oct_entry) : list oct_entry -> list oct_entry :=
  fix go (l2 : list oct_entry) : list oct_entry :=
    match l1, l2 with
    | [], [] => []
    | [], e2 :: es2 =>
        if infer_itvs then
          match infer_diamond_opt e2.(oe_pair) st1 with
          | Some d1 =>
              if var_kind_eqb (diamond_kind d1) (diamond_kind e2.(oe_diamond)) then
                let d := comb d1 e2.(oe_diamond) in
                if diamond_is_top d then go es2
                else mk_oct_entry e2.(oe_pair) d :: go es2
              else go es2
          | None => go es2
          end
        else []
    | e1 :: es1, [] =>
        if infer_itvs then
          match infer_diamond_opt e1.(oe_pair) st2 with
          | Some d2 =>
              if var_kind_eqb (diamond_kind e1.(oe_diamond)) (diamond_kind d2) then
                let d := comb e1.(oe_diamond) d2 in
                if diamond_is_top d then merge_octs_join_like comb infer_itvs st1 st2 es1 []
                else mk_oct_entry e1.(oe_pair) d :: merge_octs_join_like comb infer_itvs st1 st2 es1 []
              else merge_octs_join_like comb infer_itvs st1 st2 es1 []
          | None => merge_octs_join_like comb infer_itvs st1 st2 es1 []
          end
        else []
    | e1 :: es1, e2 :: es2 =>
        match pair_compare e1.(oe_pair) e2.(oe_pair) with
        | Datatypes.Eq =>
            let rest := merge_octs_join_like comb infer_itvs st1 st2 es1 es2 in
            if var_kind_eqb (diamond_kind e1.(oe_diamond)) (diamond_kind e2.(oe_diamond)) then
              let d := comb e1.(oe_diamond) e2.(oe_diamond) in
              if diamond_is_top d then rest
              else mk_oct_entry e1.(oe_pair) d :: rest
            else rest
        | Datatypes.Lt =>
            let rest := merge_octs_join_like comb infer_itvs st1 st2 es1 (e2 :: es2) in
            if infer_itvs then
              match infer_diamond_opt e1.(oe_pair) st2 with
              | Some d2 =>
                  if var_kind_eqb (diamond_kind e1.(oe_diamond)) (diamond_kind d2) then
                    let d := comb e1.(oe_diamond) d2 in
                    if diamond_is_top d then rest
                    else mk_oct_entry e1.(oe_pair) d :: rest
                  else rest
              | None => rest
              end
            else rest
        | Datatypes.Gt =>
            let rest := go es2 in
            if infer_itvs then
              match infer_diamond_opt e2.(oe_pair) st1 with
              | Some d1 =>
                  if var_kind_eqb (diamond_kind d1) (diamond_kind e2.(oe_diamond)) then
                    let d := comb d1 e2.(oe_diamond) in
                    if diamond_is_top d then rest
                    else mk_oct_entry e2.(oe_pair) d :: rest
                  else rest
              | None => rest
              end
            else rest
        end
    end.

Fixpoint merge_itvs_join_like (comb : oct_val -> oct_val -> oct_val)
  (l1 : list itv_entry) : list itv_entry -> list itv_entry :=
  fix go (l2 : list itv_entry) : list itv_entry :=
    match l1, l2 with
    | [], _ | _, [] => []
    | e1 :: es1, e2 :: es2 =>
        match Z.compare e1.(ie_var) e2.(ie_var) with
        | Datatypes.Eq =>
            let rest := merge_itvs_join_like comb es1 es2 in
            if var_kind_eqb (ov_kind e1.(ie_val)) (ov_kind e2.(ie_val)) then
              let ov := comb e1.(ie_val) e2.(ie_val) in
              if ov_is_top ov then rest
              else mk_itv_entry e1.(ie_var) ov :: rest
            else rest
        | Datatypes.Lt => merge_itvs_join_like comb es1 (e2 :: es2)
        | Datatypes.Gt => go es2
        end
    end.

Definition oct_join (infer_itvs : bool) (st1 st2 : oct_state) : oct_state :=
  let octs := merge_octs_join_like diamond_join infer_itvs st1 st2 st1.(os_octs) st2.(os_octs) in
  let itvs := merge_itvs_join_like ov_join st1.(os_itvs) st2.(os_itvs) in
  let rels := rels_from_octs octs in
  let deps := dep_union_aux st1.(os_deps) st2.(os_deps) in
  mk_oct_state octs itvs rels deps.

Definition oct_widen (infer_itvs : bool) (hints : list Z) (st1 st2 : oct_state) : oct_state :=
  let octs := merge_octs_join_like (diamond_widen hints) infer_itvs st1 st2 st1.(os_octs) st2.(os_octs) in
  let itvs := merge_itvs_join_like (ov_widen hints) st1.(os_itvs) st2.(os_itvs) in
  let rels := rels_from_octs octs in
  let deps := dep_union_aux st1.(os_deps) st2.(os_deps) in
  mk_oct_state octs itvs rels deps.

Fixpoint merge_octs_narrow (l1 : list oct_entry) : list oct_entry -> oct_result (list oct_entry) :=
  fix go (l2 : list oct_entry) : oct_result (list oct_entry) :=
    match l1, l2 with
    | [], l => OVal l
    | l, [] => OVal l
    | e1 :: es1, e2 :: es2 =>
        match pair_compare e1.(oe_pair) e2.(oe_pair) with
        | Datatypes.Eq =>
            match diamond_narrow e1.(oe_diamond) e2.(oe_diamond),
                  merge_octs_narrow es1 es2 with
            | OVal d, OVal rest => OVal (mk_oct_entry e1.(oe_pair) d :: rest)
            | _, _ => OBot
            end
        | Datatypes.Lt =>
            match merge_octs_narrow es1 (e2 :: es2) with
            | OBot => OBot
            | OVal rest => OVal (e1 :: rest)
            end
        | Datatypes.Gt =>
            match go es2 with
            | OBot => OBot
            | OVal rest => OVal (e2 :: rest)
            end
        end
    end.

Fixpoint merge_itvs_narrow (l1 : list itv_entry) : list itv_entry -> oct_result (list itv_entry) :=
  fix go (l2 : list itv_entry) : oct_result (list itv_entry) :=
    match l1, l2 with
    | [], l => OVal l
    | l, [] => OVal l
    | e1 :: es1, e2 :: es2 =>
        match Z.compare e1.(ie_var) e2.(ie_var) with
        | Datatypes.Eq =>
            match ov_narrow e1.(ie_val) e2.(ie_val),
                  merge_itvs_narrow es1 es2 with
            | OVal ov, OVal rest => OVal (mk_itv_entry e1.(ie_var) ov :: rest)
            | _, _ => OBot
            end
        | Datatypes.Lt =>
            match merge_itvs_narrow es1 (e2 :: es2) with
            | OBot => OBot
            | OVal rest => OVal (e1 :: rest)
            end
        | Datatypes.Gt =>
            match go es2 with
            | OBot => OBot
            | OVal rest => OVal (e2 :: rest)
            end
        end
    end.

Definition oct_narrow (st1 st2 : oct_state) : oct_result oct_state :=
  match merge_octs_narrow st1.(os_octs) st2.(os_octs),
        merge_itvs_narrow st1.(os_itvs) st2.(os_itvs) with
  | OVal octs, OVal itvs =>
      OVal (mk_oct_state octs itvs (rels_from_octs octs) (dep_union_aux st1.(os_deps) st2.(os_deps)))
  | _, _ => OBot
  end.

(** ========================================================================= *)
(** Invalidation operations                                                   *)
(** ========================================================================= *)

Definition oct_forget_var (x : var_id) (st : oct_state) : oct_state :=
  let octs' :=
    filter (fun e => negb (Z.eqb e.(oe_pair).(vp_fst) x) &&
                     negb (Z.eqb e.(oe_pair).(vp_snd) x)) st.(os_octs) in
  let itvs' := itv_remove x st.(os_itvs) in
  let rels' := rels_from_octs octs' in
  let deps' := dep_remove x st.(os_deps) in
  mk_oct_state octs' itvs' rels' deps'.

Definition oct_kill_zone (z : zone_id) (st : oct_state) : oct_state :=
  let killed (v : var_id) : bool := z_mem z (dep_find v st) in
  let octs' :=
    filter (fun e => negb (killed e.(oe_pair).(vp_fst)) &&
                     negb (killed e.(oe_pair).(vp_snd))) st.(os_octs) in
  let itvs' := filter (fun e => negb (killed e.(ie_var))) st.(os_itvs) in
  let rels' := rels_from_octs octs' in
  let deps' := filter (fun e => negb (killed e.(de_var))) st.(os_deps) in
  mk_oct_state octs' itvs' rels' deps'.

Definition oct_kill_zones (zs : list zone_id) (st : oct_state) : oct_state :=
  fold_left (fun s z => oct_kill_zone z s) zs st.

(** ========================================================================= *)
(** Well-formedness and soundness theorems: [oct_top], intervals, deps        *)
(** ========================================================================= *)

Theorem oct_top_wf : wf_oct oct_top.
Proof.
  unfold wf_oct, oct_top; simpl.
  repeat split; try exact I; constructor.
Qed.

Theorem oct_top_sound : forall e, gamma_oct oct_top e.
Proof.
  intros e. split; intros ? ? H; discriminate.
Qed.

Theorem oct_set_interval_wf : forall v ov st,
  wf_oct st -> wf_oct_val ov -> wf_oct (oct_set_interval v ov st).
Proof.
  intros v ov st [Hos [Hof [His [Hif [Hrs [Hrf [Hds Hdf]]]]]]] Hov.
  unfold oct_set_interval, wf_oct; simpl.
  destruct (ov_is_top ov).
  - repeat split; try assumption.
    + apply itv_remove_sorted; exact His.
    + rewrite Forall_forall in *. intros e Hin. apply Hif. eapply itv_remove_In; exact Hin.
  - repeat split; try assumption.
    + apply itv_insert_sorted; exact His.
    + rewrite Forall_forall in *. intros e Hin.
      apply itv_insert_In in Hin. destruct Hin as [-> | Hin']; [exact Hov | apply Hif; exact Hin'].
Qed.

Theorem oct_set_interval_sound : forall v ov st e,
  wf_oct st ->
  gamma_oct st e ->
  gamma_oct_val ov (e v) ->
  gamma_oct (oct_set_interval v ov st) e.
Proof.
  intros v ov st e Hwf [Ho Hi] Hov.
  destruct Hwf as [_ [_ [His _]]].
  unfold oct_set_interval, gamma_oct, oct_find, itv_find in *; simpl.
  split; [exact Ho |].
  intros w ow Hf.
  destruct (ov_is_top ov).
  - rewrite itv_find_remove in Hf by exact His.
    destruct (Z.eqb w v); [discriminate | apply Hi; exact Hf].
  - rewrite itv_find_insert in Hf by exact His.
    destruct (Z.eqb_spec w v) as [-> | Hneq].
    + inversion Hf; subst. exact Hov.
    + apply Hi; exact Hf.
Qed.

Theorem oct_narrow_interval_wf : forall v ov st st',
  wf_oct st -> wf_oct_val ov ->
  oct_narrow_interval v ov st = OVal st' ->
  wf_oct st'.
Proof.
  intros v ov st st' Hwf Hov Heq.
  unfold oct_narrow_interval in Heq.
  destruct (itv_find v st) as [ov0 |] eqn:Hf.
  - destruct (ov_narrow ov0 ov) as [| ov'] eqn:Hn; [discriminate |].
    inversion Heq; subst.
    apply oct_set_interval_wf; [exact Hwf |].
    destruct Hwf as [_ [_ [_ [Hif _]]]].
    apply itv_find_aux_In in Hf. rewrite Forall_forall in Hif.
    specialize (Hif _ Hf). simpl in Hif.
    eapply ov_narrow_wf; [exact Hif | exact Hov | exact Hn].
  - inversion Heq; subst. apply oct_set_interval_wf; assumption.
Qed.

Theorem oct_narrow_interval_sound_int : forall v t st e x,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf t ->
  e v = CVInt x ->
  gamma_oct st e ->
  gamma_oct_val (OVInt t) (e v) ->
  exists st', oct_narrow_interval v (OVInt t) st = OVal st' /\ gamma_oct st' e.
Proof.
  intros v t st e x Hwf [_ Hint_i] Ht Hev Hg Hov.
  unfold oct_narrow_interval.
  destruct (itv_find v st) as [ov0 |] eqn:Hf.
  - destruct Hwf as [Hos [Hof [His [Hif [Hrs [Hrf [Hds Hdf]]]]]]].
    assert (Hwf' : wf_oct st) by (repeat split; assumption).
    apply itv_find_aux_In in Hf as Hin.
    rewrite Forall_forall in Hif, Hint_i.
    specialize (Hif _ Hin). specialize (Hint_i _ Hin). simpl in Hif, Hint_i.
    destruct ov0 as [t0 | f0]; [| discriminate].
    destruct Hg as [Ho Hi].
    pose proof (Hi v (OVInt t0) Hf) as Hg0.
    rewrite Hev in Hg0, Hov.
    pose proof (ov_narrow_sound_int t0 t Hif Ht x Hg0 Hov) as [ov' [Hn Hgov']].
    rewrite Hn. eexists; split; [reflexivity |].
    apply oct_set_interval_sound; [exact Hwf' | split; assumption | rewrite Hev; exact Hgov'].
  - eexists; split; [reflexivity | apply oct_set_interval_sound; assumption].
Qed.

Theorem oct_narrow_interval_sound : forall v ov st e,
  wf_oct st -> wf_oct_val ov ->
  gamma_oct st e ->
  gamma_oct_val ov (e v) ->
  exists st', oct_narrow_interval v ov st = OVal st' /\ gamma_oct st' e.
Proof.
  intros v ov st e Hwf Hov Hg Hgov.
  unfold oct_narrow_interval.
  destruct (itv_find v st) as [ov0 |] eqn:Hf.
  - destruct Hwf as [Hos [Hof [His [Hif [Hrs [Hrf [Hds Hdf]]]]]]].
    assert (Hwf' : wf_oct st) by (repeat split; assumption).
    apply itv_find_aux_In in Hf as Hin.
    rewrite Forall_forall in Hif. specialize (Hif _ Hin). simpl in Hif.
    destruct Hg as [Ho Hi].
    pose proof (Hi v ov0 Hf) as Hg0.
    pose proof (ov_narrow_sound ov0 ov Hif Hov (e v) Hg0 Hgov) as [ov' [Hn Hgov']].
    rewrite Hn. eexists; split; [reflexivity |].
    apply oct_set_interval_sound; [exact Hwf' | split; assumption | exact Hgov'].
  - eexists; split; [reflexivity | apply oct_set_interval_sound; assumption].
Qed.

Theorem oct_set_deps_wf : forall v zs st,
  wf_oct st -> wf_oct (oct_set_deps v zs st).
Proof.
  intros v zs st [Hos [Hof [His [Hif [Hrs [Hrf [Hds Hdf]]]]]]].
  unfold oct_set_deps, wf_oct; simpl.
  repeat split; try assumption.
  - apply dep_insert_sorted; exact Hds.
  - apply dep_insert_zones_sorted; [apply z_sort_dedup_sorted | exact Hdf].
Qed.

Theorem oct_set_deps_sound : forall v zs st e,
  gamma_oct (oct_set_deps v zs st) e <-> gamma_oct st e.
Proof.
  intros v zs st e. unfold oct_set_deps, gamma_oct, oct_find, itv_find; simpl. reflexivity.
Qed.

(** ========================================================================= *)
(** Well-formedness and soundness: [oct_add_diamond_nosat],                   *)
(** [oct_related_diamonds], [oct_add_diamond], [oct_add]                      *)
(** ========================================================================= *)

Lemma oct_insert_rel_wf : forall p d st,
  wf_oct st -> wf_pair p -> wf_diamond d ->
  wf_oct (mk_oct_state
            (oct_insert p d st.(os_octs))
            st.(os_itvs)
            (rel_add_edge p.(vp_snd) p.(vp_fst) (rel_add_edge p.(vp_fst) p.(vp_snd) st.(os_rels)))
            st.(os_deps)).
Proof.
  intros p d st [Hos [Hof [His [Hif [Hrs [Hrf [Hds Hdf]]]]]]] Hwp Hwd.
  set (rels1 := rel_add_edge p.(vp_fst) p.(vp_snd) st.(os_rels)).
  set (rels2 := rel_add_edge p.(vp_snd) p.(vp_fst) rels1).
  assert (Hrs1 : rel_entries_sorted rels1) by (apply rel_add_edge_sorted; exact Hrs).
  assert (Hrf1 : Forall (fun r => z_sorted r.(re_adj)) rels1) by (apply rel_add_edge_adj_sorted; exact Hrf).
  assert (Hrs2 : rel_entries_sorted rels2) by (apply rel_add_edge_sorted; exact Hrs1).
  assert (Hrf2 : Forall (fun r => z_sorted r.(re_adj)) rels2) by (apply rel_add_edge_adj_sorted; exact Hrf1).
  unfold wf_oct; simpl. repeat split; try assumption.
  - apply oct_insert_sorted; exact Hos.
  - rewrite Forall_forall in Hof. rewrite Forall_forall. intros e Hin.
    apply oct_insert_In in Hin.
    destruct Hin as [-> | Hin'].
    + simpl. split; [exact Hwp | split; [exact Hwd | split]].
      * unfold rel_find; simpl. unfold rels2.
        rewrite rel_find_add_edge by exact Hrs1.
        assert (Hm1 : z_mem p.(vp_snd) (rel_find_aux p.(vp_fst) rels1) = true).
        { unfold rels1. rewrite rel_find_add_edge by exact Hrs. rewrite Z.eqb_refl.
          apply z_mem_insert; [apply rel_find_z_sorted; exact Hrf | left; reflexivity]. }
        destruct (Z.eqb p.(vp_fst) p.(vp_snd)); [| exact Hm1].
        apply z_mem_insert; [apply rel_find_z_sorted; exact Hrf1 | right; exact Hm1].
      * unfold rel_find; simpl. unfold rels2.
        rewrite rel_find_add_edge by exact Hrs1. rewrite Z.eqb_refl.
        apply z_mem_insert; [apply rel_find_z_sorted; exact Hrf1 | left; reflexivity].
    + specialize (Hof e Hin'). destruct Hof as [H1 [H2 [H3 H4]]].
      split; [exact H1 | split; [exact H2 | split]]; unfold rel_find in *; simpl in *.
      * unfold rels2. rewrite rel_find_add_edge by exact Hrs1.
        assert (Hm1 : z_mem e.(oe_pair).(vp_snd) (rel_find_aux e.(oe_pair).(vp_fst) rels1) = true).
        { unfold rels1. rewrite rel_find_add_edge by exact Hrs.
          destruct (Z.eqb e.(oe_pair).(vp_fst) p.(vp_fst)); [| exact H3].
          apply z_mem_insert; [apply rel_find_z_sorted; exact Hrf | right; exact H3]. }
        destruct (Z.eqb e.(oe_pair).(vp_fst) p.(vp_snd)); [| exact Hm1].
        apply z_mem_insert; [apply rel_find_z_sorted; exact Hrf1 | right; exact Hm1].
      * unfold rels2. rewrite rel_find_add_edge by exact Hrs1.
        assert (Hm1 : z_mem e.(oe_pair).(vp_fst) (rel_find_aux e.(oe_pair).(vp_snd) rels1) = true).
        { unfold rels1. rewrite rel_find_add_edge by exact Hrs.
          destruct (Z.eqb e.(oe_pair).(vp_snd) p.(vp_fst)); [| exact H4].
          apply z_mem_insert; [apply rel_find_z_sorted; exact Hrf | right; exact H4]. }
        destruct (Z.eqb e.(oe_pair).(vp_snd) p.(vp_snd)); [| exact Hm1].
        apply z_mem_insert; [apply rel_find_z_sorted; exact Hrf1 | right; exact Hm1].
Qed.

Theorem oct_add_diamond_nosat_wf : forall p d st st',
  wf_oct st -> wf_pair p -> wf_diamond d ->
  oct_add_diamond_nosat p d st = OVal st' ->
  wf_oct st'.
Proof.
  intros p d st st' Hwf Hwp Hwd Heq.
  unfold oct_add_diamond_nosat in Heq.
  destruct (diamond_is_top d); [inversion Heq; subst; exact Hwf |].
  destruct (oct_find p st) as [d0 |] eqn:Hf.
  - destruct (diamond_narrow d0 d) as [| d'] eqn:Hn; [discriminate |].
    inversion Heq; subst.
    apply oct_insert_rel_wf; [exact Hwf | exact Hwp |].
    destruct Hwf as [_ [Hof _]]. apply oct_find_aux_In in Hf.
    rewrite Forall_forall in Hof. destruct (Hof _ Hf) as [_ [Hd0 _]].
    eapply diamond_narrow_wf; [exact Hd0 | exact Hwd | exact Hn].
  - inversion Heq; subst. apply oct_insert_rel_wf; assumption.
Qed.

Lemma oct_add_diamond_nosat_int_only : forall p d st st',
  int_only_oct st -> diamond_kind d = VKInt ->
  oct_add_diamond_nosat p d st = OVal st' ->
  int_only_oct st'.
Proof.
  intros p d st st' [Ho Hi] Hkd Heq.
  unfold oct_add_diamond_nosat in Heq.
  destruct (diamond_is_top d); [inversion Heq; subst; split; assumption |].
  destruct (oct_find p st) as [d0 |] eqn:Hf.
  - destruct (diamond_narrow d0 d) as [| d'] eqn:Hn; [discriminate |].
    inversion Heq; subst. split; [| exact Hi].
    simpl. rewrite Forall_forall in *. intros e Hin.
    apply oct_insert_In in Hin. destruct Hin as [-> | Hin']; [| apply Ho; exact Hin'].
    simpl. unfold diamond_narrow in Hn.
    destruct (ov_narrow d0.(d_add) d.(d_add)) as [| a] eqn:Ha; [discriminate |].
    destruct (ov_narrow d0.(d_sub) d.(d_sub)) as [| s] eqn:Hs; [discriminate |].
    inversion Hn; subst. unfold diamond_kind in *. simpl.
    pose proof (ov_narrow_kind _ _ _ Ha) as [Hka1 Hka2]. congruence.
  - inversion Heq; subst. split; [| exact Hi].
    simpl. rewrite Forall_forall in *. intros e Hin.
    apply oct_insert_In in Hin. destruct Hin as [-> | Hin']; [exact Hkd | apply Ho; exact Hin'].
Qed.

Theorem oct_add_diamond_nosat_sound_int : forall p a s st e x y,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf a -> IvalSpec.wf s ->
  e p.(vp_fst) = CVInt x -> e p.(vp_snd) = CVInt y ->
  gamma_oct st e ->
  gamma_diamond (mk_diamond (OVInt a) (OVInt s)) (e p.(vp_fst)) (e p.(vp_snd)) ->
  exists st', oct_add_diamond_nosat p (mk_diamond (OVInt a) (OVInt s)) st = OVal st' /\ gamma_oct st' e.
Proof.
  intros p a s st e x y Hwf [Hint_o _] Ha Hs Hx Hy Hg Hgd.
  unfold oct_add_diamond_nosat.
  destruct (diamond_is_top (mk_diamond (OVInt a) (OVInt s))); [eexists; split; [reflexivity | exact Hg] |].
  destruct Hwf as [Hos [Hof _]].
  destruct Hg as [Ho Hi].
  destruct (oct_find p st) as [d0 |] eqn:Hf.
  - apply oct_find_aux_In in Hf as Hin.
    rewrite Forall_forall in Hof, Hint_o.
    destruct (Hof _ Hin) as [_ [Hwd0 _]]. specialize (Hint_o _ Hin). simpl in Hwd0, Hint_o.
    destruct d0 as [[a0 | fa0] [s0 | fs0]]; destruct Hwd0 as [Hkd0 [Ha0 Hs0]];
      unfold diamond_kind in *; simpl in *; try discriminate.
    pose proof (Ho p _ Hf) as Hgd0.
    rewrite Hx, Hy in Hgd0, Hgd.
    pose proof (diamond_narrow_sound_int a0 s0 a s Ha0 Hs0 Ha Hs x y Hgd0 Hgd) as [d' [Hn Hgd']].
    rewrite Hn. eexists; split; [reflexivity |].
    split; [| exact Hi].
    intros q dq Hfq. unfold oct_find in Hfq; simpl in Hfq.
    rewrite oct_find_insert in Hfq by exact Hos.
    destruct (pair_eqb q p) eqn:Hqp.
    + apply pair_eqb_eq in Hqp. subst q. inversion Hfq; subst.
      rewrite Hx, Hy. exact Hgd'.
    + apply Ho; exact Hfq.
  - eexists; split; [reflexivity |].
    split; [| exact Hi].
    intros q dq Hfq. unfold oct_find in Hfq; simpl in Hfq.
    rewrite oct_find_insert in Hfq by exact Hos.
    destruct (pair_eqb q p) eqn:Hqp.
    + apply pair_eqb_eq in Hqp. subst q. inversion Hfq; subst. exact Hgd.
    + apply Ho; exact Hfq.
Qed.

Theorem oct_add_diamond_nosat_sound : forall p d st e,
  wf_oct st -> wf_diamond d ->
  gamma_oct st e ->
  gamma_diamond d (e p.(vp_fst)) (e p.(vp_snd)) ->
  exists st', oct_add_diamond_nosat p d st = OVal st' /\ gamma_oct st' e.
Proof.
  intros p d st e Hwf Hwd Hg Hgd.
  unfold oct_add_diamond_nosat.
  destruct (diamond_is_top d); [eexists; split; [reflexivity | exact Hg] |].
  destruct Hwf as [Hos [Hof _]].
  destruct Hg as [Ho Hi].
  destruct (oct_find p st) as [d0 |] eqn:Hf.
  - apply oct_find_aux_In in Hf as Hin.
    rewrite Forall_forall in Hof. destruct (Hof _ Hin) as [_ [Hwd0 _]]. simpl in Hwd0.
    pose proof (Ho p d0 Hf) as Hgd0.
    pose proof (diamond_narrow_sound d0 d Hwd0 Hwd _ _ Hgd0 Hgd) as [d' [Hn Hgd']].
    rewrite Hn. eexists; split; [reflexivity |].
    split; [| exact Hi].
    intros q dq Hfq. unfold oct_find in Hfq; simpl in Hfq.
    rewrite oct_find_insert in Hfq by exact Hos.
    destruct (pair_eqb q p) eqn:Hqp.
    + apply pair_eqb_eq in Hqp. subst q. inversion Hfq; subst. exact Hgd'.
    + apply Ho; exact Hfq.
  - eexists; split; [reflexivity |].
    split; [| exact Hi].
    intros q dq Hfq. unfold oct_find in Hfq; simpl in Hfq.
    rewrite oct_find_insert in Hfq by exact Hos.
    destruct (pair_eqb q p) eqn:Hqp.
    + apply pair_eqb_eq in Hqp. subst q. inversion Hfq; subst. exact Hgd.
    + apply Ho; exact Hfq.
Qed.

Lemma oct_related_diamonds_aux_spec : forall x adj st z d,
  wf_oct st ->
  In (z, d) (oct_related_diamonds_aux x adj st) ->
  wf_diamond d /\
  (int_only_oct st -> diamond_kind d = VKInt) /\
  (forall e, gamma_oct st e -> gamma_diamond d (e x) (e z)).
Proof.
  intros x adj st. induction adj as [| a rest IH]; intros z d Hwf Hin; simpl in Hin; [contradiction |].
  destruct (make_pair x a) as [[p sw] |] eqn:Hmp; [| apply IH; assumption].
  destruct (oct_find p st) as [d0 |] eqn:Hf; [| apply IH; assumption].
  destruct Hin as [Heq | Hin']; [| apply IH; assumption].
  inversion Heq; subst a d.
  destruct Hwf as [Hos [Hof _]].
  apply oct_find_aux_In in Hf as Hin0.
  rewrite Forall_forall in Hof. destruct (Hof _ Hin0) as [_ [Hwd0 _]]. simpl in Hwd0.
  pose proof (make_pair_spec x z p sw Hmp) as Hps.
  split; [| split].
  - apply diamond_swap_wf; exact Hwd0.
  - intros [Hint_o _]. rewrite Forall_forall in Hint_o. specialize (Hint_o _ Hin0).
    destruct sw; unfold diamond_kind, diamond_swap in *; simpl in *; exact Hint_o.
  - intros e [Ho _]. pose proof (Ho p d0 Hf) as Hgd0.
    apply diamond_swap_sound; [exact Hwd0 |].
    destruct Hps as [[-> [-> _]] | [-> [-> _]]]; exact Hgd0.
Qed.

Lemma oct_related_diamonds_aux_sound_int : forall x adj st z d e,
  wf_oct st -> int_only_oct st ->
  gamma_oct st e ->
  In (z, d) (oct_related_diamonds_aux x adj st) ->
  wf_diamond d /\
  diamond_kind d = VKInt /\
  gamma_diamond d (e x) (e z).
Proof.
  intros x adj st. induction adj as [| a rest IH]; intros z d e Hwf Hint Hg Hin; simpl in Hin; [contradiction |].
  destruct (make_pair x a) as [[p sw] |] eqn:Hmp; [| apply IH; assumption].
  destruct (oct_find p st) as [d0 |] eqn:Hf; [| apply IH; assumption].
  destruct Hin as [Heq | Hin']; [| apply IH; assumption].
  inversion Heq; subst a d.
  destruct Hwf as [Hos [Hof _]]. destruct Hint as [Hint_o _].
  apply oct_find_aux_In in Hf as Hin0.
  rewrite Forall_forall in Hof, Hint_o.
  destruct (Hof _ Hin0) as [_ [Hwd0 _]]. specialize (Hint_o _ Hin0). simpl in Hwd0, Hint_o.
  pose proof (make_pair_spec x z p sw Hmp) as Hps.
  destruct d0 as [[a0 | f0] [s0 | fs0]]; destruct Hwd0 as [Hkd0 [Ha0 Hs0]];
    unfold diamond_kind in *; simpl in *; try discriminate.
  split; [| split].
  - apply diamond_swap_wf. split; [reflexivity | split; assumption].
  - destruct sw; reflexivity.
  - destruct Hg as [Ho _]. pose proof (Ho p _ Hf) as Hgd0.
    destruct Hps as [[-> [-> _]] | [-> [-> _]]]; simpl in *.
    + exact Hgd0.
    + destruct (e x) as [vx | fx]; destruct (e z) as [vz | fz]; simpl in *; try (destruct Hgd0; contradiction).
      apply (diamond_swap_sound_int true a0 s0 vx vz Ha0 Hs0 Hgd0).
Qed.

Lemma oct_saturate_list_wf : forall src d adj st st',
  wf_oct st -> wf_diamond d ->
  Forall (fun p => wf_diamond (snd p)) adj ->
  oct_saturate_list src d adj st = OVal st' ->
  wf_oct st'.
Proof.
  intros src d adj. induction adj as [| [z dz] rest IH]; intros st st' Hwf Hwd Hfa Heq; simpl in Heq.
  - inversion Heq; subst; exact Hwf.
  - inversion Hfa as [| ? ? Hdz Hrest]; subst; simpl in Hdz.
    destruct (make_pair src z) as [[p sw] |] eqn:Hmp; [| eapply IH; eassumption].
    destruct (var_kind_eqb (diamond_kind d) (diamond_kind dz)); [| eapply IH; eassumption].
    destruct (diamond_transitive d dz) as [| d_sz] eqn:Htr; [discriminate |].
    destruct (oct_add_diamond_nosat p (diamond_swap sw d_sz) st) as [| st1] eqn:Hadd; [discriminate |].
    eapply IH; [| exact Hwd | exact Hrest | exact Heq].
    eapply oct_add_diamond_nosat_wf; [exact Hwf | eapply make_pair_wf; exact Hmp | | exact Hadd].
    apply diamond_swap_wf. eapply diamond_transitive_wf; [exact Hwd | exact Hdz | exact Htr].
Qed.

Lemma oct_saturate_list_int_only : forall src d adj st st',
  int_only_oct st -> diamond_kind d = VKInt ->
  oct_saturate_list src d adj st = OVal st' ->
  int_only_oct st'.
Proof.
  intros src d adj. induction adj as [| [z dz] rest IH]; intros st st' Hint Hkd Heq; simpl in Heq.
  - inversion Heq; subst; exact Hint.
  - destruct (make_pair src z) as [[p sw] |] eqn:Hmp; [| eapply IH; eassumption].
    destruct (var_kind_eqb (diamond_kind d) (diamond_kind dz)) eqn:Hk; [| eapply IH; eassumption].
    destruct (diamond_transitive d dz) as [| d_sz] eqn:Htr; [discriminate |].
    destruct (oct_add_diamond_nosat p (diamond_swap sw d_sz) st) as [| st1] eqn:Hadd; [discriminate |].
    eapply IH; [| exact Hkd | exact Heq].
    eapply oct_add_diamond_nosat_int_only; [exact Hint | | exact Hadd].
    unfold diamond_transitive in Htr.
    destruct (ov_narrow (ov_sub d.(d_add) dz.(d_sub)) (ov_add d.(d_sub) dz.(d_add))) as [| a] eqn:Ha; [discriminate |].
    destruct (ov_narrow (ov_sub d.(d_add) dz.(d_add)) (ov_add d.(d_sub) dz.(d_sub))) as [| s] eqn:Hs; [discriminate |].
    inversion Htr; subst.
    pose proof (ov_narrow_kind _ _ _ Ha) as [Hka _].
    rewrite ov_sub_kind in Hka.
    destruct sw; unfold diamond_kind, diamond_swap in *; simpl in *; congruence.
Qed.

Lemma oct_saturate_list_sound_int : forall src mid d adj st e,
  wf_oct st -> int_only_oct st ->
  wf_diamond d -> diamond_kind d = VKInt ->
  gamma_oct st e ->
  gamma_diamond d (e src) (e mid) ->
  Forall (fun p => wf_diamond (snd p) /\ diamond_kind (snd p) = VKInt /\ gamma_diamond (snd p) (e mid) (e (fst p))) adj ->
  exists st', oct_saturate_list src d adj st = OVal st' /\ gamma_oct st' e.
Proof.
  intros src mid d adj.
  induction adj as [| [z dz] rest IH]; intros st e Hwf Hint Hwd Hkd Hg Hgd Hfa; simpl.
  - eexists; split; [reflexivity | exact Hg].
  - inversion Hfa as [| ? ? [Hwdz [Hkdz Hgdz]] Hrest]; subst; simpl in Hwdz, Hkdz, Hgdz.
    destruct (make_pair src z) as [[p sw] |] eqn:Hmp; [| apply IH; assumption].
    rewrite Hkd, Hkdz; simpl.
    destruct d as [[a1 | f1] [s1 | fs1]]; destruct Hwd as [Hkd1' [Ha1 Hs1]];
      unfold diamond_kind in *; simpl in *; try discriminate.
    destruct dz as [[a2 | f2] [s2 | fs2]]; destruct Hwdz as [Hkd2' [Ha2 Hs2]];
      unfold diamond_kind in *; simpl in *; try discriminate.
    destruct (e src) as [vx | fx] eqn:Hsrc; destruct (e mid) as [vy | fy] eqn:Hmid; destruct (e z) as [vz | fz] eqn:Hz;
      simpl in *; try (destruct Hgd; contradiction); try (destruct Hgdz; contradiction).
    pose proof (diamond_transitive_sound_int a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy vz Hgd Hgdz) as [d_sz [Htr Hg_sz]].
    rewrite Htr.
    assert (Hwd1 : wf_diamond (mk_diamond (OVInt a1) (OVInt s1))) by (split; [reflexivity | split; assumption]).
    assert (Hwd2 : wf_diamond (mk_diamond (OVInt a2) (OVInt s2))) by (split; [reflexivity | split; assumption]).
    pose proof (diamond_transitive_wf _ _ _ Hwd1 Hwd2 Htr) as Hw_sz.
    destruct d_sz as [[asz | fsz] [ssz | fssz]]; destruct Hw_sz as [Hksz [Hasz Hssz]];
      simpl in *; try discriminate; try (destruct Hg_sz; contradiction).
    pose proof (make_pair_spec src z p sw Hmp) as Hps.
    assert (Hadd_ex : exists st1, oct_add_diamond_nosat p (diamond_swap sw (mk_diamond (OVInt asz) (OVInt ssz))) st = OVal st1 /\ gamma_oct st1 e).
    { destruct Hps as [[-> [-> _]] | [-> [-> _]]]; simpl in *.
      - eapply oct_add_diamond_nosat_sound_int; [exact Hwf | exact Hint | exact Hasz | exact Hssz | exact Hsrc | exact Hz | exact Hg | simpl; rewrite Hsrc, Hz; exact Hg_sz].
      - eapply oct_add_diamond_nosat_sound_int; [exact Hwf | exact Hint | exact Hasz | apply IvalArith.neg_wf; exact Hssz | exact Hz | exact Hsrc | exact Hg | simpl; rewrite Hz, Hsrc; apply (diamond_swap_sound_int true asz ssz vz vx Hasz Hssz Hg_sz)]. }
    destruct Hadd_ex as [st1 [Hadd Hg1]].
    rewrite Hadd.
    apply IH; [| | exact Hwd1 | reflexivity | exact Hg1 | rewrite Hsrc, Hmid; exact Hgd | rewrite Hmid; exact Hrest].
    + exact (oct_add_diamond_nosat_wf p (diamond_swap sw (mk_diamond (OVInt asz) (OVInt ssz))) st st1
               Hwf (make_pair_wf _ _ _ _ Hmp)
               (diamond_swap_wf sw (mk_diamond (OVInt asz) (OVInt ssz)) (conj eq_refl (conj Hasz Hssz))) Hadd).
    + exact (oct_add_diamond_nosat_int_only p (diamond_swap sw (mk_diamond (OVInt asz) (OVInt ssz))) st st1
               Hint (ltac:(destruct sw; reflexivity)) Hadd).
Qed.

Lemma oct_saturate_list_sound : forall src mid d adj st e,
  wf_oct st -> wf_diamond d ->
  gamma_oct st e ->
  gamma_diamond d (e src) (e mid) ->
  Forall (fun p => wf_diamond (snd p) /\ gamma_diamond (snd p) (e mid) (e (fst p))) adj ->
  exists st', oct_saturate_list src d adj st = OVal st' /\ gamma_oct st' e.
Proof.
  intros src mid d adj.
  induction adj as [| [z dz] rest IH]; intros st e Hwf Hwd Hg Hgd Hfa; simpl.
  - eexists; split; [reflexivity | exact Hg].
  - inversion Hfa as [| ? ? [Hwdz Hgdz] Hrest]; subst; simpl in Hwdz, Hgdz.
    destruct (make_pair src z) as [[p sw] |] eqn:Hmp; [| apply IH; assumption].
    destruct (var_kind_eqb (diamond_kind d) (diamond_kind dz)) eqn:Hk; [| apply IH; assumption].
    pose proof (diamond_transitive_sound d dz Hwd Hwdz _ _ _ Hgd Hgdz) as [d_sz [Htr Hg_sz]].
    rewrite Htr.
    pose proof (diamond_transitive_wf d dz d_sz Hwd Hwdz Htr) as Hw_sz.
    pose proof (make_pair_spec src z p sw Hmp) as Hps.
    assert (Hg_swap : gamma_diamond (diamond_swap sw d_sz) (e p.(vp_fst)) (e p.(vp_snd))).
    { apply diamond_swap_sound; [exact Hw_sz |].
      destruct Hps as [[-> [-> _]] | [-> [-> _]]]; exact Hg_sz. }
    pose proof (oct_add_diamond_nosat_sound p (diamond_swap sw d_sz) st e Hwf (diamond_swap_wf sw d_sz Hw_sz) Hg Hg_swap)
      as [st1 [Hadd Hg1]].
    rewrite Hadd.
    apply IH; [| exact Hwd | exact Hg1 | exact Hgd | exact Hrest].
    eapply oct_add_diamond_nosat_wf;
      [exact Hwf | eapply make_pair_wf; exact Hmp | apply diamond_swap_wf; exact Hw_sz | exact Hadd].
Qed.

Theorem oct_add_diamond_wf : forall saturate x y d st st',
  wf_oct st -> wf_diamond d ->
  oct_add_diamond saturate x y d st = OVal st' ->
  wf_oct st'.
Proof.
  intros saturate x y d st st' Hwf Hwd Heq.
  unfold oct_add_diamond in Heq.
  destruct (make_pair x y) as [[p sw] |] eqn:Hmp; [| inversion Heq; subst; exact Hwf].
  destruct (oct_add_diamond_nosat p (diamond_swap sw d) st) as [| st1] eqn:Hadd; [discriminate |].
  assert (Hwf1 : wf_oct st1).
  { eapply oct_add_diamond_nosat_wf;
      [exact Hwf | eapply make_pair_wf; exact Hmp | apply diamond_swap_wf; exact Hwd | exact Hadd]. }
  destruct saturate; [| inversion Heq; subst; exact Hwf1].
  destruct (oct_saturate_list x d (oct_related_diamonds y st1) st1) as [| st2] eqn:Hs1; [discriminate |].
  assert (Hwf2 : wf_oct st2).
  { eapply oct_saturate_list_wf; [exact Hwf1 | exact Hwd | | exact Hs1].
    rewrite Forall_forall. intros [z dz] Hin.
    exact (proj1 (oct_related_diamonds_aux_spec y (rel_find y st1) st1 z dz Hwf1 Hin)). }
  eapply oct_saturate_list_wf; [exact Hwf2 | apply diamond_swap_wf; exact Hwd | | exact Heq].
  rewrite Forall_forall. intros [z dz] Hin.
  exact (proj1 (oct_related_diamonds_aux_spec x (rel_find x st2) st2 z dz Hwf2 Hin)).
Qed.

Theorem oct_add_diamond_sound_int : forall saturate x y a s st e,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf a -> IvalSpec.wf s ->
  gamma_oct st e ->
  gamma_diamond (mk_diamond (OVInt a) (OVInt s)) (e x) (e y) ->
  exists st', oct_add_diamond saturate x y (mk_diamond (OVInt a) (OVInt s)) st = OVal st' /\ gamma_oct st' e.
Proof.
  intros saturate x y a s st e Hwf Hint Ha Hs Hg Hgd.
  unfold oct_add_diamond.
  destruct (make_pair x y) as [[p sw] |] eqn:Hmp; [| eexists; split; [reflexivity | exact Hg]].
  destruct (e x) as [vx | fx] eqn:Hx; destruct (e y) as [vy | fy] eqn:Hy; simpl in *;
    try (destruct Hgd; contradiction).
  pose proof (make_pair_spec x y p sw Hmp) as Hps.
  assert (Hadd_ex : exists st1, oct_add_diamond_nosat p (diamond_swap sw (mk_diamond (OVInt a) (OVInt s))) st = OVal st1 /\ gamma_oct st1 e).
  { destruct Hps as [[-> [-> _]] | [-> [-> _]]]; simpl in *.
    - eapply oct_add_diamond_nosat_sound_int; [exact Hwf | exact Hint | exact Ha | exact Hs | exact Hx | exact Hy | exact Hg | simpl; rewrite Hx, Hy; exact Hgd].
    - eapply oct_add_diamond_nosat_sound_int; [exact Hwf | exact Hint | exact Ha | apply IvalArith.neg_wf; exact Hs | exact Hy | exact Hx | exact Hg | simpl; rewrite Hy, Hx; apply (diamond_swap_sound_int true a s vy vx Ha Hs Hgd)]. }
  destruct Hadd_ex as [st1 [Hadd Hg1]].
  rewrite Hadd.
  destruct saturate; [| eexists; split; [reflexivity | exact Hg1]].
  assert (Hwd : wf_diamond (mk_diamond (OVInt a) (OVInt s))) by (split; [reflexivity | split; assumption]).
  assert (Hwf1 : wf_oct st1).
  { eapply oct_add_diamond_nosat_wf;
      [exact Hwf | eapply make_pair_wf; exact Hmp | apply diamond_swap_wf; exact Hwd | exact Hadd]. }
  assert (Hint1 : int_only_oct st1).
  { exact (oct_add_diamond_nosat_int_only p (diamond_swap sw (mk_diamond (OVInt a) (OVInt s))) st st1
             Hint (ltac:(destruct sw; reflexivity)) Hadd). }
  assert (Hfa1 : Forall (fun p0 => wf_diamond (snd p0) /\ diamond_kind (snd p0) = VKInt /\
                           gamma_diamond (snd p0) (e y) (e (fst p0))) (oct_related_diamonds y st1)).
  { rewrite Forall_forall. intros [z dz] Hin.
    exact (oct_related_diamonds_aux_sound_int y (rel_find y st1) st1 z dz e Hwf1 Hint1 Hg1 Hin). }
  pose proof (oct_saturate_list_sound_int x y (mk_diamond (OVInt a) (OVInt s))
                (oct_related_diamonds y st1) st1 e Hwf1 Hint1 Hwd eq_refl Hg1
                (ltac:(rewrite Hx, Hy; exact Hgd)) Hfa1) as [st2 [Hs1 Hg2]].
  rewrite Hs1.
  assert (Hwf2 : wf_oct st2).
  { eapply oct_saturate_list_wf; [exact Hwf1 | exact Hwd | | exact Hs1].
    rewrite Forall_forall in *. intros [z dz] Hin. exact (proj1 (Hfa1 _ Hin)). }
  assert (Hint2 : int_only_oct st2)
    by exact (oct_saturate_list_int_only x (mk_diamond (OVInt a) (OVInt s)) _ _ _ Hint1 eq_refl Hs1).
  assert (Hfa2 : Forall (fun p0 => wf_diamond (snd p0) /\ diamond_kind (snd p0) = VKInt /\
                           gamma_diamond (snd p0) (e x) (e (fst p0))) (oct_related_diamonds x st2)).
  { rewrite Forall_forall. intros [z dz] Hin.
    exact (oct_related_diamonds_aux_sound_int x (rel_find x st2) st2 z dz e Hwf2 Hint2 Hg2 Hin). }
  apply (oct_saturate_list_sound_int y x (diamond_swap true (mk_diamond (OVInt a) (OVInt s)))
           (oct_related_diamonds x st2) st2 e Hwf2 Hint2 (diamond_swap_wf true _ Hwd) eq_refl Hg2).
  - rewrite Hy, Hx. apply (diamond_swap_sound_int true a s vy vx Ha Hs Hgd).
  - exact Hfa2.
Qed.

Theorem oct_add_diamond_sound : forall saturate x y d st e,
  wf_oct st -> wf_diamond d ->
  gamma_oct st e ->
  gamma_diamond d (e x) (e y) ->
  exists st', oct_add_diamond saturate x y d st = OVal st' /\ gamma_oct st' e.
Proof.
  intros saturate x y d st e Hwf Hwd Hg Hgd.
  unfold oct_add_diamond.
  destruct (make_pair x y) as [[p sw] |] eqn:Hmp; [| eexists; split; [reflexivity | exact Hg]].
  pose proof (make_pair_spec x y p sw Hmp) as Hps.
  assert (Hg_swap : gamma_diamond (diamond_swap sw d) (e p.(vp_fst)) (e p.(vp_snd))).
  { apply diamond_swap_sound; [exact Hwd |].
    destruct Hps as [[-> [-> _]] | [-> [-> _]]]; exact Hgd. }
  pose proof (oct_add_diamond_nosat_sound p (diamond_swap sw d) st e Hwf (diamond_swap_wf sw d Hwd) Hg Hg_swap)
    as [st1 [Hadd Hg1]].
  rewrite Hadd.
  destruct saturate; [| eexists; split; [reflexivity | exact Hg1]].
  assert (Hwf1 : wf_oct st1).
  { eapply oct_add_diamond_nosat_wf;
      [exact Hwf | eapply make_pair_wf; exact Hmp | apply diamond_swap_wf; exact Hwd | exact Hadd]. }
  assert (Hfa1 : Forall (fun p0 => wf_diamond (snd p0) /\ gamma_diamond (snd p0) (e y) (e (fst p0)))
                   (oct_related_diamonds y st1)).
  { rewrite Forall_forall. intros [z dz] Hin.
    pose proof (oct_related_diamonds_aux_spec y (rel_find y st1) st1 z dz Hwf1 Hin) as [H1 [_ H2]].
    split; [exact H1 | apply H2; exact Hg1]. }
  pose proof (oct_saturate_list_sound x y d (oct_related_diamonds y st1) st1 e Hwf1 Hwd Hg1 Hgd Hfa1)
    as [st2 [Hs1 Hg2]].
  rewrite Hs1.
  assert (Hwf2 : wf_oct st2).
  { eapply oct_saturate_list_wf; [exact Hwf1 | exact Hwd | | exact Hs1].
    rewrite Forall_forall in *. intros [z dz] Hin. exact (proj1 (Hfa1 _ Hin)). }
  assert (Hfa2 : Forall (fun p0 => wf_diamond (snd p0) /\ gamma_diamond (snd p0) (e x) (e (fst p0)))
                   (oct_related_diamonds x st2)).
  { rewrite Forall_forall. intros [z dz] Hin.
    pose proof (oct_related_diamonds_aux_spec x (rel_find x st2) st2 z dz Hwf2 Hin) as [H1 [_ H2]].
    split; [exact H1 | apply H2; exact Hg2]. }
  apply (oct_saturate_list_sound y x (diamond_swap true d) (oct_related_diamonds x st2) st2 e
           Hwf2 (diamond_swap_wf true d Hwd) Hg2).
  - apply diamond_swap_sound; [exact Hwd | exact Hgd].
  - exact Hfa2.
Qed.

Theorem oct_add_wf : forall saturate x y op v st st',
  wf_oct st -> wf_oct_val v ->
  oct_add saturate x y op v st = OVal st' ->
  wf_oct st'.
Proof.
  intros saturate x y op v st st' Hwf Hv Heq.
  eapply oct_add_diamond_wf; [exact Hwf | apply diamond_make_wf; exact Hv | exact Heq].
Qed.

Theorem oct_add_sound_int : forall saturate x y op t st e,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf t ->
  gamma_oct st e ->
  gamma_oct_val_rel (OVInt t) op (e x) (e y) ->
  exists st', oct_add saturate x y op (OVInt t) st = OVal st' /\ gamma_oct st' e.
Proof.
  intros saturate x y op t st e Hwf Hint Ht Hg Hrel.
  unfold oct_add.
  destruct (e x) as [vx | fx] eqn:Hx; destruct (e y) as [vy | fy] eqn:Hy; simpl in Hrel; try contradiction.
  destruct op; simpl.
  - apply oct_add_diamond_sound_int; [exact Hwf | exact Hint | exact Ht | apply IvalSpec.top_wf | exact Hg |].
    rewrite Hx, Hy. exact (diamond_make_sound_int OpAdd t vx vy Hrel).
  - apply oct_add_diamond_sound_int; [exact Hwf | exact Hint | apply IvalSpec.top_wf | exact Ht | exact Hg |].
    rewrite Hx, Hy. exact (diamond_make_sound_int OpSub t vx vy Hrel).
Qed.

Theorem oct_add_sound : forall saturate x y op v st e,
  wf_oct st -> wf_oct_val v ->
  gamma_oct st e ->
  gamma_oct_val_rel v op (e x) (e y) ->
  exists st', oct_add saturate x y op v st = OVal st' /\ gamma_oct st' e.
Proof.
  intros saturate x y op v st e Hwf Hv Hg Hrel.
  unfold oct_add.
  apply oct_add_diamond_sound; [exact Hwf | apply diamond_make_wf; exact Hv | exact Hg |].
  apply diamond_make_sound. exact Hrel.
Qed.

(** ========================================================================= *)
(** Inclusion soundness                                                       *)
(** ========================================================================= *)

Lemma oct_octs_included_spec : forall st1 l2,
  oct_octs_included st1 l2 = true ->
  forall e, In e l2 ->
    exists d1, oct_find e.(oe_pair) st1 = Some d1 /\ diamond_is_included d1 e.(oe_diamond) = true.
Proof.
  intros st1 l2. induction l2 as [| e0 es IH]; intros Hinc e Hin; [contradiction |].
  simpl in Hinc. destruct (oct_find e0.(oe_pair) st1) as [d1 |] eqn:Hf; [| discriminate].
  rewrite andb_true_iff in Hinc. destruct Hinc as [Hd Hrest].
  destruct Hin as [<- | Hin']; [exists d1; split; assumption | apply IH; assumption].
Qed.

Lemma oct_itvs_included_spec : forall st1 l2,
  oct_itvs_included st1 l2 = true ->
  forall e, In e l2 ->
    exists ov1, itv_find e.(ie_var) st1 = Some ov1 /\ ov_is_included ov1 e.(ie_val) = true.
Proof.
  intros st1 l2. induction l2 as [| e0 es IH]; intros Hinc e Hin; [contradiction |].
  simpl in Hinc. destruct (itv_find e0.(ie_var) st1) as [ov1 |] eqn:Hf; [| discriminate].
  rewrite andb_true_iff in Hinc. destruct Hinc as [Hov Hrest].
  destruct Hin as [<- | Hin']; [exists ov1; split; assumption | apply IH; assumption].
Qed.

Theorem oct_is_included_sound_int : forall st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  oct_is_included st1 st2 = true ->
  forall e, gamma_oct st1 e -> gamma_oct st2 e.
Proof.
  intros st1 st2 Hwf1 Hwf2 [Ho1i Hi1i] [Ho2i Hi2i] Hinc e [Ho1 Hi1].
  unfold oct_is_included in Hinc. rewrite andb_true_iff in Hinc.
  destruct Hinc as [Hinc_o Hinc_i].
  destruct Hwf1 as [_ [Hof1 [_ [Hif1 _]]]].
  destruct Hwf2 as [_ [Hof2 [_ [Hif2 _]]]].
  rewrite Forall_forall in Hof1, Hif1, Hof2, Hif2, Ho1i, Hi1i, Ho2i, Hi2i.
  split.
  - intros p d2 Hf2.
    apply oct_find_aux_In in Hf2 as Hin2.
    destruct (oct_octs_included_spec st1 _ Hinc_o _ Hin2) as [d1 [Hf1 Hdi]].
    apply oct_find_aux_In in Hf1 as Hin1.
    destruct (Hof1 _ Hin1) as [_ [Hwd1 _]]. destruct (Hof2 _ Hin2) as [_ [Hwd2 _]].
    specialize (Ho1i _ Hin1). specialize (Ho2i _ Hin2). simpl in *.
    destruct d1 as [[a1 | ?] [s1 | ?]]; destruct d2 as [[a2 | ?] [s2 | ?]];
      destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
      unfold diamond_kind in *; simpl in *; try discriminate.
    pose proof (Ho1 p _ Hf1) as Hg1.
    destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?];
      simpl in *; try (destruct Hg1; contradiction).
    exact (diamond_is_included_sound_int a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 Hdi vx vy Hg1).
  - intros v ov2 Hf2.
    apply itv_find_aux_In in Hf2 as Hin2.
    destruct (oct_itvs_included_spec st1 _ Hinc_i _ Hin2) as [ov1 [Hf1 Hovi]].
    apply itv_find_aux_In in Hf1 as Hin1.
    specialize (Hif1 _ Hin1). specialize (Hif2 _ Hin2).
    specialize (Hi1i _ Hin1). specialize (Hi2i _ Hin2). simpl in *.
    destruct ov1 as [t1 | ?]; destruct ov2 as [t2 | ?]; simpl in *; try discriminate.
    pose proof (Hi1 v _ Hf1) as Hg1.
    destruct (e v) as [vx | ?]; simpl in *; try contradiction.
    exact (ov_is_included_sound_int t1 t2 Hif1 Hif2 Hovi vx Hg1).
Qed.

Theorem oct_is_included_sound : forall st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  oct_is_included st1 st2 = true ->
  forall e, gamma_oct st1 e -> gamma_oct st2 e.
Proof.
  intros st1 st2 Hwf1 Hwf2 Hinc e [Ho1 Hi1].
  unfold oct_is_included in Hinc. rewrite andb_true_iff in Hinc.
  destruct Hinc as [Hinc_o Hinc_i].
  destruct Hwf1 as [_ [Hof1 [_ [Hif1 _]]]].
  destruct Hwf2 as [_ [Hof2 [_ [Hif2 _]]]].
  rewrite Forall_forall in Hof1, Hif1, Hof2, Hif2.
  split.
  - intros p d2 Hf2.
    apply oct_find_aux_In in Hf2 as Hin2.
    destruct (oct_octs_included_spec st1 _ Hinc_o _ Hin2) as [d1 [Hf1 Hdi]].
    apply oct_find_aux_In in Hf1 as Hin1.
    destruct (Hof1 _ Hin1) as [_ [Hwd1 _]]. destruct (Hof2 _ Hin2) as [_ [Hwd2 _]].
    eapply diamond_is_included_sound; [exact Hwd1 | exact Hwd2 | exact Hdi | apply Ho1; exact Hf1].
  - intros v ov2 Hf2.
    apply itv_find_aux_In in Hf2 as Hin2.
    destruct (oct_itvs_included_spec st1 _ Hinc_i _ Hin2) as [ov1 [Hf1 Hovi]].
    apply itv_find_aux_In in Hf1 as Hin1.
    eapply ov_is_included_sound; [exact (Hif1 _ Hin1) | exact (Hif2 _ Hin2) | exact Hovi | apply Hi1; exact Hf1].
Qed.

(** ========================================================================= *)
(** Generic merge lemmas for [oct_join] and [oct_widen]                       *)
(** ========================================================================= *)

Lemma infer_diamond_opt_wf : forall p st d,
  wf_oct st -> infer_diamond_opt p st = Some d -> wf_diamond d.
Proof.
  intros p st d Hwf Heq.
  unfold infer_diamond_opt in Heq.
  destruct (itv_find p.(vp_fst) st) as [v1 |] eqn:H1; [| discriminate].
  destruct (itv_find p.(vp_snd) st) as [v2 |] eqn:H2; [| discriminate].
  destruct (var_kind_eqb (ov_kind v1) (ov_kind v2)); [| discriminate].
  inversion Heq; subst.
  destruct Hwf as [_ [_ [_ [Hif _]]]]. rewrite Forall_forall in Hif.
  apply diamond_from_intervals_wf;
    [exact (Hif _ (itv_find_aux_In _ _ _ H1)) | exact (Hif _ (itv_find_aux_In _ _ _ H2))].
Qed.

Lemma infer_diamond_opt_int_only : forall p st d,
  int_only_oct st -> infer_diamond_opt p st = Some d -> diamond_kind d = VKInt.
Proof.
  intros p st d [_ Hi] Heq.
  unfold infer_diamond_opt in Heq.
  destruct (itv_find p.(vp_fst) st) as [v1 |] eqn:H1; [| discriminate].
  destruct (itv_find p.(vp_snd) st) as [v2 |] eqn:H2; [| discriminate].
  destruct (var_kind_eqb (ov_kind v1) (ov_kind v2)); [| discriminate].
  inversion Heq; subst.
  rewrite Forall_forall in Hi.
  specialize (Hi _ (itv_find_aux_In _ _ _ H1)). simpl in Hi.
  unfold diamond_kind, diamond_from_intervals; simpl.
  rewrite ov_add_kind. exact Hi.
Qed.

Lemma infer_diamond_opt_sound_int : forall p st d e,
  wf_oct st -> int_only_oct st ->
  gamma_oct st e ->
  infer_diamond_opt p st = Some d ->
  gamma_diamond d (e p.(vp_fst)) (e p.(vp_snd)).
Proof.
  intros p st d e Hwf [_ Hii] [_ Hi] Heq.
  unfold infer_diamond_opt in Heq.
  destruct (itv_find p.(vp_fst) st) as [v1 |] eqn:H1; [| discriminate].
  destruct (itv_find p.(vp_snd) st) as [v2 |] eqn:H2; [| discriminate].
  destruct (var_kind_eqb (ov_kind v1) (ov_kind v2)); [| discriminate].
  inversion Heq; subst.
  destruct Hwf as [_ [_ [_ [Hif _]]]]. rewrite Forall_forall in Hif, Hii.
  specialize (Hif _ (itv_find_aux_In _ _ _ H1)) as Hw1.
  specialize (Hif _ (itv_find_aux_In _ _ _ H2)) as Hw2.
  specialize (Hii _ (itv_find_aux_In _ _ _ H1)) as Hk1.
  specialize (Hii _ (itv_find_aux_In _ _ _ H2)) as Hk2.
  simpl in *.
  destruct v1 as [t1 | ?]; destruct v2 as [t2 | ?]; simpl in *; try discriminate.
  pose proof (Hi _ _ H1) as Hg1. pose proof (Hi _ _ H2) as Hg2.
  destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?]; simpl in *; try contradiction.
  apply diamond_from_intervals_sound_int; assumption.
Qed.

Lemma infer_diamond_opt_sound : forall p st d e,
  wf_oct st ->
  gamma_oct st e ->
  infer_diamond_opt p st = Some d ->
  gamma_diamond d (e p.(vp_fst)) (e p.(vp_snd)).
Proof.
  intros p st d e Hwf [_ Hi] Heq.
  unfold infer_diamond_opt in Heq.
  destruct (itv_find p.(vp_fst) st) as [v1 |] eqn:H1; [| discriminate].
  destruct (itv_find p.(vp_snd) st) as [v2 |] eqn:H2; [| discriminate].
  destruct (var_kind_eqb (ov_kind v1) (ov_kind v2)) eqn:Hk; [| discriminate].
  apply var_kind_eqb_eq in Hk.
  inversion Heq; subst.
  destruct Hwf as [_ [_ [_ [Hif _]]]]. rewrite Forall_forall in Hif.
  apply diamond_from_intervals_sound;
    [exact (Hif _ (itv_find_aux_In _ _ _ H1))
    | exact (Hif _ (itv_find_aux_In _ _ _ H2))
    | exact Hk
    | apply Hi; exact H1
    | apply Hi; exact H2].
Qed.

Ltac lift_merge_in H :=
  destruct H as [[da [db [H1 [H2 [H3 H4]]]]] | [[da [db [H1 [H2 [H3 H4]]]]] | [da [db [H1 [H2 [H3 H4]]]]]]];
  [left; exists da, db; repeat split; try assumption; try (right; exact H1); try (right; exact H2)
  | right; left; exists da, db; repeat split; try assumption; try (right; exact H1)
  | right; right; exists da, db; repeat split; try assumption; try (right; exact H2)].

Lemma merge_octs_join_like_In : forall comb infer_itvs st1 st2 l1 l2 e,
  In e (merge_octs_join_like comb infer_itvs st1 st2 l1 l2) ->
  (exists d1 d2, In (mk_oct_entry e.(oe_pair) d1) l1 /\ In (mk_oct_entry e.(oe_pair) d2) l2 /\
     diamond_kind d1 = diamond_kind d2 /\ e.(oe_diamond) = comb d1 d2) \/
  (exists d1 d2, In (mk_oct_entry e.(oe_pair) d1) l1 /\ infer_diamond_opt e.(oe_pair) st2 = Some d2 /\
     diamond_kind d1 = diamond_kind d2 /\ e.(oe_diamond) = comb d1 d2) \/
  (exists d1 d2, infer_diamond_opt e.(oe_pair) st1 = Some d1 /\ In (mk_oct_entry e.(oe_pair) d2) l2 /\
     diamond_kind d1 = diamond_kind d2 /\ e.(oe_diamond) = comb d1 d2).
Proof.
  intros comb infer_itvs st1 st2 l1.
  induction l1 as [| [p1 d1] es1 IH1]; intros l2.
  - induction l2 as [| [p2 d2] es2 IH2]; intros e Hin; simpl in Hin; [contradiction |].
    destruct infer_itvs; [| contradiction].
    destruct (infer_diamond_opt p2 st1) as [di1 |] eqn:Hinf; [| specialize (IH2 e Hin); lift_merge_in IH2].
    destruct (var_kind_eqb (diamond_kind di1) (diamond_kind d2)) eqn:Hk;
      [| specialize (IH2 e Hin); lift_merge_in IH2].
    destruct (diamond_is_top (comb di1 d2)).
    + specialize (IH2 e Hin); lift_merge_in IH2.
    + destruct Hin as [<- | Hin'].
      * apply var_kind_eqb_eq in Hk. right; right. exists di1, d2. simpl.
        split; [exact Hinf | split; [left; reflexivity | split; [exact Hk | reflexivity]]].
      * specialize (IH2 e Hin'); lift_merge_in IH2.
  - induction l2 as [| [p2 d2] es2 IH2]; intros e Hin; simpl in Hin.
    + destruct infer_itvs; [| contradiction].
      destruct (infer_diamond_opt p1 st2) as [di2 |] eqn:Hinf;
        [| specialize (IH1 [] e Hin); lift_merge_in IH1].
      destruct (var_kind_eqb (diamond_kind d1) (diamond_kind di2)) eqn:Hk;
        [| specialize (IH1 [] e Hin); lift_merge_in IH1].
      destruct (diamond_is_top (comb d1 di2)).
      * specialize (IH1 [] e Hin); lift_merge_in IH1.
      * destruct Hin as [<- | Hin'].
        -- apply var_kind_eqb_eq in Hk. right; left. exists d1, di2. simpl.
           split; [left; reflexivity | split; [exact Hinf | split; [exact Hk | reflexivity]]].
        -- specialize (IH1 [] e Hin'); lift_merge_in IH1.
    + destruct (pair_compare p1 p2) eqn:Hc.
      * apply pair_compare_eq in Hc. subst p2.
        destruct (var_kind_eqb (diamond_kind d1) (diamond_kind d2)) eqn:Hk.
        -- destruct (diamond_is_top (comb d1 d2)).
           ++ specialize (IH1 es2 e Hin); lift_merge_in IH1.
           ++ destruct Hin as [<- | Hin'].
              ** apply var_kind_eqb_eq in Hk. left. exists d1, d2. simpl.
                 split; [left; reflexivity | split; [left; reflexivity | split; [exact Hk | reflexivity]]].
              ** specialize (IH1 es2 e Hin'); lift_merge_in IH1.
        -- specialize (IH1 es2 e Hin); lift_merge_in IH1.
      * destruct infer_itvs.
        -- destruct (infer_diamond_opt p1 st2) as [di2 |] eqn:Hinf;
             [| specialize (IH1 (mk_oct_entry p2 d2 :: es2) e Hin); lift_merge_in IH1].
           destruct (var_kind_eqb (diamond_kind d1) (diamond_kind di2)) eqn:Hk;
             [| specialize (IH1 (mk_oct_entry p2 d2 :: es2) e Hin); lift_merge_in IH1].
           destruct (diamond_is_top (comb d1 di2)).
           ++ specialize (IH1 (mk_oct_entry p2 d2 :: es2) e Hin); lift_merge_in IH1.
           ++ destruct Hin as [<- | Hin'].
              ** apply var_kind_eqb_eq in Hk. right; left. exists d1, di2. simpl.
                 split; [left; reflexivity | split; [exact Hinf | split; [exact Hk | reflexivity]]].
              ** specialize (IH1 (mk_oct_entry p2 d2 :: es2) e Hin'); lift_merge_in IH1.
        -- specialize (IH1 (mk_oct_entry p2 d2 :: es2) e Hin); lift_merge_in IH1.
      * destruct infer_itvs.
        -- destruct (infer_diamond_opt p2 st1) as [di1 |] eqn:Hinf;
             [| specialize (IH2 e Hin); lift_merge_in IH2].
           destruct (var_kind_eqb (diamond_kind di1) (diamond_kind d2)) eqn:Hk;
             [| specialize (IH2 e Hin); lift_merge_in IH2].
           destruct (diamond_is_top (comb di1 d2)).
           ++ specialize (IH2 e Hin); lift_merge_in IH2.
           ++ destruct Hin as [<- | Hin'].
              ** apply var_kind_eqb_eq in Hk. right; right. exists di1, d2. simpl.
                 split; [exact Hinf | split; [left; reflexivity | split; [exact Hk | reflexivity]]].
              ** specialize (IH2 e Hin'); lift_merge_in IH2.
        -- specialize (IH2 e Hin); lift_merge_in IH2.
Qed.

Lemma merge_octs_join_like_pair_In : forall comb infer_itvs st1 st2 l1 l2 e,
  In e (merge_octs_join_like comb infer_itvs st1 st2 l1 l2) ->
  (exists d1, In (mk_oct_entry e.(oe_pair) d1) l1) \/
  (exists d2, In (mk_oct_entry e.(oe_pair) d2) l2).
Proof.
  intros comb infer_itvs st1 st2 l1 l2 e Hin.
  apply merge_octs_join_like_In in Hin.
  destruct Hin as [[d1 [d2 [H1 _]]] | [[d1 [d2 [H1 _]]] | [d1 [d2 [_ [H2 _]]]]]];
    [left; exists d1; exact H1 | left; exists d1; exact H1 | right; exists d2; exact H2].
Qed.

Lemma oct_entries_sorted_cons_lt : forall e l,
  oct_entries_sorted l ->
  (forall e', In e' l -> pair_lt e.(oe_pair) e'.(oe_pair)) ->
  oct_entries_sorted (e :: l).
Proof.
  intros e [| e1 es] Hs Hlt; simpl; [exact I |].
  split; [apply Hlt; left; reflexivity | exact Hs].
Qed.

Lemma merge_octs_join_like_sorted : forall comb infer_itvs st1 st2 l1 l2,
  oct_entries_sorted l1 -> oct_entries_sorted l2 ->
  oct_entries_sorted (merge_octs_join_like comb infer_itvs st1 st2 l1 l2).
Proof.
  intros comb infer_itvs st1 st2 l1.
  induction l1 as [| [p1 d1] es1 IH1]; intros l2 Hs1 Hs2.
  - induction l2 as [| [p2 d2] es2 IH2]; simpl; [exact I |].
    assert (Hs2' : oct_entries_sorted es2) by (eapply oct_entries_sorted_tail; exact Hs2).
    destruct infer_itvs; [| exact I].
    destruct (infer_diamond_opt p2 st1) as [di1 |]; [| apply IH2; exact Hs2'].
    destruct (var_kind_eqb (diamond_kind di1) (diamond_kind d2)); [| apply IH2; exact Hs2'].
    destruct (diamond_is_top (comb di1 d2)); [apply IH2; exact Hs2' |].
    apply oct_entries_sorted_cons_lt; [apply IH2; exact Hs2' |].
    intros e' Hin'. apply (merge_octs_join_like_pair_In comb true st1 st2 [] es2 e') in Hin'.
    destruct Hin' as [[? []] | [d' Hin'']].
    exact (oct_entries_sorted_lt_all (mk_oct_entry p2 d2) es2 Hs2 _ Hin'').
  - induction l2 as [| [p2 d2] es2 IH2]; simpl.
    + assert (Hs1' : oct_entries_sorted es1) by (eapply oct_entries_sorted_tail; exact Hs1).
      destruct infer_itvs; [| exact I].
      destruct (infer_diamond_opt p1 st2) as [di2 |]; [| apply IH1; [exact Hs1' | exact I]].
      destruct (var_kind_eqb (diamond_kind d1) (diamond_kind di2)); [| apply IH1; [exact Hs1' | exact I]].
      destruct (diamond_is_top (comb d1 di2)); [apply IH1; [exact Hs1' | exact I] |].
      apply oct_entries_sorted_cons_lt; [apply IH1; [exact Hs1' | exact I] |].
      intros e' Hin'. apply merge_octs_join_like_pair_In in Hin'.
      destruct Hin' as [[d' Hin''] | [? []]].
      exact (oct_entries_sorted_lt_all (mk_oct_entry p1 d1) es1 Hs1 _ Hin'').
    + assert (Hs1' : oct_entries_sorted es1) by (eapply oct_entries_sorted_tail; exact Hs1).
      assert (Hs2' : oct_entries_sorted es2) by (eapply oct_entries_sorted_tail; exact Hs2).
      destruct (pair_compare p1 p2) eqn:Hc.
      * apply pair_compare_eq in Hc. subst p2.
        destruct (var_kind_eqb (diamond_kind d1) (diamond_kind d2)); [| apply IH1; assumption].
        destruct (diamond_is_top (comb d1 d2)); [apply IH1; assumption |].
        apply oct_entries_sorted_cons_lt; [apply IH1; assumption |].
        intros e' Hin'. apply merge_octs_join_like_pair_In in Hin'.
        destruct Hin' as [[d' Hin''] | [d' Hin'']].
        -- exact (oct_entries_sorted_lt_all (mk_oct_entry p1 d1) es1 Hs1 _ Hin'').
        -- exact (oct_entries_sorted_lt_all (mk_oct_entry p1 d2) es2 Hs2 _ Hin'').
      * apply pair_compare_lt in Hc.
        destruct infer_itvs; [| apply IH1; assumption].
        destruct (infer_diamond_opt p1 st2) as [di2 |]; [| apply IH1; assumption].
        destruct (var_kind_eqb (diamond_kind d1) (diamond_kind di2)); [| apply IH1; assumption].
        destruct (diamond_is_top (comb d1 di2)); [apply IH1; assumption |].
        apply oct_entries_sorted_cons_lt; [apply IH1; assumption |].
        intros e' Hin'. apply merge_octs_join_like_pair_In in Hin'.
        destruct Hin' as [[d' Hin''] | [d' Hin'']].
        -- exact (oct_entries_sorted_lt_all (mk_oct_entry p1 d1) es1 Hs1 _ Hin'').
        -- destruct Hin'' as [Heq | Hin'''].
           ++ inversion Heq; subst. exact Hc.
           ++ eapply pair_lt_trans; [exact Hc | exact (oct_entries_sorted_lt_all (mk_oct_entry p2 d2) es2 Hs2 _ Hin''')].
      * apply pair_compare_gt in Hc.
        destruct infer_itvs; [| apply IH2; assumption].
        destruct (infer_diamond_opt p2 st1) as [di1 |]; [| apply IH2; assumption].
        destruct (var_kind_eqb (diamond_kind di1) (diamond_kind d2)); [| apply IH2; assumption].
        destruct (diamond_is_top (comb di1 d2)); [apply IH2; assumption |].
        apply oct_entries_sorted_cons_lt; [apply IH2; assumption |].
        intros e' Hin'. apply (merge_octs_join_like_pair_In comb true st1 st2 (mk_oct_entry p1 d1 :: es1) es2 e') in Hin'.
        destruct Hin' as [[d' Hin''] | [d' Hin'']].
        -- destruct Hin'' as [Heq | Hin'''].
           ++ inversion Heq; subst. exact Hc.
           ++ eapply pair_lt_trans; [exact Hc | exact (oct_entries_sorted_lt_all (mk_oct_entry p1 d1) es1 Hs1 _ Hin''')].
        -- exact (oct_entries_sorted_lt_all (mk_oct_entry p2 d2) es2 Hs2 _ Hin'').
Qed.

Lemma merge_itvs_join_like_In : forall comb l1 l2 e,
  In e (merge_itvs_join_like comb l1 l2) ->
  exists ov1 ov2,
    In (mk_itv_entry e.(ie_var) ov1) l1 /\
    In (mk_itv_entry e.(ie_var) ov2) l2 /\
    ov_kind ov1 = ov_kind ov2 /\
    e.(ie_val) = comb ov1 ov2.
Proof.
  intros comb l1. induction l1 as [| [v1 ov1] es1 IH1]; intros l2; [intros e Hin; destruct l2; contradiction |].
  induction l2 as [| [v2 ov2] es2 IH2]; intros e Hin; simpl in Hin; [contradiction |].
  destruct (Z.compare_spec v1 v2) as [Heq | Hlt | Hgt].
  - subst v2. destruct (var_kind_eqb (ov_kind ov1) (ov_kind ov2)) eqn:Hk.
    + destruct (ov_is_top (comb ov1 ov2)).
      * destruct (IH1 es2 e Hin) as [a [b [H1 [H2 [Hk' He']]]]].
        exists a, b; repeat split; [right; exact H1 | right; exact H2 | exact Hk' | exact He'].
      * destruct Hin as [<- | Hin'].
        -- apply var_kind_eqb_eq in Hk. exists ov1, ov2; simpl;
           split; [left; reflexivity | split; [left; reflexivity | split; [exact Hk | reflexivity]]].
        -- destruct (IH1 es2 e Hin') as [a [b [H1 [H2 [Hk' He']]]]].
           exists a, b; repeat split; [right; exact H1 | right; exact H2 | exact Hk' | exact He'].
    + destruct (IH1 es2 e Hin) as [a [b [H1 [H2 [Hk' He']]]]].
      exists a, b; repeat split; [right; exact H1 | right; exact H2 | exact Hk' | exact He'].
  - destruct (IH1 (mk_itv_entry v2 ov2 :: es2) e Hin) as [a [b [H1 [H2 [Hk' He']]]]].
    exists a, b; repeat split; [right; exact H1 | exact H2 | exact Hk' | exact He'].
  - destruct (IH2 e Hin) as [a [b [H1 [H2 [Hk' He']]]]].
    exists a, b; repeat split; [exact H1 | right; exact H2 | exact Hk' | exact He'].
Qed.

Lemma itv_entries_sorted_cons_lt : forall e l,
  itv_entries_sorted l ->
  (forall e', In e' l -> e.(ie_var) < e'.(ie_var)) ->
  itv_entries_sorted (e :: l).
Proof.
  intros e [| e1 es] Hs Hlt; simpl; [exact I |].
  split; [apply Hlt; left; reflexivity | exact Hs].
Qed.

Lemma merge_itvs_join_like_sorted : forall comb l1 l2,
  itv_entries_sorted l1 -> itv_entries_sorted l2 ->
  itv_entries_sorted (merge_itvs_join_like comb l1 l2).
Proof.
  intros comb l1. induction l1 as [| [v1 ov1] es1 IH1]; intros l2 Hs1 Hs2; simpl; [destruct l2; exact I |].
  induction l2 as [| [v2 ov2] es2 IH2]; simpl; [exact I |].
  assert (Hs1' : itv_entries_sorted es1) by (eapply itv_entries_sorted_tail; exact Hs1).
  assert (Hs2' : itv_entries_sorted es2) by (eapply itv_entries_sorted_tail; exact Hs2).
  destruct (Z.compare_spec v1 v2) as [Heq | Hlt | Hgt].
  - subst v2. destruct (var_kind_eqb (ov_kind ov1) (ov_kind ov2)); [| apply IH1; assumption].
    destruct (ov_is_top (comb ov1 ov2)); [apply IH1; assumption |].
    apply itv_entries_sorted_cons_lt; [apply IH1; assumption |].
    intros e' Hin'. apply merge_itvs_join_like_In in Hin'.
    destruct Hin' as [a [_ [Hin'' _]]].
    exact (itv_entries_sorted_lt_all (mk_itv_entry v1 ov1) es1 Hs1 _ Hin'').
  - apply IH1; assumption.
  - apply IH2; exact Hs2'.
Qed.

Lemma oct_join_like_wf : forall comb_d comb_v infer_itvs st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  (forall d1 d2, wf_diamond d1 -> wf_diamond d2 -> wf_diamond (comb_d d1 d2)) ->
  (forall v1 v2, wf_oct_val v1 -> wf_oct_val v2 -> wf_oct_val (comb_v v1 v2)) ->
  let octs := merge_octs_join_like comb_d infer_itvs st1 st2 st1.(os_octs) st2.(os_octs) in
  let itvs := merge_itvs_join_like comb_v st1.(os_itvs) st2.(os_itvs) in
  wf_oct (mk_oct_state octs itvs (rels_from_octs octs) (dep_union_aux st1.(os_deps) st2.(os_deps))).
Proof.
  intros comb_d comb_v infer_itvs st1 st2 Hwf1 Hwf2 Hcd Hcv octs itvs.
  pose proof Hwf1 as [Hos1 [Hof1 [His1 [Hif1 [Hrs1 [Hrf1 [Hds1 Hdf1]]]]]]].
  pose proof Hwf2 as [Hos2 [Hof2 [His2 [Hif2 [Hrs2 [Hrf2 [Hds2 Hdf2]]]]]]].
  destruct (rels_from_octs_wf octs) as [Hrs Hrf].
  destruct (dep_union_wf st1.(os_deps) st2.(os_deps) Hds2 Hdf2) as [Hds Hdf].
  unfold wf_oct; simpl. repeat split; try assumption.
  - apply merge_octs_join_like_sorted; assumption.
  - rewrite Forall_forall in *. intros e Hin.
    pose proof (rels_from_octs_mem octs e Hin) as [Hm1 Hm2].
    apply merge_octs_join_like_In in Hin.
    destruct Hin as [[d1 [d2 [H1 [H2 [_ Hd]]]]] | [[d1 [d2 [H1 [H2 [_ Hd]]]]] | [d1 [d2 [H1 [H2 [_ Hd]]]]]]].
    + destruct (Hof1 _ H1) as [Hp [Hwd1 _]]. destruct (Hof2 _ H2) as [_ [Hwd2 _]].
      simpl in *. rewrite Hd. repeat split; try assumption; apply Hcd; assumption.
    + destruct (Hof1 _ H1) as [Hp [Hwd1 _]].
      pose proof (infer_diamond_opt_wf _ _ _ Hwf2 H2) as Hwd2.
      simpl in *. rewrite Hd. repeat split; try assumption; apply Hcd; assumption.
    + destruct (Hof2 _ H2) as [Hp [Hwd2 _]].
      pose proof (infer_diamond_opt_wf _ _ _ Hwf1 H1) as Hwd1.
      simpl in *. rewrite Hd. repeat split; try assumption; apply Hcd; assumption.
  - apply merge_itvs_join_like_sorted; assumption.
  - rewrite Forall_forall in *. intros e Hin.
    apply merge_itvs_join_like_In in Hin.
    destruct Hin as [ov1 [ov2 [H1 [H2 [_ Hov]]]]].
    rewrite Hov. apply Hcv; [exact (Hif1 _ H1) | exact (Hif2 _ H2)].
Qed.

Theorem oct_join_wf : forall infer_itvs st1 st2,
  wf_oct st1 -> wf_oct st2 -> wf_oct (oct_join infer_itvs st1 st2).
Proof.
  intros infer_itvs st1 st2 H1 H2.
  apply oct_join_like_wf; [exact H1 | exact H2 | apply diamond_join_wf | apply ov_join_wf].
Qed.

Theorem oct_widen_wf : forall infer_itvs hints st1 st2,
  wf_oct st1 -> wf_oct st2 -> wf_oct (oct_widen infer_itvs hints st1 st2).
Proof.
  intros infer_itvs hints st1 st2 H1 H2.
  apply oct_join_like_wf; [exact H1 | exact H2 | apply diamond_widen_wf | apply ov_widen_wf].
Qed.

Theorem oct_join_sound_int : forall infer_itvs st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  forall e, (gamma_oct st1 e \/ gamma_oct st2 e) ->
    gamma_oct (oct_join infer_itvs st1 st2) e.
Proof.
  intros infer_itvs st1 st2 Hwf1 Hwf2 Hint1 Hint2 e Hge.
  pose proof Hwf1 as [Hos1 [Hof1 [His1 [Hif1 _]]]].
  pose proof Hwf2 as [Hos2 [Hof2 [His2 [Hif2 _]]]].
  pose proof Hint1 as [Ho1i Hi1i]. pose proof Hint2 as [Ho2i Hi2i].
  rewrite Forall_forall in Hof1, Hif1, Hof2, Hif2, Ho1i, Hi1i, Ho2i, Hi2i.
  split.
  - intros p d Hf. apply oct_find_aux_In in Hf. apply merge_octs_join_like_In in Hf.
    destruct Hf as [[d1 [d2 [H1 [H2 [_ Hd]]]]] | [[d1 [d2 [H1 [H2 [_ Hd]]]]] | [d1 [d2 [H1 [H2 [_ Hd]]]]]]];
      simpl in *; subst d.
    + destruct (Hof1 _ H1) as [_ [Hwd1 _]]. destruct (Hof2 _ H2) as [_ [Hwd2 _]].
      specialize (Ho1i _ H1). specialize (Ho2i _ H2). simpl in *.
      destruct d1 as [[a1 | ?] [s1 | ?]]; destruct d2 as [[a2 | ?] [s2 | ?]];
        destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hge as [[Ho1 _] | [Ho2 _]].
      * pose proof (Ho1 _ _ (oct_find_aux_complete _ _ _ Hos1 H1)) as Hg1.
        destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?]; simpl in *; try (destruct Hg1; contradiction).
        apply diamond_join_sound_int; [exact Ha1 | exact Hs1 | exact Ha2 | exact Hs2 | left; exact Hg1].
      * pose proof (Ho2 _ _ (oct_find_aux_complete _ _ _ Hos2 H2)) as Hg2.
        destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?]; simpl in *; try (destruct Hg2; contradiction).
        apply diamond_join_sound_int; [exact Ha1 | exact Hs1 | exact Ha2 | exact Hs2 | right; exact Hg2].
    + destruct (Hof1 _ H1) as [_ [Hwd1 _]]. specialize (Ho1i _ H1).
      pose proof (infer_diamond_opt_wf _ _ _ Hwf2 H2) as Hwd2.
      pose proof (infer_diamond_opt_int_only _ _ _ Hint2 H2) as Hk2.
      destruct d1 as [[a1 | ?] [s1 | ?]]; destruct d2 as [[a2 | ?] [s2 | ?]];
        destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hge as [[Ho1 _] | Hg2].
      * pose proof (Ho1 _ _ (oct_find_aux_complete _ _ _ Hos1 H1)) as Hg1.
        destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?]; simpl in *; try (destruct Hg1; contradiction).
        apply diamond_join_sound_int; [exact Ha1 | exact Hs1 | exact Ha2 | exact Hs2 | left; exact Hg1].
      * pose proof (infer_diamond_opt_sound_int _ _ _ _ Hwf2 Hint2 Hg2 H2) as Hgd2.
        destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?]; simpl in *; try (destruct Hgd2; contradiction).
        apply diamond_join_sound_int; [exact Ha1 | exact Hs1 | exact Ha2 | exact Hs2 | right; exact Hgd2].
    + destruct (Hof2 _ H2) as [_ [Hwd2 _]]. specialize (Ho2i _ H2).
      pose proof (infer_diamond_opt_wf _ _ _ Hwf1 H1) as Hwd1.
      pose proof (infer_diamond_opt_int_only _ _ _ Hint1 H1) as Hk1.
      destruct d1 as [[a1 | ?] [s1 | ?]]; destruct d2 as [[a2 | ?] [s2 | ?]];
        destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hge as [Hg1 | [Ho2 _]].
      * pose proof (infer_diamond_opt_sound_int _ _ _ _ Hwf1 Hint1 Hg1 H1) as Hgd1.
        destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?]; simpl in *; try (destruct Hgd1; contradiction).
        apply diamond_join_sound_int; [exact Ha1 | exact Hs1 | exact Ha2 | exact Hs2 | left; exact Hgd1].
      * pose proof (Ho2 _ _ (oct_find_aux_complete _ _ _ Hos2 H2)) as Hg2.
        destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?]; simpl in *; try (destruct Hg2; contradiction).
        apply diamond_join_sound_int; [exact Ha1 | exact Hs1 | exact Ha2 | exact Hs2 | right; exact Hg2].
  - intros v ov Hf. apply itv_find_aux_In in Hf. apply merge_itvs_join_like_In in Hf.
    destruct Hf as [ov1 [ov2 [H1 [H2 [_ Hov]]]]]; simpl in *; subst ov.
    specialize (Hif1 _ H1). specialize (Hif2 _ H2).
    specialize (Hi1i _ H1). specialize (Hi2i _ H2). simpl in *.
    destruct ov1 as [t1 | ?]; destruct ov2 as [t2 | ?]; simpl in *; try discriminate.
    destruct Hge as [[_ Hi1] | [_ Hi2]].
    + pose proof (Hi1 _ _ (itv_find_aux_complete _ _ _ His1 H1)) as Hg1.
      destruct (e v) as [vx | ?]; simpl in *; try contradiction.
      apply ov_join_sound_int; [exact Hif1 | exact Hif2 | left; exact Hg1].
    + pose proof (Hi2 _ _ (itv_find_aux_complete _ _ _ His2 H2)) as Hg2.
      destruct (e v) as [vx | ?]; simpl in *; try contradiction.
      apply ov_join_sound_int; [exact Hif1 | exact Hif2 | right; exact Hg2].
Qed.

Theorem oct_join_sound : forall infer_itvs st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  forall e, (gamma_oct st1 e \/ gamma_oct st2 e) ->
    gamma_oct (oct_join infer_itvs st1 st2) e.
Proof.
  intros infer_itvs st1 st2 Hwf1 Hwf2 e Hge.
  pose proof Hwf1 as [Hos1 [Hof1 [His1 [Hif1 _]]]].
  pose proof Hwf2 as [Hos2 [Hof2 [His2 [Hif2 _]]]].
  rewrite Forall_forall in Hof1, Hif1, Hof2, Hif2.
  split.
  - intros p d Hf. apply oct_find_aux_In in Hf. apply merge_octs_join_like_In in Hf.
    destruct Hf as [[d1 [d2 [H1 [H2 [Hk Hd]]]]] | [[d1 [d2 [H1 [H2 [Hk Hd]]]]] | [d1 [d2 [H1 [H2 [Hk Hd]]]]]]];
      simpl in *; subst d.
    + destruct (Hof1 _ H1) as [_ [Hwd1 _]]. destruct (Hof2 _ H2) as [_ [Hwd2 _]].
      apply diamond_join_sound; [exact Hwd1 | exact Hwd2 | exact Hk |].
      destruct Hge as [[Ho1 _] | [Ho2 _]];
        [left; apply Ho1; apply oct_find_aux_complete; assumption
        | right; apply Ho2; apply oct_find_aux_complete; assumption].
    + destruct (Hof1 _ H1) as [_ [Hwd1 _]].
      pose proof (infer_diamond_opt_wf _ _ _ Hwf2 H2) as Hwd2.
      apply diamond_join_sound; [exact Hwd1 | exact Hwd2 | exact Hk |].
      destruct Hge as [[Ho1 _] | Hg2];
        [left; apply Ho1; apply oct_find_aux_complete; assumption
        | right; apply (infer_diamond_opt_sound _ _ _ _ Hwf2 Hg2 H2)].
    + destruct (Hof2 _ H2) as [_ [Hwd2 _]].
      pose proof (infer_diamond_opt_wf _ _ _ Hwf1 H1) as Hwd1.
      apply diamond_join_sound; [exact Hwd1 | exact Hwd2 | exact Hk |].
      destruct Hge as [Hg1 | [Ho2 _]];
        [left; apply (infer_diamond_opt_sound _ _ _ _ Hwf1 Hg1 H1)
        | right; apply Ho2; apply oct_find_aux_complete; assumption].
  - intros v ov Hf. apply itv_find_aux_In in Hf. apply merge_itvs_join_like_In in Hf.
    destruct Hf as [ov1 [ov2 [H1 [H2 [Hk Hov]]]]]; simpl in *; subst ov.
    apply ov_join_sound; [exact (Hif1 _ H1) | exact (Hif2 _ H2) | exact Hk |].
    destruct Hge as [[_ Hi1] | [_ Hi2]];
      [left; apply Hi1; apply itv_find_aux_complete; assumption
      | right; apply Hi2; apply itv_find_aux_complete; assumption].
Qed.

Theorem oct_widen_sound_int : forall infer_itvs hints st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  forall e, (gamma_oct st1 e \/ gamma_oct st2 e) ->
    gamma_oct (oct_widen infer_itvs hints st1 st2) e.
Proof.
  intros infer_itvs hints st1 st2 Hwf1 Hwf2 Hint1 Hint2 e Hge.
  pose proof Hwf1 as [Hos1 [Hof1 [His1 [Hif1 _]]]].
  pose proof Hwf2 as [Hos2 [Hof2 [His2 [Hif2 _]]]].
  pose proof Hint1 as [Ho1i Hi1i]. pose proof Hint2 as [Ho2i Hi2i].
  rewrite Forall_forall in Hof1, Hif1, Hof2, Hif2, Ho1i, Hi1i, Ho2i, Hi2i.
  split.
  - intros p d Hf. apply oct_find_aux_In in Hf. apply merge_octs_join_like_In in Hf.
    destruct Hf as [[d1 [d2 [H1 [H2 [_ Hd]]]]] | [[d1 [d2 [H1 [H2 [_ Hd]]]]] | [d1 [d2 [H1 [H2 [_ Hd]]]]]]];
      simpl in *; subst d.
    + destruct (Hof1 _ H1) as [_ [Hwd1 _]]. destruct (Hof2 _ H2) as [_ [Hwd2 _]].
      specialize (Ho1i _ H1). specialize (Ho2i _ H2). simpl in *.
      destruct d1 as [[a1 | ?] [s1 | ?]]; destruct d2 as [[a2 | ?] [s2 | ?]];
        destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hge as [[Ho1 _] | [Ho2 _]].
      * pose proof (Ho1 _ _ (oct_find_aux_complete _ _ _ Hos1 H1)) as Hg1.
        destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?]; simpl in *; try (destruct Hg1; contradiction).
        apply diamond_widen_sound_int; [exact Ha1 | exact Hs1 | exact Ha2 | exact Hs2 | left; exact Hg1].
      * pose proof (Ho2 _ _ (oct_find_aux_complete _ _ _ Hos2 H2)) as Hg2.
        destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?]; simpl in *; try (destruct Hg2; contradiction).
        apply diamond_widen_sound_int; [exact Ha1 | exact Hs1 | exact Ha2 | exact Hs2 | right; exact Hg2].
    + destruct (Hof1 _ H1) as [_ [Hwd1 _]]. specialize (Ho1i _ H1).
      pose proof (infer_diamond_opt_wf _ _ _ Hwf2 H2) as Hwd2.
      pose proof (infer_diamond_opt_int_only _ _ _ Hint2 H2) as Hk2.
      destruct d1 as [[a1 | ?] [s1 | ?]]; destruct d2 as [[a2 | ?] [s2 | ?]];
        destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hge as [[Ho1 _] | Hg2].
      * pose proof (Ho1 _ _ (oct_find_aux_complete _ _ _ Hos1 H1)) as Hg1.
        destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?]; simpl in *; try (destruct Hg1; contradiction).
        apply diamond_widen_sound_int; [exact Ha1 | exact Hs1 | exact Ha2 | exact Hs2 | left; exact Hg1].
      * pose proof (infer_diamond_opt_sound_int _ _ _ _ Hwf2 Hint2 Hg2 H2) as Hgd2.
        destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?]; simpl in *; try (destruct Hgd2; contradiction).
        apply diamond_widen_sound_int; [exact Ha1 | exact Hs1 | exact Ha2 | exact Hs2 | right; exact Hgd2].
    + destruct (Hof2 _ H2) as [_ [Hwd2 _]]. specialize (Ho2i _ H2).
      pose proof (infer_diamond_opt_wf _ _ _ Hwf1 H1) as Hwd1.
      pose proof (infer_diamond_opt_int_only _ _ _ Hint1 H1) as Hk1.
      destruct d1 as [[a1 | ?] [s1 | ?]]; destruct d2 as [[a2 | ?] [s2 | ?]];
        destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hge as [Hg1 | [Ho2 _]].
      * pose proof (infer_diamond_opt_sound_int _ _ _ _ Hwf1 Hint1 Hg1 H1) as Hgd1.
        destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?]; simpl in *; try (destruct Hgd1; contradiction).
        apply diamond_widen_sound_int; [exact Ha1 | exact Hs1 | exact Ha2 | exact Hs2 | left; exact Hgd1].
      * pose proof (Ho2 _ _ (oct_find_aux_complete _ _ _ Hos2 H2)) as Hg2.
        destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?]; simpl in *; try (destruct Hg2; contradiction).
        apply diamond_widen_sound_int; [exact Ha1 | exact Hs1 | exact Ha2 | exact Hs2 | right; exact Hg2].
  - intros v ov Hf. apply itv_find_aux_In in Hf. apply merge_itvs_join_like_In in Hf.
    destruct Hf as [ov1 [ov2 [H1 [H2 [_ Hov]]]]]; simpl in *; subst ov.
    specialize (Hif1 _ H1). specialize (Hif2 _ H2).
    specialize (Hi1i _ H1). specialize (Hi2i _ H2). simpl in *.
    destruct ov1 as [t1 | ?]; destruct ov2 as [t2 | ?]; simpl in *; try discriminate.
    destruct Hge as [[_ Hi1] | [_ Hi2]].
    + pose proof (Hi1 _ _ (itv_find_aux_complete _ _ _ His1 H1)) as Hg1.
      destruct (e v) as [vx | ?]; simpl in *; try contradiction.
      apply ov_widen_sound_int; [exact Hif1 | exact Hif2 | left; exact Hg1].
    + pose proof (Hi2 _ _ (itv_find_aux_complete _ _ _ His2 H2)) as Hg2.
      destruct (e v) as [vx | ?]; simpl in *; try contradiction.
      apply ov_widen_sound_int; [exact Hif1 | exact Hif2 | right; exact Hg2].
Qed.

Theorem oct_widen_sound : forall infer_itvs hints st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  forall e, (gamma_oct st1 e \/ gamma_oct st2 e) ->
    gamma_oct (oct_widen infer_itvs hints st1 st2) e.
Proof.
  intros infer_itvs hints st1 st2 Hwf1 Hwf2 e Hge.
  pose proof Hwf1 as [Hos1 [Hof1 [His1 [Hif1 _]]]].
  pose proof Hwf2 as [Hos2 [Hof2 [His2 [Hif2 _]]]].
  rewrite Forall_forall in Hof1, Hif1, Hof2, Hif2.
  split.
  - intros p d Hf. apply oct_find_aux_In in Hf. apply merge_octs_join_like_In in Hf.
    destruct Hf as [[d1 [d2 [H1 [H2 [Hk Hd]]]]] | [[d1 [d2 [H1 [H2 [Hk Hd]]]]] | [d1 [d2 [H1 [H2 [Hk Hd]]]]]]];
      simpl in *; subst d.
    + destruct (Hof1 _ H1) as [_ [Hwd1 _]]. destruct (Hof2 _ H2) as [_ [Hwd2 _]].
      apply diamond_widen_sound; [exact Hwd1 | exact Hwd2 | exact Hk |].
      destruct Hge as [[Ho1 _] | [Ho2 _]];
        [left; apply Ho1; apply oct_find_aux_complete; assumption
        | right; apply Ho2; apply oct_find_aux_complete; assumption].
    + destruct (Hof1 _ H1) as [_ [Hwd1 _]].
      pose proof (infer_diamond_opt_wf _ _ _ Hwf2 H2) as Hwd2.
      apply diamond_widen_sound; [exact Hwd1 | exact Hwd2 | exact Hk |].
      destruct Hge as [[Ho1 _] | Hg2];
        [left; apply Ho1; apply oct_find_aux_complete; assumption
        | right; apply (infer_diamond_opt_sound _ _ _ _ Hwf2 Hg2 H2)].
    + destruct (Hof2 _ H2) as [_ [Hwd2 _]].
      pose proof (infer_diamond_opt_wf _ _ _ Hwf1 H1) as Hwd1.
      apply diamond_widen_sound; [exact Hwd1 | exact Hwd2 | exact Hk |].
      destruct Hge as [Hg1 | [Ho2 _]];
        [left; apply (infer_diamond_opt_sound _ _ _ _ Hwf1 Hg1 H1)
        | right; apply Ho2; apply oct_find_aux_complete; assumption].
  - intros v ov Hf. apply itv_find_aux_In in Hf. apply merge_itvs_join_like_In in Hf.
    destruct Hf as [ov1 [ov2 [H1 [H2 [Hk Hov]]]]]; simpl in *; subst ov.
    apply ov_widen_sound; [exact (Hif1 _ H1) | exact (Hif2 _ H2) | exact Hk |].
    destruct Hge as [[_ Hi1] | [_ Hi2]];
      [left; apply Hi1; apply itv_find_aux_complete; assumption
      | right; apply Hi2; apply itv_find_aux_complete; assumption].
Qed.

(** ========================================================================= *)
(** Narrowing WF and soundness                                                *)
(** ========================================================================= *)

Lemma merge_octs_narrow_In : forall l1 l2 res e,
  merge_octs_narrow l1 l2 = OVal res ->
  In e res ->
  In e l1 \/ In e l2 \/
  (exists d1 d2, In (mk_oct_entry e.(oe_pair) d1) l1 /\ In (mk_oct_entry e.(oe_pair) d2) l2 /\
     diamond_narrow d1 d2 = OVal e.(oe_diamond)).
Proof.
  induction l1 as [| [p1 d1] es1 IH1]; intros l2 res e Heq Hin; simpl in Heq.
  - destruct l2; inversion Heq; subst; right; left; exact Hin.
  - revert res e Heq Hin. induction l2 as [| [p2 d2] es2 IH2]; intros res e Heq Hin; simpl in Heq.
    + inversion Heq; subst. left; exact Hin.
    + destruct (pair_compare p1 p2) eqn:Hc.
      * apply pair_compare_eq in Hc. subst p2.
        destruct (diamond_narrow d1 d2) as [| d] eqn:Hn; [discriminate |].
        destruct (merge_octs_narrow es1 es2) as [| rest] eqn:Hr; [discriminate |].
        inversion Heq; subst. destruct Hin as [<- | Hin'].
        -- right; right; exists d1, d2; simpl; repeat split; [left; reflexivity | left; reflexivity | exact Hn].
        -- destruct (IH1 es2 rest e Hr Hin') as [H | [H | [a [b [H1 [H2 H3]]]]]];
             [left; right; exact H | right; left; right; exact H
             | right; right; exists a, b; repeat split; [right; exact H1 | right; exact H2 | exact H3]].
      * destruct (merge_octs_narrow es1 (mk_oct_entry p2 d2 :: es2)) as [| rest] eqn:Hr; [discriminate |].
        inversion Heq; subst. destruct Hin as [<- | Hin'].
        -- left; left; reflexivity.
        -- destruct (IH1 _ rest e Hr Hin') as [H | [H | [a [b [H1 [H2 H3]]]]]];
             [left; right; exact H | right; left; exact H
             | right; right; exists a, b; repeat split; [right; exact H1 | exact H2 | exact H3]].
      * match type of Heq with match ?X with _ => _ end = _ =>
          assert (Hfold : X = merge_octs_narrow (mk_oct_entry p1 d1 :: es1) es2) by reflexivity;
          rewrite Hfold in Heq; clear Hfold end.
        destruct (merge_octs_narrow (mk_oct_entry p1 d1 :: es1) es2) as [| rest] eqn:Hr; [discriminate |].
        inversion Heq; subst. destruct Hin as [<- | Hin'].
        -- right; left; left; reflexivity.
        -- destruct (IH2 rest e Hr Hin') as [H | [H | [a [b [H1 [H2 H3]]]]]];
             [left; exact H | right; left; right; exact H
             | right; right; exists a, b; repeat split; [exact H1 | right; exact H2 | exact H3]].
Qed.

Lemma merge_octs_narrow_sorted : forall l1 l2 res,
  oct_entries_sorted l1 -> oct_entries_sorted l2 ->
  merge_octs_narrow l1 l2 = OVal res ->
  oct_entries_sorted res.
Proof.
  induction l1 as [| [p1 d1] es1 IH1]; intros l2 res Hs1 Hs2 Heq; simpl in Heq.
  - destruct l2; inversion Heq; subst; exact Hs2.
  - revert res Hs2 Heq. induction l2 as [| [p2 d2] es2 IH2]; intros res Hs2 Heq; simpl in Heq.
    + inversion Heq; subst; exact Hs1.
    + assert (Hs1' : oct_entries_sorted es1) by (eapply oct_entries_sorted_tail; exact Hs1).
      assert (Hs2' : oct_entries_sorted es2) by (eapply oct_entries_sorted_tail; exact Hs2).
      destruct (pair_compare p1 p2) eqn:Hc.
      * apply pair_compare_eq in Hc. subst p2.
        destruct (diamond_narrow d1 d2) as [| d]; [discriminate |].
        destruct (merge_octs_narrow es1 es2) as [| rest] eqn:Hr; [discriminate |].
        inversion Heq; subst.
        apply oct_entries_sorted_cons_lt; [exact (IH1 es2 rest Hs1' Hs2' Hr) |].
        intros e' Hin'. apply (merge_octs_narrow_In _ _ _ _ Hr) in Hin'.
        destruct Hin' as [H | [H | [a [b [H _]]]]].
        -- exact (oct_entries_sorted_lt_all (mk_oct_entry p1 d1) es1 Hs1 _ H).
        -- exact (oct_entries_sorted_lt_all (mk_oct_entry p1 d2) es2 Hs2 _ H).
        -- exact (oct_entries_sorted_lt_all (mk_oct_entry p1 d1) es1 Hs1 _ H).
      * apply pair_compare_lt in Hc.
        destruct (merge_octs_narrow es1 (mk_oct_entry p2 d2 :: es2)) as [| rest] eqn:Hr; [discriminate |].
        inversion Heq; subst.
        apply oct_entries_sorted_cons_lt; [exact (IH1 _ rest Hs1' Hs2 Hr) |].
        intros e' Hin'. apply (merge_octs_narrow_In _ _ _ _ Hr) in Hin'.
        destruct Hin' as [H | [H | [a [b [H _]]]]].
        -- exact (oct_entries_sorted_lt_all (mk_oct_entry p1 d1) es1 Hs1 _ H).
        -- destruct H as [<- | H']; [exact Hc | eapply pair_lt_trans; [exact Hc | exact (oct_entries_sorted_lt_all (mk_oct_entry p2 d2) es2 Hs2 _ H')]].
        -- exact (oct_entries_sorted_lt_all (mk_oct_entry p1 d1) es1 Hs1 _ H).
      * apply pair_compare_gt in Hc.
        match type of Heq with match ?X with _ => _ end = _ =>
          assert (Hfold : X = merge_octs_narrow (mk_oct_entry p1 d1 :: es1) es2) by reflexivity;
          rewrite Hfold in Heq; clear Hfold end.
        destruct (merge_octs_narrow (mk_oct_entry p1 d1 :: es1) es2) as [| rest] eqn:Hr; [discriminate |].
        inversion Heq; subst.
        apply oct_entries_sorted_cons_lt; [exact (IH2 rest Hs2' Hr) |].
        intros e' Hin'. apply (merge_octs_narrow_In _ _ _ _ Hr) in Hin'.
        destruct Hin' as [H | [H | [a [b [_ [H _]]]]]].
        -- destruct H as [<- | H']; [exact Hc | eapply pair_lt_trans; [exact Hc | exact (oct_entries_sorted_lt_all (mk_oct_entry p1 d1) es1 Hs1 _ H')]].
        -- exact (oct_entries_sorted_lt_all (mk_oct_entry p2 d2) es2 Hs2 _ H).
        -- exact (oct_entries_sorted_lt_all (mk_oct_entry p2 d2) es2 Hs2 _ H).
Qed.

Lemma merge_itvs_narrow_In : forall l1 l2 res e,
  merge_itvs_narrow l1 l2 = OVal res ->
  In e res ->
  In e l1 \/ In e l2 \/
  (exists ov1 ov2, In (mk_itv_entry e.(ie_var) ov1) l1 /\ In (mk_itv_entry e.(ie_var) ov2) l2 /\
     ov_narrow ov1 ov2 = OVal e.(ie_val)).
Proof.
  induction l1 as [| [v1 ov1] es1 IH1]; intros l2 res e Heq Hin; simpl in Heq.
  - destruct l2; inversion Heq; subst; right; left; exact Hin.
  - revert res e Heq Hin. induction l2 as [| [v2 ov2] es2 IH2]; intros res e Heq Hin; simpl in Heq.
    + inversion Heq; subst. left; exact Hin.
    + destruct (Z.compare_spec v1 v2) as [Heq' | Hlt | Hgt].
      * subst v2.
        destruct (ov_narrow ov1 ov2) as [| ov] eqn:Hn; [discriminate |].
        destruct (merge_itvs_narrow es1 es2) as [| rest] eqn:Hr; [discriminate |].
        inversion Heq; subst. destruct Hin as [<- | Hin'].
        -- right; right; exists ov1, ov2; simpl; repeat split; [left; reflexivity | left; reflexivity | exact Hn].
        -- destruct (IH1 es2 rest e Hr Hin') as [H | [H | [a [b [H1 [H2 H3]]]]]];
             [left; right; exact H | right; left; right; exact H
             | right; right; exists a, b; repeat split; [right; exact H1 | right; exact H2 | exact H3]].
      * destruct (merge_itvs_narrow es1 (mk_itv_entry v2 ov2 :: es2)) as [| rest] eqn:Hr; [discriminate |].
        inversion Heq; subst. destruct Hin as [<- | Hin'].
        -- left; left; reflexivity.
        -- destruct (IH1 _ rest e Hr Hin') as [H | [H | [a [b [H1 [H2 H3]]]]]];
             [left; right; exact H | right; left; exact H
             | right; right; exists a, b; repeat split; [right; exact H1 | exact H2 | exact H3]].
      * match type of Heq with match ?X with _ => _ end = _ =>
          assert (Hfold : X = merge_itvs_narrow (mk_itv_entry v1 ov1 :: es1) es2) by reflexivity;
          rewrite Hfold in Heq; clear Hfold end.
        destruct (merge_itvs_narrow (mk_itv_entry v1 ov1 :: es1) es2) as [| rest] eqn:Hr; [discriminate |].
        inversion Heq; subst. destruct Hin as [<- | Hin'].
        -- right; left; left; reflexivity.
        -- destruct (IH2 rest e Hr Hin') as [H | [H | [a [b [H1 [H2 H3]]]]]];
             [left; exact H | right; left; right; exact H
             | right; right; exists a, b; repeat split; [exact H1 | right; exact H2 | exact H3]].
Qed.

Lemma merge_itvs_narrow_sorted : forall l1 l2 res,
  itv_entries_sorted l1 -> itv_entries_sorted l2 ->
  merge_itvs_narrow l1 l2 = OVal res ->
  itv_entries_sorted res.
Proof.
  induction l1 as [| [v1 ov1] es1 IH1]; intros l2 res Hs1 Hs2 Heq; simpl in Heq.
  - destruct l2; inversion Heq; subst; exact Hs2.
  - revert res Hs2 Heq. induction l2 as [| [v2 ov2] es2 IH2]; intros res Hs2 Heq; simpl in Heq.
    + inversion Heq; subst; exact Hs1.
    + assert (Hs1' : itv_entries_sorted es1) by (eapply itv_entries_sorted_tail; exact Hs1).
      assert (Hs2' : itv_entries_sorted es2) by (eapply itv_entries_sorted_tail; exact Hs2).
      destruct (Z.compare_spec v1 v2) as [Heq' | Hlt | Hgt].
      * subst v2.
        destruct (ov_narrow ov1 ov2) as [| ov]; [discriminate |].
        destruct (merge_itvs_narrow es1 es2) as [| rest] eqn:Hr; [discriminate |].
        inversion Heq; subst.
        apply itv_entries_sorted_cons_lt; [exact (IH1 es2 rest Hs1' Hs2' Hr) |].
        intros e' Hin'. apply (merge_itvs_narrow_In _ _ _ _ Hr) in Hin'.
        destruct Hin' as [H | [H | [a [b [H _]]]]].
        -- exact (itv_entries_sorted_lt_all (mk_itv_entry v1 ov1) es1 Hs1 _ H).
        -- exact (itv_entries_sorted_lt_all (mk_itv_entry v1 ov2) es2 Hs2 _ H).
        -- exact (itv_entries_sorted_lt_all (mk_itv_entry v1 ov1) es1 Hs1 _ H).
      * destruct (merge_itvs_narrow es1 (mk_itv_entry v2 ov2 :: es2)) as [| rest] eqn:Hr; [discriminate |].
        inversion Heq; subst.
        apply itv_entries_sorted_cons_lt; [exact (IH1 _ rest Hs1' Hs2 Hr) |].
        intros e' Hin'. apply (merge_itvs_narrow_In _ _ _ _ Hr) in Hin'.
        destruct Hin' as [H | [H | [a [b [H _]]]]].
        -- exact (itv_entries_sorted_lt_all (mk_itv_entry v1 ov1) es1 Hs1 _ H).
        -- destruct H as [<- | H']; [exact Hlt | pose proof (itv_entries_sorted_lt_all (mk_itv_entry v2 ov2) es2 Hs2 _ H'); simpl in *; lia].
        -- exact (itv_entries_sorted_lt_all (mk_itv_entry v1 ov1) es1 Hs1 _ H).
      * match type of Heq with match ?X with _ => _ end = _ =>
          assert (Hfold : X = merge_itvs_narrow (mk_itv_entry v1 ov1 :: es1) es2) by reflexivity;
          rewrite Hfold in Heq; clear Hfold end.
        destruct (merge_itvs_narrow (mk_itv_entry v1 ov1 :: es1) es2) as [| rest] eqn:Hr; [discriminate |].
        inversion Heq; subst.
        apply itv_entries_sorted_cons_lt; [exact (IH2 rest Hs2' Hr) |].
        intros e' Hin'. apply (merge_itvs_narrow_In _ _ _ _ Hr) in Hin'.
        destruct Hin' as [H | [H | [a [b [_ [H _]]]]]].
        -- destruct H as [<- | H']; [exact Hgt | pose proof (itv_entries_sorted_lt_all (mk_itv_entry v1 ov1) es1 Hs1 _ H'); simpl in *; lia].
        -- exact (itv_entries_sorted_lt_all (mk_itv_entry v2 ov2) es2 Hs2 _ H).
        -- exact (itv_entries_sorted_lt_all (mk_itv_entry v2 ov2) es2 Hs2 _ H).
Qed.

Theorem oct_narrow_wf : forall st1 st2 st,
  wf_oct st1 -> wf_oct st2 ->
  oct_narrow st1 st2 = OVal st ->
  wf_oct st.
Proof.
  intros st1 st2 st Hwf1 Hwf2 Heq.
  unfold oct_narrow in Heq.
  destruct (merge_octs_narrow st1.(os_octs) st2.(os_octs)) as [| octs] eqn:Ho; [discriminate |].
  destruct (merge_itvs_narrow st1.(os_itvs) st2.(os_itvs)) as [| itvs] eqn:Hi; [discriminate |].
  inversion Heq; subst.
  pose proof Hwf1 as [Hos1 [Hof1 [His1 [Hif1 [Hrs1 [Hrf1 [Hds1 Hdf1]]]]]]].
  pose proof Hwf2 as [Hos2 [Hof2 [His2 [Hif2 [Hrs2 [Hrf2 [Hds2 Hdf2]]]]]]].
  destruct (rels_from_octs_wf octs) as [Hrs Hrf].
  destruct (dep_union_wf st1.(os_deps) st2.(os_deps) Hds2 Hdf2) as [Hds Hdf].
  unfold wf_oct; simpl. repeat split; try assumption.
  - exact (merge_octs_narrow_sorted _ _ _ Hos1 Hos2 Ho).
  - rewrite Forall_forall in *. intros e Hin.
    pose proof (rels_from_octs_mem octs e Hin) as [Hm1 Hm2].
    apply (merge_octs_narrow_In _ _ _ _ Ho) in Hin.
    destruct Hin as [H1 | [H2 | [d1 [d2 [H1 [H2 Hn]]]]]].
    + destruct (Hof1 _ H1) as [Hp [Hd _]]. split; [exact Hp | split; [exact Hd | split; assumption]].
    + destruct (Hof2 _ H2) as [Hp [Hd _]]. split; [exact Hp | split; [exact Hd | split; assumption]].
    + destruct (Hof1 _ H1) as [Hp [Hd1 _]]. destruct (Hof2 _ H2) as [_ [Hd2 _]].
      split; [exact Hp | split; [eapply diamond_narrow_wf; [exact Hd1 | exact Hd2 | exact Hn] | split; assumption]].
  - exact (merge_itvs_narrow_sorted _ _ _ His1 His2 Hi).
  - rewrite Forall_forall in *. intros e Hin.
    apply (merge_itvs_narrow_In _ _ _ _ Hi) in Hin.
    destruct Hin as [H1 | [H2 | [ov1 [ov2 [H1 [H2 Hn]]]]]].
    + exact (Hif1 _ H1).
    + exact (Hif2 _ H2).
    + exact (ov_narrow_wf _ _ _ (Hif1 _ H1) (Hif2 _ H2) Hn).
Qed.

Lemma merge_octs_narrow_sound_int : forall l1 l2 e,
  Forall (fun oe => wf_diamond oe.(oe_diamond) /\ diamond_kind oe.(oe_diamond) = VKInt /\
                    gamma_diamond oe.(oe_diamond) (e oe.(oe_pair).(vp_fst)) (e oe.(oe_pair).(vp_snd))) l1 ->
  Forall (fun oe => wf_diamond oe.(oe_diamond) /\ diamond_kind oe.(oe_diamond) = VKInt /\
                    gamma_diamond oe.(oe_diamond) (e oe.(oe_pair).(vp_fst)) (e oe.(oe_pair).(vp_snd))) l2 ->
  exists res, merge_octs_narrow l1 l2 = OVal res /\
    Forall (fun oe => gamma_diamond oe.(oe_diamond) (e oe.(oe_pair).(vp_fst)) (e oe.(oe_pair).(vp_snd))) res.
Proof.
  induction l1 as [| [p1 d1] es1 IH1]; intros l2 e Hf1 Hf2; simpl.
  - destruct l2; (eexists; split; [reflexivity |];
      rewrite Forall_forall in *; intros oe Hin; exact (proj2 (proj2 (Hf2 oe Hin)))).
  - induction l2 as [| [p2 d2] es2 IH2]; simpl.
    + eexists; split; [reflexivity |].
      rewrite Forall_forall in *. intros oe Hin. exact (proj2 (proj2 (Hf1 oe Hin))).
    + inversion Hf1 as [| ? ? [Hwd1 [Hkd1 Hgd1]] Hrest1]; subst; simpl in Hwd1, Hkd1, Hgd1.
      inversion Hf2 as [| ? ? [Hwd2 [Hkd2 Hgd2]] Hrest2]; subst; simpl in Hwd2, Hkd2, Hgd2.
      destruct (pair_compare p1 p2) eqn:Hc.
      * apply pair_compare_eq in Hc. subst p2.
        destruct d1 as [[a1 | ?] [s1 | ?]]; destruct d2 as [[a2 | ?] [s2 | ?]];
          destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
          unfold diamond_kind in *; simpl in *; try discriminate.
        destruct (e p1.(vp_fst)) as [vx | ?] eqn:Hx; destruct (e p1.(vp_snd)) as [vy | ?] eqn:Hy;
          simpl in *; try (destruct Hgd1; contradiction).
        pose proof (diamond_narrow_sound_int a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy Hgd1 Hgd2) as [d [Hn Hgd]].
        destruct (IH1 es2 e Hrest1 Hrest2) as [rest [Hr Hfr]].
        rewrite Hn, Hr. eexists; split; [reflexivity | constructor; [simpl; rewrite Hx, Hy; exact Hgd | exact Hfr]].
      * destruct (IH1 (mk_oct_entry p2 d2 :: es2) e Hrest1 Hf2) as [rest [Hr Hfr]].
        rewrite Hr. eexists; split; [reflexivity | constructor; [exact Hgd1 | exact Hfr]].
      * destruct (IH2 Hrest2) as [rest [Hr Hfr]].
        rewrite Hr. eexists; split; [reflexivity | constructor; [exact Hgd2 | exact Hfr]].
Qed.

Lemma merge_itvs_narrow_sound_int : forall l1 l2 e,
  Forall (fun ie => wf_oct_val ie.(ie_val) /\ ov_kind ie.(ie_val) = VKInt /\
                    gamma_oct_val ie.(ie_val) (e ie.(ie_var))) l1 ->
  Forall (fun ie => wf_oct_val ie.(ie_val) /\ ov_kind ie.(ie_val) = VKInt /\
                    gamma_oct_val ie.(ie_val) (e ie.(ie_var))) l2 ->
  exists res, merge_itvs_narrow l1 l2 = OVal res /\
    Forall (fun ie => gamma_oct_val ie.(ie_val) (e ie.(ie_var))) res.
Proof.
  induction l1 as [| [v1 ov1] es1 IH1]; intros l2 e Hf1 Hf2; simpl.
  - destruct l2; (eexists; split; [reflexivity |];
      rewrite Forall_forall in *; intros ie Hin; exact (proj2 (proj2 (Hf2 ie Hin)))).
  - induction l2 as [| [v2 ov2] es2 IH2]; simpl.
    + eexists; split; [reflexivity |].
      rewrite Forall_forall in *. intros ie Hin. exact (proj2 (proj2 (Hf1 ie Hin))).
    + inversion Hf1 as [| ? ? [Hw1 [Hk1 Hg1]] Hrest1]; subst; simpl in Hw1, Hk1, Hg1.
      inversion Hf2 as [| ? ? [Hw2 [Hk2 Hg2]] Hrest2]; subst; simpl in Hw2, Hk2, Hg2.
      destruct (Z.compare_spec v1 v2) as [Heq | Hlt | Hgt].
      * subst v2.
        destruct ov1 as [t1 | ?]; destruct ov2 as [t2 | ?]; simpl in Hw1, Hk1, Hg1, Hw2, Hk2, Hg2; try discriminate.
        destruct (e v1) as [vx | ?] eqn:Hx; simpl in Hg1, Hg2; try contradiction.
        pose proof (ov_narrow_sound_int t1 t2 Hw1 Hw2 vx Hg1 Hg2) as [ov [Hn Hgov]].
        destruct (IH1 es2 e Hrest1 Hrest2) as [rest [Hr Hfr]].
        rewrite Hn, Hr. eexists; split; [reflexivity | constructor; [simpl; rewrite Hx; exact Hgov | exact Hfr]].
      * destruct (IH1 (mk_itv_entry v2 ov2 :: es2) e Hrest1 Hf2) as [rest [Hr Hfr]].
        rewrite Hr. eexists; split; [reflexivity | constructor; [exact Hg1 | exact Hfr]].
      * destruct (IH2 Hrest2) as [rest [Hr Hfr]].
        rewrite Hr. eexists; split; [reflexivity | constructor; [exact Hg2 | exact Hfr]].
Qed.

Theorem oct_narrow_sound_int : forall st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  forall e, gamma_oct st1 e -> gamma_oct st2 e ->
    exists st, oct_narrow st1 st2 = OVal st /\ gamma_oct st e.
Proof.
  intros st1 st2 Hwf1 Hwf2 [Ho1i Hi1i] [Ho2i Hi2i] e Hg1 Hg2.
  pose proof Hwf1 as [Hos1 [Hof1 [His1 [Hif1 _]]]].
  pose proof Hwf2 as [Hos2 [Hof2 [His2 [Hif2 _]]]].
  apply (gamma_oct_iff_Forall st1 e Hwf1) in Hg1 as [Hgo1 Hgi1].
  apply (gamma_oct_iff_Forall st2 e Hwf2) in Hg2 as [Hgo2 Hgi2].
  assert (Hfo1 : Forall (fun oe => wf_diamond oe.(oe_diamond) /\ diamond_kind oe.(oe_diamond) = VKInt /\
                           gamma_diamond oe.(oe_diamond) (e oe.(oe_pair).(vp_fst)) (e oe.(oe_pair).(vp_snd))) st1.(os_octs)).
  { rewrite Forall_forall in *. intros oe Hin.
    destruct (Hof1 oe Hin) as [_ [Hwd _]]. split; [exact Hwd | split; [exact (Ho1i oe Hin) | exact (Hgo1 oe Hin)]]. }
  assert (Hfo2 : Forall (fun oe => wf_diamond oe.(oe_diamond) /\ diamond_kind oe.(oe_diamond) = VKInt /\
                           gamma_diamond oe.(oe_diamond) (e oe.(oe_pair).(vp_fst)) (e oe.(oe_pair).(vp_snd))) st2.(os_octs)).
  { rewrite Forall_forall in *. intros oe Hin.
    destruct (Hof2 oe Hin) as [_ [Hwd _]]. split; [exact Hwd | split; [exact (Ho2i oe Hin) | exact (Hgo2 oe Hin)]]. }
  assert (Hfi1 : Forall (fun ie => wf_oct_val ie.(ie_val) /\ ov_kind ie.(ie_val) = VKInt /\
                           gamma_oct_val ie.(ie_val) (e ie.(ie_var))) st1.(os_itvs)).
  { rewrite Forall_forall in *. intros ie Hin.
    repeat split; [exact (Hif1 ie Hin) | exact (Hi1i ie Hin) | exact (Hgi1 ie Hin)]. }
  assert (Hfi2 : Forall (fun ie => wf_oct_val ie.(ie_val) /\ ov_kind ie.(ie_val) = VKInt /\
                           gamma_oct_val ie.(ie_val) (e ie.(ie_var))) st2.(os_itvs)).
  { rewrite Forall_forall in *. intros ie Hin.
    repeat split; [exact (Hif2 ie Hin) | exact (Hi2i ie Hin) | exact (Hgi2 ie Hin)]. }
  destruct (merge_octs_narrow_sound_int _ _ e Hfo1 Hfo2) as [octs [Hmo Hgo]].
  destruct (merge_itvs_narrow_sound_int _ _ e Hfi1 Hfi2) as [itvs [Hmi Hgi]].
  unfold oct_narrow. rewrite Hmo, Hmi.
  eexists; split; [reflexivity |].
  split.
  - intros p d Hf. apply oct_find_aux_In in Hf. rewrite Forall_forall in Hgo. exact (Hgo _ Hf).
  - intros v ov Hf. apply itv_find_aux_In in Hf. rewrite Forall_forall in Hgi. exact (Hgi _ Hf).
Qed.

Lemma merge_octs_narrow_sound : forall l1 l2 e,
  Forall (fun oe => wf_diamond oe.(oe_diamond) /\
                    gamma_diamond oe.(oe_diamond) (e oe.(oe_pair).(vp_fst)) (e oe.(oe_pair).(vp_snd))) l1 ->
  Forall (fun oe => wf_diamond oe.(oe_diamond) /\
                    gamma_diamond oe.(oe_diamond) (e oe.(oe_pair).(vp_fst)) (e oe.(oe_pair).(vp_snd))) l2 ->
  exists res, merge_octs_narrow l1 l2 = OVal res /\
    Forall (fun oe => gamma_diamond oe.(oe_diamond) (e oe.(oe_pair).(vp_fst)) (e oe.(oe_pair).(vp_snd))) res.
Proof.
  induction l1 as [| [p1 d1] es1 IH1]; intros l2 e Hf1 Hf2; simpl.
  - destruct l2; (eexists; split; [reflexivity |];
      rewrite Forall_forall in *; intros oe Hin; exact (proj2 (Hf2 oe Hin))).
  - induction l2 as [| [p2 d2] es2 IH2]; simpl.
    + eexists; split; [reflexivity |].
      rewrite Forall_forall in *. intros oe Hin. exact (proj2 (Hf1 oe Hin)).
    + inversion Hf1 as [| ? ? [Hwd1 Hgd1] Hrest1]; subst; simpl in Hwd1, Hgd1.
      inversion Hf2 as [| ? ? [Hwd2 Hgd2] Hrest2]; subst; simpl in Hwd2, Hgd2.
      destruct (pair_compare p1 p2) eqn:Hc.
      * apply pair_compare_eq in Hc. subst p2.
        pose proof (diamond_narrow_sound d1 d2 Hwd1 Hwd2 _ _ Hgd1 Hgd2) as [d [Hn Hgd]].
        destruct (IH1 es2 e Hrest1 Hrest2) as [rest [Hr Hfr]].
        rewrite Hn, Hr. eexists; split; [reflexivity | constructor; [exact Hgd | exact Hfr]].
      * destruct (IH1 (mk_oct_entry p2 d2 :: es2) e Hrest1 Hf2) as [rest [Hr Hfr]].
        rewrite Hr. eexists; split; [reflexivity | constructor; [exact Hgd1 | exact Hfr]].
      * destruct (IH2 Hrest2) as [rest [Hr Hfr]].
        rewrite Hr. eexists; split; [reflexivity | constructor; [exact Hgd2 | exact Hfr]].
Qed.

Lemma merge_itvs_narrow_sound : forall l1 l2 e,
  Forall (fun ie => wf_oct_val ie.(ie_val) /\
                    gamma_oct_val ie.(ie_val) (e ie.(ie_var))) l1 ->
  Forall (fun ie => wf_oct_val ie.(ie_val) /\
                    gamma_oct_val ie.(ie_val) (e ie.(ie_var))) l2 ->
  exists res, merge_itvs_narrow l1 l2 = OVal res /\
    Forall (fun ie => gamma_oct_val ie.(ie_val) (e ie.(ie_var))) res.
Proof.
  induction l1 as [| [v1 ov1] es1 IH1]; intros l2 e Hf1 Hf2; simpl.
  - destruct l2; (eexists; split; [reflexivity |];
      rewrite Forall_forall in *; intros ie Hin; exact (proj2 (Hf2 ie Hin))).
  - induction l2 as [| [v2 ov2] es2 IH2]; simpl.
    + eexists; split; [reflexivity |].
      rewrite Forall_forall in *. intros ie Hin. exact (proj2 (Hf1 ie Hin)).
    + inversion Hf1 as [| ? ? [Hw1 Hg1] Hrest1]; subst; simpl in Hw1, Hg1.
      inversion Hf2 as [| ? ? [Hw2 Hg2] Hrest2]; subst; simpl in Hw2, Hg2.
      destruct (Z.compare_spec v1 v2) as [Heq | Hlt | Hgt].
      * subst v2.
        pose proof (ov_narrow_sound ov1 ov2 Hw1 Hw2 _ Hg1 Hg2) as [ov [Hn Hgov]].
        destruct (IH1 es2 e Hrest1 Hrest2) as [rest [Hr Hfr]].
        rewrite Hn, Hr. eexists; split; [reflexivity | constructor; [exact Hgov | exact Hfr]].
      * destruct (IH1 (mk_itv_entry v2 ov2 :: es2) e Hrest1 Hf2) as [rest [Hr Hfr]].
        rewrite Hr. eexists; split; [reflexivity | constructor; [exact Hg1 | exact Hfr]].
      * destruct (IH2 Hrest2) as [rest [Hr Hfr]].
        rewrite Hr. eexists; split; [reflexivity | constructor; [exact Hg2 | exact Hfr]].
Qed.

Theorem oct_narrow_sound : forall st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  forall e, gamma_oct st1 e -> gamma_oct st2 e ->
    exists st, oct_narrow st1 st2 = OVal st /\ gamma_oct st e.
Proof.
  intros st1 st2 Hwf1 Hwf2 e Hg1 Hg2.
  pose proof Hwf1 as [_ [Hof1 [_ [Hif1 _]]]].
  pose proof Hwf2 as [_ [Hof2 [_ [Hif2 _]]]].
  apply (gamma_oct_iff_Forall st1 e Hwf1) in Hg1 as [Hgo1 Hgi1].
  apply (gamma_oct_iff_Forall st2 e Hwf2) in Hg2 as [Hgo2 Hgi2].
  assert (Hfo1 : Forall (fun oe => wf_diamond oe.(oe_diamond) /\
                           gamma_diamond oe.(oe_diamond) (e oe.(oe_pair).(vp_fst)) (e oe.(oe_pair).(vp_snd))) st1.(os_octs)).
  { rewrite Forall_forall in *. intros oe Hin.
    destruct (Hof1 oe Hin) as [_ [Hwd _]]. split; [exact Hwd | exact (Hgo1 oe Hin)]. }
  assert (Hfo2 : Forall (fun oe => wf_diamond oe.(oe_diamond) /\
                           gamma_diamond oe.(oe_diamond) (e oe.(oe_pair).(vp_fst)) (e oe.(oe_pair).(vp_snd))) st2.(os_octs)).
  { rewrite Forall_forall in *. intros oe Hin.
    destruct (Hof2 oe Hin) as [_ [Hwd _]]. split; [exact Hwd | exact (Hgo2 oe Hin)]. }
  assert (Hfi1 : Forall (fun ie => wf_oct_val ie.(ie_val) /\
                           gamma_oct_val ie.(ie_val) (e ie.(ie_var))) st1.(os_itvs)).
  { rewrite Forall_forall in *. intros ie Hin. split; [exact (Hif1 ie Hin) | exact (Hgi1 ie Hin)]. }
  assert (Hfi2 : Forall (fun ie => wf_oct_val ie.(ie_val) /\
                           gamma_oct_val ie.(ie_val) (e ie.(ie_var))) st2.(os_itvs)).
  { rewrite Forall_forall in *. intros ie Hin. split; [exact (Hif2 ie Hin) | exact (Hgi2 ie Hin)]. }
  destruct (merge_octs_narrow_sound _ _ e Hfo1 Hfo2) as [octs [Hmo Hgo]].
  destruct (merge_itvs_narrow_sound _ _ e Hfi1 Hfi2) as [itvs [Hmi Hgi]].
  unfold oct_narrow. rewrite Hmo, Hmi.
  eexists; split; [reflexivity |].
  split.
  - intros p d Hf. apply oct_find_aux_In in Hf. rewrite Forall_forall in Hgo. exact (Hgo _ Hf).
  - intros v ov Hf. apply itv_find_aux_In in Hf. rewrite Forall_forall in Hgi. exact (Hgi _ Hf).
Qed.

(** ========================================================================= *)
(** Invalidation WF and soundness: [oct_forget_var], [oct_kill_zone],         *)
(** [oct_kill_zones]                                                          *)
(** ========================================================================= *)

Theorem oct_forget_var_wf : forall x st,
  wf_oct st -> wf_oct (oct_forget_var x st).
Proof.
  intros x st [Hos [Hof [His [Hif [Hrs [Hrf [Hds Hdf]]]]]]].
  unfold oct_forget_var.
  set (octs' := filter (fun e => negb (Z.eqb e.(oe_pair).(vp_fst) x) &&
                                 negb (Z.eqb e.(oe_pair).(vp_snd) x)) st.(os_octs)).
  destruct (rels_from_octs_wf octs') as [Hrs' Hrf'].
  unfold wf_oct; simpl. repeat split; try assumption.
  - apply oct_filter_sorted; exact Hos.
  - rewrite Forall_forall in *. intros e Hin.
    pose proof (rels_from_octs_mem octs' e Hin) as [Hm1 Hm2].
    apply filter_In in Hin. destruct Hin as [Hin _].
    destruct (Hof e Hin) as [Hp [Hd _]]. split; [exact Hp | split; [exact Hd | split; assumption]].
  - apply itv_remove_sorted; exact His.
  - rewrite Forall_forall in *. intros e Hin. apply Hif. eapply itv_remove_In; exact Hin.
  - apply dep_remove_sorted; exact Hds.
  - apply dep_remove_zones_sorted; exact Hdf.
Qed.

Theorem oct_forget_var_sound : forall x st e c,
  wf_oct st ->
  gamma_oct st e ->
  gamma_oct (oct_forget_var x st) (fun v => if Z.eqb v x then c else e v).
Proof.
  intros x st e c [Hos [_ [His _]]] [Ho Hi].
  unfold oct_forget_var, gamma_oct, oct_find, itv_find in *; simpl.
  split.
  - intros p d Hf. apply oct_find_aux_In in Hf. apply filter_In in Hf.
    destruct Hf as [Hin Hpred].
    rewrite andb_true_iff, !negb_true_iff in Hpred.
    destruct Hpred as [H1 H2]. simpl in H1, H2.
    rewrite H1, H2.
    apply Ho. apply oct_find_aux_complete; assumption.
  - intros v ov Hf. rewrite itv_find_remove in Hf by exact His.
    destruct (Z.eqb v x); [discriminate | apply Hi; exact Hf].
Qed.

Theorem oct_kill_zone_wf : forall z st,
  wf_oct st -> wf_oct (oct_kill_zone z st).
Proof.
  intros z st [Hos [Hof [His [Hif [Hrs [Hrf [Hds Hdf]]]]]]].
  unfold oct_kill_zone.
  set (killed := fun v => z_mem z (dep_find v st)).
  set (octs' := filter (fun e => negb (killed e.(oe_pair).(vp_fst)) &&
                                 negb (killed e.(oe_pair).(vp_snd))) st.(os_octs)).
  destruct (rels_from_octs_wf octs') as [Hrs' Hrf'].
  unfold wf_oct; simpl. repeat split; try assumption.
  - apply oct_filter_sorted; exact Hos.
  - rewrite Forall_forall in *. intros e Hin.
    pose proof (rels_from_octs_mem octs' e Hin) as [Hm1 Hm2].
    apply filter_In in Hin. destruct Hin as [Hin _].
    destruct (Hof e Hin) as [Hp [Hd _]]. split; [exact Hp | split; [exact Hd | split; assumption]].
  - apply itv_filter_sorted; exact His.
  - rewrite Forall_forall in *. intros e Hin. apply filter_In in Hin. destruct Hin as [Hin _]. apply Hif; exact Hin.
  - apply dep_filter_sorted; exact Hds.
  - rewrite Forall_forall in *. intros e Hin. apply filter_In in Hin. destruct Hin as [Hin _]. apply Hdf; exact Hin.
Qed.

Theorem oct_kill_zone_sound : forall z st e e',
  wf_oct st ->
  gamma_oct st e ->
  (forall v, z_mem z (dep_find v st) = false -> e' v = e v) ->
  gamma_oct (oct_kill_zone z st) e'.
Proof.
  intros z st e e' [Hos [_ [His _]]] [Ho Hi] Hagree.
  unfold oct_kill_zone, gamma_oct, oct_find, itv_find in *; simpl.
  split.
  - intros p d Hf. apply oct_find_aux_In in Hf. apply filter_In in Hf.
    destruct Hf as [Hin Hpred].
    rewrite andb_true_iff, !negb_true_iff in Hpred.
    destruct Hpred as [H1 H2]. simpl in H1, H2.
    rewrite (Hagree _ H1), (Hagree _ H2).
    apply Ho. apply oct_find_aux_complete; assumption.
  - intros v ov Hf. apply itv_find_aux_In in Hf. apply filter_In in Hf.
    destruct Hf as [Hin Hpred]. rewrite negb_true_iff in Hpred. simpl in Hpred.
    rewrite (Hagree _ Hpred).
    apply Hi. apply itv_find_aux_complete; assumption.
Qed.

Theorem oct_kill_zones_wf : forall zs st,
  wf_oct st -> wf_oct (oct_kill_zones zs st).
Proof.
  induction zs as [| z zs' IH]; intros st Hwf; simpl; [exact Hwf |].
  apply IH. apply oct_kill_zone_wf; exact Hwf.
Qed.

Theorem oct_kill_zones_sound : forall zs st e e',
  wf_oct st ->
  gamma_oct st e ->
  (forall v, (forall z, In z zs -> z_mem z (dep_find v st) = false) -> e' v = e v) ->
  gamma_oct (oct_kill_zones zs st) e'.
Proof.
  induction zs as [| z zs' IH]; intros st e e' Hwf Hg Hagree; simpl.
  - assert (Heq : forall v, e' v = e v) by (intros v; apply Hagree; intros ? []).
    destruct Hg as [Ho Hi]. split.
    + intros p d Hf. rewrite !Heq. apply Ho; exact Hf.
    + intros v ov Hf. rewrite Heq. apply Hi; exact Hf.
  - set (e_mid := fun v => if z_mem z (dep_find v st) then e' v else e v).
    assert (Hg1 : gamma_oct (oct_kill_zone z st) e_mid).
    { apply (oct_kill_zone_sound z st e e_mid Hwf Hg).
      intros v Hz. unfold e_mid. rewrite Hz. reflexivity. }
    apply (IH (oct_kill_zone z st) e_mid e' (oct_kill_zone_wf z st Hwf) Hg1).
    intros v Hall. unfold e_mid.
    destruct (z_mem z (dep_find v st)) eqn:Hz; [reflexivity |].
    apply Hagree. intros z0 [<- | Hin]; [exact Hz |].
    specialize (Hall z0 Hin).
    (* Show dep_find v (oct_kill_zone z st) = dep_find v st when z_mem z (dep_find v st) = false *)
    assert (Hdep : dep_find v (oct_kill_zone z st) = dep_find v st).
    { unfold oct_kill_zone, dep_find in *; simpl.
      destruct Hwf as [_ [_ [_ [_ [_ [_ [Hds _]]]]]]].
      set (P := fun e0 : dep_entry => negb (z_mem z (dep_find_aux e0.(de_var) st.(os_deps)))).
      assert (HP : forall e0, In e0 st.(os_deps) -> e0.(de_var) = v -> P e0 = true).
      { intros e0 _ Heq. unfold P. rewrite Heq, Hz. reflexivity. }
      assert (Hfilt : forall l (Q : dep_entry -> bool),
        dep_entries_sorted l ->
        (forall e0, In e0 l -> e0.(de_var) = v -> Q e0 = true) ->
        dep_find_aux v (filter Q l) = dep_find_aux v l).
      { intros l Q. induction l as [| e0 es IHl]; intros Hdsl HQ; simpl; [reflexivity |].
        assert (Htail : dep_entries_sorted es) by (eapply dep_entries_sorted_tail; exact Hdsl).
        destruct (Z.compare_spec v e0.(de_var)) as [Heq | Hlt | Hgt].
        - rewrite (HQ e0 (or_introl eq_refl) (eq_sym Heq)). simpl. rewrite Heq, Z.compare_refl. reflexivity.
        - destruct (Q e0); simpl.
          + destruct (Z.compare_spec v e0.(de_var)); [lia | reflexivity | lia].
          + assert (Hlt_all : forall l', (forall a, In a l' -> v < a.(de_var)) -> dep_find_aux v l' = []).
            { intros l'. induction l' as [| a l'' IHa]; intros Hla; simpl; [reflexivity |].
              pose proof (Hla a (or_introl eq_refl)).
              destruct (Z.compare_spec v a.(de_var)); [lia | reflexivity | lia]. }
            apply Hlt_all. intros a Ha. apply filter_In in Ha. destruct Ha as [Ha _].
            pose proof (dep_entries_sorted_lt_all e0 es Hdsl a Ha). lia.
        - destruct (Q e0); simpl.
          + destruct (Z.compare_spec v e0.(de_var)); [lia | lia |].
            apply IHl; [exact Htail | intros e1 Hin1; apply HQ; right; exact Hin1].
          + apply IHl; [exact Htail | intros e1 Hin1; apply HQ; right; exact Hin1]. }
      exact (Hfilt st.(os_deps) P Hds HP). }
    rewrite <- Hdep. exact Hall.
Qed.

(** ========================================================================= *)
(** Purely discrete integer state concretization (ZERO axioms)                *)
(** ========================================================================= *)

Definition gamma_oct_int (st : oct_state) (e : var_id -> Z) : Prop :=
  (forall p d, oct_find p st = Some d ->
    gamma_diamond_int d (e p.(vp_fst)) (e p.(vp_snd))) /\
  (forall v ov, itv_find v st = Some ov ->
    match ov with
    | OVInt t => IvalSpec.gamma t (e v)
    | OVFloat _ => Logic.False
    end).

Lemma gamma_oct_int_iff : forall st (e : var_id -> Z),
  gamma_oct st (fun v => CVInt (e v)) <-> gamma_oct_int st e.
Proof.
  intros st e. unfold gamma_oct, gamma_oct_int.
  split; intros [Ho Hi]; split.
  - intros p d Hf. apply gamma_diamond_int_iff. exact (Ho p d Hf).
  - intros v [t | f] Hf; exact (Hi v _ Hf).
  - intros p d Hf. apply gamma_diamond_int_iff. exact (Ho p d Hf).
  - intros v [t | f] Hf; exact (Hi v _ Hf).
Qed.

Theorem oct_top_sound_discrete : forall e, gamma_oct_int oct_top e.
Proof. intros e. split; intros ? ? H; discriminate. Qed.

Theorem oct_is_included_sound_discrete : forall st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  oct_is_included st1 st2 = true ->
  forall e, gamma_oct_int st1 e -> gamma_oct_int st2 e.
Proof.
  intros st1 st2 Hwf1 Hwf2 [Ho1i Hi1i] [Ho2i Hi2i] Hinc e [Ho1 Hi1].
  unfold oct_is_included in Hinc. rewrite andb_true_iff in Hinc.
  destruct Hinc as [Hinc_o Hinc_i].
  destruct Hwf1 as [_ [Hof1 [_ [Hif1 _]]]].
  destruct Hwf2 as [_ [Hof2 [_ [Hif2 _]]]].
  rewrite Forall_forall in Hof1, Hif1, Hof2, Hif2, Ho1i, Hi1i, Ho2i, Hi2i.
  split.
  - intros p d2 Hf2. apply oct_find_aux_In in Hf2 as Hin2.
    destruct (oct_octs_included_spec st1 _ Hinc_o _ Hin2) as [d1 [Hf1 Hdi]].
    apply oct_find_aux_In in Hf1 as Hin1.
    destruct (Hof1 _ Hin1) as [_ [Hwd1 _]]. destruct (Hof2 _ Hin2) as [_ [Hwd2 _]].
    specialize (Ho1i _ Hin1). specialize (Ho2i _ Hin2). simpl in *.
    destruct d1 as [[a1 | ?] [s1 | ?]]; destruct d2 as [[a2 | ?] [s2 | ?]];
      destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
      unfold diamond_kind in *; simpl in *; try discriminate.
    exact (diamond_is_included_sound_discrete a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 Hdi _ _ (Ho1 p _ Hf1)).
  - intros v ov2 Hf2. apply itv_find_aux_In in Hf2 as Hin2.
    destruct (oct_itvs_included_spec st1 _ Hinc_i _ Hin2) as [ov1 [Hf1 Hovi]].
    apply itv_find_aux_In in Hf1 as Hin1.
    specialize (Hif1 _ Hin1). specialize (Hif2 _ Hin2).
    specialize (Hi1i _ Hin1). specialize (Hi2i _ Hin2). simpl in *.
    destruct ov1 as [t1 | ?]; destruct ov2 as [t2 | ?]; simpl in *; try discriminate.
    exact (ov_is_included_sound_int t1 t2 Hif1 Hif2 Hovi _ (Hi1 v _ Hf1)).
Qed.

Theorem oct_forget_var_sound_discrete : forall x st e z,
  wf_oct st ->
  gamma_oct_int st e ->
  gamma_oct_int (oct_forget_var x st) (fun v => if Z.eqb v x then z else e v).
Proof.
  intros x st e z [Hos [_ [His _]]] [Ho Hi].
  unfold oct_forget_var, gamma_oct_int, oct_find, itv_find in *; simpl.
  split.
  - intros p d Hf. apply oct_find_aux_In in Hf. apply filter_In in Hf.
    destruct Hf as [Hin Hpred].
    rewrite andb_true_iff, !negb_true_iff in Hpred.
    destruct Hpred as [H1 H2]. simpl in H1, H2.
    rewrite H1, H2. apply Ho. apply oct_find_aux_complete; assumption.
  - intros v ov Hf. rewrite itv_find_remove in Hf by exact His.
    destruct (Z.eqb v x); [discriminate | apply Hi; exact Hf].
Qed.

Theorem oct_kill_zone_sound_discrete : forall z st e e',
  wf_oct st ->
  gamma_oct_int st e ->
  (forall v, z_mem z (dep_find v st) = false -> e' v = e v) ->
  gamma_oct_int (oct_kill_zone z st) e'.
Proof.
  intros z st e e' [Hos [_ [His _]]] [Ho Hi] Hagree.
  unfold oct_kill_zone, gamma_oct_int, oct_find, itv_find in *; simpl.
  split.
  - intros p d Hf. apply oct_find_aux_In in Hf. apply filter_In in Hf.
    destruct Hf as [Hin Hpred].
    rewrite andb_true_iff, !negb_true_iff in Hpred.
    destruct Hpred as [H1 H2]. simpl in H1, H2.
    rewrite (Hagree _ H1), (Hagree _ H2). apply Ho. apply oct_find_aux_complete; assumption.
  - intros v ov Hf. apply itv_find_aux_In in Hf. apply filter_In in Hf.
    destruct Hf as [Hin Hpred]. rewrite negb_true_iff in Hpred. simpl in Hpred.
    rewrite (Hagree _ Hpred). apply Hi. apply itv_find_aux_complete; assumption.
Qed.

