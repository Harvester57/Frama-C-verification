(** * PartitionStore: partitioned Store and Flow operations and soundness proofs.

    Implements the bucket-map lattice over [part_key] and [EngineTypes.abs_state]:
    - sorted key-indexed bucket lists with no [ASBottom] entries;
    - [pstore] and [pflow] operations ([empty], [singleton], [top], [add],
      [join], [widen], [narrow], [is_included], [collapse], [enforce_slevel],
      [ration], [split_branch], [split_values], [merge_split], [merge_all],
      [enter_loop], [incr_loop], [merge_after_loop], [tag_return]);
    - [pout] partitioned statement outcomes;
    - bucket-union concretization soundness and well-formedness theorems for
      every operation, plus boolean well-formedness checkers and sanitizers. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.cfrontend Require Import ClightBigstep.
From ModelVerified Require Import ModelTypes.
From EngineVerified Require Import EngineTypes TransferStmt.
From PartitioningVerified Require Import PartitionTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Sorted bucket-map primitives over [part_key]                   *)
(** ========================================================================= *)

Fixpoint pm_find {A : Type} (k : part_key) (m : list (part_key * A)) : option A :=
  match m with
  | [] => None
  | (k', v) :: r =>
      match part_key_compare k k' with
      | Eq => Some v
      | Lt => None
      | Gt => pm_find k r
      end
  end.

Lemma sorted_pkeys_tail : forall A kv (r : list (part_key * A)),
  sorted_pkeys (kv :: r) -> sorted_pkeys r.
Proof.
  intros A [k v] [| [k' v'] r'] H; [exact I | exact (proj2 H)].
Qed.

Lemma sorted_pkeys_lt_all : forall A k v (r : list (part_key * A)),
  sorted_pkeys ((k, v) :: r) ->
  forall k' v', In (k', v') r -> part_key_compare k k' = Lt.
Proof.
  intros A k v r. revert k v.
  induction r as [| [k1 v1] r1 IH]; intros k v Hs k' v' Hin; [contradiction |].
  destruct Hs as [Hlt Hs1]. simpl in Hin. destruct Hin as [Heq | Hin].
  - inversion Heq; subst. exact Hlt.
  - eapply part_key_compare_trans; [exact Hlt |].
    eapply IH; eassumption.
Qed.

Lemma pm_find_In : forall A k (v : A) m,
  sorted_pkeys m -> (pm_find k m = Some v <-> In (k, v) m).
Proof.
  intros A k v m. induction m as [| [k' v'] r IH]; intro Hs; simpl.
  - split; intro H; [discriminate | contradiction].
  - destruct (part_key_compare k k') eqn:Ec.
    + apply part_key_compare_eq in Ec. subst k'. split; intro H.
      * inversion H; subst. left. reflexivity.
      * destruct H as [Heq | Hin].
        -- inversion Heq; subst. reflexivity.
        -- exfalso. pose proof (sorted_pkeys_lt_all _ _ _ _ Hs _ _ Hin) as Hlt.
           rewrite part_key_compare_refl in Hlt. discriminate.
    + split; intro H; [discriminate |].
      destruct H as [Heq | Hin].
      * inversion Heq; subst. rewrite part_key_compare_refl in Ec. discriminate.
      * exfalso. pose proof (sorted_pkeys_lt_all _ _ _ _ Hs _ _ Hin) as Hlt.
        pose proof (part_key_compare_trans _ _ _ Ec Hlt) as Hc.
        rewrite part_key_compare_refl in Hc. discriminate.
    + rewrite (IH (sorted_pkeys_tail _ _ _ Hs)). split; intro H.
      * right. exact H.
      * destruct H as [Heq | Hin]; [| exact Hin].
        inversion Heq; subst. rewrite part_key_compare_refl in Ec. discriminate.
Qed.

Lemma st_join_nonbottom_l : forall ax a b,
  a <> ASBottom -> st_join ax a b <> ASBottom.
Proof.
  intros ax [| t1 m1 a1] [| t2 m2 a2] Ha; simpl; try congruence; discriminate.
Qed.

Lemma st_join_nonbottom_r : forall ax a b,
  b <> ASBottom -> st_join ax a b <> ASBottom.
Proof.
  intros ax [| t1 m1 a1] [| t2 m2 a2] Hb; simpl; try congruence; discriminate.
Qed.

Lemma st_widen_nonbottom_l : forall ax hints a b,
  a <> ASBottom -> st_widen ax hints a b <> ASBottom.
Proof.
  intros ax hints [| t1 m1 a1] [| t2 m2 a2] Ha; simpl; try congruence; discriminate.
Qed.

Lemma st_widen_nonbottom_r : forall ax hints a b,
  b <> ASBottom -> st_widen ax hints a b <> ASBottom.
Proof.
  intros ax hints [| t1 m1 a1] [| t2 m2 a2] Hb; simpl; try congruence; discriminate.
Qed.

Definition is_bottom_b (st : abs_state) : bool :=
  match st with
  | ASBottom => true
  | ASState _ _ _ => false
  end.

Lemma is_bottom_b_false : forall st, is_bottom_b st = false <-> st <> ASBottom.
Proof. intros [| t m a]; simpl; split; congruence. Qed.

(** Insert [(k, st)] into a sorted bucket list, joining on key collision and
    dropping [ASBottom]. *)
Fixpoint pm_add_join_aux (ax : actx) (k : part_key) (st : abs_state)
  (m : bucket_list) : bucket_list :=
  match m with
  | [] => [(k, st)]
  | (k', st') :: r =>
      match part_key_compare k k' with
      | Lt => (k, st) :: (k', st') :: r
      | Eq => (k', st_join ax st' st) :: r
      | Gt => (k', st') :: pm_add_join_aux ax k st r
      end
  end.

Definition pm_add_join (ax : actx) (k : part_key) (st : abs_state)
  (m : bucket_list) : bucket_list :=
  match st with
  | ASBottom => m
  | ASState _ _ _ => pm_add_join_aux ax k st m
  end.

Lemma pm_add_join_sorted : forall ax k st m,
  sorted_pkeys m -> sorted_pkeys (pm_add_join ax k st m).
Proof.
  intros ax k [| tm mem al] m Hs; [exact Hs |].
  unfold pm_add_join.
  induction m as [| [k' st'] r IH]; simpl; [exact I |].
  destruct (part_key_compare k k') eqn:Ec.
  - destruct r as [| [k'' st''] r']; [exact I | exact Hs].
  - split; [exact Ec | exact Hs].
  - assert (Hgt : part_key_compare k' k = Lt).
    { rewrite <- part_key_compare_antisym, Ec. reflexivity. }
    destruct r as [| [k'' st''] r'] eqn:Er.
    + simpl. split; [exact Hgt | exact I].
    + destruct Hs as [Hlt Hs'].
      specialize (IH Hs').
      cbn [pm_add_join_aux] in *.
      destruct (part_key_compare k k'') eqn:Ec2.
      * split; [exact Hlt | exact IH].
      * split; [exact Hgt | exact IH].
      * split; [exact Hlt | exact IH].
Qed.

Lemma pm_add_join_wf : forall ax k st m,
  wf_state ax st -> wf_buckets ax m -> wf_buckets ax (pm_add_join ax k st m).
Proof.
  intros ax k st m Wst [Hs Hf]. split; [apply pm_add_join_sorted; exact Hs |].
  destruct st as [| tm mem al]; [exact Hf |].
  induction m as [| [k' st'] r IH]; simpl.
  - constructor; [split; [discriminate | exact Wst] | constructor].
  - inversion Hf as [| ? ? [Hnb' Wst'] Hfr]; subst.
    destruct (part_key_compare k k') eqn:Ec.
    + constructor; [| exact Hfr]. split.
      * apply st_join_nonbottom_l. exact Hnb'.
      * apply st_join_wf; assumption.
    + constructor; [split; [discriminate | exact Wst] | exact Hf].
    + constructor; [split; assumption | apply IH; [exact (sorted_pkeys_tail _ _ _ Hs) | exact Hfr]].
Qed.

Lemma pm_add_join_sound_new : forall ax k st m c,
  wf_state ax st -> wf_buckets ax m ->
  gamma_state ax st c -> gamma_buckets ax (pm_add_join ax k st m) c.
Proof.
  intros ax k [| tm mem al] m c Wst [_ Hf] G; [contradiction |].
  induction m as [| [k' st'] r IH]; simpl.
  - exists k, (ASState tm mem al). split; [left; reflexivity | exact G].
  - inversion Hf as [| ? ? [_ Wst'] Hfr]; subst.
    destruct (part_key_compare k k') eqn:Ec.
    + exists k', (st_join ax st' (ASState tm mem al)). split; [left; reflexivity |].
      apply st_join_sound_r; assumption.
    + exists k, (ASState tm mem al). split; [left; reflexivity | exact G].
    + destruct (IH Hfr) as (k0 & st0 & Hin & G0).
      exists k0, st0. split; [right; exact Hin | exact G0].
Qed.

Lemma pm_add_join_sound_old : forall ax k st m c,
  wf_state ax st -> wf_buckets ax m ->
  gamma_buckets ax m c -> gamma_buckets ax (pm_add_join ax k st m) c.
Proof.
  intros ax k [| tm mem al] m c Wst [_ Hf] G; [exact G |].
  induction m as [| [k' st'] r IH]; simpl in *.
  - destruct G as (k0 & st0 & Hin & _). contradiction.
  - inversion Hf as [| ? ? [_ Wst'] Hfr]; subst.
    destruct G as (k0 & st0 & [Heq | Hin] & G0).
    + inversion Heq; subst.
      destruct (part_key_compare k k0) eqn:Ec.
      * exists k0, (st_join ax st0 (ASState tm mem al)). split; [left; reflexivity |].
        apply st_join_sound_l; assumption.
      * exists k0, st0. split; [right; left; reflexivity | exact G0].
      * exists k0, st0. split; [left; reflexivity | exact G0].
    + destruct (part_key_compare k k') eqn:Ec.
      * exists k0, st0. split; [right; exact Hin | exact G0].
      * exists k0, st0. split; [right; right; exact Hin | exact G0].
      * destruct (IH Hfr (ex_intro _ k0 (ex_intro _ st0 (conj Hin G0)))) as (k1 & st1 & Hin1 & G1).
        exists k1, st1. split; [right; exact Hin1 | exact G1].
Qed.

(** Fold-based join over bucket lists (preserves sortedness and non-bottomness). *)
Fixpoint pm_join (ax : actx) (m1 m2 : bucket_list) : bucket_list :=
  match m1 with
  | [] => m2
  | (k, st) :: r => pm_add_join ax k st (pm_join ax r m2)
  end.

Lemma pm_join_wf : forall ax m1 m2,
  wf_buckets ax m1 -> wf_buckets ax m2 -> wf_buckets ax (pm_join ax m1 m2).
Proof.
  intros ax m1 m2 [Hs1 Hf1] W2.
  induction m1 as [| [k st] r IH]; simpl; [exact W2 |].
  inversion Hf1 as [| ? ? [_ Wst] Hfr]; subst.
  apply pm_add_join_wf; [exact Wst |].
  apply IH; [exact (sorted_pkeys_tail _ _ _ Hs1) | exact Hfr].
Qed.

Lemma pm_join_sound_l : forall ax m1 m2 c,
  wf_buckets ax m1 -> wf_buckets ax m2 ->
  gamma_buckets ax m1 c -> gamma_buckets ax (pm_join ax m1 m2) c.
Proof.
  intros ax m1 m2 c [Hs1 Hf1] W2 G.
  induction m1 as [| [k st] r IH]; cbn [pm_join].
  - destruct G as (? & ? & Hin & _). contradiction.
  - inversion Hf1 as [| ? ? [_ Wst] Hfr]; subst.
    assert (Wrec : wf_buckets ax (pm_join ax r m2)).
    { apply pm_join_wf; [split; [exact (sorted_pkeys_tail _ _ _ Hs1) | exact Hfr] | exact W2]. }
    destruct G as (k0 & st0 & [Heq | Hin] & G0).
    + inversion Heq; subst.
      apply pm_add_join_sound_new; assumption.
    + apply pm_add_join_sound_old; [exact Wst | exact Wrec |].
      apply IH; [exact (sorted_pkeys_tail _ _ _ Hs1) | exact Hfr |].
      exists k0, st0. split; assumption.
Qed.

Lemma pm_join_sound_r : forall ax m1 m2 c,
  wf_buckets ax m1 -> wf_buckets ax m2 ->
  gamma_buckets ax m2 c -> gamma_buckets ax (pm_join ax m1 m2) c.
Proof.
  intros ax m1 m2 c [Hs1 Hf1] W2 G.
  induction m1 as [| [k st] r IH]; cbn [pm_join]; [exact G |].
  inversion Hf1 as [| ? ? [_ Wst] Hfr]; subst.
  assert (Wrec : wf_buckets ax (pm_join ax r m2)).
  { apply pm_join_wf; [split; [exact (sorted_pkeys_tail _ _ _ Hs1) | exact Hfr] | exact W2]. }
  apply pm_add_join_sound_old; [exact Wst | exact Wrec |].
  apply IH; [exact (sorted_pkeys_tail _ _ _ Hs1) | exact Hfr].
Qed.

(** Insert [(k, st)] into a sorted bucket list, widening on key collision. *)
Fixpoint pm_add_widen_aux (ax : actx) (hints : list Z) (k : part_key)
  (st : abs_state) (m : bucket_list) : bucket_list :=
  match m with
  | [] => [(k, st)]
  | (k', st') :: r =>
      match part_key_compare k k' with
      | Lt => (k, st) :: (k', st') :: r
      | Eq => (k', st_widen ax hints st' st) :: r
      | Gt => (k', st') :: pm_add_widen_aux ax hints k st r
      end
  end.

Definition pm_add_widen (ax : actx) (hints : list Z) (k : part_key)
  (st : abs_state) (m : bucket_list) : bucket_list :=
  match st with
  | ASBottom => m
  | ASState _ _ _ => pm_add_widen_aux ax hints k st m
  end.

Lemma pm_add_widen_sorted : forall ax hints k st m,
  sorted_pkeys m -> sorted_pkeys (pm_add_widen ax hints k st m).
Proof.
  intros ax hints k [| tm mem al] m Hs; [exact Hs |].
  unfold pm_add_widen.
  induction m as [| [k' st'] r IH]; simpl; [exact I |].
  destruct (part_key_compare k k') eqn:Ec.
  - destruct r as [| [k'' st''] r']; [exact I | exact Hs].
  - split; [exact Ec | exact Hs].
  - assert (Hgt : part_key_compare k' k = Lt).
    { rewrite <- part_key_compare_antisym, Ec. reflexivity. }
    destruct r as [| [k'' st''] r'] eqn:Er.
    + simpl. split; [exact Hgt | exact I].
    + destruct Hs as [Hlt Hs'].
      specialize (IH Hs').
      cbn [pm_add_widen_aux] in *.
      destruct (part_key_compare k k'') eqn:Ec2.
      * split; [exact Hlt | exact IH].
      * split; [exact Hgt | exact IH].
      * split; [exact Hlt | exact IH].
Qed.

Lemma pm_add_widen_wf : forall ax hints k st m,
  wf_state ax st -> wf_buckets ax m ->
  wf_buckets ax (pm_add_widen ax hints k st m).
Proof.
  intros ax hints k st m Wst [Hs Hf].
  split; [apply pm_add_widen_sorted; exact Hs |].
  destruct st as [| tm mem al]; [exact Hf |].
  induction m as [| [k' st'] r IH]; simpl.
  - constructor; [split; [discriminate | exact Wst] | constructor].
  - inversion Hf as [| ? ? [Hnb' Wst'] Hfr]; subst.
    destruct (part_key_compare k k') eqn:Ec.
    + constructor; [| exact Hfr]. split.
      * apply st_widen_nonbottom_l. exact Hnb'.
      * apply st_widen_wf; assumption.
    + constructor; [split; [discriminate | exact Wst] | exact Hf].
    + constructor; [split; assumption | apply IH; [exact (sorted_pkeys_tail _ _ _ Hs) | exact Hfr]].
Qed.

Lemma pm_add_widen_sound_new : forall ax hints k st m c,
  wf_state ax st -> wf_buckets ax m ->
  gamma_state ax st c -> gamma_buckets ax (pm_add_widen ax hints k st m) c.
Proof.
  intros ax hints k [| tm mem al] m c Wst [_ Hf] G; [contradiction |].
  induction m as [| [k' st'] r IH]; simpl.
  - exists k, (ASState tm mem al). split; [left; reflexivity | exact G].
  - inversion Hf as [| ? ? [_ Wst'] Hfr]; subst.
    destruct (part_key_compare k k') eqn:Ec.
    + exists k', (st_widen ax hints st' (ASState tm mem al)).
      split; [left; reflexivity |]. apply st_widen_sound_r; assumption.
    + exists k, (ASState tm mem al). split; [left; reflexivity | exact G].
    + destruct (IH Hfr) as (k0 & st0 & Hin & G0).
      exists k0, st0. split; [right; exact Hin | exact G0].
Qed.

Lemma pm_add_widen_sound_old : forall ax hints k st m c,
  wf_state ax st -> wf_buckets ax m ->
  gamma_buckets ax m c -> gamma_buckets ax (pm_add_widen ax hints k st m) c.
Proof.
  intros ax hints k [| tm mem al] m c Wst [_ Hf] G; [exact G |].
  induction m as [| [k' st'] r IH]; simpl in *.
  - destruct G as (? & ? & Hin & _). contradiction.
  - inversion Hf as [| ? ? [_ Wst'] Hfr]; subst.
    destruct G as (k0 & st0 & [Heq | Hin] & G0).
    + inversion Heq; subst.
      destruct (part_key_compare k k0) eqn:Ec.
      * exists k0, (st_widen ax hints st0 (ASState tm mem al)).
        split; [left; reflexivity |]. apply st_widen_sound_l; assumption.
      * exists k0, st0. split; [right; left; reflexivity | exact G0].
      * exists k0, st0. split; [left; reflexivity | exact G0].
    + destruct (part_key_compare k k') eqn:Ec.
      * exists k0, st0. split; [right; exact Hin | exact G0].
      * exists k0, st0. split; [right; right; exact Hin | exact G0].
      * destruct (IH Hfr (ex_intro _ k0 (ex_intro _ st0 (conj Hin G0)))) as (k1 & st1 & Hin1 & G1).
        exists k1, st1. split; [right; exact Hin1 | exact G1].
Qed.

(** Bucket-wise widening: widens every key of [m2] into [m1]. *)
Fixpoint pm_widen (ax : actx) (hints : list Z) (m1 m2 : bucket_list) : bucket_list :=
  match m2 with
  | [] => m1
  | (k, st) :: r => pm_add_widen ax hints k st (pm_widen ax hints m1 r)
  end.

Lemma pm_widen_wf : forall ax hints m1 m2,
  wf_buckets ax m1 -> wf_buckets ax m2 -> wf_buckets ax (pm_widen ax hints m1 m2).
Proof.
  intros ax hints m1 m2 W1 [Hs2 Hf2].
  induction m2 as [| [k st] r IH]; simpl; [exact W1 |].
  inversion Hf2 as [| ? ? [_ Wst] Hfr]; subst.
  apply pm_add_widen_wf; [exact Wst |].
  apply IH; [exact (sorted_pkeys_tail _ _ _ Hs2) | exact Hfr].
Qed.

Lemma pm_widen_sound_l : forall ax hints m1 m2 c,
  wf_buckets ax m1 -> wf_buckets ax m2 ->
  gamma_buckets ax m1 c -> gamma_buckets ax (pm_widen ax hints m1 m2) c.
Proof.
  intros ax hints m1 m2 c W1 [Hs2 Hf2] G.
  induction m2 as [| [k st] r IH]; cbn [pm_widen]; [exact G |].
  inversion Hf2 as [| ? ? [_ Wst] Hfr]; subst.
  assert (Wrec : wf_buckets ax (pm_widen ax hints m1 r)).
  { apply pm_widen_wf; [exact W1 | split; [exact (sorted_pkeys_tail _ _ _ Hs2) | exact Hfr]]. }
  apply pm_add_widen_sound_old; [exact Wst | exact Wrec |].
  apply IH; [exact (sorted_pkeys_tail _ _ _ Hs2) | exact Hfr].
Qed.

Lemma pm_widen_sound_r : forall ax hints m1 m2 c,
  wf_buckets ax m1 -> wf_buckets ax m2 ->
  gamma_buckets ax m2 c -> gamma_buckets ax (pm_widen ax hints m1 m2) c.
Proof.
  intros ax hints m1 m2 c W1 [Hs2 Hf2] G.
  induction m2 as [| [k st] r IH]; cbn [pm_widen].
  - destruct G as (? & ? & Hin & _). contradiction.
  - inversion Hf2 as [| ? ? [_ Wst] Hfr]; subst.
    assert (Wrec : wf_buckets ax (pm_widen ax hints m1 r)).
    { apply pm_widen_wf; [exact W1 | split; [exact (sorted_pkeys_tail _ _ _ Hs2) | exact Hfr]]. }
    destruct G as (k0 & st0 & [Heq | Hin] & G0).
    + inversion Heq; subst.
      apply pm_add_widen_sound_new; assumption.
    + apply pm_add_widen_sound_old; [exact Wst | exact Wrec |].
      apply IH; [exact (sorted_pkeys_tail _ _ _ Hs2) | exact Hfr |].
      exists k0, st0. split; assumption.
Qed.

(** Bucket-wise narrowing (used in descending iterations, guarded by the
    post-fixpoint inclusion check). *)
Fixpoint pm_narrow (ax : actx) (m1 m2 : bucket_list) : bucket_list :=
  match m1 with
  | [] => []
  | (k, s1) :: r =>
      let rest := pm_narrow ax r m2 in
      match pm_find k m2 with
      | Some s2 => pm_add_join ax k (st_narrow ax s1 s2) rest
      | None => rest
      end
  end.

Lemma pm_narrow_wf : forall ax m1 m2,
  wf_buckets ax m1 -> wf_buckets ax m2 -> wf_buckets ax (pm_narrow ax m1 m2).
Proof.
  intros ax m1 m2 [Hs1 Hf1] [Hs2 Hf2].
  induction m1 as [| [k s1] r IH]; simpl.
  - split; [exact I | constructor].
  - inversion Hf1 as [| ? ? [_ W1] Hfr]; subst.
    specialize (IH (sorted_pkeys_tail _ _ _ Hs1) Hfr).
    destruct (pm_find k m2) as [s2 |] eqn:Ef; [| exact IH].
    apply pm_find_In in Ef; [| exact Hs2].
    rewrite Forall_forall in Hf2. destruct (Hf2 _ Ef) as [_ W2].
    apply pm_add_join_wf; [apply st_narrow_wf; assumption | exact IH].
Qed.

(** Cross-bucket inclusion check: checks same key first (fast path), falling
    back to existential search over [m2] so collapsed/merged buckets still
    prove inclusion. *)
Definition pm_bucket_included (ax : actx) (k : part_key) (st : abs_state)
  (m2 : bucket_list) : bool :=
  match pm_find k m2 with
  | Some st2 =>
      if st_is_included ax st st2 then true
      else existsb (fun kv => st_is_included ax st (snd kv)) m2
  | None => existsb (fun kv => st_is_included ax st (snd kv)) m2
  end.

Definition pm_is_included (ax : actx) (m1 m2 : bucket_list) : bool :=
  forallb (fun kv => pm_bucket_included ax (fst kv) (snd kv) m2) m1.

Lemma pm_bucket_included_sound : forall ax k st m2 c,
  wf_state ax st -> wf_buckets ax m2 ->
  pm_bucket_included ax k st m2 = true ->
  gamma_state ax st c -> gamma_buckets ax m2 c.
Proof.
  intros ax k st m2 c Wst [Hs2 Hf2] Hinc G.
  unfold pm_bucket_included in Hinc.
  destruct (pm_find k m2) as [st2 |] eqn:Ef.
  - destruct (st_is_included ax st st2) eqn:Es.
    + apply pm_find_In in Ef; [| exact Hs2].
      rewrite Forall_forall in Hf2. destruct (Hf2 _ Ef) as [_ Wst2]. simpl in Wst2.
      exists k, st2. split; [exact Ef |].
      exact (st_is_included_sound ax st st2 c Wst Wst2 Es G).
    + apply existsb_exists in Hinc. destruct Hinc as [[k2 st3] [Hin Es2]].
      rewrite Forall_forall in Hf2. destruct (Hf2 _ Hin) as [_ Wst3]. simpl in Wst3, Es2.
      exists k2, st3. split; [exact Hin |].
      exact (st_is_included_sound ax st st3 c Wst Wst3 Es2 G).
  - apply existsb_exists in Hinc. destruct Hinc as [[k2 st2] [Hin Es2]].
    rewrite Forall_forall in Hf2. destruct (Hf2 _ Hin) as [_ Wst2]. simpl in Wst2, Es2.
    exists k2, st2. split; [exact Hin |].
    exact (st_is_included_sound ax st st2 c Wst Wst2 Es2 G).
Qed.

Lemma pm_is_included_sound : forall ax m1 m2 c,
  wf_buckets ax m1 -> wf_buckets ax m2 ->
  pm_is_included ax m1 m2 = true ->
  gamma_buckets ax m1 c -> gamma_buckets ax m2 c.
Proof.
  intros ax m1 m2 c [_ Hf1] W2 Hinc (k & st & Hin & G).
  unfold pm_is_included in Hinc. rewrite forallb_forall in Hinc.
  specialize (Hinc (k, st) Hin). simpl in Hinc.
  rewrite Forall_forall in Hf1. destruct (Hf1 _ Hin) as [_ Wst].
  eapply pm_bucket_included_sound; eassumption.
Qed.

(** Collapse all buckets into a single joined [abs_state]. *)
Fixpoint pm_collapse (ax : actx) (m : bucket_list) : abs_state :=
  match m with
  | [] => ASBottom
  | (_, st) :: r => st_join ax st (pm_collapse ax r)
  end.

(** Direct well-formedness of [pm_collapse] needing only [Forall]. *)
Lemma pm_collapse_wf_forall : forall ax m,
  Forall (fun kv => snd kv <> ASBottom /\ wf_state ax (snd kv)) m ->
  wf_state ax (pm_collapse ax m).
Proof.
  intros ax m Hf. induction m as [| [k st] r IH]; simpl; [exact I |].
  inversion Hf as [| ? ? [_ Wst] Hfr]; subst.
  apply st_join_wf; [exact Wst | apply IH; exact Hfr].
Qed.

Lemma pm_collapse_wf : forall ax m,
  wf_buckets ax m -> wf_state ax (pm_collapse ax m).
Proof.
  intros ax m [_ Hf]. apply pm_collapse_wf_forall. exact Hf.
Qed.

Lemma pm_collapse_sound : forall ax m c,
  wf_buckets ax m ->
  gamma_buckets ax m c -> gamma_state ax (pm_collapse ax m) c.
Proof.
  intros ax m c [_ Hf] G.
  induction m as [| [k st] r IH]; simpl in *.
  - destruct G as (? & ? & Hin & _). contradiction.
  - inversion Hf as [| ? ? [_ Wst] Hfr]; subst.
    assert (Wrec : wf_state ax (pm_collapse ax r)) by (apply pm_collapse_wf_forall; exact Hfr).
    destruct G as (k0 & st0 & [Heq | Hin] & G0).
    + inversion Heq; subst. apply st_join_sound_l; assumption.
    + apply st_join_sound_r; [exact Wst | exact Wrec |].
      apply IH; [exact Hfr | exists k0, st0; split; assumption].
Qed.

(** Generic key remapping (powers merge_all, merge_split, merge_after_loop,
    enter_loop, incr_loop, tag_branch, tag_return, ration reset). *)
Fixpoint pm_remap (ax : actx) (f : part_key -> part_key)
  (m : bucket_list) : bucket_list :=
  match m with
  | [] => []
  | (k, st) :: r => pm_add_join ax (f k) st (pm_remap ax f r)
  end.

Lemma pm_remap_wf_forall : forall ax f m,
  Forall (fun kv => snd kv <> ASBottom /\ wf_state ax (snd kv)) m ->
  wf_buckets ax (pm_remap ax f m).
Proof.
  intros ax f m Hf. induction m as [| [k st] r IH]; simpl.
  - split; [exact I | constructor].
  - inversion Hf as [| ? ? [_ Wst] Hfr]; subst.
    apply pm_add_join_wf; [exact Wst | apply IH; exact Hfr].
Qed.

Lemma pm_remap_wf : forall ax f m,
  wf_buckets ax m -> wf_buckets ax (pm_remap ax f m).
Proof.
  intros ax f m [_ Hf]. apply pm_remap_wf_forall. exact Hf.
Qed.

Lemma pm_remap_sound : forall ax f m c,
  wf_buckets ax m ->
  gamma_buckets ax m c -> gamma_buckets ax (pm_remap ax f m) c.
Proof.
  intros ax f m c [_ Hf] G.
  induction m as [| [k st] r IH]; simpl in *.
  - destruct G as (? & ? & Hin & _). contradiction.
  - inversion Hf as [| ? ? [_ Wst] Hfr]; subst.
    assert (Wrec : wf_buckets ax (pm_remap ax f r)) by (apply pm_remap_wf_forall; exact Hfr).
    destruct G as (k0 & st0 & [Heq | Hin] & G0).
    + inversion Heq; subst. apply pm_add_join_sound_new; assumption.
    + apply pm_add_join_sound_old; [exact Wst | exact Wrec |].
      apply IH; [exact Hfr | exists k0, st0; split; assumption].
Qed.

(** Flat-map over buckets: inserts all generated [(k', st')] pairs with join. *)
Fixpoint pm_insert_all (ax : actx) (xs acc : bucket_list) : bucket_list :=
  match xs with
  | [] => acc
  | (k, st) :: r => pm_add_join ax k st (pm_insert_all ax r acc)
  end.

Lemma pm_insert_all_wf : forall ax xs acc,
  Forall (fun kv => wf_state ax (snd kv)) xs ->
  wf_buckets ax acc -> wf_buckets ax (pm_insert_all ax xs acc).
Proof.
  intros ax xs acc Hxs Wacc.
  induction xs as [| [k st] r IH]; simpl; [exact Wacc |].
  inversion Hxs as [| ? ? Wst Hr]; subst.
  apply pm_add_join_wf; [exact Wst | apply IH; exact Hr].
Qed.

Lemma pm_insert_all_sound_xs : forall ax xs acc c,
  Forall (fun kv => wf_state ax (snd kv)) xs ->
  wf_buckets ax acc ->
  gamma_buckets ax xs c -> gamma_buckets ax (pm_insert_all ax xs acc) c.
Proof.
  intros ax xs acc c Hxs Wacc G.
  induction xs as [| [k st] r IH]; simpl in *.
  - destruct G as (? & ? & Hin & _). contradiction.
  - inversion Hxs as [| ? ? Wst Hr]; subst.
    assert (Wrec : wf_buckets ax (pm_insert_all ax r acc)) by (apply pm_insert_all_wf; assumption).
    destruct G as (k0 & st0 & [Heq | Hin] & G0).
    + inversion Heq; subst. apply pm_add_join_sound_new; assumption.
    + apply pm_add_join_sound_old; [exact Wst | exact Wrec |].
      apply IH; [exact Hr | exists k0, st0; split; assumption].
Qed.

Lemma pm_insert_all_sound_acc : forall ax xs acc c,
  Forall (fun kv => wf_state ax (snd kv)) xs ->
  wf_buckets ax acc ->
  gamma_buckets ax acc c -> gamma_buckets ax (pm_insert_all ax xs acc) c.
Proof.
  intros ax xs acc c Hxs Wacc G.
  induction xs as [| [k st] r IH]; simpl; [exact G |].
  inversion Hxs as [| ? ? Wst Hr]; subst.
  assert (Wrec : wf_buckets ax (pm_insert_all ax r acc)) by (apply pm_insert_all_wf; assumption).
  apply pm_add_join_sound_old; [exact Wst | exact Wrec | apply IH; exact Hr].
Qed.

Fixpoint pm_flat_map (ax : actx) (f : part_key -> abs_state -> bucket_list)
  (m : bucket_list) : bucket_list :=
  match m with
  | [] => []
  | (k, st) :: r => pm_insert_all ax (f k st) (pm_flat_map ax f r)
  end.

Lemma pm_flat_map_wf_forall : forall ax f m,
  (forall k st, wf_state ax st -> Forall (fun kv => wf_state ax (snd kv)) (f k st)) ->
  Forall (fun kv => snd kv <> ASBottom /\ wf_state ax (snd kv)) m ->
  wf_buckets ax (pm_flat_map ax f m).
Proof.
  intros ax f m Hf Hfm.
  induction m as [| [k st] r IH]; simpl.
  - split; [exact I | constructor].
  - inversion Hfm as [| ? ? [_ Wst] Hfr]; subst.
    apply pm_insert_all_wf; [apply Hf; exact Wst | apply IH; exact Hfr].
Qed.

Lemma pm_flat_map_wf : forall ax f m,
  (forall k st, wf_state ax st -> Forall (fun kv => wf_state ax (snd kv)) (f k st)) ->
  wf_buckets ax m -> wf_buckets ax (pm_flat_map ax f m).
Proof.
  intros ax f m Hf [_ Hfm]. apply pm_flat_map_wf_forall; assumption.
Qed.

Lemma pm_flat_map_sound : forall ax f m c c',
  (forall k st, wf_state ax st -> Forall (fun kv => wf_state ax (snd kv)) (f k st)) ->
  (forall k st, wf_state ax st -> gamma_state ax st c -> gamma_buckets ax (f k st) c') ->
  wf_buckets ax m ->
  gamma_buckets ax m c -> gamma_buckets ax (pm_flat_map ax f m) c'.
Proof.
  intros ax f m c c' Hwf Hsound [_ Hfm] G.
  induction m as [| [k st] r IH]; simpl in *.
  - destruct G as (? & ? & Hin & _). contradiction.
  - inversion Hfm as [| ? ? [_ Wst] Hfr]; subst.
    assert (Wrec : wf_buckets ax (pm_flat_map ax f r))
      by (apply pm_flat_map_wf_forall; assumption).
    destruct G as (k0 & st0 & [Heq | Hin] & G0).
    + inversion Heq; subst.
      apply pm_insert_all_sound_xs; [apply Hwf; exact Wst | exact Wrec |].
      apply Hsound; assumption.
    + apply pm_insert_all_sound_acc; [apply Hwf; exact Wst | exact Wrec |].
      apply IH; [exact Hfr | exists k0, st0; split; assumption].
Qed.

(** Slevel budget enforcement: keeps at most [max 1 budget] buckets.
    When [budget = 0], collapses everything into a single un-stamped bucket
    under [part_key_empty].  When [budget = S b] and [length m > S b], keeps
    the first [b] buckets and collapses the excess tail into [part_key_empty]. *)
Fixpoint split_at {A : Type} (n : nat) (xs : list A) : list A * list A :=
  match n, xs with
  | O, _ => ([], xs)
  | S k, [] => ([], [])
  | S k, x :: r =>
      let p := split_at k r in
      (x :: fst p, snd p)
  end.

Lemma split_at_app : forall A n (xs : list A),
  fst (split_at n xs) ++ snd (split_at n xs) = xs.
Proof.
  intros A n. induction n as [| k IH]; intros [| x r]; simpl; try reflexivity.
  f_equal. apply IH.
Qed.

Lemma split_at_len_fst : forall A n (xs : list A),
  (length (fst (split_at n xs)) <= n)%nat.
Proof.
  intros A n. induction n as [| k IH]; intros [| x r]; simpl; try lia.
  specialize (IH r). lia.
Qed.

Lemma sorted_pkeys_app_l : forall A (l1 l2 : list (part_key * A)),
  sorted_pkeys (l1 ++ l2) -> sorted_pkeys l1.
Proof.
  intros A l1 l2. induction l1 as [| [k v] r IH]; intro Hs; [exact I |].
  destruct r as [| [k' v'] r']; [exact I |].
  simpl in Hs. destruct Hs as [Hlt Hs']. split; [exact Hlt | apply IH; exact Hs'].
Qed.

Lemma sorted_pkeys_app_r : forall A (l1 l2 : list (part_key * A)),
  sorted_pkeys (l1 ++ l2) -> sorted_pkeys l2.
Proof.
  intros A l1 l2. induction l1 as [| [k v] r IH]; intro Hs; [exact Hs |].
  apply IH. eapply sorted_pkeys_tail. exact Hs.
Qed.

Lemma pm_add_join_length : forall ax k st m,
  (length (pm_add_join ax k st m) <= S (length m))%nat.
Proof.
  intros ax k [| tm mem al] m; [simpl; lia |].
  unfold pm_add_join.
  induction m as [| [k' st'] r IH]; simpl; [lia |].
  destruct (part_key_compare k k'); simpl; lia.
Qed.

Definition pm_enforce_slevel (ax : actx) (budget : nat)
  (m : bucket_list) : bucket_list :=
  match budget with
  | O => pm_add_join ax part_key_empty (pm_collapse ax m) []
  | S b =>
      if Nat.leb (length m) (S b) then m
      else
        let p := split_at b m in
        pm_add_join ax part_key_empty (pm_collapse ax (snd p)) (fst p)
  end.

Lemma pm_enforce_slevel_wf : forall ax budget m,
  wf_buckets ax m -> wf_buckets ax (pm_enforce_slevel ax budget m).
Proof.
  intros ax [| b] m Wm; unfold pm_enforce_slevel.
  - apply pm_add_join_wf; [apply pm_collapse_wf; exact Wm |].
    split; [exact I | constructor].
  - destruct (Nat.leb (length m) (S b)); [exact Wm |].
    destruct Wm as [Hs Hf].
    pose proof (split_at_app _ b m) as Happ.
    rewrite <- Happ in Hs, Hf.
    apply Forall_app in Hf. destruct Hf as [Hf1 Hf2].
    apply pm_add_join_wf.
    + apply pm_collapse_wf_forall. exact Hf2.
    + split; [eapply sorted_pkeys_app_l; exact Hs | exact Hf1].
Qed.

Lemma pm_enforce_slevel_sound : forall ax budget m c,
  wf_buckets ax m ->
  gamma_buckets ax m c -> gamma_buckets ax (pm_enforce_slevel ax budget m) c.
Proof.
  intros ax [| b] m c Wm G; unfold pm_enforce_slevel.
  - apply pm_add_join_sound_new.
    + apply pm_collapse_wf. exact Wm.
    + split; [exact I | constructor].
    + apply pm_collapse_sound; assumption.
  - destruct (Nat.leb (length m) (S b)); [exact G |].
    destruct Wm as [Hs Hf].
    pose proof (split_at_app _ b m) as Happ.
    assert (Wfst : wf_buckets ax (fst (split_at b m))).
    { rewrite <- Happ in Hs, Hf. apply Forall_app in Hf.
      split; [eapply sorted_pkeys_app_l; exact Hs | exact (proj1 Hf)]. }
    assert (Wsnd : wf_buckets ax (snd (split_at b m))).
    { rewrite <- Happ in Hs, Hf. apply Forall_app in Hf.
      split; [eapply sorted_pkeys_app_r; exact Hs | exact (proj2 Hf)]. }
    assert (Wcol : wf_state ax (pm_collapse ax (snd (split_at b m)))).
    { apply pm_collapse_wf. exact Wsnd. }
    destruct G as (k & st & Hin & Gst).
    rewrite <- Happ in Hin. apply in_app_iff in Hin.
    destruct Hin as [Hin1 | Hin2].
    + apply pm_add_join_sound_old; [exact Wcol | exact Wfst |].
      exists k, st. split; assumption.
    + apply pm_add_join_sound_new; [exact Wcol | exact Wfst |].
      apply pm_collapse_sound; [exact Wsnd | exists k, st; split; assumption].
Qed.

Lemma pm_enforce_slevel_bound : forall ax budget m,
  (length (pm_enforce_slevel ax budget m) <= Nat.max 1 budget)%nat.
Proof.
  intros ax [| b] m; unfold pm_enforce_slevel.
  - pose proof (pm_add_join_length ax part_key_empty (pm_collapse ax m) []) as H.
    simpl in *. lia.
  - destruct (Nat.leb (length m) (S b)) eqn:E.
    + apply Nat.leb_le in E. simpl. lia.
    + pose proof (pm_add_join_length ax part_key_empty
                    (pm_collapse ax (snd (split_at b m))) (fst (split_at b m))) as H1.
      pose proof (split_at_len_fst _ b m) as H2.
      simpl. lia.
Qed.

(** ========================================================================= *)
(** Section 2: Partitioned Store operations & soundness                       *)
(** ========================================================================= *)

Definition pstore_empty : pstore :=
  mk_pstore [] (ASJust []).

Definition pstore_singleton (k : part_key) (st : abs_state) : pstore :=
  match st with
  | ASBottom => pstore_empty
  | ASState _ _ al => mk_pstore [(k, st)] al
  end.

Definition pstore_top : pstore :=
  mk_pstore [(part_key_empty, abs_top)] (ASAllBut []).

Definition pstore_add (ax : actx) (k : part_key) (st : abs_state)
  (ps : pstore) : pstore :=
  mk_pstore (pm_add_join ax k st (ps_buckets ps))
    (ts_as_join (ps_alarms ps) (as_alarms st)).

Definition pstore_join (ax : actx) (p1 p2 : pstore) : pstore :=
  mk_pstore (pm_join ax (ps_buckets p1) (ps_buckets p2))
    (ts_as_join (ps_alarms p1) (ps_alarms p2)).

Definition pstore_widen (ax : actx) (hints : list Z) (p1 p2 : pstore) : pstore :=
  mk_pstore (pm_widen ax hints (ps_buckets p1) (ps_buckets p2))
    (ts_as_join (ps_alarms p1) (ps_alarms p2)).

Definition pstore_narrow (ax : actx) (p1 p2 : pstore) : pstore :=
  mk_pstore (pm_narrow ax (ps_buckets p1) (ps_buckets p2)) (ps_alarms p1).

Definition pstore_is_included (ax : actx) (p1 p2 : pstore) : bool :=
  pm_is_included ax (ps_buckets p1) (ps_buckets p2) &&
  ts_as_is_included (ps_alarms p1) (ps_alarms p2).

Definition pstore_collapse (ax : actx) (ps : pstore) : abs_state :=
  st_add_alarms (ps_alarms ps) (pm_collapse ax (ps_buckets ps)).

Definition pstore_enforce_slevel (ax : actx) (budget : nat) (ps : pstore) : pstore :=
  mk_pstore (pm_enforce_slevel ax budget (ps_buckets ps)) (ps_alarms ps).

Definition pstore_is_empty (ps : pstore) : bool :=
  match ps_buckets ps with
  | [] => true
  | _ :: _ => false
  end.

Definition pstore_card (ps : pstore) : nat :=
  length (ps_buckets ps).

Theorem pstore_empty_wf : forall ax, wf_pstore ax pstore_empty.
Proof.
  intros ax. split; [split; [exact I | constructor] | exact wf_alarmset_none].
Qed.

Theorem pstore_singleton_wf : forall ax k st,
  wf_state ax st -> wf_pstore ax (pstore_singleton k st).
Proof.
  intros ax k [| tm mem al] Wst; [apply pstore_empty_wf |].
  destruct Wst as (W1 & W2 & W3). split; [| exact W3].
  split; [exact I |]. constructor; [| constructor].
  split; [discriminate | split; [exact W1 | split; assumption]].
Qed.

Theorem pstore_top_wf : forall ax, wf_pstore ax pstore_top.
Proof.
  intros ax. split; [| exact wf_alarmset_all].
  split; [exact I |]. constructor; [| constructor].
  split; [discriminate | apply wf_state_top].
Qed.

Theorem pstore_top_sound : forall ax c, gamma_pstore ax pstore_top c.
Proof.
  intros ax c. exists part_key_empty, abs_top.
  split; [left; reflexivity | apply gamma_state_top].
Qed.

Theorem pstore_add_wf : forall ax k st ps,
  wf_state ax st -> wf_pstore ax ps -> wf_pstore ax (pstore_add ax k st ps).
Proof.
  intros ax k st ps Wst [Wb Wa]. split.
  - apply pm_add_join_wf; assumption.
  - apply ts_as_join_wf; [exact Wa |].
    destruct st as [| tm mem al]; [exact wf_alarmset_none | exact (proj2 (proj2 Wst))].
Qed.

Theorem pstore_add_sound : forall ax k st ps c,
  wf_state ax st -> wf_pstore ax ps ->
  gamma_state ax st c \/ gamma_pstore ax ps c ->
  gamma_pstore ax (pstore_add ax k st ps) c.
Proof.
  intros ax k st ps c Wst [Wb _] [G | G].
  - apply pm_add_join_sound_new; assumption.
  - apply pm_add_join_sound_old; assumption.
Qed.

Theorem pstore_join_wf : forall ax p1 p2,
  wf_pstore ax p1 -> wf_pstore ax p2 -> wf_pstore ax (pstore_join ax p1 p2).
Proof.
  intros ax p1 p2 [W1 A1] [W2 A2]. split.
  - apply pm_join_wf; assumption.
  - apply ts_as_join_wf; assumption.
Qed.

Theorem pstore_join_sound : forall ax p1 p2 c,
  wf_pstore ax p1 -> wf_pstore ax p2 ->
  gamma_pstore ax p1 c \/ gamma_pstore ax p2 c ->
  gamma_pstore ax (pstore_join ax p1 p2) c.
Proof.
  intros ax p1 p2 c [W1 _] [W2 _] [G | G].
  - apply pm_join_sound_l; assumption.
  - apply pm_join_sound_r; assumption.
Qed.

Theorem pstore_widen_wf : forall ax hints p1 p2,
  wf_pstore ax p1 -> wf_pstore ax p2 ->
  wf_pstore ax (pstore_widen ax hints p1 p2).
Proof.
  intros ax hints p1 p2 [W1 A1] [W2 A2]. split.
  - apply pm_widen_wf; assumption.
  - apply ts_as_join_wf; assumption.
Qed.

Theorem pstore_widen_sound : forall ax hints p1 p2 c,
  wf_pstore ax p1 -> wf_pstore ax p2 ->
  gamma_pstore ax p1 c \/ gamma_pstore ax p2 c ->
  gamma_pstore ax (pstore_widen ax hints p1 p2) c.
Proof.
  intros ax hints p1 p2 c [W1 _] [W2 _] [G | G].
  - apply pm_widen_sound_l; assumption.
  - apply pm_widen_sound_r; assumption.
Qed.

Theorem pstore_narrow_wf : forall ax p1 p2,
  wf_pstore ax p1 -> wf_pstore ax p2 -> wf_pstore ax (pstore_narrow ax p1 p2).
Proof.
  intros ax p1 p2 [W1 A1] [W2 _]. split; [apply pm_narrow_wf; assumption | exact A1].
Qed.

Theorem pstore_is_included_sound : forall ax p1 p2 c,
  wf_pstore ax p1 -> wf_pstore ax p2 ->
  pstore_is_included ax p1 p2 = true ->
  gamma_pstore ax p1 c -> gamma_pstore ax p2 c.
Proof.
  intros ax p1 p2 c [W1 _] [W2 _] Hinc G.
  unfold pstore_is_included in Hinc. apply andb_true_iff in Hinc.
  eapply pm_is_included_sound; [exact W1 | exact W2 | exact (proj1 Hinc) | exact G].
Qed.

Theorem pstore_collapse_wf : forall ax ps,
  wf_pstore ax ps -> wf_state ax (pstore_collapse ax ps).
Proof.
  intros ax ps [Wb Wa]. unfold pstore_collapse.
  apply st_add_alarms_wf; [exact Wa | apply pm_collapse_wf; exact Wb].
Qed.

Theorem pstore_collapse_sound : forall ax ps c,
  wf_pstore ax ps ->
  gamma_pstore ax ps c -> gamma_state ax (pstore_collapse ax ps) c.
Proof.
  intros ax ps c [Wb _] G. unfold pstore_collapse.
  rewrite gamma_state_add_alarms. apply pm_collapse_sound; assumption.
Qed.

Theorem pstore_enforce_slevel_wf : forall ax budget ps,
  wf_pstore ax ps -> wf_pstore ax (pstore_enforce_slevel ax budget ps).
Proof.
  intros ax budget ps [Wb Wa]. split; [apply pm_enforce_slevel_wf; exact Wb | exact Wa].
Qed.

Theorem pstore_enforce_slevel_sound : forall ax budget ps c,
  wf_pstore ax ps ->
  gamma_pstore ax ps c -> gamma_pstore ax (pstore_enforce_slevel ax budget ps) c.
Proof.
  intros ax budget ps c [Wb _] G. apply pm_enforce_slevel_sound; assumption.
Qed.

Theorem pstore_enforce_slevel_card : forall ax budget ps,
  (pstore_card (pstore_enforce_slevel ax budget ps) <= Nat.max 1 budget)%nat.
Proof.
  intros ax budget ps. unfold pstore_card, pstore_enforce_slevel. simpl.
  apply pm_enforce_slevel_bound.
Qed.

(** ========================================================================= *)
(** Section 3: Partitioned Flow operations, splitting, merging & soundness    *)
(** ========================================================================= *)

Definition pflow_empty : pflow :=
  mk_pflow [] (ASJust []).

Definition pflow_singleton (k : part_key) (st : abs_state) : pflow :=
  match st with
  | ASBottom => pflow_empty
  | ASState _ _ al => mk_pflow [(k, st)] al
  end.

Definition pflow_top : pflow :=
  mk_pflow [(part_key_empty, abs_top)] (ASAllBut []).

Definition pflow_add (ax : actx) (k : part_key) (st : abs_state)
  (pf : pflow) : pflow :=
  mk_pflow (pm_add_join ax k st (pf_buckets pf))
    (ts_as_join (pf_alarms pf) (as_alarms st)).

Definition pflow_union (ax : actx) (f1 f2 : pflow) : pflow :=
  mk_pflow (pm_join ax (pf_buckets f1) (pf_buckets f2))
    (ts_as_join (pf_alarms f1) (pf_alarms f2)).

Definition pflow_widen (ax : actx) (hints : list Z) (f1 f2 : pflow) : pflow :=
  mk_pflow (pm_widen ax hints (pf_buckets f1) (pf_buckets f2))
    (ts_as_join (pf_alarms f1) (pf_alarms f2)).

Definition pflow_narrow (ax : actx) (f1 f2 : pflow) : pflow :=
  mk_pflow (pm_narrow ax (pf_buckets f1) (pf_buckets f2)) (pf_alarms f1).

Definition pflow_is_included (ax : actx) (f1 f2 : pflow) : bool :=
  pm_is_included ax (pf_buckets f1) (pf_buckets f2) &&
  ts_as_is_included (pf_alarms f1) (pf_alarms f2).

Definition pflow_collapse (ax : actx) (pf : pflow) : abs_state :=
  st_add_alarms (pf_alarms pf) (pm_collapse ax (pf_buckets pf)).

Definition pflow_enforce_slevel (ax : actx) (budget : nat) (pf : pflow) : pflow :=
  mk_pflow (pm_enforce_slevel ax budget (pf_buckets pf)) (pf_alarms pf).

Definition pflow_remap (ax : actx) (f : part_key -> part_key) (pf : pflow) : pflow :=
  mk_pflow (pm_remap ax f (pf_buckets pf)) (pf_alarms pf).

Definition pflow_split_branch (ax : actx) (history_size : nat) (b : Z)
  (pf : pflow) : pflow :=
  pflow_remap ax (key_add_branch history_size b) pf.

Definition pflow_merge_split (ax : actx) (split_id : Z) (pf : pflow) : pflow :=
  pflow_remap ax (key_remove_split split_id) pf.

Definition pflow_merge_all (ax : actx) (pf : pflow) : pflow :=
  pflow_remap ax (fun _ => part_key_empty) pf.

Definition pflow_enter_loop (ax : actx) (loop_id limit : Z) (pf : pflow) : pflow :=
  pflow_remap ax (key_enter_loop loop_id limit) pf.

Definition pflow_incr_loop (ax : actx) (loop_id : Z) (pf : pflow) : pflow :=
  pflow_remap ax (key_incr_loop loop_id) pf.

Definition pflow_merge_after_loop (ax : actx) (loop_id : Z) (pf : pflow) : pflow :=
  pflow_remap ax (key_leave_loop loop_id) pf.

(** Rationing stamps: within [limit] stamps each bucket with a distinct
    [Some (idx, 0)]; beyond [limit] resets stamps to [None] and enforces
    [slevel] collapse, mirroring [Partition.Flow.transfer_keys (Ration ...)]. *)
Fixpoint pm_assign_stamps (ax : actx) (idx : Z) (m : bucket_list) : bucket_list :=
  match m with
  | [] => []
  | (k, st) :: r =>
      pm_add_join ax (key_set_ration (Some (idx, 0)) k) st
        (pm_assign_stamps ax (idx + 1) r)
  end.

Lemma pm_assign_stamps_wf_forall : forall ax idx m,
  Forall (fun kv => snd kv <> ASBottom /\ wf_state ax (snd kv)) m ->
  wf_buckets ax (pm_assign_stamps ax idx m).
Proof.
  intros ax idx m Hf. revert idx.
  induction m as [| [k st] r IH]; intro idx; simpl.
  - split; [exact I | constructor].
  - inversion Hf as [| ? ? [_ Wst] Hfr]; subst.
    apply pm_add_join_wf; [exact Wst | apply IH; exact Hfr].
Qed.

Lemma pm_assign_stamps_sound : forall ax idx m c,
  wf_buckets ax m ->
  gamma_buckets ax m c -> gamma_buckets ax (pm_assign_stamps ax idx m) c.
Proof.
  intros ax idx m c [_ Hf] G. revert idx.
  induction m as [| [k st] r IH]; intro idx; simpl in *.
  - destruct G as (? & ? & Hin & _). contradiction.
  - inversion Hf as [| ? ? [_ Wst] Hfr]; subst.
    assert (Wrec : wf_buckets ax (pm_assign_stamps ax (idx + 1) r))
      by (apply pm_assign_stamps_wf_forall; exact Hfr).
    destruct G as (k0 & st0 & [Heq | Hin] & G0).
    + inversion Heq; subst. apply pm_add_join_sound_new; assumption.
    + apply pm_add_join_sound_old; [exact Wst | exact Wrec |].
      apply IH; [exact Hfr | exists k0, st0; split; assumption].
Qed.

Definition pflow_ration (ax : actx) (budget : nat) (pf : pflow) : pflow :=
  match budget with
  | O => pflow_enforce_slevel ax O pf
  | S _ =>
      if Nat.leb (length (pf_buckets pf)) budget
      then mk_pflow (pm_assign_stamps ax 1 (pf_buckets pf)) (pf_alarms pf)
      else pflow_enforce_slevel ax budget (pflow_remap ax (key_set_ration None) pf)
  end.

(** Dynamic/static value splitting on a flow: splits each bucket [(k, st)]
    along a list of [(val_key, reduced_state)] produced by [split_fn]. *)
Definition pflow_split_values (ax : actx) (split_id : Z)
  (split_fn : abs_state -> list (Z * abs_state)) (pf : pflow) : pflow :=
  mk_pflow
    (pm_flat_map ax
       (fun k st =>
          map (fun vp => (key_set_split split_id (fst vp) k, snd vp)) (split_fn st))
       (pf_buckets pf))
    (pf_alarms pf).

(** Return-value partitioning ([-eva-split-return]): tags each bucket with
    a return key selected by [ret_key_fn] according to [mode]. *)
Definition pflow_tag_return (ax : actx) (mode : split_return_mode)
  (ret_key_fn : abs_state -> option Z) (pf : pflow) : pflow :=
  match mode with
  | SRNone => pflow_merge_all ax pf
  | SRAuto | SRFull =>
      mk_pflow
        (pm_flat_map ax
           (fun k st => [(key_set_return (ret_key_fn st) k, st)])
           (pf_buckets pf))
        (pf_alarms pf)
  | SRValues vs =>
      mk_pflow
        (pm_flat_map ax
           (fun k st =>
              let rk :=
                match ret_key_fn st with
                | Some v => if existsb (Z.eqb v) vs then Some v else None
                | None => None
                end in
              [(key_set_return rk k, st)])
           (pf_buckets pf))
        (pf_alarms pf)
  end.

(** Conversions between [pflow] and [pstore]. *)
Definition flow_to_store (ax : actx) (budget : nat) (pf : pflow)
  (ps : pstore) : pstore :=
  pstore_enforce_slevel ax budget
    (pstore_join ax ps (mk_pstore (pf_buckets pf) (pf_alarms pf))).

Definition store_to_flow (ps : pstore) : pflow :=
  mk_pflow (ps_buckets ps) (ps_alarms ps).

Definition pflow_is_empty (pf : pflow) : bool :=
  match pf_buckets pf with
  | [] => true
  | _ :: _ => false
  end.

Definition pflow_card (pf : pflow) : nat :=
  length (pf_buckets pf).

(** Flow well-formedness & soundness theorems. *)

Theorem pflow_empty_wf : forall ax, wf_pflow ax pflow_empty.
Proof.
  intros ax. split; [split; [exact I | constructor] | exact wf_alarmset_none].
Qed.

Theorem pflow_singleton_wf : forall ax k st,
  wf_state ax st -> wf_pflow ax (pflow_singleton k st).
Proof.
  intros ax k [| tm mem al] Wst; [apply pflow_empty_wf |].
  destruct Wst as (W1 & W2 & W3). split; [| exact W3].
  split; [exact I |]. constructor; [| constructor].
  split; [discriminate | split; [exact W1 | split; assumption]].
Qed.

Theorem pflow_singleton_sound : forall ax k st c,
  gamma_state ax st c -> gamma_pflow ax (pflow_singleton k st) c.
Proof.
  intros ax k [| tm mem al] c G; [contradiction |].
  exists k, (ASState tm mem al). split; [left; reflexivity | exact G].
Qed.

Theorem pflow_top_wf : forall ax, wf_pflow ax pflow_top.
Proof.
  intros ax. split; [| exact wf_alarmset_all].
  split; [exact I |]. constructor; [| constructor].
  split; [discriminate | apply wf_state_top].
Qed.

Theorem pflow_top_sound : forall ax c, gamma_pflow ax pflow_top c.
Proof.
  intros ax c. exists part_key_empty, abs_top.
  split; [left; reflexivity | apply gamma_state_top].
Qed.

Theorem pflow_add_wf : forall ax k st pf,
  wf_state ax st -> wf_pflow ax pf -> wf_pflow ax (pflow_add ax k st pf).
Proof.
  intros ax k st pf Wst [Wb Wa]. split.
  - apply pm_add_join_wf; assumption.
  - apply ts_as_join_wf; [exact Wa |].
    destruct st as [| tm mem al]; [exact wf_alarmset_none | exact (proj2 (proj2 Wst))].
Qed.

Theorem pflow_add_sound : forall ax k st pf c,
  wf_state ax st -> wf_pflow ax pf ->
  gamma_state ax st c \/ gamma_pflow ax pf c ->
  gamma_pflow ax (pflow_add ax k st pf) c.
Proof.
  intros ax k st pf c Wst [Wb _] [G | G].
  - apply pm_add_join_sound_new; assumption.
  - apply pm_add_join_sound_old; assumption.
Qed.

Theorem pflow_union_wf : forall ax f1 f2,
  wf_pflow ax f1 -> wf_pflow ax f2 -> wf_pflow ax (pflow_union ax f1 f2).
Proof.
  intros ax f1 f2 [W1 A1] [W2 A2]. split.
  - apply pm_join_wf; assumption.
  - apply ts_as_join_wf; assumption.
Qed.

Theorem pflow_union_sound : forall ax f1 f2 c,
  wf_pflow ax f1 -> wf_pflow ax f2 ->
  gamma_pflow ax f1 c \/ gamma_pflow ax f2 c ->
  gamma_pflow ax (pflow_union ax f1 f2) c.
Proof.
  intros ax f1 f2 c [W1 _] [W2 _] [G | G].
  - apply pm_join_sound_l; assumption.
  - apply pm_join_sound_r; assumption.
Qed.

Theorem pflow_widen_wf : forall ax hints f1 f2,
  wf_pflow ax f1 -> wf_pflow ax f2 ->
  wf_pflow ax (pflow_widen ax hints f1 f2).
Proof.
  intros ax hints f1 f2 [W1 A1] [W2 A2]. split.
  - apply pm_widen_wf; assumption.
  - apply ts_as_join_wf; assumption.
Qed.

Theorem pflow_widen_sound : forall ax hints f1 f2 c,
  wf_pflow ax f1 -> wf_pflow ax f2 ->
  gamma_pflow ax f1 c \/ gamma_pflow ax f2 c ->
  gamma_pflow ax (pflow_widen ax hints f1 f2) c.
Proof.
  intros ax hints f1 f2 c [W1 _] [W2 _] [G | G].
  - apply pm_widen_sound_l; assumption.
  - apply pm_widen_sound_r; assumption.
Qed.

Theorem pflow_narrow_wf : forall ax f1 f2,
  wf_pflow ax f1 -> wf_pflow ax f2 -> wf_pflow ax (pflow_narrow ax f1 f2).
Proof.
  intros ax f1 f2 [W1 A1] [W2 _]. split; [apply pm_narrow_wf; assumption | exact A1].
Qed.

Theorem pflow_is_included_sound : forall ax f1 f2 c,
  wf_pflow ax f1 -> wf_pflow ax f2 ->
  pflow_is_included ax f1 f2 = true ->
  gamma_pflow ax f1 c -> gamma_pflow ax f2 c.
Proof.
  intros ax f1 f2 c [W1 _] [W2 _] Hinc G.
  unfold pflow_is_included in Hinc. apply andb_true_iff in Hinc.
  eapply pm_is_included_sound; [exact W1 | exact W2 | exact (proj1 Hinc) | exact G].
Qed.

Theorem pflow_collapse_wf : forall ax pf,
  wf_pflow ax pf -> wf_state ax (pflow_collapse ax pf).
Proof.
  intros ax pf [Wb Wa]. unfold pflow_collapse.
  apply st_add_alarms_wf; [exact Wa | apply pm_collapse_wf; exact Wb].
Qed.

Theorem pflow_collapse_sound : forall ax pf c,
  wf_pflow ax pf ->
  gamma_pflow ax pf c -> gamma_state ax (pflow_collapse ax pf) c.
Proof.
  intros ax pf c [Wb _] G. unfold pflow_collapse.
  rewrite gamma_state_add_alarms. apply pm_collapse_sound; assumption.
Qed.

Theorem pflow_enforce_slevel_wf : forall ax budget pf,
  wf_pflow ax pf -> wf_pflow ax (pflow_enforce_slevel ax budget pf).
Proof.
  intros ax budget pf [Wb Wa]. split; [apply pm_enforce_slevel_wf; exact Wb | exact Wa].
Qed.

Theorem pflow_enforce_slevel_sound : forall ax budget pf c,
  wf_pflow ax pf ->
  gamma_pflow ax pf c -> gamma_pflow ax (pflow_enforce_slevel ax budget pf) c.
Proof.
  intros ax budget pf c [Wb _] G. apply pm_enforce_slevel_sound; assumption.
Qed.

Theorem pflow_enforce_slevel_card : forall ax budget pf,
  (pflow_card (pflow_enforce_slevel ax budget pf) <= Nat.max 1 budget)%nat.
Proof.
  intros ax budget pf. unfold pflow_card, pflow_enforce_slevel. simpl.
  apply pm_enforce_slevel_bound.
Qed.

Theorem pflow_remap_wf : forall ax f pf,
  wf_pflow ax pf -> wf_pflow ax (pflow_remap ax f pf).
Proof.
  intros ax f pf [Wb Wa]. split; [apply pm_remap_wf; exact Wb | exact Wa].
Qed.

Theorem pflow_remap_sound : forall ax f pf c,
  wf_pflow ax pf ->
  gamma_pflow ax pf c -> gamma_pflow ax (pflow_remap ax f pf) c.
Proof.
  intros ax f pf c [Wb _] G. apply pm_remap_sound; assumption.
Qed.

Theorem pflow_split_branch_sound : forall ax hsz b pf c,
  wf_pflow ax pf ->
  gamma_pflow ax pf c -> gamma_pflow ax (pflow_split_branch ax hsz b pf) c.
Proof. intros. apply pflow_remap_sound; assumption. Qed.

Theorem pflow_merge_split_sound : forall ax sid pf c,
  wf_pflow ax pf ->
  gamma_pflow ax pf c -> gamma_pflow ax (pflow_merge_split ax sid pf) c.
Proof. intros. apply pflow_remap_sound; assumption. Qed.

Theorem pflow_merge_all_sound : forall ax pf c,
  wf_pflow ax pf ->
  gamma_pflow ax pf c -> gamma_pflow ax (pflow_merge_all ax pf) c.
Proof. intros. apply pflow_remap_sound; assumption. Qed.

Theorem pflow_merge_after_loop_sound : forall ax lid pf c,
  wf_pflow ax pf ->
  gamma_pflow ax pf c -> gamma_pflow ax (pflow_merge_after_loop ax lid pf) c.
Proof. intros. apply pflow_remap_sound; assumption. Qed.

Theorem pflow_ration_wf : forall ax budget pf,
  wf_pflow ax pf -> wf_pflow ax (pflow_ration ax budget pf).
Proof.
  intros ax [| b] pf Wpf; unfold pflow_ration.
  - apply pflow_enforce_slevel_wf. exact Wpf.
  - destruct (Nat.leb (length (pf_buckets pf)) (S b)).
    + destruct Wpf as [[_ Hf] Wa]. split; [apply pm_assign_stamps_wf_forall; exact Hf | exact Wa].
    + apply pflow_enforce_slevel_wf. apply pflow_remap_wf. exact Wpf.
Qed.

Theorem pflow_ration_sound : forall ax budget pf c,
  wf_pflow ax pf ->
  gamma_pflow ax pf c -> gamma_pflow ax (pflow_ration ax budget pf) c.
Proof.
  intros ax [| b] pf c Wpf G; unfold pflow_ration.
  - apply pflow_enforce_slevel_sound; assumption.
  - destruct (Nat.leb (length (pf_buckets pf)) (S b)).
    + destruct Wpf as [Wb _]. apply pm_assign_stamps_sound; assumption.
    + apply pflow_enforce_slevel_sound; [apply pflow_remap_wf; exact Wpf |].
      apply pflow_remap_sound; assumption.
Qed.

Theorem pflow_split_values_wf : forall ax sid split_fn pf,
  (forall st, wf_state ax st -> Forall (fun vp => wf_state ax (snd vp)) (split_fn st)) ->
  wf_pflow ax pf -> wf_pflow ax (pflow_split_values ax sid split_fn pf).
Proof.
  intros ax sid split_fn pf Hfn [Wb Wa]. split; [| exact Wa].
  apply pm_flat_map_wf; [| exact Wb].
  intros k st Wst. rewrite Forall_map. exact (Hfn st Wst).
Qed.

Theorem pflow_split_values_sound : forall ax sid split_fn pf c,
  (forall st, wf_state ax st -> Forall (fun vp => wf_state ax (snd vp)) (split_fn st)) ->
  (forall st, wf_state ax st -> gamma_state ax st c ->
    exists v st', In (v, st') (split_fn st) /\ gamma_state ax st' c) ->
  wf_pflow ax pf ->
  gamma_pflow ax pf c -> gamma_pflow ax (pflow_split_values ax sid split_fn pf) c.
Proof.
  intros ax sid split_fn pf c Hwf Hcov [Wb _] G.
  eapply pm_flat_map_sound; [| | exact Wb | exact G].
  - intros k st Wst. rewrite Forall_map. exact (Hwf st Wst).
  - intros k st Wst Gst. destruct (Hcov st Wst Gst) as (v & st' & Hin & G').
    exists (key_set_split sid v k), st'. split; [| exact G'].
    change (key_set_split sid v k, st') with
      ((fun vp => (key_set_split sid (fst vp) k, snd vp)) (v, st')).
    apply in_map. exact Hin.
Qed.

Theorem pflow_tag_return_wf : forall ax mode ret_fn pf,
  wf_pflow ax pf -> wf_pflow ax (pflow_tag_return ax mode ret_fn pf).
Proof.
  intros ax mode ret_fn pf Wpf. destruct mode as [| | | vs]; unfold pflow_tag_return.
  - apply pflow_remap_wf. exact Wpf.
  - destruct Wpf as [Wb Wa]. split; [| exact Wa].
    apply pm_flat_map_wf; [| exact Wb].
    intros k st Wst. constructor; [exact Wst | constructor].
  - destruct Wpf as [Wb Wa]. split; [| exact Wa].
    apply pm_flat_map_wf; [| exact Wb].
    intros k st Wst. constructor; [exact Wst | constructor].
  - destruct Wpf as [Wb Wa]. split; [| exact Wa].
    apply pm_flat_map_wf; [| exact Wb].
    intros k st Wst. constructor; [exact Wst | constructor].
Qed.

Theorem pflow_tag_return_sound : forall ax mode ret_fn pf c,
  wf_pflow ax pf ->
  gamma_pflow ax pf c -> gamma_pflow ax (pflow_tag_return ax mode ret_fn pf) c.
Proof.
  intros ax mode ret_fn pf c Wpf G. destruct mode as [| | | vs]; unfold pflow_tag_return.
  - apply pflow_remap_sound; assumption.
  - destruct Wpf as [Wb _]. eapply pm_flat_map_sound; [| | exact Wb | exact G].
    + intros k st Wst. constructor; [exact Wst | constructor].
    + intros k st Wst Gst. eexists _, st. split; [left; reflexivity | exact Gst].
  - destruct Wpf as [Wb _]. eapply pm_flat_map_sound; [| | exact Wb | exact G].
    + intros k st Wst. constructor; [exact Wst | constructor].
    + intros k st Wst Gst. eexists _, st. split; [left; reflexivity | exact Gst].
  - destruct Wpf as [Wb _]. eapply pm_flat_map_sound; [| | exact Wb | exact G].
    + intros k st Wst. constructor; [exact Wst | constructor].
    + intros k st Wst Gst. eexists _, st. split; [left; reflexivity | exact Gst].
Qed.

Theorem flow_to_store_wf : forall ax budget pf ps,
  wf_pflow ax pf -> wf_pstore ax ps ->
  wf_pstore ax (flow_to_store ax budget pf ps).
Proof.
  intros ax budget pf ps [Wf Af] Wps. unfold flow_to_store.
  apply pstore_enforce_slevel_wf. apply pstore_join_wf; [exact Wps | split; assumption].
Qed.

Theorem flow_to_store_sound : forall ax budget pf ps c,
  wf_pflow ax pf -> wf_pstore ax ps ->
  gamma_pflow ax pf c \/ gamma_pstore ax ps c ->
  gamma_pstore ax (flow_to_store ax budget pf ps) c.
Proof.
  intros ax budget pf ps c [Wf Af] Wps H. unfold flow_to_store.
  apply pstore_enforce_slevel_sound.
  - apply pstore_join_wf; [exact Wps | split; assumption].
  - apply pstore_join_sound; [exact Wps | split; assumption |].
    destruct H as [Hf | Hs]; [right; exact Hf | left; exact Hs].
Qed.

Theorem store_to_flow_wf : forall ax ps,
  wf_pstore ax ps -> wf_pflow ax (store_to_flow ps).
Proof. intros ax [bs al] [Wb Wa]. split; assumption. Qed.

Theorem store_to_flow_sound : forall ax ps c,
  gamma_pstore ax ps c <-> gamma_pflow ax (store_to_flow ps) c.
Proof. intros ax [bs al] c. reflexivity. Qed.

(** ========================================================================= *)
(** Section 4: Partitioned outcomes ([pout]) and bucket-level transfer        *)
(** ========================================================================= *)

Definition pout_bottom : pout :=
  mk_pout pflow_empty pflow_empty pflow_empty pflow_empty (ASJust []).

Definition pout_top : pout :=
  mk_pout pflow_top pflow_top pflow_top pflow_top (ASAllBut []).

Definition pout_normal (pf : pflow) (al : alarmset) : pout :=
  mk_pout pf pflow_empty pflow_empty pflow_empty al.

Definition pout_break (pf : pflow) (al : alarmset) : pout :=
  mk_pout pflow_empty pf pflow_empty pflow_empty al.

Definition pout_continue (pf : pflow) (al : alarmset) : pout :=
  mk_pout pflow_empty pflow_empty pf pflow_empty al.

Definition pout_return (pf : pflow) (al : alarmset) : pout :=
  mk_pout pflow_empty pflow_empty pflow_empty pf al.

Definition pout_join (ax : actx) (o1 o2 : pout) : pout :=
  mk_pout
    (pflow_union ax (po_normal o1) (po_normal o2))
    (pflow_union ax (po_break o1) (po_break o2))
    (pflow_union ax (po_continue o1) (po_continue o2))
    (pflow_union ax (po_return o1) (po_return o2))
    (ts_as_join (po_alarms o1) (po_alarms o2)).

Theorem pout_bottom_wf : forall ax, wf_pout ax pout_bottom.
Proof.
  intros ax. split; [apply pflow_empty_wf |]. split; [apply pflow_empty_wf |].
  split; [apply pflow_empty_wf |]. split; [apply pflow_empty_wf |].
  exact wf_alarmset_none.
Qed.

Theorem pout_top_wf : forall ax, wf_pout ax pout_top.
Proof.
  intros ax. split; [apply pflow_top_wf |]. split; [apply pflow_top_wf |].
  split; [apply pflow_top_wf |]. split; [apply pflow_top_wf |].
  exact wf_alarmset_all.
Qed.

Theorem pout_top_sound : forall ax out c, gamma_pout ax pout_top out c.
Proof.
  intros ax out c. unfold gamma_pout. destruct out; apply pflow_top_sound.
Qed.

Theorem pout_join_wf : forall ax o1 o2,
  wf_pout ax o1 -> wf_pout ax o2 -> wf_pout ax (pout_join ax o1 o2).
Proof.
  intros ax o1 o2 (N1 & B1 & C1 & R1 & A1) (N2 & B2 & C2 & R2 & A2).
  split; [apply pflow_union_wf; assumption |].
  split; [apply pflow_union_wf; assumption |].
  split; [apply pflow_union_wf; assumption |].
  split; [apply pflow_union_wf; assumption |].
  apply ts_as_join_wf; assumption.
Qed.

Theorem pout_join_sound : forall ax o1 o2 out c,
  wf_pout ax o1 -> wf_pout ax o2 ->
  gamma_pout ax o1 out c \/ gamma_pout ax o2 out c ->
  gamma_pout ax (pout_join ax o1 o2) out c.
Proof.
  intros ax o1 o2 out c (N1 & B1 & C1 & R1 & A1) (N2 & B2 & C2 & R2 & A2) H.
  unfold gamma_pout in *. destruct out; simpl in *;
    apply pflow_union_sound; assumption.
Qed.

(** Lift a single-state statement transfer [abs_state -> abs_out] across all
    buckets of a [pflow], preserving partition keys and joining all alarms. *)
Fixpoint pm_transfer_out (ax : actx) (tr : abs_state -> abs_out)
  (m : bucket_list) : pout :=
  match m with
  | [] => pout_bottom
  | (k, st) :: r =>
      let o := tr st in
      let rest := pm_transfer_out ax tr r in
      mk_pout
        (pflow_add ax k (ao_normal o) (po_normal rest))
        (pflow_add ax k (ao_break o) (po_break rest))
        (pflow_add ax k (ao_continue o) (po_continue rest))
        (pflow_add ax k (ao_return o) (po_return rest))
        (ts_as_join (ao_alarms o) (po_alarms rest))
  end.

Definition pflow_transfer (ax : actx) (tr : abs_state -> abs_out)
  (pf : pflow) : pout :=
  let o := pm_transfer_out ax tr (pf_buckets pf) in
  mk_pout (po_normal o) (po_break o) (po_continue o) (po_return o)
    (ts_as_join (pf_alarms pf) (po_alarms o)).

Lemma pm_transfer_out_wf : forall ax tr m,
  (forall st, wf_state ax st -> wf_out ax (tr st)) ->
  Forall (fun kv => snd kv <> ASBottom /\ wf_state ax (snd kv)) m ->
  wf_pout ax (pm_transfer_out ax tr m).
Proof.
  intros ax tr m Htr Hf. induction m as [| [k st] r IH]; simpl.
  - apply pout_bottom_wf.
  - inversion Hf as [| ? ? [_ Wst] Hfr]; subst.
    destruct (Htr st Wst) as (Wn & Wb & Wc & Wr & Wa).
    destruct (IH Hfr) as (Rn & Rb & Rc & Rr & Ra).
    split; [apply pflow_add_wf; assumption |].
    split; [apply pflow_add_wf; assumption |].
    split; [apply pflow_add_wf; assumption |].
    split; [apply pflow_add_wf; assumption |].
    apply ts_as_join_wf; assumption.
Qed.

Theorem pflow_transfer_wf : forall ax tr pf,
  (forall st, wf_state ax st -> wf_out ax (tr st)) ->
  wf_pflow ax pf -> wf_pout ax (pflow_transfer ax tr pf).
Proof.
  intros ax tr pf Htr [[_ Hf] Wa].
  destruct (pm_transfer_out_wf ax tr (pf_buckets pf) Htr Hf) as (Rn & Rb & Rc & Rr & Ra).
  split; [exact Rn |]. split; [exact Rb |]. split; [exact Rc |].
  split; [exact Rr |]. apply ts_as_join_wf; assumption.
Qed.

Theorem pflow_transfer_sound : forall ax tr pf out c c',
  (forall st, wf_state ax st -> wf_out ax (tr st)) ->
  (forall st, wf_state ax st -> gamma_state ax st c -> gamma_out ax (tr st) out c') ->
  wf_pflow ax pf ->
  gamma_pflow ax pf c -> gamma_pout ax (pflow_transfer ax tr pf) out c'.
Proof.
  intros ax tr pf out c c' Hwf Hsound [[_ Hf] _] G.
  unfold pflow_transfer, gamma_pout, gamma_pflow in *.
  change (gamma_buckets ax (pf_buckets (pout_channel (pm_transfer_out ax tr (pf_buckets pf)) out)) c').
  revert Hf G. generalize (pf_buckets pf). clear pf.
  induction b as [| [k st] r IH]; intros Hf G; simpl in *.
  - destruct G as (? & ? & Hin & _). contradiction.
  - inversion Hf as [| ? ? [_ Wst] Hfr]; subst.
    destruct (Hwf st Wst) as (Wn & Wb & Wc & Wr & Wa).
    destruct (pm_transfer_out_wf ax tr r Hwf Hfr) as (Rn & Rb & Rc & Rr & Ra).
    destruct G as (k0 & st0 & [Heq | Hin] & G0).
    + inversion Heq; subst.
      specialize (Hsound st0 Wst G0). unfold gamma_out in Hsound.
      destruct out; simpl in *; apply pflow_add_sound; try assumption; left; exact Hsound.
    + specialize (IH Hfr (ex_intro _ k0 (ex_intro _ st0 (conj Hin G0)))).
      destruct out; simpl in *; apply pflow_add_sound; try assumption; right; exact IH.
Qed.

(** ========================================================================= *)
(** Section 5: Boolean well-formedness checkers and sanitizers                *)
(** ========================================================================= *)

Fixpoint sorted_pkeys_b {A : Type} (m : list (part_key * A)) : bool :=
  match m with
  | [] => true
  | (k, _) :: r =>
      match r with
      | [] => true
      | (k', _) :: _ => part_key_ltb k k' && sorted_pkeys_b r
      end
  end.

Lemma sorted_pkeys_b_sound : forall A (m : list (part_key * A)),
  sorted_pkeys_b m = true -> sorted_pkeys m.
Proof.
  intros A m. induction m as [| [k v] r IH]; intro H; [exact I |].
  destruct r as [| [k' v'] r']; [exact I |].
  cbn [sorted_pkeys_b] in H. apply andb_true_iff in H. destruct H as [H1 H2].
  split; [| apply IH; exact H2].
  unfold part_key_ltb in H1. destruct (part_key_compare k k'); try discriminate; reflexivity.
Qed.

Definition wf_buckets_b (ax : actx) (bs : bucket_list) : bool :=
  sorted_pkeys_b bs &&
  forallb (fun kv => negb (is_bottom_b (snd kv)) && ts_wf_state_b ax (snd kv)) bs.

Lemma wf_buckets_b_sound : forall ax bs,
  wf_buckets_b ax bs = true -> wf_buckets ax bs.
Proof.
  intros ax bs H. unfold wf_buckets_b in H. apply andb_true_iff in H.
  destruct H as [H1 H2]. split; [apply sorted_pkeys_b_sound; exact H1 |].
  apply Forall_forall. intros kv Hin. rewrite forallb_forall in H2.
  specialize (H2 kv Hin). apply andb_true_iff in H2. destruct H2 as [Hb Ws].
  split.
  - apply negb_true_iff in Hb. apply is_bottom_b_false. exact Hb.
  - apply ts_wf_state_b_sound. exact Ws.
Qed.

Definition wf_pstore_b (ax : actx) (ps : pstore) : bool :=
  wf_buckets_b ax (ps_buckets ps) && ts_wf_alarmset_b (ps_alarms ps).

Definition wf_pflow_b (ax : actx) (pf : pflow) : bool :=
  wf_buckets_b ax (pf_buckets pf) && ts_wf_alarmset_b (pf_alarms pf).

Definition pstore_sanitize (ax : actx) (ps : pstore) : pstore :=
  if wf_pstore_b ax ps then ps else pstore_top.

Definition pflow_sanitize (ax : actx) (pf : pflow) : pflow :=
  if wf_pflow_b ax pf then pf else pflow_top.

Theorem pstore_sanitize_wf : forall ax ps, wf_pstore ax (pstore_sanitize ax ps).
Proof.
  intros ax ps. unfold pstore_sanitize. destruct (wf_pstore_b ax ps) eqn:E.
  - unfold wf_pstore_b in E. apply andb_true_iff in E.
    split; [apply wf_buckets_b_sound | apply ts_wf_alarmset_b_sound]; tauto.
  - apply pstore_top_wf.
Qed.

Theorem pstore_sanitize_sound : forall ax ps c,
  gamma_pstore ax ps c -> gamma_pstore ax (pstore_sanitize ax ps) c.
Proof.
  intros ax ps c G. unfold pstore_sanitize. destruct (wf_pstore_b ax ps); [exact G |].
  apply pstore_top_sound.
Qed.

Theorem pflow_sanitize_wf : forall ax pf, wf_pflow ax (pflow_sanitize ax pf).
Proof.
  intros ax pf. unfold pflow_sanitize. destruct (wf_pflow_b ax pf) eqn:E.
  - unfold wf_pflow_b in E. apply andb_true_iff in E.
    split; [apply wf_buckets_b_sound | apply ts_wf_alarmset_b_sound]; tauto.
  - apply pflow_top_wf.
Qed.

Theorem pflow_sanitize_sound : forall ax pf c,
  gamma_pflow ax pf c -> gamma_pflow ax (pflow_sanitize ax pf) c.
Proof.
  intros ax pf c G. unfold pflow_sanitize. destruct (wf_pflow_b ax pf); [exact G |].
  apply pflow_top_sound.
Qed.
