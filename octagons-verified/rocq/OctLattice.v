From Stdlib Require Import ZArith Lia Bool List.
From HptmapVerified Require Import
  HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptSet.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith.
From OctagonsVerified Require Import OctTypes OctDiamond.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Generic Patricia helpers (reflexivity, narrow, relation maps)  *)
(** ========================================================================= *)

Lemma pt_is_included_refl_any : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool),
  (forall v, val_le v v = true) ->
  forall t, pt_is_included fast_eq val_fast_eq val_le t t = true.
Proof.
  intros V feq vfeq vle Hrefl t.
  induction t as [| k v | p b l IHl r IHr]; unfold pt_is_included, decide_fast_inclusion in *; simpl.
  - destruct (feq Empty Empty); reflexivity.
  - destruct (feq (Leaf k v) (Leaf k v)); [reflexivity |].
    rewrite Z.eqb_refl. destruct (vfeq v v); [reflexivity | apply Hrefl].
  - destruct (feq (Branch p b l r) (Branch p b l r)); [reflexivity |].
    rewrite !Z.eqb_refl; simpl. rewrite IHl, IHr. reflexivity.
Qed.

Lemma pt_equal_refl_any : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_eq : V -> V -> bool),
  (forall v, val_eq v v = true) ->
  forall t, pt_equal fast_eq val_fast_eq val_eq t t = true.
Proof.
  intros V feq vfeq veq Hrefl t.
  induction t as [| k v | p b l IHl r IHr]; unfold pt_equal in *; simpl.
  - destruct (feq Empty Empty); reflexivity.
  - destruct (feq (Leaf k v) (Leaf k v)); [reflexivity |].
    rewrite Z.eqb_refl. destruct (vfeq v v); [reflexivity | apply Hrefl].
  - destruct (feq (Branch p b l r) (Branch p b l r)); [reflexivity |].
    rewrite !Z.eqb_refl; simpl. rewrite IHl, IHr. reflexivity.
Qed.

(** Short-circuiting bottom-propagating pointwise narrow on Patricia trees
    with O(1) skipping of identical subtrees via [fast_eq] and [val_fast_eq]. *)
Section PtNarrow.
  Context {V : Type}.
  Context (intern : ptree V -> ptree V).
  Context (fast_eq : ptree V -> ptree V -> bool).
  Context (val_fast_eq : V -> V -> bool).
  Context (narrow_val : Z -> V -> V -> oct_result V).

  Fixpoint pt_narrow_hc (t1 : ptree V) : ptree V -> oct_result (ptree V) :=
    fix go2 (t2 : ptree V) : oct_result (ptree V) :=
      if fast_eq t1 t2 then OVal t1
      else
        match t1, t2 with
        | Empty, t => OVal t
        | t, Empty => OVal t
        | Leaf k1 v1, Leaf k2 v2 =>
            if Z.eqb k1 k2 then
              if val_fast_eq v1 v2 then OVal (intern (Leaf k1 v1))
              else
                match narrow_val k1 v1 v2 with
                | OBot => OBot
                | OVal v => OVal (intern (Leaf k1 v))
                end
            else OVal (join_ne_hc intern (encode_key k1) t1 (encode_key k2) t2)
        | Leaf k1 v1, Branch p2 b2 l2 r2 =>
            let u1 := encode_key k1 in
            if match_prefix u1 p2 b2 then
              if Z.testbit u1 b2 then
                match go2 r2 with
                | OBot => OBot
                | OVal r' => OVal (mk_branch_hc intern p2 b2 l2 r')
                end
              else
                match go2 l2 with
                | OBot => OBot
                | OVal l' => OVal (mk_branch_hc intern p2 b2 l' r2)
                end
            else OVal (join_ne_hc intern u1 t1 p2 t2)
        | Branch p1 b1 l1 r1, Leaf k2 v2 =>
            let u2 := encode_key k2 in
            if match_prefix u2 p1 b1 then
              if Z.testbit u2 b1 then
                match pt_narrow_hc r1 t2 with
                | OBot => OBot
                | OVal r' => OVal (mk_branch_hc intern p1 b1 l1 r')
                end
              else
                match pt_narrow_hc l1 t2 with
                | OBot => OBot
                | OVal l' => OVal (mk_branch_hc intern p1 b1 l' r1)
                end
            else OVal (join_ne_hc intern p1 t1 u2 t2)
        | Branch p1 b1 l1 r1, Branch p2 b2 l2 r2 =>
            if Z.eqb b1 b2 && Z.eqb p1 p2 then
              match pt_narrow_hc l1 l2, pt_narrow_hc r1 r2 with
              | OVal l', OVal r' => OVal (mk_branch_hc intern p1 b1 l' r')
              | _, _ => OBot
              end
            else if (b2 <? b1) && match_prefix p2 p1 b1 then
              if Z.testbit p2 b1 then
                match pt_narrow_hc r1 t2 with
                | OBot => OBot
                | OVal r' => OVal (mk_branch_hc intern p1 b1 l1 r')
                end
              else
                match pt_narrow_hc l1 t2 with
                | OBot => OBot
                | OVal l' => OVal (mk_branch_hc intern p1 b1 l' r1)
                end
            else if (b1 <? b2) && match_prefix p1 p2 b2 then
              if Z.testbit p1 b2 then
                match go2 r2 with
                | OBot => OBot
                | OVal r' => OVal (mk_branch_hc intern p2 b2 l2 r')
                end
              else
                match go2 l2 with
                | OBot => OBot
                | OVal l' => OVal (mk_branch_hc intern p2 b2 l' r2)
                end
            else OVal (join_ne_hc intern p1 t1 p2 t2)
        end.

  Definition narrow_point_spec (t1 t2 res : ptree V) : Prop :=
    forall k,
      match pt_find k t1, pt_find k t2 with
      | None, None => pt_find k res = None
      | Some v1, None => pt_find k res = Some v1
      | None, Some v2 => pt_find k res = Some v2
      | Some v1, Some v2 =>
          exists v, pt_find k res = Some v /\
            ((v1 = v2 /\ v = v1) \/ narrow_val k v1 v2 = OVal v)
      end.

  Definition narrow_bot_witness (t1 t2 : ptree V) : Prop :=
    exists k v1 v2,
      pt_find k t1 = Some v1 /\ pt_find k t2 = Some v2 /\ narrow_val k v1 v2 = OBot.

  Definition narrow_result_spec (t1 t2 : ptree V) (r : oct_result (ptree V)) : Prop :=
    match r with
    | OVal res => wf_ptree res /\ narrow_point_spec t1 t2 res
    | OBot => narrow_bot_witness t1 t2
    end.

  Lemma narrow_join_ne_spec :
    forall p1 t1 p2 t2,
      (forall x, intern x = x) ->
      wf_ne t1 -> wf_ne t2 ->
      p1 = ne_prefix t1 -> p2 = ne_prefix t2 ->
      p1 <> p2 ->
      ne_bit t1 < branch_bit p1 p2 ->
      ne_bit t2 < branch_bit p1 p2 ->
      narrow_result_spec t1 t2 (OVal (join_ne_hc intern p1 t1 p2 t2)).
  Proof.
    intros p1 t1 p2 t2 Hintern Hne1 Hne2 Hp1 Hp2 Hneq Hb1 Hb2.
    subst p1 p2.
    pose proof (wf_ne_prefix_nonneg _ Hne1) as Hp1nn.
    pose proof (wf_ne_prefix_nonneg _ Hne2) as Hp2nn.
    pose proof (branch_bit_nonneg (ne_prefix t1) (ne_prefix t2)) as Hbbnn.
    assert (Hmp1 : match_prefix (ne_prefix t1) (mask_prefix (ne_prefix t1) (branch_bit (ne_prefix t1) (ne_prefix t2)))
                     (branch_bit (ne_prefix t1) (ne_prefix t2)) = true).
    { unfold match_prefix. apply Z.eqb_refl. }
    assert (Hmp2 : match_prefix (ne_prefix t2) (mask_prefix (ne_prefix t1) (branch_bit (ne_prefix t1) (ne_prefix t2)))
                     (branch_bit (ne_prefix t1) (ne_prefix t2)) = true).
    { unfold match_prefix. rewrite <- mask_prefix_branch_bit_eq by assumption. apply Z.eqb_refl. }
    assert (Hwf : wf_ne (join_ne_hc intern (ne_prefix t1) t1 (ne_prefix t2) t2)).
    { apply wf_join_ne_hc; try assumption; reflexivity. }
    split; [apply wf_some; exact Hwf |].
    intro k.
    rewrite (pt_find_join_ne_hc intern _ t1 _ t2 k Hintern Hwf).
    assert (Hdisj : forall v1 v2, pt_find k t1 = Some v1 -> pt_find k t2 = Some v2 -> Logic.False).
    { intros v1 v2 H1 H2.
      pose proof (mask_prefix_nonneg (ne_prefix t1) (branch_bit (ne_prefix t1) (ne_prefix t2)) Hp1nn Hbbnn) as Hmnn.
      pose proof (mask_prefix_idempotent (ne_prefix t1) (branch_bit (ne_prefix t1) (ne_prefix t2)) Hbbnn) as Hmid.
      pose proof (wf_ne_find_match_prefix_above t1 (mask_prefix (ne_prefix t1) (branch_bit (ne_prefix t1) (ne_prefix t2)))
                    (branch_bit (ne_prefix t1) (ne_prefix t2))
                    Hne1 Hbbnn Hmnn Hmid Hb1 Hmp1 k v1 H1) as [_ Hbit1].
      pose proof (wf_ne_find_match_prefix_above t2 (mask_prefix (ne_prefix t1) (branch_bit (ne_prefix t1) (ne_prefix t2)))
                    (branch_bit (ne_prefix t1) (ne_prefix t2))
                    Hne2 Hbbnn Hmnn Hmid Hb2 Hmp2 k v2 H2) as [_ Hbit2].
      pose proof (branch_bit_diff (ne_prefix t1) (ne_prefix t2) Hp1nn Hp2nn Hneq) as Hdiff.
      congruence. }
    destruct (pt_find k t1) as [v1|] eqn:E1; destruct (pt_find k t2) as [v2|] eqn:E2.
    - exfalso; eapply Hdisj; eauto.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  Lemma narrow_mk_branch_spec :
    forall p b ml mr t1 t2,
      (forall x, intern x = x) ->
      0 <= b -> 0 <= p -> mask_prefix p b = p ->
      wf_ptree ml -> wf_ptree mr ->
      (forall k c, pt_find k ml = Some c ->
         match_prefix (encode_key k) p b = true /\ Z.testbit (encode_key k) b = false) ->
      (forall k c, pt_find k mr = Some c ->
         match_prefix (encode_key k) p b = true /\ Z.testbit (encode_key k) b = true) ->
      (forall k, Z.testbit (encode_key k) b = false ->
         match pt_find k t1, pt_find k t2 with
         | None, None => pt_find k ml = None
         | Some v1, None => pt_find k ml = Some v1
         | None, Some v2 => pt_find k ml = Some v2
         | Some v1, Some v2 =>
             exists v, pt_find k ml = Some v /\
               ((v1 = v2 /\ v = v1) \/ narrow_val k v1 v2 = OVal v)
         end) ->
      (forall k, Z.testbit (encode_key k) b = true ->
         match pt_find k t1, pt_find k t2 with
         | None, None => pt_find k mr = None
         | Some v1, None => pt_find k mr = Some v1
         | None, Some v2 => pt_find k mr = Some v2
         | Some v1, Some v2 =>
             exists v, pt_find k mr = Some v /\
               ((v1 = v2 /\ v = v1) \/ narrow_val k v1 v2 = OVal v)
         end) ->
      narrow_result_spec t1 t2 (OVal (mk_branch_hc intern p b ml mr)).
  Proof.
    intros p b ml mr t1 t2 Hintern Hb Hp Hmp Hwfl Hwfr Hkl Hkr Hfl Hfr.
    split.
    - apply wf_mk_branch_hc; assumption.
    - intro k.
      rewrite pt_find_mk_branch_hc; try assumption.
      + destruct (Z.testbit (encode_key k) b) eqn:Ek; [apply Hfr | apply Hfl]; exact Ek.
      + intros k0 c0 H0. exact (proj2 (Hkl k0 c0 H0)).
      + intros k0 c0 H0. exact (proj2 (Hkr k0 c0 H0)).
  Qed.

  Lemma pt_narrow_hc_spec :
    (forall x, intern x = x) ->
    (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
    (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
    forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
      narrow_result_spec t1 t2 (pt_narrow_hc t1 t2).
  Proof.
    intros Hintern Hfeq Hvfeq t1.
    induction t1 as [| k1 v1 | p1 b1 l1 IHl1 r1 IHr1]; intros t2 Hwf1 Hwf2.
    - assert (Hunf : pt_narrow_hc Empty t2 = if fast_eq Empty t2 then OVal Empty else OVal t2)
        by (destruct t2; reflexivity).
      rewrite Hunf. destruct (fast_eq Empty t2) eqn:E.
      + split; [constructor |]. intro k. rewrite <- (Hfeq Empty t2 E k). reflexivity.
      + split; [exact Hwf2 |]. intro k. destruct (pt_find k t2); reflexivity.
    - induction t2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
      + simpl. destruct (fast_eq (Leaf k1 v1) Empty) eqn:E.
        * split; [exact Hwf1 |]. intro k. rewrite (Hfeq _ _ E k). reflexivity.
        * split; [exact Hwf1 |]. intro k. destruct (pt_find k (Leaf k1 v1)); reflexivity.
      + simpl. destruct (fast_eq (Leaf k1 v1) (Leaf k2 v2)) eqn:E.
        * split; [exact Hwf1 |]. intro k. rewrite <- (Hfeq _ _ E k).
          destruct (pt_find k (Leaf k1 v1)) as [v|]; [exists v; auto | reflexivity].
        * destruct (Z.eqb k1 k2) eqn:Hk.
          -- apply Z.eqb_eq in Hk. subst k2.
             destruct (val_fast_eq v1 v2) eqn:Ev.
             ++ apply Hvfeq in Ev. subst v2. rewrite Hintern.
                split; [exact Hwf1 |]. intro k. unfold pt_find; simpl.
                destruct (Z.eqb k k1); [exists v1; auto | reflexivity].
             ++ destruct (narrow_val k1 v1 v2) as [| v] eqn:Hn.
                ** exists k1, v1, v2. unfold pt_find; simpl. rewrite Z.eqb_refl. auto.
                ** rewrite Hintern. split; [apply wf_some; constructor |].
                   intro k. unfold pt_find; simpl.
                   destruct (Z.eqb k k1) eqn:Ek; [apply Z.eqb_eq in Ek; subst; exists v; auto | reflexivity].
          -- apply Z.eqb_neq in Hk.
             apply narrow_join_ne_spec; try assumption; try constructor; simpl;
               try (intro Heq; apply Hk, encode_key_inj, Heq);
               pose proof (branch_bit_nonneg (encode_key k1) (encode_key k2)); lia.
      + inversion Hwf2 as [| ? Hne2]; subst.
        inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
        simpl. destruct (fast_eq (Leaf k1 v1) (Branch p2 b2 l2 r2)) eqn:E.
        * split; [exact Hwf1 |]. intro k. rewrite <- (Hfeq _ _ E k).
          destruct (pt_find k (Leaf k1 v1)) as [v|]; [exists v; auto | reflexivity].
        * destruct (match_prefix (encode_key k1) p2 b2) eqn:Hmp.
          -- destruct (Z.testbit (encode_key k1) b2) eqn:Hbit.
             ++ fold (pt_narrow_hc (Leaf k1 v1)).
                specialize (IHr2 (wf_some r2 Hwfr2)).
                destruct (pt_narrow_hc (Leaf k1 v1) r2) as [| r'] eqn:Er.
                ** destruct IHr2 as [k [a [b [Ha [Hb Hn]]]]].
                   unfold narrow_result_spec, narrow_bot_witness; exists k, a, b. repeat split; try assumption.
                   unfold pt_find in *; simpl.
                   rewrite (proj2 (wf_ne_find_r _ _ _ _ Hne2 k b Hb)). exact Hb.
                ** destruct IHr2 as [Hwfr' Hfr'].
                   apply narrow_mk_branch_spec; try assumption; [apply wf_some; exact Hwfl2 | | | |].
                   --- intros k c Hc. eapply wf_ne_find_l; eauto.
                   --- intros k c Hc. specialize (Hfr' k).
                       destruct (pt_find k (Leaf k1 v1)) as [a|] eqn:Ha;
                       destruct (pt_find k r2) as [b|] eqn:Hb.
                       +++ eapply wf_ne_find_r; eauto.
                       +++ unfold pt_find in Ha; simpl in Ha.
                           destruct (Z.eqb k k1) eqn:Ek; [apply Z.eqb_eq in Ek; subst; auto | discriminate].
                       +++ eapply wf_ne_find_r; eauto.
                       +++ congruence.
                   --- intros k Ek.
                       assert (Hnone1 : pt_find k (Leaf k1 v1) = None).
                       { unfold pt_find; simpl. destruct (Z.eqb k k1) eqn:Ekk; [apply Z.eqb_eq in Ekk; subst; congruence | reflexivity]. }
                       rewrite Hnone1. unfold pt_find; simpl. rewrite Ek.
                       destruct (pt_find_aux k (encode_key k) l2); reflexivity.
                   --- intros k Ek. specialize (Hfr' k). unfold pt_find in *; simpl. rewrite Ek. exact Hfr'.
             ++ fold (pt_narrow_hc (Leaf k1 v1)).
                specialize (IHl2 (wf_some l2 Hwfl2)).
                destruct (pt_narrow_hc (Leaf k1 v1) l2) as [| l'] eqn:El.
                ** destruct IHl2 as [k [a [b [Ha [Hb Hn]]]]].
                   unfold narrow_result_spec, narrow_bot_witness; exists k, a, b. repeat split; try assumption.
                   unfold pt_find in *; simpl.
                   rewrite (proj2 (wf_ne_find_l _ _ _ _ Hne2 k b Hb)). exact Hb.
                ** destruct IHl2 as [Hwfl' Hfl'].
                   apply narrow_mk_branch_spec; try assumption; [apply wf_some; exact Hwfr2 | | | |].
                   --- intros k c Hc. specialize (Hfl' k).
                       destruct (pt_find k (Leaf k1 v1)) as [a|] eqn:Ha;
                       destruct (pt_find k l2) as [b|] eqn:Hb.
                       +++ eapply wf_ne_find_l; eauto.
                       +++ unfold pt_find in Ha; simpl in Ha.
                           destruct (Z.eqb k k1) eqn:Ek; [apply Z.eqb_eq in Ek; subst; auto | discriminate].
                       +++ eapply wf_ne_find_l; eauto.
                       +++ congruence.
                   --- intros k c Hc. eapply wf_ne_find_r; eauto.
                   --- intros k Ek. specialize (Hfl' k). unfold pt_find in *; simpl. rewrite Ek. exact Hfl'.
                   --- intros k Ek.
                       assert (Hnone1 : pt_find k (Leaf k1 v1) = None).
                       { unfold pt_find; simpl. destruct (Z.eqb k k1) eqn:Ekk; [apply Z.eqb_eq in Ekk; subst; congruence | reflexivity]. }
                       rewrite Hnone1. unfold pt_find; simpl. rewrite Ek.
                       destruct (pt_find_aux k (encode_key k) r2); reflexivity.
          -- assert (Hbb : b2 < branch_bit (encode_key k1) p2).
             { apply branch_bit_gt_of_prefix_mismatch; try assumption; [apply encode_key_nonneg |].
               unfold match_prefix in Hmp. rewrite Hmp2. apply Z.eqb_neq; exact Hmp. }
             apply narrow_join_ne_spec; try assumption; try constructor; simpl; try lia.
             intro Heq. rewrite Heq in Hmp.
             unfold match_prefix in Hmp. rewrite Hmp2, Z.eqb_refl in Hmp. discriminate.
    - inversion Hwf1 as [| ? Hne1]; subst.
      inversion Hne1 as [| ? ? ? ? Hb1 Hp1 Hmp1 Hwfl1 Hwfr1 Hbl1 Hbr1 Hpl1 Hpr1 Htl1 Htr1]; subst.
      induction t2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
      + simpl. destruct (fast_eq (Branch p1 b1 l1 r1) Empty) eqn:E.
        * split; [exact Hwf1 |]. intro k. rewrite (Hfeq _ _ E k). reflexivity.
        * split; [exact Hwf1 |]. intro k. destruct (pt_find k (Branch p1 b1 l1 r1)); reflexivity.
      + simpl. destruct (fast_eq (Branch p1 b1 l1 r1) (Leaf k2 v2)) eqn:E.
        * split; [exact Hwf1 |]. intro k. rewrite <- (Hfeq _ _ E k).
          destruct (pt_find k (Branch p1 b1 l1 r1)) as [v|]; [exists v; auto | reflexivity].
        * destruct (match_prefix (encode_key k2) p1 b1) eqn:Hmp.
          -- destruct (Z.testbit (encode_key k2) b1) eqn:Hbit.
             ++ specialize (IHr1 (Leaf k2 v2) (wf_some r1 Hwfr1) Hwf2).
                destruct (pt_narrow_hc r1 (Leaf k2 v2)) as [| r'] eqn:Er.
                ** destruct IHr1 as [k [a [b [Ha [Hb Hn]]]]].
                   unfold narrow_result_spec, narrow_bot_witness; exists k, a, b. repeat split; try assumption.
                   unfold pt_find in *; simpl.
                   rewrite (proj2 (wf_ne_find_r _ _ _ _ Hne1 k a Ha)). exact Ha.
                ** destruct IHr1 as [Hwfr' Hfr'].
                   apply narrow_mk_branch_spec; try assumption; [apply wf_some; exact Hwfl1 | | | |].
                   --- intros k c Hc. eapply wf_ne_find_l; eauto.
                   --- intros k c Hc. specialize (Hfr' k).
                       destruct (pt_find k r1) as [a|] eqn:Ha;
                       destruct (pt_find k (Leaf k2 v2)) as [b|] eqn:Hb.
                       +++ eapply wf_ne_find_r; eauto.
                       +++ eapply wf_ne_find_r; eauto.
                       +++ unfold pt_find in Hb; simpl in Hb.
                           destruct (Z.eqb k k2) eqn:Ek; [apply Z.eqb_eq in Ek; subst; auto | discriminate].
                       +++ congruence.
                   --- intros k Ek.
                       assert (Hnone2 : pt_find k (Leaf k2 v2) = None).
                       { unfold pt_find; simpl. destruct (Z.eqb k k2) eqn:Ekk; [apply Z.eqb_eq in Ekk; subst; congruence | reflexivity]. }
                       rewrite Hnone2. unfold pt_find; simpl. rewrite Ek.
                       destruct (pt_find_aux k (encode_key k) l1); reflexivity.
                   --- intros k Ek. specialize (Hfr' k). unfold pt_find in *; simpl. rewrite Ek. exact Hfr'.
             ++ specialize (IHl1 (Leaf k2 v2) (wf_some l1 Hwfl1) Hwf2).
                destruct (pt_narrow_hc l1 (Leaf k2 v2)) as [| l'] eqn:El.
                ** destruct IHl1 as [k [a [b [Ha [Hb Hn]]]]].
                   unfold narrow_result_spec, narrow_bot_witness; exists k, a, b. repeat split; try assumption.
                   unfold pt_find in *; simpl.
                   rewrite (proj2 (wf_ne_find_l _ _ _ _ Hne1 k a Ha)). exact Ha.
                ** destruct IHl1 as [Hwfl' Hfl'].
                   apply narrow_mk_branch_spec; try assumption; [apply wf_some; exact Hwfr1 | | | |].
                   --- intros k c Hc. specialize (Hfl' k).
                       destruct (pt_find k l1) as [a|] eqn:Ha;
                       destruct (pt_find k (Leaf k2 v2)) as [b|] eqn:Hb.
                       +++ eapply wf_ne_find_l; eauto.
                       +++ eapply wf_ne_find_l; eauto.
                       +++ unfold pt_find in Hb; simpl in Hb.
                           destruct (Z.eqb k k2) eqn:Ek; [apply Z.eqb_eq in Ek; subst; auto | discriminate].
                       +++ congruence.
                   --- intros k c Hc. eapply wf_ne_find_r; eauto.
                   --- intros k Ek. specialize (Hfl' k). unfold pt_find in *; simpl. rewrite Ek. exact Hfl'.
                   --- intros k Ek.
                       assert (Hnone2 : pt_find k (Leaf k2 v2) = None).
                       { unfold pt_find; simpl. destruct (Z.eqb k k2) eqn:Ekk; [apply Z.eqb_eq in Ekk; subst; congruence | reflexivity]. }
                       rewrite Hnone2. unfold pt_find; simpl. rewrite Ek.
                       destruct (pt_find_aux k (encode_key k) r1); reflexivity.
          -- assert (Hbb : b1 < branch_bit p1 (encode_key k2)).
             { rewrite branch_bit_sym by (assumption || apply encode_key_nonneg).
               apply branch_bit_gt_of_prefix_mismatch; try assumption; [apply encode_key_nonneg |].
               unfold match_prefix in Hmp. rewrite Hmp1. apply Z.eqb_neq; exact Hmp. }
             apply narrow_join_ne_spec; try assumption; try constructor; simpl; try lia.
             intro Heq. rewrite <- Heq in Hmp.
             unfold match_prefix in Hmp. rewrite Hmp1, Z.eqb_refl in Hmp. discriminate.
      + inversion Hwf2 as [| ? Hne2]; subst.
        inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
        simpl. destruct (fast_eq (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)) eqn:E.
        * split; [exact Hwf1 |]. intro k. rewrite <- (Hfeq _ _ E k).
          destruct (pt_find k (Branch p1 b1 l1 r1)) as [v|]; [exists v; auto | reflexivity].
        * destruct (Z.eqb b1 b2 && Z.eqb p1 p2) eqn:Hsame.
          -- apply andb_true_iff in Hsame as [Hb Hp].
             apply Z.eqb_eq in Hb. apply Z.eqb_eq in Hp. subst b2 p2.
             specialize (IHl1 l2 (wf_some l1 Hwfl1) (wf_some l2 Hwfl2)).
             specialize (IHr1 r2 (wf_some r1 Hwfr1) (wf_some r2 Hwfr2)).
             destruct (pt_narrow_hc l1 l2) as [| l'] eqn:El;
             destruct (pt_narrow_hc r1 r2) as [| r'] eqn:Er.
             ++ destruct IHl1 as [k [a [b [Ha [Hb Hn]]]]].
                unfold narrow_result_spec, narrow_bot_witness; exists k, a, b. repeat split; try assumption; unfold pt_find in *; simpl.
                ** rewrite (proj2 (wf_ne_find_l _ _ _ _ Hne1 k a Ha)). exact Ha.
                ** rewrite (proj2 (wf_ne_find_l _ _ _ _ Hne2 k b Hb)). exact Hb.
             ++ destruct IHl1 as [k [a [b [Ha [Hb Hn]]]]].
                unfold narrow_result_spec, narrow_bot_witness; exists k, a, b. repeat split; try assumption; unfold pt_find in *; simpl.
                ** rewrite (proj2 (wf_ne_find_l _ _ _ _ Hne1 k a Ha)). exact Ha.
                ** rewrite (proj2 (wf_ne_find_l _ _ _ _ Hne2 k b Hb)). exact Hb.
             ++ destruct IHr1 as [k [a [b [Ha [Hb Hn]]]]].
                unfold narrow_result_spec, narrow_bot_witness; exists k, a, b. repeat split; try assumption; unfold pt_find in *; simpl.
                ** rewrite (proj2 (wf_ne_find_r _ _ _ _ Hne1 k a Ha)). exact Ha.
                ** rewrite (proj2 (wf_ne_find_r _ _ _ _ Hne2 k b Hb)). exact Hb.
             ++ destruct IHl1 as [Hwfl' Hfl']. destruct IHr1 as [Hwfr' Hfr'].
                apply narrow_mk_branch_spec; try assumption.
                ** intros k c Hc. specialize (Hfl' k).
                   destruct (pt_find k l1) as [a|] eqn:Ha; destruct (pt_find k l2) as [b|] eqn:Hb;
                     try (eapply wf_ne_find_l; [exact Hne1 | exact Ha]);
                     try (eapply wf_ne_find_l; [exact Hne2 | exact Hb]); congruence.
                ** intros k c Hc. specialize (Hfr' k).
                   destruct (pt_find k r1) as [a|] eqn:Ha; destruct (pt_find k r2) as [b|] eqn:Hb;
                     try (eapply wf_ne_find_r; [exact Hne1 | exact Ha]);
                     try (eapply wf_ne_find_r; [exact Hne2 | exact Hb]); congruence.
                ** intros k Ek. specialize (Hfl' k). unfold pt_find in *; simpl. rewrite Ek. exact Hfl'.
                ** intros k Ek. specialize (Hfr' k). unfold pt_find in *; simpl. rewrite Ek. exact Hfr'.
          -- destruct ((b2 <? b1) && match_prefix p2 p1 b1) eqn:H1gt2.
             ++ apply andb_true_iff in H1gt2 as [Hlt Hmp21]. apply Z.ltb_lt in Hlt.
                destruct (Z.testbit p2 b1) eqn:Hbit2.
                ** specialize (IHr1 (Branch p2 b2 l2 r2) (wf_some r1 Hwfr1) Hwf2).
                   destruct (pt_narrow_hc r1 (Branch p2 b2 l2 r2)) as [| r'] eqn:Er.
                   --- destruct IHr1 as [k [a [b [Ha [Hb Hn]]]]].
                       unfold narrow_result_spec, narrow_bot_witness; exists k, a, b. repeat split; try assumption.
                       unfold pt_find in *; simpl.
                       rewrite (proj2 (wf_ne_find_r _ _ _ _ Hne1 k a Ha)). exact Ha.
                   --- destruct IHr1 as [Hwfr' Hfr'].
                       apply narrow_mk_branch_spec; try assumption; [apply wf_some; exact Hwfl1 | | | |].
                       +++ intros k c Hc. eapply wf_ne_find_l; eauto.
                       +++ intros k c Hc. specialize (Hfr' k).
                           destruct (pt_find k r1) as [a|] eqn:Ha;
                           destruct (pt_find k (Branch p2 b2 l2 r2)) as [b|] eqn:Hb;
                             try (eapply wf_ne_find_r; [exact Hne1 | exact Ha]); [| congruence].
                           pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k b Hb) as [Mp Bit].
                           simpl in Bit. rewrite Hbit2 in Bit. split; assumption.
                       +++ intros k Ek.
                           assert (Hnone2 : pt_find k (Branch p2 b2 l2 r2) = None).
                           { destruct (pt_find k (Branch p2 b2 l2 r2)) as [b|] eqn:Hb; [| reflexivity].
                             pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k b Hb) as [_ Bit].
                             simpl in Bit. congruence. }
                           rewrite Hnone2. unfold pt_find; simpl. rewrite Ek.
                           destruct (pt_find_aux k (encode_key k) l1); reflexivity.
                       +++ intros k Ek. specialize (Hfr' k). unfold pt_find in *; simpl. rewrite Ek. exact Hfr'.
                ** specialize (IHl1 (Branch p2 b2 l2 r2) (wf_some l1 Hwfl1) Hwf2).
                   destruct (pt_narrow_hc l1 (Branch p2 b2 l2 r2)) as [| l'] eqn:El.
                   --- destruct IHl1 as [k [a [b [Ha [Hb Hn]]]]].
                       unfold narrow_result_spec, narrow_bot_witness; exists k, a, b. repeat split; try assumption.
                       unfold pt_find in *; simpl.
                       rewrite (proj2 (wf_ne_find_l _ _ _ _ Hne1 k a Ha)). exact Ha.
                   --- destruct IHl1 as [Hwfl' Hfl'].
                       apply narrow_mk_branch_spec; try assumption; [apply wf_some; exact Hwfr1 | | | |].
                       +++ intros k c Hc. specialize (Hfl' k).
                           destruct (pt_find k l1) as [a|] eqn:Ha;
                           destruct (pt_find k (Branch p2 b2 l2 r2)) as [b|] eqn:Hb;
                             try (eapply wf_ne_find_l; [exact Hne1 | exact Ha]); [| congruence].
                           pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k b Hb) as [Mp Bit].
                           simpl in Bit. rewrite Hbit2 in Bit. split; assumption.
                       +++ intros k c Hc. eapply wf_ne_find_r; eauto.
                       +++ intros k Ek. specialize (Hfl' k). unfold pt_find in *; simpl. rewrite Ek. exact Hfl'.
                       +++ intros k Ek.
                           assert (Hnone2 : pt_find k (Branch p2 b2 l2 r2) = None).
                           { destruct (pt_find k (Branch p2 b2 l2 r2)) as [b|] eqn:Hb; [| reflexivity].
                             pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k b Hb) as [_ Bit].
                             simpl in Bit. congruence. }
                           rewrite Hnone2. unfold pt_find; simpl. rewrite Ek.
                           destruct (pt_find_aux k (encode_key k) r1); reflexivity.
             ++ destruct ((b1 <? b2) && match_prefix p1 p2 b2) eqn:H2gt1.
                ** apply andb_true_iff in H2gt1 as [Hlt Hmp12]. apply Z.ltb_lt in Hlt.
                   destruct (Z.testbit p1 b2) eqn:Hbit1.
                   --- change (narrow_result_spec (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)
                                 (match pt_narrow_hc (Branch p1 b1 l1 r1) r2 with
                                  | OBot => OBot
                                  | OVal r' => OVal (mk_branch_hc intern p2 b2 l2 r')
                                  end)).
                       specialize (IHr2 (wf_some r2 Hwfr2)).
                       destruct (pt_narrow_hc (Branch p1 b1 l1 r1) r2) as [| r'] eqn:Er.
                       +++ destruct IHr2 as [k [a [b [Ha [Hb Hn]]]]].
                           unfold narrow_result_spec, narrow_bot_witness; exists k, a, b. repeat split; try assumption.
                           unfold pt_find in *; simpl.
                           rewrite (proj2 (wf_ne_find_r _ _ _ _ Hne2 k b Hb)). exact Hb.
                       +++ destruct IHr2 as [Hwfr' Hfr'].
                           apply narrow_mk_branch_spec; try assumption; [apply wf_some; exact Hwfl2 | | | |].
                           *** intros k c Hc. eapply wf_ne_find_l; eauto.
                           *** intros k c Hc. specialize (Hfr' k).
                               destruct (pt_find k (Branch p1 b1 l1 r1)) as [a|] eqn:Ha;
                               destruct (pt_find k r2) as [b|] eqn:Hb;
                                 try (eapply wf_ne_find_r; [exact Hne2 | exact Hb]); [| congruence].
                               pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k a Ha) as [Mp Bit].
                               simpl in Bit. rewrite Hbit1 in Bit. split; assumption.
                           *** intros k Ek.
                               assert (Hnone1 : pt_find k (Branch p1 b1 l1 r1) = None).
                               { destruct (pt_find k (Branch p1 b1 l1 r1)) as [a|] eqn:Ha; [| reflexivity].
                                 pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k a Ha) as [_ Bit].
                                 simpl in Bit. congruence. }
                               rewrite Hnone1. unfold pt_find; simpl. rewrite Ek.
                               destruct (pt_find_aux k (encode_key k) l2); reflexivity.
                           *** intros k Ek. specialize (Hfr' k). unfold pt_find in *; simpl. rewrite Ek. exact Hfr'.
                   --- change (narrow_result_spec (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)
                                 (match pt_narrow_hc (Branch p1 b1 l1 r1) l2 with
                                  | OBot => OBot
                                  | OVal l' => OVal (mk_branch_hc intern p2 b2 l' r2)
                                  end)).
                       specialize (IHl2 (wf_some l2 Hwfl2)).
                       destruct (pt_narrow_hc (Branch p1 b1 l1 r1) l2) as [| l'] eqn:El.
                       +++ destruct IHl2 as [k [a [b [Ha [Hb Hn]]]]].
                           unfold narrow_result_spec, narrow_bot_witness; exists k, a, b. repeat split; try assumption.
                           unfold pt_find in *; simpl.
                           rewrite (proj2 (wf_ne_find_l _ _ _ _ Hne2 k b Hb)). exact Hb.
                       +++ destruct IHl2 as [Hwfl' Hfl'].
                           apply narrow_mk_branch_spec; try assumption; [apply wf_some; exact Hwfr2 | | | |].
                           *** intros k c Hc. specialize (Hfl' k).
                               destruct (pt_find k (Branch p1 b1 l1 r1)) as [a|] eqn:Ha;
                               destruct (pt_find k l2) as [b|] eqn:Hb;
                                 try (eapply wf_ne_find_l; [exact Hne2 | exact Hb]); [| congruence].
                               pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k a Ha) as [Mp Bit].
                               simpl in Bit. rewrite Hbit1 in Bit. split; assumption.
                           *** intros k c Hc. eapply wf_ne_find_r; eauto.
                           *** intros k Ek. specialize (Hfl' k). unfold pt_find in *; simpl. rewrite Ek. exact Hfl'.
                           *** intros k Ek.
                               assert (Hnone1 : pt_find k (Branch p1 b1 l1 r1) = None).
                               { destruct (pt_find k (Branch p1 b1 l1 r1)) as [a|] eqn:Ha; [| reflexivity].
                                 pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k a Ha) as [_ Bit].
                                 simpl in Bit. congruence. }
                               rewrite Hnone1. unfold pt_find; simpl. rewrite Ek.
                               destruct (pt_find_aux k (encode_key k) r2); reflexivity.
                ** assert (Hdisj_bb : p1 <> p2 /\ b1 < branch_bit p1 p2 /\ b2 < branch_bit p1 p2).
                   { destruct (Z.compare_spec b1 b2) as [Heq | Hlt | Hgt].
                     - subst b2. rewrite Z.eqb_refl in Hsame; simpl in Hsame.
                       apply Z.eqb_neq in Hsame.
                       assert (Hbb : b1 < branch_bit p1 p2).
                       { apply branch_bit_gt_of_prefix_mismatch; try assumption.
                         rewrite Hmp1, Hmp2. exact Hsame. }
                       repeat split; assumption.
                     - assert (Hltb : (b1 <? b2) = true) by (apply Z.ltb_lt; exact Hlt).
                       rewrite Hltb in H2gt1; simpl in H2gt1.
                       assert (Hbb : b2 < branch_bit p1 p2).
                       { apply branch_bit_gt_of_prefix_mismatch; try assumption.
                         unfold match_prefix in H2gt1. rewrite Hmp2. apply Z.eqb_neq; exact H2gt1. }
                       repeat split; try lia.
                       intro Heq. rewrite Heq in H2gt1.
                       unfold match_prefix in H2gt1. rewrite Hmp2, Z.eqb_refl in H2gt1. discriminate.
                     - assert (Hltb : (b2 <? b1) = true) by (apply Z.ltb_lt; exact Hgt).
                       rewrite Hltb in H1gt2; simpl in H1gt2.
                       assert (Hbb : b1 < branch_bit p2 p1).
                       { apply branch_bit_gt_of_prefix_mismatch; try assumption.
                         unfold match_prefix in H1gt2. rewrite Hmp1. apply Z.eqb_neq; exact H1gt2. }
                       rewrite branch_bit_sym in Hbb by assumption.
                       repeat split; try lia.
                       intro Heq. rewrite <- Heq in H1gt2.
                       unfold match_prefix in H1gt2. rewrite Hmp1, Z.eqb_refl in H1gt2. discriminate. }
                   destruct Hdisj_bb as [Hpneq [Hlt1 Hlt2]].
                   apply narrow_join_ne_spec; try assumption; simpl; try assumption; reflexivity.
  Qed.
End PtNarrow.

(** ========================================================================= *)
(** Section 2: Patricia map helpers for [os_octs], [os_rels], [os_deps]       *)
(** ========================================================================= *)

Definition rel_add_edge_hc (h : oct_hc_hooks) (x y : var_id) (rels : rel_map) : rel_map :=
  pt_replace_hc h.(hc_intern_pmap) (fun opt =>
    let s := match opt with None => ps_empty | Some s0 => s0 end in
    Some (ps_add_hc h.(hc_intern_pset) y s)) x rels.

Definition rel_remove_edge_hc (h : oct_hc_hooks) (x y : var_id) (rels : rel_map) : rel_map :=
  pt_replace_hc h.(hc_intern_pmap) (fun opt =>
    match opt with
    | None => None
    | Some s0 =>
        let s' := ps_remove_hc h.(hc_intern_pset) y s0 in
        if ps_is_empty s' then None else Some s'
    end) x rels.

Definition oct_insert_hc (h : oct_hc_hooks) (p : var_pair) (d : diamond) (m : oct_map) : oct_map :=
  pt_replace_hc h.(hc_intern_oct) (fun opt =>
    let row := match opt with None => pt_empty | Some r0 => r0 end in
    Some (pt_add_hc h.(hc_intern_row) p.(vp_snd) d row)) p.(vp_fst) m.

Definition oct_remove_entry_hc (h : oct_hc_hooks) (x y : var_id) (m : oct_map) : oct_map :=
  pt_replace_hc h.(hc_intern_oct) (fun opt =>
    match opt with
    | None => None
    | Some r0 =>
        let r' := pt_remove_hc h.(hc_intern_row) y r0 in
        if pt_is_empty r' then None else Some r'
    end) x m.

Definition rels_from_octs_hc (h : oct_hc_hooks) (octs : oct_map) : rel_map :=
  pt_fold (fun x row acc =>
    pt_fold (fun y _ acc' =>
      rel_add_edge_hc h y x (rel_add_edge_hc h x y acc')) row acc)
    octs pt_empty.

Lemma rel_add_edge_hc_spec : forall h x y rels,
  wf_oct_hc_hooks h ->
  wf_ptree rels ->
  (forall v s, pt_find v rels = Some s -> wf_pset s) ->
  wf_ptree (rel_add_edge_hc h x y rels) /\
  (forall v s, pt_find v (rel_add_edge_hc h x y rels) = Some s -> wf_pset s) /\
  (forall w z,
    ps_mem z (match pt_find w (rel_add_edge_hc h x y rels) with None => ps_empty | Some s => s end) =
    if Z.eqb w x then (Z.eqb z y || ps_mem z (match pt_find w rels with None => ps_empty | Some s => s end))
    else ps_mem z (match pt_find w rels with None => ps_empty | Some s => s end)).
Proof.
  intros h x y rels Hh Hwf Hs.
  destruct Hh as (_ & _ & _ & _ & _ & _ & _ & _ & Hips & _ & Hipm & _).
  unfold rel_add_edge_hc.
  assert (Hwf' : wf_ptree (rel_add_edge_hc h x y rels))
    by (apply wf_pt_replace_hc; assumption).
  assert (Hfind : forall w,
    pt_find w (rel_add_edge_hc h x y rels) =
    if Z.eqb w x then Some (ps_add_hc h.(hc_intern_pset) y (match pt_find x rels with None => ps_empty | Some s0 => s0 end))
    else pt_find w rels).
  { intro w. unfold rel_add_edge_hc. rewrite pt_find_replace_hc by assumption. reflexivity. }
  repeat split; [exact Hwf' | |].
  - intros v s Hf. rewrite Hfind in Hf.
    destruct (Z.eqb v x).
    + inversion Hf; subst.
      destruct (pt_find x rels) as [s0|] eqn:Ex.
      * apply wf_pt_add_hc; [exact Hips | exact (Hs x s0 Ex)].
      * apply wf_pt_add_hc; [exact Hips | constructor].
    + exact (Hs v s Hf).
  - intros w z. rewrite Hfind. destruct (Z.eqb w x) eqn:Ew.
    + apply Z.eqb_eq in Ew. subst w.
      destruct (pt_find x rels) as [s0|] eqn:Ex.
      * unfold ps_mem, ps_add_hc, pt_mem.
        rewrite (pt_find_add_hc _ y tt s0 z Hips (Hs x s0 Ex)).
        destruct (Z.eqb z y); reflexivity.
      * unfold ps_mem, ps_add_hc, pt_mem.
        rewrite (pt_find_add_hc _ y tt ps_empty z Hips wf_empty).
        destruct (Z.eqb z y); reflexivity.
    + reflexivity.
Qed.

Lemma rel_remove_edge_hc_spec : forall h x y rels,
  wf_oct_hc_hooks h ->
  wf_ptree rels ->
  (forall v s, pt_find v rels = Some s -> wf_pset s) ->
  wf_ptree (rel_remove_edge_hc h x y rels) /\
  (forall v s, pt_find v (rel_remove_edge_hc h x y rels) = Some s -> wf_pset s) /\
  (forall w z,
    ps_mem z (match pt_find w (rel_remove_edge_hc h x y rels) with None => ps_empty | Some s => s end) =
    if Z.eqb w x && Z.eqb z y then false
    else ps_mem z (match pt_find w rels with None => ps_empty | Some s => s end)).
Proof.
  intros h x y rels Hh Hwf Hs.
  destruct Hh as (_ & _ & _ & _ & _ & _ & _ & _ & Hips & _ & Hipm & _).
  unfold rel_remove_edge_hc.
  set (f := fun opt : option pset =>
    match opt with
    | None => None
    | Some s0 =>
        let s' := ps_remove_hc h.(hc_intern_pset) y s0 in
        if ps_is_empty s' then None else Some s'
    end).
  assert (Hwf' : wf_ptree (pt_replace_hc h.(hc_intern_pmap) f x rels))
    by (apply wf_pt_replace_hc; assumption).
  assert (Hfind : forall w,
    pt_find w (pt_replace_hc h.(hc_intern_pmap) f x rels) =
    if Z.eqb w x then f (pt_find x rels) else pt_find w rels).
  { intro w. unfold rel_add_edge_hc. rewrite pt_find_replace_hc by assumption. reflexivity. }
  repeat split; [exact Hwf' | |].
  - intros v s Hf. rewrite Hfind in Hf.
    destruct (Z.eqb v x).
    + unfold f in Hf. destruct (pt_find x rels) as [s0|] eqn:Ex; [| discriminate].
      pose proof (wf_pt_remove_hc _ y s0 Hips (Hs x s0 Ex)) as Hwfs'.
      destruct (ps_is_empty (ps_remove_hc h.(hc_intern_pset) y s0)); [discriminate |].
      inversion Hf; subst. exact Hwfs'.
    + exact (Hs v s Hf).
  - intros w z. rewrite Hfind. destruct (Z.eqb w x) eqn:Ew; simpl.
    + apply Z.eqb_eq in Ew. subst w.
      unfold f. destruct (pt_find x rels) as [s0|] eqn:Ex; [| destruct (Z.eqb z y); reflexivity].
      pose proof (wf_pt_remove_hc _ y s0 Hips (Hs x s0 Ex)) as Hwfs'.
      pose proof (fun z0 => pt_find_remove_hc _ y s0 z0 Hips (Hs x s0 Ex)) as Hrm.
      destruct (ps_is_empty (ps_remove_hc h.(hc_intern_pset) y s0)) eqn:Eemp.
      * unfold ps_is_empty in Eemp. rewrite pt_is_empty_iff in Eemp by exact Hwfs'.
        destruct (Z.eqb z y) eqn:Ez; [reflexivity |].
        unfold ps_mem, pt_mem.
        specialize (Hrm z). rewrite Eemp in Hrm. rewrite Ez in Hrm.
        rewrite <- Hrm. reflexivity.
      * unfold ps_mem, ps_remove_hc, pt_mem. rewrite Hrm.
        destruct (Z.eqb z y); reflexivity.
    + reflexivity.
Qed.

Lemma oct_insert_hc_spec : forall h p d m,
  wf_oct_hc_hooks h ->
  wf_ptree m ->
  (forall x r, pt_find x m = Some r -> wf_ptree r /\ r <> Empty) ->
  wf_ptree (oct_insert_hc h p d m) /\
  (forall x r, pt_find x (oct_insert_hc h p d m) = Some r -> wf_ptree r /\ r <> Empty) /\
  (forall q,
    (match pt_find q.(vp_fst) (oct_insert_hc h p d m) with
     | None => None | Some r => pt_find q.(vp_snd) r end) =
    if pair_eqb q p then Some d
    else match pt_find q.(vp_fst) m with None => None | Some r => pt_find q.(vp_snd) r end).
Proof.
  intros h [x y] d m Hh Hwf Hrows.
  destruct Hh as (Hir & _ & _ & Hio & _).
  unfold oct_insert_hc; simpl.
  set (f := fun opt : option oct_row =>
    Some (pt_add_hc h.(hc_intern_row) y d (match opt with None => pt_empty | Some r0 => r0 end))).
  assert (Hwf' : wf_ptree (pt_replace_hc h.(hc_intern_oct) f x m))
    by (apply wf_pt_replace_hc; assumption).
  assert (Hfind : forall w,
    pt_find w (pt_replace_hc h.(hc_intern_oct) f x m) =
    if Z.eqb w x then f (pt_find x m) else pt_find w m).
  { intro w. rewrite pt_find_replace_hc by assumption. reflexivity. }
  split; [exact Hwf' | split].
  - intros x0 r0 Hf. rewrite Hfind in Hf.
    destruct (Z.eqb x0 x).
    + unfold f in Hf. inversion Hf; subst.
      destruct (pt_find x m) as [r_old|] eqn:Ex.
      * destruct (Hrows x r_old Ex) as [Hwfr _].
        split; [apply wf_pt_add_hc; assumption |].
        intro Hemp. pose proof (pt_find_add_hc _ y d r_old y Hir Hwfr) as Hfr'.
        rewrite Hemp, Z.eqb_refl in Hfr'. discriminate.
      * split; [apply wf_pt_add_hc; [exact Hir | constructor] |].
        intro Hemp. pose proof (pt_find_add_hc _ y d pt_empty y Hir wf_empty) as Hfr'.
        rewrite Hemp, Z.eqb_refl in Hfr'. discriminate.
    + exact (Hrows x0 r0 Hf).
  - intros [qx qy]. unfold pair_eqb; simpl. rewrite Hfind.
    destruct (Z.eqb qx x) eqn:Ex; simpl.
    + apply Z.eqb_eq in Ex. subst qx. unfold f.
      destruct (pt_find x m) as [r_old|] eqn:Em.
      * destruct (Hrows x r_old Em) as [Hwfr _].
        exact (pt_find_add_hc _ y d r_old qy Hir Hwfr).
      * exact (pt_find_add_hc _ y d pt_empty qy Hir wf_empty).
    + reflexivity.
Qed.

Lemma oct_remove_entry_hc_spec : forall h x y m,
  wf_oct_hc_hooks h ->
  wf_ptree m ->
  (forall a r, pt_find a m = Some r -> wf_ptree r /\ r <> Empty) ->
  wf_ptree (oct_remove_entry_hc h x y m) /\
  (forall a r, pt_find a (oct_remove_entry_hc h x y m) = Some r -> wf_ptree r /\ r <> Empty) /\
  (forall q,
    (match pt_find q.(vp_fst) (oct_remove_entry_hc h x y m) with
     | None => None | Some r => pt_find q.(vp_snd) r end) =
    if Z.eqb q.(vp_fst) x && Z.eqb q.(vp_snd) y then None
    else match pt_find q.(vp_fst) m with None => None | Some r => pt_find q.(vp_snd) r end).
Proof.
  intros h x y m Hh Hwf Hrows.
  destruct Hh as (Hir & _ & _ & Hio & _).
  unfold oct_remove_entry_hc.
  set (f := fun opt : option oct_row =>
    match opt with
    | None => None
    | Some r0 =>
        let r' := pt_remove_hc h.(hc_intern_row) y r0 in
        if pt_is_empty r' then None else Some r'
    end).
  assert (Hwf' : wf_ptree (pt_replace_hc h.(hc_intern_oct) f x m))
    by (apply wf_pt_replace_hc; assumption).
  assert (Hfind : forall w,
    pt_find w (pt_replace_hc h.(hc_intern_oct) f x m) =
    if Z.eqb w x then f (pt_find x m) else pt_find w m).
  { intro w. rewrite pt_find_replace_hc by assumption. reflexivity. }
  split; [exact Hwf' | split].
  - intros a r Hf. rewrite Hfind in Hf.
    destruct (Z.eqb a x).
    + unfold f in Hf. destruct (pt_find x m) as [r0|] eqn:Ex; [| discriminate].
      destruct (Hrows x r0 Ex) as [Hwfr _].
      pose proof (wf_pt_remove_hc _ y r0 Hir Hwfr) as Hwfr'.
      destruct (pt_is_empty (pt_remove_hc h.(hc_intern_row) y r0)) eqn:Eemp; [discriminate |].
      inversion Hf; subst. split; [exact Hwfr' |].
      intro He. rewrite He in Eemp. discriminate.
    + exact (Hrows a r Hf).
  - intros [qx qy]; simpl. rewrite Hfind.
    destruct (Z.eqb qx x) eqn:Ex; simpl; [| reflexivity].
    apply Z.eqb_eq in Ex. subst qx. unfold f.
    destruct (pt_find x m) as [r0|] eqn:Em; [| destruct (Z.eqb qy y); reflexivity].
    destruct (Hrows x r0 Em) as [Hwfr _].
    pose proof (wf_pt_remove_hc _ y r0 Hir Hwfr) as Hwfr'.
    pose proof (fun q => pt_find_remove_hc _ y r0 q Hir Hwfr) as Hrm.
    destruct (pt_is_empty (pt_remove_hc h.(hc_intern_row) y r0)) eqn:Eemp.
    + rewrite pt_is_empty_iff in Eemp by exact Hwfr'.
      destruct (Z.eqb qy y) eqn:Ey; [reflexivity |].
      specialize (Hrm qy). rewrite Eemp, Ey in Hrm. exact Hrm.
    + rewrite Hrm. destruct (Z.eqb qy y); reflexivity.
Qed.

Lemma rels_from_octs_hc_spec : forall h octs,
  wf_oct_hc_hooks h ->
  wf_ptree octs ->
  (forall x row, pt_find x octs = Some row -> wf_ptree row) ->
  wf_ptree (rels_from_octs_hc h octs) /\
  (forall v s, pt_find v (rels_from_octs_hc h octs) = Some s -> wf_pset s) /\
  (forall x row y d,
    pt_find x octs = Some row ->
    pt_find y row = Some d ->
    ps_mem y (match pt_find x (rels_from_octs_hc h octs) with None => ps_empty | Some s => s end) = true /\
    ps_mem x (match pt_find y (rels_from_octs_hc h octs) with None => ps_empty | Some s => s end) = true).
Proof.
  intros h octs Hh Hwo Hwr.
  unfold rels_from_octs_hc.
  rewrite pt_fold_to_list.
  assert (Hinner : forall x (l : list (var_id * diamond)) acc,
    wf_ptree acc ->
    (forall v s, pt_find v acc = Some s -> wf_pset s) ->
    let res := fold_left (fun a kv => rel_add_edge_hc h (fst kv) x (rel_add_edge_hc h x (fst kv) a)) l acc in
    wf_ptree res /\
    (forall v s, pt_find v res = Some s -> wf_pset s) /\
    (forall w z,
      ps_mem z (match pt_find w acc with None => ps_empty | Some s => s end) = true ->
      ps_mem z (match pt_find w res with None => ps_empty | Some s => s end) = true) /\
    (forall y d, In (y, d) l ->
      ps_mem y (match pt_find x res with None => ps_empty | Some s => s end) = true /\
      ps_mem x (match pt_find y res with None => ps_empty | Some s => s end) = true)).
  { intros x l. induction l as [| [y0 d0] tl IH]; intros acc Hwfa Hsa; simpl.
    - repeat split; try assumption; intros; try assumption; contradiction.
    - pose proof (rel_add_edge_hc_spec h x y0 acc Hh Hwfa Hsa) as [Hwf1 [Hs1 Hm1]].
      pose proof (rel_add_edge_hc_spec h y0 x _ Hh Hwf1 Hs1) as [Hwf2 [Hs2 Hm2]].
      destruct (IH _ Hwf2 Hs2) as [Hwfr [Hsr [Hmono Hmem]]].
      split; [exact Hwfr | split; [exact Hsr | split]].
      + intros w z Hm. apply Hmono. rewrite Hm2.
        assert (H1 : ps_mem z (match pt_find w (rel_add_edge_hc h x y0 acc) with None => ps_empty | Some s => s end) = true).
        { rewrite Hm1. destruct (Z.eqb w x); [rewrite Hm, orb_true_r; reflexivity | exact Hm]. }
        destruct (Z.eqb w y0); [rewrite H1, orb_true_r; reflexivity | exact H1].
      + intros y d [Heq | Hin].
        * inversion Heq; subst y0 d0. split; apply Hmono.
          -- rewrite Hm2.
             assert (H1 : ps_mem y (match pt_find x (rel_add_edge_hc h x y acc) with None => ps_empty | Some s => s end) = true).
             { rewrite Hm1, !Z.eqb_refl. reflexivity. }
             destruct (Z.eqb x y); [rewrite H1, orb_true_r; reflexivity | exact H1].
          -- rewrite Hm2, !Z.eqb_refl. reflexivity.
        * exact (Hmem y d Hin). }
  assert (Houter : forall (l : list (var_id * oct_row)) acc,
    wf_ptree acc ->
    (forall v s, pt_find v acc = Some s -> wf_pset s) ->
    let res := fold_left (fun a xr =>
      pt_fold (fun y _ a' => rel_add_edge_hc h y (fst xr) (rel_add_edge_hc h (fst xr) y a')) (snd xr) a) l acc in
    wf_ptree res /\
    (forall v s, pt_find v res = Some s -> wf_pset s) /\
    (forall w z,
      ps_mem z (match pt_find w acc with None => ps_empty | Some s => s end) = true ->
      ps_mem z (match pt_find w res with None => ps_empty | Some s => s end) = true) /\
    (forall x row y d, In (x, row) l -> In (y, d) (pt_to_list row) ->
      ps_mem y (match pt_find x res with None => ps_empty | Some s => s end) = true /\
      ps_mem x (match pt_find y res with None => ps_empty | Some s => s end) = true)).
  { induction l as [| [x0 r0] tl IH]; intros acc Hwfa Hsa; simpl.
    - repeat split; try assumption; intros; try assumption; contradiction.
    - rewrite pt_fold_to_list.
      destruct (Hinner x0 (pt_to_list r0) acc Hwfa Hsa) as [Hwf1 [Hs1 [Hm1 Hmem1]]].
      destruct (IH _ Hwf1 Hs1) as [Hwfr [Hsr [Hm2 Hmem2]]].
      split; [exact Hwfr | split; [exact Hsr | split]].
      + intros w z Hm. apply Hm2, Hm1, Hm.
      + intros x row y d [Heq | Hin] Hiny.
        * inversion Heq; subst x0 r0.
          destruct (Hmem1 y d Hiny) as [Ha Hb].
          split; apply Hm2; assumption.
        * exact (Hmem2 x row y d Hin Hiny). }
  destruct (Houter (pt_to_list octs) pt_empty wf_empty (fun v s H => ltac:(discriminate)))
    as [Hwfr [Hsr [_ Hmem]]].
  split; [exact Hwfr | split; [exact Hsr |]].
  intros x row y d Hx Hy.
  apply Hmem with (row := row) (d := d).
  - rewrite pt_to_list_In_iff by exact Hwo. exact Hx.
  - rewrite pt_to_list_In_iff by (exact (Hwr x row Hx)). exact Hy.
Qed.

(** ========================================================================= *)
(** Section 3: State operations (parametric [*_hc] + default pure wrappers)   *)
(** ========================================================================= *)

Definition oct_top : oct_state :=
  mk_oct_state pt_empty pt_empty pt_empty pt_empty.

Definition oct_is_top (st : oct_state) : bool :=
  pt_is_empty st.(os_octs) && pt_is_empty st.(os_itvs).

Definition oct_set_interval_hc (h : oct_hc_hooks) (v : var_id) (ov : oct_val) (st : oct_state)
  : oct_state :=
  let itvs' :=
    if ov_is_top ov then pt_remove_hc h.(hc_intern_itv) v st.(os_itvs)
    else pt_add_hc h.(hc_intern_itv) v ov st.(os_itvs)
  in
  mk_oct_state st.(os_octs) itvs' st.(os_rels) st.(os_deps).

Definition oct_set_interval (v : var_id) (ov : oct_val) (st : oct_state) : oct_state :=
  oct_set_interval_hc oct_hc_default v ov st.

Definition oct_narrow_interval_hc (h : oct_hc_hooks) (v : var_id) (ov : oct_val) (st : oct_state)
  : oct_result oct_state :=
  match itv_find v st with
  | None => OVal (oct_set_interval_hc h v ov st)
  | Some ov0 =>
      if h.(hc_val_eq_ov) ov0 ov then OVal st
      else
        match ov_narrow ov0 ov with
        | OBot => OBot
        | OVal ov' => OVal (oct_set_interval_hc h v ov' st)
        end
  end.

Definition oct_narrow_interval (v : var_id) (ov : oct_val) (st : oct_state)
  : oct_result oct_state :=
  oct_narrow_interval_hc oct_hc_default v ov st.

Definition oct_set_deps_hc (h : oct_hc_hooks) (v : var_id) (zs : list zone_id) (st : oct_state)
  : oct_state :=
  let s := ps_of_list_hc h.(hc_intern_pset) zs in
  let deps' :=
    if ps_is_empty s then pt_remove_hc h.(hc_intern_pmap) v st.(os_deps)
    else pt_add_hc h.(hc_intern_pmap) v s st.(os_deps)
  in
  mk_oct_state st.(os_octs) st.(os_itvs) st.(os_rels) deps'.

Definition oct_set_deps (v : var_id) (zs : list zone_id) (st : oct_state) : oct_state :=
  oct_set_deps_hc oct_hc_default v zs st.

Definition oct_add_diamond_nosat_hc (h : oct_hc_hooks) (p : var_pair) (d : diamond)
  (st : oct_state) : oct_result oct_state :=
  if diamond_is_top d then OVal st
  else
    match oct_find p st with
    | None =>
        let octs' := oct_insert_hc h p d st.(os_octs) in
        let rels1 := rel_add_edge_hc h p.(vp_fst) p.(vp_snd) st.(os_rels) in
        let rels2 := rel_add_edge_hc h p.(vp_snd) p.(vp_fst) rels1 in
        OVal (mk_oct_state octs' st.(os_itvs) rels2 st.(os_deps))
    | Some d0 =>
        if h.(hc_val_eq_diam) d0 d then OVal st
        else
          match diamond_narrow d0 d with
          | OBot => OBot
          | OVal d' =>
              let octs' := oct_insert_hc h p d' st.(os_octs) in
              let rels1 := rel_add_edge_hc h p.(vp_fst) p.(vp_snd) st.(os_rels) in
              let rels2 := rel_add_edge_hc h p.(vp_snd) p.(vp_fst) rels1 in
              OVal (mk_oct_state octs' st.(os_itvs) rels2 st.(os_deps))
          end
    end.

Definition oct_add_diamond_nosat (p : var_pair) (d : diamond) (st : oct_state)
  : oct_result oct_state :=
  oct_add_diamond_nosat_hc oct_hc_default p d st.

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

Fixpoint oct_saturate_list_hc (h : oct_hc_hooks) (src : var_id) (d_src_mid : diamond)
  (adj : list (var_id * diamond)) (st : oct_state) : oct_result oct_state :=
  match adj with
  | [] => OVal st
  | (z, d_mid_z) :: rest =>
      match make_pair src z with
      | None => oct_saturate_list_hc h src d_src_mid rest st
      | Some (p, sw) =>
          if var_kind_eqb (diamond_kind d_src_mid) (diamond_kind d_mid_z) then
            match diamond_transitive d_src_mid d_mid_z with
            | OBot => OBot
            | OVal d_src_z =>
                match oct_add_diamond_nosat_hc h p (diamond_swap sw d_src_z) st with
                | OBot => OBot
                | OVal st' => oct_saturate_list_hc h src d_src_mid rest st'
                end
            end
          else
            oct_saturate_list_hc h src d_src_mid rest st
      end
  end.

Definition oct_add_diamond_hc (h : oct_hc_hooks) (saturate : bool) (x y : var_id)
  (d : diamond) (st : oct_state) : oct_result oct_state :=
  match make_pair x y with
  | None => OVal st
  | Some (p, sw) =>
      match oct_add_diamond_nosat_hc h p (diamond_swap sw d) st with
      | OBot => OBot
      | OVal st1 =>
          if saturate then
            let adj_y := oct_related_diamonds y st1 in
            match oct_saturate_list_hc h x d adj_y st1 with
            | OBot => OBot
            | OVal st2 =>
                let adj_x := oct_related_diamonds x st2 in
                oct_saturate_list_hc h y (diamond_swap true d) adj_x st2
            end
          else OVal st1
      end
  end.

Definition oct_add_diamond (saturate : bool) (x y : var_id) (d : diamond) (st : oct_state)
  : oct_result oct_state :=
  oct_add_diamond_hc oct_hc_default saturate x y d st.

Definition oct_add_hc (h : oct_hc_hooks) (saturate : bool) (x y : var_id)
  (op : operation) (v : oct_val) (st : oct_state) : oct_result oct_state :=
  oct_add_diamond_hc h saturate x y (diamond_make op v) st.

Definition oct_add (saturate : bool) (x y : var_id) (op : operation) (v : oct_val)
  (st : oct_state) : oct_result oct_state :=
  oct_add_hc oct_hc_default saturate x y op v st.

(** ========================================================================= *)
(** Section 4: Lattice operations ([is_included], [join], [widen], [narrow])  *)
(** ========================================================================= *)

Definition diamond_le_refl (d2 d1 : diamond) : bool :=
  diamond_is_included d1 d2 || diamond_eqb d1 d2.

Definition ov_le_refl (v2 v1 : oct_val) : bool :=
  ov_is_included v1 v2 || ov_eqb v1 v2.

Definition oct_row_included_hc (h : oct_hc_hooks) (row2 row1 : oct_row) : bool :=
  pt_is_included h.(hc_fast_eq_row) h.(hc_val_eq_diam) diamond_le_refl row2 row1.

Definition oct_is_included_hc (h : oct_hc_hooks) (st1 st2 : oct_state) : bool :=
  pt_is_included h.(hc_fast_eq_oct) h.(hc_fast_eq_row) (oct_row_included_hc h) st2.(os_octs) st1.(os_octs) &&
  pt_is_included h.(hc_fast_eq_itv) h.(hc_val_eq_ov) ov_le_refl st2.(os_itvs) st1.(os_itvs).

Definition oct_is_included (st1 st2 : oct_state) : bool :=
  oct_is_included_hc oct_hc_default st1 st2.

Definition infer_diamond_opt (p : var_pair) (st : oct_state) : option diamond :=
  match itv_find p.(vp_fst) st, itv_find p.(vp_snd) st with
  | Some v1, Some v2 =>
      if var_kind_eqb (ov_kind v1) (ov_kind v2) then
        Some (diamond_from_intervals v1 v2)
      else None
  | _, _ => None
  end.

Definition infer_row_with_other_hc (h : oct_hc_hooks)
    (comb : diamond -> diamond -> diamond)
    (from_left : bool) (other : oct_state) (x : var_id) (row : oct_row) : oct_row :=
  match itv_find x other with
  | None => pt_empty
  | Some vx =>
      pt_filter_map_hc h.(hc_intern_row) (fun y d =>
        match itv_find y other with
        | None => None
        | Some vy =>
            if var_kind_eqb (ov_kind vx) (ov_kind vy) then
              let d_inf := diamond_from_intervals vx vy in
              if var_kind_eqb (diamond_kind d) (diamond_kind d_inf) then
                let d' := if from_left then comb d d_inf else comb d_inf d in
                if diamond_is_top d' then None else Some d'
              else None
            else None
        end) row
  end.

Definition infer_octs_with_other_hc (h : oct_hc_hooks)
    (comb : diamond -> diamond -> diamond)
    (from_left : bool) (other : oct_state) (m : oct_map) : oct_map :=
  pt_filter_map_hc h.(hc_intern_oct) (fun x row =>
    let r := infer_row_with_other_hc h comb from_left other x row in
    if pt_is_empty r then None else Some r) m.

Definition oct_diamond_comb_opt (h : oct_hc_hooks)
    (comb : diamond -> diamond -> diamond) (d1 d2 : diamond) : option diamond :=
  if h.(hc_val_eq_diam) d1 d2 then Some d1
  else if diamond_eqb d1 d2 then Some d1
  else if var_kind_eqb (diamond_kind d1) (diamond_kind d2) then
    let d := comb d1 d2 in
    if diamond_is_top d then None else Some d
  else None.

Definition merge_row_join_like_hc (h : oct_hc_hooks)
    (comb : diamond -> diamond -> diamond)
    (infer_itvs : bool) (st1 st2 : oct_state) (x : var_id)
    (row1 row2 : oct_row) : option oct_row :=
  if h.(hc_fast_eq_row) row1 row2 then Some row1
  else if pt_equal h.(hc_fast_eq_row) h.(hc_val_eq_diam) diamond_eqb row1 row2 then Some row1
  else
    let r :=
      pt_generic_merge_hc h.(hc_intern_row)
        (fun a b => if h.(hc_fast_eq_row) a b then Some a else None)
        (fun a => if infer_itvs then infer_row_with_other_hc h comb true st2 x a else Empty)
        (fun b => if infer_itvs then infer_row_with_other_hc h comb false st1 x b else Empty)
        (fun _ d1 d2 => oct_diamond_comb_opt h comb d1 d2)
        row1 row2
    in
    if pt_is_empty r then None else Some r.

Definition merge_octs_join_like_hc (h : oct_hc_hooks)
    (comb : diamond -> diamond -> diamond)
    (infer_itvs : bool) (st1 st2 : oct_state) : oct_map :=
  pt_generic_merge_hc h.(hc_intern_oct)
    (fun a b => if h.(hc_fast_eq_oct) a b then Some a else None)
    (fun a => if infer_itvs then infer_octs_with_other_hc h comb true st2 a else Empty)
    (fun b => if infer_itvs then infer_octs_with_other_hc h comb false st1 b else Empty)
    (fun x row1 row2 => merge_row_join_like_hc h comb infer_itvs st1 st2 x row1 row2)
    st1.(os_octs) st2.(os_octs).

Definition oct_ov_comb_opt (h : oct_hc_hooks)
    (comb : oct_val -> oct_val -> oct_val) (v1 v2 : oct_val) : option oct_val :=
  if h.(hc_val_eq_ov) v1 v2 then Some v1
  else if ov_eqb v1 v2 then Some v1
  else if var_kind_eqb (ov_kind v1) (ov_kind v2) then
    let ov := comb v1 v2 in
    if ov_is_top ov then None else Some ov
  else None.

Definition merge_itvs_join_like_hc (h : oct_hc_hooks)
    (comb : oct_val -> oct_val -> oct_val) (m1 m2 : itv_map) : itv_map :=
  pt_inter_hc h.(hc_intern_itv) h.(hc_fast_eq_itv) h.(hc_val_eq_ov)
    (fun _ v1 v2 => oct_ov_comb_opt h comb v1 v2) m1 m2.

Definition dep_union_hc (h : oct_hc_hooks) (d1 d2 : dep_map) : dep_map :=
  pt_widen_hc h.(hc_intern_pmap) h.(hc_fast_eq_pmap) (fun _ _ => false)
    (fun _ s1 s2 =>
       if h.(hc_fast_eq_pset) s1 s2 then s1
       else ps_union_hc h.(hc_intern_pset) h.(hc_fast_eq_pset) s1 s2)
    d1 d2.

Definition oct_join_hc (h : oct_hc_hooks) (infer_itvs : bool) (st1 st2 : oct_state) : oct_state :=
  let octs := merge_octs_join_like_hc h diamond_join infer_itvs st1 st2 in
  let itvs := merge_itvs_join_like_hc h ov_join st1.(os_itvs) st2.(os_itvs) in
  let rels :=
    if h.(hc_fast_eq_oct) octs st1.(os_octs) then st1.(os_rels)
    else if h.(hc_fast_eq_oct) octs st2.(os_octs) then st2.(os_rels)
    else rels_from_octs_hc h octs in
  let deps := dep_union_hc h st1.(os_deps) st2.(os_deps) in
  mk_oct_state octs itvs rels deps.

Definition oct_join (infer_itvs : bool) (st1 st2 : oct_state) : oct_state :=
  oct_join_hc oct_hc_default infer_itvs st1 st2.

Definition oct_widen_hc (h : oct_hc_hooks) (infer_itvs : bool) (hints : list Z)
  (st1 st2 : oct_state) : oct_state :=
  let octs := merge_octs_join_like_hc h (diamond_widen hints) infer_itvs st1 st2 in
  let itvs := merge_itvs_join_like_hc h (ov_widen hints) st1.(os_itvs) st2.(os_itvs) in
  let rels :=
    if h.(hc_fast_eq_oct) octs st1.(os_octs) then st1.(os_rels)
    else if h.(hc_fast_eq_oct) octs st2.(os_octs) then st2.(os_rels)
    else rels_from_octs_hc h octs in
  let deps := dep_union_hc h st1.(os_deps) st2.(os_deps) in
  mk_oct_state octs itvs rels deps.

Definition oct_widen (infer_itvs : bool) (hints : list Z) (st1 st2 : oct_state) : oct_state :=
  oct_widen_hc oct_hc_default infer_itvs hints st1 st2.

Definition merge_octs_narrow_hc (h : oct_hc_hooks) (m1 m2 : oct_map) : oct_result oct_map :=
  pt_narrow_hc h.(hc_intern_oct) h.(hc_fast_eq_oct) (fun _ _ => false)
    (fun _ r1 r2 =>
       pt_narrow_hc h.(hc_intern_row) h.(hc_fast_eq_row) h.(hc_val_eq_diam)
         (fun _ d1 d2 => diamond_narrow d1 d2) r1 r2)
    m1 m2.

Definition merge_itvs_narrow_hc (h : oct_hc_hooks) (m1 m2 : itv_map) : oct_result itv_map :=
  pt_narrow_hc h.(hc_intern_itv) h.(hc_fast_eq_itv) h.(hc_val_eq_ov)
    (fun _ v1 v2 => ov_narrow v1 v2) m1 m2.

Definition oct_narrow_hc (h : oct_hc_hooks) (st1 st2 : oct_state) : oct_result oct_state :=
  match merge_octs_narrow_hc h st1.(os_octs) st2.(os_octs),
        merge_itvs_narrow_hc h st1.(os_itvs) st2.(os_itvs) with
  | OVal octs, OVal itvs =>
      let rels :=
        if h.(hc_fast_eq_oct) octs st1.(os_octs) then st1.(os_rels)
        else if h.(hc_fast_eq_oct) octs st2.(os_octs) then st2.(os_rels)
        else rels_from_octs_hc h octs in
      OVal (mk_oct_state octs itvs rels (dep_union_hc h st1.(os_deps) st2.(os_deps)))
  | _, _ => OBot
  end.

Definition oct_narrow (st1 st2 : oct_state) : oct_result oct_state :=
  oct_narrow_hc oct_hc_default st1 st2.

(** ========================================================================= *)
(** Section 5: Incremental O(deg(x) log N) invalidation operations            *)
(** ========================================================================= *)

Definition oct_forget_var_hc (h : oct_hc_hooks) (x : var_id) (st : oct_state) : oct_state :=
  let adj := rel_find_set x st in
  let octs0 := pt_remove_hc h.(hc_intern_oct) x st.(os_octs) in
  let octs' :=
    ps_fold (fun y acc =>
      if Z.ltb y x then oct_remove_entry_hc h y x acc else acc) adj octs0 in
  let rels0 := pt_remove_hc h.(hc_intern_pmap) x st.(os_rels) in
  let rels' := ps_fold (fun y acc => rel_remove_edge_hc h y x acc) adj rels0 in
  let itvs' := pt_remove_hc h.(hc_intern_itv) x st.(os_itvs) in
  let deps' := pt_remove_hc h.(hc_intern_pmap) x st.(os_deps) in
  mk_oct_state octs' itvs' rels' deps'.

Definition oct_forget_var (x : var_id) (st : oct_state) : oct_state :=
  oct_forget_var_hc oct_hc_default x st.

Definition oct_kill_zone_hc (h : oct_hc_hooks) (z : zone_id) (st : oct_state) : oct_state :=
  if pt_is_empty st.(os_deps) then st
  else
    let to_kill :=
      pt_fold (fun v zs acc => if ps_mem z zs then v :: acc else acc) st.(os_deps) [] in
    fold_left (fun acc v => oct_forget_var_hc h v acc) to_kill st.

Definition oct_kill_zone (z : zone_id) (st : oct_state) : oct_state :=
  oct_kill_zone_hc oct_hc_default z st.

Definition oct_kill_zones_hc (h : oct_hc_hooks) (zs : list zone_id) (st : oct_state) : oct_state :=
  if pt_is_empty st.(os_deps) then st
  else fold_left (fun s z => oct_kill_zone_hc h z s) zs st.

Definition oct_kill_zones (zs : list zone_id) (st : oct_state) : oct_state :=
  oct_kill_zones_hc oct_hc_default zs st.

(** ========================================================================= *)
(** Section 6: WF & Soundness Proofs: [oct_top], intervals, deps, add         *)
(** ========================================================================= *)

Theorem oct_top_wf : wf_oct oct_top.
Proof.
  unfold wf_oct, oct_top; simpl.
  repeat split; try constructor; intros; discriminate.
Qed.

Theorem oct_top_sound : forall e, gamma_oct oct_top e.
Proof.
  intros e. split; intros ? ? H; discriminate.
Qed.

Lemma itv_find_set_interval_hc : forall h v ov st w,
  wf_oct_hc_hooks h ->
  wf_oct st ->
  itv_find w (oct_set_interval_hc h v ov st) =
  if Z.eqb w v then (if ov_is_top ov then None else Some ov)
  else itv_find w st.
Proof.
  intros h v ov st w Hh (_ & _ & Hwi & _).
  destruct Hh as (_ & _ & _ & _ & _ & Hii & _).
  unfold oct_set_interval_hc, itv_find; simpl.
  destruct (ov_is_top ov).
  - exact (pt_find_remove_hc _ v st.(os_itvs) w Hii Hwi).
  - exact (pt_find_add_hc _ v ov st.(os_itvs) w Hii Hwi).
Qed.

Theorem oct_set_interval_hc_wf : forall h v ov st,
  wf_oct_hc_hooks h -> wf_oct st -> wf_oct_val ov ->
  wf_oct (oct_set_interval_hc h v ov st).
Proof.
  intros h v ov st Hh Hwf Hov.
  destruct Hwf as (Hwo & Ho & Hwi & Hi & Hwr & Hr & Hwd & Hd).
  destruct Hh as (_ & _ & _ & _ & _ & Hii & _).
  unfold oct_set_interval_hc, wf_oct, rel_find_set in *; destruct (ov_is_top ov); cbv zeta iota; cbn [os_octs os_itvs os_rels os_deps] in *.
  - pose proof (wf_pt_remove_hc h.(hc_intern_itv) v st.(os_itvs) Hii Hwi) as Hwi'.
    repeat (try assumption; split).
    intros w ow Hf. rewrite (pt_find_remove_hc h.(hc_intern_itv) v st.(os_itvs) w Hii Hwi) in Hf.
    destruct (Z.eqb w v); [discriminate | exact (Hi w ow Hf)].
  - pose proof (wf_pt_add_hc h.(hc_intern_itv) v ov st.(os_itvs) Hii Hwi) as Hwi'.
    repeat (try assumption; split).
    intros w ow Hf. rewrite (pt_find_add_hc h.(hc_intern_itv) v ov st.(os_itvs) w Hii Hwi) in Hf.
    destruct (Z.eqb w v); [inversion Hf; subst; exact Hov | exact (Hi w ow Hf)].
Qed.

Theorem oct_set_interval_wf : forall v ov st,
  wf_oct st -> wf_oct_val ov -> wf_oct (oct_set_interval v ov st).
Proof.
  intros v ov st. exact (oct_set_interval_hc_wf oct_hc_default v ov st oct_hc_default_wf).
Qed.

Theorem oct_set_interval_hc_sound : forall h v ov st e,
  wf_oct_hc_hooks h -> wf_oct st ->
  gamma_oct st e ->
  gamma_oct_val ov (e v) ->
  gamma_oct (oct_set_interval_hc h v ov st) e.
Proof.
  intros h v ov st e Hh Hwf [Ho Hi] Hov.
  split; [exact Ho |].
  intros w ow Hf.
  rewrite itv_find_set_interval_hc in Hf by assumption.
  destruct (Z.eqb_spec w v) as [-> | Hneq].
  - destruct (ov_is_top ov); [discriminate | inversion Hf; subst; exact Hov].
  - exact (Hi w ow Hf).
Qed.

Theorem oct_set_interval_sound : forall v ov st e,
  wf_oct st ->
  gamma_oct st e ->
  gamma_oct_val ov (e v) ->
  gamma_oct (oct_set_interval v ov st) e.
Proof.
  intros v ov st e. exact (oct_set_interval_hc_sound oct_hc_default v ov st e oct_hc_default_wf).
Qed.

Theorem oct_narrow_interval_hc_wf : forall h v ov st st',
  wf_oct_hc_hooks h -> wf_oct st -> wf_oct_val ov ->
  oct_narrow_interval_hc h v ov st = OVal st' ->
  wf_oct st'.
Proof.
  intros h v ov st st' Hh Hwf Hov Heq.
  unfold oct_narrow_interval_hc in Heq.
  destruct (itv_find v st) as [ov0 |] eqn:Hf.
  - destruct (h.(hc_val_eq_ov) ov0 ov); [inversion Heq; subst; exact Hwf |].
    destruct (ov_narrow ov0 ov) as [| ov'] eqn:Hn; [discriminate |].
    inversion Heq; subst.
    apply oct_set_interval_hc_wf; [exact Hh | exact Hwf |].
    eapply ov_narrow_wf; [exact (wf_oct_itv_inv st v ov0 Hwf Hf) | exact Hov | exact Hn].
  - inversion Heq; subst. apply oct_set_interval_hc_wf; assumption.
Qed.

Theorem oct_narrow_interval_wf : forall v ov st st',
  wf_oct st -> wf_oct_val ov ->
  oct_narrow_interval v ov st = OVal st' ->
  wf_oct st'.
Proof.
  intros v ov st st'. exact (oct_narrow_interval_hc_wf oct_hc_default v ov st st' oct_hc_default_wf).
Qed.

Theorem oct_narrow_interval_hc_sound_int : forall h v t st e x,
  wf_oct_hc_hooks h -> wf_oct st -> int_only_oct st ->
  IvalSpec.wf t ->
  e v = CVInt x ->
  gamma_oct st e ->
  gamma_oct_val (OVInt t) (e v) ->
  exists st', oct_narrow_interval_hc h v (OVInt t) st = OVal st' /\ gamma_oct st' e.
Proof.
  intros h v t st e x Hh Hwf [_ Hint_i] Ht Hev Hg Hov.
  unfold oct_narrow_interval_hc.
  destruct (itv_find v st) as [ov0 |] eqn:Hf.
  - destruct (h.(hc_val_eq_ov) ov0 (OVInt t)); [exists st; auto |].
    pose proof (wf_oct_itv_inv st v ov0 Hwf Hf) as Hif.
    pose proof (Hint_i v ov0 Hf) as Hk0.
    destruct ov0 as [t0 | f0]; [| discriminate].
    destruct Hg as [Ho Hi].
    pose proof (Hi v (OVInt t0) Hf) as Hg0.
    rewrite Hev in Hg0, Hov.
    pose proof (ov_narrow_sound_int t0 t Hif Ht x Hg0 Hov) as [ov' [Hn Hgov']].
    rewrite Hn. eexists; split; [reflexivity |].
    apply oct_set_interval_hc_sound; [exact Hh | exact Hwf | split; assumption | rewrite Hev; exact Hgov'].
  - eexists; split; [reflexivity | apply oct_set_interval_hc_sound; assumption].
Qed.

Theorem oct_narrow_interval_sound_int : forall v t st e x,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf t ->
  e v = CVInt x ->
  gamma_oct st e ->
  gamma_oct_val (OVInt t) (e v) ->
  exists st', oct_narrow_interval v (OVInt t) st = OVal st' /\ gamma_oct st' e.
Proof.
  intros v t st e x. exact (oct_narrow_interval_hc_sound_int oct_hc_default v t st e x oct_hc_default_wf).
Qed.

Theorem oct_narrow_interval_hc_sound : forall h v ov st e,
  wf_oct_hc_hooks h -> wf_oct st -> wf_oct_val ov ->
  gamma_oct st e ->
  gamma_oct_val ov (e v) ->
  exists st', oct_narrow_interval_hc h v ov st = OVal st' /\ gamma_oct st' e.
Proof.
  intros h v ov st e Hh Hwf Hov Hg Hgov.
  unfold oct_narrow_interval_hc.
  destruct (itv_find v st) as [ov0 |] eqn:Hf.
  - destruct (h.(hc_val_eq_ov) ov0 ov); [exists st; auto |].
    pose proof (wf_oct_itv_inv st v ov0 Hwf Hf) as Hif.
    destruct Hg as [Ho Hi].
    pose proof (Hi v ov0 Hf) as Hg0.
    pose proof (ov_narrow_sound ov0 ov Hif Hov (e v) Hg0 Hgov) as [ov' [Hn Hgov']].
    rewrite Hn. eexists; split; [reflexivity |].
    apply oct_set_interval_hc_sound; [exact Hh | exact Hwf | split; assumption | exact Hgov'].
  - eexists; split; [reflexivity | apply oct_set_interval_hc_sound; assumption].
Qed.

Theorem oct_narrow_interval_sound : forall v ov st e,
  wf_oct st -> wf_oct_val ov ->
  gamma_oct st e ->
  gamma_oct_val ov (e v) ->
  exists st', oct_narrow_interval v ov st = OVal st' /\ gamma_oct st' e.
Proof.
  intros v ov st e. exact (oct_narrow_interval_hc_sound oct_hc_default v ov st e oct_hc_default_wf).
Qed.

Theorem oct_set_deps_hc_wf : forall h v zs st,
  wf_oct_hc_hooks h -> wf_oct st -> wf_oct (oct_set_deps_hc h v zs st).
Proof.
  intros h v zs st Hh (Hwo & Ho & Hwi & Hi & Hwr & Hr & Hwd & Hd).
  destruct Hh as (_ & _ & _ & _ & _ & _ & _ & _ & Hips & _ & Hipm & _).
  unfold oct_set_deps_hc, wf_oct, rel_find_set in *; cbn [os_octs os_itvs os_rels os_deps] in *.
  assert (Hws : wf_pset (ps_of_list_hc h.(hc_intern_pset) zs)).
  { induction zs as [| z0 tl IH]; simpl; [constructor | apply wf_pt_add_hc; assumption]. }
  destruct (ps_is_empty (ps_of_list_hc h.(hc_intern_pset) zs)); cbv zeta iota; cbn [os_octs os_itvs os_rels os_deps] in *.
  - pose proof (wf_pt_remove_hc h.(hc_intern_pmap) v st.(os_deps) Hipm Hwd) as Hwd'.
    repeat (try assumption; split).
    intros w s Hf. rewrite (pt_find_remove_hc h.(hc_intern_pmap) v st.(os_deps) w Hipm Hwd) in Hf.
    destruct (Z.eqb w v); [discriminate | exact (Hd w s Hf)].
  - set (s0 := ps_of_list_hc h.(hc_intern_pset) zs) in *.
    pose proof (wf_pt_add_hc h.(hc_intern_pmap) v s0 st.(os_deps) Hipm Hwd) as Hwd'.
    repeat (try assumption; split).
    intros w s Hf. rewrite (pt_find_add_hc h.(hc_intern_pmap) v s0 st.(os_deps) w Hipm Hwd) in Hf.
    destruct (Z.eqb w v); [inversion Hf; subst; exact Hws | exact (Hd w s Hf)].
Qed.

Theorem oct_set_deps_wf : forall v zs st,
  wf_oct st -> wf_oct (oct_set_deps v zs st).
Proof.
  intros v zs st. exact (oct_set_deps_hc_wf oct_hc_default v zs st oct_hc_default_wf).
Qed.

Theorem oct_set_deps_sound : forall v zs st e,
  gamma_oct (oct_set_deps v zs st) e <-> gamma_oct st e.
Proof.
  intros v zs st e. unfold oct_set_deps, oct_set_deps_hc, gamma_oct, oct_find, itv_find; simpl. reflexivity.
Qed.

Lemma oct_insert_rel_hc_wf : forall h p d st,
  wf_oct_hc_hooks h -> wf_oct st -> wf_pair p -> wf_diamond d ->
  wf_oct (mk_oct_state
    (oct_insert_hc h p d st.(os_octs))
    st.(os_itvs)
    (rel_add_edge_hc h p.(vp_snd) p.(vp_fst) (rel_add_edge_hc h p.(vp_fst) p.(vp_snd) st.(os_rels)))
    st.(os_deps)).
Proof.
  intros h [x y] d st Hh Hwf Hp Hwd.
  destruct Hwf as (Hwo & Ho & Hwi & Hi & Hwr & Hr & Hwdp & Hdp).
  pose proof (oct_insert_hc_spec h (mk_pair x y) d st.(os_octs) Hh Hwo
                (fun a r Ea => match Ho a r Ea with conj Ha (conj Hb _) => conj Ha Hb end))
    as [Hwo' [Hrows' Hfind']].
  pose proof (rel_add_edge_hc_spec h x y st.(os_rels) Hh Hwr Hr) as [Hwr1 [Hr1 Hm1]].
  pose proof (rel_add_edge_hc_spec h y x _ Hh Hwr1 Hr1) as [Hwr2 [Hr2 Hm2]].
  unfold wf_oct, rel_find_set; cbn [os_octs os_itvs os_rels os_deps vp_fst vp_snd].
  split; [exact Hwo' | split; [| split; [exact Hwi | split; [exact Hi | split; [exact Hwr2 | split; [exact Hr2 | split; [exact Hwdp | exact Hdp]]]]]]].
  intros a r Ea.
  destruct (Hrows' a r Ea) as [Hwfr Hne].
  split; [exact Hwfr | split; [exact Hne |]].
  intros b db Eb.
  pose proof (Hfind' (mk_pair a b)) as Hq. cbn [vp_fst vp_snd] in Hq. rewrite Ea, Eb in Hq.
  destruct (pair_eqb (mk_pair a b) (mk_pair x y)) eqn:Eeq.
  - apply pair_eqb_eq in Eeq. inversion Eeq; subst a b. inversion Hq; subst db.
    unfold wf_pair in Hp; simpl in Hp.
    split; [exact Hp | split; [exact Hwd | split]].
    + rewrite Hm2.
      assert (H1 : ps_mem y (match pt_find x (rel_add_edge_hc h x y st.(os_rels)) with None => ps_empty | Some s => s end) = true).
      { rewrite Hm1, !Z.eqb_refl. reflexivity. }
      destruct (Z.eqb x y); [rewrite H1, orb_true_r; reflexivity | exact H1].
    + rewrite Hm2, !Z.eqb_refl. reflexivity.
  - match type of Hq with _ = match ?e with _ => _ end => destruct e as [r0|] eqn:Ea0 end; [| discriminate].
    destruct (Ho a r0 Ea0) as (_ & _ & Horig).
    destruct (Horig b db (eq_sym Hq)) as (Hab & Hdb & Hm_ab & Hm_ba).
    unfold rel_find_set in Hm_ab, Hm_ba.
    split; [exact Hab | split; [exact Hdb | split]].
    + rewrite Hm2.
      assert (H1 : ps_mem b (match pt_find a (rel_add_edge_hc h x y st.(os_rels)) with None => ps_empty | Some s => s end) = true).
      { rewrite Hm1. destruct (Z.eqb a x); [rewrite Hm_ab, orb_true_r; reflexivity | exact Hm_ab]. }
      destruct (Z.eqb a y); [rewrite H1, orb_true_r; reflexivity | exact H1].
    + rewrite Hm2.
      assert (H1 : ps_mem a (match pt_find b (rel_add_edge_hc h x y st.(os_rels)) with None => ps_empty | Some s => s end) = true).
      { rewrite Hm1. destruct (Z.eqb b x); [rewrite Hm_ba, orb_true_r; reflexivity | exact Hm_ba]. }
      destruct (Z.eqb b y); [rewrite H1, orb_true_r; reflexivity | exact H1].
Qed.

Theorem oct_add_diamond_nosat_hc_wf : forall h p d st st',
  wf_oct_hc_hooks h -> wf_oct st -> wf_pair p -> wf_diamond d ->
  oct_add_diamond_nosat_hc h p d st = OVal st' ->
  wf_oct st'.
Proof.
  intros h p d st st' Hh Hwf Hp Hwd Heq.
  unfold oct_add_diamond_nosat_hc in Heq.
  destruct (diamond_is_top d); [inversion Heq; subst; exact Hwf |].
  destruct (oct_find p st) as [d0 |] eqn:Hf.
  - destruct (h.(hc_val_eq_diam) d0 d); [inversion Heq; subst; exact Hwf |].
    destruct (diamond_narrow d0 d) as [| d'] eqn:Hn; [discriminate |].
    inversion Heq; subst.
    apply oct_insert_rel_hc_wf; [exact Hh | exact Hwf | exact Hp |].
    pose proof (wf_oct_find_inv st p d0 Hwf Hf) as (_ & Hwd0 & _).
    exact (diamond_narrow_wf d0 d d' Hwd0 Hwd Hn).
  - inversion Heq; subst. apply oct_insert_rel_hc_wf; assumption.
Qed.

Theorem oct_add_diamond_nosat_wf : forall p d st st',
  wf_oct st -> wf_pair p -> wf_diamond d ->
  oct_add_diamond_nosat p d st = OVal st' ->
  wf_oct st'.
Proof.
  intros p d st st'. exact (oct_add_diamond_nosat_hc_wf oct_hc_default p d st st' oct_hc_default_wf).
Qed.

Lemma oct_add_diamond_nosat_hc_int_only : forall h p d st st',
  wf_oct_hc_hooks h -> wf_oct st ->
  int_only_oct st -> diamond_kind d = VKInt ->
  oct_add_diamond_nosat_hc h p d st = OVal st' ->
  int_only_oct st'.
Proof.
  intros h p d st st' Hh Hwf [Ho Hi] Hkd Heq.
  unfold oct_add_diamond_nosat_hc in Heq.
  destruct (diamond_is_top d); [inversion Heq; subst; split; assumption |].
  destruct (oct_find p st) as [d0 |] eqn:Hf.
  - destruct (h.(hc_val_eq_diam) d0 d); [inversion Heq; subst; split; assumption |].
    destruct (diamond_narrow d0 d) as [| d'] eqn:Hn; [discriminate |].
    inversion Heq; subst. split; [| exact Hi].
    intros q dq Hfq.
    destruct Hwf as (Hwo & Hrows & _).
    pose proof (proj2 (proj2 (oct_insert_hc_spec h p d' st.(os_octs) Hh Hwo
                  (fun a r Ea => match Hrows a r Ea with conj Ha (conj Hb _) => conj Ha Hb end))) q) as Hq.
    unfold oct_find in Hfq; cbn [os_octs] in Hfq; unfold oct_row, oct_map in Hfq, Hq. rewrite Hq in Hfq.
    destruct (pair_eqb q p); [| exact (Ho q dq Hfq)].
    inversion Hfq; subst dq.
    unfold diamond_narrow in Hn.
    destruct d as [[ad | ?] sd]; unfold diamond_kind in Hkd; simpl in Hkd; try discriminate.
    destruct d0 as [[a0 | ?] s0]; cbn [d_add d_sub] in Hn; [| discriminate].
    cbn [ov_narrow] in Hn.
    destruct (IvalLattice.narrow a0 ad) as [| a']; [discriminate |].
    destruct (ov_narrow s0 sd) as [| s']; [discriminate |].
    inversion Hn; reflexivity.
  - inversion Heq; subst. split; [| exact Hi].
    intros q dq Hfq.
    destruct Hwf as (Hwo & Hrows & _).
    pose proof (proj2 (proj2 (oct_insert_hc_spec h p d st.(os_octs) Hh Hwo
                  (fun a r Ea => match Hrows a r Ea with conj Ha (conj Hb _) => conj Ha Hb end))) q) as Hq.
    unfold oct_find in Hfq; cbn [os_octs] in Hfq; unfold oct_row, oct_map in Hfq, Hq. rewrite Hq in Hfq.
    destruct (pair_eqb q p); [inversion Hfq; subst; exact Hkd | exact (Ho q dq Hfq)].
Qed.

Theorem oct_add_diamond_nosat_hc_sound_int : forall h p a s st e x y,
  wf_oct_hc_hooks h -> wf_oct st -> int_only_oct st ->
  IvalSpec.wf a -> IvalSpec.wf s ->
  e p.(vp_fst) = CVInt x -> e p.(vp_snd) = CVInt y ->
  gamma_oct st e ->
  gamma_diamond (mk_diamond (OVInt a) (OVInt s)) (e p.(vp_fst)) (e p.(vp_snd)) ->
  exists st', oct_add_diamond_nosat_hc h p (mk_diamond (OVInt a) (OVInt s)) st = OVal st' /\
              gamma_oct st' e.
Proof.
  intros h p a s st e x y Hh Hwf [Hint_o _] Ha Hs Hx Hy [Ho Hi] Hgd.
  unfold oct_add_diamond_nosat_hc.
  destruct (diamond_is_top (mk_diamond (OVInt a) (OVInt s)));
    [exists st; split; [reflexivity | split; assumption] |].
  assert (Hins_g : forall d',
    gamma_diamond d' (e p.(vp_fst)) (e p.(vp_snd)) ->
    gamma_oct (mk_oct_state (oct_insert_hc h p d' st.(os_octs)) st.(os_itvs)
      (rel_add_edge_hc h p.(vp_snd) p.(vp_fst) (rel_add_edge_hc h p.(vp_fst) p.(vp_snd) st.(os_rels)))
      st.(os_deps)) e).
  { intros d' Hgd'. destruct Hwf as (Hwo & Hrows & _).
    split; [| exact Hi].
    intros q dq Hfq.
    pose proof (proj2 (proj2 (oct_insert_hc_spec h p d' st.(os_octs) Hh Hwo
                  (fun u r Eu => match Hrows u r Eu with conj Hu1 (conj Hu2 _) => conj Hu1 Hu2 end))) q) as Hq.
    unfold oct_find in Hfq; cbn [os_octs] in Hfq; unfold oct_row, oct_map in Hfq, Hq. rewrite Hq in Hfq.
    destruct (pair_eqb q p) eqn:Ep.
    - apply pair_eqb_eq in Ep. subst q. inversion Hfq; subst dq. exact Hgd'.
    - exact (Ho q dq Hfq). }
  destruct (oct_find p st) as [d0 |] eqn:Hf.
  - destruct (h.(hc_val_eq_diam) d0 (mk_diamond (OVInt a) (OVInt s)));
      [exists st; split; [reflexivity | split; assumption] |].
    pose proof (wf_oct_find_inv st p d0 Hwf Hf) as (_ & Hwd0 & _).
    pose proof (Hint_o p d0 Hf) as Hk0.
    destruct d0 as [[a0 | ?] [s0 | ?]]; destruct Hwd0 as [? [Ha0 Hs0]];
      unfold diamond_kind in Hk0; simpl in *; try discriminate.
    pose proof (Ho p _ Hf) as Hg0.
    rewrite Hx, Hy in Hg0, Hgd.
    pose proof (diamond_narrow_sound_int a0 s0 a s Ha0 Hs0 Ha Hs x y Hg0 Hgd) as [d' [Hn Hgd']].
    rewrite Hn. eexists; split; [reflexivity |].
    apply Hins_g. rewrite Hx, Hy. exact Hgd'.
  - eexists; split; [reflexivity | apply Hins_g; exact Hgd].
Qed.

Theorem oct_add_diamond_nosat_sound_int : forall p a s st e x y,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf a -> IvalSpec.wf s ->
  e p.(vp_fst) = CVInt x -> e p.(vp_snd) = CVInt y ->
  gamma_oct st e ->
  gamma_diamond (mk_diamond (OVInt a) (OVInt s)) (e p.(vp_fst)) (e p.(vp_snd)) ->
  exists st', oct_add_diamond_nosat p (mk_diamond (OVInt a) (OVInt s)) st = OVal st' /\
              gamma_oct st' e.
Proof.
  intros p a s st e x y. exact (oct_add_diamond_nosat_hc_sound_int oct_hc_default p a s st e x y oct_hc_default_wf).
Qed.

Theorem oct_add_diamond_nosat_hc_sound : forall h p d st e,
  wf_oct_hc_hooks h -> wf_oct st -> wf_diamond d ->
  gamma_oct st e ->
  gamma_diamond d (e p.(vp_fst)) (e p.(vp_snd)) ->
  exists st', oct_add_diamond_nosat_hc h p d st = OVal st' /\ gamma_oct st' e.
Proof.
  intros h p d st e Hh Hwf Hwd [Ho Hi] Hgd.
  unfold oct_add_diamond_nosat_hc.
  destruct (diamond_is_top d); [exists st; split; [reflexivity | split; assumption] |].
  assert (Hins_g : forall d',
    gamma_diamond d' (e p.(vp_fst)) (e p.(vp_snd)) ->
    gamma_oct (mk_oct_state (oct_insert_hc h p d' st.(os_octs)) st.(os_itvs)
      (rel_add_edge_hc h p.(vp_snd) p.(vp_fst) (rel_add_edge_hc h p.(vp_fst) p.(vp_snd) st.(os_rels)))
      st.(os_deps)) e).
  { intros d' Hgd'. destruct Hwf as (Hwo & Hrows & _).
    split; [| exact Hi].
    intros q dq Hfq.
    pose proof (proj2 (proj2 (oct_insert_hc_spec h p d' st.(os_octs) Hh Hwo
                  (fun u r Eu => match Hrows u r Eu with conj Hu1 (conj Hu2 _) => conj Hu1 Hu2 end))) q) as Hq.
    unfold oct_find in Hfq; cbn [os_octs] in Hfq; unfold oct_row, oct_map in Hfq, Hq. rewrite Hq in Hfq.
    destruct (pair_eqb q p) eqn:Ep.
    - apply pair_eqb_eq in Ep. subst q. inversion Hfq; subst dq. exact Hgd'.
    - exact (Ho q dq Hfq). }
  destruct (oct_find p st) as [d0 |] eqn:Hf.
  - destruct (h.(hc_val_eq_diam) d0 d); [exists st; split; [reflexivity | split; assumption] |].
    pose proof (wf_oct_find_inv st p d0 Hwf Hf) as (_ & Hwd0 & _).
    pose proof (diamond_narrow_sound d0 d Hwd0 Hwd (e p.(vp_fst)) (e p.(vp_snd)) (Ho p d0 Hf) Hgd)
      as [d' [Hn Hgd']].
    rewrite Hn. eexists; split; [reflexivity | apply Hins_g; exact Hgd'].
  - eexists; split; [reflexivity | apply Hins_g; exact Hgd].
Qed.

Theorem oct_add_diamond_nosat_sound : forall p d st e,
  wf_oct st -> wf_diamond d ->
  gamma_oct st e ->
  gamma_diamond d (e p.(vp_fst)) (e p.(vp_snd)) ->
  exists st', oct_add_diamond_nosat p d st = OVal st' /\ gamma_oct st' e.
Proof.
  intros p d st e. exact (oct_add_diamond_nosat_hc_sound oct_hc_default p d st e oct_hc_default_wf).
Qed.

Lemma oct_related_diamonds_aux_spec : forall x adj st z d,
  wf_oct st ->
  In (z, d) (oct_related_diamonds_aux x adj st) ->
  wf_diamond d /\
  (int_only_oct st -> diamond_kind d = VKInt) /\
  (forall e, gamma_oct st e -> gamma_diamond d (e x) (e z)).
Proof.
  intros x adj st. induction adj as [| w ws IH]; intros z d Hwf Hin; simpl in *; [contradiction |].
  destruct (make_pair x w) as [[p sw] |] eqn:Hmp; [| apply IH; assumption].
  destruct (oct_find p st) as [d0 |] eqn:Hf; [| apply IH; assumption].
  destruct Hin as [Heq | Hin']; [| apply IH; assumption].
  inversion Heq; subst w d.
  pose proof (wf_oct_find_inv st p d0 Hwf Hf) as (_ & Hwd0 & _).
  split; [| split].
  - apply diamond_swap_wf; exact Hwd0.
  - intros [Ho _]. pose proof (Ho p d0 Hf) as Hk.
    destruct sw; exact Hk.
  - intros e [Ho _]. pose proof (Ho p d0 Hf) as Hg0.
    pose proof (make_pair_spec x z p sw Hmp) as [[-> [-> _]] | [-> [-> _]]]; simpl in *.
    + exact Hg0.
    + apply (diamond_swap_sound true); [exact Hwd0 | exact Hg0].
Qed.

Lemma oct_related_diamonds_aux_sound_int : forall x adj st z d e,
  wf_oct st -> int_only_oct st -> gamma_oct st e ->
  In (z, d) (oct_related_diamonds_aux x adj st) ->
  wf_diamond d /\ diamond_kind d = VKInt /\ gamma_diamond d (e x) (e z).
Proof.
  intros x adj st. induction adj as [| w ws IH]; intros z d e Hwf Hint Hg Hin; simpl in *; [contradiction |].
  destruct (make_pair x w) as [[p sw] |] eqn:Hmp; [| apply IH; assumption].
  destruct (oct_find p st) as [d0 |] eqn:Hf; [| apply IH; assumption].
  destruct Hin as [Heq | Hin']; [| apply IH; assumption].
  inversion Heq; subst w d.
  pose proof (wf_oct_find_inv st p d0 Hwf Hf) as (_ & Hwd0 & _).
  destruct Hint as [Ho_int _]. pose proof (Ho_int p d0 Hf) as Hk0.
  split; [| split].
  - apply diamond_swap_wf; exact Hwd0.
  - destruct sw; exact Hk0.
  - destruct Hg as [Ho _]. pose proof (Ho p d0 Hf) as Hg0.
    destruct d0 as [[a0 | ?] [s0 | ?]]; destruct Hwd0 as [? [Ha0 Hs0]];
      unfold diamond_kind in Hk0; simpl in *; try discriminate.
    pose proof (make_pair_spec x z p sw Hmp) as [[-> [-> _]] | [-> [-> _]]]; simpl in *.
    + exact Hg0.
    + destruct (e z) as [vz | ?]; destruct (e x) as [vx | ?]; simpl in *; try (destruct Hg0; contradiction).
      exact (diamond_swap_sound_int true a0 s0 vx vz Ha0 Hs0 Hg0).
Qed.

Lemma oct_saturate_list_hc_wf : forall h src d adj st st',
  wf_oct_hc_hooks h -> wf_oct st -> wf_diamond d ->
  Forall (fun p => wf_diamond (snd p)) adj ->
  oct_saturate_list_hc h src d adj st = OVal st' ->
  wf_oct st'.
Proof.
  intros h src d adj. induction adj as [| [z dz] rest IH]; intros st st' Hh Hwf Hwd Hfa Heq; simpl in *.
  - inversion Heq; subst; exact Hwf.
  - inversion Hfa as [| ? ? Hwdz Hrest]; subst.
    destruct (make_pair src z) as [[p sw] |] eqn:Hmp; [| eapply IH; eauto].
    destruct (var_kind_eqb (diamond_kind d) (diamond_kind dz)); [| eapply IH; eauto].
    destruct (diamond_transitive d dz) as [| dsz] eqn:Ht; [discriminate |].
    destruct (oct_add_diamond_nosat_hc h p (diamond_swap sw dsz) st) as [| st1] eqn:Hadd; [discriminate |].
    assert (Hwf1 : wf_oct st1).
    { eapply oct_add_diamond_nosat_hc_wf;
        [exact Hh | exact Hwf | eapply make_pair_wf; exact Hmp
        | apply diamond_swap_wf; exact (diamond_transitive_wf d dz dsz Hwd Hwdz Ht) | exact Hadd]. }
    eapply IH; eauto.
Qed.

Lemma oct_saturate_list_hc_int_only : forall h src d adj st st',
  wf_oct_hc_hooks h -> wf_oct st -> wf_diamond d ->
  Forall (fun p => wf_diamond (snd p)) adj ->
  int_only_oct st -> diamond_kind d = VKInt ->
  oct_saturate_list_hc h src d adj st = OVal st' ->
  int_only_oct st'.
Proof.
  intros h src d adj. induction adj as [| [z dz] rest IH];
    intros st st' Hh Hwf Hwd Hfa Hint Hkd Heq; simpl in *.
  - inversion Heq; subst; exact Hint.
  - inversion Hfa as [| ? ? Hwdz Hrest]; subst.
    destruct (make_pair src z) as [[p sw] |] eqn:Hmp; [| eapply IH; eauto].
    destruct (var_kind_eqb (diamond_kind d) (diamond_kind dz)) eqn:Hkeq; [| eapply IH; eauto].
    destruct (diamond_transitive d dz) as [| dsz] eqn:Ht; [discriminate |].
    destruct (oct_add_diamond_nosat_hc h p (diamond_swap sw dsz) st) as [| st1] eqn:Hadd; [discriminate |].
    assert (Hk_sz : diamond_kind (diamond_swap sw dsz) = VKInt).
    { rewrite Hkd in Hkeq. apply var_kind_eqb_eq in Hkeq.
      unfold diamond_transitive in Ht.
      destruct Hwd as [Hkd1 _]. destruct Hwdz as [Hkd2 _].
      destruct d as [[da | ?] [ds | ?]]; destruct dz as [[za | ?] [zs | ?]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      unfold ov_narrow in Ht; simpl in Ht.
      destruct (IvalLattice.narrow (IvalArith.sub da zs) (IvalArith.add ds za)) as [| a']; [discriminate |].
      destruct (IvalLattice.narrow (IvalArith.sub da za) (IvalArith.add ds zs)) as [| s']; [discriminate |].
      inversion Ht; subst. destruct sw; reflexivity. }
    assert (Hwf1 : wf_oct st1).
    { eapply oct_add_diamond_nosat_hc_wf;
        [exact Hh | exact Hwf | eapply make_pair_wf; exact Hmp
        | apply diamond_swap_wf; exact (diamond_transitive_wf d dz dsz Hwd Hwdz Ht) | exact Hadd]. }
    assert (Hint1 : int_only_oct st1)
      by (eapply oct_add_diamond_nosat_hc_int_only; [exact Hh | exact Hwf | exact Hint | exact Hk_sz | exact Hadd]).
    eapply IH; eauto.
Qed.

Lemma oct_saturate_list_hc_sound_int : forall h src mid d adj st e,
  wf_oct_hc_hooks h -> wf_oct st -> int_only_oct st -> wf_diamond d -> diamond_kind d = VKInt ->
  gamma_oct st e ->
  gamma_diamond d (e src) (e mid) ->
  Forall (fun p => wf_diamond (snd p) /\ diamond_kind (snd p) = VKInt /\
                   gamma_diamond (snd p) (e mid) (e (fst p))) adj ->
  exists st', oct_saturate_list_hc h src d adj st = OVal st' /\ gamma_oct st' e.
Proof.
  intros h src mid d adj.
  induction adj as [| [z dz] rest IH]; intros st e Hh Hwf Hint Hwd Hkd Hg Hgd Hfa; simpl.
  - exists st; split; [reflexivity | exact Hg].
  - inversion Hfa as [| ? ? [Hwdz [Hkdz Hgdz]] Hrest]; subst. simpl in Hwdz, Hkdz, Hgdz.
    destruct (make_pair src z) as [[p sw] |] eqn:Hmp; [| apply IH; assumption].
    rewrite Hkd, Hkdz; simpl.
    destruct d as [[da | ?] [ds | ?]]; destruct dz as [[za | ?] [zs | ?]];
      destruct Hwd as [? [Hda Hds]]; destruct Hwdz as [? [Hza Hzs]];
      unfold diamond_kind in *; simpl in *; try discriminate.
    destruct (e src) as [vx | ?] eqn:Hx; destruct (e mid) as [vy | ?] eqn:Hy;
      destruct (e z) as [vz | ?] eqn:Hz; simpl in *;
      try (destruct Hgd; contradiction); try (destruct Hgdz; contradiction).
    pose proof (diamond_transitive_sound_int da ds za zs Hda Hds Hza Hzs vx vy vz Hgd Hgdz)
      as [dsz [Ht Hg_sz]].
    rewrite Ht.
    assert (Hwd_d : wf_diamond (mk_diamond (OVInt da) (OVInt ds))) by (split; [reflexivity | split; assumption]).
    assert (Hwd_z : wf_diamond (mk_diamond (OVInt za) (OVInt zs))) by (split; [reflexivity | split; assumption]).
    pose proof (diamond_transitive_wf _ _ _ Hwd_d Hwd_z Ht) as Hwdsz.
    assert (Hdsz_int : exists a' s', dsz = mk_diamond (OVInt a') (OVInt s') /\ IvalSpec.wf a' /\ IvalSpec.wf s').
    { destruct dsz as [[a' | ?] [s' | ?]]; destruct Hwdsz as [? [Ha' Hs']]; simpl in *; try discriminate.
      - exists a', s'; auto.
      - destruct Hg_sz as [Hbad _]; contradiction. }
    destruct Hdsz_int as [a' [s' [-> [Ha' Hs']]]].
    pose proof (make_pair_spec src z p sw Hmp) as Hps.
    assert (Hadd_ex : exists st1,
      oct_add_diamond_nosat_hc h p (diamond_swap sw (mk_diamond (OVInt a') (OVInt s'))) st = OVal st1 /\
      gamma_oct st1 e).
    { destruct Hps as [[-> [-> _]] | [-> [-> _]]]; simpl in *.
      - eapply oct_add_diamond_nosat_hc_sound_int;
          [exact Hh | exact Hwf | exact Hint | exact Ha' | exact Hs' | exact Hx | exact Hz | exact Hg | simpl; rewrite Hx, Hz; exact Hg_sz].
      - eapply oct_add_diamond_nosat_hc_sound_int;
          [exact Hh | exact Hwf | exact Hint | exact Ha' | apply IvalArith.neg_wf; exact Hs' | exact Hz | exact Hx | exact Hg | simpl; rewrite Hz, Hx; apply (diamond_swap_sound_int true a' s' vz vx Ha' Hs' Hg_sz)]. }
    destruct Hadd_ex as [st1 [Hadd Hg1]].
    rewrite Hadd.
    assert (Hwf1 : wf_oct st1).
    { eapply oct_add_diamond_nosat_hc_wf;
        [exact Hh | exact Hwf | eapply make_pair_wf; exact Hmp | apply diamond_swap_wf; exact Hwdsz | exact Hadd]. }
    assert (Hint1 : int_only_oct st1)
      by exact (oct_add_diamond_nosat_hc_int_only h p (diamond_swap sw (mk_diamond (OVInt a') (OVInt s'))) st st1 Hh Hwf Hint (ltac:(destruct sw; reflexivity)) Hadd).
    apply IH; [exact Hh | exact Hwf1 | exact Hint1 | exact Hwd_d
              | reflexivity | exact Hg1 | rewrite Hx, Hy; exact Hgd | rewrite Hy; exact Hrest].
Qed.

Lemma oct_saturate_list_hc_sound : forall h src mid d adj st e,
  wf_oct_hc_hooks h -> wf_oct st -> wf_diamond d ->
  gamma_oct st e ->
  gamma_diamond d (e src) (e mid) ->
  Forall (fun p => wf_diamond (snd p) /\ gamma_diamond (snd p) (e mid) (e (fst p))) adj ->
  exists st', oct_saturate_list_hc h src d adj st = OVal st' /\ gamma_oct st' e.
Proof.
  intros h src mid d adj.
  induction adj as [| [z dz] rest IH]; intros st e Hh Hwf Hwd Hg Hgd Hfa; simpl.
  - exists st; split; [reflexivity | exact Hg].
  - inversion Hfa as [| ? ? [Hwdz Hgdz] Hrest]; subst. simpl in Hwdz, Hgdz.
    destruct (make_pair src z) as [[p sw] |] eqn:Hmp; [| apply IH; assumption].
    destruct (var_kind_eqb (diamond_kind d) (diamond_kind dz)) eqn:Hkeq; [| apply IH; assumption].
    pose proof (diamond_transitive_sound d dz Hwd Hwdz (e src) (e mid) (e z) Hgd Hgdz)
      as [dsz [Ht Hg_sz]].
    rewrite Ht.
    pose proof (diamond_transitive_wf d dz dsz Hwd Hwdz Ht) as Hwdsz.
    pose proof (make_pair_spec src z p sw Hmp) as Hps.
    assert (Hg_swap : gamma_diamond (diamond_swap sw dsz) (e p.(vp_fst)) (e p.(vp_snd))).
    { apply diamond_swap_sound; [exact Hwdsz |].
      destruct Hps as [[-> [-> _]] | [-> [-> _]]]; exact Hg_sz. }
    pose proof (oct_add_diamond_nosat_hc_sound h p (diamond_swap sw dsz) st e
                  Hh Hwf (diamond_swap_wf sw dsz Hwdsz) Hg Hg_swap) as [st1 [Hadd Hg1]].
    rewrite Hadd.
    assert (Hwf1 : wf_oct st1).
    { eapply oct_add_diamond_nosat_hc_wf;
        [exact Hh | exact Hwf | eapply make_pair_wf; exact Hmp | apply diamond_swap_wf; exact Hwdsz | exact Hadd]. }
    apply IH; [exact Hh | exact Hwf1 | exact Hwd | exact Hg1 | exact Hgd | exact Hrest].
Qed.

Theorem oct_add_diamond_hc_wf : forall h saturate x y d st st',
  wf_oct_hc_hooks h -> wf_oct st -> wf_diamond d ->
  oct_add_diamond_hc h saturate x y d st = OVal st' ->
  wf_oct st'.
Proof.
  intros h saturate x y d st st' Hh Hwf Hwd Heq.
  unfold oct_add_diamond_hc in Heq.
  destruct (make_pair x y) as [[p sw] |] eqn:Hmp; [| inversion Heq; subst; exact Hwf].
  destruct (oct_add_diamond_nosat_hc h p (diamond_swap sw d) st) as [| st1] eqn:Hadd; [discriminate |].
  assert (Hwf1 : wf_oct st1).
  { eapply oct_add_diamond_nosat_hc_wf;
      [exact Hh | exact Hwf | eapply make_pair_wf; exact Hmp | apply diamond_swap_wf; exact Hwd | exact Hadd]. }
  destruct saturate; [| inversion Heq; subst; exact Hwf1].
  destruct (oct_saturate_list_hc h x d (oct_related_diamonds y st1) st1) as [| st2] eqn:Hs1; [discriminate |].
  assert (Hwf2 : wf_oct st2).
  { eapply oct_saturate_list_hc_wf; [exact Hh | exact Hwf1 | exact Hwd | | exact Hs1].
    rewrite Forall_forall. intros [z dz] Hin.
    exact (proj1 (oct_related_diamonds_aux_spec y (rel_find y st1) st1 z dz Hwf1 Hin)). }
  eapply oct_saturate_list_hc_wf; [exact Hh | exact Hwf2 | apply diamond_swap_wf; exact Hwd | | exact Heq].
  rewrite Forall_forall. intros [z dz] Hin.
  exact (proj1 (oct_related_diamonds_aux_spec x (rel_find x st2) st2 z dz Hwf2 Hin)).
Qed.

Theorem oct_add_diamond_wf : forall saturate x y d st st',
  wf_oct st -> wf_diamond d ->
  oct_add_diamond saturate x y d st = OVal st' ->
  wf_oct st'.
Proof.
  intros saturate x y d st st'. exact (oct_add_diamond_hc_wf oct_hc_default saturate x y d st st' oct_hc_default_wf).
Qed.

Theorem oct_add_diamond_hc_sound_int : forall h saturate x y a s st e,
  wf_oct_hc_hooks h -> wf_oct st -> int_only_oct st ->
  IvalSpec.wf a -> IvalSpec.wf s ->
  gamma_oct st e ->
  gamma_diamond (mk_diamond (OVInt a) (OVInt s)) (e x) (e y) ->
  exists st', oct_add_diamond_hc h saturate x y (mk_diamond (OVInt a) (OVInt s)) st = OVal st' /\ gamma_oct st' e.
Proof.
  intros h saturate x y a s st e Hh Hwf Hint Ha Hs Hg Hgd.
  unfold oct_add_diamond_hc.
  destruct (make_pair x y) as [[p sw] |] eqn:Hmp; [| eexists; split; [reflexivity | exact Hg]].
  destruct (e x) as [vx | fx] eqn:Hx; destruct (e y) as [vy | fy] eqn:Hy; simpl in *;
    try (destruct Hgd; contradiction).
  pose proof (make_pair_spec x y p sw Hmp) as Hps.
  assert (Hadd_ex : exists st1, oct_add_diamond_nosat_hc h p (diamond_swap sw (mk_diamond (OVInt a) (OVInt s))) st = OVal st1 /\ gamma_oct st1 e).
  { destruct Hps as [[-> [-> _]] | [-> [-> _]]]; simpl in *.
    - eapply oct_add_diamond_nosat_hc_sound_int; [exact Hh | exact Hwf | exact Hint | exact Ha | exact Hs | exact Hx | exact Hy | exact Hg | simpl; rewrite Hx, Hy; exact Hgd].
    - eapply oct_add_diamond_nosat_hc_sound_int; [exact Hh | exact Hwf | exact Hint | exact Ha | apply IvalArith.neg_wf; exact Hs | exact Hy | exact Hx | exact Hg | simpl; rewrite Hy, Hx; apply (diamond_swap_sound_int true a s vy vx Ha Hs Hgd)]. }
  destruct Hadd_ex as [st1 [Hadd Hg1]].
  rewrite Hadd.
  destruct saturate; [| eexists; split; [reflexivity | exact Hg1]].
  assert (Hwd : wf_diamond (mk_diamond (OVInt a) (OVInt s))) by (split; [reflexivity | split; assumption]).
  assert (Hwf1 : wf_oct st1).
  { eapply oct_add_diamond_nosat_hc_wf;
      [exact Hh | exact Hwf | eapply make_pair_wf; exact Hmp | apply diamond_swap_wf; exact Hwd | exact Hadd]. }
  assert (Hint1 : int_only_oct st1)
    by exact (oct_add_diamond_nosat_hc_int_only h p (diamond_swap sw (mk_diamond (OVInt a) (OVInt s))) st st1 Hh Hwf Hint (ltac:(destruct sw; reflexivity)) Hadd).
  assert (Hfa1 : Forall (fun p0 => wf_diamond (snd p0) /\ diamond_kind (snd p0) = VKInt /\
                           gamma_diamond (snd p0) (e y) (e (fst p0))) (oct_related_diamonds y st1)).
  { rewrite Forall_forall. intros [z dz] Hin.
    exact (oct_related_diamonds_aux_sound_int y (rel_find y st1) st1 z dz e Hwf1 Hint1 Hg1 Hin). }
  pose proof (oct_saturate_list_hc_sound_int h x y (mk_diamond (OVInt a) (OVInt s))
                (oct_related_diamonds y st1) st1 e Hh Hwf1 Hint1 Hwd eq_refl Hg1
                (ltac:(rewrite Hx, Hy; exact Hgd)) Hfa1) as [st2 [Hs1 Hg2]].
  rewrite Hs1.
  assert (Hfa1_wf : Forall (fun p0 => wf_diamond (snd p0)) (oct_related_diamonds y st1)).
  { rewrite Forall_forall in *. intros [z dz] Hin. exact (proj1 (Hfa1 _ Hin)). }
  assert (Hwf2 : wf_oct st2)
    by (eapply oct_saturate_list_hc_wf; [exact Hh | exact Hwf1 | exact Hwd | exact Hfa1_wf | exact Hs1]).
  assert (Hint2 : int_only_oct st2)
    by (eapply oct_saturate_list_hc_int_only; [exact Hh | exact Hwf1 | exact Hwd | exact Hfa1_wf | exact Hint1 | reflexivity | exact Hs1]).
  assert (Hfa2 : Forall (fun p0 => wf_diamond (snd p0) /\ diamond_kind (snd p0) = VKInt /\
                           gamma_diamond (snd p0) (e x) (e (fst p0))) (oct_related_diamonds x st2)).
  { rewrite Forall_forall. intros [z dz] Hin.
    exact (oct_related_diamonds_aux_sound_int x (rel_find x st2) st2 z dz e Hwf2 Hint2 Hg2 Hin). }
  apply (oct_saturate_list_hc_sound_int h y x (diamond_swap true (mk_diamond (OVInt a) (OVInt s)))
           (oct_related_diamonds x st2) st2 e Hh Hwf2 Hint2 (diamond_swap_wf true _ Hwd) eq_refl Hg2).
  - rewrite Hy, Hx. apply (diamond_swap_sound_int true a s vy vx Ha Hs Hgd).
  - exact Hfa2.
Qed.

Theorem oct_add_diamond_sound_int : forall saturate x y a s st e,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf a -> IvalSpec.wf s ->
  gamma_oct st e ->
  gamma_diamond (mk_diamond (OVInt a) (OVInt s)) (e x) (e y) ->
  exists st', oct_add_diamond saturate x y (mk_diamond (OVInt a) (OVInt s)) st = OVal st' /\ gamma_oct st' e.
Proof.
  intros saturate x y a s st e. exact (oct_add_diamond_hc_sound_int oct_hc_default saturate x y a s st e oct_hc_default_wf).
Qed.

Theorem oct_add_diamond_hc_sound : forall h saturate x y d st e,
  wf_oct_hc_hooks h -> wf_oct st -> wf_diamond d ->
  gamma_oct st e ->
  gamma_diamond d (e x) (e y) ->
  exists st', oct_add_diamond_hc h saturate x y d st = OVal st' /\ gamma_oct st' e.
Proof.
  intros h saturate x y d st e Hh Hwf Hwd Hg Hgd.
  unfold oct_add_diamond_hc.
  destruct (make_pair x y) as [[p sw] |] eqn:Hmp; [| eexists; split; [reflexivity | exact Hg]].
  pose proof (make_pair_spec x y p sw Hmp) as Hps.
  assert (Hg_swap : gamma_diamond (diamond_swap sw d) (e p.(vp_fst)) (e p.(vp_snd))).
  { apply diamond_swap_sound; [exact Hwd |].
    destruct Hps as [[-> [-> _]] | [-> [-> _]]]; exact Hgd. }
  pose proof (oct_add_diamond_nosat_hc_sound h p (diamond_swap sw d) st e Hh Hwf (diamond_swap_wf sw d Hwd) Hg Hg_swap)
    as [st1 [Hadd Hg1]].
  rewrite Hadd.
  destruct saturate; [| eexists; split; [reflexivity | exact Hg1]].
  assert (Hwf1 : wf_oct st1).
  { eapply oct_add_diamond_nosat_hc_wf;
      [exact Hh | exact Hwf | eapply make_pair_wf; exact Hmp | apply diamond_swap_wf; exact Hwd | exact Hadd]. }
  assert (Hfa1 : Forall (fun p0 => wf_diamond (snd p0) /\ gamma_diamond (snd p0) (e y) (e (fst p0)))
                   (oct_related_diamonds y st1)).
  { rewrite Forall_forall. intros [z dz] Hin.
    pose proof (oct_related_diamonds_aux_spec y (rel_find y st1) st1 z dz Hwf1 Hin) as [H1 [_ H2]].
    split; [exact H1 | apply H2; exact Hg1]. }
  pose proof (oct_saturate_list_hc_sound h x y d (oct_related_diamonds y st1) st1 e Hh Hwf1 Hwd Hg1 Hgd Hfa1)
    as [st2 [Hs1 Hg2]].
  rewrite Hs1.
  assert (Hwf2 : wf_oct st2).
  { eapply oct_saturate_list_hc_wf; [exact Hh | exact Hwf1 | exact Hwd | | exact Hs1].
    rewrite Forall_forall in *. intros [z dz] Hin. exact (proj1 (Hfa1 _ Hin)). }
  assert (Hfa2 : Forall (fun p0 => wf_diamond (snd p0) /\ gamma_diamond (snd p0) (e x) (e (fst p0)))
                   (oct_related_diamonds x st2)).
  { rewrite Forall_forall. intros [z dz] Hin.
    pose proof (oct_related_diamonds_aux_spec x (rel_find x st2) st2 z dz Hwf2 Hin) as [H1 [_ H2]].
    split; [exact H1 | apply H2; exact Hg2]. }
  apply (oct_saturate_list_hc_sound h y x (diamond_swap true d) (oct_related_diamonds x st2) st2 e
           Hh Hwf2 (diamond_swap_wf true d Hwd) Hg2).
  - apply diamond_swap_sound; [exact Hwd | exact Hgd].
  - exact Hfa2.
Qed.

Theorem oct_add_diamond_sound : forall saturate x y d st e,
  wf_oct st -> wf_diamond d ->
  gamma_oct st e ->
  gamma_diamond d (e x) (e y) ->
  exists st', oct_add_diamond saturate x y d st = OVal st' /\ gamma_oct st' e.
Proof.
  intros saturate x y d st e. exact (oct_add_diamond_hc_sound oct_hc_default saturate x y d st e oct_hc_default_wf).
Qed.

Theorem oct_add_hc_wf : forall h saturate x y op v st st',
  wf_oct_hc_hooks h -> wf_oct st -> wf_oct_val v ->
  oct_add_hc h saturate x y op v st = OVal st' ->
  wf_oct st'.
Proof.
  intros h saturate x y op v st st' Hh Hwf Hv Heq.
  eapply oct_add_diamond_hc_wf; [exact Hh | exact Hwf | apply diamond_make_wf; exact Hv | exact Heq].
Qed.

Theorem oct_add_wf : forall saturate x y op v st st',
  wf_oct st -> wf_oct_val v ->
  oct_add saturate x y op v st = OVal st' ->
  wf_oct st'.
Proof.
  intros saturate x y op v st st'. exact (oct_add_hc_wf oct_hc_default saturate x y op v st st' oct_hc_default_wf).
Qed.

Theorem oct_add_hc_sound_int : forall h saturate x y op t st e,
  wf_oct_hc_hooks h -> wf_oct st -> int_only_oct st ->
  IvalSpec.wf t ->
  gamma_oct st e ->
  gamma_oct_val_rel (OVInt t) op (e x) (e y) ->
  exists st', oct_add_hc h saturate x y op (OVInt t) st = OVal st' /\ gamma_oct st' e.
Proof.
  intros h saturate x y op t st e Hh Hwf Hint Ht Hg Hrel.
  unfold oct_add_hc.
  destruct (e x) as [vx | fx] eqn:Hx; destruct (e y) as [vy | fy] eqn:Hy; simpl in Hrel; try contradiction.
  destruct op; simpl.
  - apply oct_add_diamond_hc_sound_int; [exact Hh | exact Hwf | exact Hint | exact Ht | apply IvalSpec.top_wf | exact Hg |].
    rewrite Hx, Hy. exact (diamond_make_sound_int OpAdd t vx vy Hrel).
  - apply oct_add_diamond_hc_sound_int; [exact Hh | exact Hwf | exact Hint | apply IvalSpec.top_wf | exact Ht | exact Hg |].
    rewrite Hx, Hy. exact (diamond_make_sound_int OpSub t vx vy Hrel).
Qed.

Theorem oct_add_sound_int : forall saturate x y op t st e,
  wf_oct st -> int_only_oct st ->
  IvalSpec.wf t ->
  gamma_oct st e ->
  gamma_oct_val_rel (OVInt t) op (e x) (e y) ->
  exists st', oct_add saturate x y op (OVInt t) st = OVal st' /\ gamma_oct st' e.
Proof.
  intros saturate x y op t st e. exact (oct_add_hc_sound_int oct_hc_default saturate x y op t st e oct_hc_default_wf).
Qed.

Theorem oct_add_hc_sound : forall h saturate x y op v st e,
  wf_oct_hc_hooks h -> wf_oct st -> wf_oct_val v ->
  gamma_oct st e ->
  gamma_oct_val_rel v op (e x) (e y) ->
  exists st', oct_add_hc h saturate x y op v st = OVal st' /\ gamma_oct st' e.
Proof.
  intros h saturate x y op v st e Hh Hwf Hv Hg Hrel.
  unfold oct_add_hc.
  apply oct_add_diamond_hc_sound; [exact Hh | exact Hwf | apply diamond_make_wf; exact Hv | exact Hg |].
  apply diamond_make_sound. exact Hrel.
Qed.

Theorem oct_add_sound : forall saturate x y op v st e,
  wf_oct st -> wf_oct_val v ->
  gamma_oct st e ->
  gamma_oct_val_rel v op (e x) (e y) ->
  exists st', oct_add saturate x y op v st = OVal st' /\ gamma_oct st' e.
Proof.
  intros saturate x y op v st e. exact (oct_add_hc_sound oct_hc_default saturate x y op v st e oct_hc_default_wf).
Qed.

(** ========================================================================= *)
(** Section 7: Inclusion soundness (parametric [wf_oct_hc_hooks])             *)
(** ========================================================================= *)

Lemma diamond_le_refl_refl : forall d, diamond_le_refl d d = true.
Proof. intro d. unfold diamond_le_refl. rewrite diamond_eqb_refl, orb_true_r. reflexivity. Qed.

Lemma ov_le_refl_refl : forall v, ov_le_refl v v = true.
Proof. intro v. unfold ov_le_refl. rewrite ov_eqb_refl, orb_true_r. reflexivity. Qed.

Lemma oct_is_included_hc_spec : forall h st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  oct_is_included_hc h st1 st2 = true ->
  (forall p d2, oct_find p st2 = Some d2 ->
    exists d1, oct_find p st1 = Some d1 /\ (d1 = d2 \/ diamond_is_included d1 d2 = true)) /\
  (forall v ov2, itv_find v st2 = Some ov2 ->
    exists ov1, itv_find v st1 = Some ov1 /\ (ov1 = ov2 \/ ov_is_included ov1 ov2 = true)).
Proof.
  intros h st1 st2 Hh Hwf1 Hwf2 Hinc.
  destruct Hh as (_ & Hfr & Hvd & _ & Hfo & _ & Hfi & Hvo & _).
  destruct Hwf1 as (Hwo1 & Ho1 & Hwi1 & _).
  destruct Hwf2 as (Hwo2 & Ho2 & Hwi2 & _).
  unfold oct_is_included_hc in Hinc. rewrite andb_true_iff in Hinc.
  destruct Hinc as [Hinc_o Hinc_i].
  assert (Hrow_refl : forall r, oct_row_included_hc h r r = true).
  { intro r. unfold oct_row_included_hc.
    apply pt_is_included_refl_any. exact diamond_le_refl_refl. }
  assert (Hfr_eq : forall r1 r2, h.(hc_fast_eq_row) r1 r2 = true ->
    wf_ptree r1 -> wf_ptree r2 -> r1 = r2).
  { intros r1 r2 E Hr1 Hr2. apply wf_ptree_canonical; [exact Hr1 | exact Hr2 | exact (Hfr r1 r2 E)]. }
  split.
  - intros [x y] d2 Hf2. unfold oct_find in Hf2; simpl in Hf2.
    destruct (pt_find x st2.(os_octs)) as [row2|] eqn:Ex2; [| discriminate].
    assert (Hout : exists row1, pt_find x st1.(os_octs) = Some row1 /\
      (h.(hc_fast_eq_row) row2 row1 = true \/ oct_row_included_hc h row2 row1 = true)).
    { (* Use pt_is_included_iff with val_fast_eq := fun _ _ => false? Wait: hc_fast_eq_row is on wf rows! *)
      pose proof (pt_binary_predicate_spec Pred_Universal
                    (decide_fast_inclusion h.(hc_fast_eq_oct))
                    (fun _ r2 r1 => if h.(hc_fast_eq_row) r2 r1 then true else oct_row_included_hc h r2 r1)
                    pt_is_empty (fun _ => true)
                    (fun _ _ => false) (fun _ _ => true)) as Hbp.
      unfold pt_is_included in Hinc_o.
      rewrite Hbp in Hinc_o; try assumption.
      - specialize (Hinc_o x). rewrite Ex2 in Hinc_o.
        destruct (pt_find x st1.(os_octs)) as [row1|] eqn:Ex1; [| discriminate].
        exists row1. split; [reflexivity |].
        destruct (h.(hc_fast_eq_row) row2 row1) eqn:Ef; [left; reflexivity | right; exact Hinc_o].
      - intros t Hwt. rewrite pt_is_empty_iff by exact Hwt.
        split; [intros Hnil k a Ea; rewrite Hnil in Ea; discriminate
               | intros H k; destruct (pt_find k t) as [a|] eqn:Ea; [specialize (H k a Ea); discriminate | reflexivity]].
      - intros t _. split; auto.
      - intros a b Hwa Hwb. unfold decide_fast_inclusion. split.
        + destruct (h.(hc_fast_eq_oct) a b) eqn:E.
          * intros _ k. rewrite (Hfo a b E k).
            destruct (pt_find k b) as [r|]; [destruct (h.(hc_fast_eq_row) r r); [reflexivity | apply Hrow_refl] | trivial].
          * destruct a; [intros _ k; unfold pt_find; simpl; destruct (pt_find_aux k (encode_key k) b); trivial | discriminate | discriminate].
        + destruct (h.(hc_fast_eq_oct) a b); [discriminate | destruct a; discriminate]. }
    destruct Hout as [row1 [Ex1 [Hfeq_r | Hinc_r]]].
    + exists d2. unfold oct_find; simpl. rewrite Ex1.
      rewrite <- (Hfr row2 row1 Hfeq_r y). auto.
    + destruct (Ho1 x row1 Ex1) as [Hwr1 _].
      destruct (Ho2 x row2 Ex2) as [Hwr2 _].
      unfold oct_row_included_hc in Hinc_r.
      rewrite (pt_is_included_iff h.(hc_fast_eq_row) h.(hc_val_eq_diam) diamond_le_refl
                 Hfr Hvd diamond_le_refl_refl row2 row1 Hwr2 Hwr1) in Hinc_r.
      destruct (Hinc_r y d2 Hf2) as [d1 [Ey1 Hle]].
      exists d1. unfold oct_find; simpl. rewrite Ex1, Ey1.
      split; [reflexivity |].
      unfold diamond_le_refl in Hle. apply orb_true_iff in Hle as [Hdi | Heq].
      * right; exact Hdi.
      * left; apply diamond_eqb_eq; exact Heq.
  - intros v ov2 Hf2.
    rewrite (pt_is_included_iff h.(hc_fast_eq_itv) h.(hc_val_eq_ov) ov_le_refl
               Hfi Hvo ov_le_refl_refl st2.(os_itvs) st1.(os_itvs) Hwi2 Hwi1) in Hinc_i.
    destruct (Hinc_i v ov2 Hf2) as [ov1 [Hf1 Hle]].
    exists ov1. split; [exact Hf1 |].
    unfold ov_le_refl in Hle. apply orb_true_iff in Hle as [Hov | Heq].
    + right; exact Hov.
    + left; apply ov_eqb_eq; exact Heq.
Qed.

Theorem oct_is_included_hc_sound_int : forall h st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  oct_is_included_hc h st1 st2 = true ->
  forall e, gamma_oct st1 e -> gamma_oct st2 e.
Proof.
  intros h st1 st2 Hh Hwf1 Hwf2 [Ho1i Hi1i] [Ho2i Hi2i] Hinc e [Ho1 Hi1].
  destruct (oct_is_included_hc_spec h st1 st2 Hh Hwf1 Hwf2 Hinc) as [Hsp_o Hsp_i].
  split.
  - intros p d2 Hf2.
    destruct (Hsp_o p d2 Hf2) as [d1 [Hf1 [<- | Hdi]]]; [exact (Ho1 p d1 Hf1) |].
    pose proof (wf_oct_find_inv st1 p d1 Hwf1 Hf1) as (_ & Hwd1 & _).
    pose proof (wf_oct_find_inv st2 p d2 Hwf2 Hf2) as (_ & Hwd2 & _).
    pose proof (Ho1i p d1 Hf1) as Hk1. pose proof (Ho2i p d2 Hf2) as Hk2.
    destruct d1 as [[a1 | ?] [s1 | ?]]; destruct d2 as [[a2 | ?] [s2 | ?]];
      destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
      unfold diamond_kind in *; simpl in *; try discriminate.
    pose proof (Ho1 p _ Hf1) as Hg1.
    destruct (e p.(vp_fst)) as [vx | ?]; destruct (e p.(vp_snd)) as [vy | ?];
      simpl in *; try (destruct Hg1; contradiction).
    exact (diamond_is_included_sound_int a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 Hdi vx vy Hg1).
  - intros v ov2 Hf2.
    destruct (Hsp_i v ov2 Hf2) as [ov1 [Hf1 [<- | Hovi]]]; [exact (Hi1 v ov1 Hf1) |].
    pose proof (wf_oct_itv_inv st1 v ov1 Hwf1 Hf1) as Hif1.
    pose proof (wf_oct_itv_inv st2 v ov2 Hwf2 Hf2) as Hif2.
    pose proof (Hi1i v ov1 Hf1) as Hk1. pose proof (Hi2i v ov2 Hf2) as Hk2.
    destruct ov1 as [t1 | ?]; destruct ov2 as [t2 | ?]; simpl in *; try discriminate.
    pose proof (Hi1 v _ Hf1) as Hg1.
    destruct (e v) as [vx | ?]; simpl in *; try contradiction.
    exact (ov_is_included_sound_int t1 t2 Hif1 Hif2 Hovi vx Hg1).
Qed.

Theorem oct_is_included_sound_int : forall st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  oct_is_included st1 st2 = true ->
  forall e, gamma_oct st1 e -> gamma_oct st2 e.
Proof.
  intros st1 st2. exact (oct_is_included_hc_sound_int oct_hc_default st1 st2 oct_hc_default_wf).
Qed.

Theorem oct_is_included_hc_sound : forall h st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  oct_is_included_hc h st1 st2 = true ->
  forall e, gamma_oct st1 e -> gamma_oct st2 e.
Proof.
  intros h st1 st2 Hh Hwf1 Hwf2 Hinc e [Ho1 Hi1].
  destruct (oct_is_included_hc_spec h st1 st2 Hh Hwf1 Hwf2 Hinc) as [Hsp_o Hsp_i].
  split.
  - intros p d2 Hf2.
    destruct (Hsp_o p d2 Hf2) as [d1 [Hf1 [<- | Hdi]]]; [exact (Ho1 p d1 Hf1) |].
    pose proof (wf_oct_find_inv st1 p d1 Hwf1 Hf1) as (_ & Hwd1 & _).
    pose proof (wf_oct_find_inv st2 p d2 Hwf2 Hf2) as (_ & Hwd2 & _).
    eapply diamond_is_included_sound; [exact Hwd1 | exact Hwd2 | exact Hdi | exact (Ho1 p d1 Hf1)].
  - intros v ov2 Hf2.
    destruct (Hsp_i v ov2 Hf2) as [ov1 [Hf1 [<- | Hovi]]]; [exact (Hi1 v ov1 Hf1) |].
    pose proof (wf_oct_itv_inv st1 v ov1 Hwf1 Hf1) as Hif1.
    pose proof (wf_oct_itv_inv st2 v ov2 Hwf2 Hf2) as Hif2.
    eapply ov_is_included_sound; [exact Hif1 | exact Hif2 | exact Hovi | exact (Hi1 v ov1 Hf1)].
Qed.

Theorem oct_is_included_sound : forall st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  oct_is_included st1 st2 = true ->
  forall e, gamma_oct st1 e -> gamma_oct st2 e.
Proof.
  intros st1 st2. exact (oct_is_included_hc_sound oct_hc_default st1 st2 oct_hc_default_wf).
Qed.

(** ========================================================================= *)
(** Section 8: Join and Widen WF & Soundness (parametric [wf_oct_hc_hooks])   *)
(** ========================================================================= *)

Lemma infer_diamond_opt_wf : forall p st d,
  wf_oct st -> infer_diamond_opt p st = Some d -> wf_diamond d.
Proof.
  intros [x y] st d Hwf Hinf. unfold infer_diamond_opt in Hinf; simpl in Hinf.
  destruct (itv_find x st) as [v1|] eqn:E1; [| discriminate].
  destruct (itv_find y st) as [v2|] eqn:E2; [| discriminate].
  destruct (var_kind_eqb (ov_kind v1) (ov_kind v2)) eqn:Hk; [| discriminate].
  apply var_kind_eqb_eq in Hk. inversion Hinf; subst.
  apply diamond_from_intervals_wf;
    [exact (wf_oct_itv_inv st x v1 Hwf E1) | exact (wf_oct_itv_inv st y v2 Hwf E2)].
Qed.

Lemma infer_diamond_opt_int_only : forall p st d,
  int_only_oct st -> infer_diamond_opt p st = Some d -> diamond_kind d = VKInt.
Proof.
  intros [x y] st d [_ Hi] Hinf. unfold infer_diamond_opt in Hinf; simpl in Hinf.
  destruct (itv_find x st) as [v1|] eqn:E1; [| discriminate].
  destruct (itv_find y st) as [v2|] eqn:E2; [| discriminate].
  destruct (var_kind_eqb (ov_kind v1) (ov_kind v2)); [| discriminate].
  inversion Hinf; subst. pose proof (Hi x v1 E1) as Hk1. pose proof (Hi y v2 E2) as Hk2.
  destruct v1, v2; simpl in *; try discriminate; reflexivity.
Qed.

Lemma infer_diamond_opt_sound_int : forall p st d e,
  wf_oct st -> int_only_oct st -> gamma_oct st e ->
  infer_diamond_opt p st = Some d ->
  gamma_diamond d (e p.(vp_fst)) (e p.(vp_snd)).
Proof.
  intros [x y] st d e Hwf [_ Hi_int] [_ Hi] Hinf.
  unfold infer_diamond_opt in Hinf; simpl in Hinf.
  destruct (itv_find x st) as [v1|] eqn:E1; [| discriminate].
  destruct (itv_find y st) as [v2|] eqn:E2; [| discriminate].
  destruct (var_kind_eqb (ov_kind v1) (ov_kind v2)); [| discriminate].
  inversion Hinf; subst.
  pose proof (wf_oct_itv_inv st x v1 Hwf E1) as Hw1.
  pose proof (wf_oct_itv_inv st y v2 Hwf E2) as Hw2.
  pose proof (Hi_int x v1 E1) as Hk1. pose proof (Hi_int y v2 E2) as Hk2.
  destruct v1 as [t1|?]; destruct v2 as [t2|?]; simpl in *; try discriminate.
  pose proof (Hi x _ E1) as Hg1. pose proof (Hi y _ E2) as Hg2.
  destruct (e x) as [vx|?]; destruct (e y) as [vy|?]; simpl in *; try contradiction.
  exact (diamond_from_intervals_sound_int t1 t2 Hw1 Hw2 vx vy Hg1 Hg2).
Qed.

Lemma infer_diamond_opt_sound : forall p st d e,
  wf_oct st -> gamma_oct st e ->
  infer_diamond_opt p st = Some d ->
  gamma_diamond d (e p.(vp_fst)) (e p.(vp_snd)).
Proof.
  intros [x y] st d e Hwf [_ Hi] Hinf.
  unfold infer_diamond_opt in Hinf; simpl in Hinf.
  destruct (itv_find x st) as [v1|] eqn:E1; [| discriminate].
  destruct (itv_find y st) as [v2|] eqn:E2; [| discriminate].
  destruct (var_kind_eqb (ov_kind v1) (ov_kind v2)) eqn:Hk; [| discriminate].
  apply var_kind_eqb_eq in Hk. inversion Hinf; subst.
  apply diamond_from_intervals_sound;
    [exact (wf_oct_itv_inv st x v1 Hwf E1) | exact (wf_oct_itv_inv st y v2 Hwf E2)
    | exact Hk | exact (Hi x v1 E1) | exact (Hi y v2 E2)].
Qed.

Lemma infer_row_with_other_hc_spec : forall h comb from_left other x row,
  wf_oct_hc_hooks h -> wf_ptree row ->
  wf_ptree (infer_row_with_other_hc h comb from_left other x row) /\
  forall y,
    pt_find y (infer_row_with_other_hc h comb from_left other x row) =
    match pt_find y row with
    | None => None
    | Some d =>
        match infer_diamond_opt (mk_pair x y) other with
        | None => None
        | Some d_inf =>
            if var_kind_eqb (diamond_kind d) (diamond_kind d_inf) then
              let d' := if from_left then comb d d_inf else comb d_inf d in
              if diamond_is_top d' then None else Some d'
            else None
        end
    end.
Proof.
  intros h comb from_left other x row Hh Hwr.
  destruct Hh as (Hir & _).
  unfold infer_row_with_other_hc, infer_diamond_opt; simpl.
  destruct (itv_find x other) as [vx|] eqn:Ex.
  - pose proof (pt_filter_map_hc_wf_and_find h.(hc_intern_row)
                  (fun y d =>
                     match itv_find y other with
                     | None => None
                     | Some vy =>
                         if var_kind_eqb (ov_kind vx) (ov_kind vy) then
                           let d_inf := diamond_from_intervals vx vy in
                           if var_kind_eqb (diamond_kind d) (diamond_kind d_inf) then
                             let d' := if from_left then comb d d_inf else comb d_inf d in
                             if diamond_is_top d' then None else Some d'
                           else None
                         else None
                     end) row Hir Hwr) as [Hwf' Hfind'].
    split; [exact Hwf' |].
    intro y. rewrite Hfind'.
    destruct (pt_find y row) as [d|]; [| reflexivity].
    destruct (itv_find y other) as [vy|]; [| reflexivity].
    destruct (var_kind_eqb (ov_kind vx) (ov_kind vy)); reflexivity.
  - split; [constructor |].
    intro y. destruct (pt_find y row); reflexivity.
Qed.

Lemma merge_row_join_like_hc_spec : forall h comb infer_itvs st1 st2 x row1 row2,
  wf_oct_hc_hooks h -> wf_ptree row1 -> wf_ptree row2 ->
  match merge_row_join_like_hc h comb infer_itvs st1 st2 x row1 row2 with
  | None => Logic.True
  | Some r =>
      wf_ptree r /\
      (row1 <> Empty -> row2 <> Empty -> r <> Empty) /\
      forall y d, pt_find y r = Some d ->
        (exists d1 d2, pt_find y row1 = Some d1 /\ pt_find y row2 = Some d2 /\
          ((d1 = d2 /\ d = d1) \/ (diamond_kind d1 = diamond_kind d2 /\ d = comb d1 d2))) \/
        (infer_itvs = true /\ exists d1 d2, pt_find y row1 = Some d1 /\ pt_find y row2 = None /\
          infer_diamond_opt (mk_pair x y) st2 = Some d2 /\
          diamond_kind d1 = diamond_kind d2 /\ d = comb d1 d2) \/
        (infer_itvs = true /\ exists d1 d2, pt_find y row1 = None /\ pt_find y row2 = Some d2 /\
          infer_diamond_opt (mk_pair x y) st1 = Some d1 /\
          diamond_kind d1 = diamond_kind d2 /\ d = comb d1 d2)
  end.
Proof.
  intros h comb infer_itvs st1 st2 x row1 row2 Hh Hw1 Hw2.
  destruct Hh as (Hir & Hfr & Hvd & Hio & Hfo & Hii & Hfi & Hvo & Hips & Hfps & Hipm & Hfpm & Hiom & Hfom & Hvbr & Hivd & Hfvd & Hvvd).
  assert (Hh_full : wf_oct_hc_hooks h) by (unfold wf_oct_hc_hooks; repeat split; assumption).
  unfold merge_row_join_like_hc.
  destruct (h.(hc_fast_eq_row) row1 row2) eqn:Efr.
  - repeat split; [exact Hw1 | intros Hne _; exact Hne |].
    intros y d Hf. left. exists d, d.
    rewrite <- (Hfr row1 row2 Efr y). auto.
  - destruct (pt_equal h.(hc_fast_eq_row) h.(hc_val_eq_diam) diamond_eqb row1 row2) eqn:Eeq.
    + rewrite (pt_equal_iff h.(hc_fast_eq_row) h.(hc_val_eq_diam) diamond_eqb Hfr Hvd diamond_eqb_eq row1 row2 Hw1 Hw2) in Eeq.
      subst row2. repeat split; [exact Hw1 | intros Hne _; exact Hne |].
      intros y d Hf. left. exists d, d. auto.
    + set (f_l := fun y d =>
        if infer_itvs then
          match infer_diamond_opt (mk_pair x y) st2 with
          | None => None
          | Some d2 =>
              if var_kind_eqb (diamond_kind d) (diamond_kind d2) then
                let d' := comb d d2 in if diamond_is_top d' then None else Some d'
              else None
          end
        else None).
      set (f_r := fun y d =>
        if infer_itvs then
          match infer_diamond_opt (mk_pair x y) st1 with
          | None => None
          | Some d1 =>
              if var_kind_eqb (diamond_kind d) (diamond_kind d1) then
                let d' := comb d1 d in if diamond_is_top d' then None else Some d'
              else None
          end
        else None).
      pose proof (pt_generic_merge_hc_spec h.(hc_intern_row)
                    (fun a b => if h.(hc_fast_eq_row) a b then Some a else None)
                    (fun a => if infer_itvs then infer_row_with_other_hc h comb true st2 x a else Empty)
                    (fun b => if infer_itvs then infer_row_with_other_hc h comb false st1 x b else Empty)
                    (fun _ d1 d2 => oct_diamond_comb_opt h comb d1 d2)
                    f_l f_r Hir) as Hspec.
      assert (Hleft : forall t, wf_ptree t ->
        wf_ptree (if infer_itvs then infer_row_with_other_hc h comb true st2 x t else Empty) /\
        forall k, pt_find k (if infer_itvs then infer_row_with_other_hc h comb true st2 x t else Empty) =
                  match pt_find k t with Some a => f_l k a | None => None end).
      { intros t Hwt. destruct infer_itvs.
        - exact (infer_row_with_other_hc_spec h comb true st2 x t Hh_full Hwt).
        - split; [constructor | intro k; destruct (pt_find k t); reflexivity]. }
      assert (Hright : forall t, wf_ptree t ->
        wf_ptree (if infer_itvs then infer_row_with_other_hc h comb false st1 x t else Empty) /\
        forall k, pt_find k (if infer_itvs then infer_row_with_other_hc h comb false st1 x t else Empty) =
                  match pt_find k t with Some b => f_r k b | None => None end).
      { intros t Hwt. destruct infer_itvs.
        - exact (infer_row_with_other_hc_spec h comb false st1 x t Hh_full Hwt).
        - split; [constructor | intro k; destruct (pt_find k t); reflexivity]. }
      assert (Hfast : forall a b res, wf_ptree a -> wf_ptree b ->
        (if h.(hc_fast_eq_row) a b then Some a else None) = Some res ->
        wf_ptree res /\
        forall k, pt_find k res =
                  merge_spec f_l f_r (fun _ d1 d2 => oct_diamond_comb_opt h comb d1 d2) k (pt_find k a) (pt_find k b)).
      { intros a b res Hwa Hwb Hfs. destruct (h.(hc_fast_eq_row) a b) eqn:Eab; [| discriminate].
        inversion Hfs; subst res. split; [exact Hwa |].
        intro k. rewrite <- (Hfr a b Eab k). unfold merge_spec.
        destruct (pt_find k a) as [d|]; [| reflexivity].
        unfold oct_diamond_comb_opt. destruct (h.(hc_val_eq_diam) d d); [reflexivity |].
        rewrite diamond_eqb_refl. reflexivity. }
      destruct (Hspec Hleft Hright Hfast row1 row2 Hw1 Hw2) as [Hwfr Hfr_spec].
      set (r := pt_generic_merge_hc _ _ _ _ _ row1 row2) in *.
      destruct (pt_is_empty r) eqn:Eemp; [exact Logic.I |].
      repeat split; [exact Hwfr | intros _ _ He; rewrite He in Eemp; discriminate |].
      intros y d Hf. rewrite Hfr_spec in Hf. unfold merge_spec in Hf.
      destruct (pt_find y row1) as [d1|] eqn:E1; destruct (pt_find y row2) as [d2|] eqn:E2; [| | | discriminate].
      * left. exists d1, d2. repeat split; try reflexivity.
        unfold oct_diamond_comb_opt in Hf.
        destruct (h.(hc_val_eq_diam) d1 d2) eqn:Ev.
        -- left. split; [exact (Hvd d1 d2 Ev) | congruence].
        -- destruct (diamond_eqb d1 d2) eqn:Ed.
           ++ left. split; [apply diamond_eqb_eq; exact Ed | congruence].
           ++ destruct (var_kind_eqb (diamond_kind d1) (diamond_kind d2)) eqn:Hk; [| discriminate].
              apply var_kind_eqb_eq in Hk.
              destruct (diamond_is_top (comb d1 d2)); [discriminate | right; split; [exact Hk | congruence]].
      * right; left. unfold f_l in Hf. destruct infer_itvs; [| discriminate].
        split; [reflexivity |].
        destruct (infer_diamond_opt (mk_pair x y) st2) as [d2|] eqn:Hinf; [| discriminate].
        destruct (var_kind_eqb (diamond_kind d1) (diamond_kind d2)) eqn:Hk; [| discriminate].
        apply var_kind_eqb_eq in Hk.
        destruct (diamond_is_top (comb d1 d2)); [discriminate |].
        exists d1, d2. repeat split; try assumption; congruence.
      * right; right. unfold f_r in Hf. destruct infer_itvs; [| discriminate].
        split; [reflexivity |].
        destruct (infer_diamond_opt (mk_pair x y) st1) as [d1|] eqn:Hinf; [| discriminate].
        destruct (var_kind_eqb (diamond_kind d2) (diamond_kind d1)) eqn:Hk; [| discriminate].
        apply var_kind_eqb_eq in Hk.
        destruct (diamond_is_top (comb d1 d2)); [discriminate |].
        exists d1, d2. repeat split; try assumption; [symmetry; exact Hk | congruence].
Qed.

Lemma merge_octs_join_like_hc_spec : forall h comb infer_itvs st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  let octs := merge_octs_join_like_hc h comb infer_itvs st1 st2 in
  wf_ptree octs /\
  (forall x row, pt_find x octs = Some row -> wf_ptree row /\ row <> Empty) /\
  (forall p d,
    (match pt_find p.(vp_fst) octs with None => None | Some r => pt_find p.(vp_snd) r end) = Some d ->
    wf_pair p /\
    ((exists d1 d2, oct_find p st1 = Some d1 /\ oct_find p st2 = Some d2 /\
        ((d1 = d2 /\ d = d1) \/ (diamond_kind d1 = diamond_kind d2 /\ d = comb d1 d2))) \/
     (infer_itvs = true /\ exists d1 d2, oct_find p st1 = Some d1 /\ oct_find p st2 = None /\
        infer_diamond_opt p st2 = Some d2 /\
        diamond_kind d1 = diamond_kind d2 /\ d = comb d1 d2) \/
     (infer_itvs = true /\ exists d1 d2, oct_find p st1 = None /\ oct_find p st2 = Some d2 /\
        infer_diamond_opt p st1 = Some d1 /\
        diamond_kind d1 = diamond_kind d2 /\ d = comb d1 d2))).
Proof.
  intros h comb infer_itvs st1 st2 Hh Hwf1 Hwf2.
  pose proof Hh as Hh_save.
  destruct Hh as (Hir & Hfr & Hvd & Hio & Hfo & _).
  destruct Hwf1 as (Hwo1 & Ho1 & _).
  destruct Hwf2 as (Hwo2 & Ho2 & _).
  set (f_l := fun x row =>
    if infer_itvs then
      let r := infer_row_with_other_hc h comb true st2 x row in
      if pt_is_empty r then None else Some r
    else None).
  set (f_r := fun x row =>
    if infer_itvs then
      let r := infer_row_with_other_hc h comb false st1 x row in
      if pt_is_empty r then None else Some r
    else None).
  pose proof (pt_generic_merge_hc_spec h.(hc_intern_oct)
                (fun a b => if h.(hc_fast_eq_oct) a b then Some a else None)
                (fun a => if infer_itvs then infer_octs_with_other_hc h comb true st2 a else Empty)
                (fun b => if infer_itvs then infer_octs_with_other_hc h comb false st1 b else Empty)
                (fun x r1 r2 => merge_row_join_like_hc h comb infer_itvs st1 st2 x r1 r2)
                f_l f_r Hio) as Hspec.
  assert (Hleft : forall t, wf_ptree t ->
    wf_ptree (if infer_itvs then infer_octs_with_other_hc h comb true st2 t else Empty) /\
    forall k, pt_find k (if infer_itvs then infer_octs_with_other_hc h comb true st2 t else Empty) =
              match pt_find k t with Some a => f_l k a | None => None end).
  { intros t Hwt. destruct infer_itvs.
    - unfold infer_octs_with_other_hc. apply pt_filter_map_hc_wf_and_find; assumption.
    - split; [constructor | intro k; destruct (pt_find k t); reflexivity]. }
  assert (Hright : forall t, wf_ptree t ->
    wf_ptree (if infer_itvs then infer_octs_with_other_hc h comb false st1 t else Empty) /\
    forall k, pt_find k (if infer_itvs then infer_octs_with_other_hc h comb false st1 t else Empty) =
              match pt_find k t with Some b => f_r k b | None => None end).
  { intros t Hwt. destruct infer_itvs.
    - unfold infer_octs_with_other_hc. apply pt_filter_map_hc_wf_and_find; assumption.
    - split; [constructor | intro k; destruct (pt_find k t); reflexivity]. }
  assert (Hfast : forall a b res, wf_ptree a -> wf_ptree b ->
    (if h.(hc_fast_eq_oct) a b then Some a else None) = Some res ->
    wf_ptree res /\
    forall k, pt_find k res =
              merge_spec f_l f_r (fun x r1 r2 => merge_row_join_like_hc h comb infer_itvs st1 st2 x r1 r2)
                k (pt_find k a) (pt_find k b)).
  { intros a b res Hwa Hwb Hfs. destruct (h.(hc_fast_eq_oct) a b) eqn:Eab; [| discriminate].
    inversion Hfs; subst res. split; [exact Hwa |].
    intro k. rewrite <- (Hfo a b Eab k). unfold merge_spec.
    destruct (pt_find k a) as [r|]; [| reflexivity].
    unfold merge_row_join_like_hc.
    destruct (h.(hc_fast_eq_row) r r); [reflexivity |].
    rewrite (pt_equal_refl_any _ _ _ diamond_eqb_refl r). reflexivity. }
  destruct (Hspec Hleft Hright Hfast st1.(os_octs) st2.(os_octs) Hwo1 Hwo2) as [Hwf_m Hfind_m].
  simpl. unfold merge_octs_join_like_hc.
  split; [exact Hwf_m | split].
  - intros x row Hx. rewrite Hfind_m in Hx. unfold merge_spec in Hx.
    destruct (pt_find x st1.(os_octs)) as [r1|] eqn:E1; destruct (pt_find x st2.(os_octs)) as [r2|] eqn:E2;
      [| | | discriminate].
    + destruct (Ho1 x r1 E1) as [Hwr1 [Hne1 _]]. destruct (Ho2 x r2 E2) as [Hwr2 [Hne2 _]].
      pose proof (merge_row_join_like_hc_spec h comb infer_itvs st1 st2 x r1 r2 Hh_save Hwr1 Hwr2) as Hmr.
      rewrite Hx in Hmr. destruct Hmr as [Hwfr [Hne _]].
      split; [exact Hwfr | exact (Hne Hne1 Hne2)].
    + unfold f_l in Hx. destruct infer_itvs; [| discriminate].
      destruct (Ho1 x r1 E1) as [Hwr1 _].
      destruct (infer_row_with_other_hc_spec h comb true st2 x r1 Hh_save Hwr1) as [Hwfr _].
      destruct (pt_is_empty (infer_row_with_other_hc h comb true st2 x r1)) eqn:Eemp; [discriminate |].
      inversion Hx; subst. split; [exact Hwfr | intro He; rewrite He in Eemp; discriminate].
    + unfold f_r in Hx. destruct infer_itvs; [| discriminate].
      destruct (Ho2 x r2 E2) as [Hwr2 _].
      destruct (infer_row_with_other_hc_spec h comb false st1 x r2 Hh_save Hwr2) as [Hwfr _].
      destruct (pt_is_empty (infer_row_with_other_hc h comb false st1 x r2)) eqn:Eemp; [discriminate |].
      inversion Hx; subst. split; [exact Hwfr | intro He; rewrite He in Eemp; discriminate].
  - intros [x y] d Hxy; simpl in Hxy.
    destruct (pt_find x (pt_generic_merge_hc _ _ _ _ _ st1.(os_octs) st2.(os_octs))) as [row|] eqn:Ex;
      [| discriminate].
    rewrite Hfind_m in Ex. unfold merge_spec in Ex.
    destruct (pt_find x st1.(os_octs)) as [r1|] eqn:E1; destruct (pt_find x st2.(os_octs)) as [r2|] eqn:E2;
      [| | | discriminate].
    + destruct (Ho1 x r1 E1) as [Hwr1 [_ Hr1]]. destruct (Ho2 x r2 E2) as [Hwr2 [_ Hr2]].
      pose proof (merge_row_join_like_hc_spec h comb infer_itvs st1 st2 x r1 r2 Hh_save Hwr1 Hwr2) as Hmr.
      rewrite Ex in Hmr. destruct Hmr as [_ [_ Hfind_r]].
      destruct (Hfind_r y d Hxy) as
        [[d1 [d2 [Ey1 [Ey2 Hd]]]]
        | [[Hi [d1 [d2 [Ey1 [Ey2 [Hinf [Hk Hd]]]]]]]
          | [Hi [d1 [d2 [Ey1 [Ey2 [Hinf [Hk Hd]]]]]]]]].
      * split; [exact (proj1 (Hr1 y d1 Ey1)) |].
        left. exists d1, d2. unfold oct_find; simpl. rewrite E1, E2, Ey1, Ey2. auto.
      * split; [exact (proj1 (Hr1 y d1 Ey1)) |].
        right; left. split; [exact Hi |]. exists d1, d2. unfold oct_find; simpl. rewrite E1, E2, Ey1, Ey2. auto.
      * split; [exact (proj1 (Hr2 y d2 Ey2)) |].
        right; right. split; [exact Hi |]. exists d1, d2. unfold oct_find; simpl. rewrite E1, E2, Ey1, Ey2. auto.
    + unfold f_l in Ex. destruct infer_itvs; [| discriminate].
      destruct (Ho1 x r1 E1) as [Hwr1 [_ Hr1]].
      destruct (infer_row_with_other_hc_spec h comb true st2 x r1 Hh_save Hwr1) as [_ Hfind_r].
      destruct (pt_is_empty (infer_row_with_other_hc h comb true st2 x r1)); [discriminate |].
      inversion Ex; subst row. rewrite Hfind_r in Hxy.
      destruct (pt_find y r1) as [d1|] eqn:Ey1; [| discriminate].
      destruct (infer_diamond_opt (mk_pair x y) st2) as [d2|] eqn:Hinf; [| discriminate].
      destruct (var_kind_eqb (diamond_kind d1) (diamond_kind d2)) eqn:Hk; [| discriminate].
      apply var_kind_eqb_eq in Hk. cbv zeta in Hxy; simpl in Hxy.
      destruct (diamond_is_top (comb d1 d2)); [discriminate |].
      inversion Hxy; subst d.
      split; [exact (proj1 (Hr1 y d1 Ey1)) |].
      right; left. split; [reflexivity |]. exists d1, d2.
      unfold oct_find; simpl. rewrite E1, E2, Ey1. auto.
    + unfold f_r in Ex. destruct infer_itvs; [| discriminate].
      destruct (Ho2 x r2 E2) as [Hwr2 [_ Hr2]].
      destruct (infer_row_with_other_hc_spec h comb false st1 x r2 Hh_save Hwr2) as [_ Hfind_r].
      destruct (pt_is_empty (infer_row_with_other_hc h comb false st1 x r2)); [discriminate |].
      inversion Ex; subst row. rewrite Hfind_r in Hxy.
      destruct (pt_find y r2) as [d2|] eqn:Ey2; [| discriminate].
      destruct (infer_diamond_opt (mk_pair x y) st1) as [d1|] eqn:Hinf; [| discriminate].
      destruct (var_kind_eqb (diamond_kind d2) (diamond_kind d1)) eqn:Hk; [| discriminate].
      apply var_kind_eqb_eq in Hk. cbv zeta in Hxy; simpl in Hxy.
      destruct (diamond_is_top (comb d1 d2)); [discriminate |].
      inversion Hxy; subst d.
      split; [exact (proj1 (Hr2 y d2 Ey2)) |].
      right; right. split; [reflexivity |]. exists d1, d2.
      unfold oct_find; simpl. rewrite E1, E2, Ey2.
      repeat split; try assumption; symmetry; exact Hk.
Qed.

Lemma merge_itvs_join_like_hc_spec : forall h comb m1 m2,
  wf_oct_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  wf_ptree (merge_itvs_join_like_hc h comb m1 m2) /\
  forall v ov, pt_find v (merge_itvs_join_like_hc h comb m1 m2) = Some ov ->
    exists ov1 ov2, pt_find v m1 = Some ov1 /\ pt_find v m2 = Some ov2 /\
      ((ov1 = ov2 /\ ov = ov1) \/ (ov_kind ov1 = ov_kind ov2 /\ ov = comb ov1 ov2)).
Proof.
  intros h comb m1 m2 Hh Hm1 Hm2.
  destruct Hh as (_ & _ & _ & _ & _ & Hii & Hfi & Hvo & _).
  unfold merge_itvs_join_like_hc.
  assert (Hidem : forall (k : Z) v, oct_ov_comb_opt h comb v v = Some v).
  { intros k v. unfold oct_ov_comb_opt. destruct (h.(hc_val_eq_ov) v v); [reflexivity |].
    rewrite ov_eqb_refl. reflexivity. }
  destruct (pt_inter_hc_spec h.(hc_intern_itv) h.(hc_fast_eq_itv) h.(hc_val_eq_ov)
              (fun _ v1 v2 => oct_ov_comb_opt h comb v1 v2) Hii Hfi Hvo Hidem m1 m2 Hm1 Hm2)
    as [Hwf Hfind].
  split; [exact Hwf |].
  intros v ov Hf. rewrite Hfind in Hf.
  destruct (pt_find v m1) as [v1|] eqn:E1; destruct (pt_find v m2) as [v2|] eqn:E2; try discriminate.
  exists v1, v2. repeat split; try reflexivity.
  unfold oct_ov_comb_opt in Hf.
  destruct (h.(hc_val_eq_ov) v1 v2) eqn:Ev.
  - left. split; [exact (Hvo v1 v2 Ev) | congruence].
  - destruct (ov_eqb v1 v2) eqn:Eo.
    + left. split; [apply ov_eqb_eq; exact Eo | congruence].
    + destruct (var_kind_eqb (ov_kind v1) (ov_kind v2)) eqn:Hk; [| discriminate].
      apply var_kind_eqb_eq in Hk.
      destruct (ov_is_top (comb v1 v2)); [discriminate | right; split; [exact Hk | congruence]].
Qed.

Lemma dep_union_hc_wf : forall h d1 d2,
  wf_oct_hc_hooks h ->
  wf_ptree d1 -> (forall v s, pt_find v d1 = Some s -> wf_pset s) ->
  wf_ptree d2 -> (forall v s, pt_find v d2 = Some s -> wf_pset s) ->
  wf_ptree (dep_union_hc h d1 d2) /\
  (forall v s, pt_find v (dep_union_hc h d1 d2) = Some s -> wf_pset s).
Proof.
  intros h d1 d2 Hh Hw1 Hs1 Hw2 Hs2.
  destruct Hh as (_ & _ & _ & _ & _ & _ & _ & _ & Hips & Hfps & Hipm & Hfpm & _).
  unfold dep_union_hc.
  pose proof (pt_widen_hc_spec h.(hc_intern_pmap) h.(hc_fast_eq_pmap) (fun _ _ => false)
                (fun _ s1 s2 => if h.(hc_fast_eq_pset) s1 s2 then s1 else ps_union_hc h.(hc_intern_pset) h.(hc_fast_eq_pset) s1 s2)
                Hipm Hfpm (fun _ _ H => ltac:(discriminate)) d1 d2 Hw1 Hw2) as [Hwf Hfind].
  split; [exact Hwf |].
  intros v s Hf. specialize (Hfind v).
  destruct (pt_find v d1) as [s1|] eqn:E1; destruct (pt_find v d2) as [s2|] eqn:E2.
  - destruct Hfind as [H1 | [_ H2]].
    + rewrite H1 in Hf. inversion Hf; subst s.
      destruct (h.(hc_fast_eq_pset) s1 s2); [exact (Hs1 v s1 E1) |].
      unfold ps_union_hc.
      exact (proj1 (pt_join_hc_spec h.(hc_intern_pset) h.(hc_fast_eq_pset) (fun _ _ => true)
                      (fun _ _ _ => tt) Hips Hfps
                      (fun a b _ => match a, b with tt, tt => eq_refl end)
                      (fun _ a => match a with tt => eq_refl end)
                      s1 s2 (Hs1 v s1 E1) (Hs2 v s2 E2))).
    + rewrite H2 in Hf. inversion Hf; subst s. exact (Hs1 v s1 E1).
  - rewrite Hfind in Hf. inversion Hf; subst s. exact (Hs1 v s1 E1).
  - rewrite Hfind in Hf. inversion Hf; subst s. exact (Hs2 v s2 E2).
  - rewrite Hfind in Hf. discriminate.
Qed.

Lemma oct_join_like_hc_wf : forall h comb_d comb_v infer_itvs st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  (forall d1 d2, wf_diamond d1 -> wf_diamond d2 -> diamond_kind d1 = diamond_kind d2 -> wf_diamond (comb_d d1 d2)) ->
  (forall v1 v2, wf_oct_val v1 -> wf_oct_val v2 -> ov_kind v1 = ov_kind v2 -> wf_oct_val (comb_v v1 v2)) ->
  let octs := merge_octs_join_like_hc h comb_d infer_itvs st1 st2 in
  let itvs := merge_itvs_join_like_hc h comb_v st1.(os_itvs) st2.(os_itvs) in
  let rels :=
    if h.(hc_fast_eq_oct) octs st1.(os_octs) then st1.(os_rels)
    else if h.(hc_fast_eq_oct) octs st2.(os_octs) then st2.(os_rels)
    else rels_from_octs_hc h octs in
  let deps := dep_union_hc h st1.(os_deps) st2.(os_deps) in
  wf_oct (mk_oct_state octs itvs rels deps).
Proof.
  intros h comb_d comb_v infer_itvs st1 st2 Hh Hwf1 Hwf2 Hcd Hcv.
  pose proof Hh as Hh_save.
  destruct Hh as (_ & _ & _ & _ & Hfo & _).
  pose proof Hwf1 as (Hwo1 & Ho1 & Hwi1 & Hi1 & Hwr1 & Hr1 & Hwd1 & Hd1).
  pose proof Hwf2 as (Hwo2 & Ho2 & Hwi2 & Hi2 & Hwr2 & Hr2 & Hwd2 & Hd2).
  destruct (merge_octs_join_like_hc_spec h comb_d infer_itvs st1 st2 Hh_save Hwf1 Hwf2)
    as (Hwo_m & Hrows_m & Hfind_m).
  destruct (merge_itvs_join_like_hc_spec h comb_v st1.(os_itvs) st2.(os_itvs) Hh_save Hwi1 Hwi2)
    as [Hwi_m Hfi_m].
  destruct (dep_union_hc_wf h st1.(os_deps) st2.(os_deps) Hh_save Hwd1 Hd1 Hwd2 Hd2)
    as [Hwd_m Hd_m].
  set (octs := merge_octs_join_like_hc h comb_d infer_itvs st1 st2) in *.
  assert (Hwr_all : forall x row, pt_find x octs = Some row -> wf_ptree row)
    by (intros x row Ex; exact (proj1 (Hrows_m x row Ex))).
  pose proof (rels_from_octs_hc_spec h octs Hh_save Hwo_m Hwr_all) as [Hwr_r [Hr_r Hmem_r]].
  assert (Hrel_ok :
    let rels :=
      if h.(hc_fast_eq_oct) octs st1.(os_octs) then st1.(os_rels)
      else if h.(hc_fast_eq_oct) octs st2.(os_octs) then st2.(os_rels)
      else rels_from_octs_hc h octs in
    wf_ptree rels /\
    (forall v s, pt_find v rels = Some s -> wf_pset s) /\
    (forall x row y d, pt_find x octs = Some row -> pt_find y row = Some d ->
      ps_mem y (match pt_find x rels with None => ps_empty | Some s => s end) = true /\
      ps_mem x (match pt_find y rels with None => ps_empty | Some s => s end) = true)).
  { destruct (h.(hc_fast_eq_oct) octs st1.(os_octs)) eqn:E1.
    - split; [exact Hwr1 | split; [exact Hr1 |]].
      intros x row y d Hx Hy. rewrite (Hfo _ _ E1 x) in Hx.
      destruct (Ho1 x row Hx) as (_ & _ & Horig). destruct (Horig y d Hy) as (_ & _ & Hm1 & Hm2).
      split; assumption.
    - destruct (h.(hc_fast_eq_oct) octs st2.(os_octs)) eqn:E2.
      + split; [exact Hwr2 | split; [exact Hr2 |]].
        intros x row y d Hx Hy. rewrite (Hfo _ _ E2 x) in Hx.
        destruct (Ho2 x row Hx) as (_ & _ & Horig). destruct (Horig y d Hy) as (_ & _ & Hm1 & Hm2).
        split; assumption.
      + split; [exact Hwr_r | split; [exact Hr_r | exact Hmem_r]]. }
  destruct Hrel_ok as [Hwr_f [Hr_f Hmem_f]].
  unfold wf_oct, rel_find_set; cbn [os_octs os_itvs os_rels os_deps].
  split; [exact Hwo_m | split; [| split; [exact Hwi_m | split; [| split; [exact Hwr_f | split; [exact Hr_f | split; [exact Hwd_m | exact Hd_m]]]]]]].
  - intros x row Ex. destruct (Hrows_m x row Ex) as [Hwfr Hne].
    split; [exact Hwfr | split; [exact Hne |]].
    intros y d Ey.
    assert (Hxy : (match pt_find (mk_pair x y).(vp_fst) octs with None => None | Some r => pt_find (mk_pair x y).(vp_snd) r end) = Some d)
      by (simpl; rewrite Ex; exact Ey).
    destruct (Hfind_m (mk_pair x y) d Hxy) as [Hp Hcase].
    destruct (Hmem_f x row y d Ex Ey) as [Hm1 Hm2].
    split; [exact Hp | split; [| split; [exact Hm1 | exact Hm2]]].
    destruct Hcase as
      [[d1 [d2 [F1 [F2 [[<- ->] | [Hk ->]]]]]]
      | [[_ [d1 [d2 [F1 [_ [Hinf [Hk ->]]]]]]]
        | [_ [d1 [d2 [_ [F2 [Hinf [Hk ->]]]]]]]]].
    + exact (proj1 (proj2 (wf_oct_find_inv st1 _ d1 Hwf1 F1))).
    + apply Hcd; [exact (proj1 (proj2 (wf_oct_find_inv st1 _ d1 Hwf1 F1)))
                 | exact (proj1 (proj2 (wf_oct_find_inv st2 _ d2 Hwf2 F2))) | exact Hk].
    + apply Hcd; [exact (proj1 (proj2 (wf_oct_find_inv st1 _ d1 Hwf1 F1)))
                 | exact (infer_diamond_opt_wf _ st2 d2 Hwf2 Hinf) | exact Hk].
    + apply Hcd; [exact (infer_diamond_opt_wf _ st1 d1 Hwf1 Hinf)
                 | exact (proj1 (proj2 (wf_oct_find_inv st2 _ d2 Hwf2 F2))) | exact Hk].
  - intros v ov Hf.
    destruct (Hfi_m v ov Hf) as [v1 [v2 [F1 [F2 [[<- ->] | [Hk ->]]]]]].
    + exact (Hi1 v v1 F1).
    + apply Hcv; [exact (Hi1 v v1 F1) | exact (Hi2 v v2 F2) | exact Hk].
Qed.

Theorem oct_join_hc_wf : forall h infer_itvs st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  wf_oct (oct_join_hc h infer_itvs st1 st2).
Proof.
  intros h infer_itvs st1 st2 Hh Hwf1 Hwf2.
  apply oct_join_like_hc_wf; try assumption.
  - intros d1 d2 H1 H2 Hk. apply diamond_join_wf; assumption.
  - intros v1 v2 H1 H2 Hk. apply ov_join_wf; assumption.
Qed.

Theorem oct_join_wf : forall infer_itvs st1 st2,
  wf_oct st1 -> wf_oct st2 -> wf_oct (oct_join infer_itvs st1 st2).
Proof.
  intros infer_itvs st1 st2. exact (oct_join_hc_wf oct_hc_default infer_itvs st1 st2 oct_hc_default_wf).
Qed.

Theorem oct_widen_hc_wf : forall h infer_itvs hints st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  wf_oct (oct_widen_hc h infer_itvs hints st1 st2).
Proof.
  intros h infer_itvs hints st1 st2 Hh Hwf1 Hwf2.
  apply oct_join_like_hc_wf; try assumption.
  - intros d1 d2 H1 H2 Hk. apply diamond_widen_wf; assumption.
  - intros v1 v2 H1 H2 Hk. apply ov_widen_wf; assumption.
Qed.

Theorem oct_widen_wf : forall infer_itvs hints st1 st2,
  wf_oct st1 -> wf_oct st2 -> wf_oct (oct_widen infer_itvs hints st1 st2).
Proof.
  intros infer_itvs hints st1 st2. exact (oct_widen_hc_wf oct_hc_default infer_itvs hints st1 st2 oct_hc_default_wf).
Qed.

Theorem oct_join_hc_sound_int : forall h infer_itvs st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  forall e, (gamma_oct st1 e \/ gamma_oct st2 e) ->
    gamma_oct (oct_join_hc h infer_itvs st1 st2) e.
Proof.
  intros h infer_itvs st1 st2 Hh Hwf1 Hwf2 Hint1 Hint2 e Hge.
  destruct (merge_octs_join_like_hc_spec h diamond_join infer_itvs st1 st2 Hh Hwf1 Hwf2)
    as (_ & _ & Hfo).
  pose proof Hwf1 as (_ & _ & Hwi1 & _). pose proof Hwf2 as (_ & _ & Hwi2 & _).
  destruct (merge_itvs_join_like_hc_spec h ov_join st1.(os_itvs) st2.(os_itvs) Hh Hwi1 Hwi2)
    as [_ Hfi].
  assert (Hwf1' : wf_oct st1) by exact Hwf1.
  assert (Hwf2' : wf_oct st2) by exact Hwf2.
  split.
  - intros p d Hf. unfold oct_join_hc, oct_find in Hf; simpl in Hf.
    destruct (Hfo p d Hf) as [_ Hcase].
    destruct Hcase as
      [[d1 [d2 [F1 [F2 [[<- ->] | [_ ->]]]]]]
      | [[_ [d1 [d2 [F1 [_ [Hinf [_ ->]]]]]]]
        | [_ [d1 [d2 [_ [F2 [Hinf [_ ->]]]]]]]]].
    + destruct Hge as [[Ho1 _] | [Ho2 _]]; [exact (Ho1 p _ F1) | exact (Ho2 p _ F2)].
    + pose proof (wf_oct_find_inv st1 p d1 Hwf1' F1) as (_ & Hwd1 & _).
      pose proof (wf_oct_find_inv st2 p d2 Hwf2' F2) as (_ & Hwd2 & _).
      pose proof (proj1 Hint1 p d1 F1) as Hk1. pose proof (proj1 Hint2 p d2 F2) as Hk2.
      destruct d1 as [[a1|?] [s1|?]]; destruct d2 as [[a2|?] [s2|?]];
        destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hge as [[Ho1 _] | [Ho2 _]].
      * pose proof (Ho1 p _ F1) as Hg1.
        destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?]; simpl in *; try (destruct Hg1; contradiction).
        exact (diamond_join_sound_int a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy (or_introl Hg1)).
      * pose proof (Ho2 p _ F2) as Hg2.
        destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?]; simpl in *; try (destruct Hg2; contradiction).
        exact (diamond_join_sound_int a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy (or_intror Hg2)).
    + pose proof (wf_oct_find_inv st1 p d1 Hwf1' F1) as (_ & Hwd1 & _).
      pose proof (infer_diamond_opt_wf p st2 d2 Hwf2' Hinf) as Hwd2.
      pose proof (proj1 Hint1 p d1 F1) as Hk1. pose proof (infer_diamond_opt_int_only p st2 d2 Hint2 Hinf) as Hk2.
      destruct d1 as [[a1|?] [s1|?]]; destruct d2 as [[a2|?] [s2|?]];
        destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hge as [Hg1 | Hg2].
      * pose proof (proj1 Hg1 p _ F1) as Hgd1.
        destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?]; simpl in *; try (destruct Hgd1; contradiction).
        exact (diamond_join_sound_int a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy (or_introl Hgd1)).
      * pose proof (infer_diamond_opt_sound_int p st2 _ e Hwf2' Hint2 Hg2 Hinf) as Hgd2.
        destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?]; simpl in *; try (destruct Hgd2; contradiction).
        exact (diamond_join_sound_int a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy (or_intror Hgd2)).
    + pose proof (infer_diamond_opt_wf p st1 d1 Hwf1' Hinf) as Hwd1.
      pose proof (wf_oct_find_inv st2 p d2 Hwf2' F2) as (_ & Hwd2 & _).
      pose proof (infer_diamond_opt_int_only p st1 d1 Hint1 Hinf) as Hk1. pose proof (proj1 Hint2 p d2 F2) as Hk2.
      destruct d1 as [[a1|?] [s1|?]]; destruct d2 as [[a2|?] [s2|?]];
        destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hge as [Hg1 | Hg2].
      * pose proof (infer_diamond_opt_sound_int p st1 _ e Hwf1' Hint1 Hg1 Hinf) as Hgd1.
        destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?]; simpl in *; try (destruct Hgd1; contradiction).
        exact (diamond_join_sound_int a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy (or_introl Hgd1)).
      * pose proof (proj1 Hg2 p _ F2) as Hgd2.
        destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?]; simpl in *; try (destruct Hgd2; contradiction).
        exact (diamond_join_sound_int a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy (or_intror Hgd2)).
  - intros v ov Hf. unfold oct_join_hc, itv_find in Hf; simpl in Hf.
    destruct (Hfi v ov Hf) as [v1 [v2 [F1 [F2 [[<- ->] | [_ ->]]]]]].
    + destruct Hge as [[_ Hi1] | [_ Hi2]]; [exact (Hi1 v _ F1) | exact (Hi2 v _ F2)].
    + pose proof (wf_oct_itv_inv st1 v v1 Hwf1' F1) as Hw1.
      pose proof (wf_oct_itv_inv st2 v v2 Hwf2' F2) as Hw2.
      pose proof (proj2 Hint1 v v1 F1) as Hk1. pose proof (proj2 Hint2 v v2 F2) as Hk2.
      destruct v1 as [t1|?]; destruct v2 as [t2|?]; simpl in *; try discriminate.
      destruct Hge as [[_ Hi1] | [_ Hi2]].
      * pose proof (Hi1 v _ F1) as Hg1.
        destruct (e v) as [vx|?]; simpl in *; try contradiction.
        exact (ov_join_sound_int t1 t2 Hw1 Hw2 vx (or_introl Hg1)).
      * pose proof (Hi2 v _ F2) as Hg2.
        destruct (e v) as [vx|?]; simpl in *; try contradiction.
        exact (ov_join_sound_int t1 t2 Hw1 Hw2 vx (or_intror Hg2)).
Qed.

Theorem oct_join_sound_int : forall infer_itvs st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  forall e, (gamma_oct st1 e \/ gamma_oct st2 e) ->
    gamma_oct (oct_join infer_itvs st1 st2) e.
Proof.
  intros infer_itvs st1 st2. exact (oct_join_hc_sound_int oct_hc_default infer_itvs st1 st2 oct_hc_default_wf).
Qed.

Theorem oct_join_hc_sound : forall h infer_itvs st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  forall e, (gamma_oct st1 e \/ gamma_oct st2 e) ->
    gamma_oct (oct_join_hc h infer_itvs st1 st2) e.
Proof.
  intros h infer_itvs st1 st2 Hh Hwf1 Hwf2 e Hge.
  destruct (merge_octs_join_like_hc_spec h diamond_join infer_itvs st1 st2 Hh Hwf1 Hwf2)
    as (_ & _ & Hfo).
  pose proof Hwf1 as (_ & _ & Hwi1 & _). pose proof Hwf2 as (_ & _ & Hwi2 & _).
  destruct (merge_itvs_join_like_hc_spec h ov_join st1.(os_itvs) st2.(os_itvs) Hh Hwi1 Hwi2)
    as [_ Hfi].
  split.
  - intros p d Hf. unfold oct_join_hc, oct_find in Hf; simpl in Hf.
    destruct (Hfo p d Hf) as [_ Hcase].
    destruct Hcase as
      [[d1 [d2 [F1 [F2 [[<- ->] | [Hk ->]]]]]]
      | [[_ [d1 [d2 [F1 [_ [Hinf [Hk ->]]]]]]]
        | [_ [d1 [d2 [_ [F2 [Hinf [Hk ->]]]]]]]]].
    + destruct Hge as [[Ho1 _] | [Ho2 _]]; [exact (Ho1 p _ F1) | exact (Ho2 p _ F2)].
    + apply diamond_join_sound;
        [exact (proj1 (proj2 (wf_oct_find_inv st1 p d1 Hwf1 F1)))
        | exact (proj1 (proj2 (wf_oct_find_inv st2 p d2 Hwf2 F2))) | exact Hk |].
      destruct Hge as [[Ho1 _] | [Ho2 _]]; [left; exact (Ho1 p _ F1) | right; exact (Ho2 p _ F2)].
    + apply diamond_join_sound;
        [exact (proj1 (proj2 (wf_oct_find_inv st1 p d1 Hwf1 F1)))
        | exact (infer_diamond_opt_wf p st2 d2 Hwf2 Hinf) | exact Hk |].
      destruct Hge as [Hg1 | Hg2];
        [left; exact (proj1 Hg1 p _ F1) | right; exact (infer_diamond_opt_sound p st2 d2 e Hwf2 Hg2 Hinf)].
    + apply diamond_join_sound;
        [exact (infer_diamond_opt_wf p st1 d1 Hwf1 Hinf)
        | exact (proj1 (proj2 (wf_oct_find_inv st2 p d2 Hwf2 F2))) | exact Hk |].
      destruct Hge as [Hg1 | Hg2];
        [left; exact (infer_diamond_opt_sound p st1 d1 e Hwf1 Hg1 Hinf) | right; exact (proj1 Hg2 p _ F2)].
  - intros v ov Hf. unfold oct_join_hc, itv_find in Hf; simpl in Hf.
    destruct (Hfi v ov Hf) as [v1 [v2 [F1 [F2 [[<- ->] | [Hk ->]]]]]].
    + destruct Hge as [[_ Hi1] | [_ Hi2]]; [exact (Hi1 v _ F1) | exact (Hi2 v _ F2)].
    + apply ov_join_sound;
        [exact (wf_oct_itv_inv st1 v v1 Hwf1 F1) | exact (wf_oct_itv_inv st2 v v2 Hwf2 F2) | exact Hk |].
      destruct Hge as [[_ Hi1] | [_ Hi2]]; [left; exact (Hi1 v _ F1) | right; exact (Hi2 v _ F2)].
Qed.

Theorem oct_join_sound : forall infer_itvs st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  forall e, (gamma_oct st1 e \/ gamma_oct st2 e) ->
    gamma_oct (oct_join infer_itvs st1 st2) e.
Proof.
  intros infer_itvs st1 st2. exact (oct_join_hc_sound oct_hc_default infer_itvs st1 st2 oct_hc_default_wf).
Qed.

Theorem oct_widen_hc_sound_int : forall h infer_itvs hints st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  forall e, (gamma_oct st1 e \/ gamma_oct st2 e) ->
    gamma_oct (oct_widen_hc h infer_itvs hints st1 st2) e.
Proof.
  intros h infer_itvs hints st1 st2 Hh Hwf1 Hwf2 Hint1 Hint2 e Hge.
  destruct (merge_octs_join_like_hc_spec h (diamond_widen hints) infer_itvs st1 st2 Hh Hwf1 Hwf2)
    as (_ & _ & Hfo).
  pose proof Hwf1 as (_ & _ & Hwi1 & _). pose proof Hwf2 as (_ & _ & Hwi2 & _).
  destruct (merge_itvs_join_like_hc_spec h (ov_widen hints) st1.(os_itvs) st2.(os_itvs) Hh Hwi1 Hwi2)
    as [_ Hfi].
  split.
  - intros p d Hf. unfold oct_widen_hc, oct_find in Hf; simpl in Hf.
    destruct (Hfo p d Hf) as [_ Hcase].
    destruct Hcase as
      [[d1 [d2 [F1 [F2 [[<- ->] | [_ ->]]]]]]
      | [[_ [d1 [d2 [F1 [_ [Hinf [_ ->]]]]]]]
        | [_ [d1 [d2 [_ [F2 [Hinf [_ ->]]]]]]]]].
    + destruct Hge as [[Ho1 _] | [Ho2 _]]; [exact (Ho1 p _ F1) | exact (Ho2 p _ F2)].
    + pose proof (wf_oct_find_inv st1 p d1 Hwf1 F1) as (_ & Hwd1 & _).
      pose proof (wf_oct_find_inv st2 p d2 Hwf2 F2) as (_ & Hwd2 & _).
      pose proof (proj1 Hint1 p d1 F1) as Hk1. pose proof (proj1 Hint2 p d2 F2) as Hk2.
      destruct d1 as [[a1|?] [s1|?]]; destruct d2 as [[a2|?] [s2|?]];
        destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hge as [[Ho1 _] | [Ho2 _]].
      * pose proof (Ho1 p _ F1) as Hg1.
        destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?]; simpl in *; try (destruct Hg1; contradiction).
        exact (diamond_widen_sound_int hints a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy (or_introl Hg1)).
      * pose proof (Ho2 p _ F2) as Hg2.
        destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?]; simpl in *; try (destruct Hg2; contradiction).
        exact (diamond_widen_sound_int hints a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy (or_intror Hg2)).
    + pose proof (wf_oct_find_inv st1 p d1 Hwf1 F1) as (_ & Hwd1 & _).
      pose proof (infer_diamond_opt_wf p st2 d2 Hwf2 Hinf) as Hwd2.
      pose proof (proj1 Hint1 p d1 F1) as Hk1. pose proof (infer_diamond_opt_int_only p st2 d2 Hint2 Hinf) as Hk2.
      destruct d1 as [[a1|?] [s1|?]]; destruct d2 as [[a2|?] [s2|?]];
        destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hge as [Hg1 | Hg2].
      * pose proof (proj1 Hg1 p _ F1) as Hgd1.
        destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?]; simpl in *; try (destruct Hgd1; contradiction).
        exact (diamond_widen_sound_int hints a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy (or_introl Hgd1)).
      * pose proof (infer_diamond_opt_sound_int p st2 _ e Hwf2 Hint2 Hg2 Hinf) as Hgd2.
        destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?]; simpl in *; try (destruct Hgd2; contradiction).
        exact (diamond_widen_sound_int hints a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy (or_intror Hgd2)).
    + pose proof (infer_diamond_opt_wf p st1 d1 Hwf1 Hinf) as Hwd1.
      pose proof (wf_oct_find_inv st2 p d2 Hwf2 F2) as (_ & Hwd2 & _).
      pose proof (infer_diamond_opt_int_only p st1 d1 Hint1 Hinf) as Hk1. pose proof (proj1 Hint2 p d2 F2) as Hk2.
      destruct d1 as [[a1|?] [s1|?]]; destruct d2 as [[a2|?] [s2|?]];
        destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
        unfold diamond_kind in *; simpl in *; try discriminate.
      destruct Hge as [Hg1 | Hg2].
      * pose proof (infer_diamond_opt_sound_int p st1 _ e Hwf1 Hint1 Hg1 Hinf) as Hgd1.
        destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?]; simpl in *; try (destruct Hgd1; contradiction).
        exact (diamond_widen_sound_int hints a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy (or_introl Hgd1)).
      * pose proof (proj1 Hg2 p _ F2) as Hgd2.
        destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?]; simpl in *; try (destruct Hgd2; contradiction).
        exact (diamond_widen_sound_int hints a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy (or_intror Hgd2)).
  - intros v ov Hf. unfold oct_widen_hc, itv_find in Hf; simpl in Hf.
    destruct (Hfi v ov Hf) as [v1 [v2 [F1 [F2 [[<- ->] | [_ ->]]]]]].
    + destruct Hge as [[_ Hi1] | [_ Hi2]]; [exact (Hi1 v _ F1) | exact (Hi2 v _ F2)].
    + pose proof (wf_oct_itv_inv st1 v v1 Hwf1 F1) as Hw1.
      pose proof (wf_oct_itv_inv st2 v v2 Hwf2 F2) as Hw2.
      pose proof (proj2 Hint1 v v1 F1) as Hk1. pose proof (proj2 Hint2 v v2 F2) as Hk2.
      destruct v1 as [t1|?]; destruct v2 as [t2|?]; simpl in *; try discriminate.
      destruct Hge as [[_ Hi1] | [_ Hi2]].
      * pose proof (Hi1 v _ F1) as Hg1.
        destruct (e v) as [vx|?]; simpl in *; try contradiction.
        exact (ov_widen_sound_int hints t1 t2 Hw1 Hw2 vx (or_introl Hg1)).
      * pose proof (Hi2 v _ F2) as Hg2.
        destruct (e v) as [vx|?]; simpl in *; try contradiction.
        exact (ov_widen_sound_int hints t1 t2 Hw1 Hw2 vx (or_intror Hg2)).
Qed.

Theorem oct_widen_sound_int : forall infer_itvs hints st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  forall e, (gamma_oct st1 e \/ gamma_oct st2 e) ->
    gamma_oct (oct_widen infer_itvs hints st1 st2) e.
Proof.
  intros infer_itvs hints st1 st2. exact (oct_widen_hc_sound_int oct_hc_default infer_itvs hints st1 st2 oct_hc_default_wf).
Qed.

Theorem oct_widen_hc_sound : forall h infer_itvs hints st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  forall e, (gamma_oct st1 e \/ gamma_oct st2 e) ->
    gamma_oct (oct_widen_hc h infer_itvs hints st1 st2) e.
Proof.
  intros h infer_itvs hints st1 st2 Hh Hwf1 Hwf2 e Hge.
  destruct (merge_octs_join_like_hc_spec h (diamond_widen hints) infer_itvs st1 st2 Hh Hwf1 Hwf2)
    as (_ & _ & Hfo).
  pose proof Hwf1 as (_ & _ & Hwi1 & _). pose proof Hwf2 as (_ & _ & Hwi2 & _).
  destruct (merge_itvs_join_like_hc_spec h (ov_widen hints) st1.(os_itvs) st2.(os_itvs) Hh Hwi1 Hwi2)
    as [_ Hfi].
  split.
  - intros p d Hf. unfold oct_widen_hc, oct_find in Hf; simpl in Hf.
    destruct (Hfo p d Hf) as [_ Hcase].
    destruct Hcase as
      [[d1 [d2 [F1 [F2 [[<- ->] | [Hk ->]]]]]]
      | [[_ [d1 [d2 [F1 [_ [Hinf [Hk ->]]]]]]]
        | [_ [d1 [d2 [_ [F2 [Hinf [Hk ->]]]]]]]]].
    + destruct Hge as [[Ho1 _] | [Ho2 _]]; [exact (Ho1 p _ F1) | exact (Ho2 p _ F2)].
    + apply diamond_widen_sound;
        [exact (proj1 (proj2 (wf_oct_find_inv st1 p d1 Hwf1 F1)))
        | exact (proj1 (proj2 (wf_oct_find_inv st2 p d2 Hwf2 F2))) | exact Hk |].
      destruct Hge as [[Ho1 _] | [Ho2 _]]; [left; exact (Ho1 p _ F1) | right; exact (Ho2 p _ F2)].
    + apply diamond_widen_sound;
        [exact (proj1 (proj2 (wf_oct_find_inv st1 p d1 Hwf1 F1)))
        | exact (infer_diamond_opt_wf p st2 d2 Hwf2 Hinf) | exact Hk |].
      destruct Hge as [Hg1 | Hg2];
        [left; exact (proj1 Hg1 p _ F1) | right; exact (infer_diamond_opt_sound p st2 d2 e Hwf2 Hg2 Hinf)].
    + apply diamond_widen_sound;
        [exact (infer_diamond_opt_wf p st1 d1 Hwf1 Hinf)
        | exact (proj1 (proj2 (wf_oct_find_inv st2 p d2 Hwf2 F2))) | exact Hk |].
      destruct Hge as [Hg1 | Hg2];
        [left; exact (infer_diamond_opt_sound p st1 d1 e Hwf1 Hg1 Hinf) | right; exact (proj1 Hg2 p _ F2)].
  - intros v ov Hf. unfold oct_widen_hc, itv_find in Hf; simpl in Hf.
    destruct (Hfi v ov Hf) as [v1 [v2 [F1 [F2 [[<- ->] | [Hk ->]]]]]].
    + destruct Hge as [[_ Hi1] | [_ Hi2]]; [exact (Hi1 v _ F1) | exact (Hi2 v _ F2)].
    + apply ov_widen_sound;
        [exact (wf_oct_itv_inv st1 v v1 Hwf1 F1) | exact (wf_oct_itv_inv st2 v v2 Hwf2 F2) | exact Hk |].
      destruct Hge as [[_ Hi1] | [_ Hi2]]; [left; exact (Hi1 v _ F1) | right; exact (Hi2 v _ F2)].
Qed.

Theorem oct_widen_sound : forall infer_itvs hints st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  forall e, (gamma_oct st1 e \/ gamma_oct st2 e) ->
    gamma_oct (oct_widen infer_itvs hints st1 st2) e.
Proof.
  intros infer_itvs hints st1 st2. exact (oct_widen_hc_sound oct_hc_default infer_itvs hints st1 st2 oct_hc_default_wf).
Qed.

(** ========================================================================= *)
(** Section 9: Narrow WF & Soundness (parametric [wf_oct_hc_hooks])           *)
(** ========================================================================= *)

Lemma merge_octs_narrow_hc_spec : forall h st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  match merge_octs_narrow_hc h st1.(os_octs) st2.(os_octs) with
  | OBot =>
      exists p d1 d2, oct_find p st1 = Some d1 /\ oct_find p st2 = Some d2 /\
        diamond_narrow d1 d2 = OBot
  | OVal octs =>
      wf_ptree octs /\
      (forall x row, pt_find x octs = Some row -> wf_ptree row /\ row <> Empty) /\
      forall p d,
        (match pt_find p.(vp_fst) octs with None => None | Some r => pt_find p.(vp_snd) r end) = Some d ->
        wf_pair p /\
        ((oct_find p st1 = Some d /\ oct_find p st2 = None) \/
         (oct_find p st1 = None /\ oct_find p st2 = Some d) \/
         (exists d1 d2, oct_find p st1 = Some d1 /\ oct_find p st2 = Some d2 /\
           ((d1 = d2 /\ d = d1) \/ diamond_narrow d1 d2 = OVal d)))
  end.
Proof.
  intros h st1 st2 Hh Hwf1 Hwf2.
  destruct Hh as (Hir & Hfr & Hvd & Hio & Hfo & _).
  destruct Hwf1 as (Hwo1 & Ho1 & _).
  destruct Hwf2 as (Hwo2 & Ho2 & _).
  unfold merge_octs_narrow_hc.
  pose proof (pt_narrow_hc_spec h.(hc_intern_oct) h.(hc_fast_eq_oct) (fun _ _ => false)
                (fun _ r1 r2 =>
                   pt_narrow_hc h.(hc_intern_row) h.(hc_fast_eq_row) h.(hc_val_eq_diam)
                     (fun _ d1 d2 => diamond_narrow d1 d2) r1 r2)
                Hio Hfo (fun _ _ H => ltac:(discriminate)) st1.(os_octs) st2.(os_octs) Hwo1 Hwo2)
    as Hspec.
  destruct (pt_narrow_hc _ _ _ _ st1.(os_octs) st2.(os_octs)) as [| octs].
  - destruct Hspec as [x [r1 [r2 [Ex1 [Ex2 Hbot]]]]].
    destruct (Ho1 x r1 Ex1) as [Hwr1 _]. destruct (Ho2 x r2 Ex2) as [Hwr2 _].
    pose proof (pt_narrow_hc_spec h.(hc_intern_row) h.(hc_fast_eq_row) h.(hc_val_eq_diam)
                  (fun _ d1 d2 => diamond_narrow d1 d2) Hir Hfr Hvd r1 r2 Hwr1 Hwr2) as Hrin.
    rewrite Hbot in Hrin.
    destruct Hrin as [y [d1 [d2 [Ey1 [Ey2 Hd]]]]].
    exists (mk_pair x y), d1, d2. unfold oct_find; simpl. rewrite Ex1, Ex2, Ey1, Ey2. auto.
  - destruct Hspec as [Hwfo Hfindo].
    split; [exact Hwfo | split].
    + intros x row Ex. specialize (Hfindo x).
      destruct (pt_find x st1.(os_octs)) as [r1|] eqn:E1; destruct (pt_find x st2.(os_octs)) as [r2|] eqn:E2.
      * destruct Hfindo as [r [Er [[<- ->] | Hnr]]].
        -- rewrite Ex in Er. inversion Er; subst. destruct (Ho1 x r1 E1) as [Ha [Hb _]]. auto.
        -- rewrite Ex in Er. inversion Er; subst r.
           destruct (Ho1 x r1 E1) as [Hwr1 [Hne1 _]]. destruct (Ho2 x r2 E2) as [Hwr2 _].
           pose proof (pt_narrow_hc_spec h.(hc_intern_row) h.(hc_fast_eq_row) h.(hc_val_eq_diam)
                         (fun _ d1 d2 => diamond_narrow d1 d2) Hir Hfr Hvd r1 r2 Hwr1 Hwr2) as Hrin.
           rewrite Hnr in Hrin. destruct Hrin as [Hwfr Hfr_pt].
           split; [exact Hwfr |].
           intro Hemp. subst row.
           inversion Hwr1 as [He1 | ? Hner1]; [exfalso; apply Hne1; symmetry; exact He1 |].
           destruct (wf_ne_nonempty _ Hner1) as [y0 [d0 Ey0]].
           specialize (Hfr_pt y0). rewrite Ey0 in Hfr_pt.
           destruct (pt_find y0 r2) as [d2|].
           ++ destruct Hfr_pt as [d' [Hbad _]]. discriminate.
           ++ discriminate.
      * rewrite Hfindo in Ex. inversion Ex; subst row. destruct (Ho1 x r1 E1) as [Ha [Hb _]]. auto.
      * rewrite Hfindo in Ex. inversion Ex; subst row. destruct (Ho2 x r2 E2) as [Ha [Hb _]]. auto.
      * rewrite Hfindo in Ex. discriminate.
    + intros [x y] d Hxy; simpl in Hxy.
      destruct (pt_find x octs) as [row|] eqn:Ex; [| discriminate].
      specialize (Hfindo x).
      destruct (pt_find x st1.(os_octs)) as [r1|] eqn:E1; destruct (pt_find x st2.(os_octs)) as [r2|] eqn:E2.
      * destruct Hfindo as [r [Er [[<- ->] | Hnr]]].
        -- rewrite Ex in Er. inversion Er; subst row.
           destruct (Ho1 x r1 E1) as (_ & _ & Hr1).
           split; [exact (proj1 (Hr1 y d Hxy)) |].
           right; right. exists d, d. unfold oct_find; simpl. rewrite E1, E2, Hxy. auto.
        -- rewrite Ex in Er. inversion Er; subst r.
           destruct (Ho1 x r1 E1) as [Hwr1 [_ Hr1]]. destruct (Ho2 x r2 E2) as [Hwr2 [_ Hr2]].
           pose proof (pt_narrow_hc_spec h.(hc_intern_row) h.(hc_fast_eq_row) h.(hc_val_eq_diam)
                         (fun _ d1 d2 => diamond_narrow d1 d2) Hir Hfr Hvd r1 r2 Hwr1 Hwr2) as Hrin.
           rewrite Hnr in Hrin. destruct Hrin as [_ Hfr_pt].
           specialize (Hfr_pt y).
           destruct (pt_find y r1) as [d1|] eqn:Ey1; destruct (pt_find y r2) as [d2|] eqn:Ey2.
           ++ destruct Hfr_pt as [d' [Ed' Hcase]]. rewrite Hxy in Ed'. inversion Ed'; subst d'.
              split; [exact (proj1 (Hr1 y d1 Ey1)) |].
              right; right. exists d1, d2. unfold oct_find; simpl. rewrite E1, E2, Ey1, Ey2. auto.
           ++ rewrite Hfr_pt in Hxy. inversion Hxy; subst d1.
              split; [exact (proj1 (Hr1 y d Ey1)) |].
              left. unfold oct_find; simpl. rewrite E1, E2, Ey1, Ey2. auto.
           ++ rewrite Hfr_pt in Hxy. inversion Hxy; subst d2.
              split; [exact (proj1 (Hr2 y d Ey2)) |].
              right; left. unfold oct_find; simpl. rewrite E1, E2, Ey1, Ey2. auto.
           ++ rewrite Hfr_pt in Hxy. discriminate.
      * rewrite Hfindo in Ex. inversion Ex; subst row.
        destruct (Ho1 x r1 E1) as (_ & _ & Hr1).
        split; [exact (proj1 (Hr1 y d Hxy)) |].
        left. unfold oct_find; simpl. rewrite E1, E2, Hxy. auto.
      * rewrite Hfindo in Ex. inversion Ex; subst row.
        destruct (Ho2 x r2 E2) as (_ & _ & Hr2).
        split; [exact (proj1 (Hr2 y d Hxy)) |].
        right; left. unfold oct_find; simpl. rewrite E1, E2, Hxy. auto.
      * rewrite Hfindo in Ex. discriminate.
Qed.

Theorem oct_narrow_hc_wf : forall h st1 st2 st,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  oct_narrow_hc h st1 st2 = OVal st ->
  wf_oct st.
Proof.
  intros h st1 st2 st Hh Hwf1 Hwf2 Heq.
  pose proof Hh as Hh_save.
  destruct Hh as (_ & _ & _ & _ & Hfo & Hii & Hfi & Hvo & _).
  pose proof Hwf1 as (Hwo1 & Ho1 & Hwi1 & Hi1 & Hwr1 & Hr1 & Hwd1 & Hd1).
  pose proof Hwf2 as (Hwo2 & Ho2 & Hwi2 & Hi2 & Hwr2 & Hr2 & Hwd2 & Hd2).
  unfold oct_narrow_hc in Heq.
  pose proof (merge_octs_narrow_hc_spec h st1 st2 Hh_save Hwf1 Hwf2) as Hmo.
  unfold merge_itvs_narrow_hc in Heq.
  pose proof (pt_narrow_hc_spec h.(hc_intern_itv) h.(hc_fast_eq_itv) h.(hc_val_eq_ov)
                (fun _ v1 v2 => ov_narrow v1 v2) Hii Hfi Hvo st1.(os_itvs) st2.(os_itvs) Hwi1 Hwi2) as Hmi.
  destruct (merge_octs_narrow_hc h st1.(os_octs) st2.(os_octs)) as [| octs]; [discriminate |].
  destruct (pt_narrow_hc _ _ _ _ st1.(os_itvs) st2.(os_itvs)) as [| itvs]; [discriminate |].
  inversion Heq; subst st.
  destruct Hmo as (Hwo_m & Hrows_m & Hfind_m).
  destruct Hmi as [Hwi_m Hfi_m].
  destruct (dep_union_hc_wf h st1.(os_deps) st2.(os_deps) Hh_save Hwd1 Hd1 Hwd2 Hd2) as [Hwd_m Hd_m].
  pose proof (rels_from_octs_hc_spec h octs Hh_save Hwo_m (fun x r Ex => proj1 (Hrows_m x r Ex)))
    as [Hwr_r [Hr_r Hmem_r]].
  assert (Hrel_ok :
    let rels :=
      if h.(hc_fast_eq_oct) octs st1.(os_octs) then st1.(os_rels)
      else if h.(hc_fast_eq_oct) octs st2.(os_octs) then st2.(os_rels)
      else rels_from_octs_hc h octs in
    wf_ptree rels /\
    (forall v s, pt_find v rels = Some s -> wf_pset s) /\
    (forall x row y d, pt_find x octs = Some row -> pt_find y row = Some d ->
      ps_mem y (match pt_find x rels with None => ps_empty | Some s => s end) = true /\
      ps_mem x (match pt_find y rels with None => ps_empty | Some s => s end) = true)).
  { destruct (h.(hc_fast_eq_oct) octs st1.(os_octs)) eqn:E1.
    - split; [exact Hwr1 | split; [exact Hr1 |]].
      intros x row y d Hx Hy. rewrite (Hfo _ _ E1 x) in Hx.
      destruct (Ho1 x row Hx) as (_ & _ & Horig). destruct (Horig y d Hy) as (_ & _ & Hm1 & Hm2).
      split; assumption.
    - destruct (h.(hc_fast_eq_oct) octs st2.(os_octs)) eqn:E2.
      + split; [exact Hwr2 | split; [exact Hr2 |]].
        intros x row y d Hx Hy. rewrite (Hfo _ _ E2 x) in Hx.
        destruct (Ho2 x row Hx) as (_ & _ & Horig). destruct (Horig y d Hy) as (_ & _ & Hm1 & Hm2).
        split; assumption.
      + split; [exact Hwr_r | split; [exact Hr_r | exact Hmem_r]]. }
  destruct Hrel_ok as [Hwr_f [Hr_f Hmem_f]].
  unfold wf_oct, rel_find_set; cbn [os_octs os_itvs os_rels os_deps].
  split; [exact Hwo_m | split; [| split; [exact Hwi_m | split; [| split; [exact Hwr_f | split; [exact Hr_f | split; [exact Hwd_m | exact Hd_m]]]]]]].
  - intros x row Ex. destruct (Hrows_m x row Ex) as [Hwfr Hne].
    split; [exact Hwfr | split; [exact Hne |]].
    intros y d Ey.
    assert (Hxy : (match pt_find (mk_pair x y).(vp_fst) octs with None => None | Some r => pt_find (mk_pair x y).(vp_snd) r end) = Some d)
      by (simpl; rewrite Ex; exact Ey).
    destruct (Hfind_m (mk_pair x y) d Hxy) as [Hp Hcase].
    destruct (Hmem_f x row y d Ex Ey) as [Hm1 Hm2].
    split; [exact Hp | split; [| split; [exact Hm1 | exact Hm2]]].
    destruct Hcase as [[F1 _] | [[_ F2] | [d1 [d2 [F1 [F2 [[<- ->] | Hn]]]]]]].
    + exact (proj1 (proj2 (wf_oct_find_inv st1 _ d Hwf1 F1))).
    + exact (proj1 (proj2 (wf_oct_find_inv st2 _ d Hwf2 F2))).
    + exact (proj1 (proj2 (wf_oct_find_inv st1 _ d1 Hwf1 F1))).
    + eapply diamond_narrow_wf;
        [exact (proj1 (proj2 (wf_oct_find_inv st1 _ d1 Hwf1 F1)))
        | exact (proj1 (proj2 (wf_oct_find_inv st2 _ d2 Hwf2 F2))) | exact Hn].
  - intros v ov Hf. specialize (Hfi_m v).
    destruct (pt_find v st1.(os_itvs)) as [v1|] eqn:E1; destruct (pt_find v st2.(os_itvs)) as [v2|] eqn:E2.
    + destruct Hfi_m as [ov' [Ef' [[<- ->] | Hn]]]; rewrite Hf in Ef'; inversion Ef'; subst.
      * exact (Hi1 v v1 E1).
      * eapply ov_narrow_wf; [exact (Hi1 v v1 E1) | exact (Hi2 v v2 E2) | exact Hn].
    + rewrite Hfi_m in Hf. inversion Hf; subst ov. exact (Hi1 v v1 E1).
    + rewrite Hfi_m in Hf. inversion Hf; subst ov. exact (Hi2 v v2 E2).
    + rewrite Hfi_m in Hf. discriminate.
Qed.

Theorem oct_narrow_wf : forall st1 st2 st,
  wf_oct st1 -> wf_oct st2 ->
  oct_narrow st1 st2 = OVal st ->
  wf_oct st.
Proof.
  intros st1 st2 st. exact (oct_narrow_hc_wf oct_hc_default st1 st2 st oct_hc_default_wf).
Qed.

Theorem oct_narrow_hc_sound_int : forall h st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  forall e, gamma_oct st1 e -> gamma_oct st2 e ->
    exists st, oct_narrow_hc h st1 st2 = OVal st /\ gamma_oct st e.
Proof.
  intros h st1 st2 Hh Hwf1 Hwf2 Hint1 Hint2 e [Ho1 Hi1] [Ho2 Hi2].
  pose proof Hh as Hh_save.
  destruct Hh as (_ & _ & _ & _ & _ & Hii & Hfi & Hvo & _).
  pose proof (merge_octs_narrow_hc_spec h st1 st2 Hh_save Hwf1 Hwf2) as Hmo.
  pose proof Hwf1 as (_ & _ & Hwi1 & _). pose proof Hwf2 as (_ & _ & Hwi2 & _).
  pose proof (pt_narrow_hc_spec h.(hc_intern_itv) h.(hc_fast_eq_itv) h.(hc_val_eq_ov)
                (fun _ v1 v2 => ov_narrow v1 v2) Hii Hfi Hvo st1.(os_itvs) st2.(os_itvs) Hwi1 Hwi2) as Hmi.
  unfold oct_narrow_hc, merge_itvs_narrow_hc.
  destruct (merge_octs_narrow_hc h st1.(os_octs) st2.(os_octs)) as [| octs].
  - exfalso. destruct Hmo as [p [d1 [d2 [F1 [F2 Hbot]]]]].
    pose proof (wf_oct_find_inv st1 p d1 Hwf1 F1) as (_ & Hwd1 & _).
    pose proof (wf_oct_find_inv st2 p d2 Hwf2 F2) as (_ & Hwd2 & _).
    pose proof (proj1 Hint1 p d1 F1) as Hk1. pose proof (proj1 Hint2 p d2 F2) as Hk2.
    destruct d1 as [[a1|?] [s1|?]]; destruct d2 as [[a2|?] [s2|?]];
      destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
      unfold diamond_kind in *; simpl in *; try discriminate.
    pose proof (Ho1 p _ F1) as Hg1. pose proof (Ho2 p _ F2) as Hg2.
    destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?];
      simpl in *; try (destruct Hg1; contradiction).
    destruct (diamond_narrow_sound_int a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy Hg1 Hg2) as [d' [Hn _]].
    congruence.
  - destruct (pt_narrow_hc _ _ _ _ st1.(os_itvs) st2.(os_itvs)) as [| itvs].
    + exfalso. destruct Hmi as [v [v1 [v2 [F1 [F2 Hbot]]]]].
      pose proof (wf_oct_itv_inv st1 v v1 Hwf1 F1) as Hw1.
      pose proof (wf_oct_itv_inv st2 v v2 Hwf2 F2) as Hw2.
      pose proof (proj2 Hint1 v v1 F1) as Hk1. pose proof (proj2 Hint2 v v2 F2) as Hk2.
      destruct v1 as [t1|?]; destruct v2 as [t2|?]; simpl in Hk1, Hk2; try discriminate.
      pose proof (Hi1 v _ F1) as Hg1. pose proof (Hi2 v _ F2) as Hg2.
      destruct (e v) as [vx|?]; simpl in Hg1, Hg2; try contradiction.
      destruct (ov_narrow_sound_int t1 t2 Hw1 Hw2 vx Hg1 Hg2) as [ov' [Hn _]].
      congruence.
    + destruct Hmo as (_ & _ & Hfind_o). destruct Hmi as [_ Hfind_i].
      eexists; split; [reflexivity |]. split.
      * intros p d Hf. unfold oct_find in Hf; simpl in Hf.
        destruct (Hfind_o p d Hf) as [_ [[F1 _] | [[_ F2] | [d1 [d2 [F1 [F2 [[<- ->] | Hn]]]]]]]].
        -- exact (Ho1 p d F1).
        -- exact (Ho2 p d F2).
        -- exact (Ho1 p d1 F1).
        -- pose proof (wf_oct_find_inv st1 p d1 Hwf1 F1) as (_ & Hwd1 & _).
           pose proof (wf_oct_find_inv st2 p d2 Hwf2 F2) as (_ & Hwd2 & _).
           pose proof (proj1 Hint1 p d1 F1) as Hk1. pose proof (proj1 Hint2 p d2 F2) as Hk2.
           destruct d1 as [[a1|?] [s1|?]]; destruct d2 as [[a2|?] [s2|?]];
             destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
             unfold diamond_kind in *; simpl in *; try discriminate.
           pose proof (Ho1 p _ F1) as Hg1. pose proof (Ho2 p _ F2) as Hg2.
           destruct (e p.(vp_fst)) as [vx|?]; destruct (e p.(vp_snd)) as [vy|?];
             simpl in *; try (destruct Hg1; contradiction).
           destruct (diamond_narrow_sound_int a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 vx vy Hg1 Hg2) as [d' [Hn' Hgd']].
           rewrite Hn in Hn'. inversion Hn'; subst d'. exact Hgd'.
      * intros v ov Hf. unfold itv_find in Hf; simpl in Hf.
        specialize (Hfind_i v).
        destruct (pt_find v st1.(os_itvs)) as [v1|] eqn:E1; destruct (pt_find v st2.(os_itvs)) as [v2|] eqn:E2.
        -- destruct Hfind_i as [ov' [Ef' [[<- ->] | Hn]]]; rewrite Hf in Ef'; inversion Ef'; subst.
           ++ exact (Hi1 v v1 E1).
           ++ pose proof (wf_oct_itv_inv st1 v v1 Hwf1 E1) as Hw1.
              pose proof (wf_oct_itv_inv st2 v v2 Hwf2 E2) as Hw2.
              pose proof (proj2 Hint1 v v1 E1) as Hk1. pose proof (proj2 Hint2 v v2 E2) as Hk2.
              destruct v1 as [t1|?]; destruct v2 as [t2|?]; simpl in Hk1, Hk2; try discriminate.
              pose proof (Hi1 v _ E1) as Hg1. pose proof (Hi2 v _ E2) as Hg2.
              destruct (e v) as [vx|?]; simpl in Hg1, Hg2; try contradiction.
              destruct (ov_narrow_sound_int t1 t2 Hw1 Hw2 vx Hg1 Hg2) as [ov'' [Hn' Hgov']].
              rewrite Hn in Hn'. inversion Hn'; subst. exact Hgov'.
        -- rewrite Hfind_i in Hf. inversion Hf; subst ov. exact (Hi1 v v1 E1).
        -- rewrite Hfind_i in Hf. inversion Hf; subst ov. exact (Hi2 v v2 E2).
        -- rewrite Hfind_i in Hf. discriminate.
Qed.

Theorem oct_narrow_sound_int : forall st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  forall e, gamma_oct st1 e -> gamma_oct st2 e ->
    exists st, oct_narrow st1 st2 = OVal st /\ gamma_oct st e.
Proof.
  intros st1 st2. exact (oct_narrow_hc_sound_int oct_hc_default st1 st2 oct_hc_default_wf).
Qed.

Theorem oct_narrow_hc_sound : forall h st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  forall e, gamma_oct st1 e -> gamma_oct st2 e ->
    exists st, oct_narrow_hc h st1 st2 = OVal st /\ gamma_oct st e.
Proof.
  intros h st1 st2 Hh Hwf1 Hwf2 e [Ho1 Hi1] [Ho2 Hi2].
  pose proof Hh as Hh_save.
  destruct Hh as (_ & _ & _ & _ & _ & Hii & Hfi & Hvo & _).
  pose proof (merge_octs_narrow_hc_spec h st1 st2 Hh_save Hwf1 Hwf2) as Hmo.
  pose proof Hwf1 as (_ & _ & Hwi1 & _). pose proof Hwf2 as (_ & _ & Hwi2 & _).
  pose proof (pt_narrow_hc_spec h.(hc_intern_itv) h.(hc_fast_eq_itv) h.(hc_val_eq_ov)
                (fun _ v1 v2 => ov_narrow v1 v2) Hii Hfi Hvo st1.(os_itvs) st2.(os_itvs) Hwi1 Hwi2) as Hmi.
  unfold oct_narrow_hc, merge_itvs_narrow_hc.
  destruct (merge_octs_narrow_hc h st1.(os_octs) st2.(os_octs)) as [| octs].
  - exfalso. destruct Hmo as [p [d1 [d2 [F1 [F2 Hbot]]]]].
    pose proof (wf_oct_find_inv st1 p d1 Hwf1 F1) as (_ & Hwd1 & _).
    pose proof (wf_oct_find_inv st2 p d2 Hwf2 F2) as (_ & Hwd2 & _).
    destruct (diamond_narrow_sound d1 d2 Hwd1 Hwd2 _ _ (Ho1 p d1 F1) (Ho2 p d2 F2)) as [d' [Hn _]].
    congruence.
  - destruct (pt_narrow_hc _ _ _ _ st1.(os_itvs) st2.(os_itvs)) as [| itvs].
    + exfalso. destruct Hmi as [v [v1 [v2 [F1 [F2 Hbot]]]]].
      pose proof (wf_oct_itv_inv st1 v v1 Hwf1 F1) as Hw1.
      pose proof (wf_oct_itv_inv st2 v v2 Hwf2 F2) as Hw2.
      destruct (ov_narrow_sound v1 v2 Hw1 Hw2 (e v) (Hi1 v v1 F1) (Hi2 v v2 F2)) as [ov' [Hn _]].
      congruence.
    + destruct Hmo as (_ & _ & Hfind_o). destruct Hmi as [_ Hfind_i].
      eexists; split; [reflexivity |]. split.
      * intros p d Hf. unfold oct_find in Hf; simpl in Hf.
        destruct (Hfind_o p d Hf) as [_ [[F1 _] | [[_ F2] | [d1 [d2 [F1 [F2 [[<- ->] | Hn]]]]]]]].
        -- exact (Ho1 p d F1).
        -- exact (Ho2 p d F2).
        -- exact (Ho1 p d1 F1).
        -- pose proof (wf_oct_find_inv st1 p d1 Hwf1 F1) as (_ & Hwd1 & _).
           pose proof (wf_oct_find_inv st2 p d2 Hwf2 F2) as (_ & Hwd2 & _).
           destruct (diamond_narrow_sound d1 d2 Hwd1 Hwd2 _ _ (Ho1 p d1 F1) (Ho2 p d2 F2)) as [d' [Hn' Hgd']].
           rewrite Hn in Hn'. inversion Hn'; subst. exact Hgd'.
      * intros v ov Hf. unfold itv_find in Hf; simpl in Hf.
        specialize (Hfind_i v).
        destruct (pt_find v st1.(os_itvs)) as [v1|] eqn:E1; destruct (pt_find v st2.(os_itvs)) as [v2|] eqn:E2.
        -- destruct Hfind_i as [ov' [Ef' [[<- ->] | Hn]]]; rewrite Hf in Ef'; inversion Ef'; subst.
           ++ exact (Hi1 v v1 E1).
           ++ pose proof (wf_oct_itv_inv st1 v v1 Hwf1 E1) as Hw1.
              pose proof (wf_oct_itv_inv st2 v v2 Hwf2 E2) as Hw2.
              destruct (ov_narrow_sound v1 v2 Hw1 Hw2 (e v) (Hi1 v v1 E1) (Hi2 v v2 E2)) as [ov'' [Hn' Hgov']].
              rewrite Hn in Hn'. inversion Hn'; subst. exact Hgov'.
        -- rewrite Hfind_i in Hf. inversion Hf; subst ov. exact (Hi1 v v1 E1).
        -- rewrite Hfind_i in Hf. inversion Hf; subst ov. exact (Hi2 v v2 E2).
        -- rewrite Hfind_i in Hf. discriminate.
Qed.

Theorem oct_narrow_sound : forall st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  forall e, gamma_oct st1 e -> gamma_oct st2 e ->
    exists st, oct_narrow st1 st2 = OVal st /\ gamma_oct st e.
Proof.
  intros st1 st2. exact (oct_narrow_hc_sound oct_hc_default st1 st2 oct_hc_default_wf).
Qed.

(** ========================================================================= *)
(** Section 10: Incremental invalidation WF & soundness                       *)
(** ========================================================================= *)

Lemma oct_forget_var_hc_spec : forall h x st,
  wf_oct_hc_hooks h -> wf_oct st ->
  wf_oct (oct_forget_var_hc h x st) /\
  (forall p, oct_find p (oct_forget_var_hc h x st) =
    if Z.eqb p.(vp_fst) x || Z.eqb p.(vp_snd) x then None else oct_find p st) /\
  (forall v, itv_find v (oct_forget_var_hc h x st) =
    if Z.eqb v x then None else itv_find v st) /\
  (forall v, dep_find_set v (oct_forget_var_hc h x st) =
    if Z.eqb v x then ps_empty else dep_find_set v st).
Proof.
  intros h x st Hh Hwf.
  pose proof Hh as Hh_save.
  destruct Hh as (Hir & _ & _ & Hio & _ & Hii & _ & _ & Hips & _ & Hipm & _).
  pose proof Hwf as (Hwo & Ho & Hwi & Hi & Hwr & Hr & Hwd & Hd).
  unfold oct_forget_var_hc.
  set (adj := rel_find_set x st).
  assert (Hwadj : wf_pset adj) by (exact (wf_oct_rel_find_set_wf st x Hwf)).
  pose proof (wf_pt_remove_hc h.(hc_intern_oct) x st.(os_octs) Hio Hwo) as Hwo0.
  pose proof (fun w => pt_find_remove_hc h.(hc_intern_oct) x st.(os_octs) w Hio Hwo) as Hfo0.
  assert (Hrows0 : forall a r, pt_find a (pt_remove_hc h.(hc_intern_oct) x st.(os_octs)) = Some r ->
            wf_ptree r /\ r <> Empty).
  { intros a r Ea. rewrite Hfo0 in Ea. destruct (Z.eqb a x); [discriminate |].
    destruct (Ho a r Ea) as [H1 [H2 _]]. auto. }
  assert (Hfold_octs : forall l acc,
    wf_ptree acc ->
    (forall a r, pt_find a acc = Some r -> wf_ptree r /\ r <> Empty) ->
    let res := fold_left (fun m y => if Z.ltb y x then oct_remove_entry_hc h y x m else m) l acc in
    wf_ptree res /\
    (forall a r, pt_find a res = Some r -> wf_ptree r /\ r <> Empty) /\
    (forall q,
      (match pt_find q.(vp_fst) res with None => None | Some r => pt_find q.(vp_snd) r end) =
      if Z.eqb q.(vp_snd) x && Z.ltb q.(vp_fst) x && existsb (Z.eqb q.(vp_fst)) l then None
      else match pt_find q.(vp_fst) acc with None => None | Some r => pt_find q.(vp_snd) r end)).
  { intros l. induction l as [| y0 tl IH]; intros acc Hwfa Hra; simpl.
    - split; [exact Hwfa | split; [exact Hra |]]. intro q. rewrite andb_false_r. reflexivity.
    - assert (Hstep :
        let acc1 := if Z.ltb y0 x then oct_remove_entry_hc h y0 x acc else acc in
        wf_ptree acc1 /\
        (forall a r, pt_find a acc1 = Some r -> wf_ptree r /\ r <> Empty) /\
        (forall q,
          (match pt_find q.(vp_fst) acc1 with None => None | Some r => pt_find q.(vp_snd) r end) =
          if Z.eqb q.(vp_snd) x && Z.ltb q.(vp_fst) x && Z.eqb q.(vp_fst) y0 then None
          else match pt_find q.(vp_fst) acc with None => None | Some r => pt_find q.(vp_snd) r end)).
      { destruct (Z.ltb y0 x) eqn:Ey0.
        - destruct (oct_remove_entry_hc_spec h y0 x acc Hh_save Hwfa Hra) as [Hw1 [Hr1 Hf1]].
          split; [exact Hw1 | split; [exact Hr1 |]]. intro q. rewrite Hf1.
          destruct (Z.eqb q.(vp_fst) y0) eqn:Eq1; destruct (Z.eqb q.(vp_snd) x) eqn:Eq2; simpl; rewrite ?andb_false_r; try reflexivity.
          apply Z.eqb_eq in Eq1. rewrite Eq1, Ey0. reflexivity.
        - split; [exact Hwfa | split; [exact Hra |]]. intro q.
          destruct (Z.eqb q.(vp_fst) y0) eqn:Eq1; [| rewrite andb_false_r; reflexivity].
          apply Z.eqb_eq in Eq1. rewrite Eq1, Ey0. rewrite andb_false_r, andb_true_r. reflexivity. }
      destruct Hstep as [Hw1 [Hr1 Hf1]].
      destruct (IH _ Hw1 Hr1) as [Hwf' [Hr' Hf']].
      split; [exact Hwf' | split; [exact Hr' |]]. intro q. rewrite Hf', Hf1.
      destruct (Z.eqb q.(vp_snd) x && Z.ltb q.(vp_fst) x); simpl; [| reflexivity].
      destruct (Z.eqb q.(vp_fst) y0); simpl; [destruct (existsb _ tl); reflexivity | reflexivity]. }
  pose proof (wf_pt_remove_hc h.(hc_intern_pmap) x st.(os_rels) Hipm Hwr) as Hwr0.
  pose proof (fun w => pt_find_remove_hc h.(hc_intern_pmap) x st.(os_rels) w Hipm Hwr) as Hfr0.
  assert (Hs0 : forall v s, pt_find v (pt_remove_hc h.(hc_intern_pmap) x st.(os_rels)) = Some s -> wf_pset s).
  { intros v s Ev. rewrite Hfr0 in Ev. destruct (Z.eqb v x); [discriminate | exact (Hr v s Ev)]. }
  assert (Hfold_rels : forall l acc,
    wf_ptree acc ->
    (forall v s, pt_find v acc = Some s -> wf_pset s) ->
    let res := fold_left (fun r y => rel_remove_edge_hc h y x r) l acc in
    wf_ptree res /\
    (forall v s, pt_find v res = Some s -> wf_pset s) /\
    (forall w z,
      ps_mem z (match pt_find w res with None => ps_empty | Some s => s end) =
      if Z.eqb z x && existsb (Z.eqb w) l then false
      else ps_mem z (match pt_find w acc with None => ps_empty | Some s => s end))).
  { intros l. induction l as [| y0 tl IH]; intros acc Hwfa Hsa; simpl.
    - repeat split; try assumption. intros w z. rewrite andb_false_r. reflexivity.
    - destruct (rel_remove_edge_hc_spec h y0 x acc Hh_save Hwfa Hsa) as [Hw1 [Hs1 Hm1]].
      destruct (IH _ Hw1 Hs1) as [Hwf' [Hs' Hm']].
      repeat split; try assumption. intros w z. rewrite Hm', Hm1.
      destruct (Z.eqb z x) eqn:Ez; simpl; [| rewrite andb_false_r; reflexivity].
      destruct (Z.eqb w y0); simpl; [destruct (existsb (Z.eqb w) tl); reflexivity | reflexivity]. }
  set (octs' := ps_fold (fun y acc => if Z.ltb y x then oct_remove_entry_hc h y x acc else acc) adj
                  (pt_remove_hc h.(hc_intern_oct) x st.(os_octs))).
  set (rels' := ps_fold (fun y acc => rel_remove_edge_hc h y x acc) adj
                  (pt_remove_hc h.(hc_intern_pmap) x st.(os_rels))).
  assert (Hocts_eq : octs' = fold_left (fun m y => if Z.ltb y x then oct_remove_entry_hc h y x m else m)
                               (ps_elements adj) (pt_remove_hc h.(hc_intern_oct) x st.(os_octs))).
  { unfold octs', ps_fold, ps_elements. rewrite pt_fold_to_list.
    generalize (pt_remove_hc h.(hc_intern_oct) x st.(os_octs)).
    induction (pt_to_list adj) as [| [k []] tl IH]; intro acc; simpl; [reflexivity | apply IH]. }
  assert (Hrels_eq : rels' = fold_left (fun r y => rel_remove_edge_hc h y x r)
                               (ps_elements adj) (pt_remove_hc h.(hc_intern_pmap) x st.(os_rels))).
  { unfold rels', ps_fold, ps_elements. rewrite pt_fold_to_list.
    generalize (pt_remove_hc h.(hc_intern_pmap) x st.(os_rels)).
    induction (pt_to_list adj) as [| [k []] tl IH]; intro acc; simpl; [reflexivity | apply IH]. }
  destruct (Hfold_octs (ps_elements adj) _ Hwo0 Hrows0) as [Hwo' [Hrows' Hfo']].
  destruct (Hfold_rels (ps_elements adj) _ Hwr0 Hs0) as [Hwr' [Hsr' Hmr']].
  rewrite <- Hocts_eq in Hwo', Hrows', Hfo'.
  rewrite <- Hrels_eq in Hwr', Hsr', Hmr'.
  pose proof (wf_pt_remove_hc h.(hc_intern_itv) x st.(os_itvs) Hii Hwi) as Hwi'.
  pose proof (fun w => pt_find_remove_hc h.(hc_intern_itv) x st.(os_itvs) w Hii Hwi) as Hfi'.
  pose proof (wf_pt_remove_hc h.(hc_intern_pmap) x st.(os_deps) Hipm Hwd) as Hwd'.
  pose proof (fun w => pt_find_remove_hc h.(hc_intern_pmap) x st.(os_deps) w Hipm Hwd) as Hfd'.
  assert (Hoct_find' : forall p,
    (match pt_find p.(vp_fst) octs' with None => None | Some r => pt_find p.(vp_snd) r end) =
    if Z.eqb p.(vp_fst) x || Z.eqb p.(vp_snd) x then None else oct_find p st).
  { intros [a b]. rewrite Hfo'; simpl.
    destruct (Z.eqb a x) eqn:Ea; simpl.
    - rewrite Hfo0, Ea. destruct (Z.eqb b x && Z.ltb a x && existsb (Z.eqb a) (ps_elements adj)); reflexivity.
    - rewrite Hfo0, Ea.
      destruct (Z.eqb b x) eqn:Eb; simpl.
      + apply Z.eqb_eq in Eb. subst b.
        destruct (Z.ltb a x) eqn:Hlt; simpl.
        * destruct (existsb (Z.eqb a) (ps_elements adj)) eqn:Eex; [reflexivity |].
          unfold oct_find; simpl.
          destruct (pt_find a st.(os_octs)) as [r|] eqn:Efa; [| reflexivity].
          destruct (pt_find x r) as [d|] eqn:Efx; [| reflexivity].
          exfalso. destruct (Ho a r Efa) as (_ & _ & Horig).
          destruct (Horig x d Efx) as (_ & _ & _ & Hmem).
          assert (Hin : In a (ps_elements adj)).
          { rewrite ps_elements_In_iff by exact Hwadj. exact Hmem. }
          pose proof (proj2 (existsb_exists (Z.eqb a) (ps_elements adj)) (ex_intro _ a (conj Hin (Z.eqb_refl a)))) as Htr.
          congruence.
        * unfold oct_find; simpl.
          destruct (pt_find a st.(os_octs)) as [r|] eqn:Efa; [| reflexivity].
          destruct (pt_find x r) as [d|] eqn:Efx; [| reflexivity].
          exfalso. destruct (Ho a r Efa) as (_ & _ & Horig).
          destruct (Horig x d Efx) as [Hax _]. apply Z.ltb_ge in Hlt. lia.
      + reflexivity. }
  split; [| split; [| split]].
  - unfold wf_oct; cbn [os_octs os_itvs os_rels os_deps].
    split; [exact Hwo' | split; [| split; [exact Hwi' | split; [| split; [exact Hwr' | split; [exact Hsr' | split; [exact Hwd' |]]]]]]].
    + intros a r Ea. destruct (Hrows' a r Ea) as [Hwfr Hne].
      split; [exact Hwfr | split; [exact Hne |]].
      intros b d Eb.
      pose proof (Hoct_find' (mk_pair a b)) as Hq. cbn [vp_fst vp_snd] in Hq. rewrite Ea, Eb in Hq.
      destruct (Z.eqb a x) eqn:Eax; [discriminate |].
      destruct (Z.eqb b x) eqn:Ebx; [discriminate |].
      simpl in Hq. symmetry in Hq.
      pose proof (wf_oct_find_inv st (mk_pair a b) d Hwf Hq) as (Hab & Hdb & Hm1 & Hm2).
      unfold wf_pair in Hab; simpl in Hab, Hm1, Hm2.
      unfold rel_find_set in Hm1, Hm2.
      split; [exact Hab | split; [exact Hdb | split]].
      * unfold rel_find_set; cbn [os_rels]. rewrite Hmr', Ebx; simpl. rewrite Hfr0, Eax. exact Hm1.
      * unfold rel_find_set; cbn [os_rels]. rewrite Hmr', Eax; simpl. rewrite Hfr0, Ebx. exact Hm2.
    + intros v ov Ev. rewrite Hfi' in Ev. destruct (Z.eqb v x); [discriminate | exact (Hi v ov Ev)].
    + intros v s Ev. rewrite Hfd' in Ev. destruct (Z.eqb v x); [discriminate | exact (Hd v s Ev)].
  - intro p. unfold oct_find; cbn [os_octs]. exact (Hoct_find' p).
  - intro v. unfold itv_find; cbn [os_itvs]. exact (Hfi' v).
  - intro v. unfold dep_find_set; cbn [os_deps]. rewrite Hfd'. destruct (Z.eqb v x); reflexivity.
Qed.

Theorem oct_forget_var_hc_wf : forall h x st,
  wf_oct_hc_hooks h -> wf_oct st -> wf_oct (oct_forget_var_hc h x st).
Proof. intros h x st Hh Hwf. exact (proj1 (oct_forget_var_hc_spec h x st Hh Hwf)). Qed.

Theorem oct_forget_var_wf : forall x st,
  wf_oct st -> wf_oct (oct_forget_var x st).
Proof. intros x st. exact (oct_forget_var_hc_wf oct_hc_default x st oct_hc_default_wf). Qed.

Theorem oct_forget_var_hc_sound : forall h x st e c,
  wf_oct_hc_hooks h -> wf_oct st ->
  gamma_oct st e ->
  gamma_oct (oct_forget_var_hc h x st) (fun v => if Z.eqb v x then c else e v).
Proof.
  intros h x st e c Hh Hwf [Ho Hi].
  destruct (oct_forget_var_hc_spec h x st Hh Hwf) as (_ & Hfo & Hfi & _).
  split.
  - intros p d Hf. rewrite Hfo in Hf.
    destruct (Z.eqb p.(vp_fst) x) eqn:E1; [discriminate |].
    destruct (Z.eqb p.(vp_snd) x) eqn:E2; [discriminate |].
    simpl in Hf. exact (Ho p d Hf).
  - intros v ov Hf. rewrite Hfi in Hf.
    destruct (Z.eqb v x); [discriminate | exact (Hi v ov Hf)].
Qed.

Theorem oct_forget_var_sound : forall x st e c,
  wf_oct st ->
  gamma_oct st e ->
  gamma_oct (oct_forget_var x st) (fun v => if Z.eqb v x then c else e v).
Proof. intros x st e c. exact (oct_forget_var_hc_sound oct_hc_default x st e c oct_hc_default_wf). Qed.

Lemma oct_kill_zone_hc_spec : forall h z st,
  wf_oct_hc_hooks h -> wf_oct st ->
  wf_oct (oct_kill_zone_hc h z st) /\
  (forall p d, oct_find p (oct_kill_zone_hc h z st) = Some d ->
    oct_find p st = Some d /\
    ps_mem z (dep_find_set p.(vp_fst) st) = false /\
    ps_mem z (dep_find_set p.(vp_snd) st) = false) /\
  (forall v ov, itv_find v (oct_kill_zone_hc h z st) = Some ov ->
    itv_find v st = Some ov /\ ps_mem z (dep_find_set v st) = false) /\
  (forall v, ps_mem z (dep_find_set v st) = false ->
    dep_find_set v (oct_kill_zone_hc h z st) = dep_find_set v st).
Proof.
  intros h z st Hh Hwf.
  unfold oct_kill_zone_hc.
  destruct (pt_is_empty st.(os_deps)) eqn:Eemp.
  - pose proof Hwf as (_ & _ & _ & _ & _ & _ & Hwd & _).
    rewrite pt_is_empty_iff in Eemp by exact Hwd.
    assert (Hnd : forall v, ps_mem z (dep_find_set v st) = false).
    { intro v. unfold dep_find_set. rewrite Eemp. reflexivity. }
    split; [exact Hwf | split; [| split]]; intros; auto.
  - assert (Hfold : forall l acc,
      wf_oct acc ->
      let res := fold_left (fun s v => oct_forget_var_hc h v s) l acc in
      wf_oct res /\
      (forall p, oct_find p res =
        if existsb (Z.eqb p.(vp_fst)) l || existsb (Z.eqb p.(vp_snd)) l then None else oct_find p acc) /\
      (forall v, itv_find v res =
        if existsb (Z.eqb v) l then None else itv_find v acc) /\
      (forall v, dep_find_set v res =
        if existsb (Z.eqb v) l then ps_empty else dep_find_set v acc)).
    { intros l. induction l as [| v0 tl IH]; intros acc Hwfa; simpl.
      - split; [exact Hwfa | repeat split; intros; reflexivity].
      - destruct (oct_forget_var_hc_spec h v0 acc Hh Hwfa) as (Hwf1 & Ho1 & Hi1 & Hd1).
        destruct (IH _ Hwf1) as (Hwf' & Ho' & Hi' & Hd').
        split; [exact Hwf' | split; [| split]].
        + intro p. rewrite Ho', Ho1.
          destruct (Z.eqb p.(vp_fst) v0), (Z.eqb p.(vp_snd) v0),
                   (existsb (Z.eqb p.(vp_fst)) tl), (existsb (Z.eqb p.(vp_snd)) tl); reflexivity.
        + intro v. rewrite Hi', Hi1. destruct (Z.eqb v v0), (existsb (Z.eqb v) tl); reflexivity.
        + intro v. rewrite Hd', Hd1. destruct (Z.eqb v v0), (existsb (Z.eqb v) tl); reflexivity. }
    set (to_kill := pt_fold (fun v zs acc => if ps_mem z zs then v :: acc else acc) st.(os_deps) []).
    assert (Htk_iff : forall v, In v to_kill <-> ps_mem z (dep_find_set v st) = true).
    { intro v. unfold to_kill. rewrite pt_fold_to_list.
      assert (Haux : forall l acc,
        In v (fold_left (fun a kv => if ps_mem z (snd kv) then fst kv :: a else a) l acc) <->
        In v acc \/ exists zs, In (v, zs) l /\ ps_mem z zs = true).
      { intros l. induction l as [| [k zs] tl IH]; intro acc; simpl.
        - split; [intro H; left; exact H | intros [H | [? [[] _]]]; exact H].
        - rewrite IH. destruct (ps_mem z zs) eqn:Em; simpl.
          + split.
            * intros [[<- | Hin] | [zs' [Hin' Hm']]]; [right; exists zs; auto | left; exact Hin | right; exists zs'; auto].
            * intros [Hin | [zs' [[Heq | Hin'] Hm']]].
              -- left; right; exact Hin.
              -- inversion Heq; subst k zs'. left; left; reflexivity.
              -- right; exists zs'; auto.
          + split.
            * intros [Hin | [zs' [Hin' Hm']]]; [left; exact Hin | right; exists zs'; auto].
            * intros [Hin | [zs' [[Heq | Hin'] Hm']]]; [left; exact Hin | | right; exists zs'; auto].
              inversion Heq; subst k zs'. congruence. }
      rewrite Haux. pose proof Hwf as (_ & _ & _ & _ & _ & _ & Hwd & _).
      unfold dep_find_set. split.
      - intros [[] | [zs [Hin Hm]]].
        rewrite pt_to_list_In_iff in Hin by exact Hwd. rewrite Hin. exact Hm.
      - intro Hm. right. destruct (pt_find v st.(os_deps)) as [zs|] eqn:Ev; [| discriminate].
        exists zs. rewrite pt_to_list_In_iff by exact Hwd. auto. }
    assert (Hex_iff : forall v, existsb (Z.eqb v) to_kill = ps_mem z (dep_find_set v st)).
    { intro v. destruct (ps_mem z (dep_find_set v st)) eqn:Em.
      - apply existsb_exists. exists v. split; [apply Htk_iff; exact Em | apply Z.eqb_refl].
      - destruct (existsb (Z.eqb v) to_kill) eqn:Eex; [| reflexivity].
        apply existsb_exists in Eex as [w [Hin Hvw]]. apply Z.eqb_eq in Hvw. subst w.
        apply Htk_iff in Hin. congruence. }
    destruct (Hfold to_kill st Hwf) as (Hwf' & Ho' & Hi' & Hd').
    split; [exact Hwf' | split; [| split]].
    + intros p d Hf. rewrite Ho', !Hex_iff in Hf.
      destruct (ps_mem z (dep_find_set p.(vp_fst) st)); [discriminate |].
      destruct (ps_mem z (dep_find_set p.(vp_snd) st)); [discriminate |].
      auto.
    + intros v ov Hf. rewrite Hi', Hex_iff in Hf.
      destruct (ps_mem z (dep_find_set v st)); [discriminate | auto].
    + intros v Hm. rewrite Hd', Hex_iff, Hm. reflexivity.
Qed.

Theorem oct_kill_zone_hc_wf : forall h z st,
  wf_oct_hc_hooks h -> wf_oct st -> wf_oct (oct_kill_zone_hc h z st).
Proof. intros h z st Hh Hwf. exact (proj1 (oct_kill_zone_hc_spec h z st Hh Hwf)). Qed.

Theorem oct_kill_zone_wf : forall z st,
  wf_oct st -> wf_oct (oct_kill_zone z st).
Proof. intros z st. exact (oct_kill_zone_hc_wf oct_hc_default z st oct_hc_default_wf). Qed.

Theorem oct_kill_zone_hc_sound : forall h z st e e',
  wf_oct_hc_hooks h -> wf_oct st ->
  gamma_oct st e ->
  (forall v, ps_mem z (dep_find_set v st) = false -> e' v = e v) ->
  gamma_oct (oct_kill_zone_hc h z st) e'.
Proof.
  intros h z st e e' Hh Hwf [Ho Hi] Hagree.
  destruct (oct_kill_zone_hc_spec h z st Hh Hwf) as (_ & Hko & Hki & _).
  split.
  - intros p d Hf. destruct (Hko p d Hf) as (Hf0 & H1 & H2).
    rewrite (Hagree _ H1), (Hagree _ H2). exact (Ho p d Hf0).
  - intros v ov Hf. destruct (Hki v ov Hf) as (Hf0 & H1).
    rewrite (Hagree _ H1). exact (Hi v ov Hf0).
Qed.

Theorem oct_kill_zone_sound : forall z st e e',
  wf_oct st ->
  gamma_oct st e ->
  (forall v, ps_mem z (dep_find_set v st) = false -> e' v = e v) ->
  gamma_oct (oct_kill_zone z st) e'.
Proof. intros z st e e'. exact (oct_kill_zone_hc_sound oct_hc_default z st e e' oct_hc_default_wf). Qed.

Theorem oct_kill_zones_hc_wf : forall h zs st,
  wf_oct_hc_hooks h -> wf_oct st -> wf_oct (oct_kill_zones_hc h zs st).
Proof.
  intros h zs st Hh Hwf. unfold oct_kill_zones_hc.
  destruct (pt_is_empty st.(os_deps)); [exact Hwf |].
  revert st Hwf. induction zs as [| z zs' IH]; intros st Hwf; simpl; [exact Hwf |].
  apply IH. apply oct_kill_zone_hc_wf; assumption.
Qed.

Theorem oct_kill_zones_wf : forall zs st,
  wf_oct st -> wf_oct (oct_kill_zones zs st).
Proof. intros zs st. exact (oct_kill_zones_hc_wf oct_hc_default zs st oct_hc_default_wf). Qed.

Theorem oct_kill_zones_hc_sound : forall h zs st e e',
  wf_oct_hc_hooks h -> wf_oct st ->
  gamma_oct st e ->
  (forall v, (forall z, In z zs -> ps_mem z (dep_find_set v st) = false) -> e' v = e v) ->
  gamma_oct (oct_kill_zones_hc h zs st) e'.
Proof.
  intros h zs st e e' Hh Hwf Hg Hagree.
  unfold oct_kill_zones_hc.
  destruct (pt_is_empty st.(os_deps)) eqn:Eemp.
  - pose proof Hwf as (_ & _ & _ & _ & _ & _ & Hwd & _).
    rewrite pt_is_empty_iff in Eemp by exact Hwd.
    assert (Heq : forall v, e' v = e v).
    { intro v. apply Hagree. intros z _. unfold dep_find_set. rewrite Eemp. reflexivity. }
    destruct Hg as [Ho Hi]. split.
    + intros p d Hf. rewrite !Heq. exact (Ho p d Hf).
    + intros v ov Hf. rewrite Heq. exact (Hi v ov Hf).
  - clear Eemp. revert st e e' Hwf Hg Hagree.
    induction zs as [| z zs' IH]; intros st e e' Hwf Hg Hagree; simpl.
    + assert (Heq : forall v, e' v = e v) by (intro v; apply Hagree; intros ? []).
      destruct Hg as [Ho Hi]. split.
      * intros p d Hf. rewrite !Heq. exact (Ho p d Hf).
      * intros v ov Hf. rewrite Heq. exact (Hi v ov Hf).
    + set (e_mid := fun v => if ps_mem z (dep_find_set v st) then e' v else e v).
      assert (Hg1 : gamma_oct (oct_kill_zone_hc h z st) e_mid).
      { apply (oct_kill_zone_hc_sound h z st e e_mid Hh Hwf Hg).
        intros v Hz. unfold e_mid. rewrite Hz. reflexivity. }
      apply (IH (oct_kill_zone_hc h z st) e_mid e' (oct_kill_zone_hc_wf h z st Hh Hwf) Hg1).
      intros v Hall. unfold e_mid.
      destruct (ps_mem z (dep_find_set v st)) eqn:Hz; [reflexivity |].
      apply Hagree. intros z0 [<- | Hin]; [exact Hz |].
      pose proof (proj2 (proj2 (proj2 (oct_kill_zone_hc_spec h z st Hh Hwf))) v Hz) as Hdep.
      rewrite <- Hdep. exact (Hall z0 Hin).
Qed.

Theorem oct_kill_zones_sound : forall zs st e e',
  wf_oct st ->
  gamma_oct st e ->
  (forall v, (forall z, In z zs -> ps_mem z (dep_find_set v st) = false) -> e' v = e v) ->
  gamma_oct (oct_kill_zones zs st) e'.
Proof. intros zs st e e'. exact (oct_kill_zones_hc_sound oct_hc_default zs st e e' oct_hc_default_wf). Qed.

(** ========================================================================= *)
(** Section 11: Purely discrete integer state concretization (ZERO axioms)    *)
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

Theorem oct_is_included_hc_sound_discrete : forall h st1 st2,
  wf_oct_hc_hooks h -> wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  oct_is_included_hc h st1 st2 = true ->
  forall e, gamma_oct_int st1 e -> gamma_oct_int st2 e.
Proof.
  intros h st1 st2 Hh Hwf1 Hwf2 [Ho1i Hi1i] [Ho2i Hi2i] Hinc e [Ho1 Hi1].
  destruct (oct_is_included_hc_spec h st1 st2 Hh Hwf1 Hwf2 Hinc) as [Hsp_o Hsp_i].
  split.
  - intros p d2 Hf2.
    destruct (Hsp_o p d2 Hf2) as [d1 [Hf1 [<- | Hdi]]]; [exact (Ho1 p d1 Hf1) |].
    pose proof (wf_oct_find_inv st1 p d1 Hwf1 Hf1) as (_ & Hwd1 & _).
    pose proof (wf_oct_find_inv st2 p d2 Hwf2 Hf2) as (_ & Hwd2 & _).
    pose proof (Ho1i p d1 Hf1) as Hk1. pose proof (Ho2i p d2 Hf2) as Hk2.
    destruct d1 as [[a1 | ?] [s1 | ?]]; destruct d2 as [[a2 | ?] [s2 | ?]];
      destruct Hwd1 as [? [Ha1 Hs1]]; destruct Hwd2 as [? [Ha2 Hs2]];
      unfold diamond_kind in *; simpl in *; try discriminate.
    exact (diamond_is_included_sound_discrete a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 Hdi _ _ (Ho1 p _ Hf1)).
  - intros v ov2 Hf2.
    destruct (Hsp_i v ov2 Hf2) as [ov1 [Hf1 [<- | Hovi]]]; [exact (Hi1 v ov1 Hf1) |].
    pose proof (wf_oct_itv_inv st1 v ov1 Hwf1 Hf1) as Hif1.
    pose proof (wf_oct_itv_inv st2 v ov2 Hwf2 Hf2) as Hif2.
    pose proof (Hi1i v ov1 Hf1) as Hk1. pose proof (Hi2i v ov2 Hf2) as Hk2.
    destruct ov1 as [t1 | ?]; destruct ov2 as [t2 | ?]; simpl in *; try discriminate.
    exact (ov_is_included_sound_int t1 t2 Hif1 Hif2 Hovi _ (Hi1 v _ Hf1)).
Qed.

Theorem oct_is_included_sound_discrete : forall st1 st2,
  wf_oct st1 -> wf_oct st2 ->
  int_only_oct st1 -> int_only_oct st2 ->
  oct_is_included st1 st2 = true ->
  forall e, gamma_oct_int st1 e -> gamma_oct_int st2 e.
Proof.
  intros st1 st2. exact (oct_is_included_hc_sound_discrete oct_hc_default st1 st2 oct_hc_default_wf).
Qed.

Theorem oct_forget_var_hc_sound_discrete : forall h x st e z,
  wf_oct_hc_hooks h -> wf_oct st ->
  gamma_oct_int st e ->
  gamma_oct_int (oct_forget_var_hc h x st) (fun v => if Z.eqb v x then z else e v).
Proof.
  intros h x st e z Hh Hwf [Ho Hi].
  destruct (oct_forget_var_hc_spec h x st Hh Hwf) as (_ & Hfo & Hfi & _).
  split.
  - intros p d Hf. rewrite Hfo in Hf.
    destruct (Z.eqb p.(vp_fst) x) eqn:E1; [discriminate |].
    destruct (Z.eqb p.(vp_snd) x) eqn:E2; [discriminate |].
    simpl in Hf. exact (Ho p d Hf).
  - intros v ov Hf. rewrite Hfi in Hf.
    destruct (Z.eqb v x); [discriminate | exact (Hi v ov Hf)].
Qed.

Theorem oct_forget_var_sound_discrete : forall x st e z,
  wf_oct st ->
  gamma_oct_int st e ->
  gamma_oct_int (oct_forget_var x st) (fun v => if Z.eqb v x then z else e v).
Proof.
  intros x st e z. exact (oct_forget_var_hc_sound_discrete oct_hc_default x st e z oct_hc_default_wf).
Qed.

Theorem oct_kill_zone_hc_sound_discrete : forall h z st e e',
  wf_oct_hc_hooks h -> wf_oct st ->
  gamma_oct_int st e ->
  (forall v, ps_mem z (dep_find_set v st) = false -> e' v = e v) ->
  gamma_oct_int (oct_kill_zone_hc h z st) e'.
Proof.
  intros h z st e e' Hh Hwf [Ho Hi] Hagree.
  destruct (oct_kill_zone_hc_spec h z st Hh Hwf) as (_ & Hko & Hki & _).
  split.
  - intros p d Hf. destruct (Hko p d Hf) as (Hf0 & H1 & H2).
    rewrite (Hagree _ H1), (Hagree _ H2). exact (Ho p d Hf0).
  - intros v ov Hf. destruct (Hki v ov Hf) as (Hf0 & H1).
    rewrite (Hagree _ H1). exact (Hi v ov Hf0).
Qed.

Theorem oct_kill_zone_sound_discrete : forall z st e e',
  wf_oct st ->
  gamma_oct_int st e ->
  (forall v, ps_mem z (dep_find_set v st) = false -> e' v = e v) ->
  gamma_oct_int (oct_kill_zone z st) e'.
Proof.
  intros z st e e'. exact (oct_kill_zone_hc_sound_discrete oct_hc_default z st e e' oct_hc_default_wf).
Qed.

