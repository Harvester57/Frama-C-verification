From Stdlib Require Import ZArith Bool List Lia.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptCombine.
Import ListNotations.
Open Scope Z_scope.

(** ** Widening ([pt_widen_hc] / [pt_widen]) *)

Definition pt_widen_hc {V : Type} (intern : ptree V -> ptree V)
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (widen_val : Z -> V -> V -> V)
    (t1 t2 : ptree V) : ptree V :=
  pt_generic_merge_hc intern
    (fun a b => if fast_eq a b then Some a else None)
    (fun t => t)
    (fun t => t)
    (fun k v1 v2 => Some (if val_fast_eq v1 v2 then v1 else widen_val k v1 v2))
    t1 t2.

Definition pt_widen {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (widen_val : Z -> V -> V -> V)
    (t1 t2 : ptree V) : ptree V :=
  pt_widen_hc (fun x => x) fast_eq val_fast_eq widen_val t1 t2.

Theorem pt_widen_hc_spec : forall {V : Type} (intern : ptree V -> ptree V)
    (fast_eq : ptree V -> ptree V -> bool) (val_fast_eq : V -> V -> bool)
    (widen_val : Z -> V -> V -> V),
  (forall x, intern x = x) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    wf_ptree (pt_widen_hc intern fast_eq val_fast_eq widen_val t1 t2) /\
    forall k,
      match pt_find k t1, pt_find k t2 with
      | None, None => pt_find k (pt_widen_hc intern fast_eq val_fast_eq widen_val t1 t2) = None
      | Some v1, None => pt_find k (pt_widen_hc intern fast_eq val_fast_eq widen_val t1 t2) = Some v1
      | None, Some v2 => pt_find k (pt_widen_hc intern fast_eq val_fast_eq widen_val t1 t2) = Some v2
      | Some v1, Some v2 =>
          pt_find k (pt_widen_hc intern fast_eq val_fast_eq widen_val t1 t2) = Some (widen_val k v1 v2) \/
          (v1 = v2 /\ pt_find k (pt_widen_hc intern fast_eq val_fast_eq widen_val t1 t2) = Some v1)
      end.
Proof.
  intros V intern fast_eq val_fast_eq widen_val Hintern Hfeq Hvfeq t1 t2 H1 H2.
  (* Use a custom fast_same spec via widen_pointwise_spec so widen_val need not be idempotent. *)
  unfold pt_widen_hc.
  set (w_eff := fun k v1 v2 =>
         if val_fast_eq v1 v2 then v1 else widen_val k v1 v2).
  (* Prove directly by strong structural recursion? Even simpler: handle the
     fast_eq branch by using a canonical predicate-respecting wrapper. *)
  revert t2 H2. induction t1 as [| k1 v1 | p1 b1 l1 IHl1 r1 IHr1]; intros t2 H2.
  - assert (Hunf : pt_generic_merge_hc intern
                     (fun a b => if fast_eq a b then Some a else None)
                     (fun t => t) (fun t => t)
                     (fun k v1 v2 => Some (if val_fast_eq v1 v2 then v1 else widen_val k v1 v2))
                     Empty t2 =
                   if fast_eq Empty t2 then Empty else t2)
      by (destruct t2; simpl; destruct (fast_eq Empty _); reflexivity).
    rewrite Hunf. destruct (fast_eq Empty t2) eqn:E.
    + split; [constructor |].
      intro k. rewrite <- (Hfeq Empty t2 E k). reflexivity.
    + split; [exact H2 |]. intro k. destruct (pt_find k t2); reflexivity.
  - induction t2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
    + simpl. destruct (fast_eq (Leaf k1 v1) Empty) eqn:E.
      * split; [exact H1 |].
        intro k. rewrite (Hfeq (Leaf k1 v1) Empty E k). reflexivity.
      * split; [exact H1 |]. intro k. destruct (pt_find k (Leaf k1 v1)); reflexivity.
    + simpl. destruct (fast_eq (Leaf k1 v1) (Leaf k2 v2)) eqn:E.
      * split; [exact H1 |].
        intro k. specialize (Hfeq (Leaf k1 v1) (Leaf k2 v2) E k).
        rewrite <- Hfeq. destruct (pt_find k (Leaf k1 v1)) as [v|]; [right; auto | reflexivity].
      * destruct (Z.eqb k1 k2) eqn:Hk.
        -- apply Z.eqb_eq in Hk. subst k2. rewrite Hintern.
           split; [apply wf_some; constructor |].
           intro k. unfold pt_find. simpl.
           destruct (Z.eqb k k1) eqn:Ek; [| reflexivity].
           apply Z.eqb_eq in Ek. subst k.
           destruct (val_fast_eq v1 v2) eqn:Ev.
           ++ apply Hvfeq in Ev. right. auto.
           ++ left. reflexivity.
        -- apply Z.eqb_neq in Hk.
           assert (Hres : wf_ptree (join_opt_hc intern (encode_key k1) (Leaf k1 v1)
                                                        (encode_key k2) (Leaf k2 v2)) /\
                          forall k, pt_find k (join_opt_hc intern (encode_key k1) (Leaf k1 v1)
                                                                  (encode_key k2) (Leaf k2 v2)) =
                                    merge_spec (fun _ v => Some v) (fun _ v => Some v)
                                      (fun k0 a b => Some (w_eff k0 a b)) k
                                      (pt_find k (Leaf k1 v1)) (pt_find k (Leaf k2 v2))).
           { apply (join_opt_disjoint_spec intern (fun t => t) (fun t => t)
                      (fun k0 a b => Some (w_eff k0 a b))
                      (fun _ v => Some v) (fun _ v => Some v)
                      (Leaf k1 v1) (Leaf k2 v2));
               try assumption; try constructor; simpl;
               try (intro Heq; apply Hk, encode_key_inj, Heq);
               try (pose proof (branch_bit_nonneg (encode_key k1) (encode_key k2)); lia);
               try (intro k0; destruct (pt_find k0 _); reflexivity). }
           destruct Hres as [Hwf Hfind]. split; [exact Hwf |].
           intro k. rewrite Hfind. unfold merge_spec.
           destruct (pt_find k (Leaf k1 v1)) as [a|], (pt_find k (Leaf k2 v2)) as [b|]; try reflexivity.
           unfold w_eff. destruct (val_fast_eq a b) eqn:Ev; [right; split; [apply Hvfeq; exact Ev | reflexivity] | left; reflexivity].
    + inversion H2 as [| ? Hne2]; subst.
      inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
      simpl. destruct (fast_eq (Leaf k1 v1) (Branch p2 b2 l2 r2)) eqn:E.
      * split; [exact H1 |].
        intro k. specialize (Hfeq _ _ E k). rewrite <- Hfeq.
        destruct (pt_find k (Leaf k1 v1)); [right; auto | reflexivity].
      * destruct (match_prefix (encode_key k1) p2 b2) eqn:Hmp.
        -- destruct (Z.testbit (encode_key k1) b2) eqn:Hbit1.
           ++ destruct (IHr2 (wf_some r2 Hwfr2)) as [Hwfr_m Hfr_m].
              assert (Hkr : forall k v, pt_find k (pt_generic_merge_hc intern
                              (fun a b => if fast_eq a b then Some a else None)
                              (fun t => t) (fun t => t)
                              (fun k0 a b => Some (if val_fast_eq a b then a else widen_val k0 a b))
                              (Leaf k1 v1) r2) = Some v ->
                            match_prefix (encode_key k) p2 b2 = true /\ Z.testbit (encode_key k) b2 = true).
              { intros k v Hf. specialize (Hfr_m k).
                destruct (pt_find k (Leaf k1 v1)) as [a|] eqn:Ha;
                destruct (pt_find k r2) as [b|] eqn:Hb.
                - eapply wf_ne_find_r; eauto.
                - unfold pt_find in Ha. simpl in Ha.
                  destruct (Z.eqb k k1) eqn:Ek; [| discriminate].
                  apply Z.eqb_eq in Ek. subst k. split; assumption.
                - eapply wf_ne_find_r; eauto.
                - congruence. }
              split.
              ** apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfl2 |].
                 intros k v Hf. eapply wf_ne_find_l; eauto.
              ** intro k. rewrite pt_find_mk_branch_hc; try assumption;
                   [| intros k0 v0 Hf0; eapply wf_ne_find_l; eauto
                    | intros k0 v0 Hf0; apply (proj2 (Hkr k0 v0 Hf0))].
                 destruct (Z.testbit (encode_key k) b2) eqn:Ek.
                 --- unfold pt_find. simpl. rewrite Ek. apply Hfr_m.
                 --- assert (Ha : pt_find k (Leaf k1 v1) = None).
                     { unfold pt_find. simpl.
                       destruct (Z.eqb k k1) eqn:E1; [apply Z.eqb_eq in E1; subst; congruence | reflexivity]. }
                     rewrite Ha. unfold pt_find. simpl. rewrite Ek.
                     destruct (pt_find_aux k (encode_key k) l2); reflexivity.
           ++ destruct (IHl2 (wf_some l2 Hwfl2)) as [Hwfl_m Hfl_m].
              assert (Hkl : forall k v, pt_find k (pt_generic_merge_hc intern
                              (fun a b => if fast_eq a b then Some a else None)
                              (fun t => t) (fun t => t)
                              (fun k0 a b => Some (if val_fast_eq a b then a else widen_val k0 a b))
                              (Leaf k1 v1) l2) = Some v ->
                            match_prefix (encode_key k) p2 b2 = true /\ Z.testbit (encode_key k) b2 = false).
              { intros k v Hf. specialize (Hfl_m k).
                destruct (pt_find k (Leaf k1 v1)) as [a|] eqn:Ha;
                destruct (pt_find k l2) as [b|] eqn:Hb.
                - eapply wf_ne_find_l; eauto.
                - unfold pt_find in Ha. simpl in Ha.
                  destruct (Z.eqb k k1) eqn:Ek; [| discriminate].
                  apply Z.eqb_eq in Ek. subst k. split; assumption.
                - eapply wf_ne_find_l; eauto.
                - congruence. }
              split.
              ** apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfr2 |].
                 intros k v Hf. eapply wf_ne_find_r; eauto.
              ** intro k. rewrite pt_find_mk_branch_hc; try assumption;
                   [| intros k0 v0 Hf0; apply (proj2 (Hkl k0 v0 Hf0))
                    | intros k0 v0 Hf0; eapply wf_ne_find_r; eauto].
                 destruct (Z.testbit (encode_key k) b2) eqn:Ek.
                 --- assert (Ha : pt_find k (Leaf k1 v1) = None).
                     { unfold pt_find. simpl.
                       destruct (Z.eqb k k1) eqn:E1; [apply Z.eqb_eq in E1; subst; congruence | reflexivity]. }
                     rewrite Ha. unfold pt_find. simpl. rewrite Ek.
                     destruct (pt_find_aux k (encode_key k) r2); reflexivity.
                 --- unfold pt_find. simpl. rewrite Ek. apply Hfl_m.
        -- assert (Hneq : encode_key k1 <> p2).
           { intro Heq. rewrite <- Heq in Hmp, Hmp2.
             unfold match_prefix in Hmp. rewrite Hmp2, Z.eqb_refl in Hmp. discriminate. }
           assert (Hlt_b : b2 < branch_bit (encode_key k1) p2).
           { apply branch_bit_gt_of_prefix_mismatch; try assumption.
             - apply encode_key_nonneg.
             - rewrite Hmp2. unfold match_prefix in Hmp. apply Z.eqb_neq. exact Hmp. }
           assert (Hres : wf_ptree (join_opt_hc intern (encode_key k1) (Leaf k1 v1)
                                                        p2 (Branch p2 b2 l2 r2)) /\
                          forall k, pt_find k (join_opt_hc intern (encode_key k1) (Leaf k1 v1)
                                                                  p2 (Branch p2 b2 l2 r2)) =
                                    merge_spec (fun _ v => Some v) (fun _ v => Some v)
                                      (fun k0 a b => Some (w_eff k0 a b)) k
                                      (pt_find k (Leaf k1 v1)) (pt_find k (Branch p2 b2 l2 r2))).
           { apply (join_opt_disjoint_spec intern (fun t => t) (fun t => t)
                      (fun k0 a b => Some (w_eff k0 a b))
                      (fun _ v => Some v) (fun _ v => Some v)
                      (Leaf k1 v1) (Branch p2 b2 l2 r2));
               try assumption; try constructor; simpl; try lia;
               try (intro k0; destruct (pt_find k0 _); reflexivity). }
           destruct Hres as [Hwf Hfind]. split; [exact Hwf |].
           intro k. rewrite Hfind. unfold merge_spec.
           destruct (pt_find k (Leaf k1 v1)) as [a|], (pt_find k (Branch p2 b2 l2 r2)) as [b|]; try reflexivity.
           unfold w_eff. destruct (val_fast_eq a b) eqn:Ev; [right; split; [apply Hvfeq; exact Ev | reflexivity] | left; reflexivity].
  - inversion H1 as [| ? Hne1]; subst.
    inversion Hne1 as [| ? ? ? ? Hb1 Hp1 Hmp1 Hwfl1 Hwfr1 Hbl1 Hbr1 Hpl1 Hpr1 Htl1 Htr1]; subst.
    induction t2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
    + simpl. destruct (fast_eq (Branch p1 b1 l1 r1) Empty) eqn:E.
      * split; [exact H1 |].
        intro k. rewrite (Hfeq (Branch p1 b1 l1 r1) Empty E k). reflexivity.
      * split; [exact H1 |]. intro k. destruct (pt_find k (Branch p1 b1 l1 r1)); reflexivity.
    + simpl. destruct (fast_eq (Branch p1 b1 l1 r1) (Leaf k2 v2)) eqn:E.
      * split; [exact H1 |].
        intro k. specialize (Hfeq _ _ E k). rewrite <- Hfeq.
        destruct (pt_find k (Branch p1 b1 l1 r1)); [right; auto | reflexivity].
      * destruct (match_prefix (encode_key k2) p1 b1) eqn:Hmp.
        -- destruct (Z.testbit (encode_key k2) b1) eqn:Hbit2.
           ++ destruct (IHr1 (wf_some r1 Hwfr1) (Leaf k2 v2) H2) as [Hwfr_m Hfr_m].
              assert (Hkr : forall k v, pt_find k (pt_generic_merge_hc intern
                              (fun a b => if fast_eq a b then Some a else None)
                              (fun t => t) (fun t => t)
                              (fun k0 a b => Some (if val_fast_eq a b then a else widen_val k0 a b))
                              r1 (Leaf k2 v2)) = Some v ->
                            match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = true).
              { intros k v Hf. specialize (Hfr_m k).
                destruct (pt_find k r1) as [a|] eqn:Ha;
                destruct (pt_find k (Leaf k2 v2)) as [b|] eqn:Hb.
                - eapply wf_ne_find_r; eauto.
                - eapply wf_ne_find_r; eauto.
                - unfold pt_find in Hb. simpl in Hb.
                  destruct (Z.eqb k k2) eqn:Ek; [| discriminate].
                  apply Z.eqb_eq in Ek. subst k. split; assumption.
                - congruence. }
              split.
              ** apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfl1 |].
                 intros k v Hf. eapply wf_ne_find_l; eauto.
              ** intro k. rewrite pt_find_mk_branch_hc; try assumption;
                   [| intros k0 v0 Hf0; eapply wf_ne_find_l; eauto
                    | intros k0 v0 Hf0; apply (proj2 (Hkr k0 v0 Hf0))].
                 destruct (Z.testbit (encode_key k) b1) eqn:Ek.
                 --- unfold pt_find. simpl. rewrite Ek. apply Hfr_m.
                 --- assert (Hb : pt_find k (Leaf k2 v2) = None).
                     { unfold pt_find. simpl.
                       destruct (Z.eqb k k2) eqn:E2; [apply Z.eqb_eq in E2; subst; congruence | reflexivity]. }
                     rewrite Hb. unfold pt_find. simpl. rewrite Ek.
                     destruct (pt_find_aux k (encode_key k) l1); reflexivity.
           ++ destruct (IHl1 (wf_some l1 Hwfl1) (Leaf k2 v2) H2) as [Hwfl_m Hfl_m].
              assert (Hkl : forall k v, pt_find k (pt_generic_merge_hc intern
                              (fun a b => if fast_eq a b then Some a else None)
                              (fun t => t) (fun t => t)
                              (fun k0 a b => Some (if val_fast_eq a b then a else widen_val k0 a b))
                              l1 (Leaf k2 v2)) = Some v ->
                            match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = false).
              { intros k v Hf. specialize (Hfl_m k).
                destruct (pt_find k l1) as [a|] eqn:Ha;
                destruct (pt_find k (Leaf k2 v2)) as [b|] eqn:Hb.
                - eapply wf_ne_find_l; eauto.
                - eapply wf_ne_find_l; eauto.
                - unfold pt_find in Hb. simpl in Hb.
                  destruct (Z.eqb k k2) eqn:Ek; [| discriminate].
                  apply Z.eqb_eq in Ek. subst k. split; assumption.
                - congruence. }
              split.
              ** apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfr1 |].
                 intros k v Hf. eapply wf_ne_find_r; eauto.
              ** intro k. rewrite pt_find_mk_branch_hc; try assumption;
                   [| intros k0 v0 Hf0; apply (proj2 (Hkl k0 v0 Hf0))
                    | intros k0 v0 Hf0; eapply wf_ne_find_r; eauto].
                 destruct (Z.testbit (encode_key k) b1) eqn:Ek.
                 --- assert (Hb : pt_find k (Leaf k2 v2) = None).
                     { unfold pt_find. simpl.
                       destruct (Z.eqb k k2) eqn:E2; [apply Z.eqb_eq in E2; subst; congruence | reflexivity]. }
                     rewrite Hb. unfold pt_find. simpl. rewrite Ek.
                     destruct (pt_find_aux k (encode_key k) r1); reflexivity.
                 --- unfold pt_find. simpl. rewrite Ek. apply Hfl_m.
        -- assert (Hneq : p1 <> encode_key k2).
           { intro Heq. rewrite Heq in Hmp, Hmp1.
             unfold match_prefix in Hmp. rewrite Hmp1, Z.eqb_refl in Hmp. discriminate. }
           assert (Hlt_b : b1 < branch_bit p1 (encode_key k2)).
           { apply branch_bit_gt_of_prefix_mismatch; try assumption.
             - apply encode_key_nonneg.
             - rewrite Hmp1. unfold match_prefix in Hmp.
               intro Heq. apply Z.eqb_neq in Hmp. apply Hmp. symmetry. exact Heq. }
           assert (Hres : wf_ptree (join_opt_hc intern p1 (Branch p1 b1 l1 r1)
                                                        (encode_key k2) (Leaf k2 v2)) /\
                          forall k, pt_find k (join_opt_hc intern p1 (Branch p1 b1 l1 r1)
                                                                  (encode_key k2) (Leaf k2 v2)) =
                                    merge_spec (fun _ v => Some v) (fun _ v => Some v)
                                      (fun k0 a b => Some (w_eff k0 a b)) k
                                      (pt_find k (Branch p1 b1 l1 r1)) (pt_find k (Leaf k2 v2))).
           { apply (join_opt_disjoint_spec intern (fun t => t) (fun t => t)
                      (fun k0 a b => Some (w_eff k0 a b))
                      (fun _ v => Some v) (fun _ v => Some v)
                      (Branch p1 b1 l1 r1) (Leaf k2 v2));
               try assumption; try constructor; simpl; try lia;
               try (intro k0; destruct (pt_find k0 _); reflexivity). }
           destruct Hres as [Hwf Hfind]. split; [exact Hwf |].
           intro k. rewrite Hfind. unfold merge_spec.
           destruct (pt_find k (Branch p1 b1 l1 r1)) as [a|], (pt_find k (Leaf k2 v2)) as [b|]; try reflexivity.
           unfold w_eff. destruct (val_fast_eq a b) eqn:Ev; [right; split; [apply Hvfeq; exact Ev | reflexivity] | left; reflexivity].
    + inversion H2 as [| ? Hne2]; subst.
      inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
      simpl. destruct (fast_eq (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)) eqn:E.
      * split; [exact H1 |].
        intro k. specialize (Hfeq _ _ E k). rewrite <- Hfeq.
        destruct (pt_find k (Branch p1 b1 l1 r1)); [right; auto | reflexivity].
      * destruct (Z.eqb b1 b2 && Z.eqb p1 p2) eqn:Hsame.
        -- apply andb_true_iff in Hsame. destruct Hsame as [Hb_eq Hp_eq].
           apply Z.eqb_eq in Hb_eq. apply Z.eqb_eq in Hp_eq. subst b2 p2.
           destruct (IHl1 (wf_some l1 Hwfl1) l2 (wf_some l2 Hwfl2)) as [Hwfl_m Hfl_m].
           destruct (IHr1 (wf_some r1 Hwfr1) r2 (wf_some r2 Hwfr2)) as [Hwfr_m Hfr_m].
           assert (Hkl : forall k v, pt_find k (pt_generic_merge_hc intern
                           (fun a b => if fast_eq a b then Some a else None)
                           (fun t => t) (fun t => t)
                           (fun k0 a b => Some (if val_fast_eq a b then a else widen_val k0 a b))
                           l1 l2) = Some v ->
                         match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = false).
           { intros k v Hf. specialize (Hfl_m k).
             destruct (pt_find k l1) as [a|] eqn:Ha; destruct (pt_find k l2) as [b|] eqn:Hb;
               try (eapply wf_ne_find_l; [exact Hne1 | exact Ha]);
               try (eapply wf_ne_find_l; [exact Hne2 | exact Hb]);
               congruence. }
           assert (Hkr : forall k v, pt_find k (pt_generic_merge_hc intern
                           (fun a b => if fast_eq a b then Some a else None)
                           (fun t => t) (fun t => t)
                           (fun k0 a b => Some (if val_fast_eq a b then a else widen_val k0 a b))
                           r1 r2) = Some v ->
                         match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = true).
           { intros k v Hf. specialize (Hfr_m k).
             destruct (pt_find k r1) as [a|] eqn:Ha; destruct (pt_find k r2) as [b|] eqn:Hb;
               try (eapply wf_ne_find_r; [exact Hne1 | exact Ha]);
               try (eapply wf_ne_find_r; [exact Hne2 | exact Hb]);
               congruence. }
           split; [apply wf_mk_branch_hc; assumption |].
           intro k. rewrite pt_find_mk_branch_hc; try assumption;
             [| intros k0 v0 Hf0; apply (proj2 (Hkl k0 v0 Hf0))
              | intros k0 v0 Hf0; apply (proj2 (Hkr k0 v0 Hf0))].
           unfold pt_find. simpl.
           destruct (Z.testbit (encode_key k) b1); [apply Hfr_m | apply Hfl_m].
        -- destruct ((b2 <? b1) && match_prefix p2 p1 b1) eqn:H1gt2.
           ++ apply andb_true_iff in H1gt2. destruct H1gt2 as [Hlt Hmp21].
              apply Z.ltb_lt in Hlt.
              destruct (Z.testbit p2 b1) eqn:Hbit2.
              ** destruct (IHr1 (wf_some r1 Hwfr1) (Branch p2 b2 l2 r2) H2) as [Hwfr_m Hfr_m].
                 assert (Hkr : forall k v, pt_find k (pt_generic_merge_hc intern
                                 (fun a b => if fast_eq a b then Some a else None)
                                 (fun t => t) (fun t => t)
                                 (fun k0 a b => Some (if val_fast_eq a b then a else widen_val k0 a b))
                                 r1 (Branch p2 b2 l2 r2)) = Some v ->
                               match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = true).
                 { intros k v Hf. specialize (Hfr_m k).
                   destruct (pt_find k r1) as [a|] eqn:Ha;
                   destruct (pt_find k (Branch p2 b2 l2 r2)) as [b|] eqn:Hb;
                     try (eapply wf_ne_find_r; [exact Hne1 | exact Ha]); [| congruence].
                   pose proof (wf_ne_find_match_prefix_above (Branch p2 b2 l2 r2) p1 b1
                                 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k b Hb) as [Mp Bit].
                   simpl in Bit. rewrite Hbit2 in Bit. split; assumption. }
                 split; [apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfl1 | intros k v Hf; eapply wf_ne_find_l; eauto] |].
                 intro k. rewrite pt_find_mk_branch_hc; try assumption;
                   [| intros k0 v0 Hf0; eapply wf_ne_find_l; eauto
                    | intros k0 v0 Hf0; apply (proj2 (Hkr k0 v0 Hf0))].
                 destruct (Z.testbit (encode_key k) b1) eqn:Ek.
                 --- unfold pt_find. simpl. rewrite Ek. apply Hfr_m.
                 --- assert (Hnone2 : pt_find k (Branch p2 b2 l2 r2) = None).
                     { destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2; [| reflexivity].
                       pose proof (wf_ne_find_match_prefix_above (Branch p2 b2 l2 r2) p1 b1
                                     Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [_ Bit].
                       simpl in Bit. congruence. }
                     rewrite Hnone2. unfold pt_find. simpl. rewrite Ek.
                     destruct (pt_find_aux k (encode_key k) l1); reflexivity.
              ** destruct (IHl1 (wf_some l1 Hwfl1) (Branch p2 b2 l2 r2) H2) as [Hwfl_m Hfl_m].
                 assert (Hkl : forall k v, pt_find k (pt_generic_merge_hc intern
                                 (fun a b => if fast_eq a b then Some a else None)
                                 (fun t => t) (fun t => t)
                                 (fun k0 a b => Some (if val_fast_eq a b then a else widen_val k0 a b))
                                 l1 (Branch p2 b2 l2 r2)) = Some v ->
                               match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = false).
                 { intros k v Hf. specialize (Hfl_m k).
                   destruct (pt_find k l1) as [a|] eqn:Ha;
                   destruct (pt_find k (Branch p2 b2 l2 r2)) as [b|] eqn:Hb;
                     try (eapply wf_ne_find_l; [exact Hne1 | exact Ha]); [| congruence].
                   pose proof (wf_ne_find_match_prefix_above (Branch p2 b2 l2 r2) p1 b1
                                 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k b Hb) as [Mp Bit].
                   simpl in Bit. rewrite Hbit2 in Bit. split; assumption. }
                 split; [apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfr1 | intros k v Hf; eapply wf_ne_find_r; eauto] |].
                 intro k. rewrite pt_find_mk_branch_hc; try assumption;
                   [| intros k0 v0 Hf0; apply (proj2 (Hkl k0 v0 Hf0))
                    | intros k0 v0 Hf0; eapply wf_ne_find_r; eauto].
                 destruct (Z.testbit (encode_key k) b1) eqn:Ek.
                 --- assert (Hnone2 : pt_find k (Branch p2 b2 l2 r2) = None).
                     { destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2; [| reflexivity].
                       pose proof (wf_ne_find_match_prefix_above (Branch p2 b2 l2 r2) p1 b1
                                     Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [_ Bit].
                       simpl in Bit. congruence. }
                     rewrite Hnone2. unfold pt_find. simpl. rewrite Ek.
                     destruct (pt_find_aux k (encode_key k) r1); reflexivity.
                 --- unfold pt_find. simpl. rewrite Ek. apply Hfl_m.
           ++ destruct ((b1 <? b2) && match_prefix p1 p2 b2) eqn:H2gt1.
              ** apply andb_true_iff in H2gt1. destruct H2gt1 as [Hlt Hmp12].
                 apply Z.ltb_lt in Hlt.
                 destruct (Z.testbit p1 b2) eqn:Hbit1.
                 --- destruct (IHr2 (wf_some r2 Hwfr2)) as [Hwfr_m Hfr_m].
                     assert (Hkr : forall k v, pt_find k (pt_generic_merge_hc intern
                                     (fun a b => if fast_eq a b then Some a else None)
                                     (fun t => t) (fun t => t)
                                     (fun k0 a b => Some (if val_fast_eq a b then a else widen_val k0 a b))
                                     (Branch p1 b1 l1 r1) r2) = Some v ->
                                   match_prefix (encode_key k) p2 b2 = true /\ Z.testbit (encode_key k) b2 = true).
                     { intros k v Hf. specialize (Hfr_m k).
                       destruct (pt_find k (Branch p1 b1 l1 r1)) as [a|] eqn:Ha;
                       destruct (pt_find k r2) as [b|] eqn:Hb;
                         try (eapply wf_ne_find_r; [exact Hne2 | exact Hb]); [| congruence].
                       pose proof (wf_ne_find_match_prefix_above (Branch p1 b1 l1 r1) p2 b2
                                     Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k a Ha) as [Mp Bit].
                       simpl in Bit. rewrite Hbit1 in Bit. split; assumption. }
                     split; [apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfl2 | intros k v Hf; eapply wf_ne_find_l; eauto] |].
                     intro k. rewrite pt_find_mk_branch_hc; try assumption;
                       [| intros k0 v0 Hf0; eapply wf_ne_find_l; eauto
                        | intros k0 v0 Hf0; apply (proj2 (Hkr k0 v0 Hf0))].
                     destruct (Z.testbit (encode_key k) b2) eqn:Ek.
                     +++ unfold pt_find. simpl. rewrite Ek. apply Hfr_m.
                     +++ assert (Hnone1 : pt_find k (Branch p1 b1 l1 r1) = None).
                         { destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                           pose proof (wf_ne_find_match_prefix_above (Branch p1 b1 l1 r1) p2 b2
                                         Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [_ Bit].
                           simpl in Bit. congruence. }
                         rewrite Hnone1. unfold pt_find. simpl. rewrite Ek.
                         destruct (pt_find_aux k (encode_key k) l2); reflexivity.
                 --- destruct (IHl2 (wf_some l2 Hwfl2)) as [Hwfl_m Hfl_m].
                     assert (Hkl : forall k v, pt_find k (pt_generic_merge_hc intern
                                     (fun a b => if fast_eq a b then Some a else None)
                                     (fun t => t) (fun t => t)
                                     (fun k0 a b => Some (if val_fast_eq a b then a else widen_val k0 a b))
                                     (Branch p1 b1 l1 r1) l2) = Some v ->
                                   match_prefix (encode_key k) p2 b2 = true /\ Z.testbit (encode_key k) b2 = false).
                     { intros k v Hf. specialize (Hfl_m k).
                       destruct (pt_find k (Branch p1 b1 l1 r1)) as [a|] eqn:Ha;
                       destruct (pt_find k l2) as [b|] eqn:Hb;
                         try (eapply wf_ne_find_l; [exact Hne2 | exact Hb]); [| congruence].
                       pose proof (wf_ne_find_match_prefix_above (Branch p1 b1 l1 r1) p2 b2
                                     Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k a Ha) as [Mp Bit].
                       simpl in Bit. rewrite Hbit1 in Bit. split; assumption. }
                     split; [apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfr2 | intros k v Hf; eapply wf_ne_find_r; eauto] |].
                     intro k. rewrite pt_find_mk_branch_hc; try assumption;
                       [| intros k0 v0 Hf0; apply (proj2 (Hkl k0 v0 Hf0))
                        | intros k0 v0 Hf0; eapply wf_ne_find_r; eauto].
                     destruct (Z.testbit (encode_key k) b2) eqn:Ek.
                     +++ assert (Hnone1 : pt_find k (Branch p1 b1 l1 r1) = None).
                         { destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                           pose proof (wf_ne_find_match_prefix_above (Branch p1 b1 l1 r1) p2 b2
                                         Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [_ Bit].
                           simpl in Bit. congruence. }
                         rewrite Hnone1. unfold pt_find. simpl. rewrite Ek.
                         destruct (pt_find_aux k (encode_key k) r2); reflexivity.
                     +++ unfold pt_find. simpl. rewrite Ek. apply Hfl_m.
              ** assert (Hdisj_bb : p1 <> p2 /\ b1 < branch_bit p1 p2 /\ b2 < branch_bit p1 p2).
                 { destruct (Z.lt_trichotomy b1 b2) as [Hlt | [Heq | Hgt]].
                   - assert (Hltb : (b1 <? b2) = true) by (apply Z.ltb_lt; exact Hlt).
                     rewrite Hltb in H2gt1. simpl in H2gt1.
                     assert (Hmne : mask_prefix p1 b2 <> mask_prefix p2 b2).
                     { rewrite Hmp2. unfold match_prefix in H2gt1. apply Z.eqb_neq. exact H2gt1. }
                     assert (Hbb : b2 < branch_bit p1 p2) by (apply branch_bit_gt_of_prefix_mismatch; assumption).
                     repeat split; [congruence | lia | exact Hbb].
                   - subst b2. rewrite Z.eqb_refl in Hsame. simpl in Hsame.
                     apply Z.eqb_neq in Hsame.
                     assert (Hmne : mask_prefix p1 b1 <> mask_prefix p2 b1) by (rewrite Hmp1, Hmp2; exact Hsame).
                     assert (Hbb : b1 < branch_bit p1 p2) by (apply branch_bit_gt_of_prefix_mismatch; assumption).
                     repeat split; assumption.
                   - assert (Hltb : (b2 <? b1) = true) by (apply Z.ltb_lt; exact Hgt).
                     rewrite Hltb in H1gt2. simpl in H1gt2.
                     assert (Hmne : mask_prefix p1 b1 <> mask_prefix p2 b1).
                     { rewrite Hmp1. unfold match_prefix in H1gt2.
                       intro Heq. apply Z.eqb_neq in H1gt2. apply H1gt2. symmetry. exact Heq. }
                     assert (Hbb : b1 < branch_bit p1 p2) by (apply branch_bit_gt_of_prefix_mismatch; assumption).
                     repeat split; [congruence | exact Hbb | lia]. }
                 destruct Hdisj_bb as [Hpneq [Hlt1 Hlt2]].
                 assert (Hres : wf_ptree (join_opt_hc intern p1 (Branch p1 b1 l1 r1)
                                                              p2 (Branch p2 b2 l2 r2)) /\
                                forall k, pt_find k (join_opt_hc intern p1 (Branch p1 b1 l1 r1)
                                                                        p2 (Branch p2 b2 l2 r2)) =
                                          merge_spec (fun _ v => Some v) (fun _ v => Some v)
                                            (fun k0 a b => Some (w_eff k0 a b)) k
                                            (pt_find k (Branch p1 b1 l1 r1))
                                            (pt_find k (Branch p2 b2 l2 r2))).
                 { apply (join_opt_disjoint_spec intern (fun t => t) (fun t => t)
                            (fun k0 a b => Some (w_eff k0 a b))
                            (fun _ v => Some v) (fun _ v => Some v)
                            (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2));
                     try assumption; simpl; try assumption;
                     try (intro k0; destruct (pt_find k0 _); reflexivity). }
                 destruct Hres as [Hwf Hfind]. split; [exact Hwf |].
                 intro k. rewrite Hfind. unfold merge_spec.
                 destruct (pt_find k (Branch p1 b1 l1 r1)) as [a|],
                          (pt_find k (Branch p2 b2 l2 r2)) as [b|]; try reflexivity.
                 unfold w_eff. destruct (val_fast_eq a b) eqn:Ev;
                   [right; split; [apply Hvfeq; exact Ev | reflexivity] | left; reflexivity].
Qed.

(** ** Verified Key Renaming ([pt_replace_key_hc] / [pt_replace_key])

    Addresses upstream Frama-C HPT-02 (where [Hptmap.replace_key] hardcodes
    [~symmetric:true ~idempotent:true], silently dropping [decide] on shared
    values or flipping argument order). *)

Definition pt_add_with_hc {V : Type} (intern : ptree V -> ptree V)
    (combine : Z -> V -> V -> V) (k : Z) (v : V) (t : ptree V) : ptree V :=
  pt_replace_hc intern
    (fun cur =>
       match cur with
       | None => Some v
       | Some v0 => Some (combine k v0 v)
       end)
    k t.

Definition pt_replace_key_hc {V : Type} (intern : ptree V -> ptree V)
    (decide : Z -> V -> V -> V) (shape : ptree Z) (t : ptree V) : ptree V :=
  pt_fold
    (fun k v acc =>
       let k' := match pt_find k shape with Some nk => nk | None => k end in
       pt_add_with_hc intern decide k' v acc)
    t Empty.

Definition pt_replace_key {V : Type}
    (decide : Z -> V -> V -> V) (shape : ptree Z) (t : ptree V) : ptree V :=
  pt_replace_key_hc (fun x => x) decide shape t.

Theorem wf_pt_replace_key_hc : forall {V : Type} (intern : ptree V -> ptree V)
    (decide : Z -> V -> V -> V) (shape : ptree Z) (t : ptree V),
  (forall x, intern x = x) ->
  wf_ptree (pt_replace_key_hc intern decide shape t).
Proof.
  intros V intern decide shape t Hintern.
  unfold pt_replace_key_hc.
  assert (Hgen : forall acc, wf_ptree acc ->
            wf_ptree (pt_fold (fun k v a =>
                                 let k' := match pt_find k shape with Some nk => nk | None => k end in
                                 pt_add_with_hc intern decide k' v a) t acc)).
  { induction t; intros acc Hacc; simpl.
    - exact Hacc.
    - unfold pt_add_with_hc. apply wf_pt_replace_hc; assumption.
    - apply IHt2, IHt1, Hacc. }
  apply Hgen. constructor.
Qed.

Theorem wf_pt_replace_key : forall {V : Type}
    (decide : Z -> V -> V -> V) (shape : ptree Z) (t : ptree V),
  wf_ptree (pt_replace_key decide shape t).
Proof.
  intros V decide shape t. apply wf_pt_replace_key_hc; auto.
Qed.

(** * Binary Predicates with O(1) Fast-Decision Short-Circuit *)

Inductive pred_mode : Type :=
| Pred_Universal : pred_mode
| Pred_Existential : pred_mode.

Inductive fast_decision : Type :=
| FD_True : fast_decision
| FD_False : fast_decision
| FD_Unknown : fast_decision.

Definition combine_mode (mode : pred_mode) (b1 b2 : bool) : bool :=
  match mode with
  | Pred_Universal => andb b1 b2
  | Pred_Existential => orb b1 b2
  end.

Definition pred_point_spec {A B : Type}
    (mode : pred_mode)
    (p_left : Z -> A -> bool)
    (p_right : Z -> B -> bool)
    (decide_both : Z -> A -> B -> bool)
    (t1 : ptree A) (t2 : ptree B) : Prop :=
  match mode with
  | Pred_Universal =>
      forall k,
        match pt_find k t1, pt_find k t2 with
        | None, None => True
        | Some a, None => p_left k a = true
        | None, Some b => p_right k b = true
        | Some a, Some b => decide_both k a b = true
        end
  | Pred_Existential =>
      exists k,
        match pt_find k t1, pt_find k t2 with
        | None, None => False
        | Some a, None => p_left k a = true
        | None, Some b => p_right k b = true
        | Some a, Some b => decide_both k a b = true
        end
  end.

Section BinaryPredicate.
  Context {A B : Type}.
  Variable mode : pred_mode.
  Variable decide_fast : ptree A -> ptree B -> fast_decision.
  Variable decide_both : Z -> A -> B -> bool.
  Variable decide_left : ptree A -> bool.
  Variable decide_right : ptree B -> bool.

  Fixpoint pt_binary_predicate (t1 : ptree A) : ptree B -> bool :=
    fix go2 (t2 : ptree B) : bool :=
      match decide_fast t1 t2 with
      | FD_True => true
      | FD_False => false
      | FD_Unknown =>
          match t1, t2 with
          | Empty, _ => decide_right t2
          | _, Empty => decide_left t1
          | Leaf k1 v1, Leaf k2 v2 =>
              if Z.eqb k1 k2 then decide_both k1 v1 v2
              else combine_mode mode (decide_left t1) (decide_right t2)
          | Leaf k1 v1, Branch p2 b2 l2 r2 =>
              let u1 := encode_key k1 in
              if match_prefix u1 p2 b2 then
                if Z.testbit u1 b2
                then combine_mode mode (decide_right l2) (go2 r2)
                else combine_mode mode (go2 l2) (decide_right r2)
              else combine_mode mode (decide_left t1) (decide_right t2)
          | Branch p1 b1 l1 r1, Leaf k2 v2 =>
              let u2 := encode_key k2 in
              if match_prefix u2 p1 b1 then
                if Z.testbit u2 b1
                then combine_mode mode (decide_left l1) (pt_binary_predicate r1 t2)
                else combine_mode mode (pt_binary_predicate l1 t2) (decide_left r1)
              else combine_mode mode (decide_left t1) (decide_right t2)
          | Branch p1 b1 l1 r1, Branch p2 b2 l2 r2 =>
              if Z.eqb b1 b2 && Z.eqb p1 p2 then
                combine_mode mode (pt_binary_predicate l1 l2) (pt_binary_predicate r1 r2)
              else if (b2 <? b1) && match_prefix p2 p1 b1 then
                if Z.testbit p2 b1
                then combine_mode mode (decide_left l1) (pt_binary_predicate r1 t2)
                else combine_mode mode (pt_binary_predicate l1 t2) (decide_left r1)
              else if (b1 <? b2) && match_prefix p1 p2 b2 then
                if Z.testbit p1 b2
                then combine_mode mode (decide_right l2) (go2 r2)
                else combine_mode mode (go2 l2) (decide_right r2)
              else combine_mode mode (decide_left t1) (decide_right t2)
          end
      end.

  Lemma combine_mode_iff : forall b1 b2 P1 P2,
    (b1 = true <-> P1) -> (b2 = true <-> P2) ->
    combine_mode mode b1 b2 = true <->
    match mode with
    | Pred_Universal => P1 /\ P2
    | Pred_Existential => P1 \/ P2
    end.
  Proof.
    intros b1 b2 P1 P2 H1 H2. destruct mode; simpl.
    - rewrite andb_true_iff, H1, H2. tauto.
    - rewrite orb_true_iff, H1, H2. tauto.
  Qed.

  Lemma pred_disjoint_iff :
    forall (p_left : Z -> A -> bool) (p_right : Z -> B -> bool)
      (t1 : ptree A) (t2 : ptree B),
    (forall k a b, pt_find k t1 = Some a -> pt_find k t2 = Some b -> False) ->
    (decide_left t1 = true <->
       match mode with
       | Pred_Universal => forall k a, pt_find k t1 = Some a -> p_left k a = true
       | Pred_Existential => exists k a, pt_find k t1 = Some a /\ p_left k a = true
       end) ->
    (decide_right t2 = true <->
       match mode with
       | Pred_Universal => forall k b, pt_find k t2 = Some b -> p_right k b = true
       | Pred_Existential => exists k b, pt_find k t2 = Some b /\ p_right k b = true
       end) ->
    combine_mode mode (decide_left t1) (decide_right t2) = true <->
    pred_point_spec mode p_left p_right decide_both t1 t2.
  Proof.
    intros p_left p_right t1 t2 Hdisj Hl Hr.
    rewrite (combine_mode_iff _ _ _ _ Hl Hr).
    destruct mode; simpl.
    - split.
      + intros [H1 H2] k.
        destruct (pt_find k t1) as [a|] eqn:Ea; destruct (pt_find k t2) as [b|] eqn:Eb.
        * exfalso. eapply Hdisj; eauto.
        * apply H1. exact Ea.
        * apply H2. exact Eb.
        * trivial.
      + intro Hall. split.
        * intros k a Ea. specialize (Hall k). rewrite Ea in Hall.
          destruct (pt_find k t2) as [b|] eqn:Eb; [exfalso; eapply Hdisj; eauto | exact Hall].
        * intros k b Eb. specialize (Hall k). rewrite Eb in Hall.
          destruct (pt_find k t1) as [a|] eqn:Ea; [exfalso; eapply Hdisj; eauto | exact Hall].
    - split.
      + intros [[k [a [Ea Ha]]] | [k [b [Eb Hb]]]].
        * exists k. rewrite Ea.
          destruct (pt_find k t2) as [b|] eqn:Eb; [exfalso; eapply Hdisj; eauto | exact Ha].
        * exists k. rewrite Eb.
          destruct (pt_find k t1) as [a|] eqn:Ea; [exfalso; eapply Hdisj; eauto | exact Hb].
      + intros [k Hk].
        destruct (pt_find k t1) as [a|] eqn:Ea; destruct (pt_find k t2) as [b|] eqn:Eb.
        * exfalso. eapply Hdisj; eauto.
        * left. exists k, a. auto.
        * right. exists k, b. auto.
        * contradiction.
  Qed.

  Lemma pred_branch_split_iff :
    forall (p_left : Z -> A -> bool) (p_right : Z -> B -> bool)
      b (t1 : ptree A) (t2 : ptree B) (bl br : bool)
      (t1l t1r : ptree A) (t2l t2r : ptree B),
    (forall k, Z.testbit (encode_key k) b = false ->
       pt_find k t1 = pt_find k t1l /\ pt_find k t2 = pt_find k t2l) ->
    (forall k, Z.testbit (encode_key k) b = true ->
       pt_find k t1 = pt_find k t1r /\ pt_find k t2 = pt_find k t2r) ->
    (forall k, Z.testbit (encode_key k) b = true ->
       pt_find k t1l = None /\ pt_find k t2l = None) ->
    (forall k, Z.testbit (encode_key k) b = false ->
       pt_find k t1r = None /\ pt_find k t2r = None) ->
    (bl = true <-> pred_point_spec mode p_left p_right decide_both t1l t2l) ->
    (br = true <-> pred_point_spec mode p_left p_right decide_both t1r t2r) ->
    combine_mode mode bl br = true <->
    pred_point_spec mode p_left p_right decide_both t1 t2.
  Proof.
    intros p_left p_right b t1 t2 bl br t1l t1r t2l t2r Hfl Hfr Hnl Hnr Hbl Hbr.
    rewrite (combine_mode_iff _ _ _ _ Hbl Hbr).
    destruct mode; simpl.
    - split.
      + intros [Hl Hr] k.
        destruct (Z.testbit (encode_key k) b) eqn:Ek.
        * destruct (Hfr k Ek) as [E1 E2]. rewrite E1, E2. apply Hr.
        * destruct (Hfl k Ek) as [E1 E2]. rewrite E1, E2. apply Hl.
      + intro Hall. split; intro k.
        * destruct (Z.testbit (encode_key k) b) eqn:Ek.
          -- destruct (Hnl k Ek) as [E1 E2]. rewrite E1, E2. trivial.
          -- destruct (Hfl k Ek) as [E1 E2]. rewrite <- E1, <- E2. apply Hall.
        * destruct (Z.testbit (encode_key k) b) eqn:Ek.
          -- destruct (Hfr k Ek) as [E1 E2]. rewrite <- E1, <- E2. apply Hall.
          -- destruct (Hnr k Ek) as [E1 E2]. rewrite E1, E2. trivial.
    - split.
      + intros [[k Hk] | [k Hk]].
        * exists k. destruct (Z.testbit (encode_key k) b) eqn:Ek.
          -- destruct (Hnl k Ek) as [E1 E2]. rewrite E1, E2 in Hk. contradiction.
          -- destruct (Hfl k Ek) as [E1 E2]. rewrite E1, E2. exact Hk.
        * exists k. destruct (Z.testbit (encode_key k) b) eqn:Ek.
          -- destruct (Hfr k Ek) as [E1 E2]. rewrite E1, E2. exact Hk.
          -- destruct (Hnr k Ek) as [E1 E2]. rewrite E1, E2 in Hk. contradiction.
      + intros [k Hk].
        destruct (Z.testbit (encode_key k) b) eqn:Ek.
        * right. exists k. destruct (Hfr k Ek) as [E1 E2]. rewrite <- E1, <- E2. exact Hk.
        * left. exists k. destruct (Hfl k Ek) as [E1 E2]. rewrite <- E1, <- E2. exact Hk.
  Qed.

  Theorem pt_binary_predicate_spec :
    forall (p_left : Z -> A -> bool) (p_right : Z -> B -> bool),
    (forall t, wf_ptree t ->
       decide_left t = true <->
       match mode with
       | Pred_Universal => forall k a, pt_find k t = Some a -> p_left k a = true
       | Pred_Existential => exists k a, pt_find k t = Some a /\ p_left k a = true
       end) ->
    (forall t, wf_ptree t ->
       decide_right t = true <->
       match mode with
       | Pred_Universal => forall k b, pt_find k t = Some b -> p_right k b = true
       | Pred_Existential => exists k b, pt_find k t = Some b /\ p_right k b = true
       end) ->
    (forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
       (decide_fast t1 t2 = FD_True -> pred_point_spec mode p_left p_right decide_both t1 t2) /\
       (decide_fast t1 t2 = FD_False -> ~ pred_point_spec mode p_left p_right decide_both t1 t2)) ->
    forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
      pt_binary_predicate t1 t2 = true <->
      pred_point_spec mode p_left p_right decide_both t1 t2.
  Proof.
    intros p_left p_right Hleft Hright Hfast t1.
    assert (Hempty_r : forall t2, wf_ptree t2 ->
              decide_right t2 = true <->
              pred_point_spec mode p_left p_right decide_both Empty t2).
    { intros t2 Hw2. rewrite (Hright t2 Hw2). destruct mode; simpl.
      - split.
        + intros H k. destruct (pt_find k t2) as [b|] eqn:Eb; [apply H; exact Eb | trivial].
        + intros H k b Eb. specialize (H k). rewrite Eb in H. exact H.
      - split.
        + intros [k [b [Eb Hb]]]. exists k. rewrite Eb. exact Hb.
        + intros [k Hk]. destruct (pt_find k t2) as [b|] eqn:Eb; [exists k, b; auto | contradiction]. }
    assert (Hempty_l : forall t1', wf_ptree t1' ->
              decide_left t1' = true <->
              pred_point_spec mode p_left p_right decide_both t1' Empty).
    { intros t1' Hw1. rewrite (Hleft t1' Hw1). destruct mode; simpl.
      - split.
        + intros H k. destruct (pt_find k t1') as [a|] eqn:Ea; [apply H; exact Ea | trivial].
        + intros H k a Ea. specialize (H k). rewrite Ea in H. exact H.
      - split.
        + intros [k [a [Ea Ha]]]. exists k. rewrite Ea. exact Ha.
        + intros [k Hk]. destruct (pt_find k t1') as [a|] eqn:Ea; [exists k, a; auto | contradiction]. }
    induction t1 as [| k1 v1 | p1 b1 l1 IHl1 r1 IHr1]; intros t2 Hwf1 Hwf2.
    - assert (Hunf : pt_binary_predicate Empty t2 =
                     match decide_fast Empty t2 with
                     | FD_True => true
                     | FD_False => false
                     | FD_Unknown => decide_right t2
                     end) by (destruct t2; reflexivity).
      rewrite Hunf. destruct (decide_fast Empty t2) eqn:Hdf.
      + split; [intro; apply (proj1 (Hfast _ _ Hwf1 Hwf2) Hdf) | intro; reflexivity].
      + split; [discriminate | intro H; exfalso; exact (proj2 (Hfast _ _ Hwf1 Hwf2) Hdf H)].
      + apply Hempty_r; exact Hwf2.
    - induction t2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
      + simpl. destruct (decide_fast (Leaf k1 v1) Empty) eqn:Hdf.
        * split; [intro; apply (proj1 (Hfast _ _ Hwf1 Hwf2) Hdf) | intro; reflexivity].
        * split; [discriminate | intro H; exfalso; exact (proj2 (Hfast _ _ Hwf1 Hwf2) Hdf H)].
        * apply Hempty_l; exact Hwf1.
      + simpl. destruct (decide_fast (Leaf k1 v1) (Leaf k2 v2)) eqn:Hdf.
        * split; [intro; apply (proj1 (Hfast _ _ Hwf1 Hwf2) Hdf) | intro; reflexivity].
        * split; [discriminate | intro H; exfalso; exact (proj2 (Hfast _ _ Hwf1 Hwf2) Hdf H)].
        * destruct (Z.eqb k1 k2) eqn:Hk.
          -- apply Z.eqb_eq in Hk. subst k2.
             destruct mode; simpl.
             ++ split.
                ** intros Hd k. unfold pt_find. simpl.
                   destruct (Z.eqb k k1) eqn:Ek; [apply Z.eqb_eq in Ek; subst; exact Hd | trivial].
                ** intro Hall. specialize (Hall k1). unfold pt_find in Hall. simpl in Hall.
                   rewrite Z.eqb_refl in Hall. exact Hall.
             ++ split.
                ** intro Hd. exists k1. unfold pt_find. simpl. rewrite Z.eqb_refl. exact Hd.
                ** intros [k Hk]. unfold pt_find in Hk. simpl in Hk.
                   destruct (Z.eqb k k1) eqn:Ek; [apply Z.eqb_eq in Ek; subst; exact Hk | contradiction].
          -- apply Z.eqb_neq in Hk.
             apply pred_disjoint_iff; [| apply Hleft; exact Hwf1 | apply Hright; exact Hwf2].
             intros k a b Ea Eb. unfold pt_find in Ea, Eb. simpl in Ea, Eb.
             destruct (Z.eqb k k1) eqn:E1; [| discriminate].
             destruct (Z.eqb k k2) eqn:E2; [| discriminate].
             apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. congruence.
      + inversion Hwf2 as [| ? Hne2]; subst.
        inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
        simpl. destruct (decide_fast (Leaf k1 v1) (Branch p2 b2 l2 r2)) eqn:Hdf.
        * split; [intro; apply (proj1 (Hfast _ _ Hwf1 Hwf2) Hdf) | intro; reflexivity].
        * split; [discriminate | intro H; exfalso; exact (proj2 (Hfast _ _ Hwf1 Hwf2) Hdf H)].
        * destruct (match_prefix (encode_key k1) p2 b2) eqn:Hmp.
          -- destruct (Z.testbit (encode_key k1) b2) eqn:Hbit1.
             ++ apply (pred_branch_split_iff p_left p_right b2
                         (Leaf k1 v1) (Branch p2 b2 l2 r2)
                         (decide_right l2) (pt_binary_predicate (Leaf k1 v1) r2)
                         Empty (Leaf k1 v1) l2 r2).
                ** intros k Ek. split; [unfold pt_find; simpl; destruct (Z.eqb k k1) eqn:E; [apply Z.eqb_eq in E; subst; congruence | reflexivity] | unfold pt_find; simpl; rewrite Ek; reflexivity].
                ** intros k Ek. split; [reflexivity | unfold pt_find; simpl; rewrite Ek; reflexivity].
                ** intros k Ek. split; [reflexivity | eapply wf_ne_find_l_none_if_bit_true; eauto].
                ** intros k Ek. split; [unfold pt_find; simpl; destruct (Z.eqb k k1) eqn:E; [apply Z.eqb_eq in E; subst; congruence | reflexivity] | eapply wf_ne_find_r_none_if_bit_false; eauto].
                ** apply Hempty_r. apply wf_some; exact Hwfl2.
                ** apply IHr2. apply wf_some; exact Hwfr2.
             ++ apply (pred_branch_split_iff p_left p_right b2
                         (Leaf k1 v1) (Branch p2 b2 l2 r2)
                         (pt_binary_predicate (Leaf k1 v1) l2) (decide_right r2)
                         (Leaf k1 v1) Empty l2 r2).
                ** intros k Ek. split; [reflexivity | unfold pt_find; simpl; rewrite Ek; reflexivity].
                ** intros k Ek. split; [unfold pt_find; simpl; destruct (Z.eqb k k1) eqn:E; [apply Z.eqb_eq in E; subst; congruence | reflexivity] | unfold pt_find; simpl; rewrite Ek; reflexivity].
                ** intros k Ek. split; [unfold pt_find; simpl; destruct (Z.eqb k k1) eqn:E; [apply Z.eqb_eq in E; subst; congruence | reflexivity] | eapply wf_ne_find_l_none_if_bit_true; eauto].
                ** intros k Ek. split; [reflexivity | eapply wf_ne_find_r_none_if_bit_false; eauto].
                ** apply IHl2. apply wf_some; exact Hwfl2.
                ** apply Hempty_r. apply wf_some; exact Hwfr2.
          -- apply pred_disjoint_iff; [| apply Hleft; exact Hwf1 | apply Hright; exact Hwf2].
             intros k a b Ea Eb. unfold pt_find in Ea. simpl in Ea.
             destruct (Z.eqb k k1) eqn:E1; [| discriminate].
             apply Z.eqb_eq in E1. subst k.
             pose proof (wf_ne_find_outside_branch p2 b2 l2 r2 Hne2 k1 Hmp). congruence.
    - inversion Hwf1 as [| ? Hne1]; subst.
      inversion Hne1 as [| ? ? ? ? Hb1 Hp1 Hmp1 Hwfl1 Hwfr1 Hbl1 Hbr1 Hpl1 Hpr1 Htl1 Htr1]; subst.
      induction t2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
      + simpl. destruct (decide_fast (Branch p1 b1 l1 r1) Empty) eqn:Hdf.
        * split; [intro; apply (proj1 (Hfast _ _ Hwf1 Hwf2) Hdf) | intro; reflexivity].
        * split; [discriminate | intro H; exfalso; exact (proj2 (Hfast _ _ Hwf1 Hwf2) Hdf H)].
        * apply Hempty_l; exact Hwf1.
      + simpl. destruct (decide_fast (Branch p1 b1 l1 r1) (Leaf k2 v2)) eqn:Hdf.
        * split; [intro; apply (proj1 (Hfast _ _ Hwf1 Hwf2) Hdf) | intro; reflexivity].
        * split; [discriminate | intro H; exfalso; exact (proj2 (Hfast _ _ Hwf1 Hwf2) Hdf H)].
        * destruct (match_prefix (encode_key k2) p1 b1) eqn:Hmp.
          -- destruct (Z.testbit (encode_key k2) b1) eqn:Hbit2.
             ++ apply (pred_branch_split_iff p_left p_right b1
                         (Branch p1 b1 l1 r1) (Leaf k2 v2)
                         (decide_left l1) (pt_binary_predicate r1 (Leaf k2 v2))
                         l1 r1 Empty (Leaf k2 v2)).
                ** intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity | unfold pt_find; simpl; destruct (Z.eqb k k2) eqn:E; [apply Z.eqb_eq in E; subst; congruence | reflexivity]].
                ** intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity | reflexivity].
                ** intros k Ek. split; [eapply wf_ne_find_l_none_if_bit_true; eauto | reflexivity].
                ** intros k Ek. split; [eapply wf_ne_find_r_none_if_bit_false; eauto | unfold pt_find; simpl; destruct (Z.eqb k k2) eqn:E; [apply Z.eqb_eq in E; subst; congruence | reflexivity]].
                ** apply Hempty_l. apply wf_some; exact Hwfl1.
                ** apply IHr1; [apply wf_some; exact Hwfr1 | exact Hwf2].
             ++ apply (pred_branch_split_iff p_left p_right b1
                         (Branch p1 b1 l1 r1) (Leaf k2 v2)
                         (pt_binary_predicate l1 (Leaf k2 v2)) (decide_left r1)
                         l1 r1 (Leaf k2 v2) Empty).
                ** intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity | reflexivity].
                ** intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity | unfold pt_find; simpl; destruct (Z.eqb k k2) eqn:E; [apply Z.eqb_eq in E; subst; congruence | reflexivity]].
                ** intros k Ek. split; [eapply wf_ne_find_l_none_if_bit_true; eauto | unfold pt_find; simpl; destruct (Z.eqb k k2) eqn:E; [apply Z.eqb_eq in E; subst; congruence | reflexivity]].
                ** intros k Ek. split; [eapply wf_ne_find_r_none_if_bit_false; eauto | reflexivity].
                ** apply IHl1; [apply wf_some; exact Hwfl1 | exact Hwf2].
                ** apply Hempty_l. apply wf_some; exact Hwfr1.
          -- apply pred_disjoint_iff; [| apply Hleft; exact Hwf1 | apply Hright; exact Hwf2].
             intros k a b Ea Eb. unfold pt_find in Eb. simpl in Eb.
             destruct (Z.eqb k k2) eqn:E2; [| discriminate].
             apply Z.eqb_eq in E2. subst k.
             pose proof (wf_ne_find_outside_branch p1 b1 l1 r1 Hne1 k2 Hmp). congruence.
      + inversion Hwf2 as [| ? Hne2]; subst.
        inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
        simpl. destruct (decide_fast (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)) eqn:Hdf.
        * split; [intro; apply (proj1 (Hfast _ _ Hwf1 Hwf2) Hdf) | intro; reflexivity].
        * split; [discriminate | intro H; exfalso; exact (proj2 (Hfast _ _ Hwf1 Hwf2) Hdf H)].
        * destruct (Z.eqb b1 b2 && Z.eqb p1 p2) eqn:Hsame.
          -- apply andb_true_iff in Hsame. destruct Hsame as [Hb_eq Hp_eq].
             apply Z.eqb_eq in Hb_eq. apply Z.eqb_eq in Hp_eq. subst b2 p2.
             apply (pred_branch_split_iff p_left p_right b1
                      (Branch p1 b1 l1 r1) (Branch p1 b1 l2 r2)
                      (pt_binary_predicate l1 l2) (pt_binary_predicate r1 r2)
                      l1 r1 l2 r2).
             ++ intros k Ek. split; unfold pt_find; simpl; rewrite Ek; reflexivity.
             ++ intros k Ek. split; unfold pt_find; simpl; rewrite Ek; reflexivity.
             ++ intros k Ek. split; eapply wf_ne_find_l_none_if_bit_true; eauto.
             ++ intros k Ek. split; eapply wf_ne_find_r_none_if_bit_false; eauto.
             ++ apply IHl1; [apply wf_some; exact Hwfl1 | apply wf_some; exact Hwfl2].
             ++ apply IHr1; [apply wf_some; exact Hwfr1 | apply wf_some; exact Hwfr2].
          -- destruct ((b2 <? b1) && match_prefix p2 p1 b1) eqn:H1gt2.
             ++ apply andb_true_iff in H1gt2. destruct H1gt2 as [Hlt Hmp21].
                apply Z.ltb_lt in Hlt.
                destruct (Z.testbit p2 b1) eqn:Hbit2.
                ** apply (pred_branch_split_iff p_left p_right b1
                            (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)
                            (decide_left l1) (pt_binary_predicate r1 (Branch p2 b2 l2 r2))
                            l1 r1 Empty (Branch p2 b2 l2 r2)).
                   --- intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity |].
                       destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2; [| reflexivity].
                       pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [_ Bit].
                       simpl in Bit. congruence.
                   --- intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity | reflexivity].
                   --- intros k Ek. split; [eapply wf_ne_find_l_none_if_bit_true; eauto | reflexivity].
                   --- intros k Ek. split; [eapply wf_ne_find_r_none_if_bit_false; eauto |].
                       destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2; [| reflexivity].
                       pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [_ Bit].
                       simpl in Bit. congruence.
                   --- apply Hempty_l. apply wf_some; exact Hwfl1.
                   --- apply IHr1; [apply wf_some; exact Hwfr1 | exact Hwf2].
                ** apply (pred_branch_split_iff p_left p_right b1
                            (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)
                            (pt_binary_predicate l1 (Branch p2 b2 l2 r2)) (decide_left r1)
                            l1 r1 (Branch p2 b2 l2 r2) Empty).
                   --- intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity | reflexivity].
                   --- intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity |].
                       destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2; [| reflexivity].
                       pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [_ Bit].
                       simpl in Bit. congruence.
                   --- intros k Ek. split; [eapply wf_ne_find_l_none_if_bit_true; eauto |].
                       destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2; [| reflexivity].
                       pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [_ Bit].
                       simpl in Bit. congruence.
                   --- intros k Ek. split; [eapply wf_ne_find_r_none_if_bit_false; eauto | reflexivity].
                   --- apply IHl1; [apply wf_some; exact Hwfl1 | exact Hwf2].
                   --- apply Hempty_l. apply wf_some; exact Hwfr1.
             ++ destruct ((b1 <? b2) && match_prefix p1 p2 b2) eqn:H2gt1.
                ** apply andb_true_iff in H2gt1. destruct H2gt1 as [Hlt Hmp12].
                   apply Z.ltb_lt in Hlt.
                   destruct (Z.testbit p1 b2) eqn:Hbit1.
                   --- apply (pred_branch_split_iff p_left p_right b2
                                (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)
                                (decide_right l2) (pt_binary_predicate (Branch p1 b1 l1 r1) r2)
                                Empty (Branch p1 b1 l1 r1) l2 r2).
                       +++ intros k Ek. split; [| unfold pt_find; simpl; rewrite Ek; reflexivity].
                           destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                           pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [_ Bit].
                           simpl in Bit. congruence.
                       +++ intros k Ek. split; [reflexivity | unfold pt_find; simpl; rewrite Ek; reflexivity].
                       +++ intros k Ek. split; [reflexivity | eapply wf_ne_find_l_none_if_bit_true; eauto].
                       +++ intros k Ek. split; [| eapply wf_ne_find_r_none_if_bit_false; eauto].
                           destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                           pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [_ Bit].
                           simpl in Bit. congruence.
                       +++ apply Hempty_r. apply wf_some; exact Hwfl2.
                       +++ apply IHr2. apply wf_some; exact Hwfr2.
                   --- apply (pred_branch_split_iff p_left p_right b2
                                (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)
                                (pt_binary_predicate (Branch p1 b1 l1 r1) l2) (decide_right r2)
                                (Branch p1 b1 l1 r1) Empty l2 r2).
                       +++ intros k Ek. split; [reflexivity | unfold pt_find; simpl; rewrite Ek; reflexivity].
                       +++ intros k Ek. split; [| unfold pt_find; simpl; rewrite Ek; reflexivity].
                           destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                           pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [_ Bit].
                           simpl in Bit. congruence.
                       +++ intros k Ek. split; [| eapply wf_ne_find_l_none_if_bit_true; eauto].
                           destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                           pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [_ Bit].
                           simpl in Bit. congruence.
                       +++ intros k Ek. split; [reflexivity | eapply wf_ne_find_r_none_if_bit_false; eauto].
                       +++ apply IHl2. apply wf_some; exact Hwfl2.
                       +++ apply Hempty_r. apply wf_some; exact Hwfr2.
                ** apply pred_disjoint_iff; [| apply Hleft; exact Hwf1 | apply Hright; exact Hwf2].
                   intros k a b Ea Eb.
                   pose proof (wf_ne_find_branch_prefix p1 b1 l1 r1 Hne1 k a Ea) as Mp1.
                   pose proof (wf_ne_find_branch_prefix p2 b2 l2 r2 Hne2 k b Eb) as Mp2.
                   destruct (Z.lt_trichotomy b1 b2) as [Hlt | [Heq | Hgt]].
                   --- assert (Hltb : (b1 <? b2) = true) by (apply Z.ltb_lt; exact Hlt).
                       rewrite Hltb in H2gt1. simpl in H2gt1.
                       pose proof (match_prefix_not_both (encode_key k) p1 p2 b1 b2 Hb1 Hlt Mp1 H2gt1).
                       congruence.
                   --- subst b2. rewrite Z.eqb_refl in Hsame. simpl in Hsame.
                       apply Z.eqb_neq in Hsame. rewrite match_prefix_iff in Mp1, Mp2. congruence.
                   --- assert (Hltb : (b2 <? b1) = true) by (apply Z.ltb_lt; exact Hgt).
                       rewrite Hltb in H1gt2. simpl in H1gt2.
                       pose proof (match_prefix_not_both (encode_key k) p2 p1 b2 b1 Hb2 Hgt Mp2 H1gt2).
                       congruence.
  Qed.
End BinaryPredicate.

(** * Inclusion, Equality, Intersection Test, and Structural Comparison *)

Definition decide_fast_inclusion {V : Type}
    (fast_eq : ptree V -> ptree V -> bool) (t1 t2 : ptree V) : fast_decision :=
  if fast_eq t1 t2 then FD_True
  else match t1 with
       | Empty => FD_True
       | _ => FD_Unknown
       end.

Definition pt_is_included {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool)
    (t1 t2 : ptree V) : bool :=
  pt_binary_predicate Pred_Universal
    (decide_fast_inclusion fast_eq)
    (fun _ v1 v2 => if val_fast_eq v1 v2 then true else val_le v1 v2)
    pt_is_empty
    (fun _ => true)
    t1 t2.

Theorem pt_is_included_iff : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    pt_is_included fast_eq val_fast_eq val_le t1 t2 = true <->
    forall k v1, pt_find k t1 = Some v1 ->
      exists v2, pt_find k t2 = Some v2 /\ val_le v1 v2 = true.
Proof.
  intros V fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl t1 t2 H1 H2.
  unfold pt_is_included.
  rewrite (pt_binary_predicate_spec Pred_Universal
             (decide_fast_inclusion fast_eq)
             (fun _ v1 v2 => if val_fast_eq v1 v2 then true else val_le v1 v2)
             pt_is_empty (fun _ => true)
             (fun _ _ => false) (fun _ _ => true)); try assumption.
  - simpl. split.
    + intros Hall k v1 E1. specialize (Hall k). rewrite E1 in Hall.
      destruct (pt_find k t2) as [v2|] eqn:E2; [| discriminate].
      exists v2. split; [reflexivity |].
      destruct (val_fast_eq v1 v2) eqn:Ev; [apply Hvfeq in Ev; subst; apply Hrefl | exact Hall].
    + intros Hinc k.
      destruct (pt_find k t1) as [v1|] eqn:E1; [| destruct (pt_find k t2); trivial].
      destruct (Hinc k v1 E1) as [v2 [E2 Hle]]. rewrite E2.
      destruct (val_fast_eq v1 v2); [reflexivity | exact Hle].
  - intros t Hwt. rewrite (pt_is_empty_iff t Hwt).
    split; [intros Hnil k a Ea; rewrite Hnil in Ea; discriminate
          | intros H k; destruct (pt_find k t) as [a|] eqn:Ea; [specialize (H k a Ea); discriminate | reflexivity]].
  - intros t _. split; auto.
  - intros a b Hwa Hwb. unfold decide_fast_inclusion. split.
    + destruct (fast_eq a b) eqn:E.
      * intros _ k. rewrite (Hfeq a b E k).
        destruct (pt_find k b) as [v|]; [destruct (val_fast_eq v v); [reflexivity | apply Hrefl] | trivial].
      * destruct a; [intros _ k; unfold pt_find; simpl; destruct (pt_find_aux k (encode_key k) b); trivial | discriminate | discriminate].
    + destruct (fast_eq a b); [discriminate | destruct a; discriminate].
Qed.

Definition pt_equal {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_eq : V -> V -> bool)
    (t1 t2 : ptree V) : bool :=
  pt_binary_predicate Pred_Universal
    (fun a b => if fast_eq a b then FD_True else FD_Unknown)
    (fun _ v1 v2 => if val_fast_eq v1 v2 then true else val_eq v1 v2)
    pt_is_empty
    pt_is_empty
    t1 t2.

Theorem pt_equal_iff : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_eq : V -> V -> bool),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v1 v2, val_eq v1 v2 = true <-> v1 = v2) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    pt_equal fast_eq val_fast_eq val_eq t1 t2 = true <-> t1 = t2.
Proof.
  intros V fast_eq val_fast_eq val_eq Hfeq Hvfeq Hveq t1 t2 H1 H2.
  unfold pt_equal.
  rewrite (pt_binary_predicate_spec Pred_Universal
             (fun a b => if fast_eq a b then FD_True else FD_Unknown)
             (fun _ v1 v2 => if val_fast_eq v1 v2 then true else val_eq v1 v2)
             pt_is_empty pt_is_empty
             (fun _ _ => false) (fun _ _ => false)); try assumption.
  - simpl. split.
    + intro Hall. apply wf_ptree_canonical; [exact H1 | exact H2 |].
      intro k. specialize (Hall k).
      destruct (pt_find k t1) as [v1|], (pt_find k t2) as [v2|];
        try reflexivity; try discriminate.
      f_equal. destruct (val_fast_eq v1 v2) eqn:Ev; [apply Hvfeq; exact Ev | apply Hveq; exact Hall].
    + intro Heq. subst t2. intro k.
      destruct (pt_find k t1) as [v|]; [| trivial].
      destruct (val_fast_eq v v); [reflexivity | apply Hveq; reflexivity].
  - intros t Hwt. rewrite (pt_is_empty_iff t Hwt).
    split; [intros Hnil k a Ea; rewrite Hnil in Ea; discriminate
          | intros H k; destruct (pt_find k t) as [a|] eqn:Ea; [specialize (H k a Ea); discriminate | reflexivity]].
  - intros t Hwt. rewrite (pt_is_empty_iff t Hwt).
    split; [intros Hnil k a Ea; rewrite Hnil in Ea; discriminate
          | intros H k; destruct (pt_find k t) as [a|] eqn:Ea; [specialize (H k a Ea); discriminate | reflexivity]].
  - intros a b Hwa Hwb. split.
    + destruct (fast_eq a b) eqn:E; [| discriminate].
      intros _ k. rewrite (Hfeq a b E k).
      destruct (pt_find k b) as [v|]; [| trivial].
      destruct (val_fast_eq v v); [reflexivity | apply Hveq; reflexivity].
    + destruct (fast_eq a b); discriminate.
Qed.

Definition decide_fast_intersection {A B : Type}
    (fast_eq : ptree A -> ptree B -> bool) (t1 : ptree A) (t2 : ptree B) : fast_decision :=
  match t1, t2 with
  | Empty, _ => FD_False
  | _, Empty => FD_False
  | _, _ => if fast_eq t1 t2 then FD_True else FD_Unknown
  end.

Definition pt_intersects {V : Type}
    (fast_eq : ptree V -> ptree V -> bool) (t1 t2 : ptree V) : bool :=
  pt_binary_predicate Pred_Existential
    (decide_fast_intersection fast_eq)
    (fun _ _ _ => true)
    (fun _ => false)
    (fun _ => false)
    t1 t2.

Theorem pt_intersects_iff : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    pt_intersects fast_eq t1 t2 = true <->
    exists k v1 v2, pt_find k t1 = Some v1 /\ pt_find k t2 = Some v2.
Proof.
  intros V fast_eq Hfeq t1 t2 H1 H2.
  unfold pt_intersects.
  rewrite (pt_binary_predicate_spec Pred_Existential
             (decide_fast_intersection fast_eq)
             (fun _ _ _ => true) (fun _ => false) (fun _ => false)
             (fun _ _ => false) (fun _ _ => false)); try assumption.
  - simpl. split.
    + intros [k Hk].
      destruct (pt_find k t1) as [v1|] eqn:E1; destruct (pt_find k t2) as [v2|] eqn:E2;
        try discriminate; try contradiction.
      exists k, v1, v2. auto.
    + intros [k [v1 [v2 [E1 E2]]]]. exists k. rewrite E1, E2. reflexivity.
  - intros t _. split; [discriminate | intros [k [a [_ H]]]; discriminate].
  - intros t _. split; [discriminate | intros [k [b [_ H]]]; discriminate].
  - intros a b Hwa Hwb. unfold decide_fast_intersection. split.
    + destruct a; [discriminate | |]; destruct b; try discriminate;
        destruct (fast_eq _ _) eqn:E; try discriminate; intros _;
        inversion Hwa as [| ? Hnea]; subst;
        destruct (wf_ne_nonempty _ Hnea) as [kx [vx Hf]];
        exists kx; rewrite <- (Hfeq _ _ E kx), Hf; reflexivity.
    + destruct a.
      * intros _ [k Hk]. unfold pt_find in Hk. simpl in Hk.
        destruct (pt_find_aux k (encode_key k) b); [discriminate | contradiction].
      * destruct b; [intros _ [k Hk]; unfold pt_find in Hk; simpl in Hk; destruct (Z.eqb k z); [discriminate | contradiction] | destruct (fast_eq _ _); discriminate | destruct (fast_eq _ _); discriminate].
      * destruct b; [intros _ [k Hk]; unfold pt_find in Hk; simpl in Hk; destruct (if Z.testbit (encode_key k) z0 then pt_find_aux k (encode_key k) a2 else pt_find_aux k (encode_key k) a1); [discriminate | contradiction] | destruct (fast_eq _ _); discriminate | destruct (fast_eq _ _); discriminate].
Qed.

(** ** Structural Total-Order Comparison ([pt_compare]) *)

Fixpoint pt_compare {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_cmp : V -> V -> comparison)
    (t1 t2 : ptree V) : comparison :=
  if fast_eq t1 t2 then Eq
  else match t1, t2 with
  | Empty, Empty => Eq
  | Empty, _ => Lt
  | _, Empty => Gt
  | Leaf k1 v1, Leaf k2 v2 =>
      match Z.compare k1 k2 with
      | Eq => val_cmp v1 v2
      | c => c
      end
  | Leaf _ _, Branch _ _ _ _ => Lt
  | Branch _ _ _ _, Leaf _ _ => Gt
  | Branch p1 b1 l1 r1, Branch p2 b2 l2 r2 =>
      match Z.compare p1 p2 with
      | Eq =>
          match Z.compare b1 b2 with
          | Eq =>
              match pt_compare fast_eq val_cmp l1 l2 with
              | Eq => pt_compare fast_eq val_cmp r1 r2
              | c => c
              end
          | c => c
          end
      | c => c
      end
  end.
