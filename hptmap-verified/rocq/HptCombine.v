From Stdlib Require Import ZArith Bool List Lia.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps.
Import ListNotations.
Open Scope Z_scope.

(** * Binary and Lattice Combinators with Parametric O(1) Fast-Path Short-Circuit

    Every binary map combinator is parameterized by pure fast-equality
    callbacks [fast_eq : ptree V -> ptree V -> bool] (and [val_fast_eq] where
    applicable). All soundness theorems hold parametrically under:
      [Hfeq  : forall t1 t2, fast_eq t1 t2 = true -> forall k, pt_find k t1 = pt_find k t2]
      [Hvfeq : forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2].

    Extracted OCaml remains 100% pure (zero [==], zero [Obj.magic], zero [ref]),
    while an OCaml hash-consed adapter supplies physical equality [(==)] as
    [fast_eq] and weak-table node interning as [intern]. *)

(** * Generic Heterogeneous Merge ([pt_generic_merge_hc]) *)

Definition merge_spec {A B C : Type}
    (f_left : Z -> A -> option C)
    (f_right : Z -> B -> option C)
    (decide_both : Z -> A -> B -> option C)
    (k : Z) (oa : option A) (ob : option B) : option C :=
  match oa, ob with
  | None, None => None
  | Some a, None => f_left k a
  | None, Some b => f_right k b
  | Some a, Some b => decide_both k a b
  end.

Section GenericMerge.
  Context {A B C : Type}.
  Variable intern : ptree C -> ptree C.
  Variable fast_same : ptree A -> ptree B -> option (ptree C).
  Variable on_left : ptree A -> ptree C.
  Variable on_right : ptree B -> ptree C.
  Variable decide_both : Z -> A -> B -> option C.

  Fixpoint pt_generic_merge_hc (t1 : ptree A) : ptree B -> ptree C :=
    fix go2 (t2 : ptree B) : ptree C :=
      match fast_same t1 t2 with
      | Some res => res
      | None =>
          match t1, t2 with
          | Empty, _ => on_right t2
          | _, Empty => on_left t1
          | Leaf k1 v1, Leaf k2 v2 =>
              if Z.eqb k1 k2 then
                match decide_both k1 v1 v2 with
                | None => Empty
                | Some c => intern (Leaf k1 c)
                end
              else
                join_opt_hc intern (encode_key k1) (on_left t1)
                                   (encode_key k2) (on_right t2)
          | Leaf k1 v1, Branch p2 b2 l2 r2 =>
              let u1 := encode_key k1 in
              if match_prefix u1 p2 b2 then
                if Z.testbit u1 b2
                then mk_branch_hc intern p2 b2 (on_right l2) (go2 r2)
                else mk_branch_hc intern p2 b2 (go2 l2) (on_right r2)
              else
                join_opt_hc intern u1 (on_left t1) p2 (on_right t2)
          | Branch p1 b1 l1 r1, Leaf k2 v2 =>
              let u2 := encode_key k2 in
              if match_prefix u2 p1 b1 then
                if Z.testbit u2 b1
                then mk_branch_hc intern p1 b1 (on_left l1) (pt_generic_merge_hc r1 t2)
                else mk_branch_hc intern p1 b1 (pt_generic_merge_hc l1 t2) (on_left r1)
              else
                join_opt_hc intern p1 (on_left t1) u2 (on_right t2)
          | Branch p1 b1 l1 r1, Branch p2 b2 l2 r2 =>
              if Z.eqb b1 b2 && Z.eqb p1 p2 then
                mk_branch_hc intern p1 b1
                  (pt_generic_merge_hc l1 l2)
                  (pt_generic_merge_hc r1 r2)
              else if (b2 <? b1) && match_prefix p2 p1 b1 then
                if Z.testbit p2 b1
                then mk_branch_hc intern p1 b1 (on_left l1) (pt_generic_merge_hc r1 t2)
                else mk_branch_hc intern p1 b1 (pt_generic_merge_hc l1 t2) (on_left r1)
              else if (b1 <? b2) && match_prefix p1 p2 b2 then
                if Z.testbit p1 b2
                then mk_branch_hc intern p2 b2 (on_right l2) (go2 r2)
                else mk_branch_hc intern p2 b2 (go2 l2) (on_right r2)
              else
                join_opt_hc intern p1 (on_left t1) p2 (on_right t2)
          end
      end.

  (** Helper lemma for the disjoint join case of [pt_generic_merge_hc]. *)
  Lemma join_opt_disjoint_spec :
    forall (f_left : Z -> A -> option C) (f_right : Z -> B -> option C)
      (t1 : ptree A) (t2 : ptree B),
    (forall x, intern x = x) ->
    wf_ne t1 -> wf_ne t2 ->
    ne_prefix t1 <> ne_prefix t2 ->
    ne_bit t1 < branch_bit (ne_prefix t1) (ne_prefix t2) ->
    ne_bit t2 < branch_bit (ne_prefix t1) (ne_prefix t2) ->
    wf_ptree (on_left t1) ->
    wf_ptree (on_right t2) ->
    (forall k, pt_find k (on_left t1) =
               match pt_find k t1 with Some a => f_left k a | None => None end) ->
    (forall k, pt_find k (on_right t2) =
               match pt_find k t2 with Some b => f_right k b | None => None end) ->
    wf_ptree (join_opt_hc intern (ne_prefix t1) (on_left t1)
                                 (ne_prefix t2) (on_right t2)) /\
    (forall k, pt_find k (join_opt_hc intern (ne_prefix t1) (on_left t1)
                                             (ne_prefix t2) (on_right t2)) =
               merge_spec f_left f_right decide_both k (pt_find k t1) (pt_find k t2)).
  Proof.
    intros f_left f_right t1 t2 Hintern Hwf1 Hwf2 Hneq Hlt1 Hlt2 Hwfl' Hwfr' Hfl' Hfr'.
    set (p1 := ne_prefix t1) in *.
    set (p2 := ne_prefix t2) in *.
    set (b := branch_bit p1 p2) in *.
    set (p := mask_prefix p1 b) in *.
    pose proof (wf_ne_prefix_nonneg t1 Hwf1) as Hp1. fold p1 in Hp1.
    pose proof (wf_ne_prefix_nonneg t2 Hwf2) as Hp2. fold p2 in Hp2.
    pose proof (branch_bit_nonneg p1 p2) as Hb. fold b in Hb.
    pose proof (mask_prefix_nonneg p1 b Hp1 Hb) as Hp. fold p in Hp.
    pose proof (mask_prefix_idempotent p1 b Hb) as Hmp. fold p in Hmp.
    pose proof (branch_bit_diff p1 p2 Hp1 Hp2 Hneq) as Hdiff. fold b in Hdiff.
    assert (Hmp1 : match_prefix p1 p b = true) by (apply match_prefix_iff; reflexivity).
    assert (Hmp2 : match_prefix p2 p b = true).
    { apply match_prefix_iff. symmetry. apply mask_prefix_branch_bit_eq; assumption. }
    assert (Hdisj : forall k a b0, pt_find k t1 = Some a -> pt_find k t2 = Some b0 -> False).
    { intros k a b0 H1 H2.
      pose proof (wf_ne_find_match_prefix_above t1 p b Hwf1 Hb Hp Hmp Hlt1 Hmp1 k a H1) as [_ Eb1].
      pose proof (wf_ne_find_match_prefix_above t2 p b Hwf2 Hb Hp Hmp Hlt2 Hmp2 k b0 H2) as [_ Eb2].
      fold p1 in Eb1. fold p2 in Eb2. congruence. }
    unfold join_opt_hc.
    destruct (on_left t1) as [| kl vl | pl bl ll rl] eqn:El.
    - split; [exact Hwfr' |].
      intro k. rewrite Hfr'. unfold merge_spec.
      destruct (pt_find k t1) as [a|] eqn:H1; destruct (pt_find k t2) as [b0|] eqn:H2.
      + exfalso. eapply Hdisj; eauto.
      + specialize (Hfl' k). rewrite H1 in Hfl'. unfold pt_find in Hfl'. simpl in Hfl'. exact Hfl'.
      + reflexivity.
      + reflexivity.
    - destruct (on_right t2) as [| kr vr | pr br lr rr] eqn:Er.
      + split; [exact Hwfl' |].
        intro k. rewrite Hfl'. unfold merge_spec.
        destruct (pt_find k t1) as [a|] eqn:H1; destruct (pt_find k t2) as [b0|] eqn:H2.
        * exfalso. eapply Hdisj; eauto.
        * reflexivity.
        * specialize (Hfr' k). rewrite H2 in Hfr'. unfold pt_find in Hfr'. simpl in Hfr'. exact Hfr'.
        * reflexivity.
      + inversion Hwfl' as [| ? Hnel]; subst.
        inversion Hwfr' as [| ? Hner]; subst.
        assert (Hsub1 : ne_bit (Leaf kl vl) < b /\
                        match_prefix (ne_prefix (Leaf kl vl)) p b = true /\
                        Z.testbit (ne_prefix (Leaf kl vl)) b = Z.testbit p1 b).
        { apply wf_ne_subset_prefix; try assumption.
          intros k v Hf. rewrite Hfl' in Hf.
          destruct (pt_find k t1) as [a|] eqn:Ha; [| discriminate].
          eapply wf_ne_find_match_prefix_above; eauto. }
        assert (Hsub2 : ne_bit (Leaf kr vr) < b /\
                        match_prefix (ne_prefix (Leaf kr vr)) p b = true /\
                        Z.testbit (ne_prefix (Leaf kr vr)) b = Z.testbit p2 b).
        { apply wf_ne_subset_prefix; try assumption.
          intros k v Hf. rewrite Hfr' in Hf.
          destruct (pt_find k t2) as [b0|] eqn:Hb0; [| discriminate].
          eapply wf_ne_find_match_prefix_above; eauto. }
        destruct Hsub1 as [Hs11 [Hs12 Hs13]].
        destruct Hsub2 as [Hs21 [Hs22 Hs23]].
        assert (Hwf_j : wf_ne (join_ne_hc intern p1 (Leaf kl vl) p2 (Leaf kr vr))).
        { apply wf_join_ne_hc; assumption. }
        split; [apply wf_some; exact Hwf_j |].
        intro k. rewrite (pt_find_join_ne_hc intern p1 _ p2 _ k Hintern Hwf_j).
        rewrite Hfl', Hfr'. unfold merge_spec.
        destruct (pt_find k t1) as [a|] eqn:H1; destruct (pt_find k t2) as [b0|] eqn:H2.
        * exfalso. eapply Hdisj; eauto.
        * destruct (f_left k a); reflexivity.
        * reflexivity.
        * reflexivity.
      + inversion Hwfl' as [| ? Hnel]; subst.
        inversion Hwfr' as [| ? Hner]; subst.
        assert (Hsub1 : ne_bit (Leaf kl vl) < b /\
                        match_prefix (ne_prefix (Leaf kl vl)) p b = true /\
                        Z.testbit (ne_prefix (Leaf kl vl)) b = Z.testbit p1 b).
        { apply wf_ne_subset_prefix; try assumption.
          intros k v Hf. rewrite Hfl' in Hf.
          destruct (pt_find k t1) as [a|] eqn:Ha; [| discriminate].
          eapply wf_ne_find_match_prefix_above; eauto. }
        assert (Hsub2 : ne_bit (Branch pr br lr rr) < b /\
                        match_prefix (ne_prefix (Branch pr br lr rr)) p b = true /\
                        Z.testbit (ne_prefix (Branch pr br lr rr)) b = Z.testbit p2 b).
        { apply wf_ne_subset_prefix; try assumption.
          intros k v Hf. rewrite Hfr' in Hf.
          destruct (pt_find k t2) as [b0|] eqn:Hb0; [| discriminate].
          eapply wf_ne_find_match_prefix_above; eauto. }
        destruct Hsub1 as [Hs11 [Hs12 Hs13]].
        destruct Hsub2 as [Hs21 [Hs22 Hs23]].
        assert (Hwf_j : wf_ne (join_ne_hc intern p1 (Leaf kl vl) p2 (Branch pr br lr rr))).
        { apply wf_join_ne_hc; assumption. }
        split; [apply wf_some; exact Hwf_j |].
        intro k. rewrite (pt_find_join_ne_hc intern p1 _ p2 _ k Hintern Hwf_j).
        rewrite Hfl', Hfr'. unfold merge_spec.
        destruct (pt_find k t1) as [a|] eqn:H1; destruct (pt_find k t2) as [b0|] eqn:H2.
        * exfalso. eapply Hdisj; eauto.
        * destruct (f_left k a); reflexivity.
        * reflexivity.
        * reflexivity.
    - destruct (on_right t2) as [| kr vr | pr br lr rr] eqn:Er.
      + split; [exact Hwfl' |].
        intro k. rewrite Hfl'. unfold merge_spec.
        destruct (pt_find k t1) as [a|] eqn:H1; destruct (pt_find k t2) as [b0|] eqn:H2.
        * exfalso. eapply Hdisj; eauto.
        * reflexivity.
        * specialize (Hfr' k). rewrite H2 in Hfr'. unfold pt_find in Hfr'. simpl in Hfr'. exact Hfr'.
        * reflexivity.
      + inversion Hwfl' as [| ? Hnel]; subst.
        inversion Hwfr' as [| ? Hner]; subst.
        assert (Hsub1 : ne_bit (Branch pl bl ll rl) < b /\
                        match_prefix (ne_prefix (Branch pl bl ll rl)) p b = true /\
                        Z.testbit (ne_prefix (Branch pl bl ll rl)) b = Z.testbit p1 b).
        { apply wf_ne_subset_prefix; try assumption.
          intros k v Hf. rewrite Hfl' in Hf.
          destruct (pt_find k t1) as [a|] eqn:Ha; [| discriminate].
          eapply wf_ne_find_match_prefix_above; eauto. }
        assert (Hsub2 : ne_bit (Leaf kr vr) < b /\
                        match_prefix (ne_prefix (Leaf kr vr)) p b = true /\
                        Z.testbit (ne_prefix (Leaf kr vr)) b = Z.testbit p2 b).
        { apply wf_ne_subset_prefix; try assumption.
          intros k v Hf. rewrite Hfr' in Hf.
          destruct (pt_find k t2) as [b0|] eqn:Hb0; [| discriminate].
          eapply wf_ne_find_match_prefix_above; eauto. }
        destruct Hsub1 as [Hs11 [Hs12 Hs13]].
        destruct Hsub2 as [Hs21 [Hs22 Hs23]].
        assert (Hwf_j : wf_ne (join_ne_hc intern p1 (Branch pl bl ll rl) p2 (Leaf kr vr))).
        { apply wf_join_ne_hc; assumption. }
        split; [apply wf_some; exact Hwf_j |].
        intro k. rewrite (pt_find_join_ne_hc intern p1 _ p2 _ k Hintern Hwf_j).
        rewrite Hfl', Hfr'. unfold merge_spec.
        destruct (pt_find k t1) as [a|] eqn:H1; destruct (pt_find k t2) as [b0|] eqn:H2.
        * exfalso. eapply Hdisj; eauto.
        * destruct (f_left k a); reflexivity.
        * reflexivity.
        * reflexivity.
      + inversion Hwfl' as [| ? Hnel]; subst.
        inversion Hwfr' as [| ? Hner]; subst.
        assert (Hsub1 : ne_bit (Branch pl bl ll rl) < b /\
                        match_prefix (ne_prefix (Branch pl bl ll rl)) p b = true /\
                        Z.testbit (ne_prefix (Branch pl bl ll rl)) b = Z.testbit p1 b).
        { apply wf_ne_subset_prefix; try assumption.
          intros k v Hf. rewrite Hfl' in Hf.
          destruct (pt_find k t1) as [a|] eqn:Ha; [| discriminate].
          eapply wf_ne_find_match_prefix_above; eauto. }
        assert (Hsub2 : ne_bit (Branch pr br lr rr) < b /\
                        match_prefix (ne_prefix (Branch pr br lr rr)) p b = true /\
                        Z.testbit (ne_prefix (Branch pr br lr rr)) b = Z.testbit p2 b).
        { apply wf_ne_subset_prefix; try assumption.
          intros k v Hf. rewrite Hfr' in Hf.
          destruct (pt_find k t2) as [b0|] eqn:Hb0; [| discriminate].
          eapply wf_ne_find_match_prefix_above; eauto. }
        destruct Hsub1 as [Hs11 [Hs12 Hs13]].
        destruct Hsub2 as [Hs21 [Hs22 Hs23]].
        assert (Hwf_j : wf_ne (join_ne_hc intern p1 (Branch pl bl ll rl) p2 (Branch pr br lr rr))).
        { apply wf_join_ne_hc; assumption. }
        split; [apply wf_some; exact Hwf_j |].
        intro k. rewrite (pt_find_join_ne_hc intern p1 _ p2 _ k Hintern Hwf_j).
        rewrite Hfl', Hfr'. unfold merge_spec.
        destruct (pt_find k t1) as [a|] eqn:H1; destruct (pt_find k t2) as [b0|] eqn:H2.
        * exfalso. eapply Hdisj; eauto.
        * destruct (f_left k a); reflexivity.
        * reflexivity.
        * reflexivity.
  Qed.

  (** Helper lemma for the [mk_branch_hc] cases of [pt_generic_merge_hc]. *)
  Lemma mk_branch_merge_spec :
    forall (f_left : Z -> A -> option C) (f_right : Z -> B -> option C)
      p b (ml mr : ptree C) (t1 : ptree A) (t2 : ptree B),
    (forall x, intern x = x) ->
    0 <= b -> 0 <= p -> mask_prefix p b = p ->
    wf_ptree ml -> wf_ptree mr ->
    (forall k c, pt_find k ml = Some c ->
       match_prefix (encode_key k) p b = true /\ Z.testbit (encode_key k) b = false) ->
    (forall k c, pt_find k mr = Some c ->
       match_prefix (encode_key k) p b = true /\ Z.testbit (encode_key k) b = true) ->
    (forall k, Z.testbit (encode_key k) b = false ->
       pt_find k ml = merge_spec f_left f_right decide_both k (pt_find k t1) (pt_find k t2)) ->
    (forall k, Z.testbit (encode_key k) b = true ->
       pt_find k mr = merge_spec f_left f_right decide_both k (pt_find k t1) (pt_find k t2)) ->
    wf_ptree (mk_branch_hc intern p b ml mr) /\
    (forall k, pt_find k (mk_branch_hc intern p b ml mr) =
               merge_spec f_left f_right decide_both k (pt_find k t1) (pt_find k t2)).
  Proof.
    intros f_left f_right p b ml mr t1 t2 Hintern Hb Hp Hmp Hwfl Hwfr Hkl Hkr Hfl Hfr.
    split.
    - apply wf_mk_branch_hc; assumption.
    - intro k.
      rewrite pt_find_mk_branch_hc; try assumption.
      + destruct (Z.testbit (encode_key k) b) eqn:Ek; [apply Hfr | apply Hfl]; exact Ek.
      + intros k0 c0 H0. apply (proj2 (Hkl k0 c0 H0)).
      + intros k0 c0 H0. apply (proj2 (Hkr k0 c0 H0)).
  Qed.

  Theorem pt_generic_merge_hc_spec :
    forall (f_left : Z -> A -> option C) (f_right : Z -> B -> option C),
    (forall x, intern x = x) ->
    (forall t, wf_ptree t ->
       wf_ptree (on_left t) /\
       forall k, pt_find k (on_left t) =
                 match pt_find k t with Some a => f_left k a | None => None end) ->
    (forall t, wf_ptree t ->
       wf_ptree (on_right t) /\
       forall k, pt_find k (on_right t) =
                 match pt_find k t with Some b => f_right k b | None => None end) ->
    (forall t1 t2 res, wf_ptree t1 -> wf_ptree t2 ->
       fast_same t1 t2 = Some res ->
       wf_ptree res /\
       forall k, pt_find k res =
                 merge_spec f_left f_right decide_both k (pt_find k t1) (pt_find k t2)) ->
    forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
      wf_ptree (pt_generic_merge_hc t1 t2) /\
      forall k, pt_find k (pt_generic_merge_hc t1 t2) =
                merge_spec f_left f_right decide_both k (pt_find k t1) (pt_find k t2).
  Proof.
    intros f_left f_right Hintern Hleft Hright Hfast t1.
    induction t1 as [| k1 v1 | p1 b1 l1 IHl1 r1 IHr1]; intros t2 Hwf1 Hwf2.
    - (* t1 = Empty *)
      assert (Hunf : pt_generic_merge_hc Empty t2 =
                     match fast_same Empty t2 with Some res => res | None => on_right t2 end)
        by (destruct t2; reflexivity).
      rewrite Hunf.
      destruct (fast_same Empty t2) as [res|] eqn:Hfs.
      + apply Hfast; assumption.
      + destruct (Hright t2 Hwf2) as [Hwfr Hfr]. split; [exact Hwfr |].
        intro k. rewrite Hfr. unfold merge_spec, pt_find. simpl.
        destruct (pt_find_aux k (encode_key k) t2); reflexivity.
    - (* t1 = Leaf k1 v1 *)
      induction t2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
      + simpl. destruct (fast_same (Leaf k1 v1) Empty) as [res|] eqn:Hfs.
        * apply Hfast; assumption.
        * destruct (Hleft (Leaf k1 v1) Hwf1) as [Hwfl Hfl]. split; [exact Hwfl |].
          intro k. rewrite Hfl. unfold merge_spec, pt_find. simpl.
          destruct (Z.eqb k k1); reflexivity.
      + simpl. destruct (fast_same (Leaf k1 v1) (Leaf k2 v2)) as [res|] eqn:Hfs.
        * apply Hfast; assumption.
        * destruct (Z.eqb k1 k2) eqn:Hk.
          -- apply Z.eqb_eq in Hk. subst k2.
             destruct (decide_both k1 v1 v2) as [c|] eqn:Hdb.
             ++ rewrite Hintern. split; [apply wf_some; constructor |].
                intro k. unfold merge_spec, pt_find. simpl.
                destruct (Z.eqb k k1) eqn:Ek.
                ** apply Z.eqb_eq in Ek. subst k. symmetry; exact Hdb.
                ** reflexivity.
             ++ split; [constructor |].
                intro k. unfold merge_spec, pt_find. simpl.
                destruct (Z.eqb k k1) eqn:Ek.
                ** apply Z.eqb_eq in Ek. subst k. symmetry; exact Hdb.
                ** reflexivity.
          -- apply Z.eqb_neq in Hk.
             destruct (Hleft (Leaf k1 v1) Hwf1) as [Hwfl Hfl].
             destruct (Hright (Leaf k2 v2) Hwf2) as [Hwfr Hfr].
             apply (join_opt_disjoint_spec f_left f_right (Leaf k1 v1) (Leaf k2 v2));
               try assumption; try constructor; simpl.
             ++ intro Heq. apply Hk, encode_key_inj, Heq.
             ++ pose proof (branch_bit_nonneg (encode_key k1) (encode_key k2)); lia.
             ++ pose proof (branch_bit_nonneg (encode_key k1) (encode_key k2)); lia.
      + inversion Hwf2 as [| ? Hne2]; subst.
        inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
        simpl. destruct (fast_same (Leaf k1 v1) (Branch p2 b2 l2 r2)) as [res|] eqn:Hfs.
        * apply Hfast; assumption.
        * destruct (match_prefix (encode_key k1) p2 b2) eqn:Hmp.
          -- destruct (Z.testbit (encode_key k1) b2) eqn:Hbit1.
             ++ destruct (IHr2 (wf_some r2 Hwfr2)) as [Hwfr_m Hfr_m].
                destruct (Hright l2 (wf_some l2 Hwfl2)) as [Hwfl_r Hfl_r].
                apply mk_branch_merge_spec; try assumption.
                ** intros k c Hc. rewrite Hfl_r in Hc.
                   destruct (pt_find k l2) as [v2|] eqn:Hv2; [| discriminate].
                   eapply wf_ne_find_l; eauto.
                ** intros k c Hc. rewrite Hfr_m in Hc.
                   unfold merge_spec in Hc.
                   destruct (pt_find k (Leaf k1 v1)) as [a|] eqn:Ha;
                   destruct (pt_find k r2) as [v2|] eqn:Hv2.
                   --- eapply wf_ne_find_r; eauto.
                   --- unfold pt_find in Ha. simpl in Ha.
                       destruct (Z.eqb k k1) eqn:Ek; [| discriminate].
                       apply Z.eqb_eq in Ek. subst k. split; assumption.
                   --- eapply wf_ne_find_r; eauto.
                   --- discriminate.
                ** intros k Ek. rewrite Hfl_r. unfold merge_spec.
                   assert (Ha : pt_find k (Leaf k1 v1) = None).
                   { unfold pt_find. simpl.
                     destruct (Z.eqb k k1) eqn:E; [apply Z.eqb_eq in E; subst; congruence | reflexivity]. }
                   rewrite Ha. unfold pt_find. simpl. rewrite Ek.
                   destruct (pt_find_aux k (encode_key k) l2); reflexivity.
                ** intros k Ek. rewrite Hfr_m. unfold pt_find. simpl. rewrite Ek. reflexivity.
             ++ destruct (IHl2 (wf_some l2 Hwfl2)) as [Hwfl_m Hfl_m].
                destruct (Hright r2 (wf_some r2 Hwfr2)) as [Hwfr_r Hfr_r].
                apply mk_branch_merge_spec; try assumption.
                ** intros k c Hc. rewrite Hfl_m in Hc.
                   unfold merge_spec in Hc.
                   destruct (pt_find k (Leaf k1 v1)) as [a|] eqn:Ha;
                   destruct (pt_find k l2) as [v2|] eqn:Hv2.
                   --- eapply wf_ne_find_l; eauto.
                   --- unfold pt_find in Ha. simpl in Ha.
                       destruct (Z.eqb k k1) eqn:Ek; [| discriminate].
                       apply Z.eqb_eq in Ek. subst k. split; assumption.
                   --- eapply wf_ne_find_l; eauto.
                   --- discriminate.
                ** intros k c Hc. rewrite Hfr_r in Hc.
                   destruct (pt_find k r2) as [v2|] eqn:Hv2; [| discriminate].
                   eapply wf_ne_find_r; eauto.
                ** intros k Ek. rewrite Hfl_m. unfold pt_find. simpl. rewrite Ek. reflexivity.
                ** intros k Ek. rewrite Hfr_r. unfold merge_spec.
                   assert (Ha : pt_find k (Leaf k1 v1) = None).
                   { unfold pt_find. simpl.
                     destruct (Z.eqb k k1) eqn:E; [apply Z.eqb_eq in E; subst; congruence | reflexivity]. }
                   rewrite Ha. unfold pt_find. simpl. rewrite Ek.
                   destruct (pt_find_aux k (encode_key k) r2); reflexivity.
          -- destruct (Hleft (Leaf k1 v1) Hwf1) as [Hwfl Hfl].
             destruct (Hright (Branch p2 b2 l2 r2) Hwf2) as [Hwfr Hfr].
             assert (Hneq : encode_key k1 <> p2).
             { intro Heq. rewrite <- Heq in Hmp, Hmp2.
               unfold match_prefix in Hmp. rewrite Hmp2, Z.eqb_refl in Hmp. discriminate. }
             assert (Hlt_b : b2 < branch_bit (encode_key k1) p2).
             { apply branch_bit_gt_of_prefix_mismatch; try assumption.
               - apply encode_key_nonneg.
               - rewrite Hmp2. unfold match_prefix in Hmp. apply Z.eqb_neq. exact Hmp. }
             apply (join_opt_disjoint_spec f_left f_right (Leaf k1 v1) (Branch p2 b2 l2 r2));
               try assumption; try constructor; simpl; try lia.
    - (* t1 = Branch p1 b1 l1 r1 *)
      inversion Hwf1 as [| ? Hne1]; subst.
      inversion Hne1 as [| ? ? ? ? Hb1 Hp1 Hmp1 Hwfl1 Hwfr1 Hbl1 Hbr1 Hpl1 Hpr1 Htl1 Htr1]; subst.
      induction t2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
      + simpl. destruct (fast_same (Branch p1 b1 l1 r1) Empty) as [res|] eqn:Hfs.
        * apply Hfast; assumption.
        * destruct (Hleft (Branch p1 b1 l1 r1) Hwf1) as [Hwfl Hfl]. split; [exact Hwfl |].
          intro k. rewrite Hfl. unfold merge_spec, pt_find. simpl.
          destruct (if Z.testbit (encode_key k) b1 then pt_find_aux k (encode_key k) r1
                    else pt_find_aux k (encode_key k) l1); reflexivity.
      + simpl. destruct (fast_same (Branch p1 b1 l1 r1) (Leaf k2 v2)) as [res|] eqn:Hfs.
        * apply Hfast; assumption.
        * destruct (match_prefix (encode_key k2) p1 b1) eqn:Hmp.
          -- destruct (Z.testbit (encode_key k2) b1) eqn:Hbit2.
             ++ destruct (IHr1 (Leaf k2 v2) (wf_some r1 Hwfr1) Hwf2) as [Hwfr_m Hfr_m].
                destruct (Hleft l1 (wf_some l1 Hwfl1)) as [Hwfl_l Hfl_l].
                apply mk_branch_merge_spec; try assumption.
                ** intros k c Hc. rewrite Hfl_l in Hc.
                   destruct (pt_find k l1) as [v1|] eqn:Hv1; [| discriminate].
                   eapply wf_ne_find_l; eauto.
                ** intros k c Hc. rewrite Hfr_m in Hc.
                   unfold merge_spec in Hc.
                   destruct (pt_find k r1) as [v1|] eqn:Hv1;
                   destruct (pt_find k (Leaf k2 v2)) as [b0|] eqn:Hb0.
                   --- eapply wf_ne_find_r; eauto.
                   --- eapply wf_ne_find_r; eauto.
                   --- unfold pt_find in Hb0. simpl in Hb0.
                       destruct (Z.eqb k k2) eqn:Ek; [| discriminate].
                       apply Z.eqb_eq in Ek. subst k. split; assumption.
                   --- discriminate.
                ** intros k Ek. rewrite Hfl_l. unfold merge_spec.
                   assert (Hb0 : pt_find k (Leaf k2 v2) = None).
                   { unfold pt_find. simpl.
                     destruct (Z.eqb k k2) eqn:E; [apply Z.eqb_eq in E; subst; congruence | reflexivity]. }
                   rewrite Hb0. unfold pt_find. simpl. rewrite Ek.
                   destruct (pt_find_aux k (encode_key k) l1); reflexivity.
                ** intros k Ek. rewrite Hfr_m. unfold pt_find. simpl. rewrite Ek. reflexivity.
             ++ destruct (IHl1 (Leaf k2 v2) (wf_some l1 Hwfl1) Hwf2) as [Hwfl_m Hfl_m].
                destruct (Hleft r1 (wf_some r1 Hwfr1)) as [Hwfr_l Hfr_l].
                apply mk_branch_merge_spec; try assumption.
                ** intros k c Hc. rewrite Hfl_m in Hc.
                   unfold merge_spec in Hc.
                   destruct (pt_find k l1) as [v1|] eqn:Hv1;
                   destruct (pt_find k (Leaf k2 v2)) as [b0|] eqn:Hb0.
                   --- eapply wf_ne_find_l; eauto.
                   --- eapply wf_ne_find_l; eauto.
                   --- unfold pt_find in Hb0. simpl in Hb0.
                       destruct (Z.eqb k k2) eqn:Ek; [| discriminate].
                       apply Z.eqb_eq in Ek. subst k. split; assumption.
                   --- discriminate.
                ** intros k c Hc. rewrite Hfr_l in Hc.
                   destruct (pt_find k r1) as [v1|] eqn:Hv1; [| discriminate].
                   eapply wf_ne_find_r; eauto.
                ** intros k Ek. rewrite Hfl_m. unfold pt_find. simpl. rewrite Ek. reflexivity.
                ** intros k Ek. rewrite Hfr_l. unfold merge_spec.
                   assert (Hb0 : pt_find k (Leaf k2 v2) = None).
                   { unfold pt_find. simpl.
                     destruct (Z.eqb k k2) eqn:E; [apply Z.eqb_eq in E; subst; congruence | reflexivity]. }
                   rewrite Hb0. unfold pt_find. simpl. rewrite Ek.
                   destruct (pt_find_aux k (encode_key k) r1); reflexivity.
          -- destruct (Hleft (Branch p1 b1 l1 r1) Hwf1) as [Hwfl Hfl].
             destruct (Hright (Leaf k2 v2) Hwf2) as [Hwfr Hfr].
             assert (Hneq : p1 <> encode_key k2).
             { intro Heq. rewrite Heq in Hmp, Hmp1.
               unfold match_prefix in Hmp. rewrite Hmp1, Z.eqb_refl in Hmp. discriminate. }
             assert (Hlt_b : b1 < branch_bit p1 (encode_key k2)).
             { apply branch_bit_gt_of_prefix_mismatch; try assumption.
               - apply encode_key_nonneg.
               - rewrite Hmp1. unfold match_prefix in Hmp.
                 intro Heq. apply Z.eqb_neq in Hmp. apply Hmp. symmetry. exact Heq. }
             apply (join_opt_disjoint_spec f_left f_right (Branch p1 b1 l1 r1) (Leaf k2 v2));
               try assumption; try constructor; simpl; try lia.
      + inversion Hwf2 as [| ? Hne2]; subst.
        inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
        simpl. destruct (fast_same (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)) as [res|] eqn:Hfs.
        * apply Hfast; assumption.
        * destruct (Z.eqb b1 b2 && Z.eqb p1 p2) eqn:Hsame.
          -- apply andb_true_iff in Hsame. destruct Hsame as [Hb_eq Hp_eq].
             apply Z.eqb_eq in Hb_eq. apply Z.eqb_eq in Hp_eq. subst b2 p2.
             destruct (IHl1 l2 (wf_some l1 Hwfl1) (wf_some l2 Hwfl2)) as [Hwfl_m Hfl_m].
             destruct (IHr1 r2 (wf_some r1 Hwfr1) (wf_some r2 Hwfr2)) as [Hwfr_m Hfr_m].
             apply mk_branch_merge_spec; try assumption.
             ++ intros k c Hc. rewrite Hfl_m in Hc. unfold merge_spec in Hc.
                destruct (pt_find k l1) as [v1|] eqn:Hv1;
                destruct (pt_find k l2) as [v2|] eqn:Hv2;
                  try (eapply wf_ne_find_l; [exact Hne1 | exact Hv1]);
                  try (eapply wf_ne_find_l; [exact Hne2 | exact Hv2]);
                  discriminate.
             ++ intros k c Hc. rewrite Hfr_m in Hc. unfold merge_spec in Hc.
                destruct (pt_find k r1) as [v1|] eqn:Hv1;
                destruct (pt_find k r2) as [v2|] eqn:Hv2;
                  try (eapply wf_ne_find_r; [exact Hne1 | exact Hv1]);
                  try (eapply wf_ne_find_r; [exact Hne2 | exact Hv2]);
                  discriminate.
             ++ intros k Ek. rewrite Hfl_m. unfold pt_find. simpl. rewrite Ek. reflexivity.
             ++ intros k Ek. rewrite Hfr_m. unfold pt_find. simpl. rewrite Ek. reflexivity.
          -- destruct ((b2 <? b1) && match_prefix p2 p1 b1) eqn:H1gt2.
             ++ apply andb_true_iff in H1gt2. destruct H1gt2 as [Hlt Hmp21].
                apply Z.ltb_lt in Hlt.
                destruct (Z.testbit p2 b1) eqn:Hbit2.
                ** destruct (IHr1 (Branch p2 b2 l2 r2) (wf_some r1 Hwfr1) Hwf2) as [Hwfr_m Hfr_m].
                   destruct (Hleft l1 (wf_some l1 Hwfl1)) as [Hwfl_l Hfl_l].
                   apply mk_branch_merge_spec; try assumption.
                   --- intros k c Hc. rewrite Hfl_l in Hc.
                       destruct (pt_find k l1) as [v1|] eqn:Hv1; [| discriminate].
                       eapply wf_ne_find_l; eauto.
                   --- intros k c Hc. rewrite Hfr_m in Hc. unfold merge_spec in Hc.
                       destruct (pt_find k r1) as [v1|] eqn:Hv1;
                       destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2;
                         try (eapply wf_ne_find_r; [exact Hne1 | exact Hv1]); [| discriminate].
                       pose proof (wf_ne_find_match_prefix_above (Branch p2 b2 l2 r2) p1 b1
                                     Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [Mp Bit].
                       simpl in Bit. rewrite Hbit2 in Bit. split; assumption.
                   --- intros k Ek. rewrite Hfl_l. unfold merge_spec.
                       assert (Hnone2 : pt_find k (Branch p2 b2 l2 r2) = None).
                       { destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2; [| reflexivity].
                         pose proof (wf_ne_find_match_prefix_above (Branch p2 b2 l2 r2) p1 b1
                                       Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [_ Bit].
                         simpl in Bit. congruence. }
                       rewrite Hnone2. unfold pt_find. simpl. rewrite Ek.
                       destruct (pt_find_aux k (encode_key k) l1); reflexivity.
                   --- intros k Ek. rewrite Hfr_m. unfold pt_find. simpl. rewrite Ek. reflexivity.
                ** destruct (IHl1 (Branch p2 b2 l2 r2) (wf_some l1 Hwfl1) Hwf2) as [Hwfl_m Hfl_m].
                   destruct (Hleft r1 (wf_some r1 Hwfr1)) as [Hwfr_l Hfr_l].
                   apply mk_branch_merge_spec; try assumption.
                   --- intros k c Hc. rewrite Hfl_m in Hc. unfold merge_spec in Hc.
                       destruct (pt_find k l1) as [v1|] eqn:Hv1;
                       destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2;
                         try (eapply wf_ne_find_l; [exact Hne1 | exact Hv1]); [| discriminate].
                       pose proof (wf_ne_find_match_prefix_above (Branch p2 b2 l2 r2) p1 b1
                                     Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [Mp Bit].
                       simpl in Bit. rewrite Hbit2 in Bit. split; assumption.
                   --- intros k c Hc. rewrite Hfr_l in Hc.
                       destruct (pt_find k r1) as [v1|] eqn:Hv1; [| discriminate].
                       eapply wf_ne_find_r; eauto.
                   --- intros k Ek. rewrite Hfl_m. unfold pt_find. simpl. rewrite Ek. reflexivity.
                   --- intros k Ek. rewrite Hfr_l. unfold merge_spec.
                       assert (Hnone2 : pt_find k (Branch p2 b2 l2 r2) = None).
                       { destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2; [| reflexivity].
                         pose proof (wf_ne_find_match_prefix_above (Branch p2 b2 l2 r2) p1 b1
                                       Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [_ Bit].
                         simpl in Bit. congruence. }
                       rewrite Hnone2. unfold pt_find. simpl. rewrite Ek.
                       destruct (pt_find_aux k (encode_key k) r1); reflexivity.
             ++ destruct ((b1 <? b2) && match_prefix p1 p2 b2) eqn:H2gt1.
                ** apply andb_true_iff in H2gt1. destruct H2gt1 as [Hlt Hmp12].
                   apply Z.ltb_lt in Hlt.
                   destruct (Z.testbit p1 b2) eqn:Hbit1.
                   --- destruct (IHr2 (wf_some r2 Hwfr2)) as [Hwfr_m Hfr_m].
                       destruct (Hright l2 (wf_some l2 Hwfl2)) as [Hwfl_r Hfl_r].
                       apply mk_branch_merge_spec; try assumption.
                       +++ intros k c Hc. rewrite Hfl_r in Hc.
                           destruct (pt_find k l2) as [v2|] eqn:Hv2; [| discriminate].
                           eapply wf_ne_find_l; eauto.
                       +++ intros k c Hc. rewrite Hfr_m in Hc. unfold merge_spec in Hc.
                           destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1;
                           destruct (pt_find k r2) as [v2|] eqn:Hv2;
                             try (eapply wf_ne_find_r; [exact Hne2 | exact Hv2]); [| discriminate].
                           pose proof (wf_ne_find_match_prefix_above (Branch p1 b1 l1 r1) p2 b2
                                         Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [Mp Bit].
                           simpl in Bit. rewrite Hbit1 in Bit. split; assumption.
                       +++ intros k Ek. rewrite Hfl_r. unfold merge_spec.
                           assert (Hnone1 : pt_find k (Branch p1 b1 l1 r1) = None).
                           { destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                             pose proof (wf_ne_find_match_prefix_above (Branch p1 b1 l1 r1) p2 b2
                                           Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [_ Bit].
                             simpl in Bit. congruence. }
                           rewrite Hnone1. unfold pt_find. simpl. rewrite Ek.
                           destruct (pt_find_aux k (encode_key k) l2); reflexivity.
                       +++ intros k Ek. rewrite Hfr_m. unfold pt_find. simpl. rewrite Ek. reflexivity.
                   --- destruct (IHl2 (wf_some l2 Hwfl2)) as [Hwfl_m Hfl_m].
                       destruct (Hright r2 (wf_some r2 Hwfr2)) as [Hwfr_r Hfr_r].
                       apply mk_branch_merge_spec; try assumption.
                       +++ intros k c Hc. rewrite Hfl_m in Hc. unfold merge_spec in Hc.
                           destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1;
                           destruct (pt_find k l2) as [v2|] eqn:Hv2;
                             try (eapply wf_ne_find_l; [exact Hne2 | exact Hv2]); [| discriminate].
                           pose proof (wf_ne_find_match_prefix_above (Branch p1 b1 l1 r1) p2 b2
                                         Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [Mp Bit].
                           simpl in Bit. rewrite Hbit1 in Bit. split; assumption.
                       +++ intros k c Hc. rewrite Hfr_r in Hc.
                           destruct (pt_find k r2) as [v2|] eqn:Hv2; [| discriminate].
                           eapply wf_ne_find_r; eauto.
                       +++ intros k Ek. rewrite Hfl_m. unfold pt_find. simpl. rewrite Ek. reflexivity.
                       +++ intros k Ek. rewrite Hfr_r. unfold merge_spec.
                           assert (Hnone1 : pt_find k (Branch p1 b1 l1 r1) = None).
                           { destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                             pose proof (wf_ne_find_match_prefix_above (Branch p1 b1 l1 r1) p2 b2
                                           Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [_ Bit].
                             simpl in Bit. congruence. }
                           rewrite Hnone1. unfold pt_find. simpl. rewrite Ek.
                           destruct (pt_find_aux k (encode_key k) r2); reflexivity.
                ** (* Disjoint branches *)
                   destruct (Hleft (Branch p1 b1 l1 r1) Hwf1) as [Hwfl Hfl].
                   destruct (Hright (Branch p2 b2 l2 r2) Hwf2) as [Hwfr Hfr].
                   assert (Hdisj_bb : p1 <> p2 /\ b1 < branch_bit p1 p2 /\ b2 < branch_bit p1 p2).
                   { destruct (Z.lt_trichotomy b1 b2) as [Hlt | [Heq | Hgt]].
                     - assert (Hltb : (b1 <? b2) = true) by (apply Z.ltb_lt; exact Hlt).
                       rewrite Hltb in H2gt1. simpl in H2gt1.
                       assert (Hmne : mask_prefix p1 b2 <> mask_prefix p2 b2).
                       { rewrite Hmp2. unfold match_prefix in H2gt1. apply Z.eqb_neq. exact H2gt1. }
                       assert (Hbb : b2 < branch_bit p1 p2).
                       { apply branch_bit_gt_of_prefix_mismatch; assumption. }
                       repeat split; [congruence | lia | exact Hbb].
                     - subst b2. rewrite Z.eqb_refl in Hsame. simpl in Hsame.
                       apply Z.eqb_neq in Hsame.
                       assert (Hmne : mask_prefix p1 b1 <> mask_prefix p2 b1) by (rewrite Hmp1, Hmp2; exact Hsame).
                       assert (Hbb : b1 < branch_bit p1 p2).
                       { apply branch_bit_gt_of_prefix_mismatch; assumption. }
                       repeat split; assumption.
                     - assert (Hltb : (b2 <? b1) = true) by (apply Z.ltb_lt; exact Hgt).
                       rewrite Hltb in H1gt2. simpl in H1gt2.
                       assert (Hmne : mask_prefix p1 b1 <> mask_prefix p2 b1).
                       { rewrite Hmp1. unfold match_prefix in H1gt2.
                         intro Heq. apply Z.eqb_neq in H1gt2. apply H1gt2. symmetry. exact Heq. }
                       assert (Hbb : b1 < branch_bit p1 p2).
                       { apply branch_bit_gt_of_prefix_mismatch; assumption. }
                       repeat split; [congruence | exact Hbb | lia]. }
                   destruct Hdisj_bb as [Hpneq [Hlt1 Hlt2]].
                   apply (join_opt_disjoint_spec f_left f_right
                            (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2));
                     try assumption; simpl; assumption.
  Qed.
End GenericMerge.

Definition pt_generic_merge {A B C : Type}
    (fast_same : ptree A -> ptree B -> option (ptree C))
    (on_left : ptree A -> ptree C)
    (on_right : ptree B -> ptree C)
    (decide_both : Z -> A -> B -> option C)
    (t1 : ptree A) (t2 : ptree B) : ptree C :=
  pt_generic_merge_hc (fun x => x) fast_same on_left on_right decide_both t1 t2.

(** * Specialized Map Combinators *)

Inductive homo_empty_action (V : Type) : Type :=
| HEA_Neutral : homo_empty_action V
| HEA_Absorbing : homo_empty_action V
| HEA_Traversing : (Z -> V -> option V) -> homo_empty_action V.

Arguments HEA_Neutral {V}.
Arguments HEA_Absorbing {V}.
Arguments HEA_Traversing {V} _.

Definition apply_hea_hc {V : Type} (intern : ptree V -> ptree V)
    (ea : homo_empty_action V) (t : ptree V) : ptree V :=
  match ea with
  | HEA_Neutral => t
  | HEA_Absorbing => Empty
  | HEA_Traversing f => pt_filter_map_hc intern f t
  end.

Definition hea_spec {V : Type} (ea : homo_empty_action V) (k : Z) (v : V) : option V :=
  match ea with
  | HEA_Neutral => Some v
  | HEA_Absorbing => None
  | HEA_Traversing f => f k v
  end.

Lemma apply_hea_hc_spec : forall {V : Type} (intern : ptree V -> ptree V)
    (ea : homo_empty_action V) (t : ptree V),
  (forall x, intern x = x) ->
  wf_ptree t ->
  wf_ptree (apply_hea_hc intern ea t) /\
  forall k, pt_find k (apply_hea_hc intern ea t) =
            match pt_find k t with Some v => hea_spec ea k v | None => None end.
Proof.
  intros V intern ea t Hintern Hwf.
  destruct ea; simpl.
  - split; [exact Hwf |]. intro k. destruct (pt_find k t); reflexivity.
  - split; [constructor |]. intro k. destruct (pt_find k t); reflexivity.
  - apply pt_filter_map_hc_wf_and_find; assumption.
Qed.

Definition pt_merge_hc {V : Type} (intern : ptree V -> ptree V)
    (fast_eq : ptree V -> ptree V -> bool)
    (idempotent : bool)
    (decide_both : Z -> V -> V -> option V)
    (ea_left ea_right : homo_empty_action V)
    (t1 t2 : ptree V) : ptree V :=
  pt_generic_merge_hc intern
    (fun a b => if idempotent && fast_eq a b then Some a else None)
    (apply_hea_hc intern ea_left)
    (apply_hea_hc intern ea_right)
    decide_both t1 t2.

Definition pt_merge {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (idempotent : bool)
    (decide_both : Z -> V -> V -> option V)
    (ea_left ea_right : homo_empty_action V)
    (t1 t2 : ptree V) : ptree V :=
  pt_merge_hc (fun x => x) fast_eq idempotent decide_both ea_left ea_right t1 t2.

Theorem pt_merge_hc_spec : forall {V : Type} (intern : ptree V -> ptree V)
    (fast_eq : ptree V -> ptree V -> bool) (idempotent : bool)
    (decide_both : Z -> V -> V -> option V) (ea_left ea_right : homo_empty_action V),
  (forall x, intern x = x) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (idempotent = true -> forall k v, decide_both k v v = Some v) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    wf_ptree (pt_merge_hc intern fast_eq idempotent decide_both ea_left ea_right t1 t2) /\
    forall k, pt_find k (pt_merge_hc intern fast_eq idempotent decide_both ea_left ea_right t1 t2) =
              merge_spec (hea_spec ea_left) (hea_spec ea_right) decide_both k
                (pt_find k t1) (pt_find k t2).
Proof.
  intros V intern fast_eq idempotent decide_both ea_left ea_right Hintern Hfeq Hidem t1 t2 H1 H2.
  unfold pt_merge_hc.
  apply pt_generic_merge_hc_spec; try assumption.
  - intros t Hwf. apply apply_hea_hc_spec; assumption.
  - intros t Hwf. apply apply_hea_hc_spec; assumption.
  - intros a b res Hwa Hwb Hfs.
    destruct (idempotent && fast_eq a b) eqn:E; [| discriminate].
    apply andb_true_iff in E. destruct E as [Hid Hfe].
    inversion Hfs; subst res.
    split; [exact Hwa |].
    intro k. rewrite (Hfeq a b Hfe k). unfold merge_spec.
    destruct (pt_find k b) as [v|]; [symmetry; apply Hidem; exact Hid | reflexivity].
Qed.

(** ** Join ([pt_join_hc] / [pt_join] / [pt_generic_join_hc] / [pt_generic_join]) *)

Definition pt_join_hc {V : Type} (intern : ptree V -> ptree V)
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> V)
    (t1 t2 : ptree V) : ptree V :=
  pt_generic_merge_hc intern
    (fun a b => if fast_eq a b then Some a else None)
    (fun t => t)
    (fun t => t)
    (fun k v1 v2 => Some (if val_fast_eq v1 v2 then v1 else decide k v1 v2))
    t1 t2.

Definition pt_join {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> V)
    (t1 t2 : ptree V) : ptree V :=
  pt_join_hc (fun x => x) fast_eq val_fast_eq decide t1 t2.

Theorem pt_join_hc_spec : forall {V : Type} (intern : ptree V -> ptree V)
    (fast_eq : ptree V -> ptree V -> bool) (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> V),
  (forall x, intern x = x) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k v, decide k v v = v) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    wf_ptree (pt_join_hc intern fast_eq val_fast_eq decide t1 t2) /\
    forall k, pt_find k (pt_join_hc intern fast_eq val_fast_eq decide t1 t2) =
              match pt_find k t1, pt_find k t2 with
              | None, None => None
              | Some v1, None => Some v1
              | None, Some v2 => Some v2
              | Some v1, Some v2 => Some (decide k v1 v2)
              end.
Proof.
  intros V intern fast_eq val_fast_eq decide Hintern Hfeq Hvfeq Hidem t1 t2 H1 H2.
  unfold pt_join_hc.
  assert (Hres : wf_ptree (pt_generic_merge_hc intern
                             (fun a b => if fast_eq a b then Some a else None)
                             (fun t => t) (fun t => t)
                             (fun k v1 v2 => Some (if val_fast_eq v1 v2 then v1 else decide k v1 v2))
                             t1 t2) /\
                 forall k, pt_find k (pt_generic_merge_hc intern
                             (fun a b => if fast_eq a b then Some a else None)
                             (fun t => t) (fun t => t)
                             (fun k v1 v2 => Some (if val_fast_eq v1 v2 then v1 else decide k v1 v2))
                             t1 t2) =
                           merge_spec (fun _ v => Some v) (fun _ v => Some v)
                             (fun k0 v1 v2 => Some (if val_fast_eq v1 v2 then v1 else decide k0 v1 v2))
                             k (pt_find k t1) (pt_find k t2)).
  { apply pt_generic_merge_hc_spec; try assumption.
    - intros t Hwf. split; [exact Hwf |]. intro k. destruct (pt_find k t); reflexivity.
    - intros t Hwf. split; [exact Hwf |]. intro k. destruct (pt_find k t); reflexivity.
    - intros a b res Hwa Hwb Hfs.
      destruct (fast_eq a b) eqn:E; [| discriminate].
      inversion Hfs; subst res.
      split; [exact Hwa |].
      intro k. rewrite (Hfeq a b E k). unfold merge_spec.
      destruct (pt_find k b) as [v|]; [| reflexivity].
      destruct (val_fast_eq v v); [reflexivity | rewrite Hidem; reflexivity]. }
  destruct Hres as [Hwf Hfind].
  split; [exact Hwf |].
  intro k. rewrite Hfind. unfold merge_spec.
  destruct (pt_find k t1) as [v1|]; destruct (pt_find k t2) as [v2|]; try reflexivity.
  destruct (val_fast_eq v1 v2) eqn:Ev.
  - apply Hvfeq in Ev. subst v2. rewrite Hidem. reflexivity.
  - reflexivity.
Qed.

Theorem wf_pt_join : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool) (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> V) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k v, decide k v v = v) ->
  wf_ptree t1 -> wf_ptree t2 ->
  wf_ptree (pt_join fast_eq val_fast_eq decide t1 t2).
Proof.
  intros V fast_eq val_fast_eq decide t1 t2 Hfeq Hvfeq Hidem H1 H2.
  apply (proj1 (pt_join_hc_spec _ fast_eq val_fast_eq decide (fun _ => eq_refl) Hfeq Hvfeq Hidem t1 t2 H1 H2)).
Qed.

Theorem pt_find_join : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool) (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> V) (t1 t2 : ptree V) k,
  (forall a b, fast_eq a b = true -> forall k0, pt_find k0 a = pt_find k0 b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k0 v, decide k0 v v = v) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_find k (pt_join fast_eq val_fast_eq decide t1 t2) =
  match pt_find k t1, pt_find k t2 with
  | None, None => None
  | Some v1, None => Some v1
  | None, Some v2 => Some v2
  | Some v1, Some v2 => Some (decide k v1 v2)
  end.
Proof.
  intros V fast_eq val_fast_eq decide t1 t2 k Hfeq Hvfeq Hidem H1 H2.
  apply (proj2 (pt_join_hc_spec _ fast_eq val_fast_eq decide (fun _ => eq_refl) Hfeq Hvfeq Hidem t1 t2 H1 H2)).
Qed.

Definition pt_generic_join_hc {V : Type} (intern : ptree V -> ptree V)
    (fast_eq : ptree V -> ptree V -> bool)
    (idempotent : bool)
    (decide : Z -> option V -> option V -> option V)
    (t1 t2 : ptree V) : ptree V :=
  pt_merge_hc intern fast_eq idempotent
    (fun k v1 v2 => decide k (Some v1) (Some v2))
    (HEA_Traversing (fun k v1 => decide k (Some v1) None))
    (HEA_Traversing (fun k v2 => decide k None (Some v2)))
    t1 t2.

Definition pt_generic_join {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (idempotent : bool)
    (decide : Z -> option V -> option V -> option V)
    (t1 t2 : ptree V) : ptree V :=
  pt_generic_join_hc (fun x => x) fast_eq idempotent decide t1 t2.

Theorem pt_generic_join_hc_spec : forall {V : Type} (intern : ptree V -> ptree V)
    (fast_eq : ptree V -> ptree V -> bool) (idempotent : bool)
    (decide : Z -> option V -> option V -> option V),
  (forall x, intern x = x) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (idempotent = true -> forall k v, decide k (Some v) (Some v) = Some v) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    wf_ptree (pt_generic_join_hc intern fast_eq idempotent decide t1 t2) /\
    forall k, pt_find k (pt_generic_join_hc intern fast_eq idempotent decide t1 t2) =
              match pt_find k t1, pt_find k t2 with
              | None, None => None
              | o1, o2 => decide k o1 o2
              end.
Proof.
  intros V intern fast_eq idempotent decide Hintern Hfeq Hidem t1 t2 H1 H2.
  unfold pt_generic_join_hc.
  destruct (pt_merge_hc_spec intern fast_eq idempotent
              (fun k v1 v2 => decide k (Some v1) (Some v2))
              (HEA_Traversing (fun k v1 => decide k (Some v1) None))
              (HEA_Traversing (fun k v2 => decide k None (Some v2)))
              Hintern Hfeq Hidem t1 t2 H1 H2) as [Hwf Hfind].
  split; [exact Hwf |].
  intro k. rewrite Hfind. unfold merge_spec, hea_spec.
  destruct (pt_find k t1), (pt_find k t2); reflexivity.
Qed.

(** ** Pointwise Intersection / Narrow ([pt_inter_hc] / [pt_inter]) *)

Definition pt_inter_hc {V : Type} (intern : ptree V -> ptree V)
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> option V)
    (t1 t2 : ptree V) : ptree V :=
  pt_generic_merge_hc intern
    (fun a b => if fast_eq a b then Some a else None)
    (fun _ => Empty)
    (fun _ => Empty)
    (fun k v1 v2 => if val_fast_eq v1 v2 then Some v1 else decide k v1 v2)
    t1 t2.

Definition pt_inter {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> option V)
    (t1 t2 : ptree V) : ptree V :=
  pt_inter_hc (fun x => x) fast_eq val_fast_eq decide t1 t2.

Theorem pt_inter_hc_spec : forall {V : Type} (intern : ptree V -> ptree V)
    (fast_eq : ptree V -> ptree V -> bool) (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> option V),
  (forall x, intern x = x) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k v, decide k v v = Some v) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    wf_ptree (pt_inter_hc intern fast_eq val_fast_eq decide t1 t2) /\
    forall k, pt_find k (pt_inter_hc intern fast_eq val_fast_eq decide t1 t2) =
              match pt_find k t1, pt_find k t2 with
              | Some v1, Some v2 => decide k v1 v2
              | _, _ => None
              end.
Proof.
  intros V intern fast_eq val_fast_eq decide Hintern Hfeq Hvfeq Hidem t1 t2 H1 H2.
  unfold pt_inter_hc.
  assert (Hres : wf_ptree (pt_generic_merge_hc intern
                             (fun a b => if fast_eq a b then Some a else None)
                             (fun _ => Empty) (fun _ => Empty)
                             (fun k v1 v2 => if val_fast_eq v1 v2 then Some v1 else decide k v1 v2)
                             t1 t2) /\
                 forall k, pt_find k (pt_generic_merge_hc intern
                             (fun a b => if fast_eq a b then Some a else None)
                             (fun _ => Empty) (fun _ => Empty)
                             (fun k v1 v2 => if val_fast_eq v1 v2 then Some v1 else decide k v1 v2)
                             t1 t2) =
                           merge_spec (fun _ _ => None) (fun _ _ => None)
                             (fun k0 v1 v2 => if val_fast_eq v1 v2 then Some v1 else decide k0 v1 v2)
                             k (pt_find k t1) (pt_find k t2)).
  { apply pt_generic_merge_hc_spec; try assumption.
    - intros t Hwf. split; [constructor |]. intro k. destruct (pt_find k t); reflexivity.
    - intros t Hwf. split; [constructor |]. intro k. destruct (pt_find k t); reflexivity.
    - intros a b res Hwa Hwb Hfs.
      destruct (fast_eq a b) eqn:E; [| discriminate].
      inversion Hfs; subst res.
      split; [exact Hwa |].
      intro k. rewrite (Hfeq a b E k). unfold merge_spec.
      destruct (pt_find k b) as [v|]; [| reflexivity].
      destruct (val_fast_eq v v); [reflexivity | symmetry; apply Hidem]. }
  destruct Hres as [Hwf Hfind].
  split; [exact Hwf |].
  intro k. rewrite Hfind. unfold merge_spec.
  destruct (pt_find k t1) as [v1|]; destruct (pt_find k t2) as [v2|]; try reflexivity.
  destruct (val_fast_eq v1 v2) eqn:Ev.
  - apply Hvfeq in Ev. subst v2. symmetry. apply Hidem.
  - reflexivity.
Qed.

Theorem wf_pt_inter : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool) (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> option V) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k v, decide k v v = Some v) ->
  wf_ptree t1 -> wf_ptree t2 ->
  wf_ptree (pt_inter fast_eq val_fast_eq decide t1 t2).
Proof.
  intros V fast_eq val_fast_eq decide t1 t2 Hfeq Hvfeq Hidem H1 H2.
  apply (proj1 (pt_inter_hc_spec _ fast_eq val_fast_eq decide (fun _ => eq_refl) Hfeq Hvfeq Hidem t1 t2 H1 H2)).
Qed.

Theorem pt_find_inter : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool) (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> option V) (t1 t2 : ptree V) k,
  (forall a b, fast_eq a b = true -> forall k0, pt_find k0 a = pt_find k0 b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k0 v, decide k0 v v = Some v) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_find k (pt_inter fast_eq val_fast_eq decide t1 t2) =
  match pt_find k t1, pt_find k t2 with
  | Some v1, Some v2 => decide k v1 v2
  | _, _ => None
  end.
Proof.
  intros V fast_eq val_fast_eq decide t1 t2 k Hfeq Hvfeq Hidem H1 H2.
  apply (proj2 (pt_inter_hc_spec _ fast_eq val_fast_eq decide (fun _ => eq_refl) Hfeq Hvfeq Hidem t1 t2 H1 H2)).
Qed.

(** ** Difference ([pt_diff_hc] / [pt_diff]) *)

Definition pt_diff_hc {V : Type} (intern : ptree V -> ptree V)
    (fast_eq : ptree V -> ptree V -> bool)
    (t1 t2 : ptree V) : ptree V :=
  pt_generic_merge_hc intern
    (fun a b => if fast_eq a b then Some Empty else None)
    (fun t => t)
    (fun _ => Empty)
    (fun _ _ _ => None)
    t1 t2.

Definition pt_diff {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (t1 t2 : ptree V) : ptree V :=
  pt_diff_hc (fun x => x) fast_eq t1 t2.

Theorem pt_diff_hc_spec : forall {V : Type} (intern : ptree V -> ptree V)
    (fast_eq : ptree V -> ptree V -> bool),
  (forall x, intern x = x) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    wf_ptree (pt_diff_hc intern fast_eq t1 t2) /\
    forall k, pt_find k (pt_diff_hc intern fast_eq t1 t2) =
              match pt_find k t2 with
              | Some _ => None
              | None => pt_find k t1
              end.
Proof.
  intros V intern fast_eq Hintern Hfeq t1 t2 H1 H2.
  unfold pt_diff_hc.
  assert (Hres : wf_ptree (pt_generic_merge_hc intern
                             (fun a b => if fast_eq a b then Some Empty else None)
                             (fun t => t) (fun _ => Empty) (fun _ _ _ => None)
                             t1 t2) /\
                 forall k, pt_find k (pt_generic_merge_hc intern
                             (fun a b => if fast_eq a b then Some Empty else None)
                             (fun t => t) (fun _ => Empty) (fun _ _ _ => None)
                             t1 t2) =
                           merge_spec (fun _ v => Some v) (fun _ _ => None) (fun _ _ _ => None)
                             k (pt_find k t1) (pt_find k t2)).
  { apply pt_generic_merge_hc_spec; try assumption.
    - intros t Hwf. split; [exact Hwf |]. intro k. destruct (pt_find k t); reflexivity.
    - intros t Hwf. split; [constructor |]. intro k. destruct (pt_find k t); reflexivity.
    - intros a b res Hwa Hwb Hfs.
      destruct (fast_eq a b) eqn:E; [| discriminate].
      inversion Hfs; subst res.
      split; [constructor |].
      intro k. rewrite (Hfeq a b E k). unfold merge_spec, pt_find. simpl.
      destruct (pt_find_aux k (encode_key k) b); reflexivity. }
  destruct Hres as [Hwf Hfind].
  split; [exact Hwf |].
  intro k. rewrite Hfind. unfold merge_spec.
  destruct (pt_find k t1), (pt_find k t2); reflexivity.
Qed.

Theorem wf_pt_diff : forall {V : Type} (fast_eq : ptree V -> ptree V -> bool) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_ptree t1 -> wf_ptree t2 ->
  wf_ptree (pt_diff fast_eq t1 t2).
Proof.
  intros V fast_eq t1 t2 Hfeq H1 H2.
  apply (proj1 (pt_diff_hc_spec _ fast_eq (fun _ => eq_refl) Hfeq t1 t2 H1 H2)).
Qed.

Theorem pt_find_diff : forall {V : Type} (fast_eq : ptree V -> ptree V -> bool)
    (t1 t2 : ptree V) k,
  (forall a b, fast_eq a b = true -> forall k0, pt_find k0 a = pt_find k0 b) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_find k (pt_diff fast_eq t1 t2) =
  match pt_find k t2 with Some _ => None | None => pt_find k t1 end.
Proof.
  intros V fast_eq t1 t2 k Hfeq H1 H2.
  apply (proj2 (pt_diff_hc_spec _ fast_eq (fun _ => eq_refl) Hfeq t1 t2 H1 H2)).
Qed.

(** ** Shape Operations ([pt_inter_with_shape], [pt_diff_with_shape], [pt_partition_with_shape]) *)

Definition pt_inter_with_shape_hc {A B : Type} (intern : ptree B -> ptree B)
    (shape : ptree A) (t : ptree B) : ptree B :=
  pt_generic_merge_hc intern
    (fun _ _ => None)
    (fun _ => Empty)
    (fun _ => Empty)
    (fun _ _ b => Some b)
    shape t.

Definition pt_inter_with_shape {A B : Type} (shape : ptree A) (t : ptree B) : ptree B :=
  pt_inter_with_shape_hc (fun x => x) shape t.

Definition pt_diff_with_shape_hc {A B : Type} (intern : ptree B -> ptree B)
    (shape : ptree A) (t : ptree B) : ptree B :=
  pt_generic_merge_hc intern
    (fun _ _ => None)
    (fun _ => Empty)
    (fun x => x)
    (fun _ _ _ => None)
    shape t.

Definition pt_diff_with_shape {A B : Type} (shape : ptree A) (t : ptree B) : ptree B :=
  pt_diff_with_shape_hc (fun x => x) shape t.

Definition pt_partition_with_shape_hc {A B : Type} (intern : ptree B -> ptree B)
    (shape : ptree A) (t : ptree B) : ptree B * ptree B :=
  (pt_inter_with_shape_hc intern shape t, pt_diff_with_shape_hc intern shape t).

Definition pt_partition_with_shape {A B : Type} (shape : ptree A) (t : ptree B)
    : ptree B * ptree B :=
  pt_partition_with_shape_hc (fun x => x) shape t.

Theorem pt_inter_with_shape_spec : forall {A B : Type} (shape : ptree A) (t : ptree B),
  wf_ptree shape -> wf_ptree t ->
  wf_ptree (pt_inter_with_shape shape t) /\
  forall k, pt_find k (pt_inter_with_shape shape t) =
            match pt_find k shape with Some _ => pt_find k t | None => None end.
Proof.
  intros A B shape t Hs Ht. unfold pt_inter_with_shape, pt_inter_with_shape_hc.
  assert (Hres : wf_ptree (pt_generic_merge_hc (fun x => x) (fun _ _ => None)
                             (fun _ => Empty) (fun _ => Empty) (fun _ _ b => Some b)
                             shape t) /\
                 forall k, pt_find k (pt_generic_merge_hc (fun x => x) (fun _ _ => None)
                             (fun _ => Empty) (fun _ => Empty) (fun _ _ b => Some b)
                             shape t) =
                           merge_spec (fun _ _ => None) (fun _ _ => None) (fun _ _ b => Some b)
                             k (pt_find k shape) (pt_find k t)).
  { apply pt_generic_merge_hc_spec; try assumption; try auto; try discriminate.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity. }
  destruct Hres as [Hwf Hfind].
  split; [exact Hwf |]. intro k. rewrite Hfind. unfold merge_spec.
  destruct (pt_find k shape), (pt_find k t); reflexivity.
Qed.

Theorem pt_diff_with_shape_spec : forall {A B : Type} (shape : ptree A) (t : ptree B),
  wf_ptree shape -> wf_ptree t ->
  wf_ptree (pt_diff_with_shape shape t) /\
  forall k, pt_find k (pt_diff_with_shape shape t) =
            match pt_find k shape with Some _ => None | None => pt_find k t end.
Proof.
  intros A B shape t Hs Ht. unfold pt_diff_with_shape, pt_diff_with_shape_hc.
  assert (Hres : wf_ptree (pt_generic_merge_hc (fun x => x) (fun _ _ => None)
                             (fun _ => Empty) (fun x => x) (fun _ _ _ => None)
                             shape t) /\
                 forall k, pt_find k (pt_generic_merge_hc (fun x => x) (fun _ _ => None)
                             (fun _ => Empty) (fun x => x) (fun _ _ _ => None)
                             shape t) =
                           merge_spec (fun _ _ => None) (fun _ v => Some v) (fun _ _ _ => None)
                             k (pt_find k shape) (pt_find k t)).
  { apply pt_generic_merge_hc_spec; try assumption; try auto; try discriminate.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity.
    - intros x Hx. split; [exact Hx |]. intro k. destruct (pt_find k x); reflexivity. }
  destruct Hres as [Hwf Hfind].
  split; [exact Hwf |]. intro k. rewrite Hfind. unfold merge_spec.
  destruct (pt_find k shape), (pt_find k t); reflexivity.
Qed.

