(** * ValidatorSoundness: Direct CompCert 3.18 Clight / ClightBigstep soundness
      proof for CilClightValidator and Full-Stack UB-Freedom Handoff Theorem.

    Directly imports upstream coq-compcert.3.18 (Integers, Floats, Values,
    Memory, Ctypes, Cop, Clight, ClightBigstep) with zero manual mirrors. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Errors Values AST Events Globalenvs Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import CilBridgeTypes MachdepLockstep ClightEmbedding CilClightNormalize CilClightValidator ValidatorTierASoundness.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 2. Temporary environment relation & monotonicity                          *)
(* ========================================================================= *)

Definition temp_map_wf (tm : temp_map) : Prop :=
  forall c k, In (c, k) tm -> c > 0 /\ k > 0.

Definition temp_env_rel (tm : temp_map) (le_cil le_cl : Clight.temp_env) : Prop :=
  temp_map_wf tm /\
  forall c k,
    tm_match tm c k = true ->
    Maps.PTree.get (pos_of_z c) le_cil = Maps.PTree.get (pos_of_z k) le_cl.

Definition tm_extends (tm tm' : temp_map) : Prop :=
  forall c k, tm_match tm c k = true -> tm_match tm' c k = true.

Lemma temp_env_rel_nil : forall le_cil le_cl,
  temp_env_rel nil le_cil le_cl.
Proof.
  intros le_cil le_cl. split.
  - intros c k Hin. inversion Hin.
  - intros c k H. unfold tm_match in H. simpl in H. discriminate.
Qed.

Lemma temp_env_rel_weaken : forall tm tm' le_cil le_cl,
  temp_map_wf tm ->
  tm_extends tm tm' ->
  temp_env_rel tm' le_cil le_cl ->
  temp_env_rel tm le_cil le_cl.
Proof.
  intros tm tm' le_cil le_cl Hwf Hext [_ Hrel].
  split; [exact Hwf|].
  intros c k Hm. apply Hrel. apply Hext; exact Hm.
Qed.

Lemma tm_extends_refl : forall tm, tm_extends tm tm.
Proof.
  intros tm c k H. exact H.
Qed.

Lemma tm_extends_trans : forall tm1 tm2 tm3,
  tm_extends tm1 tm2 -> tm_extends tm2 tm3 -> tm_extends tm1 tm3.
Proof.
  intros tm1 tm2 tm3 H12 H23 c k H. apply H23, H12; exact H.
Qed.

Lemma tm_lookup_cil_in : forall tm c k,
  tm_lookup_cil tm c = Some k -> In (c, k) tm.
Proof.
  induction tm as [|[c0 k0] tl IH]; simpl; intros c k H; [discriminate|].
  destruct (Z.eqb c0 c) eqn:E.
  - inversion H; subst. apply Z.eqb_eq in E; subst. left; reflexivity.
  - right; apply IH; exact H.
Qed.

Lemma tm_lookup_clight_in : forall tm c k,
  tm_lookup_clight tm k = Some c -> In (c, k) tm.
Proof.
  induction tm as [|[c0 k0] tl IH]; simpl; intros c k H; [discriminate|].
  destruct (Z.eqb k0 k) eqn:E.
  - inversion H; subst. apply Z.eqb_eq in E; subst. left; reflexivity.
  - right; apply IH; exact H.
Qed.

Lemma tm_lookup_cil_filter : forall P tm c k,
  tm_lookup_cil tm c = Some k -> P (c, k) = true ->
  tm_lookup_cil (filter P tm) c = Some k.
Proof.
  intros P; induction tm as [|[c0 k0] tl IH]; simpl; intros c k H Hp; [discriminate|].
  destruct (Z.eqb c0 c) eqn:E.
  - apply Z.eqb_eq in E; inversion H; subst; rewrite Hp; simpl; rewrite Z.eqb_refl; reflexivity.
  - destruct (P (c0, k0)); [simpl; rewrite E |]; exact (IH c k H Hp).
Qed.

Lemma tm_lookup_clight_filter : forall P tm c k,
  tm_lookup_clight tm k = Some c -> P (c, k) = true ->
  tm_lookup_clight (filter P tm) k = Some c.
Proof.
  intros P; induction tm as [|[c0 k0] tl IH]; simpl; intros c k H Hp; [discriminate|].
  destruct (Z.eqb k0 k) eqn:E.
  - apply Z.eqb_eq in E; inversion H; subst; rewrite Hp; simpl; rewrite Z.eqb_refl; reflexivity.
  - destruct (P (c0, k0)); [simpl; rewrite E |]; exact (IH c k H Hp).
Qed.

Lemma tm_intersect_extends_l : forall tm1 tm2, tm_extends (tm_intersect tm1 tm2) tm1.
Proof.
  intros tm1 tm2 c k Hm; apply tm_match_spec in Hm as [Hlc _].
  apply tm_lookup_cil_in in Hlc; unfold tm_intersect in Hlc; apply filter_In in Hlc as [_ Hp]; simpl in Hp.
  apply andb_true_iff in Hp as [H1 _]; exact H1.
Qed.

Lemma tm_intersect_extends_r : forall tm1 tm2, tm_extends (tm_intersect tm1 tm2) tm2.
Proof.
  intros tm1 tm2 c k Hm; apply tm_match_spec in Hm as [Hlc _].
  apply tm_lookup_cil_in in Hlc; unfold tm_intersect in Hlc; apply filter_In in Hlc as [_ Hp]; simpl in Hp.
  apply andb_true_iff in Hp as [_ H2]; exact H2.
Qed.

Lemma tm_intersect_wf_l : forall tm1 tm2, temp_map_wf tm1 -> temp_map_wf (tm_intersect tm1 tm2).
Proof.
  intros tm1 tm2 Hwf c k Hin; unfold tm_intersect in Hin; apply filter_In in Hin as [H1 _]; exact (Hwf c k H1).
Qed.

Lemma tm_intersect_wf_r : forall tm1 tm2, temp_map_wf tm2 -> temp_map_wf (tm_intersect tm1 tm2).
Proof.
  intros tm1 tm2 Hwf c k Hin; unfold tm_intersect in Hin; apply filter_In in Hin as [_ Hp]; simpl in Hp.
  apply andb_true_iff in Hp as [_ H2]; apply tm_match_spec in H2 as [Hlc _]; exact (Hwf c k (tm_lookup_cil_in _ _ _ Hlc)).
Qed.

Lemma tm_extends_intersect : forall tm tm1 tm2,
  tm_extends tm tm1 -> tm_extends tm tm2 -> tm_extends tm (tm_intersect tm1 tm2).
Proof.
  intros tm tm1 tm2 H1 H2 c k Hm.
  pose proof (H1 c k Hm) as Hm1; pose proof (H2 c k Hm) as Hm2.
  pose proof (tm_match_spec _ _ _ Hm1) as [Hlc1 Hlk1].
  unfold tm_match, tm_intersect; rewrite tm_lookup_cil_filter with (k := k), tm_lookup_clight_filter with (c := c);
    try exact Hlc1; try exact Hlk1; simpl; rewrite ?Hm1, ?Hm2, ?Z.eqb_refl; reflexivity.
Qed.

Lemma tm_bind_extends : forall tm cid kid tm',
  tm_bind tm cid kid = VOk tm' ->
  tm_extends tm tm'.
Proof.
  intros tm cid kid tm' Hbind.
  unfold tm_bind in Hbind.
  destruct (Z.gtb cid 0 && Z.gtb kid 0); [|discriminate].
  destruct (tm_lookup_cil tm cid) as [k'|] eqn:Elc;
    destruct (tm_lookup_clight tm kid) as [c'|] eqn:Elk; try discriminate.
  - destruct (Z.eqb k' kid && Z.eqb c' cid); [|discriminate].
    inversion Hbind; subst. apply tm_extends_refl.
  - inversion Hbind; subst.
    intros c k Hm. apply tm_match_spec in Hm. destruct Hm as [Hlc Hlk].
    unfold tm_match; simpl.
    destruct (Z.eqb cid c) eqn:Ec.
    + apply Z.eqb_eq in Ec; subst. rewrite Elc in Hlc. discriminate.
    + destruct (Z.eqb kid k) eqn:Ek.
      * apply Z.eqb_eq in Ek; subst. rewrite Elk in Hlk. discriminate.
      * rewrite Hlc, Hlk, !Z.eqb_refl. reflexivity.
Qed.

Lemma tm_bind_preserves_rel : forall tm cid kid tm' le_cil le_cl v,
  temp_env_rel tm le_cil le_cl ->
  tm_bind tm cid kid = VOk tm' ->
  temp_env_rel tm' (Maps.PTree.set (pos_of_z cid) v le_cil)
                   (Maps.PTree.set (pos_of_z kid) v le_cl).
Proof.
  intros tm cid kid tm' le_cil le_cl v [Hwf Hrel] Hbind.
  unfold tm_bind in Hbind.
  destruct (Z.gtb cid 0 && Z.gtb kid 0) eqn:Hpos; [|discriminate].
  apply andb_true_iff in Hpos. destruct Hpos as [Hcpos Hkpos].
  apply Z.gtb_lt in Hcpos. apply Z.gtb_lt in Hkpos.
  destruct (tm_lookup_cil tm cid) as [k'|] eqn:Elc;
    destruct (tm_lookup_clight tm kid) as [c'|] eqn:Elk; try discriminate.
  - destruct (Z.eqb k' kid && Z.eqb c' cid) eqn:Eeq; [|discriminate].
    apply andb_true_iff in Eeq. destruct Eeq as [Ek Ec].
    apply Z.eqb_eq in Ek; apply Z.eqb_eq in Ec; subst.
    inversion Hbind; subst.
    split; [exact Hwf|].
    intros c k Hm.
    apply tm_match_spec in Hm. destruct Hm as [Hlc Hlk].
    destruct (Z.eqb c cid) eqn:Ec1.
    + apply Z.eqb_eq in Ec1; subst.
      rewrite Elc in Hlc. inversion Hlc; subst.
      rewrite !Maps.PTree.gss. reflexivity.
    + destruct (Z.eqb k kid) eqn:Ek1.
      * apply Z.eqb_eq in Ek1; subst.
        rewrite Elk in Hlk. inversion Hlk; subst.
        rewrite Z.eqb_refl in Ec1. discriminate.
      * assert (Hcneq : pos_of_z c <> pos_of_z cid).
        { intro Heq. apply pos_of_z_inj in Heq; [| |lia].
          - subst. rewrite Z.eqb_refl in Ec1. discriminate.
          - apply tm_lookup_cil_in in Hlc. apply Hwf in Hlc. lia. }
        assert (Hkneq : pos_of_z k <> pos_of_z kid).
        { intro Heq. apply pos_of_z_inj in Heq; [| |lia].
          - subst. rewrite Z.eqb_refl in Ek1. discriminate.
          - apply tm_lookup_clight_in in Hlk. apply Hwf in Hlk. lia. }
        rewrite !Maps.PTree.gso by assumption.
        apply Hrel. unfold tm_match. rewrite Hlc, Hlk, !Z.eqb_refl. reflexivity.
  - inversion Hbind; subst.
    split.
    + intros c k [Heq | Hin].
      * inversion Heq; subst. lia.
      * apply Hwf; exact Hin.
    + intros c k Hm.
      apply tm_match_spec in Hm. destruct Hm as [Hlc Hlk].
      simpl in Hlc, Hlk.
      destruct (Z.eqb cid c) eqn:Ec1; destruct (Z.eqb kid k) eqn:Ek1.
      * apply Z.eqb_eq in Ec1; apply Z.eqb_eq in Ek1; subst.
        rewrite !Maps.PTree.gss. reflexivity.
      * apply Z.eqb_eq in Ec1; subst.
        inversion Hlc; subst. rewrite Z.eqb_refl in Ek1. discriminate.
      * apply Z.eqb_eq in Ek1; subst.
        inversion Hlk; subst. rewrite Z.eqb_refl in Ec1. discriminate.
      * assert (Hcneq : pos_of_z c <> pos_of_z cid).
        { intro Heq. apply pos_of_z_inj in Heq; [| |lia].
          - subst. rewrite Z.eqb_refl in Ec1. discriminate.
          - apply tm_lookup_cil_in in Hlc. apply Hwf in Hlc. lia. }
        assert (Hkneq : pos_of_z k <> pos_of_z kid).
        { intro Heq. apply pos_of_z_inj in Heq; [| |lia].
          - subst. rewrite Z.eqb_refl in Ek1. discriminate.
          - apply tm_lookup_clight_in in Hlk. apply Hwf in Hlk. lia. }
        rewrite !Maps.PTree.gso by assumption.
        apply Hrel. unfold tm_match. rewrite Hlc, Hlk, !Z.eqb_refl. reflexivity.
Qed.

Lemma temp_env_rel_set_free_clight : forall tm le_cil le_cl kid v,
  temp_env_rel tm le_cil le_cl ->
  kid > 0 ->
  tm_clight_free tm kid = true ->
  temp_env_rel tm le_cil (Maps.PTree.set (pos_of_z kid) v le_cl).
Proof.
  intros tm le_cil le_cl kid v [Hwf Hrel] Hkpos Hfree.
  split; [exact Hwf|].
  intros c k Hm.
  pose proof (tm_match_spec tm c k Hm) as [Hlc Hlk].
  assert (Hneq : pos_of_z k <> pos_of_z kid).
  { intro Heq. apply pos_of_z_inj in Heq; [| |exact Hkpos].
    - subst. unfold tm_clight_free in Hfree. rewrite Hlk in Hfree. discriminate.
    - apply tm_lookup_clight_in in Hlk. apply Hwf in Hlk. lia. }
  rewrite Maps.PTree.gso by exact Hneq.
  apply Hrel; exact Hm.
Qed.

Lemma validate_stmt_core_extends : forall tm cs ks tm',
  validate_stmt_core tm cs ks = VOk tm' ->
  tm_extends tm tm'.
Proof.
  intros tm cs. revert tm.
  induction cs; intros tm0 ks tm' H; destruct ks;
    try (destruct e); try (destruct e0); simpl in H; try discriminate;
    try (inversion H; subst; apply tm_extends_refl).
  - destruct (btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs)); [discriminate|].
    destruct (validate_lval tm0 lv lhs) as [[]|]; [|discriminate].
    destruct (validate_expr tm0 rhs rhs0) as [[]|]; [|discriminate].
    inversion H; subst; apply tm_extends_refl.
  - destruct ks1; try discriminate; destruct ks2; try discriminate.
    destruct (btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs)); [discriminate|].
    destruct (Z.gtb tid 0 && tm_clight_free tm0 tid && negb (expr_has_clight_temp tid rhs0) &&
              negb (expr_has_clight_temp tid lhs) && expr_has_clight_temp tid rhs1); [|discriminate].
    destruct (validate_lval tm0 lv lhs) as [[]|]; [|discriminate].
    destruct (validate_expr tm0 rhs (inline_clight_temp tid rhs0 rhs1)) as [[]|]; [|discriminate].
    inversion H; subst; apply tm_extends_refl.
  - destruct (validate_expr tm0 rhs rhs0) as [[]|]; [|discriminate].
    eapply tm_bind_extends; exact H.
  - destruct (validate_expr tm0 fn_expr fn_expr0) as [[]|]; [|discriminate].
    destruct (validate_expr_list tm0 args args0) as [[]|]; [|discriminate].
    destruct ret, ret0; try discriminate; [eapply tm_bind_extends; exact H | inversion H; subst; apply tm_extends_refl].
  - destruct (btype_eqb ty ty0); [|discriminate].
    destruct (validate_expr tm0 addr addr0) as [[]|]; [|discriminate].
    eapply tm_bind_extends; exact H.
  - destruct (btype_eqb ty ty0); [|discriminate].
    destruct (validate_expr tm0 addr addr0) as [[]|]; [|discriminate].
    destruct (validate_expr tm0 rhs rhs0) as [[]|]; [|discriminate].
    inversion H; subst; apply tm_extends_refl.
  - destruct (validate_stmt_core tm0 cs1 ks1) as [tm1|] eqn:H1; [|discriminate].
    eapply tm_extends_trans; [eapply IHcs1; exact H1 | eapply IHcs2; exact H].
  - destruct (validate_expr tm0 cond cond0) as [[]|]; [|discriminate].
    destruct (validate_stmt_core tm0 cs1 ks1) as [tm1|] eqn:Ht1; [|discriminate].
    destruct (validate_stmt_core tm0 cs2 ks2) as [tm2|] eqn:Ht2; [|discriminate].
    simpl in H; inversion H; subst; apply tm_extends_intersect; [eapply IHcs1; exact Ht1 | eapply IHcs2; exact Ht2].
  - destruct (validate_stmt_core tm0 cs1 ks1); [|discriminate].
    destruct (validate_stmt_core tm0 cs2 ks2); [|discriminate].
    inversion H; subst; apply tm_extends_refl.
  - destruct (validate_expr tm0 cond cond0) as [[]|]; [|discriminate].
    revert cases0 H.
    induction cases as [|[k1 b1] tl1 IHc]; destruct cases0 as [|[k2 b2] tl2];
      simpl; intro H; try discriminate.
    + inversion H; subst; apply tm_extends_refl.
    + destruct (match k1, k2 with None, None => true | Some z1, Some z2 => Z.eqb z1 z2 | _, _ => false end); [|discriminate].
      destruct (validate_stmt_core tm0 b1 b2); [|discriminate].
      apply (IHc tl2 H).
  - destruct ks1; try discriminate; destruct ks2; try discriminate.
    destruct e; try discriminate.
    destruct (Z.gtb tid 0 && tm_clight_free tm0 tid && negb (expr_has_clight_temp tid rhs) &&
              expr_has_clight_temp tid c0); [|discriminate].
    destruct (validate_expr tm0 c (inline_clight_temp tid rhs c0)) as [[]|]; [|discriminate].
    inversion H; subst; apply tm_extends_refl.
  - destruct (validate_expr tm0 c c0) as [[]|]; [|discriminate].
    inversion H; subst; apply tm_extends_refl.
Qed.

(* ========================================================================= *)
(* 3. Expression & lvalue evaluation equivalence                             *)
(* ========================================================================= *)

Lemma validate_expr_clight_free : forall tm ce ke kid,
  temp_map_wf tm ->
  validate_expr tm ce ke = VOk tt ->
  tm_clight_free tm kid = true ->
  expr_has_clight_temp kid ke = false.
Proof.
  intros tm ce.
  induction ce; destruct ke; simpl; intros kid Hwf H Hfree; try discriminate; try reflexivity.
  - destruct (tm_match tm tid tid0) eqn:Hm; [|discriminate].
    pose proof (tm_match_spec tm tid tid0 Hm) as [_ Hlk].
    pose proof (Hwf tid tid0 (tm_lookup_clight_in tm tid tid0 Hlk)) as [_ Hpos].
    apply orb_false_iff. split.
    + destruct (Z.eqb tid0 kid) eqn:Eq; [|reflexivity].
      apply Z.eqb_eq in Eq; subst.
      unfold tm_clight_free in Hfree. rewrite Hlk in Hfree. discriminate.
    + apply Z.leb_gt. lia.
  - destruct (validate_type ty ty0) as [[]|]; [|discriminate]. eapply IHce; eassumption.
  - destruct (validate_type ty ty0) as [[]|]; [|discriminate]. eapply IHce; eassumption.
  - destruct (bunop_eqb op op0); [|discriminate].
    destruct (validate_type ty ty0) as [[]|]; [|discriminate]. eapply IHce; eassumption.
  - destruct (bbinop_eqb op op0); [|discriminate].
    destruct (validate_type ty ty0) as [[]|]; [|discriminate].
    destruct (validate_expr tm ce1 ke1) as [[]|] eqn:H1; [|discriminate].
    rewrite (IHce1 ke1 kid Hwf H1 Hfree). eapply IHce2; eassumption.
  - destruct (validate_cast_type ty ty0) as [[]|]; [|discriminate]. eapply IHce; eassumption.
  - destruct (Z.gtb fid 0 && Z.eqb fid fid0); [|discriminate].
    destruct (validate_type ty ty0) as [[]|]; [|discriminate]. eapply IHce; eassumption.
Qed.

Lemma eval_expr_lvalue_set_unused_temp : forall ge e le m kid vsub,
  kid > 0 ->
  (forall ke v,
     Clight.eval_expr ge e le m (to_clight_expr ke) v ->
     expr_has_clight_temp kid ke = false ->
     Clight.eval_expr ge e (Maps.PTree.set (pos_of_z kid) vsub le) m (to_clight_expr ke) v) /\
  (forall ke loc ofs bf,
     Clight.eval_lvalue ge e le m (to_clight_expr ke) loc ofs bf ->
     expr_has_clight_temp kid ke = false ->
     Clight.eval_lvalue ge e (Maps.PTree.set (pos_of_z kid) vsub le) m (to_clight_expr ke) loc ofs bf).
Proof.
  intros ge e le m kid vsub Hkpos.
  assert (Hboth : forall ke,
    (forall v, Clight.eval_expr ge e le m (to_clight_expr ke) v ->
       expr_has_clight_temp kid ke = false ->
       Clight.eval_expr ge e (Maps.PTree.set (pos_of_z kid) vsub le) m (to_clight_expr ke) v) /\
    (forall loc ofs bf, Clight.eval_lvalue ge e le m (to_clight_expr ke) loc ofs bf ->
       expr_has_clight_temp kid ke = false ->
       Clight.eval_lvalue ge e (Maps.PTree.set (pos_of_z kid) vsub le) m (to_clight_expr ke) loc ofs bf)).
  { induction ke; split; intros; simpl in *;
      try (inversion H; subst; [constructor | inversion H1]; fail);
      try (inversion H; fail).
    - inversion H; subst; eapply eval_Elvalue; [|eassumption];
      inversion H1; subst; [eapply eval_Evar_local; eauto | eapply eval_Evar_global; eauto].
    - inversion H; subst; [eapply eval_Evar_local; eauto | eapply eval_Evar_global; eauto].
    - inversion H; subst; [|inversion H1].
      apply orb_false_iff in H0; destruct H0 as [Hneq Hpos].
      apply Z.leb_gt in Hpos.
      eapply eval_Etempvar. rewrite Maps.PTree.gso; [eassumption|].
      intro Heq. apply pos_of_z_inj in Heq; [|lia|exact Hkpos].
      subst. rewrite Z.eqb_refl in Hneq. discriminate.
    - inversion H; subst; eapply eval_Elvalue; [|eassumption];
      inversion H1; subst; eapply eval_Ederef; eapply (proj1 IHke); eassumption.
    - inversion H; subst; eapply eval_Ederef; eapply (proj1 IHke); eassumption.
    - inversion H; subst; [|inversion H1].
      eapply eval_Eaddrof; eapply (proj2 IHke); eassumption.
    - inversion H; subst; [|inversion H1].
      eapply eval_Eunop; [eapply (proj1 IHke); eassumption | eassumption].
    - inversion H; subst; [|inversion H1].
      apply orb_false_iff in H0; destruct H0 as [H01 H02].
      eapply eval_Ebinop; [eapply (proj1 IHke1); eassumption | eapply (proj1 IHke2); eassumption | eassumption].
    - inversion H; subst; [|inversion H1].
      eapply eval_Ecast; [eapply (proj1 IHke); eassumption | eassumption].
    - inversion H; subst; eapply eval_Elvalue; [|eassumption];
      inversion H1; subst;
      [eapply eval_Efield_struct; [eapply (proj1 IHke); eassumption | eauto | eauto | eauto]
      |eapply eval_Efield_union; [eapply (proj1 IHke); eassumption | eauto | eauto | eauto]].
    - inversion H; subst;
      [eapply eval_Efield_struct; [eapply (proj1 IHke); eassumption | eauto | eauto | eauto]
      |eapply eval_Efield_union; [eapply (proj1 IHke); eassumption | eauto | eauto | eauto]]. }
  split; intros; apply Hboth; assumption.
Qed.

Lemma inline_clight_temp_typeof : forall kid sub ke,
  clight_typeof (inline_clight_temp kid sub ke) = clight_typeof ke.
Proof.
  intros kid sub ke. destruct ke; simpl; try reflexivity.
  destruct (Z.eqb tid kid && btype_eqb ty (clight_typeof sub)) eqn:E; [|reflexivity].
  apply andb_true_iff in E; destruct E as [_ Et].
  apply btype_eqb_eq in Et. symmetry; exact Et.
Qed.

Lemma deref_loc_deterministic : forall ty m b ofs bf v1 v2,
  Clight.deref_loc ty m b ofs bf v1 ->
  Clight.deref_loc ty m b ofs bf v2 ->
  v1 = v2.
Proof.
  intros ty m b ofs bf v1 v2 H1 H2.
  destruct H1; inversion H2; subst; try congruence.
  destruct H.
  match goal with
  | [ Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ ] => inversion Hlb; subst; congruence
  end.
Qed.

Lemma eval_expr_deterministic : forall ge e le m a v1 v2,
  Clight.eval_expr ge e le m a v1 ->
  Clight.eval_expr ge e le m a v2 ->
  v1 = v2.
Proof.
  intros ge e le m a.
  assert (Hboth :
    (forall v1 v2, Clight.eval_expr ge e le m a v1 -> Clight.eval_expr ge e le m a v2 -> v1 = v2) /\
    (forall l1 o1 b1 l2 o2 b2,
       Clight.eval_lvalue ge e le m a l1 o1 b1 ->
       Clight.eval_lvalue ge e le m a l2 o2 b2 ->
       l1 = l2 /\ o1 = o2 /\ b1 = b2)).
  { induction a; split; intros;
      try (inversion H; subst; [inversion H0; subst; [reflexivity | inversion H1] | inversion H1]; fail);
      try (inversion H; fail).
    - inversion H; subst; inversion H0; subst.
      assert (Hlv : loc = loc0 /\ ofs = ofs0 /\ bf = bf0)
        by (inversion H1; inversion H3; subst; repeat split; congruence).
      destruct Hlv as [? [? ?]]; subst. eapply deref_loc_deterministic; eassumption.
    - inversion H; inversion H0; subst; repeat split; congruence.
    - inversion H; subst; [|inversion H1]; inversion H0; subst; [congruence | inversion H1].
    - inversion H; subst; inversion H0; subst.
      assert (Hlv : loc = loc0 /\ ofs = ofs0 /\ bf = bf0).
      { inversion H1; inversion H3; subst.
        match goal with
        | [ Ha : Clight.eval_expr _ _ _ _ a (Vptr loc ofs),
            Hb : Clight.eval_expr _ _ _ _ a (Vptr loc0 ofs0) |- _ ] =>
            pose proof (proj1 IHa _ _ Ha Hb) as Hv; inversion Hv; subst; auto
        end. }
      destruct Hlv as [? [? ?]]; subst. eapply deref_loc_deterministic; eassumption.
    - inversion H; inversion H0; subst.
      match goal with
      | [ Ha : Clight.eval_expr _ _ _ _ a (Vptr l1 o1),
          Hb : Clight.eval_expr _ _ _ _ a (Vptr l2 o2) |- _ ] =>
          pose proof (proj1 IHa _ _ Ha Hb) as Hv; inversion Hv; subst; auto
      end.
    - inversion H; subst; [|inversion H1]; inversion H0; subst; [|inversion H1].
      match goal with
      | [ Ha : Clight.eval_lvalue _ _ _ _ a _ _ _,
          Hb : Clight.eval_lvalue _ _ _ _ a _ _ _ |- _ ] =>
          pose proof (proj2 IHa _ _ _ _ _ _ Ha Hb) as [? [? ?]]; subst; reflexivity
      end.
    - inversion H; subst; [|inversion H1]; inversion H0; subst; [|inversion H1].
      match goal with
      | [ Ha : Clight.eval_expr _ _ _ _ a ?x,
          Hb : Clight.eval_expr _ _ _ _ a ?y |- _ ] =>
          pose proof (proj1 IHa _ _ Ha Hb) as Hv; subst; congruence
      end.
    - inversion H; subst; [|inversion H1]; inversion H0; subst; [|inversion H1].
      match goal with
      | [ Ha1 : Clight.eval_expr _ _ _ _ a1 ?x1, Hb1 : Clight.eval_expr _ _ _ _ a1 ?y1,
          Ha2 : Clight.eval_expr _ _ _ _ a2 ?x2, Hb2 : Clight.eval_expr _ _ _ _ a2 ?y2 |- _ ] =>
          pose proof (proj1 IHa1 _ _ Ha1 Hb1) as Hv1;
          pose proof (proj1 IHa2 _ _ Ha2 Hb2) as Hv2; subst; congruence
      end.
    - inversion H; subst; [|inversion H1]; inversion H0; subst; [|inversion H1].
      match goal with
      | [ Ha : Clight.eval_expr _ _ _ _ a ?x,
          Hb : Clight.eval_expr _ _ _ _ a ?y |- _ ] =>
          pose proof (proj1 IHa _ _ Ha Hb) as Hv; subst; congruence
      end.
    - inversion H; subst; inversion H0; subst.
      assert (Hlv : loc = loc0 /\ ofs = ofs0 /\ bf = bf0).
      { inversion H1; inversion H3; subst;
        match goal with
        | [ Ha : Clight.eval_expr _ _ _ _ a (Vptr loc _),
            Hb : Clight.eval_expr _ _ _ _ a (Vptr loc0 _) |- _ ] =>
            pose proof (proj1 IHa _ _ Ha Hb) as Hv; inversion Hv; subst;
            repeat split; congruence
        end. }
      destruct Hlv as [? [? ?]]; subst. eapply deref_loc_deterministic; eassumption.
    - inversion H; inversion H0; subst;
      match goal with
      | [ Ha : Clight.eval_expr _ _ _ _ a (Vptr l1 _),
          Hb : Clight.eval_expr _ _ _ _ a (Vptr l2 _) |- _ ] =>
          pose proof (proj1 IHa _ _ Ha Hb) as Hv; inversion Hv; subst;
          repeat split; congruence
      end. }
  exact (proj1 Hboth).
Qed.

Lemma inline_clight_temp_eval_sound : forall ge e le m kid sub vsub,
  kid > 0 ->
  Clight.eval_expr ge e le m (to_clight_expr sub) vsub ->
  forall ke v,
    Clight.eval_expr ge e le m (to_clight_expr (inline_clight_temp kid sub ke)) v ->
    expr_has_clight_temp kid (inline_clight_temp kid sub ke) = false ->
    Clight.eval_expr ge e (Maps.PTree.set (pos_of_z kid) vsub le) m (to_clight_expr ke) v.
Proof.
  intros ge e le m kid sub vsub Hkpos Hsub.
  induction ke; intros vres H Hfree; simpl in *;
    try (inversion H; subst; [constructor | inversion H0]; fail).
  - inversion H; subst. eapply eval_Elvalue; [|eassumption].
    inversion H0; subst; [eapply eval_Evar_local; eauto | eapply eval_Evar_global; eauto].
  - destruct (Z.eqb tid kid && btype_eqb ty (clight_typeof sub)) eqn:Em.
    + apply andb_true_iff in Em; destruct Em as [Eq _]; apply Z.eqb_eq in Eq; subst.
      pose proof (eval_expr_deterministic ge e le m (to_clight_expr sub) vres vsub H Hsub) as Hv.
      subst. eapply eval_Etempvar. rewrite Maps.PTree.gss. reflexivity.
    + simpl in H, Hfree. inversion H; subst; [|inversion H0].
      apply orb_false_iff in Hfree; destruct Hfree as [Hneq Hpos].
      apply Z.leb_gt in Hpos.
      eapply eval_Etempvar. rewrite Maps.PTree.gso; [eassumption|].
      intro Heq. apply pos_of_z_inj in Heq; [|lia|exact Hkpos].
      subst. rewrite Z.eqb_refl in Hneq. discriminate.
  - inversion H; subst. eapply eval_Elvalue; [|eassumption].
    inversion H0; subst. eapply eval_Ederef. apply IHke; assumption.
  - inversion H; subst; [|inversion H0].
    eapply eval_Eaddrof.
    eapply (proj2 (eval_expr_lvalue_set_unused_temp ge e le m kid vsub Hkpos)); assumption.
  - inversion H; subst; [|inversion H0].
    eapply eval_Eunop; [eapply IHke; eassumption|].
    rewrite !to_clight_expr_typeof in *. rewrite inline_clight_temp_typeof in *. eassumption.
  - inversion H; subst; [|inversion H0].
    apply orb_false_iff in Hfree; destruct Hfree as [Hf1 Hf2].
    eapply eval_Ebinop; [eapply IHke1; eassumption | eapply IHke2; eassumption|].
    rewrite !to_clight_expr_typeof in *. rewrite !inline_clight_temp_typeof in *. eassumption.
  - inversion H; subst; [|inversion H0].
    eapply eval_Ecast; [eapply IHke; eassumption|].
    rewrite !to_clight_expr_typeof in *. rewrite inline_clight_temp_typeof in *. eassumption.
  - inversion H; subst. eapply eval_Elvalue; [|eassumption].
    inversion H0; subst.
    + eapply eval_Efield_struct; [eapply IHke; eassumption | | eauto | eauto].
      rewrite !to_clight_expr_typeof in *. rewrite inline_clight_temp_typeof in *. eassumption.
    + eapply eval_Efield_union; [eapply IHke; eassumption | | eauto | eauto].
      rewrite !to_clight_expr_typeof in *. rewrite inline_clight_temp_typeof in *. eassumption.
Qed.

Theorem validate_expr_eval_sound : forall ge e le_cil le_cl m tm ce ke,
  validate_expr tm ce ke = VOk tt ->
  temp_env_rel tm le_cil le_cl ->
  (forall v,
     Clight.eval_expr ge e le_cil m (cil_to_clight_expr ce) v ->
     Clight.eval_expr ge e le_cl m (to_clight_expr ke) v) /\
  (forall loc ofs bf,
     Clight.eval_lvalue ge e le_cil m (cil_to_clight_expr ce) loc ofs bf ->
     Clight.eval_lvalue ge e le_cl m (to_clight_expr ke) loc ofs bf).
Proof.
  intros ge e le_cil le_cl m tm ce.
  induction ce; destruct ke; simpl; intros Hval Hrel; try discriminate.
  - destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    destruct (Z.eqb v v0) eqn:Ev; [|discriminate].
    apply validate_type_eq in Et; apply Z.eqb_eq in Ev; subst.
    split; intros; [inversion H; subst; [constructor | inversion H0] | inversion H].
  - destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    destruct (Z.eqb v v0) eqn:Ev; [|discriminate].
    apply validate_type_eq in Et; apply Z.eqb_eq in Ev; subst.
    split; intros; [inversion H; subst; [constructor | inversion H0] | inversion H].
  - destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    destruct (Z.eqb bits bits0) eqn:Eb; [|discriminate].
    apply validate_type_eq in Et; apply Z.eqb_eq in Eb; subst.
    split; intros; [inversion H; subst; [constructor | inversion H0] | inversion H].
  - destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    destruct (Z.eqb bits bits0) eqn:Eb; [|discriminate].
    apply validate_type_eq in Et; apply Z.eqb_eq in Eb; subst.
    split; intros; [inversion H; subst; [constructor | inversion H0] | inversion H].
  - destruct (Z.gtb id 0 && Z.eqb id id0) eqn:Eid; [|discriminate].
    apply andb_true_iff in Eid; destruct Eid as [_ Eid]; apply Z.eqb_eq in Eid.
    apply validate_type_eq in Hval; subst.
    split; intros.
    + inversion H; subst. eapply eval_Elvalue; [|eassumption].
      inversion H0; subst; [eapply eval_Evar_local; eauto | eapply eval_Evar_global; eauto].
    + inversion H; subst; [eapply eval_Evar_local; eauto | eapply eval_Evar_global; eauto].
  - destruct (tm_match tm tid tid0) eqn:Hm; [|discriminate].
    apply validate_type_eq in Hval; subst.
    split; intros; [|inversion H].
    inversion H; subst; [|inversion H0].
    destruct Hrel as [_ Hget].
    eapply eval_Etempvar. rewrite <- (Hget tid tid0 Hm). eassumption.
  - destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    apply validate_type_eq in Et; subst.
    destruct (IHce ke Hval Hrel) as [IHe _].
    split; intros.
    + inversion H; subst. eapply eval_Elvalue; [|eassumption].
      inversion H0; subst. eapply eval_Ederef. eapply IHe; eassumption.
    + inversion H; subst. eapply eval_Ederef. eapply IHe; eassumption.
  - destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    apply validate_type_eq in Et; subst.
    destruct (IHce ke Hval Hrel) as [_ IHl].
    split; intros; [|inversion H].
    inversion H; subst; [|inversion H0].
    eapply eval_Eaddrof. eapply IHl; eassumption.
  - destruct (bunop_eqb op op0) eqn:Eop; [|discriminate].
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    apply bunop_eqb_eq in Eop; apply validate_type_eq in Et; subst.
    pose proof (validate_expr_typeof tm ce ke Hval) as Hty.
    destruct (IHce ke Hval Hrel) as [IHe _].
    split; intros; [|inversion H].
    inversion H; subst; [|inversion H0].
    eapply eval_Eunop; [eapply IHe; eassumption|].
    rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_typeof. eassumption.
  - destruct (bbinop_eqb op op0) eqn:Eop; [|discriminate].
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    destruct (validate_expr tm ce1 ke1) as [[]|] eqn:H1; [|discriminate].
    apply bbinop_eqb_eq in Eop; apply validate_type_eq in Et; subst.
    pose proof (validate_expr_typeof tm ce1 ke1 H1) as Hty1.
    pose proof (validate_expr_typeof tm ce2 ke2 Hval) as Hty2.
    destruct (IHce1 ke1 H1 Hrel) as [IHe1 _].
    destruct (IHce2 ke2 Hval Hrel) as [IHe2 _].
    split; intros; [|inversion H].
    inversion H; subst; [|inversion H0].
    eapply eval_Ebinop; [eapply IHe1; eassumption | eapply IHe2; eassumption|].
    rewrite !to_clight_expr_typeof, <- Hty1, <- Hty2, <- !cil_to_clight_expr_typeof. eassumption.
  - destruct (validate_cast_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    apply validate_cast_type_eq in Et; subst.
    pose proof (validate_expr_typeof tm ce ke Hval) as Hty.
    destruct (IHce ke Hval Hrel) as [IHe _].
    split; intros; [|inversion H].
    inversion H; subst; [|inversion H0].
    eapply eval_Ecast; [eapply IHe; eassumption|].
    rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_typeof. eassumption.
  - destruct (Z.gtb fid 0 && Z.eqb fid fid0) eqn:Ef; [|discriminate].
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    apply andb_true_iff in Ef; destruct Ef as [_ Ef]; apply Z.eqb_eq in Ef.
    apply validate_type_eq in Et; subst.
    pose proof (validate_expr_typeof tm ce ke Hval) as Hty.
    destruct (IHce ke Hval Hrel) as [IHe _].
    split; intros.
    + inversion H; subst. eapply eval_Elvalue; [|eassumption].
      inversion H0; subst;
      [eapply eval_Efield_struct; [eapply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_typeof; eassumption | eauto | eauto]
      |eapply eval_Efield_union; [eapply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_typeof; eassumption | eauto | eauto]].
    + inversion H; subst;
      [eapply eval_Efield_struct; [eapply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_typeof; eassumption | eauto | eauto]
      |eapply eval_Efield_union; [eapply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_typeof; eassumption | eauto | eauto]].
  - destruct (validate_type arg_ty arg_ty0) as [[]|] eqn:Ea; [|discriminate].
    apply validate_type_eq in Ea; apply validate_type_eq in Hval; subst.
    split; intros; [inversion H; subst; [constructor | inversion H0] | inversion H].
  - destruct (validate_type arg_ty arg_ty0) as [[]|] eqn:Ea; [|discriminate].
    apply validate_type_eq in Ea; apply validate_type_eq in Hval; subst.
    split; intros; [inversion H; subst; [constructor | inversion H0] | inversion H].
Qed.

Theorem validate_lval_eval_sound : forall ge e le_cil le_cl m tm lv ke loc ofs bf,
  validate_lval tm lv ke = VOk tt ->
  temp_env_rel tm le_cil le_cl ->
  Clight.eval_lvalue ge e le_cil m (cil_to_clight_expr (cil_lval_to_expr lv)) loc ofs bf ->
  Clight.eval_lvalue ge e le_cl m (to_clight_expr ke) loc ofs bf.
Proof.
  intros ge e le_cil le_cl m tm lv ke loc ofs bf Hval Hrel Hev.
  destruct lv; try discriminate;
    eapply (proj2 (validate_expr_eval_sound ge e le_cil le_cl m tm _ ke Hval Hrel)); exact Hev.
Qed.

Lemma validate_expr_list_eval_sound : forall ge e le_cil le_cl m tm ces kes tyargs vargs,
  validate_expr_list tm ces kes = VOk tt ->
  temp_env_rel tm le_cil le_cl ->
  Clight.eval_exprlist ge e le_cil m (map cil_to_clight_expr ces) tyargs vargs ->
  Clight.eval_exprlist ge e le_cl m (map to_clight_expr kes) tyargs vargs.
Proof.
  induction ces as [|c ct IH]; destruct kes as [|k kt];
    intros tyargs vargs Hval Hrel Hev; try discriminate.
  - inversion Hev; subst. constructor.
  - simpl in Hval.
    destruct (validate_expr tm c k) as [[]|] eqn:Hhd; [|discriminate].
    inversion Hev; subst.
    econstructor.
    + eapply (proj1 (validate_expr_eval_sound ge e le_cil le_cl m tm c k Hhd Hrel)); exact H1.
    + rewrite to_clight_expr_typeof, <- (validate_expr_typeof tm c k Hhd), <- cil_to_clight_expr_typeof.
      exact H2.
    + eapply IH; eassumption.
Qed.

(* ========================================================================= *)
(* 4. Statement refinement and SimplExpr hoisting theorems                   *)
(* ========================================================================= *)

Fixpoint no_hoisted_set (cs : cil_stmt) (ks : clight_stmt) : Prop :=
  match cs, ks with
  | CSAssign _ _, KSSeq (KSSet _ _) (KSAssign _ _) => False
  | CSReturn (Some _), KSSeq (KSSet _ _) (KSReturn (Some _)) => False
  | CSSeq s1 s2, KSSeq k1 k2 => no_hoisted_set s1 k1 /\ no_hoisted_set s2 k2
  | CSIf _ t1 f1, KSIf _ t2 f2 => no_hoisted_set t1 t2 /\ no_hoisted_set f1 f2
  | CSLoop b1 i1, KSLoop b2 i2 => no_hoisted_set b1 b2 /\ no_hoisted_set i1 i2
  | CSSwitch _ cs1, KSSwitch _ ks2 =>
      (fix no_h l1 l2 :=
         match l1, l2 with
         | nil, nil => True
         | (_, b1) :: tl1, (_, b2) :: tl2 => no_hoisted_set b1 b2 /\ no_h tl1 tl2
         | _, _ => True
         end) cs1 ks2
  | _, _ => True
  end.

Theorem validate_simpl_expr_assign_sound : forall fe ge e le_cil le_cl m tm lv rhs kid sub lhs' rhs' tr le_cil' m' out vsub,
  validate_stmt_core tm (CSAssign lv rhs) (KSSeq (KSSet kid sub) (KSAssign lhs' rhs')) = VOk tm ->
  temp_env_rel tm le_cil le_cl ->
  Clight.eval_expr ge e le_cl m (to_clight_expr sub) vsub ->
  ClightBigstep.exec_stmt fe ge e le_cil m (cil_to_clight_stmt (CSAssign lv rhs)) tr le_cil' m' out ->
  exists le_cl',
    ClightBigstep.exec_stmt fe ge e le_cl m
      (to_clight_stmt (KSSeq (KSSet kid sub) (KSAssign lhs' rhs'))) tr le_cl' m' out /\
    temp_env_rel tm le_cil' le_cl'.
Proof.
  intros fe ge e le_cil le_cl m tm lv rhs kid sub lhs' rhs' tr le_cil' m' out vsub Hval Hrel Hsub Hexec.
  simpl in Hval.
  destruct (btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs')); [discriminate|].
  destruct (Z.gtb kid 0 && tm_clight_free tm kid &&
            negb (expr_has_clight_temp kid sub) &&
            negb (expr_has_clight_temp kid lhs') &&
            expr_has_clight_temp kid rhs') eqn:Hgrd; [|discriminate].
  destruct (validate_lval tm lv lhs') as [[]|] eqn:Hlv; [|discriminate].
  destruct (validate_expr tm rhs (inline_clight_temp kid sub rhs')) as [[]|] eqn:Hrhs; [|discriminate].
  apply andb_true_iff in Hgrd; destruct Hgrd as [Hgrd0 _].
  apply andb_true_iff in Hgrd0; destruct Hgrd0 as [Hgrd1 Hlhs_free].
  apply andb_true_iff in Hgrd1; destruct Hgrd1 as [Hgrd2 _].
  apply andb_true_iff in Hgrd2; destruct Hgrd2 as [Hkpos Htm_free].
  apply Z.gtb_lt in Hkpos.
  apply negb_true_iff in Hlhs_free.
  inversion Hexec; subst.
  exists (Maps.PTree.set (pos_of_z kid) vsub le_cl).
  split.
  - replace E0 with (E0 ** E0) by reflexivity.
    eapply exec_Sseq_1.
    + eapply exec_Sset. exact Hsub.
    + eapply exec_Sassign.
      * eapply (proj2 (eval_expr_lvalue_set_unused_temp ge e le_cl m kid vsub ltac:(lia))).
        -- eapply validate_lval_eval_sound; eassumption.
        -- exact Hlhs_free.
      * eapply inline_clight_temp_eval_sound; [lia | exact Hsub | |].
        -- eapply (proj1 (validate_expr_eval_sound ge e le_cil' le_cl m tm _ _ Hrhs Hrel)); eassumption.
        -- eapply validate_expr_clight_free; [exact (proj1 Hrel) | exact Hrhs | exact Htm_free].
      * rewrite !to_clight_expr_typeof.
        assert (Hlty : cil_typeof (cil_lval_to_expr lv) = clight_typeof lhs').
        { destruct lv; try discriminate; eapply validate_expr_typeof; exact Hlv. }
        pose proof (validate_expr_typeof tm rhs (inline_clight_temp kid sub rhs') Hrhs) as Hrty.
        rewrite inline_clight_temp_typeof in Hrty.
        rewrite <- Hlty, <- Hrty, <- !cil_to_clight_expr_typeof. eassumption.
      * rewrite to_clight_expr_typeof.
        assert (Hlty : cil_typeof (cil_lval_to_expr lv) = clight_typeof lhs').
        { destruct lv; try discriminate; eapply validate_expr_typeof; exact Hlv. }
        rewrite <- Hlty, <- cil_to_clight_expr_typeof. eassumption.
  - eapply temp_env_rel_set_free_clight; [exact Hrel | lia | exact Htm_free].
Qed.

Theorem validate_simpl_expr_return_sound : forall fe ge e le_cil le_cl m tm rhs kid sub rhs' tr le_cil' m' out vsub,
  validate_stmt_core tm (CSReturn (Some rhs)) (KSSeq (KSSet kid sub) (KSReturn (Some rhs'))) = VOk tm ->
  temp_env_rel tm le_cil le_cl ->
  Clight.eval_expr ge e le_cl m (to_clight_expr sub) vsub ->
  ClightBigstep.exec_stmt fe ge e le_cil m (cil_to_clight_stmt (CSReturn (Some rhs))) tr le_cil' m' out ->
  exists le_cl',
    ClightBigstep.exec_stmt fe ge e le_cl m
      (to_clight_stmt (KSSeq (KSSet kid sub) (KSReturn (Some rhs')))) tr le_cl' m' out /\
    temp_env_rel tm le_cil' le_cl'.
Proof.
  intros fe ge e le_cil le_cl m tm rhs kid sub rhs' tr le_cil' m' out vsub Hval Hrel Hsub Hexec.
  simpl in Hval.
  destruct (Z.gtb kid 0 && tm_clight_free tm kid &&
            negb (expr_has_clight_temp kid sub) &&
            expr_has_clight_temp kid rhs') eqn:Hgrd; [|discriminate].
  destruct (validate_expr tm rhs (inline_clight_temp kid sub rhs')) as [[]|] eqn:Hrhs; [|discriminate].
  apply andb_true_iff in Hgrd; destruct Hgrd as [Hgrd0 _].
  apply andb_true_iff in Hgrd0; destruct Hgrd0 as [Hgrd1 _].
  apply andb_true_iff in Hgrd1; destruct Hgrd1 as [Hkpos Htm_free].
  apply Z.gtb_lt in Hkpos.
  inversion Hexec; subst.
  exists (Maps.PTree.set (pos_of_z kid) vsub le_cl).
  split.
  - replace E0 with (E0 ** E0) by reflexivity.
    eapply exec_Sseq_1.
    + eapply exec_Sset. exact Hsub.
    + pose proof (validate_expr_typeof tm rhs (inline_clight_temp kid sub rhs') Hrhs) as Hrty.
      rewrite inline_clight_temp_typeof in Hrty.
      rewrite cil_to_clight_expr_typeof, Hrty, <- to_clight_expr_typeof.
      eapply exec_Sreturn_some.
      eapply inline_clight_temp_eval_sound; [lia | exact Hsub | |].
      * eapply (proj1 (validate_expr_eval_sound ge e le_cil' le_cl m' tm _ _ Hrhs Hrel)); eassumption.
      * eapply validate_expr_clight_free; [exact (proj1 Hrel) | exact Hrhs | exact Htm_free].
  - eapply temp_env_rel_set_free_clight; [exact Hrel | lia | exact Htm_free].
Qed.

Fixpoint seq_cil_cases (l : list (option Z * cil_stmt)) : cil_stmt :=
  match l with
  | nil => CSSkip
  | (_, b) :: tl => CSSeq b (seq_cil_cases tl)
  end.

Fixpoint seq_clight_cases (l : list (option Z * clight_stmt)) : clight_stmt :=
  match l with
  | nil => KSSkip
  | (_, b) :: tl => KSSeq b (seq_clight_cases tl)
  end.

Lemma seq_cil_cases_eq : forall l,
  cil_to_clight_stmt (seq_cil_cases l) = Clight.seq_of_labeled_statement (cil_to_clight_ls l).
Proof.
  induction l as [|[k b] tl IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma seq_clight_cases_eq : forall l,
  to_clight_stmt (seq_clight_cases l) = Clight.seq_of_labeled_statement (to_clight_ls l).
Proof.
  induction l as [|[k b] tl IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Definition switch_cases_valid (tm : temp_map)
  (cs1 : list (option Z * cil_stmt)) (cs2 : list (option Z * clight_stmt)) : Prop :=
  Forall2 (fun p1 p2 =>
             fst p1 = fst p2 /\
             no_hoisted_set (snd p1) (snd p2) /\
             exists tm', validate_stmt_core tm (snd p1) (snd p2) = VOk tm') cs1 cs2.

Lemma select_switch_default_match : forall tm cs1 cs2,
  switch_cases_valid tm cs1 cs2 ->
  exists s1 s2,
    Clight.select_switch_default (cil_to_clight_ls cs1) = cil_to_clight_ls s1 /\
    Clight.select_switch_default (to_clight_ls cs2) = to_clight_ls s2 /\
    switch_cases_valid tm s1 s2.
Proof.
  intros tm cs1 cs2 H. induction H as [|[k1 b1] [k2 b2] tl1 tl2 [Hk [Hnh Hval]] Htl IH].
  - exists nil, nil. repeat split; constructor.
  - simpl in Hk; subst k2. destruct k1 as [z|].
    + simpl. exact IH.
    + simpl. exists ((None, b1) :: tl1), ((None, b2) :: tl2).
      repeat split; try reflexivity. constructor; [repeat split; assumption | exact Htl].
Qed.

Lemma select_switch_case_match : forall tm n cs1 cs2,
  switch_cases_valid tm cs1 cs2 ->
  (Clight.select_switch_case n (cil_to_clight_ls cs1) = None /\
   Clight.select_switch_case n (to_clight_ls cs2) = None) \/
  (exists s1 s2,
     Clight.select_switch_case n (cil_to_clight_ls cs1) = Some (cil_to_clight_ls s1) /\
     Clight.select_switch_case n (to_clight_ls cs2) = Some (to_clight_ls s2) /\
     switch_cases_valid tm s1 s2).
Proof.
  intros tm n cs1 cs2 H. induction H as [|[k1 b1] [k2 b2] tl1 tl2 [Hk [Hnh Hval]] Htl IH].
  - left; split; reflexivity.
  - simpl in Hk; subst k2. destruct k1 as [z|]; simpl.
    + destruct (zeq z n).
      * right. exists ((Some z, b1) :: tl1), ((Some z, b2) :: tl2).
        repeat split; try reflexivity. constructor; [repeat split; assumption | exact Htl].
      * exact IH.
    + exact IH.
Qed.

Lemma select_switch_match : forall tm n cs1 cs2,
  switch_cases_valid tm cs1 cs2 ->
  exists s1 s2,
    Clight.select_switch n (cil_to_clight_ls cs1) = cil_to_clight_ls s1 /\
    Clight.select_switch n (to_clight_ls cs2) = to_clight_ls s2 /\
    switch_cases_valid tm s1 s2.
Proof.
  intros tm n cs1 cs2 H. unfold Clight.select_switch.
  destruct (select_switch_case_match tm n cs1 cs2 H) as [[H1 H2] | [s1 [s2 [H1 [H2 Hv]]]]].
  - rewrite H1, H2. apply select_switch_default_match; exact H.
  - rewrite H1, H2. exists s1, s2; auto.
Qed.

Inductive stmt_refines (tm : temp_map) : cil_stmt -> clight_stmt -> temp_map -> Prop :=
  | SR_val : forall cs ks tm',
      validate_stmt_core tm cs ks = VOk tm' ->
      no_hoisted_set cs ks ->
      stmt_refines tm cs ks tm'
  | SR_switch_seq : forall s1 s2,
      switch_cases_valid tm s1 s2 ->
      stmt_refines tm (seq_cil_cases s1) (seq_clight_cases s2) tm.

Lemma stmt_refines_exec_sound : forall fe ge e le_cil m s tr le_cil' m' out,
  ClightBigstep.exec_stmt fe ge e le_cil m s tr le_cil' m' out ->
  forall tm cs ks tm' le_cl,
    s = cil_to_clight_stmt cs ->
    stmt_refines tm cs ks tm' ->
    temp_env_rel tm le_cil le_cl ->
    exists le_cl',
      ClightBigstep.exec_stmt fe ge e le_cl m (to_clight_stmt ks) tr le_cl' m' out /\
      temp_env_rel tm le_cil' le_cl' /\
      (out = Out_normal -> temp_env_rel tm' le_cil' le_cl').
Proof.
  intros fe ge e le_cil m s tr le_cil' m' out Hexec.
  induction Hexec using ClightBigstep.exec_stmt_ind2 with
    (P0 := fun m f vargs tr m' vres => True);
    try exact I;
    intros tm cs ks tm' le_cl Hs Href Hrel.
  - (* Sskip *)
    inversion Href; subst.
    + destruct cs; simpl in Hs; try discriminate; destruct ks; simpl in H; try discriminate.
      inversion H; subst. exists le_cl. split; [|split]; [apply exec_Sskip | exact Hrel | intro; exact Hrel].
    + destruct s1 as [|[k1 b1] tl1]; destruct s2 as [|[k2 b2] tl2];
        try (inversion H; fail); simpl in Hs; try discriminate.
      exists le_cl. split; [|split]; [apply exec_Sskip | exact Hrel | intro; exact Hrel].
  - (* Sassign *)
    inversion Href; subst.
    + destruct cs; simpl in Hs; try discriminate; inversion Hs; subst.
      destruct ks; simpl in H3; try discriminate.
      * destruct (btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs)); [discriminate|].
        destruct (validate_lval tm lv lhs) as [[]|] eqn:Hlv; [|discriminate].
        destruct (validate_expr tm rhs rhs0) as [[]|] eqn:Hrhs; [|discriminate].
        inversion H3; subst tm'.
        exists le_cl. split; [|split]; [| exact Hrel | intro; exact Hrel].
        assert (Hlty : cil_typeof (cil_lval_to_expr lv) = clight_typeof lhs).
        { destruct lv; try discriminate; eapply validate_expr_typeof; exact Hlv. }
        pose proof (validate_expr_typeof tm rhs rhs0 Hrhs) as Hrty.
        eapply exec_Sassign.
        -- eapply validate_lval_eval_sound; eassumption.
        -- eapply (proj1 (validate_expr_eval_sound ge e le le_cl m tm _ _ Hrhs Hrel)); exact H0.
        -- rewrite !to_clight_expr_typeof, <- Hlty, <- Hrty, <- !cil_to_clight_expr_typeof. exact H1.
        -- rewrite to_clight_expr_typeof, <- Hlty, <- cil_to_clight_expr_typeof. exact H2.
      * destruct ks1; try discriminate; destruct ks2; try discriminate.
        simpl in H4. contradiction.
    + destruct s1 as [|[k1 b1] tl1]; simpl in Hs; discriminate.
  - (* Sset *)
    inversion Href; subst; [|destruct s1 as [|[k1 b1] tl1]; simpl in Hs; discriminate].
    destruct cs; simpl in Hs; try discriminate; inversion Hs; subst.
    destruct ks; simpl in H0; try discriminate.
    destruct (validate_expr tm rhs rhs0) as [[]|] eqn:Hrhs; [|discriminate].
    pose proof (tm_bind_preserves_rel tm tid tid0 tm' le le_cl v Hrel H0) as Hrel'.
    pose proof (tm_bind_extends tm tid tid0 tm' H0) as Hext.
    exists (Maps.PTree.set (pos_of_z tid0) v le_cl).
    split; [|split].
    + eapply exec_Sset.
      eapply (proj1 (validate_expr_eval_sound ge e le le_cl m tm _ _ Hrhs Hrel)); exact H.
    + eapply temp_env_rel_weaken; [exact (proj1 Hrel) | exact Hext | exact Hrel'].
    + intro; exact Hrel'.
  - (* Scall *)
    inversion Href; subst; [|destruct s1 as [|[k1 b1] tl1]; simpl in Hs; discriminate].
    destruct cs; simpl in Hs; try discriminate; inversion Hs; subst.
    destruct ks; simpl in H5; try discriminate.
    destruct (validate_expr tm fn_expr fn_expr0) as [[]|] eqn:Hfn; [|discriminate].
    destruct (validate_expr_list tm args args0) as [[]|] eqn:Hargs; [|discriminate].
    pose proof (validate_expr_typeof tm fn_expr fn_expr0 Hfn) as Hfty.
    destruct ret as [cid|], ret0 as [kid|]; try discriminate.
    + pose proof (tm_bind_preserves_rel tm cid kid tm' le le_cl vres Hrel H5) as Hrel'.
      pose proof (tm_bind_extends tm cid kid tm' H5) as Hext.
      exists (Maps.PTree.set (pos_of_z kid) vres le_cl).
      split; [|split].
      * change (Maps.PTree.set (pos_of_z kid) vres le_cl)
          with (Clight.set_opttemp (option_map pos_of_z (Some kid)) vres le_cl).
        eapply exec_Scall; [| | |exact H2|exact H3|exact H4].
        -- rewrite to_clight_expr_typeof, <- Hfty, <- cil_to_clight_expr_typeof. exact H.
        -- eapply (proj1 (validate_expr_eval_sound ge e le le_cl m tm _ _ Hfn Hrel)); exact H0.
        -- eapply validate_expr_list_eval_sound; eassumption.
      * simpl. eapply temp_env_rel_weaken; [exact (proj1 Hrel) | exact Hext | exact Hrel'].
      * intro; exact Hrel'.
    + inversion H5; subst tm'.
      exists le_cl. split; [|split]; [| exact Hrel | intro; exact Hrel].
      change le_cl with (Clight.set_opttemp (option_map pos_of_z None) vres le_cl).
      eapply exec_Scall; [| | |exact H2|exact H3|exact H4].
      * rewrite to_clight_expr_typeof, <- Hfty, <- cil_to_clight_expr_typeof. exact H.
      * eapply (proj1 (validate_expr_eval_sound ge e le le_cl m tm _ _ Hfn Hrel)); exact H0.
      * eapply validate_expr_list_eval_sound; eassumption.
  - (* Sbuiltin *)
    inversion Href; subst; [|destruct s1 as [|[k1 b1] tl1]; simpl in Hs; discriminate].
    destruct cs; simpl in Hs; try discriminate.
    + inversion Hs; subst.
      destruct ks; simpl in H1; try discriminate.
      destruct (btype_eqb ty ty0) eqn:Et; [|discriminate].
      apply btype_eqb_eq in Et; subst.
      destruct (validate_expr tm addr addr0) as [[]|] eqn:Ha; [|discriminate].
      pose proof (tm_bind_preserves_rel tm ret ret0 tm' le le_cl vres Hrel H1) as Hrel'.
      pose proof (tm_bind_extends tm ret ret0 tm' H1) as Hext.
      exists (Maps.PTree.set (pos_of_z ret0) vres le_cl).
      split; [|split].
      * change (Maps.PTree.set (pos_of_z ret0) vres le_cl)
          with (Clight.set_opttemp (Some (pos_of_z ret0)) vres le_cl).
        eapply exec_Sbuiltin; [|exact H0].
        eapply (validate_expr_list_eval_sound ge e le le_cl m tm [addr] [addr0]);
          [simpl; rewrite Ha; reflexivity | exact Hrel | exact H].
      * simpl. eapply temp_env_rel_weaken; [exact (proj1 Hrel) | exact Hext | exact Hrel'].
      * intro; exact Hrel'.
    + inversion Hs; subst.
      destruct ks; simpl in H1; try discriminate.
      destruct (btype_eqb ty ty0) eqn:Et; [|discriminate].
      apply btype_eqb_eq in Et; subst.
      destruct (validate_expr tm addr addr0) as [[]|] eqn:Ha; [|discriminate].
      destruct (validate_expr tm rhs rhs0) as [[]|] eqn:Hr; [|discriminate].
      inversion H1; subst tm'.
      exists le_cl. split; [|split]; [| exact Hrel | intro; exact Hrel].
      change le_cl with (Clight.set_opttemp None vres le_cl).
      eapply exec_Sbuiltin; [|exact H0].
      eapply (validate_expr_list_eval_sound ge e le le_cl m tm [addr; rhs] [addr0; rhs0]);
        [simpl; rewrite Ha, Hr; reflexivity | exact Hrel | exact H].
  - (* Ssequence 1 *)
    inversion Href; subst.
    + destruct cs; simpl in Hs; try discriminate; inversion Hs; subst.
      destruct ks; simpl in H; try discriminate.
      destruct (validate_stmt_core tm cs1 ks1) as [tm1|] eqn:Hv1; [|discriminate].
      destruct H0 as [Hnh1 Hnh2].
      pose proof (validate_stmt_core_extends tm cs1 ks1 tm1 Hv1) as Hext1.
      destruct (IHHexec1 tm cs1 ks1 tm1 le_cl eq_refl (SR_val tm cs1 ks1 tm1 Hv1 Hnh1) Hrel)
        as [le_cl1 [Hex1 [_ Hrel1]]].
      specialize (Hrel1 eq_refl).
      destruct (IHHexec2 tm1 cs2 ks2 tm' le_cl1 eq_refl (SR_val tm1 cs2 ks2 tm' H Hnh2) Hrel1)
        as [le_cl2 [Hex2 [Hrel2_tm1 Hrel2]]].
      exists le_cl2. split; [|split].
      * eapply exec_Sseq_1; eassumption.
      * eapply temp_env_rel_weaken; [exact (proj1 Hrel) | exact Hext1 | exact Hrel2_tm1].
      * exact Hrel2.
    + destruct s0 as [|[k1 b1] tl1]; destruct s3 as [|[k2 b2] tl2];
        try (inversion H; fail); simpl in Hs; try discriminate.
      inversion Hs; subst.
      inversion H as [| ? ? ? ? Hhd Htl]; subst. destruct Hhd as [_ [Hnh_b [tmb Hb]]].
      destruct (IHHexec1 tm' b1 b2 tmb le_cl eq_refl (SR_val tm' b1 b2 tmb Hb Hnh_b) Hrel)
        as [le_cl1 [Hex1 [Hrel1 _]]].
      destruct (IHHexec2 tm' (seq_cil_cases tl1) (seq_clight_cases tl2) tm' le_cl1 eq_refl
                  (SR_switch_seq tm' tl1 tl2 Htl) Hrel1)
        as [le_cl2 [Hex2 [Hrel2 _]]].
      exists le_cl2. split; [|split]; [eapply exec_Sseq_1; eassumption | exact Hrel2 | intro; exact Hrel2].
  - (* Ssequence 2 *)
    inversion Href; subst.
    + destruct cs; simpl in Hs; try discriminate; inversion Hs; subst.
      destruct ks; simpl in H0; try discriminate.
      destruct (validate_stmt_core tm cs1 ks1) as [tm1|] eqn:Hv1; [|discriminate].
      destruct H1 as [Hnh1 _].
      destruct (IHHexec tm cs1 ks1 tm1 le_cl eq_refl (SR_val tm cs1 ks1 tm1 Hv1 Hnh1) Hrel)
        as [le_cl1 [Hex1 [Hrel1 _]]].
      exists le_cl1. split; [|split]; [eapply exec_Sseq_2; eassumption | exact Hrel1 | intro Hc; contradiction].
    + destruct s0 as [|[k1 b1] tl1]; destruct s3 as [|[k2 b2] tl2];
        try (inversion H0; fail); simpl in Hs; try discriminate.
      inversion Hs; subst.
      inversion H0 as [| ? ? ? ? Hhd Htl]; subst. destruct Hhd as [_ [Hnh_b [tmb Hb]]].
      destruct (IHHexec tm' b1 b2 tmb le_cl eq_refl (SR_val tm' b1 b2 tmb Hb Hnh_b) Hrel)
        as [le_cl1 [Hex1 [Hrel1 _]]].
      exists le_cl1. split; [|split]; [eapply exec_Sseq_2; eassumption | exact Hrel1 | intro Hc; contradiction].
  - (* Sifthenelse *)
    inversion Href; subst; [|destruct s0 as [|[k1 b1] tl1]; simpl in Hs; discriminate].
    destruct cs; simpl in Hs; try discriminate; inversion Hs; subst.
    destruct ks; simpl in H1; try discriminate.
    destruct (validate_expr tm cond cond0) as [[]|] eqn:Hc; [|discriminate].
    destruct (validate_stmt_core tm cs1 ks1) as [tm1|] eqn:Ht; [|discriminate].
    destruct (validate_stmt_core tm cs2 ks2) as [tm2|] eqn:Hf; [|discriminate].
    simpl in H1; inversion H1; subst tm'; clear H1; destruct H2 as [Hnht Hnhf].
    destruct b.
    + destruct (IHHexec tm cs1 ks1 tm1 le_cl eq_refl (SR_val tm cs1 ks1 tm1 Ht Hnht) Hrel)
        as [le_cl' [Hex [Hrel' Hrel1]]].
      exists le_cl'. split; [|split]; [| exact Hrel' | intro Ho; eapply temp_env_rel_weaken; [apply tm_intersect_wf_l; exact (proj1 (Hrel1 Ho)) | apply tm_intersect_extends_l | exact (Hrel1 Ho)]].
      eapply exec_Sifthenelse.
      * eapply (proj1 (validate_expr_eval_sound ge e le le_cl m tm _ _ Hc Hrel)); exact H.
      * rewrite to_clight_expr_typeof, <- (validate_expr_typeof tm cond cond0 Hc), <- cil_to_clight_expr_typeof. exact H0.
      * exact Hex.
    + destruct (IHHexec tm cs2 ks2 tm2 le_cl eq_refl (SR_val tm cs2 ks2 tm2 Hf Hnhf) Hrel)
        as [le_cl' [Hex [Hrel' Hrel1]]].
      exists le_cl'. split; [|split]; [| exact Hrel' | intro Ho; eapply temp_env_rel_weaken; [apply tm_intersect_wf_r; exact (proj1 (Hrel1 Ho)) | apply tm_intersect_extends_r | exact (Hrel1 Ho)]].
      eapply exec_Sifthenelse.
      * eapply (proj1 (validate_expr_eval_sound ge e le le_cl m tm _ _ Hc Hrel)); exact H.
      * rewrite to_clight_expr_typeof, <- (validate_expr_typeof tm cond cond0 Hc), <- cil_to_clight_expr_typeof. exact H0.
      * exact Hex.
  - (* Sreturn None *)
    inversion Href; subst; [|destruct s1 as [|[k1 b1] tl1]; simpl in Hs; discriminate].
    destruct cs; simpl in Hs; try discriminate; destruct e0; try discriminate.
    destruct ks; simpl in H; try discriminate; destruct e0; try discriminate.
    inversion H; subst. exists le_cl. split; [|split]; [apply exec_Sreturn_none | exact Hrel | intro; discriminate].
  - (* Sreturn Some *)
    inversion Href; subst; [|destruct s1 as [|[k1 b1] tl1]; simpl in Hs; discriminate].
    destruct cs; simpl in Hs; try discriminate; destruct e0; try discriminate.
    inversion Hs; subst.
    destruct ks; simpl in H0; try discriminate.
    + destruct ks1; try discriminate; destruct ks2; try discriminate; destruct e0; try discriminate.
      simpl in H1. contradiction.
    + destruct e0; try discriminate.
      destruct (validate_expr tm c c0) as [[]|] eqn:He; [|discriminate].
      inversion H0; subst tm'.
      exists le_cl. split; [|split]; [| exact Hrel | intro; discriminate].
      rewrite cil_to_clight_expr_typeof, (validate_expr_typeof tm c c0 He), <- to_clight_expr_typeof.
      eapply exec_Sreturn_some.
      eapply (proj1 (validate_expr_eval_sound ge e le le_cl m tm _ _ He Hrel)); exact H.
  - (* Sbreak *)
    inversion Href; subst; [|destruct s1 as [|[k1 b1] tl1]; simpl in Hs; discriminate].
    destruct cs; simpl in Hs; try discriminate; destruct ks; simpl in H; try discriminate.
    inversion H; subst. exists le_cl. split; [|split]; [apply exec_Sbreak | exact Hrel | intro; discriminate].
  - (* Scontinue *)
    inversion Href; subst; [|destruct s1 as [|[k1 b1] tl1]; simpl in Hs; discriminate].
    destruct cs; simpl in Hs; try discriminate; destruct ks; simpl in H; try discriminate.
    inversion H; subst. exists le_cl. split; [|split]; [apply exec_Scontinue | exact Hrel | intro; discriminate].
  - (* Sloop stop1 *)
    inversion Href; subst; [|destruct s0 as [|[k1 b1] tl1]; simpl in Hs; discriminate].
    destruct cs; simpl in Hs; try discriminate; inversion Hs; subst.
    destruct ks; simpl in H0; try discriminate.
    destruct (validate_stmt_core tm cs1 ks1) as [tm1|] eqn:Hb; [|discriminate].
    destruct (validate_stmt_core tm cs2 ks2) as [tm2|] eqn:Hi; [|discriminate].
    inversion H0; subst tm'. destruct H1 as [Hnhb _].
    destruct (IHHexec tm cs1 ks1 tm1 le_cl eq_refl (SR_val tm cs1 ks1 tm1 Hb Hnhb) Hrel)
      as [le_cl' [Hex [Hrel' _]]].
    exists le_cl'. split; [|split]; [eapply exec_Sloop_stop1; eassumption | exact Hrel' | intro; exact Hrel'].
  - (* Sloop stop2 *)
    inversion Href; subst; [|destruct s0 as [|[k1 b1] tl1]; simpl in Hs; discriminate].
    destruct cs; simpl in Hs; try discriminate; inversion Hs; subst.
    destruct ks; simpl in H1; try discriminate.
    destruct (validate_stmt_core tm cs1 ks1) as [tm1|] eqn:Hb; [|discriminate].
    destruct (validate_stmt_core tm cs2 ks2) as [tm2|] eqn:Hi; [|discriminate].
    inversion H1; subst tm'. destruct H2 as [Hnhb Hnhi].
    destruct (IHHexec1 tm cs1 ks1 tm1 le_cl eq_refl (SR_val tm cs1 ks1 tm1 Hb Hnhb) Hrel)
      as [le_cl1 [Hex1 [Hrel1 _]]].
    destruct (IHHexec2 tm cs2 ks2 tm2 le_cl1 eq_refl (SR_val tm cs2 ks2 tm2 Hi Hnhi) Hrel1)
      as [le_cl2 [Hex2 [Hrel2 _]]].
    exists le_cl2. split; [|split]; [eapply exec_Sloop_stop2; eassumption | exact Hrel2 | intro; exact Hrel2].
  - (* Sloop loop *)
    inversion Href; subst; [|destruct s0 as [|[k1 b1] tl1]; simpl in Hs; discriminate].
    destruct cs; simpl in Hs; try discriminate; inversion Hs; subst.
    destruct ks; simpl in H0; try discriminate.
    destruct (validate_stmt_core tm cs1 ks1) as [tm1|] eqn:Hb; [|discriminate].
    destruct (validate_stmt_core tm cs2 ks2) as [tm2|] eqn:Hi; [|discriminate].
    inversion H0; subst tm'. destruct H1 as [Hnhb Hnhi].
    destruct (IHHexec1 tm cs1 ks1 tm1 le_cl eq_refl (SR_val tm cs1 ks1 tm1 Hb Hnhb) Hrel)
      as [le_cl1 [Hex1 [Hrel1 _]]].
    destruct (IHHexec2 tm cs2 ks2 tm2 le_cl1 eq_refl (SR_val tm cs2 ks2 tm2 Hi Hnhi) Hrel1)
      as [le_cl2 [Hex2 [Hrel2 _]]].
    assert (Hloop_val : validate_stmt_core tm (CSLoop cs1 cs2) (KSLoop ks1 ks2) = VOk tm).
    { simpl. rewrite Hb, Hi. reflexivity. }
    destruct (IHHexec3 tm (CSLoop cs1 cs2) (KSLoop ks1 ks2) tm le_cl2 eq_refl
                (SR_val tm _ _ _ Hloop_val (conj Hnhb Hnhi)) Hrel2)
      as [le_cl3 [Hex3 [Hrel3 _]]].
    exists le_cl3. split; [|split]; [eapply exec_Sloop_loop; eassumption | exact Hrel3 | intro; exact Hrel3].
  - (* Sswitch *)
    inversion Href; subst; [|destruct s1 as [|[k1 b1] tl1]; simpl in Hs; discriminate].
    destruct cs; simpl in Hs; try discriminate; inversion Hs; subst.
    destruct ks; simpl in H1; try discriminate.
    destruct (validate_expr tm cond cond0) as [[]|] eqn:Hc; [|discriminate].
    assert (Hcv : switch_cases_valid tm cases cases0 /\ tm' = tm).
    { clear - H1 H2.
      revert cases0 H1 H2.
      induction cases as [|[k1 b1] tl1 IH]; destruct cases0 as [|[k2 b2] tl2];
        simpl; intros Hval Hnh; try discriminate.
      - inversion Hval; subst. split; [constructor | reflexivity].
      - destruct Hnh as [Hnh_hd Hnh_tl].
        destruct k1 as [z1|], k2 as [z2|]; try discriminate.
        + destruct (Z.eqb z1 z2) eqn:Ez; [|discriminate].
          apply Z.eqb_eq in Ez; subst.
          destruct (validate_stmt_core tm b1 b2) as [tmb|] eqn:Hb; [|discriminate].
          destruct (IH tl2 Hval Hnh_tl) as [Htl_cv Heq].
          split; [|exact Heq].
          constructor; [split; [reflexivity | split; [exact Hnh_hd | exists tmb; exact Hb]] | exact Htl_cv].
        + destruct (validate_stmt_core tm b1 b2) as [tmb|] eqn:Hb; [|discriminate].
          destruct (IH tl2 Hval Hnh_tl) as [Htl_cv Heq].
          split; [|exact Heq].
          constructor; [split; [reflexivity | split; [exact Hnh_hd | exists tmb; exact Hb]] | exact Htl_cv]. }
    destruct Hcv as [Hcv Heqtm]; subst tm'.
    change ((fix to_ls (l : list (option Z * cil_stmt)) : labeled_statements :=
               match l with
               | [] => LSnil
               | (k, b) :: tl => LScons k (cil_to_clight_stmt b) (to_ls tl)
               end) cases) with (cil_to_clight_ls cases) in Hexec, IHHexec.
    simpl to_clight_stmt.
    change ((fix to_ls (l : list (option Z * clight_stmt)) : labeled_statements :=
               match l with
               | [] => LSnil
               | (k, b) :: tl => LScons k (to_clight_stmt b) (to_ls tl)
               end) cases0) with (to_clight_ls cases0).
    destruct (select_switch_match tm n cases cases0 Hcv) as [s1 [s2 [Hs1 [Hs2 Hsv]]]].
    rewrite Hs1 in Hexec, IHHexec.
    destruct (IHHexec tm (seq_cil_cases s1) (seq_clight_cases s2) tm le_cl
                (eq_sym (seq_cil_cases_eq s1)) (SR_switch_seq tm s1 s2 Hsv) Hrel)
      as [le_cl' [Hex [Hrel' _]]].
    exists le_cl'. split; [|split]; [| exact Hrel' | intro; exact Hrel'].
    eapply exec_Sswitch.
    + eapply (proj1 (validate_expr_eval_sound ge e le le_cl m tm _ _ Hc Hrel)); exact H.
    + rewrite to_clight_expr_typeof, <- (validate_expr_typeof tm cond cond0 Hc), <- cil_to_clight_expr_typeof. exact H0.
    + rewrite Hs2, <- seq_clight_cases_eq. exact Hex.
Qed.

Theorem validate_stmt_core_sound : forall fe ge e le_cil le_cl m tm cs ks tm' tr le_cil' m' out,
  validate_stmt_core tm cs ks = VOk tm' ->
  no_hoisted_set cs ks ->
  temp_env_rel tm le_cil le_cl ->
  ClightBigstep.exec_stmt fe ge e le_cil m (cil_to_clight_stmt cs) tr le_cil' m' out ->
  exists le_cl',
    ClightBigstep.exec_stmt fe ge e le_cl m (to_clight_stmt ks) tr le_cl' m' out /\
    temp_env_rel tm le_cil' le_cl' /\
    (out = Out_normal -> temp_env_rel tm' le_cil' le_cl').
Proof.
  intros fe ge e le_cil le_cl m tm cs ks tm' tr le_cil' m' out Hval Hnh Hrel Hexec.
  eapply stmt_refines_exec_sound; [exact Hexec | reflexivity | constructor; assumption | exact Hrel].
Qed.

(* Clean function-level preservation theorem (composing verified AST normalizers) *)
Theorem validate_function_body_sound : forall fe ge e le_cil le_cl m cf kf tr le_cil' m' out vres,
  validate_function cf kf = VOk tt ->
  no_hoisted_set (norm_cil_body (cf_return cf) (cf_body cf)) (norm_clight_body (kf_body kf)) ->
  temp_env_rel nil le_cil le_cl ->
  ClightBigstep.exec_stmt fe ge e le_cil m (cil_to_clight_stmt (cf_body cf)) tr le_cil' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (cf_return cf)) vres m' ->
  exists le_cl' out',
    ClightBigstep.exec_stmt fe ge e le_cl m (to_clight_stmt (kf_body kf)) tr le_cl' m' out' /\
    ClightBigstep.outcome_result_value out' (to_ctype (kf_return kf)) vres m'.
Proof.
  intros fe ge e le_cil le_cl m cf kf tr le_cil' m' out vres Hval Hnh Hrel Hexec Hres.
  unfold validate_function in Hval.
  destruct (Z.gtb (cf_id cf) 0 && Z.eqb (cf_id cf) (kf_id kf)); [|discriminate].
  destruct (validate_type (cf_return cf) (kf_return kf)) as [[]|] eqn:Hret; [|discriminate].
  destruct (btype_return_ok (cf_return cf)); [|discriminate].
  destruct (validate_var_list (cf_params cf) (kf_params kf)) as [[]|]; [|discriminate].
  destruct (validate_var_list (cf_vars cf) (kf_vars kf)) as [[]|]; [|discriminate].
  destruct (validate_stmt_core nil
              (norm_cil_body (cf_return cf) (cf_body cf))
              (norm_clight_body (kf_body kf))) as [tm'|] eqn:Hb; [|discriminate].
  apply validate_type_eq in Hret.
  destruct (norm_cil_body_sound fe ge e (cf_return cf) (cf_body cf)
              le_cil m tr le_cil' m' out Hexec) as [le_cil1 [out' [Hnorm_cil Hres_iff]]].
  destruct (validate_stmt_core_sound fe ge e le_cil le_cl m nil
              (norm_cil_body (cf_return cf) (cf_body cf))
              (norm_clight_body (kf_body kf)) tm'
              tr le_cil1 m' out' Hb Hnh Hrel Hnorm_cil) as [le_cl' [Hex_norm _]].
  destruct (norm_clight_body_sound fe ge e (kf_body kf) le_cl m tr le_cl' m' out' Hex_norm)
    as [le_cl_orig Hex_orig].
  exists le_cl_orig, out'. split; [exact Hex_orig |].
  rewrite <- Hret. apply Hres_iff. exact Hres.
Qed.

(* ========================================================================= *)
(* 5. Full-Stack C99 UB-Freedom Handoff Theorem                              *)
(* ========================================================================= *)

(* Explicit C99 UB obligations corresponding to Frama-C RTE/Eva/WP gates:
   1. Signed arithmetic overflow (add/sub/mul)
   2. Division / modulo by zero and INT_MIN / -1 (INT64_MIN / -1)
   3. Invalid shift count (< 0 or >= width, and negative LHS for signed shift)
   4. Pointer bounds, alignment, non-NULL / valid block, initialized read
   5. Float-to-int overflow / NaN / Inf *)

Definition c99_int32_in_range (z : Z) : Prop :=
  Int.min_signed <= z <= Int.max_signed.

Definition c99_int64_in_range (z : Z) : Prop :=
  Int64.min_signed <= z <= Int64.max_signed.

Definition c99_binop_ub_free (op : bbinop) (ty1 ty2 : btype) (v1 v2 : val) : Prop :=
  match ty1, ty2, v1, v2 with
  | BTint BI32 BSigned _, BTint BI32 BSigned _, Vint n1, Vint n2 =>
      let z1 := Int.signed n1 in
      let z2 := Int.signed n2 in
      match op with
      | BAdd => c99_int32_in_range (z1 + z2)
      | BSub => c99_int32_in_range (z1 - z2)
      | BMul => c99_int32_in_range (z1 * z2)
      | BDiv | BMod => z2 <> 0 /\ ~(z1 = Int.min_signed /\ z2 = -1)
      | BShl => 0 <= z2 < 32 /\ z1 >= 0 /\ c99_int32_in_range (Z.shiftl z1 z2)
      | BShr => 0 <= z2 < 32 /\ z1 >= 0
      | _ => True
      end
  | BTint BI32 BUnsigned _, BTint BI32 BUnsigned _, Vint _, Vint n2 =>
      let z2 := Int.unsigned n2 in
      match op with
      | BDiv | BMod => z2 <> 0
      | BShl | BShr => 0 <= z2 < 32
      | _ => True
      end
  | BTlong BSigned _, BTlong BSigned _, Vlong n1, Vlong n2 =>
      let z1 := Int64.signed n1 in
      let z2 := Int64.signed n2 in
      match op with
      | BAdd => c99_int64_in_range (z1 + z2)
      | BSub => c99_int64_in_range (z1 - z2)
      | BMul => c99_int64_in_range (z1 * z2)
      | BDiv | BMod => z2 <> 0 /\ ~(z1 = Int64.min_signed /\ z2 = -1)
      | BShl => 0 <= z2 < 64 /\ z1 >= 0 /\ c99_int64_in_range (Z.shiftl z1 z2)
      | BShr => 0 <= z2 < 64 /\ z1 >= 0
      | _ => True
      end
  | BTlong BUnsigned _, BTlong BUnsigned _, Vlong _, Vlong n2 =>
      let z2 := Int64.unsigned n2 in
      match op with
      | BDiv | BMod => z2 <> 0
      | BShl | BShr => 0 <= z2 < 64
      | _ => True
      end
  | _, _, _, _ => False
  end.

Lemma val_of_bool_not_undef : forall b, Val.of_bool b <> Vundef.
Proof. destruct b; discriminate. Qed.

Lemma sem_cast_i32s : forall n m,
  Cop.sem_cast (Vint n) (Ctypes.Tint Ctypes.I32 Ctypes.Signed (to_attr false))
               (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m = Some (Vint n).
Proof.
  intros n m. unfold Cop.sem_cast, Cop.classify_cast. simpl.
  change Archi.ptr64 with true. simpl. reflexivity.
Qed.

Lemma sem_cast_i32u : forall n m,
  Cop.sem_cast (Vint n) (Ctypes.Tint Ctypes.I32 Ctypes.Unsigned (to_attr false))
               (Ctypes.Tint Ctypes.I32 Ctypes.Unsigned Ctypes.noattr) m = Some (Vint n).
Proof.
  intros n m. unfold Cop.sem_cast, Cop.classify_cast. simpl.
  change Archi.ptr64 with true. simpl. reflexivity.
Qed.

Theorem c99_binop_i32s_defined : forall ge op v1 v2 m n1 n2,
  v1 = Vint n1 -> v2 = Vint n2 ->
  c99_binop_ub_free op (BTint BI32 BSigned false) (BTint BI32 BSigned false) v1 v2 ->
  exists v,
    Cop.sem_binary_operation ge (to_clight_binop op)
      v1 (to_ctype (BTint BI32 BSigned false))
      v2 (to_ctype (BTint BI32 BSigned false)) m = Some v /\
    v <> Vundef.
Proof.
  intros ge op v1 v2 m n1 n2 Hv1 Hv2 Hub; subst.
  unfold c99_binop_ub_free in Hub.
  destruct op;
    unfold Cop.sem_binary_operation, to_clight_binop, to_ctype, to_intsize, to_signedness;
    try (unfold Cop.sem_cmp, Cop.sem_binarith; simpl; rewrite !sem_cast_i32s; eexists; split; [reflexivity | apply val_of_bool_not_undef]);
    try (unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_and, Cop.sem_or, Cop.sem_xor,
           Cop.sem_binarith; simpl; rewrite !sem_cast_i32s; eexists; split; [reflexivity | discriminate]).
  - destruct Hub as [Hnz Hmin]; unfold Cop.sem_div, Cop.sem_binarith; simpl; rewrite !sem_cast_i32s;
    destruct (Int.eq n2 Int.zero) eqn:Ez;
    [pose proof (Int.eq_spec n2 Int.zero) as Hs; rewrite Ez in Hs; subst; exfalso; apply Hnz; exact Int.signed_zero |
     destruct (Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone) eqn:Em;
     [apply andb_true_iff in Em; destruct Em as [E1 E2];
      pose proof (Int.eq_spec n1 (Int.repr Int.min_signed)) as Hs1; rewrite E1 in Hs1;
      pose proof (Int.eq_spec n2 Int.mone) as Hs2; rewrite E2 in Hs2;
      subst; exfalso; apply Hmin; split;
      [apply Int.signed_repr; pose proof Int.half_modulus_pos; unfold Int.min_signed, Int.max_signed; lia | exact Int.signed_mone]
     | eexists; split; [reflexivity | discriminate]]].
  - destruct Hub as [Hnz Hmin]; unfold Cop.sem_mod, Cop.sem_binarith; simpl; rewrite !sem_cast_i32s;
    destruct (Int.eq n2 Int.zero) eqn:Ez;
    [pose proof (Int.eq_spec n2 Int.zero) as Hs; rewrite Ez in Hs; subst; exfalso; apply Hnz; exact Int.signed_zero |
     destruct (Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone) eqn:Em;
     [apply andb_true_iff in Em; destruct Em as [E1 E2];
      pose proof (Int.eq_spec n1 (Int.repr Int.min_signed)) as Hs1; rewrite E1 in Hs1;
      pose proof (Int.eq_spec n2 Int.mone) as Hs2; rewrite E2 in Hs2;
      subst; exfalso; apply Hmin; split;
      [apply Int.signed_repr; pose proof Int.half_modulus_pos; unfold Int.min_signed, Int.max_signed; lia | exact Int.signed_mone]
     | eexists; split; [reflexivity | discriminate]]].
  - destruct Hub as [Hr _]; unfold Cop.sem_shl, Cop.sem_shift; simpl;
    destruct (Int.ltu n2 Int.iwordsize) eqn:Elt; [eexists; split; [reflexivity|discriminate]|];
    exfalso; unfold Int.ltu in Elt; destruct (zlt (Int.unsigned n2) (Int.unsigned Int.iwordsize)); [discriminate|];
    pose proof (Int.unsigned_range n2); change (Int.unsigned Int.iwordsize) with 32 in *;
    unfold Int.signed in Hr; destruct (zlt (Int.unsigned n2) Int.half_modulus); lia.
  - destruct Hub as [Hr _]; unfold Cop.sem_shr, Cop.sem_shift; simpl;
    destruct (Int.ltu n2 Int.iwordsize) eqn:Elt; [eexists; split; [reflexivity|discriminate]|];
    exfalso; unfold Int.ltu in Elt; destruct (zlt (Int.unsigned n2) (Int.unsigned Int.iwordsize)); [discriminate|];
    pose proof (Int.unsigned_range n2); change (Int.unsigned Int.iwordsize) with 32 in *;
    unfold Int.signed in Hr; destruct (zlt (Int.unsigned n2) Int.half_modulus); lia.
Qed.

Theorem c99_binop_i32u_defined : forall ge op v1 v2 m n1 n2,
  v1 = Vint n1 -> v2 = Vint n2 ->
  c99_binop_ub_free op (BTint BI32 BUnsigned false) (BTint BI32 BUnsigned false) v1 v2 ->
  exists v,
    Cop.sem_binary_operation ge (to_clight_binop op)
      v1 (to_ctype (BTint BI32 BUnsigned false))
      v2 (to_ctype (BTint BI32 BUnsigned false)) m = Some v /\
    v <> Vundef.
Proof.
  intros ge op v1 v2 m n1 n2 Hv1 Hv2 Hub; subst.
  unfold c99_binop_ub_free in Hub.
  destruct op;
    unfold Cop.sem_binary_operation, to_clight_binop, to_ctype, to_intsize, to_signedness;
    try (unfold Cop.sem_cmp, Cop.sem_binarith; simpl; rewrite !sem_cast_i32u; eexists; split; [reflexivity | apply val_of_bool_not_undef]);
    try (unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_and, Cop.sem_or, Cop.sem_xor,
           Cop.sem_binarith; simpl; rewrite !sem_cast_i32u; eexists; split; [reflexivity | discriminate]).
  - unfold Cop.sem_div, Cop.sem_binarith; simpl; rewrite !sem_cast_i32u;
    destruct (Int.eq n2 Int.zero) eqn:Ez; [|eexists; split; [reflexivity|discriminate]];
    pose proof (Int.eq_spec n2 Int.zero) as Hs; rewrite Ez in Hs; subst; exfalso; apply Hub; exact Int.unsigned_zero.
  - unfold Cop.sem_mod, Cop.sem_binarith; simpl; rewrite !sem_cast_i32u;
    destruct (Int.eq n2 Int.zero) eqn:Ez; [|eexists; split; [reflexivity|discriminate]];
    pose proof (Int.eq_spec n2 Int.zero) as Hs; rewrite Ez in Hs; subst; exfalso; apply Hub; exact Int.unsigned_zero.
  - unfold Cop.sem_shl, Cop.sem_shift; simpl;
    destruct (Int.ltu n2 Int.iwordsize) eqn:Elt; [eexists; split; [reflexivity|discriminate]|];
    exfalso; unfold Int.ltu in Elt; destruct (zlt (Int.unsigned n2) (Int.unsigned Int.iwordsize)); [discriminate|];
    change (Int.unsigned Int.iwordsize) with 32 in *; lia.
  - unfold Cop.sem_shr, Cop.sem_shift; simpl;
    destruct (Int.ltu n2 Int.iwordsize) eqn:Elt; [eexists; split; [reflexivity|discriminate]|];
    exfalso; unfold Int.ltu in Elt; destruct (zlt (Int.unsigned n2) (Int.unsigned Int.iwordsize)); [discriminate|];
    change (Int.unsigned Int.iwordsize) with 32 in *; lia.
Qed.

(* Discharged C99 UB-freedom obligation certificate for a CIL expression *)
Inductive c99_expr_ub_free (ge : Clight.genv) (e : Clight.env) (le : Clight.temp_env) (m : mem)
  : cil_expr -> Prop :=
  | UBF_const_int : forall v ty, c99_expr_ub_free ge e le m (CEConstInt v ty)
  | UBF_const_long : forall v ty, c99_expr_ub_free ge e le m (CEConstLong v ty)
  | UBF_const_f32 : forall b ty, c99_expr_ub_free ge e le m (CEConstFloat32 b ty)
  | UBF_const_f64 : forall b ty, c99_expr_ub_free ge e le m (CEConstFloat64 b ty)
  | UBF_temp : forall tid ty v,
      Maps.PTree.get (pos_of_z tid) le = Some v ->
      v <> Vundef ->
      c99_expr_ub_free ge e le m (CETemp tid ty)
  | UBF_lval : forall ce loc ofs bf v,
      Clight.eval_lvalue ge e le m (cil_to_clight_expr ce) loc ofs bf ->
      Clight.deref_loc (to_ctype (cil_typeof ce)) m loc ofs bf v ->
      v <> Vundef ->
      c99_expr_ub_free ge e le m ce
  | UBF_unop : forall op a ty v1 v,
      c99_expr_ub_free ge e le m a ->
      Clight.eval_expr ge e le m (cil_to_clight_expr a) v1 ->
      Cop.sem_unary_operation (to_clight_unop op) v1 (to_ctype (cil_typeof a)) m = Some v ->
      v <> Vundef ->
      c99_expr_ub_free ge e le m (CEUnop op a ty)
  | UBF_binop : forall op a1 a2 ty v1 v2 v,
      c99_expr_ub_free ge e le m a1 ->
      c99_expr_ub_free ge e le m a2 ->
      Clight.eval_expr ge e le m (cil_to_clight_expr a1) v1 ->
      Clight.eval_expr ge e le m (cil_to_clight_expr a2) v2 ->
      Cop.sem_binary_operation ge (to_clight_binop op) v1 (to_ctype (cil_typeof a1))
        v2 (to_ctype (cil_typeof a2)) m = Some v ->
      v <> Vundef ->
      c99_expr_ub_free ge e le m (CEBinop op a1 a2 ty)
  | UBF_cast : forall a ty v1 v,
      c99_expr_ub_free ge e le m a ->
      Clight.eval_expr ge e le m (cil_to_clight_expr a) v1 ->
      Cop.sem_cast v1 (to_ctype (cil_typeof a)) (to_ctype ty) m = Some v ->
      v <> Vundef ->
      c99_expr_ub_free ge e le m (CECast a ty).

Theorem c99_expr_ub_free_sound : forall ge e le_cil le_cl m tm ce ke,
  c99_expr_ub_free ge e le_cil m ce ->
  validate_expr tm ce ke = VOk tt ->
  temp_env_rel tm le_cil le_cl ->
  exists v,
    Clight.eval_expr ge e le_cl m (to_clight_expr ke) v /\ v <> Vundef.
Proof.
  intros ge e le_cil le_cl m tm ce ke Hub Hval Hrel.
  assert (Hcil : exists v, Clight.eval_expr ge e le_cil m (cil_to_clight_expr ce) v /\ v <> Vundef).
  { induction Hub.
    - exists (Vint (Int.repr v)); split; [constructor | discriminate].
    - exists (Vlong (Int64.repr v)); split; [constructor | discriminate].
    - exists (Vsingle (Float32.of_bits (Int.repr b))); split; [constructor | discriminate].
    - exists (Vfloat (Float.of_bits (Int64.repr b))); split; [constructor | discriminate].
    - exists v; split; [constructor; exact H | exact H0].
    - exists v; split; [eapply eval_Elvalue; [exact H | rewrite cil_to_clight_expr_typeof; exact H0] | exact H1].
    - exists v; split; [eapply eval_Eunop; [exact H | rewrite cil_to_clight_expr_typeof; exact H0] | exact H1].
    - exists v; split; [eapply eval_Ebinop; [exact H | exact H0 | rewrite !cil_to_clight_expr_typeof; exact H1] | exact H2].
    - exists v; split; [eapply eval_Ecast; [exact H | rewrite cil_to_clight_expr_typeof; exact H0] | exact H1]. }
  destruct Hcil as [v [Hev Hdef]].
  exists v; split; [|exact Hdef].
  eapply (proj1 (validate_expr_eval_sound ge e le_cil le_cl m tm ce ke Hval Hrel)); exact Hev.
Qed.

(* Discharged C99 UB-freedom obligation for a CIL program function *)
Definition c99_stmt_ub_free
  (fe : Clight.genv -> Clight.function -> list val -> mem -> Clight.env -> Clight.temp_env -> mem -> Prop)
  (ge : Clight.genv) (e : Clight.env) (le : Clight.temp_env)
  (m : mem) (cs : cil_stmt) : Prop :=
  exists tr le' m' out,
    ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt cs) tr le' m' out.

Theorem full_stack_ub_freedom_handoff : forall cp kp cf kf fe ge e le_cil le_cl m,
  validate_program cp kp = VOk tt ->
  In (cf, kf) (combine (cp_functions cp) (kp_functions kp)) ->
  no_hoisted_set (norm_cil_body (cf_return cf) (cf_body cf)) (norm_clight_body (kf_body kf)) ->
  temp_env_rel nil le_cil le_cl ->
  c99_stmt_ub_free fe ge e le_cil m (cf_body cf) ->
  exists tr le_cl' m' out,
    ClightBigstep.exec_stmt fe ge e le_cl m (to_clight_stmt (kf_body kf)) tr le_cl' m' out.
Proof.
  intros cp kp cf kf fe ge e le_cil le_cl m Hprog Hin Hnh Hrel Hub.
  unfold validate_program in Hprog.
  destruct (check_machdep (cp_machdep cp) (kp_target kp)) as [[]|]; [|discriminate].
  destruct (check_composite_env_list (cp_composites cp) (kp_composites kp)) as [[]|]; [|discriminate].
  destruct (validate_composites_complete (cp_composites cp)) as [[]|]; [|discriminate].
  destruct (validate_globals_checked (cc_ptr64 (kp_target kp)) (cp_machdep cp)
              (cp_composites cp) (cp_globals cp) (kp_globals kp)) as [[]|]; [|discriminate].
  destruct (validate_functions (cp_functions cp) (kp_functions kp)) as [[]|] eqn:Hfs; [|discriminate].
  assert (Hvf : validate_function cf kf = VOk tt).
  { clear - Hfs Hin.
    revert Hin Hfs.
    generalize (cp_functions cp) as l1, (kp_functions kp) as l2.
    induction l1 as [|a1 t1 IH]; intros l2 Hin Hfs; destruct l2 as [|a2 t2]; simpl in *;
      try contradiction; try discriminate.
    destruct (validate_function a1 a2) as [[]|] eqn:Hhd; [|discriminate].
    destruct Hin as [Heq | Htl].
    - inversion Heq; subst. exact Hhd.
    - eapply IH; eassumption. }
  destruct Hub as [tr [le_cil' [m' [out Hexec]]]].
  unfold validate_function in Hvf.
  destruct (Z.gtb (cf_id cf) 0 && Z.eqb (cf_id cf) (kf_id kf)); [|discriminate].
  destruct (validate_type (cf_return cf) (kf_return kf)) as [[]|]; [|discriminate].
  destruct (btype_return_ok (cf_return cf)); [|discriminate].
  destruct (validate_var_list (cf_params cf) (kf_params kf)) as [[]|]; [|discriminate].
  destruct (validate_var_list (cf_vars cf) (kf_vars kf)) as [[]|]; [|discriminate].
  destruct (validate_stmt_core nil
              (norm_cil_body (cf_return cf) (cf_body cf))
              (norm_clight_body (kf_body kf))) as [tm'|] eqn:Hb; [|discriminate].
  destruct (norm_cil_body_sound fe ge e (cf_return cf) (cf_body cf)
              le_cil m tr le_cil' m' out Hexec) as [le_cil1 [out' [Hnorm_cil _]]].
  destruct (validate_stmt_core_sound fe ge e le_cil le_cl m nil
              (norm_cil_body (cf_return cf) (cf_body cf))
              (norm_clight_body (kf_body kf)) tm'
              tr le_cil1 m' out' Hb Hnh Hrel Hnorm_cil) as [le_cl' [Hex_norm _]].
  destruct (norm_clight_body_sound fe ge e (kf_body kf) le_cl m tr le_cl' m' out' Hex_norm)
    as [le_cl_orig Hex_orig].
  exists tr, le_cl_orig, m', out'. exact Hex_orig.
Qed.
