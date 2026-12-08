From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From SpecializedPluginsVerified Require Import SpBase SpAorai.
Import ListNotations.
Open Scope Z_scope.

(** * SpAoraiProof: End-to-end simplification and instrumentation proofs for Aorai.

    Complements [SpAorai.v] with the full semantic equivalence proof of
    DNF guard simplification ([aorai_positive_call_ret_sound],
    [aorai_simplify_clauses_sound], [aorai_simplify_cond_equiv]) and the
    deterministic automaton instrumentation soundness theorem
    ([aorai_instrumentation_sound], [aorai_spec_off_trace_sound]). *)

(** ** Part 1: Guard simplification semantic equivalence (SP-01, SP-02, SP-03) *)

Lemma option_z_eqb_eq : forall o1 o2,
  option_z_eqb o1 o2 = true <-> o1 = o2.
Proof.
  intros [x | ] [y | ]; simpl;
    try (split; intro H; [reflexivity | reflexivity]);
    try (split; intro H; discriminate).
  rewrite Z.eqb_eq. split; intro H; [subst; reflexivity | inversion H; reflexivity].
Qed.

Lemma aorai_lit_eqb_eq : forall l1 l2,
  aorai_lit_eqb l1 l2 = true <-> l1 = l2.
Proof.
  intros l1 l2. destruct l1, l2; simpl;
    try (split; intro H; discriminate).
  - rewrite andb_true_iff, Z.eqb_eq, option_z_eqb_eq.
    split; [intros [H1 H2]; subst; reflexivity | intro H; inversion H; auto].
  - rewrite andb_true_iff, Z.eqb_eq, option_z_eqb_eq.
    split; [intros [H1 H2]; subst; reflexivity | intro H; inversion H; auto].
  - rewrite Z.eqb_eq. split; [intro H; subst; reflexivity | intro H; inversion H; auto].
  - rewrite Z.eqb_eq. split; [intro H; subst; reflexivity | intro H; inversion H; auto].
  - rewrite !andb_true_iff, rel_op_eqb_eq, !aorai_term_eqb_eq.
    split; [intros [[H1 H2] H3]; subst; reflexivity | intro H; inversion H; auto].
Qed.

Lemma aorai_clause_eqb_eq : forall c1 c2,
  aorai_clause_eqb c1 c2 = true <-> c1 = c2.
Proof.
  induction c1 as [| l1 tl1 IH]; destruct c2 as [| l2 tl2]; simpl;
    try (split; intro H; reflexivity);
    try (split; intro H; discriminate).
  rewrite andb_true_iff, aorai_lit_eqb_eq, IH.
  split; [intros [H1 H2]; subst; reflexivity | intro H; inversion H; auto].
Qed.

Lemma eval_aorai_lit_neg : forall ev s l,
  eval_aorai_lit ev s (aorai_neg_lit l) = negb (eval_aorai_lit ev s l).
Proof.
  intros ev s l. destruct l as [kf [b | ] | kf [b | ] | kf | kf | r t1 t2]; simpl;
    try reflexivity; try rewrite negb_involutive; try reflexivity.
  apply eval_rel_neg.
Qed.

Lemma eval_aorai_clause_app : forall ev s c1 c2,
  eval_aorai_clause ev s (c1 ++ c2) =
  eval_aorai_clause ev s c1 && eval_aorai_clause ev s c2.
Proof.
  intros ev s c1 c2. induction c1 as [| l tl IH]; simpl.
  - reflexivity.
  - rewrite IH, andb_assoc. reflexivity.
Qed.

Lemma eval_aorai_dnf_app : forall ev s d1 d2,
  eval_aorai_dnf ev s (d1 ++ d2) =
  eval_aorai_dnf ev s d1 || eval_aorai_dnf ev s d2.
Proof.
  intros ev s d1 d2. induction d1 as [| cl tl IH]; simpl.
  - reflexivity.
  - rewrite IH, orb_assoc. reflexivity.
Qed.

Lemma eval_dnf_and_clause : forall ev s cl d,
  eval_aorai_dnf ev s (dnf_and_clause cl d) =
  eval_aorai_clause ev s cl && eval_aorai_dnf ev s d.
Proof.
  intros ev s cl d. induction d as [| c2 tl IH]; simpl.
  - rewrite andb_false_r. reflexivity.
  - rewrite eval_aorai_clause_app, IH, andb_orb_distrib_r. reflexivity.
Qed.

Lemma eval_dnf_and : forall ev s d1 d2,
  eval_aorai_dnf ev s (dnf_and d1 d2) =
  eval_aorai_dnf ev s d1 && eval_aorai_dnf ev s d2.
Proof.
  intros ev s d1 d2. induction d1 as [| c1 tl IH]; simpl.
  - reflexivity.
  - rewrite eval_aorai_dnf_app, eval_dnf_and_clause, IH, andb_orb_distrib_l. reflexivity.
Qed.

Lemma eval_aorai_to_dnf_pol : forall c pol ev s,
  eval_aorai_dnf ev s (aorai_to_dnf_pol pol c) =
  if pol then eval_aorai_cond ev s c else negb (eval_aorai_cond ev s c).
Proof.
  induction c as [ | | kf [b | ] | kf | r t1 t2 | c1 IH1 | c1 IH1 c2 IH2 | c1 IH1 c2 IH2];
    intros pol ev s; destruct pol; simpl;
    try reflexivity;
    try (rewrite andb_true_r, orb_false_r; reflexivity).
  - rewrite andb_true_r, orb_false_r, eval_rel_neg. reflexivity.
  - rewrite IH1. reflexivity.
  - rewrite IH1, negb_involutive. reflexivity.
  - rewrite eval_dnf_and, IH1, IH2. reflexivity.
  - rewrite eval_aorai_dnf_app, IH1, IH2, negb_andb. reflexivity.
  - rewrite eval_aorai_dnf_app, IH1, IH2. reflexivity.
  - rewrite eval_dnf_and, IH1, IH2, negb_orb. reflexivity.
Qed.

Lemma eval_pos_ev_to_lits : forall ev s p,
  eval_aorai_clause ev s (pos_ev_to_lits p) = eval_pos_ev ev p.
Proof.
  intros ev s [ | kf [| b bs] | kf]; simpl.
  - reflexivity.
  - destruct ev as [kf' act | kf']; simpl; [rewrite !andb_true_r; reflexivity | reflexivity].
  - destruct ev as [kf' act | kf']; simpl; [| reflexivity].
    destruct (Z.eqb kf kf') eqn:Hkf; simpl; [| reflexivity].
    f_equal. induction bs as [| x tl IH]; simpl; [reflexivity |].
    rewrite Hkf. simpl. f_equal. exact IH.
  - destruct ev; simpl; [reflexivity | rewrite andb_true_r; reflexivity].
Qed.

Fixpoint eval_pos_lits (ev : aorai_event) (cl : aorai_clause) : bool :=
  match cl with
  | [] => true
  | (LitCall _ _ as l) :: tl | (LitRet _ as l) :: tl =>
      eval_aorai_lit ev (fun _ => 0) l && eval_pos_lits ev tl
  | _ :: tl => eval_pos_lits ev tl
  end.

Fixpoint eval_non_pos_lits (ev : aorai_event) (s : store) (cl : aorai_clause) : bool :=
  match cl with
  | [] => true
  | LitCall _ _ :: tl | LitRet _ :: tl => eval_non_pos_lits ev s tl
  | l :: tl => eval_aorai_lit ev s l && eval_non_pos_lits ev s tl
  end.

Lemma eval_clause_split : forall ev s cl,
  eval_aorai_clause ev s cl = eval_pos_lits ev cl && eval_non_pos_lits ev s cl.
Proof.
  intros ev s cl. induction cl as [| l tl IH]; simpl; [reflexivity |].
  destruct l as [kf [b | ] | kf [b | ] | kf | kf | r t1 t2]; simpl;
    rewrite IH;
    try (rewrite andb_assoc; reflexivity);
    try (rewrite !andb_assoc; f_equal; apply andb_comm).
Qed.

Lemma z_subset_add : forall b bs act,
  z_subset (z_add b bs) act = z_mem b act && z_subset bs act.
Proof.
  intros b bs act. unfold z_add. destruct (z_mem b bs) eqn:Hb.
  - destruct (z_subset bs act) eqn:Hsub; [| rewrite andb_false_r; reflexivity].
    rewrite z_subset_spec in Hsub. rewrite (Hsub b Hb). reflexivity.
  - simpl. reflexivity.
Qed.

Lemma collect_pos_ev_sound : forall cl acc ev,
  match collect_pos_ev acc cl with
  | None => eval_pos_ev ev acc && eval_pos_lits ev cl = false
  | Some p => eval_pos_ev ev p = eval_pos_ev ev acc && eval_pos_lits ev cl
  end.
Proof.
  induction cl as [| l tl IH]; intros acc ev; simpl.
  - rewrite andb_true_r. reflexivity.
  - destruct l as [kf [b | ] | kf b | kf | kf | r t1 t2]; simpl; try apply IH.
    + destruct acc as [| kf' bs | kf']; simpl.
      * specialize (IH (PEvCall kf [b]) ev).
        destruct (collect_pos_ev (PEvCall kf [b]) tl);
          destruct ev as [k act | k]; simpl in *;
          try rewrite !andb_true_r in *; exact IH.
      * destruct (Z.eqb kf kf') eqn:Hkk.
        -- apply Z.eqb_eq in Hkk. subst.
           specialize (IH (PEvCall kf' (z_add b bs)) ev).
           assert (Heq : eval_pos_ev ev (PEvCall kf' (z_add b bs)) =
                         eval_pos_ev ev (PEvCall kf' bs) &&
                         (match ev with EvCall k act => (kf' =? k) && z_mem b act | EvRet _ => false end)).
           { destruct ev as [k act | k]; simpl; [| reflexivity].
             rewrite z_subset_add. destruct (kf' =? k); simpl;
               [apply andb_comm | reflexivity]. }
           destruct (collect_pos_ev (PEvCall kf' (z_add b bs)) tl);
             [rewrite IH, Heq, <- andb_assoc; reflexivity |
              rewrite Heq, <- andb_assoc in IH; simpl in IH; exact IH].
        -- destruct ev as [k act | k]; simpl; [| reflexivity].
           destruct (kf' =? k) eqn:H1; simpl; [| reflexivity].
           apply Z.eqb_eq in H1. subst. rewrite Hkk. simpl. rewrite andb_false_r. reflexivity.
      * destruct ev; simpl; [reflexivity | rewrite andb_false_r; reflexivity].
    + destruct acc as [| kf' bs | kf']; simpl.
      * specialize (IH (PEvCall kf []) ev).
        destruct (collect_pos_ev (PEvCall kf []) tl);
          destruct ev as [k act | k]; simpl in *;
          try rewrite !andb_true_r in *; exact IH.
      * destruct (Z.eqb kf kf') eqn:Hkk.
        -- apply Z.eqb_eq in Hkk. subst.
           specialize (IH (PEvCall kf' bs) ev).
           assert (Heq : eval_pos_ev ev (PEvCall kf' bs) =
                         eval_pos_ev ev (PEvCall kf' bs) &&
                         (match ev with EvCall k _ => kf' =? k | EvRet _ => false end)).
           { destruct ev as [k act | k]; simpl; [| reflexivity].
             destruct (kf' =? k); simpl; [rewrite andb_true_r; reflexivity | reflexivity]. }
           destruct (collect_pos_ev (PEvCall kf' bs) tl);
             [rewrite IH, Heq, <- andb_assoc; reflexivity |
              rewrite Heq, <- andb_assoc in IH; simpl in IH; exact IH].
        -- destruct ev as [k act | k]; simpl; [| reflexivity].
           destruct (kf' =? k) eqn:H1; simpl; [| reflexivity].
           apply Z.eqb_eq in H1. subst. rewrite Hkk. simpl. rewrite andb_false_r. reflexivity.
      * destruct ev; simpl; [reflexivity | rewrite andb_false_r; reflexivity].
    + destruct acc as [| kf' bs | kf']; simpl.
      * specialize (IH (PEvRet kf) ev).
        destruct (collect_pos_ev (PEvRet kf) tl); exact IH.
      * destruct ev; simpl; [rewrite andb_false_r; reflexivity | reflexivity].
      * destruct (Z.eqb kf kf') eqn:Hkk.
        -- apply Z.eqb_eq in Hkk. subst.
           specialize (IH (PEvRet kf') ev).
           assert (Heq : eval_pos_ev ev (PEvRet kf') =
                         eval_pos_ev ev (PEvRet kf') &&
                         (match ev with EvCall _ _ => false | EvRet k => kf' =? k end)).
           { destruct ev as [k act | k]; simpl; [reflexivity |].
             destruct (kf' =? k); reflexivity. }
           destruct (collect_pos_ev (PEvRet kf') tl);
             [rewrite IH, Heq, <- andb_assoc; reflexivity |
              rewrite Heq, <- andb_assoc in IH; simpl in IH; exact IH].
        -- destruct ev as [k act | k]; simpl; [reflexivity |].
           destruct (kf' =? k) eqn:H1; simpl; [| reflexivity].
           apply Z.eqb_eq in H1. subst. rewrite Hkk. simpl. reflexivity.
Qed.

Lemma filter_non_pos_lits_sound : forall cl p ev s,
  eval_pos_ev ev p = true ->
  match filter_non_pos_lits p cl with
  | None => eval_non_pos_lits ev s cl = false
  | Some rest => eval_aorai_clause ev s rest = eval_non_pos_lits ev s cl
  end.
Proof.
  induction cl as [| l tl IH]; intros p ev s Hp; simpl; [reflexivity |].
  specialize (IH p ev s Hp).
  destruct l as [kf b | kf [b | ] | kf | kf | r t1 t2]; simpl; try exact IH.
  - destruct p as [| kf' bs | kf']; simpl in *.
    + destruct (filter_non_pos_lits PEvNone tl) as [rest | ]; simpl;
        [rewrite IH; reflexivity | rewrite IH, andb_false_r; reflexivity].
    + destruct ev as [k act | k]; [| discriminate].
      rewrite andb_true_iff, Z.eqb_eq, z_subset_spec in Hp.
      destruct Hp as [Hk Hsub]. subst. simpl.
      destruct (Z.eqb kf k) eqn:Hkf.
      * destruct (z_mem b bs) eqn:Hmem.
        -- rewrite (Hsub b Hmem). reflexivity.
        -- destruct (filter_non_pos_lits (PEvCall k bs) tl) as [rest | ]; simpl;
             [rewrite Hkf, IH; reflexivity | rewrite IH, andb_false_r; reflexivity].
      * simpl. exact IH.
    + destruct ev as [k act | k]; [discriminate |]. simpl. exact IH.
  - destruct p as [| kf' bs | kf']; simpl in *.
    + destruct (filter_non_pos_lits PEvNone tl) as [rest | ]; simpl;
        [rewrite IH; reflexivity | rewrite IH, andb_false_r; reflexivity].
    + destruct ev as [k act | k]; [| discriminate].
      rewrite andb_true_iff, Z.eqb_eq in Hp. destruct Hp as [Hk _]. subst. simpl.
      destruct (Z.eqb kf k) eqn:Hkf; [reflexivity | simpl; exact IH].
    + destruct ev as [k act | k]; [discriminate |]. simpl. exact IH.
  - destruct p as [| kf' bs | kf']; simpl in *.
    + destruct (filter_non_pos_lits PEvNone tl) as [rest | ]; simpl;
        [rewrite IH; reflexivity | rewrite IH, andb_false_r; reflexivity].
    + destruct ev as [k act | k]; [| discriminate]. simpl. exact IH.
    + destruct ev as [k act | k]; [discriminate |].
      apply Z.eqb_eq in Hp. subst. simpl.
      destruct (Z.eqb kf k) eqn:Hkf; [reflexivity | simpl; exact IH].
  - destruct (filter_non_pos_lits p tl) as [rest | ]; simpl;
      [rewrite IH; reflexivity | rewrite IH, andb_false_r; reflexivity].
Qed.

Theorem aorai_positive_call_ret_sound : forall ev s cl,
  match aorai_positive_call_ret cl with
  | None => eval_aorai_clause ev s cl = false
  | Some cl' => eval_aorai_clause ev s cl' = eval_aorai_clause ev s cl
  end.
Proof.
  intros ev s cl. unfold aorai_positive_call_ret.
  pose proof (collect_pos_ev_sound cl PEvNone ev) as Hcol.
  rewrite eval_clause_split.
  destruct (collect_pos_ev PEvNone cl) as [p | ].
  - simpl in Hcol.
    destruct (eval_pos_ev ev p) eqn:Hp.
    + pose proof (filter_non_pos_lits_sound cl p ev s Hp) as Hfil.
      destruct (filter_non_pos_lits p cl) as [rest | ].
      * rewrite eval_aorai_clause_app, eval_pos_ev_to_lits, <- Hcol, Hp, Hfil.
        reflexivity.
      * rewrite Hfil, andb_false_r. reflexivity.
    + destruct (filter_non_pos_lits p cl) as [rest | ].
      * rewrite eval_aorai_clause_app, eval_pos_ev_to_lits, <- Hcol, Hp.
        reflexivity.
      * rewrite <- Hcol. reflexivity.
  - simpl in Hcol. rewrite Hcol. reflexivity.
Qed.

Lemma lit_contradicts_rel_sound : forall ev s a cl,
  lit_contradicts_rel a cl = true ->
  eval_rel_atom s a && eval_aorai_clause ev s cl = false.
Proof.
  intros ev s a cl. induction cl as [| l tl IH]; simpl; [intro H; discriminate |].
  destruct l as [kf b | kf b | kf | kf | r t1 t2]; simpl; intro H.
  - rewrite andb_assoc, (andb_comm (eval_rel_atom s a)), <- andb_assoc, (IH H), andb_false_r. reflexivity.
  - rewrite andb_assoc, (andb_comm (eval_rel_atom s a)), <- andb_assoc, (IH H), andb_false_r. reflexivity.
  - rewrite andb_assoc, (andb_comm (eval_rel_atom s a)), <- andb_assoc, (IH H), andb_false_r. reflexivity.
  - rewrite andb_assoc, (andb_comm (eval_rel_atom s a)), <- andb_assoc, (IH H), andb_false_r. reflexivity.
  - rewrite orb_true_iff in H. destruct H as [Hc | Htl].
    + rewrite andb_assoc.
      pose proof (aorai_contradict_rel_sound s a (r, t1, t2) Hc) as H0.
      simpl in H0. rewrite H0. reflexivity.
    + rewrite andb_assoc, (andb_comm (eval_rel_atom s a)), <- andb_assoc, (IH Htl), andb_false_r. reflexivity.
Qed.

Lemma aorai_clause_has_rel_contra_sound : forall ev s cl,
  aorai_clause_has_rel_contra cl = true ->
  eval_aorai_clause ev s cl = false.
Proof.
  intros ev s cl. induction cl as [| l tl IH]; simpl; [intro H; discriminate |].
  destruct l as [kf b | kf b | kf | kf | r t1 t2]; simpl; intro H.
  - rewrite (IH H), andb_false_r. reflexivity.
  - rewrite (IH H), andb_false_r. reflexivity.
  - rewrite (IH H), andb_false_r. reflexivity.
  - rewrite (IH H), andb_false_r. reflexivity.
  - rewrite orb_true_iff in H. destruct H as [Hc | Htl].
    + exact (lit_contradicts_rel_sound ev s (r, t1, t2) tl Hc).
    + rewrite (IH Htl), andb_false_r. reflexivity.
Qed.

Lemma aorai_simplify_clause_sound : forall ev s cl,
  match aorai_simplify_clause cl with
  | None => eval_aorai_clause ev s cl = false
  | Some cl' => eval_aorai_clause ev s cl' = eval_aorai_clause ev s cl
  end.
Proof.
  intros ev s cl. unfold aorai_simplify_clause.
  pose proof (aorai_positive_call_ret_sound ev s cl) as Hp.
  destruct (aorai_positive_call_ret cl) as [cl1 | ]; [| exact Hp].
  destruct (aorai_clause_has_rel_contra cl1) eqn:Hc.
  - rewrite <- Hp. apply aorai_clause_has_rel_contra_sound. exact Hc.
  - exact Hp.
Qed.

Lemma eval_aorai_dnf_in_true : forall ev s cl d,
  In cl d ->
  eval_aorai_clause ev s cl = true ->
  eval_aorai_dnf ev s d = true.
Proof.
  intros ev s cl d Hin Hcl. induction d as [| c tl IH]; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + subst. rewrite Hcl. reflexivity.
    + rewrite (IH Hin), orb_true_r. reflexivity.
Qed.

Lemma aorai_simplify_clauses_acc_sound : forall d acc ev s,
  eval_aorai_dnf ev s (aorai_simplify_clauses_acc acc d) =
  eval_aorai_dnf ev s acc || eval_aorai_dnf ev s d.
Proof.
  induction d as [| cl tl IH]; intros acc ev s; cbn [aorai_simplify_clauses_acc eval_aorai_dnf].
  - rewrite orb_false_r. reflexivity.
  - pose proof (aorai_simplify_clause_sound ev s cl) as Hsc.
    destruct (aorai_simplify_clause cl) as [cl' | ].
    + destruct cl' as [| l1 [| l2 rest]].
      * simpl in *. rewrite <- Hsc. rewrite orb_true_r. reflexivity.
      * destruct (existsb (aorai_clause_eqb [aorai_neg_lit l1]) acc) eqn:Hex.
        -- rewrite existsb_exists in Hex.
           destruct Hex as [c [Hin Hceq]].
           rewrite aorai_clause_eqb_eq in Hceq. subst.
           simpl in *. rewrite <- Hsc. simpl. rewrite andb_true_r.
           destruct (eval_aorai_lit ev s l1) eqn:Hl1.
           ++ rewrite orb_true_r. reflexivity.
           ++ assert (Hneg : eval_aorai_clause ev s [aorai_neg_lit l1] = true).
              { simpl. rewrite eval_aorai_lit_neg, Hl1. reflexivity. }
              rewrite (eval_aorai_dnf_in_true ev s _ acc Hin Hneg). reflexivity.
        -- rewrite IH. simpl in *. rewrite <- Hsc.
           rewrite !orb_assoc. f_equal. apply orb_comm.
      * rewrite IH. simpl in *. rewrite <- Hsc.
        rewrite !orb_assoc. f_equal. apply orb_comm.
    + rewrite IH, Hsc. reflexivity.
Qed.

Theorem aorai_simplify_clauses_sound : forall ev s d,
  eval_aorai_dnf ev s (aorai_simplify_clauses d) = eval_aorai_dnf ev s d.
Proof.
  intros ev s d. unfold aorai_simplify_clauses.
  rewrite aorai_simplify_clauses_acc_sound. reflexivity.
Qed.

Lemma eval_aorai_cond_of_lit : forall ev s l,
  eval_aorai_cond ev s (aorai_cond_of_lit l) = eval_aorai_lit ev s l.
Proof.
  intros ev s [kf [b | ] | kf [b | ] | kf | kf | r t1 t2]; reflexivity.
Qed.

Lemma eval_aorai_cond_of_clause : forall ev s cl,
  eval_aorai_cond ev s (aorai_cond_of_clause cl) = eval_aorai_clause ev s cl.
Proof.
  intros ev s cl. induction cl as [| l tl IH]; [reflexivity |].
  destruct tl as [| l2 tl2].
  - simpl. rewrite eval_aorai_cond_of_lit, andb_true_r. reflexivity.
  - change (aorai_cond_of_clause (l :: l2 :: tl2))
      with (ACAnd (aorai_cond_of_lit l) (aorai_cond_of_clause (l2 :: tl2))).
    change (eval_aorai_cond ev s (ACAnd (aorai_cond_of_lit l) (aorai_cond_of_clause (l2 :: tl2))))
      with (eval_aorai_cond ev s (aorai_cond_of_lit l) && eval_aorai_cond ev s (aorai_cond_of_clause (l2 :: tl2))).
    rewrite eval_aorai_cond_of_lit, IH. reflexivity.
Qed.

Lemma eval_aorai_cond_of_dnf : forall ev s d,
  eval_aorai_cond ev s (aorai_cond_of_dnf d) = eval_aorai_dnf ev s d.
Proof.
  intros ev s d. induction d as [| cl tl IH]; [reflexivity |].
  destruct tl as [| cl2 tl2].
  - simpl. rewrite eval_aorai_cond_of_clause, orb_false_r. reflexivity.
  - change (aorai_cond_of_dnf (cl :: cl2 :: tl2))
      with (ACOr (aorai_cond_of_clause cl) (aorai_cond_of_dnf (cl2 :: tl2))).
    change (eval_aorai_cond ev s (ACOr (aorai_cond_of_clause cl) (aorai_cond_of_dnf (cl2 :: tl2))))
      with (eval_aorai_cond ev s (aorai_cond_of_clause cl) || eval_aorai_cond ev s (aorai_cond_of_dnf (cl2 :: tl2))).
    rewrite eval_aorai_cond_of_clause, IH. reflexivity.
Qed.

Theorem aorai_simplify_cond_equiv : forall ev s c,
  eval_aorai_cond ev s (aorai_simplify_cond c) = eval_aorai_cond ev s c.
Proof.
  intros ev s c. unfold aorai_simplify_cond, aorai_to_dnf.
  rewrite eval_aorai_cond_of_dnf, aorai_simplify_clauses_sound, eval_aorai_to_dnf_pol.
  reflexivity.
Qed.

(** ** Part 2: Automaton instrumentation & non-interference proofs (SP-09) *)

Lemma eval_aorai_term_agree : forall s1 s2 t,
  agree_on (aorai_term_vars t) s1 s2 ->
  eval_aorai_term s1 t = eval_aorai_term s2 t.
Proof.
  intros s1 s2 t. induction t as [n | x | t1 IH1 t2 IH2 | t1 IH1 t2 IH2];
    intro Hag; simpl in *.
  - reflexivity.
  - apply Hag. simpl. rewrite Z.eqb_refl. reflexivity.
  - f_equal.
    + apply IH1. eapply agree_on_union_l; exact Hag.
    + apply IH2. eapply agree_on_union_r; exact Hag.
  - f_equal.
    + apply IH1. eapply agree_on_union_l; exact Hag.
    + apply IH2. eapply agree_on_union_r; exact Hag.
Qed.

Lemma exec_aorai_actions_frame : forall acts s x,
  z_mem x (action_written_locs acts) = false ->
  exec_aorai_actions s acts x = s x.
Proof.
  induction acts as [| a tl IH]; intros s x Hnm; simpl in *; [reflexivity |].
  rewrite z_mem_add, orb_false_iff in Hnm. destruct Hnm as [Hne Htl].
  rewrite (IH _ x Htl). unfold exec_aorai_action.
  apply store_upd_neq. intro Heq. subst. rewrite Z.eqb_refl in Hne. discriminate.
Qed.

Lemma exec_aorai_actions_agree : forall acts s1 s2 z,
  z_subset (action_read_locs acts) z = true ->
  agree_on z s1 s2 ->
  agree_on (z_union z (action_written_locs acts))
           (exec_aorai_actions s1 acts)
           (exec_aorai_actions s2 acts).
Proof.
  induction acts as [| a tl IH]; intros s1 s2 z Hsub Hag; simpl in *.
  - intros x Hx. rewrite z_mem_union, orb_false_r in Hx. apply Hag. exact Hx.
  - assert (Ha_eq : eval_aorai_term s1 (act_rhs a) = eval_aorai_term s2 (act_rhs a)).
    { apply eval_aorai_term_agree. eapply agree_on_subset; [| exact Hag].
      eapply z_subset_trans; [apply z_subset_union_l | exact Hsub]. }
    assert (Hstep : agree_on (z_add (act_var a) z)
                      (exec_aorai_action s1 a) (exec_aorai_action s2 a)).
    { intros y Hy. rewrite z_mem_add, orb_true_iff in Hy.
      unfold exec_aorai_action, store_upd.
      destruct (Z.eqb y (act_var a)) eqn:Hyv.
      - exact Ha_eq.
      - destruct Hy as [Hcontra | Hyz]; [rewrite Hcontra in Hyv; discriminate |].
        apply Hag. exact Hyz. }
    assert (Hsub_tl : z_subset (action_read_locs tl) (z_add (act_var a) z) = true).
    { rewrite z_subset_spec in *. intros y Hy.
      rewrite z_mem_add. rewrite Hsub; [rewrite orb_true_r; reflexivity |].
      rewrite z_mem_union, Hy, orb_true_r. reflexivity. }
    pose proof (IH _ _ _ Hsub_tl Hstep) as Hres.
    eapply agree_on_subset; [| exact Hres].
    rewrite z_subset_spec. intros y Hy.
    rewrite z_mem_union, z_mem_add in Hy.
    rewrite z_mem_union, z_mem_add.
    destruct (z_mem y z); simpl in *; [rewrite orb_true_r; reflexivity |].
    destruct (y =? act_var a); simpl in *; [reflexivity | exact Hy].
Qed.

Lemma eval_aorai_cond_agree : forall bhv_tbl ev s1 s2 c,
  agree_on (aorai_cond_read_locs bhv_tbl c) s1 s2 ->
  eval_aorai_cond ev s1 c = eval_aorai_cond ev s2 c.
Proof.
  intros bhv_tbl ev s1 s2 c.
  induction c as [ | | kf [b | ] | kf | r t1 t2 | c1 IH1 | c1 IH1 c2 IH2 | c1 IH1 c2 IH2];
    intro Hag; simpl in *; try reflexivity.
  - rewrite (eval_aorai_term_agree s1 s2 t1 (agree_on_union_l _ _ _ _ Hag)).
    rewrite (eval_aorai_term_agree s1 s2 t2 (agree_on_union_r _ _ _ _ Hag)).
    reflexivity.
  - f_equal. apply IH1. exact Hag.
  - f_equal.
    + apply IH1. eapply agree_on_union_l; exact Hag.
    + apply IH2. eapply agree_on_union_r; exact Hag.
  - f_equal.
    + apply IH1. eapply agree_on_union_l; exact Hag.
    + apply IH2. eapply agree_on_union_r; exact Hag.
Qed.

Lemma shift_history_frame : forall hlocs incoming s x,
  z_mem x hlocs = false ->
  shift_history hlocs incoming s x = s x.
Proof.
  induction hlocs as [| h tl IH]; intros incoming s x Hnm; simpl in *; [reflexivity |].
  rewrite orb_false_iff in Hnm. destruct Hnm as [Hne Htl].
  rewrite (IH (s h) _ x Htl).
  apply store_upd_neq. intro Heq. subst. rewrite Z.eqb_refl in Hne. discriminate.
Qed.

Lemma shift_history_agree : forall hlocs incoming s1 s2 z,
  z_subset hlocs z = true ->
  agree_on z s1 s2 ->
  agree_on z (shift_history hlocs incoming s1) (shift_history hlocs incoming s2).
Proof.
  induction hlocs as [| h tl IH]; intros incoming s1 s2 z Hsub Hag; simpl in *.
  - exact Hag.
  - rewrite andb_true_iff in Hsub. destruct Hsub as [Hh Htl].
    assert (Hprev : s1 h = s2 h) by (apply Hag; exact Hh).
    rewrite Hprev. apply IH; [exact Htl |].
    intros y Hy. unfold store_upd. destruct (Z.eqb y h); [reflexivity | apply Hag; exact Hy].
Qed.

Lemma find_enabled_trans_filter_reach : forall trs eff st ev s,
  z_mem st eff = true ->
  find_enabled_trans (filter_reach_trans eff trs) st ev s =
  find_enabled_trans trs st ev s.
Proof.
  induction trs as [| tr tl IH]; intros eff st ev s Hst; simpl; [reflexivity |].
  destruct (z_mem (tr_src tr) eff) eqn:Hmem; simpl.
  - destruct (Z.eqb (tr_src tr) st && eval_aorai_cond ev s (tr_guard tr));
      [reflexivity | apply IH; exact Hst].
  - destruct (Z.eqb (tr_src tr) st) eqn:Heq.
    + apply Z.eqb_eq in Heq. subst. rewrite Hst in Hmem. discriminate.
    + simpl. apply IH. exact Hst.
Qed.

Lemma find_enabled_trans_in : forall trs st ev s tr,
  find_enabled_trans trs st ev s = Some tr ->
  In tr trs /\ tr_src tr = st /\ eval_aorai_cond ev s (tr_guard tr) = true.
Proof.
  induction trs as [| t tl IH]; intros st ev s tr H; simpl in *; [discriminate |].
  destruct (Z.eqb (tr_src t) st && eval_aorai_cond ev s (tr_guard t)) eqn:Hcond.
  - inversion H; subst. rewrite andb_true_iff, Z.eqb_eq in Hcond.
    destruct Hcond as [H1 H2]. repeat split; [left; reflexivity | exact H1 | exact H2].
  - apply IH in H. destruct H as [Hin [H1 H2]].
    repeat split; [right; exact Hin | exact H1 | exact H2].
Qed.

Lemma in_trans_writes_subset : forall trs tr,
  In tr trs ->
  z_subset (action_written_locs (tr_actions tr))
           (fold_right (fun t acc => z_union (action_written_locs (tr_actions t)) acc) [] trs) = true.
Proof.
  induction trs as [| t tl IH]; intros tr Hin; simpl in *; [contradiction |].
  destruct Hin as [Heq | Hin].
  - subst. apply z_subset_union_l.
  - eapply z_subset_trans; [apply IH; exact Hin | apply z_subset_union_r].
Qed.

Lemma in_trans_reads_subset : forall bhv_tbl trs tr,
  In tr trs ->
  z_subset (aorai_cond_read_locs bhv_tbl (tr_guard tr))
           (fold_right
              (fun t acc =>
                 z_union (aorai_cond_read_locs bhv_tbl (tr_guard t))
                         (z_union (action_read_locs (tr_actions t)) acc))
              [] trs) = true /\
  z_subset (action_read_locs (tr_actions tr))
           (fold_right
              (fun t acc =>
                 z_union (aorai_cond_read_locs bhv_tbl (tr_guard t))
                         (z_union (action_read_locs (tr_actions t)) acc))
              [] trs) = true.
Proof.
  induction trs as [| t tl IH]; intros tr Hin; simpl in *; [contradiction |].
  destruct Hin as [Heq | Hin].
  - subst. split.
    + apply z_subset_union_l.
    + eapply z_subset_trans; [apply z_subset_union_l | apply z_subset_union_r].
  - destruct (IH tr Hin) as [H1 H2]. split.
    + eapply z_subset_trans; [exact H1 |].
      eapply z_subset_trans; [apply z_subset_union_r | apply z_subset_union_r].
    + eapply z_subset_trans; [exact H2 |].
      eapply z_subset_trans; [apply z_subset_union_r | apply z_subset_union_r].
Qed.

Lemma find_enabled_trans_agree : forall bhv_tbl trs st ev s1 s2,
  agree_on
    (fold_right
       (fun t acc =>
          z_union (aorai_cond_read_locs bhv_tbl (tr_guard t))
                  (z_union (action_read_locs (tr_actions t)) acc))
       [] trs)
    s1 s2 ->
  find_enabled_trans trs st ev s1 = find_enabled_trans trs st ev s2.
Proof.
  induction trs as [| tr tl IH]; intros st ev s1 s2 Hag; simpl in *; [reflexivity |].
  assert (Hg : eval_aorai_cond ev s1 (tr_guard tr) = eval_aorai_cond ev s2 (tr_guard tr)).
  { eapply eval_aorai_cond_agree. eapply agree_on_union_l. exact Hag. }
  rewrite Hg.
  destruct (Z.eqb (tr_src tr) st && eval_aorai_cond ev s2 (tr_guard tr));
    [reflexivity |].
  apply IH. eapply agree_on_union_r. eapply agree_on_union_r. exact Hag.
Qed.

Theorem aorai_instrumentation_sound :
  forall A spec_off reach st ev s,
    z_mem st (effective_reach A spec_off reach) = true ->
    let res := aorai_sync_step A spec_off reach st ev s in
    let '(st_ref, s_ref) := aorai_auto_step A st ev s in
    sr_state res = st_ref /\
    sr_store res (aa_cur_state_loc A) = st_ref /\
    (forall x,
       x <> aa_cur_state_loc A ->
       z_mem x (aa_history_locs A) = false ->
       sr_store res x = s_ref x) /\
    (forall x,
       z_mem x (sr_assigns res) = false ->
       sr_store res x = s x) /\
    (forall tr,
       find_enabled_trans (aa_trans A) st ev s = Some tr ->
       eval_post_guard ev s (sr_store res) (aorai_post_guard (tr_guard tr) (tr_actions tr)) = true) /\
    (forall s2,
       agree_on (sr_from res) s s2 ->
       let res2 := aorai_sync_step A spec_off reach st ev s2 in
       sr_state res = sr_state res2 /\
       agree_on (sr_assigns res) (sr_store res) (sr_store res2)).
Proof.
  intros A spec_off reach st ev s Hreach.
  unfold aorai_sync_step, aorai_auto_step.
  rewrite (find_enabled_trans_filter_reach (aa_trans A) _ st ev s Hreach).
  destruct (find_enabled_trans (aa_trans A) st ev s) as [tr | ] eqn:Hfind; simpl.
  - split; [reflexivity |]; split; [| split; [| split; [| split]]].
    + apply store_upd_eq.
    + intros x Hne Hnh. rewrite store_upd_neq; [| exact Hne].
      apply shift_history_frame. exact Hnh.
    + intros x Hna. unfold aorai_sync_assigns in Hna.
      rewrite z_mem_add, orb_false_iff in Hna. destruct Hna as [Hne Hrest].
      rewrite z_mem_union, orb_false_iff in Hrest. destruct Hrest as [Hnh Hnw].
      rewrite store_upd_neq.
      * rewrite shift_history_frame; [| exact Hnh].
        apply exec_aorai_actions_frame.
        apply find_enabled_trans_in in Hfind. destruct Hfind as [Hin _].
        pose proof (in_trans_writes_subset (aa_trans A) tr Hin) as Hsub.
        rewrite z_subset_spec in Hsub.
        destruct (z_mem x (action_written_locs (tr_actions tr))) eqn:Hx; [| reflexivity].
        unfold aorai_all_action_writes in Hnw. rewrite (Hsub x Hx) in Hnw. discriminate.
      * intro Heq. subst. rewrite Z.eqb_refl in Hne. discriminate.
    + intros tr0 Htr0. inversion Htr0; subst.
      apply find_enabled_trans_in in Hfind. destruct Hfind as [_ [_ Hguard]].
      exact Hguard.
    + intros s_alt Hag.
      rewrite (find_enabled_trans_filter_reach (aa_trans A) _ st ev s_alt Hreach).
      assert (Hfind2 : find_enabled_trans (aa_trans A) st ev s_alt = Some tr).
      { rewrite <- Hfind. symmetry.
        eapply find_enabled_trans_agree.
        eapply agree_on_union_r. exact Hag. }
      rewrite Hfind2. simpl. split; [reflexivity |].
      apply find_enabled_trans_in in Hfind. destruct Hfind as [Hin _].
      destruct (in_trans_reads_subset (aa_bhv_reads A) (aa_trans A) tr Hin) as [_ Hact_sub].
      assert (Hact_from : z_subset (action_read_locs (tr_actions tr)) (aorai_sync_from A) = true).
      { eapply z_subset_trans; [exact Hact_sub | apply z_subset_union_r]. }
      pose proof (exec_aorai_actions_agree (tr_actions tr) s s_alt (aorai_sync_from A) Hact_from Hag) as Hact_ag.
      assert (Hsub_asgn : z_subset (aorai_sync_assigns A)
                            (z_union (aorai_sync_from A) (action_written_locs (tr_actions tr))) = true).
      { eapply z_subset_trans; [apply z_subset_union_l | apply z_subset_union_l]. }
      pose proof (agree_on_subset _ _ _ _ Hsub_asgn Hact_ag) as Hact_asgn.
      assert (Hhist_sub : z_subset (aa_history_locs A) (aorai_sync_assigns A) = true).
      { rewrite z_subset_spec. intros y Hy.
        unfold aorai_sync_assigns. rewrite z_mem_add, z_mem_union, Hy, orb_true_r. reflexivity. }
      pose proof (shift_history_agree (aa_history_locs A) st _ _ _ Hhist_sub Hact_asgn) as Hhist_ag.
      intros y Hy. unfold store_upd.
      destruct (Z.eqb y (aa_cur_state_loc A)); [reflexivity | apply Hhist_ag; exact Hy].
  - split; [reflexivity |]; split; [| split; [| split; [| split]]].
    + apply store_upd_eq.
    + intros x Hne Hnh. rewrite store_upd_neq; [| exact Hne].
      apply shift_history_frame. exact Hnh.
    + intros x Hna. unfold aorai_sync_assigns in Hna.
      rewrite z_mem_add, orb_false_iff in Hna. destruct Hna as [Hne Hrest].
      rewrite z_mem_union, orb_false_iff in Hrest. destruct Hrest as [Hnh _].
      rewrite store_upd_neq.
      * apply shift_history_frame. exact Hnh.
      * intro Heq. subst. rewrite Z.eqb_refl in Hne. discriminate.
    + intros tr0 Htr0. discriminate.
    + intros s_alt Hag.
      rewrite (find_enabled_trans_filter_reach (aa_trans A) _ st ev s_alt Hreach).
      assert (Hfind2 : find_enabled_trans (aa_trans A) st ev s_alt = None).
      { rewrite <- Hfind. symmetry.
        eapply find_enabled_trans_agree.
        eapply agree_on_union_r. exact Hag. }
      rewrite Hfind2. simpl. split; [reflexivity |].
      pose proof (agree_on_union_l _ _ _ _ Hag) as Hasgn.
      assert (Hhist_sub : z_subset (aa_history_locs A) (aorai_sync_assigns A) = true).
      { rewrite z_subset_spec. intros y Hy.
        unfold aorai_sync_assigns. rewrite z_mem_add, z_mem_union, Hy, orb_true_r. reflexivity. }
      pose proof (shift_history_agree (aa_history_locs A) st _ _ _ Hhist_sub Hasgn) as Hhist_ag.
      intros y Hy. unfold store_upd.
      destruct (Z.eqb y (aa_cur_state_loc A)); [reflexivity | apply Hhist_ag; exact Hy].
Qed.

Corollary aorai_spec_off_trace_sound :
  forall A trace st s,
    z_mem st (aa_states A) = true ->
    z_mem (aa_reject A) (aa_states A) = true ->
    (forall tr, In tr (aa_trans A) -> z_mem (tr_dst tr) (aa_states A) = true) ->
    (forall x, z_mem x (aorai_all_trans_reads A) = true ->
       x <> aa_cur_state_loc A /\ z_mem x (aa_history_locs A) = false) ->
    let run_sync :=
      fold_left
        (fun '(st0, s0) ev =>
           let r := aorai_sync_step A true [] st0 ev s0 in
           (sr_state r, sr_store r))
        trace (st, s) in
    let run_auto :=
      fold_left
        (fun '(st0, s0) ev => aorai_auto_step A st0 ev s0)
        trace (st, s) in
    fst run_sync = fst run_auto.
Proof.
  intros A trace.
  induction trace as [| ev tl IH]; intros st s Hst Hrej Hdst Hfresh; simpl; [reflexivity |].
  pose proof (aorai_instrumentation_sound A true [] st ev s Hst) as Hstep.
  destruct (aorai_auto_step A st ev s) as [st1 s1] eqn:Hauto.
  simpl in Hstep.
  destruct Hstep as [Hst_eq [_ [Hstore_eq _]]].
  set (r := aorai_sync_step A true [] st ev s) in *.
  assert (Hst1 : z_mem st1 (aa_states A) = true).
  { unfold aorai_auto_step in Hauto.
    destruct (find_enabled_trans (aa_trans A) st ev s) as [tr | ] eqn:Hf;
      inversion Hauto; subst.
    - apply Hdst. exact (proj1 (find_enabled_trans_in _ _ _ _ _ Hf)).
    - exact Hrej. }
  assert (Hag_reads : agree_on (aorai_all_trans_reads A) (sr_store r) s1).
  { intros x Hx. destruct (Hfresh x Hx) as [Hne Hnh].
    apply Hstore_eq; assumption. }
  assert (Hauto_eq : forall trs0 st0 sA sB,
    agree_on (aorai_all_trans_reads A) sA sB ->
    (forall x, x <> aa_cur_state_loc A -> z_mem x (aa_history_locs A) = false -> sA x = sB x) ->
    fst (fold_left (fun '(u, m) e => aorai_auto_step A u e m) trs0 (st0, sA)) =
    fst (fold_left (fun '(u, m) e => aorai_auto_step A u e m) trs0 (st0, sB))).
  { induction trs0 as [| e0 rest IH0]; intros st0 sA sB _ Hext; simpl; [reflexivity |].
    unfold aorai_auto_step.
    assert (Hfeq : find_enabled_trans (aa_trans A) st0 e0 sA =
                   find_enabled_trans (aa_trans A) st0 e0 sB).
    { eapply find_enabled_trans_agree. intros x Hx.
      destruct (Hfresh x Hx) as [Hne Hnh]. apply Hext; assumption. }
    rewrite Hfeq.
    destruct (find_enabled_trans (aa_trans A) st0 e0 sB) as [tr0 | ] eqn:Hf0.
    - apply IH0.
      + intros x Hx.
        destruct (Hfresh x Hx) as [Hne Hnh].
        apply find_enabled_trans_in in Hf0. destruct Hf0 as [Hin0 _].
        destruct (in_trans_reads_subset (aa_bhv_reads A) (aa_trans A) tr0 Hin0) as [_ Hsub0].
        assert (Hag_tr : agree_on (action_read_locs (tr_actions tr0)) sA sB).
        { intros y Hy. rewrite z_subset_spec in Hsub0.
          destruct (Hfresh y (Hsub0 y Hy)) as [Hy1 Hy2]. apply Hext; assumption. }
        pose proof (exec_aorai_actions_agree (tr_actions tr0) sA sB (aorai_all_trans_reads A) Hsub0) as Hag_ex.
        assert (Hext_r : agree_on (aorai_all_trans_reads A) sA sB).
        { intros y Hy. destruct (Hfresh y Hy) as [Hy1 Hy2]. apply Hext; assumption. }
        apply (Hag_ex Hext_r). rewrite z_mem_union, Hx. reflexivity.
      + intros x Hne Hnh.
        apply find_enabled_trans_in in Hf0. destruct Hf0 as [Hin0 _].
        destruct (in_trans_reads_subset (aa_bhv_reads A) (aa_trans A) tr0 Hin0) as [_ Hsub0].
        destruct (z_mem x (action_written_locs (tr_actions tr0))) eqn:Hw.
        * assert (Hext_r : agree_on (aorai_all_trans_reads A) sA sB).
          { intros y Hy. destruct (Hfresh y Hy) as [Hy1 Hy2]. apply Hext; assumption. }
          pose proof (exec_aorai_actions_agree (tr_actions tr0) sA sB (aorai_all_trans_reads A) Hsub0 Hext_r) as Hag_ex.
          apply Hag_ex. rewrite z_mem_union, Hw, orb_true_r. reflexivity.
        * rewrite !exec_aorai_actions_frame; [apply Hext; assumption | exact Hw | exact Hw].
    - apply IH0; [| exact Hext].
      intros x Hx. destruct (Hfresh x Hx) as [Hne Hnh]. apply Hext; assumption. }
  rewrite Hst_eq.
  cbn in IH.
  etransitivity; [apply (IH st1 (sr_store r) Hst1 Hrej Hdst Hfresh) |].
  apply Hauto_eq; [exact Hag_reads | exact Hstore_eq].
Qed.
