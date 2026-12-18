(** * CilClightNestedSc: Machine-checked CompCert 3.18 ClightBigstep
      normalizers for Tier B nested short-circuit `&&`/`||` (including
      redundant `(_Bool)$t` casts), pre-increment `++x`/`--x` temp folding,
      and composed Tier B normalization entry points. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Errors Values AST Events Globalenvs Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit CilClightPostInc
  CilClightNormalize CilClightExprNorm CilClightStmtNorm CilClightTierBNorm.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Shared switch-case helper for dead-temp-eliminating Clight passes      *)
(* ========================================================================= *)

Definition ids_disjoint_cases (ids : list ident) (cs : list (option Z * clight_stmt)) : bool :=
  forallb (fun id => negb (sc_cases_reads_id id cs)) ids.

Lemma ids_disjoint_cases_in : forall ids cs id,
  ids_disjoint_cases ids cs = true ->
  In id ids ->
  sc_cases_reads_id id cs = false.
Proof.
  intros ids cs id H Hin; unfold ids_disjoint_cases in H; rewrite forallb_forall in H.
  apply negb_true_iff, H, Hin.
Qed.

Fixpoint norm_cases_with (f : clight_stmt -> clight_stmt * list ident)
  (e : clight_expr) (cs : list (option Z * clight_stmt))
  : list (option Z * clight_stmt) * list ident :=
  match cs with
  | nil => (nil, nil)
  | (k, b) :: tl =>
      let '(b1, eb) := f b in
      let '(tl1, etl) := norm_cases_with f e tl in
      if ids_disjoint_expr eb e && ids_disjoint_cases eb tl1 &&
         ids_disjoint_expr etl e && ids_disjoint_stmt etl b1 then
        ((k, b1) :: tl1, eb ++ etl)
      else if ids_disjoint_expr eb e && ids_disjoint_cases eb tl then
        ((k, b1) :: tl, eb)
      else if ids_disjoint_expr etl e && ids_disjoint_stmt etl b then
        ((k, b) :: tl1, etl)
      else ((k, b) :: tl, nil)
  end.

Lemma norm_cases_with_no_read : forall f e cs cs' ex,
  (forall k b b' eb, In (k, b) cs -> f b = (b', eb) ->
     forall id, In id eb -> sc_stmt_reads_id id b' = false) ->
  norm_cases_with f e cs = (cs', ex) ->
  forall id, In id ex ->
    sc_expr_reads_id id e = false /\ sc_cases_reads_id id cs' = false.
Proof.
  intros f e cs; induction cs as [|[k b] tl IH]; intros cs' ex Hf Hnc id Hin; simpl in Hnc.
  - inversion Hnc; subst; inversion Hin.
  - destruct (f b) as [b1 eb] eqn:Hb.
    destruct (norm_cases_with f e tl) as [tl1 etl] eqn:Htl.
    assert (IHtl : forall id0, In id0 etl -> sc_expr_reads_id id0 e = false /\ sc_cases_reads_id id0 tl1 = false).
    { eapply IH; [intros k0 b0 b0' eb0 Hin0; exact (Hf k0 b0 b0' eb0 (or_intror Hin0)) | exact eq_refl]. }
    assert (Hb_nr : forall id0, In id0 eb -> sc_stmt_reads_id id0 b1 = false).
    { intros id0 Hid0; exact (Hf k b b1 eb (or_introl eq_refl) Hb id0 Hid0). }
    destruct (ids_disjoint_expr eb e && ids_disjoint_cases eb tl1 &&
              ids_disjoint_expr etl e && ids_disjoint_stmt etl b1) eqn:E1.
    + inversion Hnc; subst; repeat rewrite andb_true_iff in E1; destruct E1 as [[[H1 H2] H3] H4]; simpl.
      apply in_app_iff in Hin as [Hin|Hin].
      * split; [exact (ids_disjoint_expr_in _ _ _ H1 Hin)|].
        rewrite (Hb_nr _ Hin), (ids_disjoint_cases_in _ _ _ H2 Hin); reflexivity.
      * destruct (IHtl _ Hin) as [He Hcs]; split; [exact He|].
        rewrite (ids_disjoint_stmt_in _ _ _ H4 Hin), Hcs; reflexivity.
    + destruct (ids_disjoint_expr eb e && ids_disjoint_cases eb tl) eqn:E2.
      * inversion Hnc; subst; apply andb_true_iff in E2 as [H1 H2]; simpl; split.
        -- exact (ids_disjoint_expr_in _ _ _ H1 Hin).
        -- rewrite (Hb_nr _ Hin), (ids_disjoint_cases_in _ _ _ H2 Hin); reflexivity.
      * destruct (ids_disjoint_expr etl e && ids_disjoint_stmt etl b) eqn:E3; inversion Hnc; subst; [|contradiction].
        apply andb_true_iff in E3 as [H1 H2]; destruct (IHtl _ Hin) as [He Hcs]; simpl; split; [exact He|].
        rewrite (ids_disjoint_stmt_in _ _ _ H2 Hin), Hcs; reflexivity.
Qed.

Lemma norm_cases_with_keys : forall f e cs cs' ex,
  norm_cases_with f e cs = (cs', ex) ->
  map fst cs' = map fst cs.
Proof.
  intros f e cs; induction cs as [|[k b] tl IH]; intros cs' ex Hnc; simpl in Hnc.
  - inversion Hnc; subst; reflexivity.
  - destruct (f b) as [b1 eb]; destruct (norm_cases_with f e tl) as [tl1 etl] eqn:Htl.
    destruct (ids_disjoint_expr eb e && ids_disjoint_cases eb tl1 &&
              ids_disjoint_expr etl e && ids_disjoint_stmt etl b1);
      try (inversion Hnc; subst; simpl; f_equal; eapply IH; exact eq_refl).
    destruct (ids_disjoint_expr eb e && ids_disjoint_cases eb tl);
      try (inversion Hnc; subst; reflexivity).
    destruct (ids_disjoint_expr etl e && ids_disjoint_stmt etl b);
      inversion Hnc; subst; [simpl; f_equal; eapply IH; exact eq_refl | reflexivity].
Qed.

Lemma norm_cases_with_exec_seq : forall fe ge eenv f e cs cs' ex P,
  (forall k b b' eb, In (k, b) cs -> f b = (b', eb) ->
     forall le1 le2 m tr le2' m' out,
       (forall id, sc_stmt_reads_id id b' = true -> P id) ->
       (forall id, In id eb -> ~ P id) ->
       te_agree_on P le1 le2 ->
       ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt b') tr le2' m' out ->
       exists le1',
         ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt b) tr le1' m' out /\
         te_agree_on P le1' le2') ->
  norm_cases_with f e cs = (cs', ex) ->
  (forall id, sc_cases_reads_id id cs' = true -> P id) ->
  (forall id, In id ex -> ~ P id) ->
  forall le1 le2 m tr le2' m' out,
    te_agree_on P le1 le2 ->
    ClightBigstep.exec_stmt fe ge eenv le2 m (Clight.seq_of_labeled_statement (to_labeled_statements cs')) tr le2' m' out ->
    exists le1',
      ClightBigstep.exec_stmt fe ge eenv le1 m (Clight.seq_of_labeled_statement (to_labeled_statements cs)) tr le1' m' out /\
      te_agree_on P le1' le2'.
Proof.
  intros fe ge eenv f e cs; induction cs as [|[k b] tl IH]; intros cs' ex P Hf Hnc Hread HnotP le1 le2 m tr le2' m' out Hag Hexec;
    simpl in Hnc.
  - inversion Hnc; subst; simpl in *; inv Hexec; exists le1; split; [constructor | exact Hag].
  - destruct (f b) as [b1 eb] eqn:Hb; destruct (norm_cases_with f e tl) as [tl1 etl] eqn:Htl.
    assert (Hstep : forall b2 tl2,
      (forall l1 l2 m0 t0 l2' m0' o0,
        te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt b2) t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt b) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      (forall l1 l2 m0 t0 l2' m0' o0,
        te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge eenv l2 m0 (Clight.seq_of_labeled_statement (to_labeled_statements tl2)) t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (Clight.seq_of_labeled_statement (to_labeled_statements tl)) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      ClightBigstep.exec_stmt fe ge eenv le2 m (Clight.seq_of_labeled_statement (to_labeled_statements ((k, b2) :: tl2))) tr le2' m' out ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (Clight.seq_of_labeled_statement (to_labeled_statements ((k, b) :: tl))) tr le1' m' out /\ te_agree_on P le1' le2').
    { intros b2 tl2 Hsb Hstl Hx; simpl in Hx; inv Hx;
      [ lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt b2) _ _ _ Out_normal,
          H2 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
          destruct (Hsb _ _ _ _ _ _ _ Hag H1) as [l1m [H1m Hagm]];
          destruct (Hstl _ _ _ _ _ _ _ Hagm H2) as [l1' [H2' Hag']];
          exists l1'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag'] end
      | lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt b2) _ _ _ _ |- _ =>
          destruct (Hsb _ _ _ _ _ _ _ Hag H1) as [l1' [H1' Hag']];
          exists l1'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Hag'] end ]. }
    assert (Hid_b : (forall id, sc_stmt_reads_id id b = true -> P id) ->
      forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt b) t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt b) t0 l1' m0' o0 /\ te_agree_on P l1' l2').
    { intros Hr l1 l2 m0 t0 l2' m0' o0 H0 Hx0.
      destruct (exec_stmt_te_agree fe ge eenv b l2 l1 m0 t0 l2' m0' o0 Hx0 P Hr (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]].
      exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2]. }
    assert (Hid_tl : (forall id, sc_cases_reads_id id tl = true -> P id) ->
      forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge eenv l2 m0 (Clight.seq_of_labeled_statement (to_labeled_statements tl)) t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (Clight.seq_of_labeled_statement (to_labeled_statements tl)) t0 l1' m0' o0 /\ te_agree_on P l1' l2').
    { intros Hr l1 l2 m0 t0 l2' m0' o0 H0 Hx0.
      rewrite to_clight_seq_of_kcases in Hx0 |- *.
      destruct (exec_stmt_te_agree fe ge eenv (seq_of_kcases tl) l2 l1 m0 t0 l2' m0' o0 Hx0 P
                  (fun id Hid => Hr id ltac:(rewrite <- sc_stmt_reads_id_seq_kcases; exact Hid))
                  (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]].
      exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2]. }
    destruct (ids_disjoint_expr eb e && ids_disjoint_cases eb tl1 &&
              ids_disjoint_expr etl e && ids_disjoint_stmt etl b1) eqn:E1.
    + inversion Hnc; subst cs' ex; eapply Hstep; [| |exact Hexec].
      * intros; eapply (Hf k b b1 eb (or_introl eq_refl) Hb); [intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity
          | intros id Hin; apply HnotP, in_app_iff; left; exact Hin | eassumption | eassumption].
      * intros; eapply IH; [intros k0 b0 b0' eb0 Hin0; exact (Hf k0 b0 b0' eb0 (or_intror Hin0)) | exact eq_refl
          | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity
          | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | eassumption | eassumption].
    + destruct (ids_disjoint_expr eb e && ids_disjoint_cases eb tl) eqn:E2.
      * inversion Hnc; subst cs' ex; eapply Hstep; [| |exact Hexec].
        -- intros; eapply (Hf k b b1 eb (or_introl eq_refl) Hb); [intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | exact HnotP | eassumption | eassumption].
        -- apply Hid_tl; intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity.
      * destruct (ids_disjoint_expr etl e && ids_disjoint_stmt etl b) eqn:E3; inversion Hnc; subst cs' ex.
        -- eapply Hstep; [| |exact Hexec].
           ++ apply Hid_b; intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity.
           ++ intros; eapply IH; [intros k0 b0 b0' eb0 Hin0; exact (Hf k0 b0 b0' eb0 (or_intror Hin0)) | exact eq_refl
                | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption].
        -- eapply Hstep; [| |exact Hexec].
           ++ apply Hid_b; intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity.
           ++ apply Hid_tl; intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity.
Qed.

Lemma norm_cases_with_select_switch : forall fe ge eenv f e cs cs' ex P n,
  (forall k b b' eb, In (k, b) cs -> f b = (b', eb) ->
     forall le1 le2 m tr le2' m' out,
       (forall id, sc_stmt_reads_id id b' = true -> P id) ->
       (forall id, In id eb -> ~ P id) ->
       te_agree_on P le1 le2 ->
       ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt b') tr le2' m' out ->
       exists le1',
         ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt b) tr le1' m' out /\
         te_agree_on P le1' le2') ->
  norm_cases_with f e cs = (cs', ex) ->
  (forall id, sc_cases_reads_id id cs' = true -> P id) ->
  (forall id, In id ex -> ~ P id) ->
  forall le1 le2 m tr le2' m' out,
    te_agree_on P le1 le2 ->
    ClightBigstep.exec_stmt fe ge eenv le2 m
      (Clight.seq_of_labeled_statement (Clight.select_switch n (to_labeled_statements cs'))) tr le2' m' out ->
    exists le1',
      ClightBigstep.exec_stmt fe ge eenv le1 m
        (Clight.seq_of_labeled_statement (Clight.select_switch n (to_labeled_statements cs))) tr le1' m' out /\
      te_agree_on P le1' le2'.
Proof.
  intros fe ge eenv f e cs cs' ex P n Hf Hnc Hread HnotP le1 le2 m tr le2' m' out Hag Hexec.
  unfold Clight.select_switch in *.
  assert (Hcase : forall l l' el,
    (forall k b b' eb, In (k, b) l -> f b = (b', eb) ->
       forall l1 l2 m0 t0 l2' m0' o0,
         (forall id, sc_stmt_reads_id id b' = true -> P id) ->
         (forall id, In id eb -> ~ P id) ->
         te_agree_on P l1 l2 ->
         ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt b') t0 l2' m0' o0 ->
         exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt b) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
    norm_cases_with f e l = (l', el) ->
    (forall id, sc_cases_reads_id id l' = true -> P id) ->
    (forall id, In id el -> ~ P id) ->
    (Clight.select_switch_case n (to_labeled_statements l') = None /\
     Clight.select_switch_case n (to_labeled_statements l) = None) \/
    (exists sl' sl,
       Clight.select_switch_case n (to_labeled_statements l') = Some sl' /\
       Clight.select_switch_case n (to_labeled_statements l) = Some sl /\
       forall l1 l2 m0 t0 l2' m0' o0,
         te_agree_on P l1 l2 ->
         ClightBigstep.exec_stmt fe ge eenv l2 m0 (Clight.seq_of_labeled_statement sl') t0 l2' m0' o0 ->
         exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (Clight.seq_of_labeled_statement sl) t0 l1' m0' o0 /\ te_agree_on P l1' l2')).
  { intros l; induction l as [|[k b] tl IH]; intros l' el Hfl Hncl Hrl Hnl; simpl in Hncl.
    - inversion Hncl; subst; left; split; reflexivity.
    - destruct (f b) as [b1 eb] eqn:Hb; destruct (norm_cases_with f e tl) as [tl1 etl] eqn:Htl.
      assert (Hmatch : forall b2 tl2,
        l' = (k, b2) :: tl2 ->
        (forall l1 l2 m0 t0 l2' m0' o0,
          te_agree_on P l1 l2 ->
          ClightBigstep.exec_stmt fe ge eenv l2 m0 (Clight.seq_of_labeled_statement (to_labeled_statements ((k, b2) :: tl2))) t0 l2' m0' o0 ->
          exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (Clight.seq_of_labeled_statement (to_labeled_statements ((k, b) :: tl))) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
        ((Clight.select_switch_case n (to_labeled_statements tl2) = None /\
          Clight.select_switch_case n (to_labeled_statements tl) = None) \/
         (exists sl' sl,
            Clight.select_switch_case n (to_labeled_statements tl2) = Some sl' /\
            Clight.select_switch_case n (to_labeled_statements tl) = Some sl /\
            forall l1 l2 m0 t0 l2' m0' o0,
              te_agree_on P l1 l2 ->
              ClightBigstep.exec_stmt fe ge eenv l2 m0 (Clight.seq_of_labeled_statement sl') t0 l2' m0' o0 ->
              exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (Clight.seq_of_labeled_statement sl) t0 l1' m0' o0 /\ te_agree_on P l1' l2')) ->
        (Clight.select_switch_case n (to_labeled_statements l') = None /\
         Clight.select_switch_case n (to_labeled_statements ((k, b) :: tl)) = None) \/
        (exists sl' sl,
           Clight.select_switch_case n (to_labeled_statements l') = Some sl' /\
           Clight.select_switch_case n (to_labeled_statements ((k, b) :: tl)) = Some sl /\
           forall l1 l2 m0 t0 l2' m0' o0,
             te_agree_on P l1 l2 ->
             ClightBigstep.exec_stmt fe ge eenv l2 m0 (Clight.seq_of_labeled_statement sl') t0 l2' m0' o0 ->
             exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (Clight.seq_of_labeled_statement sl) t0 l1' m0' o0 /\ te_agree_on P l1' l2')).
      { intros b2 tl2 -> Hseq Hsub; destruct k as [kv|]; simpl; [destruct (zeq kv n)|]; try exact Hsub.
        right; eexists _, _; split; [reflexivity | split; [reflexivity | exact Hseq]]. }
      assert (Hfull : forall l1 l2 m0 t0 l2' m0' o0,
        te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge eenv l2 m0 (Clight.seq_of_labeled_statement (to_labeled_statements l')) t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (Clight.seq_of_labeled_statement (to_labeled_statements ((k, b) :: tl))) t0 l1' m0' o0 /\ te_agree_on P l1' l2').
      { intros; eapply norm_cases_with_exec_seq; [exact Hfl | simpl; rewrite Hb, Htl; exact Hncl | exact Hrl | exact Hnl | eassumption | eassumption]. }
      assert (Hid_tl : (forall id, sc_cases_reads_id id tl = true -> P id) ->
        (Clight.select_switch_case n (to_labeled_statements tl) = None /\
         Clight.select_switch_case n (to_labeled_statements tl) = None) \/
        (exists sl' sl,
           Clight.select_switch_case n (to_labeled_statements tl) = Some sl' /\
           Clight.select_switch_case n (to_labeled_statements tl) = Some sl /\
           forall l1 l2 m0 t0 l2' m0' o0,
             te_agree_on P l1 l2 ->
             ClightBigstep.exec_stmt fe ge eenv l2 m0 (Clight.seq_of_labeled_statement sl') t0 l2' m0' o0 ->
             exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (Clight.seq_of_labeled_statement sl) t0 l1' m0' o0 /\ te_agree_on P l1' l2')).
      { intros Hr; pose proof (select_switch_case_kcases n tl) as Hsc.
        destruct (Clight.select_switch_case n (to_labeled_statements tl)) as [sl|]; [|left; split; reflexivity].
        destruct Hsc as [cs0 [-> Hsub0]]; right; exists (to_labeled_statements cs0), (to_labeled_statements cs0);
        repeat split; intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0;
        rewrite to_clight_seq_of_kcases in Hx0 |- *;
        destruct (exec_stmt_te_agree fe ge eenv (seq_of_kcases cs0) l2 l1 m0 t0 l2' m0' o0 Hx0 P
                    (fun id Hid => Hr id (Hsub0 id ltac:(rewrite <- sc_stmt_reads_id_seq_kcases; exact Hid)))
                    (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]];
        exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2]. }
      destruct (ids_disjoint_expr eb e && ids_disjoint_cases eb tl1 &&
                ids_disjoint_expr etl e && ids_disjoint_stmt etl b1) eqn:E1.
      * inversion Hncl; subst l' el; eapply Hmatch; [reflexivity | exact Hfull|].
        eapply IH; [intros k0 b0 b0' eb0 Hin0; exact (Hfl k0 b0 b0' eb0 (or_intror Hin0)) | exact eq_refl
          | intros id Hid; apply Hrl; simpl; rewrite Hid, orb_true_r; reflexivity
          | intros id Hin; apply Hnl, in_app_iff; right; exact Hin].
      * destruct (ids_disjoint_expr eb e && ids_disjoint_cases eb tl) eqn:E2.
        -- inversion Hncl; subst l' el; eapply Hmatch; [reflexivity | exact Hfull|].
           apply Hid_tl; intros id Hid; apply Hrl; simpl; rewrite Hid, orb_true_r; reflexivity.
        -- destruct (ids_disjoint_expr etl e && ids_disjoint_stmt etl b) eqn:E3; inversion Hncl; subst l' el;
             eapply Hmatch; try reflexivity; try exact Hfull.
           ++ eapply IH; [intros k0 b0 b0' eb0 Hin0; exact (Hfl k0 b0 b0' eb0 (or_intror Hin0)) | exact eq_refl
                | intros id Hid; apply Hrl; simpl; rewrite Hid, orb_true_r; reflexivity | exact Hnl].
           ++ apply Hid_tl; intros id Hid; apply Hrl; simpl; rewrite Hid, orb_true_r; reflexivity. }
  destruct (Hcase cs cs' ex Hf Hnc Hread HnotP) as [[Hn1 Hn2] | [sl' [sl [Hs1 [Hs2 Hrun]]]]].
  - rewrite Hn1 in Hexec; rewrite Hn2.
    clear Hcase Hn1 Hn2; revert cs' ex Hnc Hread HnotP le1 le2 m tr le2' m' out Hag Hexec.
    induction cs as [|[k b] tl IH]; intros cs' ex Hnc Hread HnotP le1 le2 m tr le2' m' out Hag Hexec; simpl in Hnc.
    + inversion Hnc; subst; simpl in *; inv Hexec; exists le1; split; [constructor | exact Hag].
    + destruct (f b) as [b1 eb] eqn:Hb; destruct (norm_cases_with f e tl) as [tl1 etl] eqn:Htl.
      destruct k as [kv|].
      * destruct (ids_disjoint_expr eb e && ids_disjoint_cases eb tl1 &&
                  ids_disjoint_expr etl e && ids_disjoint_stmt etl b1) eqn:E1.
        -- inversion Hnc; subst; simpl in *; eapply IH;
             [ intros k0 b0 b0' eb0 Hin0; exact (Hf k0 b0 b0' eb0 (or_intror Hin0)) | exact eq_refl
             | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity
             | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | exact Hag | exact Hexec ].
        -- destruct (ids_disjoint_expr eb e && ids_disjoint_cases eb tl) eqn:E2.
           ++ inversion Hnc; subst; simpl in *.
              destruct (select_switch_default_kcases tl) as [cs0 [Heq Hsub0]]; rewrite Heq in Hexec |- *.
              rewrite to_clight_seq_of_kcases in Hexec |- *.
              destruct (exec_stmt_te_agree fe ge eenv (seq_of_kcases cs0) le2 le1 m tr le2' m' out Hexec P
                          (fun id Hid => Hread id ltac:(simpl; rewrite (Hsub0 id ltac:(rewrite <- sc_stmt_reads_id_seq_kcases; exact Hid)), orb_true_r; reflexivity))
                          (te_agree_on_sym _ _ _ Hag)) as [l1' [H1 H2]];
              exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
           ++ destruct (ids_disjoint_expr etl e && ids_disjoint_stmt etl b) eqn:E3; inversion Hnc; subst; simpl in *.
              ** eapply IH; [intros k0 b0 b0' eb0 Hin0; exact (Hf k0 b0 b0' eb0 (or_intror Hin0)) | exact eq_refl
                   | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | exact Hag | exact Hexec].
              ** destruct (select_switch_default_kcases tl) as [cs0 [Heq Hsub0]]; rewrite Heq in Hexec |- *.
                 rewrite to_clight_seq_of_kcases in Hexec |- *.
                 destruct (exec_stmt_te_agree fe ge eenv (seq_of_kcases cs0) le2 le1 m tr le2' m' out Hexec P
                             (fun id Hid => Hread id ltac:(simpl; rewrite (Hsub0 id ltac:(rewrite <- sc_stmt_reads_id_seq_kcases; exact Hid)), orb_true_r; reflexivity))
                             (te_agree_on_sym _ _ _ Hag)) as [l1' [H1 H2]];
                 exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
      * assert (Hdef : Clight.select_switch_default (to_labeled_statements cs') = to_labeled_statements cs').
        { destruct (ids_disjoint_expr eb e && ids_disjoint_cases eb tl1 &&
                    ids_disjoint_expr etl e && ids_disjoint_stmt etl b1);
            try (inversion Hnc; subst; reflexivity);
          destruct (ids_disjoint_expr eb e && ids_disjoint_cases eb tl);
            try (inversion Hnc; subst; reflexivity);
          destruct (ids_disjoint_expr etl e && ids_disjoint_stmt etl b);
            inversion Hnc; subst; reflexivity. }
        rewrite Hdef in Hexec; simpl (Clight.select_switch_default _);
        change (Clight.LScons None (to_clight_stmt b) (to_labeled_statements tl)) with (to_labeled_statements ((None, b) :: tl)).
        eapply norm_cases_with_exec_seq; [exact Hf | simpl; rewrite Hb, Htl; exact Hnc | exact Hread | exact HnotP | exact Hag | exact Hexec].
  - rewrite Hs1 in Hexec; rewrite Hs2; eapply Hrun; eassumption.
Qed.

(* ========================================================================= *)
(* 2. Pass T3: Generalized nested short-circuit &&/|| + (_Bool)$t folding    *)
(* ========================================================================= *)

Definition is_bool01_kexpr (e : clight_expr) : bool :=
  match e with
  | KEConstInt v (BTint BI32 BSigned false) => Z.eqb v 0 || Z.eqb v 1
  | KECast _ (BTint BIBool BUnsigned false) => true
  | KEUnop BNotbool _ (BTint BI32 BSigned false) => true
  | KEBinop BEq _ _ (BTint BI32 BSigned false)
  | KEBinop BNe _ _ (BTint BI32 BSigned false)
  | KEBinop BLt _ _ (BTint BI32 BSigned false)
  | KEBinop BLe _ _ (BTint BI32 BSigned false)
  | KEBinop BGt _ _ (BTint BI32 BSigned false)
  | KEBinop BGe _ _ (BTint BI32 BSigned false) => true
  | _ => false
  end.

Definition is_i32_or_bool_nv (t : btype) : bool :=
  match t with
  | BTint BI32 BSigned false
  | BTint BIBool BUnsigned false => true
  | _ => false
  end.

Fixpoint subst_bool_if (t : Z) (tb fb : clight_stmt) (s : clight_stmt)
  : option clight_stmt :=
  match s with
  | KSSet t' (KEConstInt v ty) =>
      if Z.eqb t' t && is_i32_or_bool_nv ty then
        if Z.eqb v 0 then Some fb
        else if Z.eqb v 1 then Some tb
        else None
      else None
  | KSSet t' (KECast e (BTint BIBool BUnsigned false)) =>
      match e with
      | KEConstInt v (BTint BI32 _ false) =>
          if Z.eqb t' t then
            if Z.eqb v 0 then Some fb
            else if Z.eqb v 1 then Some tb
            else None
          else None
      | _ =>
          if Z.eqb t' t && negb (sc_expr_reads_id (pos_of_z t) e) then
            Some (KSIf e tb fb)
          else None
      end
  | KSSet t' e =>
      if Z.eqb t' t && is_bool01_kexpr e && negb (sc_expr_reads_id (pos_of_z t) e) then
        Some (KSIf e tb fb)
      else None
  | KSIf c s1 s2 =>
      if negb (sc_expr_reads_id (pos_of_z t) c) then
        match subst_bool_if t tb fb s1, subst_bool_if t tb fb s2 with
        | Some s1', Some s2' => Some (KSIf c s1' s2')
        | _, _ => None
        end
      else None
  | KSSeq a b =>
      if negb (sc_stmt_reads_id (pos_of_z t) a) then
        match subst_bool_if t tb fb b with
        | Some b' => Some (KSSeq a b')
        | None => None
        end
      else None
  | _ => None
  end.

Definition extract_if_temp_cond (s : clight_stmt)
  : option (Z * btype * clight_stmt * clight_stmt) :=
  match s with
  | KSIf (KETemp t ty) tb fb =>
      if Z.gtb t 0 && is_i32_or_bool_nv ty then Some (t, ty, tb, fb) else None
  | KSIf (KEUnop BNotbool (KETemp t ty) (BTint BI32 BSigned false)) tb fb =>
      if Z.gtb t 0 && is_i32_or_bool_nv ty then Some (t, ty, fb, tb) else None
  | _ => None
  end.

Definition rewrite_nested_sc_pair (s1 s2 : clight_stmt)
  : option (ident * clight_stmt) :=
  match extract_if_temp_cond s2 with
  | Some (t, _, tb, fb) =>
      let tid := pos_of_z t in
      if negb (sc_stmt_reads_id tid tb) && negb (sc_stmt_reads_id tid fb) then
        match subst_bool_if t tb fb s1 with
        | Some merged =>
            if negb (sc_stmt_reads_id tid merged) then Some (tid, merged) else None
        | None => None
        end
      else None
  | None => None
  end.

Definition rewrite_nested_sc_triple (s1 s2 s3 : clight_stmt)
  : option (ident * clight_stmt) :=
  match s2, extract_if_temp_cond s3 with
  | KSSet t2 (KECast (KETemp t1 ty1) (BTint BIBool BUnsigned false)),
    Some (t3, _, tb, fb) =>
      let tid := pos_of_z t1 in
      if Z.gtb t1 0 && Z.eqb t1 t2 && Z.eqb t1 t3 &&
         is_i32_or_bool_nv ty1 &&
         negb (sc_stmt_reads_id tid tb) && negb (sc_stmt_reads_id tid fb) then
        match subst_bool_if t1 tb fb s1 with
        | Some merged =>
            if negb (sc_stmt_reads_id tid merged) then Some (tid, merged) else None
        | None => None
        end
      else None
  | _, _ => None
  end.

Definition is_ksseq (s : clight_stmt) : option (clight_stmt * clight_stmt) :=
  match s with
  | KSSeq a b => Some (a, b)
  | _ => None
  end.

Definition norm_nested_sc_seq_direct (a b : clight_stmt) : option (clight_stmt * list ident) :=
  match is_ksseq b with
  | Some (b1_0, b2_0) =>
      match is_ksseq b2_0 with
      | Some (b2_1, b3_0) =>
          match rewrite_nested_sc_triple a b1_0 b2_1 with
          | Some (tid, merged) =>
              if negb (sc_stmt_reads_id tid b3_0) then Some (KSSeq merged b3_0, [tid])
              else None
          | None =>
              match rewrite_nested_sc_pair a b1_0 with
              | Some (tid, merged) =>
                  if negb (sc_stmt_reads_id tid (KSSeq b2_1 b3_0)) then
                    Some (KSSeq merged (KSSeq b2_1 b3_0), [tid])
                  else None
              | None => None
              end
          end
      | None =>
          match rewrite_nested_sc_triple a b1_0 b2_0 with
          | Some (tid, merged) => Some (merged, [tid])
          | None =>
              match rewrite_nested_sc_pair a b1_0 with
              | Some (tid, merged) =>
                  if negb (sc_stmt_reads_id tid b2_0) then Some (KSSeq merged b2_0, [tid])
                  else None
              | None => None
              end
          end
      end
  | None =>
      match rewrite_nested_sc_pair a b with
      | Some (tid, merged) => Some (merged, [tid])
      | None => None
      end
  end.

Fixpoint norm_nested_sc_aux (s : clight_stmt) : clight_stmt * list ident :=
  match s with
  | KSSeq a b =>
      let '(a1, ea) := norm_nested_sc_aux a in
      let '(b1, eb) := norm_nested_sc_aux b in
      match norm_nested_sc_seq_direct a b with
      | Some res => res
      | None =>
          if ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1 then
            (KSSeq a1 b1, ea ++ eb)
          else if ids_disjoint_stmt ea b then
            (KSSeq a1 b, ea)
          else if ids_disjoint_stmt eb a then
            (KSSeq a b1, eb)
          else (KSSeq a b, nil)
      end
  | KSIf c t f =>
      let '(t1, et) := norm_nested_sc_aux t in
      let '(f1, ef) := norm_nested_sc_aux f in
      if ids_disjoint_expr et c && ids_disjoint_stmt et f1 &&
         ids_disjoint_expr ef c && ids_disjoint_stmt ef t1 then
        (KSIf c t1 f1, et ++ ef)
      else if ids_disjoint_expr et c && ids_disjoint_stmt et f then
        (KSIf c t1 f, et)
      else if ids_disjoint_expr ef c && ids_disjoint_stmt ef t then
        (KSIf c t f1, ef)
      else (KSIf c t f, nil)
  | KSLoop b inc =>
      let '(b1, eb) := norm_nested_sc_aux b in
      let '(inc1, einc) := norm_nested_sc_aux inc in
      if ids_disjoint_stmt eb inc1 && ids_disjoint_stmt einc b1 then
        (KSLoop b1 inc1, eb ++ einc)
      else if ids_disjoint_stmt eb inc then
        (KSLoop b1 inc, eb)
      else if ids_disjoint_stmt einc b then
        (KSLoop b inc1, einc)
      else (KSLoop b inc, nil)
  | KSLabel l s1 =>
      let '(s1', e1) := norm_nested_sc_aux s1 in
      (KSLabel l s1', e1)
  | KSSwitch e cs =>
      let '(cs1, ecs) := norm_cases_with norm_nested_sc_aux e cs in
      (KSSwitch e cs1, ecs)
  | other => (other, nil)
  end.

Definition is_bool01_set_rhs (e : clight_expr) : bool :=
  match e with
  | KECast _ (BTint BIBool BUnsigned false) => true
  | KEConstInt v ty => is_i32_or_bool_nv ty && (Z.eqb v 0 || Z.eqb v 1)
  | _ => is_bool01_kexpr e
  end.

Definition is_self_bool_cast_stmt (t : Z) (s : clight_stmt) : bool :=
  match s with
  | KSSet t1 (KECast (KETemp t2 ty2) (BTint BIBool BUnsigned false)) =>
      Z.eqb t1 t && Z.eqb t2 t && is_i32_or_bool_nv ty2
  | _ => false
  end.

Fixpoint norm_strip_dup_bool_cast_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSSet t rhs) b =>
      let b' := norm_strip_dup_bool_cast_clight b in
      if is_bool01_set_rhs rhs then
        match b' with
        | KSSeq h tl =>
            if is_self_bool_cast_stmt t h then KSSeq (KSSet t rhs) tl
            else KSSeq (KSSet t rhs) b'
        | _ =>
            if is_self_bool_cast_stmt t b' then KSSet t rhs
            else KSSeq (KSSet t rhs) b'
        end
      else KSSeq (KSSet t rhs) b'
  | KSSeq a b =>
      KSSeq (norm_strip_dup_bool_cast_clight a) (norm_strip_dup_bool_cast_clight b)
  | KSIf c t f =>
      KSIf c (norm_strip_dup_bool_cast_clight t) (norm_strip_dup_bool_cast_clight f)
  | KSLoop b inc =>
      KSLoop (norm_strip_dup_bool_cast_clight b) (norm_strip_dup_bool_cast_clight inc)
  | KSSwitch c cs =>
      KSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_strip_dup_bool_cast_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_strip_dup_bool_cast_clight b)
  | other => other
  end.

Definition norm_nested_sc_pass (s : clight_stmt) : clight_stmt :=
  norm_reassoc_clight
    (fst (norm_nested_sc_aux (norm_strip_dup_bool_cast_clight (norm_reassoc_clight s)))).

Definition norm_nested_sc_clight (s : clight_stmt) : clight_stmt :=
  norm_nested_sc_pass (norm_nested_sc_pass (norm_nested_sc_pass
    (norm_nested_sc_pass (norm_nested_sc_pass s)))).

(* ========================================================================= *)
(* 4. Soundness proofs for Pass T3 (nested short-circuit + (_Bool)$t)        *)
(* ========================================================================= *)

Lemma is_bool01_kexpr_val : forall ge eenv le m e v,
  is_bool01_kexpr e = true ->
  Clight.eval_expr ge eenv le m (to_clight_expr e) v ->
  v = Vint Int.zero \/ v = Vint Int.one.
Proof.
  intros ge eenv le m e v Hbool Hev.
  destruct e as [v0 ty| | | | | | | |op a ty|op a b ty|a ty| | |]; simpl in Hbool; try discriminate.
  - destruct ty as [|[] [] []| | | | | | |]; try discriminate.
    apply orb_true_iff in Hbool as [Hz|Ho]; apply Z.eqb_eq in Hz || apply Z.eqb_eq in Ho; subst v0;
      inv Hev; [left; reflexivity | inv H | right; reflexivity | inv H].
  - destruct op; try discriminate; destruct ty as [|[] [] []| | | | | | |]; try discriminate.
    inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    lazymatch goal with Hs : Cop.sem_unary_operation _ _ _ _ = Some v |- _ =>
      unfold Cop.sem_unary_operation, Cop.sem_notbool in Hs;
      destruct (Cop.bool_val _ (Clight.typeof (to_clight_expr a)) m) as [[|]|]; inv Hs; [left|right]; reflexivity end.
  - destruct op; try discriminate; destruct ty as [|[] [] []| | | | | | |]; try discriminate;
      inv Hev; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end);
      lazymatch goal with Hs : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some v |- _ =>
        cbn [to_clight_binop Cop.sem_binary_operation] in Hs;
        unfold Cop.sem_cmp in Hs;
        destruct (Cop.classify_cmp (Clight.typeof (to_clight_expr a)) (Clight.typeof (to_clight_expr b)));
        [ unfold Cop.cmp_ptr, option_map in Hs; change Archi.ptr64 with true in Hs; (destruct (Val.cmplu_bool _ _ _ _) as [[|]|]; inv Hs; [right|left]; reflexivity)
        | destruct v2; try discriminate; unfold Cop.cmp_ptr, option_map in Hs; change Archi.ptr64 with true in Hs; try discriminate; (destruct (Val.cmplu_bool _ _ _ _) as [[|]|]; inv Hs; [right|left]; reflexivity)
        | destruct v1; try discriminate; unfold Cop.cmp_ptr, option_map in Hs; change Archi.ptr64 with true in Hs; try discriminate; (destruct (Val.cmplu_bool _ _ _ _) as [[|]|]; inv Hs; [right|left]; reflexivity)
        | destruct v2; try discriminate; unfold Cop.cmp_ptr, option_map in Hs; change Archi.ptr64 with true in Hs; try discriminate; (destruct (Val.cmplu_bool _ _ _ _) as [[|]|]; inv Hs; [right|left]; reflexivity)
        | destruct v1; try discriminate; unfold Cop.cmp_ptr, option_map in Hs; change Archi.ptr64 with true in Hs; try discriminate; (destruct (Val.cmplu_bool _ _ _ _) as [[|]|]; inv Hs; [right|left]; reflexivity)
        | unfold Cop.sem_binarith in Hs;
          destruct (Cop.classify_binarith _ _) as [sg|sg| | |]; try discriminate;
          destruct (Cop.sem_cast v1 _ _ _); try discriminate;
          destruct (Cop.sem_cast v2 _ _ _); try discriminate;
          destruct v0; try discriminate; destruct v3; try discriminate;
          try (destruct sg); inv Hs;
          match goal with |- Val.of_bool ?b = _ \/ _ => destruct b; [right|left]; reflexivity end ] end.
  - destruct ty as [|[] [] []| | | | | | |]; try discriminate.
    inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    lazymatch goal with Hs : Cop.sem_cast ?v1 _ _ _ = Some v |- _ =>
      unfold Cop.sem_cast, Cop.classify_cast in Hs;
      destruct (Clight.typeof (to_clight_expr a)) as [|[] ? ?| |[] ?| | | | |];
      simpl in Hs; change Archi.ptr64 with true in Hs; simpl in Hs; try discriminate;
      destruct v1; try discriminate;
      repeat (try congruence; match type of Hs with context [if ?b then _ else _] => destruct b end);
      try discriminate; inv Hs; try (left; reflexivity); right; reflexivity end.
Qed.

Lemma sem_cast_to_bool_of_bool_val : forall v ty m b,
  Cop.bool_val v ty m = Some b ->
  Cop.sem_cast v ty (Tint IBool Unsigned noattr) m = Some (Val.of_bool b).
Proof.
  intros v ty m b Hb; unfold Cop.bool_val, Cop.classify_bool in Hb;
  unfold Cop.sem_cast, Cop.classify_cast;
  destruct ty as [|[] ? ?| |[] ?| | | | |]; simpl in *; change Archi.ptr64 with true in *; simpl in *;
  try discriminate; destruct v; try discriminate;
  repeat (try congruence; match type of Hb with context [if ?c then _ else _] => destruct c end);
  try discriminate; inv Hb;
  repeat (try congruence; match goal with |- context [if ?c then _ else _] => destruct c end);
  try congruence; reflexivity.
Qed.

Lemma bool_val_of_bool_i32_or_bool : forall b ty m,
  is_i32_or_bool_nv ty = true ->
  Cop.bool_val (Val.of_bool b) (to_ctype ty) m = Some b.
Proof.
  intros [|] ty m Hty; destruct ty as [|[] [] []| | | | | | |]; simpl in Hty; try discriminate; reflexivity.
Qed.

Lemma subst_bool_if_sound : forall fe ge e t tb fb s s' le1 le2 m tr le2' m' out,
  subst_bool_if t tb fb s = Some s' ->
  sc_stmt_reads_id (pos_of_z t) tb = false ->
  sc_stmt_reads_id (pos_of_z t) fb = false ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id s' = true -> P id) ->
    ~ P (pos_of_z t) ->
    te_agree_on P le1 le2 ->
    ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt s') tr le2' m' out ->
    (exists tr1 tr2 m1 le1m le1' v b,
       tr = tr1 ** tr2 /\
       ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt s) tr1 le1m m1 Out_normal /\
       Maps.PTree.get (pos_of_z t) le1m = Some v /\
       (forall ty m0, is_i32_or_bool_nv ty = true -> Cop.bool_val v (to_ctype ty) m0 = Some b) /\
       ClightBigstep.exec_stmt fe ge e le1m m1 (to_clight_stmt (if b then tb else fb)) tr2 le1' m' out /\
       te_agree_on P le1' le2') \/
    (out <> Out_normal /\
     exists le1',
       ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt s) tr le1' m' out /\
       te_agree_on P le1' le2').
Proof.
  intros fe ge e t tb fb s; induction s as [| |id ke| | | |s1 IHs1 s2 IHs2|c s1 IHs1 s2 IHs2| | | | | | | |];
    intros s' le1 le2 m tr le2' m' out Hsub Htb Hfb P Hread HnotP Hag Hexec;
    cbn [subst_bool_if] in Hsub; try discriminate.
  - (* KSSet *)
    assert (Hbranch : forall ks v b,
      Clight.eval_expr ge e le1 m (to_clight_expr ke) v ->
      (forall ty m0, is_i32_or_bool_nv ty = true -> Cop.bool_val v (to_ctype ty) m0 = Some b) ->
      ks = (if b then tb else fb) ->
      (forall id, sc_stmt_reads_id id ks = true -> P id) ->
      ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt ks) tr le2' m' out ->
      id = t ->
      exists tr1 tr2 m1 le1m le1' v0 b0,
        tr = tr1 ** tr2 /\
        ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (KSSet id ke)) tr1 le1m m1 Out_normal /\
        Maps.PTree.get (pos_of_z t) le1m = Some v0 /\
        (forall ty m0, is_i32_or_bool_nv ty = true -> Cop.bool_val v0 (to_ctype ty) m0 = Some b0) /\
        ClightBigstep.exec_stmt fe ge e le1m m1 (to_clight_stmt (if b0 then tb else fb)) tr2 le1' m' out /\
        te_agree_on P le1' le2').
    { intros ks v b Hev Hbv Hks Hksr Hx ->.
      set (le1m := Maps.PTree.set (pos_of_z t) v le1).
      destruct (exec_stmt_te_agree fe ge e ks le2 le1m m tr le2' m' out Hx P Hksr) as [le1' [Hx1 Hag1]].
      - intros k Hk; unfold le1m; rewrite Maps.PTree.gso; [symmetry; apply Hag, Hk | intro Heq; subst; contradiction].
      - exists E0, tr, m, le1m, le1', v, b; repeat split; try reflexivity; try exact Hbv.
        + constructor; exact Hev.
        + unfold le1m; rewrite Maps.PTree.gss; reflexivity.
        + rewrite <- Hks; exact Hx1.
        + apply te_agree_on_sym; exact Hag1. }
    assert (Hbool_case : forall e0,
      ke = e0 -> id = t -> is_bool01_kexpr e0 = true -> s' = KSIf e0 tb fb ->
      (exists tr1 tr2 m1 le1m le1' v b,
         tr = tr1 ** tr2 /\
         ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (KSSet id ke)) tr1 le1m m1 Out_normal /\
         Maps.PTree.get (pos_of_z t) le1m = Some v /\
         (forall ty m0, is_i32_or_bool_nv ty = true -> Cop.bool_val v (to_ctype ty) m0 = Some b) /\
         ClightBigstep.exec_stmt fe ge e le1m m1 (to_clight_stmt (if b then tb else fb)) tr2 le1' m' out /\
         te_agree_on P le1' le2')).
    { intros e0 -> -> Hb0 ->; simpl in Hexec; inv Hexec.
      lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (to_clight_expr e0) ?v1,
        Hbv : Cop.bool_val ?v1 _ _ = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
        assert (Hev1 : Clight.eval_expr ge e le1 m (to_clight_expr e0) v1)
          by (eapply (proj1 (eval_expr_te_agree ge e m le2 le1)); [exact Hev | reflexivity | intros k Hk; symmetry; apply Hag, Hread; simpl; rewrite Hk; reflexivity]);
        pose proof (is_bool01_kexpr_val ge e le1 m e0 v1 Hb0 Hev1) as [Hv0 | Hv1]; subst v1;
        rewrite to_clight_expr_typeof in Hbv;
        [ assert (Hb : b = false)
            by (destruct e0 as [? ty| | | | | | | |op ? ty|op ? ? ty|? ty| | |]; try destruct op; simpl in Hb0; try discriminate;
                destruct ty as [|[] [] []| | | | | | |]; simpl in *; try discriminate; inv Hbv; reflexivity);
          subst b; eapply Hbranch with (ks := fb) (v := Vint Int.zero) (b := false);
            try exact Hev1; try reflexivity; try exact Hbr;
          [ intros ty m0 Hty; destruct ty as [|[] [] []| | | | | | |]; simpl in Hty; try discriminate; reflexivity
          | intros k Hk; apply Hread; simpl; rewrite Hk, !orb_true_r; reflexivity ]
        | assert (Hb : b = true)
            by (destruct e0 as [? ty| | | | | | | |op ? ty|op ? ? ty|? ty| | |]; try destruct op; simpl in Hb0; try discriminate;
                destruct ty as [|[] [] []| | | | | | |]; simpl in *; try discriminate; inv Hbv; reflexivity);
          subst b; eapply Hbranch with (ks := tb) (v := Vint Int.one) (b := true);
            try exact Hev1; try reflexivity; try exact Hbr;
          [ intros ty m0 Hty; destruct ty as [|[] [] []| | | | | | |]; simpl in Hty; try discriminate; reflexivity
          | intros k Hk; apply Hread; simpl; rewrite Hk, orb_true_r; reflexivity ] ] end. }
    destruct ke as [v ty| | | | | | | | | |a ty| | |];
      try (cbn [subst_bool_if] in Hsub; destruct (Z.eqb id t && is_bool01_kexpr _ && negb (sc_expr_reads_id (pos_of_z t) _)) eqn:Hg; [|discriminate];
           inversion Hsub; subst; repeat rewrite andb_true_iff in Hg; destruct Hg as [[Hid Hb0] _];
           apply Z.eqb_eq in Hid; left; eapply Hbool_case; eauto).
    + cbn [subst_bool_if] in Hsub.
      destruct (Z.eqb id t && is_i32_or_bool_nv ty) eqn:Hid; [|discriminate].
      apply andb_true_iff in Hid as [Hid _]; apply Z.eqb_eq in Hid; subst id.
      destruct (Z.eqb v 0) eqn:Hv0.
      * inversion Hsub; subst s'; apply Z.eqb_eq in Hv0; subst v; left.
        eapply Hbranch with (ks := fb) (v := Vint Int.zero) (b := false);
          try reflexivity; try exact Hread; try exact Hexec.
        -- apply Clight.eval_Econst_int.
        -- intros ty0 m0 Hty; destruct ty0 as [|[] [] []| | | | | | |]; simpl in Hty; try discriminate; reflexivity.
      * destruct (Z.eqb v 1) eqn:Hv1; [|discriminate]; inversion Hsub; subst s'; apply Z.eqb_eq in Hv1; subst v; left.
        eapply Hbranch with (ks := tb) (v := Vint Int.one) (b := true);
          try reflexivity; try exact Hread; try exact Hexec.
        -- apply Clight.eval_Econst_int.
        -- intros ty0 m0 Hty; destruct ty0 as [|[] [] []| | | | | | |]; simpl in Hty; try discriminate; reflexivity.
    + destruct ty as [|[] [] []| | | | | | |];
        try (cbn [subst_bool_if] in Hsub; simpl in Hsub; rewrite ?andb_false_r in Hsub; simpl in Hsub; first [discriminate | destruct (Z.eqb id t && is_bool01_kexpr _ && negb (sc_expr_reads_id (pos_of_z t) _)) eqn:Hg; [|discriminate];
             inversion Hsub; subst; repeat rewrite andb_true_iff in Hg; destruct Hg as [[Hid Hb0] _];
             apply Z.eqb_eq in Hid; left; eapply Hbool_case; eauto]).
      cbn [subst_bool_if] in Hsub.
      assert (Hcast_gen : (if Z.eqb id t && negb (sc_expr_reads_id (pos_of_z t) a) then Some (KSIf a tb fb) else None) = Some s' ->
        exists tr1 tr2 m1 le1m le1' v b,
          tr = tr1 ** tr2 /\
          ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (KSSet id (KECast a (BTint BIBool BUnsigned false)))) tr1 le1m m1 Out_normal /\
          Maps.PTree.get (pos_of_z t) le1m = Some v /\
          (forall ty m0, is_i32_or_bool_nv ty = true -> Cop.bool_val v (to_ctype ty) m0 = Some b) /\
          ClightBigstep.exec_stmt fe ge e le1m m1 (to_clight_stmt (if b then tb else fb)) tr2 le1' m' out /\
          te_agree_on P le1' le2').
      { intro Hc0; destruct (Z.eqb id t && negb (sc_expr_reads_id (pos_of_z t) a)) eqn:Hg; [|discriminate].
        apply andb_true_iff in Hg as [Hid _]; apply Z.eqb_eq in Hid; subst id; inversion Hc0; subst s'.
        simpl in Hexec; inv Hexec;
        lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (to_clight_expr a) ?v1,
          Hbv : Cop.bool_val ?v1 _ _ = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
          assert (Hev1 : Clight.eval_expr ge e le1 m (to_clight_expr a) v1)
            by (eapply (proj1 (eval_expr_te_agree ge e m le2 le1)); [exact Hev | reflexivity | intros k Hk; symmetry; apply Hag, Hread; simpl; rewrite Hk; reflexivity]);
          eapply Hbranch with (ks := if b then tb else fb) (v := Val.of_bool b) (b := b); try reflexivity; try (destruct b; exact Hbr);
          [ eapply Clight.eval_Ecast; [exact Hev1 | apply sem_cast_to_bool_of_bool_val; exact Hbv]
          | intros ty m0 Hty; apply bool_val_of_bool_i32_or_bool; exact Hty
          | intros k Hk; apply Hread; simpl; destruct b; rewrite Hk, !orb_true_r; reflexivity ] end. }
      assert (Hcast_const : forall vc sgc,
        a = KEConstInt vc (BTint BI32 sgc false) ->
        (if Z.eqb id t then if Z.eqb vc 0 then Some fb else if Z.eqb vc 1 then Some tb else None else None) = Some s' ->
        exists tr1 tr2 m1 le1m le1' v0 b0,
          tr = tr1 ** tr2 /\
          ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (KSSet id (KECast a (BTint BIBool BUnsigned false)))) tr1 le1m m1 Out_normal /\
          Maps.PTree.get (pos_of_z t) le1m = Some v0 /\
          (forall ty0 m0, is_i32_or_bool_nv ty0 = true -> Cop.bool_val v0 (to_ctype ty0) m0 = Some b0) /\
          ClightBigstep.exec_stmt fe ge e le1m m1 (to_clight_stmt (if b0 then tb else fb)) tr2 le1' m' out /\
          te_agree_on P le1' le2').
      { intros vc sgc -> Hc.
        destruct (Z.eqb id t) eqn:Hid; [|discriminate]; apply Z.eqb_eq in Hid; subst id.
        destruct (Z.eqb vc 0) eqn:Hv0.
        - inversion Hc; subst s'; apply Z.eqb_eq in Hv0; subst vc.
          eapply Hbranch with (ks := fb) (v := Vint Int.zero) (b := false); try reflexivity; try exact Hread; try exact Hexec.
          + eapply Clight.eval_Ecast; [constructor | destruct sgc; reflexivity].
          + intros ty0 m0 Hty; destruct ty0 as [|[] [] []| | | | | | |]; simpl in Hty; try discriminate; reflexivity.
        - destruct (Z.eqb vc 1) eqn:Hv1; [|discriminate]; inversion Hc; subst s'; apply Z.eqb_eq in Hv1; subst vc.
          eapply Hbranch with (ks := tb) (v := Vint Int.one) (b := true); try reflexivity; try exact Hread; try exact Hexec.
          + eapply Clight.eval_Ecast; [constructor | destruct sgc; reflexivity].
          + intros ty0 m0 Hty; destruct ty0 as [|[] [] []| | | | | | |]; simpl in Hty; try discriminate; reflexivity. }
      destruct a as [vc tyc| | | | | | | | | | | | |]; try (left; apply Hcast_gen; exact Hsub).
      destruct tyc as [|[] [] []| | | | | | |]; try (left; apply Hcast_gen; exact Hsub);
        (left; eapply Hcast_const; [reflexivity | exact Hsub]).
  - (* KSSeq *)
    destruct (negb (sc_stmt_reads_id (pos_of_z t) s1)) eqn:H1; [|discriminate].
    destruct (subst_bool_if t tb fb s2) as [s2'|] eqn:Hs2; [|discriminate].
    inversion Hsub; subst s'; simpl in Hexec; inv Hexec.
    + lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s1) ?t1 ?le1' ?m1 Out_normal,
        Hb : ClightBigstep.exec_stmt _ _ _ ?le1' ?m1 (to_clight_stmt s2') ?t2 _ _ _ |- _ =>
        destruct (exec_stmt_te_agree fe ge e s1 le2 le1 m t1 le1' m1 Out_normal Ha P
                    (fun k Hk => Hread k (orb_true_intro _ _ (or_introl Hk))) (te_agree_on_sym _ _ _ Hag)) as [le1a [Hx1 Haga]];
        destruct (IHs2 s2' le1a le1' m1 t2 le2' m' out eq_refl Htb Hfb P
                    (fun k Hk => Hread k (orb_true_intro _ _ (or_intror Hk))) HnotP
                    (te_agree_on_sym _ _ _ Haga) Hb)
          as [[tr1 [tr2 [m2 [le1m [le1f [v [b [Htr [Hx2 [Hget [Hbv [Hbr Hagf]]]]]]]]]]]] | [Hno [le1f [Hx2 Hagf]]]];
        [ left; exists (t1 ** tr1), tr2, m2, le1m, le1f, v, b; repeat split; try (subst; rewrite Eapp_assoc; reflexivity); try assumption;
          eapply ClightBigstep.exec_Sseq_1; [exact Hx1 | exact Hx2]
        | right; split; [exact Hno | exists le1f; split; [eapply ClightBigstep.exec_Sseq_1; [exact Hx1 | exact Hx2] | exact Hagf]] ] end.
    + lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s1) _ _ _ _, Hno : out <> Out_normal |- _ =>
        destruct (exec_stmt_te_agree fe ge e s1 le2 le1 m tr le2' m' out Ha P
                    (fun k Hk => Hread k (orb_true_intro _ _ (or_introl Hk))) (te_agree_on_sym _ _ _ Hag)) as [le1a [Hx1 Haga]];
        right; split; [exact Hno | exists le1a; split; [apply ClightBigstep.exec_Sseq_2; [exact Hx1 | exact Hno] | apply te_agree_on_sym; exact Haga]] end.
  - (* KSIf *)
    destruct (negb (sc_expr_reads_id (pos_of_z t) c)) eqn:Hc; [|discriminate].
    destruct (subst_bool_if t tb fb s1) as [s1'|] eqn:Hs1; [|discriminate].
    destruct (subst_bool_if t tb fb s2) as [s2'|] eqn:Hs2; [|discriminate].
    inversion Hsub; subst s'; simpl in Hexec; inv Hexec.
    lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (to_clight_expr c) ?v1,
      Hbv : Cop.bool_val ?v1 _ _ = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      assert (Hevc : Clight.eval_expr ge e le1 m (to_clight_expr c) v1)
        by (eapply (proj1 (eval_expr_te_agree ge e m le2 le1)); [exact Hev | reflexivity | intros k Hk; symmetry; apply Hag, Hread; simpl; rewrite Hk; reflexivity]);
      destruct b;
      [ destruct (IHs1 s1' le1 le2 m tr le2' m' out eq_refl Htb Hfb P
                    (fun k Hk => Hread k ltac:(simpl; rewrite Hk, orb_true_r; reflexivity)) HnotP Hag Hbr)
          as [[tr1 [tr2 [m1 [le1m [le1f [v [b0 [Htr [Hx1 [Hget [Hbv0 [Hbr0 Hagf]]]]]]]]]]]] | [Hno [le1f [Hx1 Hagf]]]];
        [ left; exists tr1, tr2, m1, le1m, le1f, v, b0; repeat split; try assumption; eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption
        | right; split; [exact Hno | exists le1f; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption | exact Hagf]] ]
      | destruct (IHs2 s2' le1 le2 m tr le2' m' out eq_refl Htb Hfb P
                    (fun k Hk => Hread k ltac:(simpl; rewrite Hk, !orb_true_r; reflexivity)) HnotP Hag Hbr)
          as [[tr1 [tr2 [m1 [le1m [le1f [v [b0 [Htr [Hx2 [Hget [Hbv0 [Hbr0 Hagf]]]]]]]]]]]] | [Hno [le1f [Hx2 Hagf]]]];
        [ left; exists tr1, tr2, m1, le1m, le1f, v, b0; repeat split; try assumption; eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption
        | right; split; [exact Hno | exists le1f; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption | exact Hagf]] ] ] end.
Qed.

Lemma rewrite_nested_sc_pair_sound : forall fe ge e s1 s2 tid merged le1 le2 m tr le2' m' out,
  rewrite_nested_sc_pair s1 s2 = Some (tid, merged) ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id merged = true -> P id) ->
    ~ P tid ->
    te_agree_on P le1 le2 ->
    ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt merged) tr le2' m' out ->
    exists le1',
      ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\
      te_agree_on P le1' le2'.
Proof.
  intros fe ge e s1 s2 tid merged le1 le2 m tr le2' m' out Hrw P Hread HnotP Hag Hexec.
  unfold rewrite_nested_sc_pair in Hrw.
  destruct (extract_if_temp_cond s2) as [[[[t ty] tb] fb]|] eqn:Hex; [|discriminate].
  destruct (negb (sc_stmt_reads_id (pos_of_z t) tb) && negb (sc_stmt_reads_id (pos_of_z t) fb)) eqn:Hnr; [|discriminate].
  apply andb_true_iff in Hnr as [Hntb Hnfb]; apply negb_true_iff in Hntb; apply negb_true_iff in Hnfb.
  destruct (subst_bool_if t tb fb s1) as [m0|] eqn:Hsub; [|discriminate].
  destruct (negb (sc_stmt_reads_id (pos_of_z t) m0)) eqn:Hnm; [|discriminate].
  inversion Hrw; subst tid merged.
  destruct (subst_bool_if_sound fe ge e t tb fb s1 m0 le1 le2 m tr le2' m' out
              Hsub Hntb Hnfb P Hread HnotP Hag Hexec)
    as [[tr1 [tr2 [m1 [le1m [le1' [v [b [Htr [Hx1 [Hget [Hbv [Hbr Hag']]]]]]]]]]]] | [Hno [le1' [Hx1 Hag']]]].
  - exists le1'; split; [|exact Hag']; subst tr.
    eapply ClightBigstep.exec_Sseq_1; [exact Hx1|].
    unfold extract_if_temp_cond in Hex; destruct s2 as [| | | | | | |c tb0 fb0| | | | | | | |]; try discriminate;
      destruct c as [| | | | |tc tyc| | |op e0 tyc| | | | |]; try discriminate;
      [ destruct (Z.gtb tc 0 && is_i32_or_bool_nv tyc) eqn:Hg; [|discriminate];
        apply andb_true_iff in Hg as [_ Hty]; inversion Hex; subst;
        eapply ClightBigstep.exec_Sifthenelse with (b := b);
        [ constructor; exact Hget | exact (Hbv ty m1 Hty) | destruct b; exact Hbr ]
      | destruct op; try discriminate; destruct e0 as [| | | | |tc ty1| | | | | | | |]; try discriminate;
        destruct tyc as [|[] [] []| | | | | | |]; try discriminate;
        destruct (Z.gtb tc 0 && is_i32_or_bool_nv ty1) eqn:Hg; [|discriminate];
        apply andb_true_iff in Hg as [_ Hty]; inversion Hex; subst;
        eapply ClightBigstep.exec_Sifthenelse with (b := negb b);
        [ eapply Clight.eval_Eunop; [constructor; exact Hget | unfold Cop.sem_unary_operation, Cop.sem_notbool; simpl; rewrite (Hbv ty m1 Hty); reflexivity]
        | destruct b; reflexivity
        | destruct b; exact Hbr ] ].
  - exists le1'; split; [apply ClightBigstep.exec_Sseq_2; [exact Hx1 | exact Hno] | exact Hag'].
Qed.

Lemma rewrite_nested_sc_triple_sound : forall fe ge e s1 s2 s3 tid merged le1 le2 m tr le2' m' out,
  rewrite_nested_sc_triple s1 s2 s3 = Some (tid, merged) ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id merged = true -> P id) ->
    ~ P tid ->
    te_agree_on P le1 le2 ->
    ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt merged) tr le2' m' out ->
    exists le1',
      ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (KSSeq s1 (KSSeq s2 s3))) tr le1' m' out /\
      te_agree_on P le1' le2'.
Proof.
  intros fe ge e s1 s2 s3 tid merged le1 le2 m tr le2' m' out Hrw P Hread HnotP Hag Hexec.
  unfold rewrite_nested_sc_triple in Hrw.
  destruct s2 as [| |t2 ke| | | | | | | | | | | | |]; try discriminate.
  destruct ke as [| | | | | | | | | |e0 tyc| | |]; try discriminate.
  destruct e0 as [| | | | |t1 ty1| | | | | | | |]; try discriminate.
  destruct tyc as [|[] [] []| | | | | | |]; try discriminate.
  destruct (extract_if_temp_cond s3) as [[[[t3 ty3] tb] fb]|] eqn:Hex; [|discriminate].
  destruct (Z.gtb t1 0 && Z.eqb t1 t2 && Z.eqb t1 t3 && is_i32_or_bool_nv ty1 &&
            negb (sc_stmt_reads_id (pos_of_z t1) tb) && negb (sc_stmt_reads_id (pos_of_z t1) fb)) eqn:Hg; [|discriminate].
  repeat rewrite andb_true_iff in Hg; destruct Hg as [[[[[_ H12] H13] Hty1] Hntb] Hnfb].
  apply Z.eqb_eq in H12; apply Z.eqb_eq in H13; apply negb_true_iff in Hntb; apply negb_true_iff in Hnfb; subst t2 t3.
  destruct (subst_bool_if t1 tb fb s1) as [m0|] eqn:Hsub; [|discriminate].
  destruct (negb (sc_stmt_reads_id (pos_of_z t1) m0)) eqn:Hnm; [|discriminate].
  inversion Hrw; subst tid merged.
  destruct (subst_bool_if_sound fe ge e t1 tb fb s1 m0 le1 le2 m tr le2' m' out
              Hsub Hntb Hnfb P Hread HnotP Hag Hexec)
    as [[tr1 [tr2 [m1 [le1m [le1' [v [b [Htr [Hx1 [Hget [Hbv [Hbr Hag']]]]]]]]]]]] | [Hno [le1' [Hx1 Hag']]]].
  - set (le1m2 := Maps.PTree.set (pos_of_z t1) (Val.of_bool b) le1m).
    destruct (exec_stmt_te_agree fe ge e (if b then tb else fb) le1m le1m2 m1 tr2 le1' m' out Hbr
                (fun id => id <> pos_of_z t1)) as [le1'' [Hbr2 Hag2]].
    + intros id Hid Heq; subst id; destruct b; [rewrite Hntb in Hid | rewrite Hnfb in Hid]; discriminate.
    + intros id Hid; unfold le1m2; rewrite Maps.PTree.gso by exact Hid; reflexivity.
    + exists le1''; split.
      * subst tr; eapply ClightBigstep.exec_Sseq_1; [exact Hx1|].
        rewrite <- (E0_left tr2); eapply ClightBigstep.exec_Sseq_1.
        -- constructor; eapply Clight.eval_Ecast; [constructor; exact Hget|].
           apply sem_cast_to_bool_of_bool_val; exact (Hbv ty1 m1 Hty1).
        -- unfold extract_if_temp_cond in Hex; destruct s3 as [| | | | | | |c tb0 fb0| | | | | | | |]; try discriminate;
             destruct c as [| | | | |tc tyc| | |op e0 tyc| | | | |]; try discriminate;
             [ destruct (Z.gtb tc 0 && is_i32_or_bool_nv tyc) eqn:Hg3; [|discriminate];
               apply andb_true_iff in Hg3 as [_ Hty3]; inversion Hex; subst;
               eapply ClightBigstep.exec_Sifthenelse with (b := b);
               [ apply Clight.eval_Etempvar; unfold le1m2; rewrite Maps.PTree.gss; reflexivity
               | apply bool_val_of_bool_i32_or_bool; exact Hty3
               | destruct b; exact Hbr2 ]
             | destruct op; try discriminate; destruct e0 as [| | | | |tc ty0| | | | | | | |]; try discriminate;
               destruct tyc as [|[] [] []| | | | | | |]; try discriminate;
               destruct (Z.gtb tc 0 && is_i32_or_bool_nv ty0) eqn:Hg3; [|discriminate];
               apply andb_true_iff in Hg3 as [_ Hty3]; inversion Hex; subst;
               eapply ClightBigstep.exec_Sifthenelse with (b := negb b);
               [ eapply Clight.eval_Eunop;
                 [ apply Clight.eval_Etempvar; unfold le1m2; rewrite Maps.PTree.gss; reflexivity
                 | unfold Cop.sem_unary_operation, Cop.sem_notbool; simpl; rewrite (bool_val_of_bool_i32_or_bool b ty3 m1 Hty3); reflexivity ]
               | destruct b; reflexivity
               | destruct b; exact Hbr2 ] ].
      * intros id Hid; rewrite <- (Hag2 id ltac:(intro Heq; subst; contradiction)); apply Hag', Hid.
  - exists le1'; split; [apply ClightBigstep.exec_Sseq_2; [exact Hx1 | exact Hno] | exact Hag'].
Qed.

Lemma norm_nested_sc_aux_no_read : forall s s' ex,
  norm_nested_sc_aux s = (s', ex) ->
  forall id, In id ex -> sc_stmt_reads_id id s' = false.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros s' ex Haux id Hin; simpl in Haux;
    try (inversion Haux; subst; inversion Hin).
  - (* KSSeq *)
    destruct (norm_nested_sc_aux s1) as [a1 ea] eqn:Ha; destruct (norm_nested_sc_aux s2) as [b1 eb] eqn:Hb.
    assert (Hrw_nr : forall x y tid m0, rewrite_nested_sc_pair x y = Some (tid, m0) -> sc_stmt_reads_id tid m0 = false).
    { intros x y tid m0 H; unfold rewrite_nested_sc_pair in H; destruct (extract_if_temp_cond y) as [[[[? ?] ?] ?]|]; try discriminate;
      destruct (negb _ && negb _); try discriminate; destruct (subst_bool_if _ _ _ x); try discriminate;
      destruct (negb (sc_stmt_reads_id _ _)) eqn:En; try discriminate; inversion H; subst; apply negb_true_iff; exact En. }
    assert (Hrwt_nr : forall x y z tid m0, rewrite_nested_sc_triple x y z = Some (tid, m0) -> sc_stmt_reads_id tid m0 = false).
    { intros x y z tid m0 H; unfold rewrite_nested_sc_triple in H;
      destruct y as [| |? ke| | | | | | | | | | | | |]; try discriminate; destruct ke as [| | | | | | | | | |e ty| | |]; try discriminate; destruct e; try discriminate;
      destruct ty as [|[] [] []| | | | | | |]; try discriminate;
      destruct (extract_if_temp_cond z) as [[[[? ?] ?] ?]|]; try discriminate;
      destruct (_ && _ && _ && _ && _ && _); try discriminate; destruct (subst_bool_if _ _ _ x); try discriminate;
      destruct (negb (sc_stmt_reads_id _ _)) eqn:En; try discriminate; inversion H; subst; apply negb_true_iff; exact En. }
    destruct (norm_nested_sc_seq_direct s1 s2) as [[ds dex]|] eqn:Hdir.
    + inversion Haux; subst ds dex; unfold norm_nested_sc_seq_direct in Hdir.
      destruct (is_ksseq s2) as [[b1_0 b2_0]|] eqn:Hs2.
      * destruct (is_ksseq b2_0) as [[b2_1 b3_0]|] eqn:Hb2.
        -- destruct (rewrite_nested_sc_triple s1 b1_0 b2_1) as [[tid merged]|] eqn:Hrwt.
           ++ destruct (negb (sc_stmt_reads_id tid b3_0)) eqn:Hnr; [|discriminate];
              inversion Hdir; subst; destruct Hin as [<-|[]]; simpl;
              rewrite (Hrwt_nr _ _ _ _ _ Hrwt), (proj1 (negb_true_iff _) Hnr); reflexivity.
           ++ destruct (rewrite_nested_sc_pair s1 b1_0) as [[tid merged]|] eqn:Hrw; [|discriminate];
              destruct (negb (sc_stmt_reads_id tid (KSSeq b2_1 b3_0))) eqn:Hnr; [|discriminate];
              inversion Hdir; subst; destruct Hin as [<-|[]]; simpl;
              rewrite (Hrw_nr _ _ _ _ Hrw); apply negb_true_iff in Hnr; simpl in Hnr; rewrite Hnr; reflexivity.
        -- destruct (rewrite_nested_sc_triple s1 b1_0 b2_0) as [[tid merged]|] eqn:Hrwt.
           ++ inversion Hdir; subst; destruct Hin as [<-|[]]; eapply Hrwt_nr; exact Hrwt.
           ++ destruct (rewrite_nested_sc_pair s1 b1_0) as [[tid merged]|] eqn:Hrw; [|discriminate];
              destruct (negb (sc_stmt_reads_id tid b2_0)) eqn:Hnr; [|discriminate];
              inversion Hdir; subst; destruct Hin as [<-|[]]; simpl;
              rewrite (Hrw_nr _ _ _ _ Hrw), (proj1 (negb_true_iff _) Hnr); reflexivity.
      * destruct (rewrite_nested_sc_pair s1 s2) as [[tid merged]|] eqn:Hrw; [|discriminate];
        inversion Hdir; subst; destruct Hin as [<-|[]]; eapply Hrw_nr; exact Hrw.
    + destruct (ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1) eqn:E1.
      * inversion Haux; subst; apply andb_true_iff in E1 as [Hab Hba]; simpl;
        apply in_app_iff in Hin as [Hin|Hin];
        [ rewrite (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ Hab Hin); reflexivity
        | rewrite (ids_disjoint_stmt_in _ _ _ Hba Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity ].
      * destruct (ids_disjoint_stmt ea s2) eqn:E2.
        -- inversion Haux; subst; simpl; rewrite (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ E2 Hin); reflexivity.
        -- destruct (ids_disjoint_stmt eb s1) eqn:E3; inversion Haux; subst;
             [ simpl; rewrite (ids_disjoint_stmt_in _ _ _ E3 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity | contradiction ].
  - (* KSIf *)
    destruct (norm_nested_sc_aux s1) as [t1 et] eqn:Ht; destruct (norm_nested_sc_aux s2) as [f1 ef] eqn:Hf.
    destruct (ids_disjoint_expr et c && ids_disjoint_stmt et f1 && ids_disjoint_expr ef c && ids_disjoint_stmt ef t1) eqn:E1.
    + inversion Haux; subst; repeat rewrite andb_true_iff in E1; destruct E1 as [[[H1 H2] H3] H4]; simpl;
      apply in_app_iff in Hin as [Hin|Hin];
      [ rewrite (ids_disjoint_expr_in _ _ _ H1 Hin), (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ H2 Hin); reflexivity
      | rewrite (ids_disjoint_expr_in _ _ _ H3 Hin), (ids_disjoint_stmt_in _ _ _ H4 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity ].
    + destruct (ids_disjoint_expr et c && ids_disjoint_stmt et s2) eqn:E2.
      * inversion Haux; subst; apply andb_true_iff in E2 as [H1 H2]; simpl;
        rewrite (ids_disjoint_expr_in _ _ _ H1 Hin), (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ H2 Hin); reflexivity.
      * destruct (ids_disjoint_expr ef c && ids_disjoint_stmt ef s1) eqn:E3; inversion Haux; subst; [|contradiction];
        apply andb_true_iff in E3 as [H1 H2]; simpl;
        rewrite (ids_disjoint_expr_in _ _ _ H1 Hin), (ids_disjoint_stmt_in _ _ _ H2 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity.
  - (* KSLoop *)
    destruct (norm_nested_sc_aux s1) as [b1 eb] eqn:Hb; destruct (norm_nested_sc_aux s2) as [inc1 einc] eqn:Hi.
    destruct (ids_disjoint_stmt eb inc1 && ids_disjoint_stmt einc b1) eqn:E1.
    + inversion Haux; subst; apply andb_true_iff in E1 as [H1 H2]; simpl;
      apply in_app_iff in Hin as [Hin|Hin];
      [ rewrite (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ H1 Hin); reflexivity
      | rewrite (ids_disjoint_stmt_in _ _ _ H2 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity ].
    + destruct (ids_disjoint_stmt eb s2) eqn:E2.
      * inversion Haux; subst; simpl; rewrite (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ E2 Hin); reflexivity.
      * destruct (ids_disjoint_stmt einc s1) eqn:E3; inversion Haux; subst;
          [ simpl; rewrite (ids_disjoint_stmt_in _ _ _ E3 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity | contradiction ].
  - (* KSSwitch *)
    destruct (norm_cases_with norm_nested_sc_aux c cases) as [cs1 ecs] eqn:Hnc; inversion Haux; subst.
    rewrite sc_stmt_reads_id_switch.
    assert (Hf : forall k b b' eb, In (k, b) cases -> norm_nested_sc_aux b = (b', eb) ->
      forall id0, In id0 eb -> sc_stmt_reads_id id0 b' = false).
    { clear - H; induction cases as [|[k0 b0] tl IHc]; intros k b b' eb Hin0; [inversion Hin0|].
      destruct H as [Hb0 Htl]; destruct Hin0 as [Heq|Hin0]; [inversion Heq; subst; apply Hb0 | exact (IHc Htl k b b' eb Hin0)]. }
    destruct (norm_cases_with_no_read norm_nested_sc_aux c cases cs1 ex Hf Hnc id Hin) as [He Hcs];
    rewrite He, Hcs; reflexivity.
  - (* KSLabel *)
    destruct (norm_nested_sc_aux s) as [s1' e1] eqn:Hs; inversion Haux; subst; simpl; eapply IHs; [exact eq_refl | exact Hin].
Qed.

Lemma norm_nested_sc_aux_sound : forall fe ge eenv s s' ex,
  norm_nested_sc_aux s = (s', ex) ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id s' = true -> P id) ->
    (forall id, In id ex -> ~ P id) ->
    forall le1 le2 m tr le2' m' out,
      te_agree_on P le1 le2 ->
      ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt s') tr le2' m' out ->
      exists le1',
        ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt s) tr le1' m' out /\
        te_agree_on P le1' le2'.
Proof.
  intros fe ge eenv s; induction s using clight_stmt_ind_full;
    intros s' ex Haux P Hread HnotP le1 le2 m tr le2' m' out Hag Hexec; simpl in Haux;
    try (inversion Haux; subst;
         destruct (exec_stmt_te_agree fe ge eenv _ le2 le1 m tr le2' m' out Hexec P Hread (te_agree_on_sym _ _ _ Hag)) as [l1' [H1 H2]];
         exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2]; fail).
  - (* KSSeq *)
    destruct (norm_nested_sc_aux s1) as [a1 ea] eqn:Ha; destruct (norm_nested_sc_aux s2) as [b1 eb] eqn:Hb.
    assert (Hseq_pair_tail : forall b1_0 b_rest tid merged,
      rewrite_nested_sc_pair s1 b1_0 = Some (tid, merged) ->
      s' = KSSeq merged b_rest -> ex = [tid] ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 (KSSeq b1_0 b_rest))) tr le1' m' out /\ te_agree_on P le1' le2').
    { intros b1_0 b_rest tid merged Hrw -> ->; simpl in Hexec; inv Hexec.
      - lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt merged) ?t1 ?le1' ?m1 Out_normal,
          Hb : ClightBigstep.exec_stmt _ _ _ ?le1' ?m1 (to_clight_stmt b_rest) ?t2 _ _ _ |- _ =>
          destruct (rewrite_nested_sc_pair_sound fe ge eenv s1 b1_0 tid merged le1 le2 m t1 le1' m1 Out_normal Hrw P
                      (fun k Hk => Hread k (orb_true_intro _ _ (or_introl Hk))) (HnotP tid (or_introl eq_refl)) Hag Ha) as [l1m [H1m Hagm]];
          destruct (exec_stmt_te_agree fe ge eenv b_rest le1' l1m m1 t2 le2' m' out Hb P
                      (fun k Hk => Hread k (orb_true_intro _ _ (or_intror Hk))) (te_agree_on_sym _ _ _ Hagm)) as [l1' [H2' Hag']];
          exists l1'; split; [apply exec_stmt_seq_assoc_l2r; eapply ClightBigstep.exec_Sseq_1; eassumption | apply te_agree_on_sym; exact Hag'] end.
      - lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt merged) _ _ _ _ |- _ =>
          destruct (rewrite_nested_sc_pair_sound fe ge eenv s1 b1_0 tid merged le1 le2 m tr le2' m' out Hrw P
                      (fun k Hk => Hread k (orb_true_intro _ _ (or_introl Hk))) (HnotP tid (or_introl eq_refl)) Hag Ha) as [l1' [H1' Hag']];
          exists l1'; split; [apply exec_stmt_seq_assoc_l2r; apply ClightBigstep.exec_Sseq_2; assumption | exact Hag'] end. }
    assert (Hseq_triple_tail : forall b1_0 b2_0 b3_0 tid merged,
      rewrite_nested_sc_triple s1 b1_0 b2_0 = Some (tid, merged) ->
      s' = KSSeq merged b3_0 -> ex = [tid] ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 (KSSeq b1_0 (KSSeq b2_0 b3_0)))) tr le1' m' out /\ te_agree_on P le1' le2').
    { intros b1_0 b2_0 b3_0 tid merged Hrw -> ->; simpl in Hexec; inv Hexec.
      - lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt merged) ?t1 ?le1' ?m1 Out_normal,
          Hb : ClightBigstep.exec_stmt _ _ _ ?le1' ?m1 (to_clight_stmt b3_0) ?t2 _ _ _ |- _ =>
          destruct (rewrite_nested_sc_triple_sound fe ge eenv s1 b1_0 b2_0 tid merged le1 le2 m t1 le1' m1 Out_normal Hrw P
                      (fun k Hk => Hread k (orb_true_intro _ _ (or_introl Hk))) (HnotP tid (or_introl eq_refl)) Hag Ha) as [l1m [H1m Hagm]];
          destruct (exec_stmt_te_agree fe ge eenv b3_0 le1' l1m m1 t2 le2' m' out Hb P
                      (fun k Hk => Hread k (orb_true_intro _ _ (or_intror Hk))) (te_agree_on_sym _ _ _ Hagm)) as [l1' [H2' Hag']];
          exists l1'; split; [|apply te_agree_on_sym; exact Hag'];
          simpl in H1m; inv H1m;
          [ lazymatch goal with Hx1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s1) _ _ _ Out_normal,
              Hx23 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence (to_clight_stmt b1_0) (to_clight_stmt b2_0)) _ _ _ Out_normal |- _ =>
              inv Hx23;
              [ lazymatch goal with Hx2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt b1_0) _ _ _ Out_normal,
                  Hx3 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt b2_0) _ _ _ Out_normal |- _ =>
                  repeat rewrite Eapp_assoc; eapply ClightBigstep.exec_Sseq_1; [exact Hx1|];
                  eapply ClightBigstep.exec_Sseq_1; [exact Hx2|];
                  eapply ClightBigstep.exec_Sseq_1; [exact Hx3 | exact H2'] end
              | contradiction ] end
          | contradiction ] end.
      - lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt merged) _ _ _ _, Hno : out <> Out_normal |- _ =>
          destruct (rewrite_nested_sc_triple_sound fe ge eenv s1 b1_0 b2_0 tid merged le1 le2 m tr le2' m' out Hrw P
                      (fun k Hk => Hread k (orb_true_intro _ _ (or_introl Hk))) (HnotP tid (or_introl eq_refl)) Hag Ha) as [l1' [H1' Hag']];
          exists l1'; split; [|exact Hag'];
          simpl in H1'; inv H1';
          [ lazymatch goal with Hx1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s1) _ _ _ Out_normal,
              Hx23 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence (to_clight_stmt b1_0) (to_clight_stmt b2_0)) _ _ _ out |- _ =>
              inv Hx23;
              [ lazymatch goal with Hx2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt b1_0) _ _ _ Out_normal,
                  Hx3 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt b2_0) _ _ _ out |- _ =>
                  eapply ClightBigstep.exec_Sseq_1; [exact Hx1|];
                  eapply ClightBigstep.exec_Sseq_1; [exact Hx2|];
                  apply ClightBigstep.exec_Sseq_2; [exact Hx3 | exact Hno] end
              | lazymatch goal with Hx2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt b1_0) _ _ _ out |- _ =>
                  eapply ClightBigstep.exec_Sseq_1; [exact Hx1|]; apply ClightBigstep.exec_Sseq_2; [exact Hx2 | exact Hno] end ] end
          | apply ClightBigstep.exec_Sseq_2; assumption ] end. }
    destruct (norm_nested_sc_seq_direct s1 s2) as [[ds dex]|] eqn:Hdir.
    + inversion Haux; subst ds dex; unfold norm_nested_sc_seq_direct in Hdir.
      destruct (is_ksseq s2) as [[b1_0 b2_0]|] eqn:Hs2.
      * assert (Hs2eq : s2 = KSSeq b1_0 b2_0) by (destruct s2; simpl in Hs2; try discriminate; inversion Hs2; reflexivity); subst s2.
        destruct (is_ksseq b2_0) as [[b2_1 b3_0]|] eqn:Hb2.
        -- assert (Hb2eq : b2_0 = KSSeq b2_1 b3_0) by (destruct b2_0; simpl in Hb2; try discriminate; inversion Hb2; reflexivity); subst b2_0.
           destruct (rewrite_nested_sc_triple s1 b1_0 b2_1) as [[tid merged]|] eqn:Hrwt.
           ++ destruct (negb (sc_stmt_reads_id tid b3_0)); [|discriminate]; inversion Hdir; subst;
              eapply Hseq_triple_tail; [exact Hrwt | reflexivity | reflexivity].
           ++ destruct (rewrite_nested_sc_pair s1 b1_0) as [[tid merged]|] eqn:Hrw; [|discriminate];
              destruct (negb (sc_stmt_reads_id tid (KSSeq b2_1 b3_0))); [|discriminate]; inversion Hdir; subst;
              eapply Hseq_pair_tail; [exact Hrw | reflexivity | reflexivity].
        -- destruct (rewrite_nested_sc_triple s1 b1_0 b2_0) as [[tid merged]|] eqn:Hrwt.
           ++ inversion Hdir; subst; eapply rewrite_nested_sc_triple_sound;
              [exact Hrwt | exact Hread | apply HnotP; left; reflexivity | exact Hag | exact Hexec].
           ++ destruct (rewrite_nested_sc_pair s1 b1_0) as [[tid merged]|] eqn:Hrw; [|discriminate];
              destruct (negb (sc_stmt_reads_id tid b2_0)); [|discriminate]; inversion Hdir; subst;
              eapply Hseq_pair_tail; [exact Hrw | reflexivity | reflexivity].
      * destruct (rewrite_nested_sc_pair s1 s2) as [[tid merged]|] eqn:Hrw; [|discriminate];
        inversion Hdir; subst; eapply rewrite_nested_sc_pair_sound;
        [exact Hrw | exact Hread | apply HnotP; left; reflexivity | exact Hag | exact Hexec].
    + assert (Hseq_run : forall a2 b2,
        (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 ->
          ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt a2) t0 l2' m0' o0 ->
          exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s1) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
        (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 ->
          ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt b2) t0 l2' m0' o0 ->
          exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s2) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
        ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt (KSSeq a2 b2)) tr le2' m' out ->
        exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2').
      { intros a2 b2 Hsa Hsb Hxs; simpl in Hxs; inv Hxs;
        [ lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt a2) _ _ _ Out_normal,
            Hb : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt b2) _ _ _ _ |- _ =>
            destruct (Hsa _ _ _ _ _ _ _ Hag Ha) as [l1m [H1m Hagm]]; destruct (Hsb _ _ _ _ _ _ _ Hagm Hb) as [l1' [H2' Hag']];
            exists l1'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag'] end
        | lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt a2) _ _ _ _ |- _ =>
            destruct (Hsa _ _ _ _ _ _ _ Hag Ha) as [l1' [H1' Hag']];
            exists l1'; split; [apply ClightBigstep.exec_Sseq_2; assumption | exact Hag'] end ]. }
      destruct (ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1) eqn:E1.
      * inversion Haux; subst; eapply Hseq_run; [| |exact Hexec];
        [ intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | intros id Hin; apply HnotP, in_app_iff; left; exact Hin | eassumption | eassumption]
        | intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | eassumption | eassumption] ].
      * destruct (ids_disjoint_stmt ea s2) eqn:E2.
        -- inversion Haux; subst; eapply Hseq_run; [| |exact Hexec];
           [ intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | exact HnotP | eassumption | eassumption]
           | intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0;
             destruct (exec_stmt_te_agree fe ge eenv s2 l2 l1 m0 t0 l2' m0' o0 Hx0 P (fun id Hid => Hread id (orb_true_intro _ _ (or_intror Hid))) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]];
             exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2] ].
        -- destruct (ids_disjoint_stmt eb s1) eqn:E3; inversion Haux; subst.
           ++ eapply Hseq_run; [| |exact Hexec];
              [ intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0;
                destruct (exec_stmt_te_agree fe ge eenv s1 l2 l1 m0 t0 l2' m0' o0 Hx0 P (fun id Hid => Hread id (orb_true_intro _ _ (or_introl Hid))) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]];
                exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2]
              | intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption] ].
           ++ destruct (exec_stmt_te_agree fe ge eenv (KSSeq s1 s2) le2 le1 m tr le2' m' out Hexec P Hread (te_agree_on_sym _ _ _ Hag)) as [l1' [H1 H2]];
              exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
  - (* KSIf *)
    destruct (norm_nested_sc_aux s1) as [t1 et] eqn:Ht; destruct (norm_nested_sc_aux s2) as [f1 ef] eqn:Hf.
    assert (Hif_run : forall t2 f2,
      (forall id, sc_expr_reads_id id c = true -> P id) ->
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt t2) t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s1) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt f2) t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s2) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt (KSIf c t2 f2)) tr le2' m' out ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSIf c s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2').
    { intros t2 f2 Hc Hst Hsf Hxi; simpl in Hxi; inv Hxi;
      lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (to_clight_expr c) ?v1,
        Hbv : Cop.bool_val ?v1 _ _ = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
        assert (Hevc : Clight.eval_expr ge eenv le1 m (to_clight_expr c) v1)
          by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hev | reflexivity | intros id Hid; symmetry; apply Hag, Hc, Hid]);
        destruct b;
        [ destruct (Hst _ _ _ _ _ _ _ Hag Hbr) as [l1' [H1 H2]]; exists l1'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption | exact H2]
        | destruct (Hsf _ _ _ _ _ _ _ Hag Hbr) as [l1' [H1 H2]]; exists l1'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption | exact H2] ] end. }
    destruct (ids_disjoint_expr et c && ids_disjoint_stmt et f1 && ids_disjoint_expr ef c && ids_disjoint_stmt ef t1) eqn:E1.
    + inversion Haux; subst; eapply Hif_run; [intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | | | exact Hexec];
      [ intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | intros id Hin; apply HnotP, in_app_iff; left; exact Hin | eassumption | eassumption]
      | intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | eassumption | eassumption] ].
    + destruct (ids_disjoint_expr et c && ids_disjoint_stmt et s2) eqn:E2.
      * inversion Haux; subst; eapply Hif_run; [intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | | | exact Hexec];
        [ intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption]
        | intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0;
          destruct (exec_stmt_te_agree fe ge eenv s2 l2 l1 m0 t0 l2' m0' o0 Hx0 P (fun id Hid => Hread id ltac:(simpl; rewrite Hid, !orb_true_r; reflexivity)) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]];
          exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2] ].
      * destruct (ids_disjoint_expr ef c && ids_disjoint_stmt ef s1) eqn:E3; inversion Haux; subst.
        -- eapply Hif_run; [intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | | | exact Hexec];
           [ intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0;
             destruct (exec_stmt_te_agree fe ge eenv s1 l2 l1 m0 t0 l2' m0' o0 Hx0 P (fun id Hid => Hread id ltac:(simpl; rewrite Hid, orb_true_r; reflexivity)) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]];
             exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2]
           | intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity | exact HnotP | eassumption | eassumption] ].
        -- destruct (exec_stmt_te_agree fe ge eenv (KSIf c s1 s2) le2 le1 m tr le2' m' out Hexec P Hread (te_agree_on_sym _ _ _ Hag)) as [l1' [H1 H2]];
           exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
  - (* KSLoop *)
    destruct (norm_nested_sc_aux s1) as [b1 eb] eqn:Hb; destruct (norm_nested_sc_aux s2) as [inc1 einc] eqn:Hi.
    assert (Hloop_run : forall b2 inc2,
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt b2) t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s1) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt inc2) t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s2) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge eenv l2 m0 (Clight.Sloop (to_clight_stmt b2) (to_clight_stmt inc2)) t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (Clight.Sloop (to_clight_stmt s1) (to_clight_stmt s2)) t0 l1' m0' o0 /\ te_agree_on P l1' l2').
    { intros b2 inc2 Hsb Hsi l1 l2 m0 t0 l2' m0' o0 H0_ Hxl; clear - Hsb Hsi H0_ Hxl.
      remember (Clight.Sloop (to_clight_stmt b2) (to_clight_stmt inc2)) as ls eqn:Hls; revert l1 H0_;
      induction Hxl; try discriminate; inversion Hls; subst; intros l1 H0_.
      - destruct (Hsb _ _ _ _ _ _ _ H0_ Hxl) as [l1' [Hb' Hag']]; exists l1'; split; [eapply ClightBigstep.exec_Sloop_stop1; eassumption | exact Hag'].
      - destruct (Hsb _ _ _ _ _ _ _ H0_ Hxl1) as [l1a [Hb' Haga]]; destruct (Hsi _ _ _ _ _ _ _ Haga Hxl2) as [l1' [Hi' Hag']];
        exists l1'; split; [eapply ClightBigstep.exec_Sloop_stop2; eassumption | exact Hag'].
      - destruct (Hsb _ _ _ _ _ _ _ H0_ Hxl1) as [l1a [Hb' Haga]]; destruct (Hsi _ _ _ _ _ _ _ Haga Hxl2) as [l1b [Hi' Hagb]];
        destruct (IHHxl3 Hsb Hsi eq_refl _ Hagb) as [l1' [Hr' Hag']]; exists l1'; split; [eapply ClightBigstep.exec_Sloop_loop; eassumption | exact Hag']. }
    destruct (ids_disjoint_stmt eb inc1 && ids_disjoint_stmt einc b1) eqn:E1.
    + inversion Haux; subst; eapply Hloop_run; [| | exact Hag | exact Hexec];
      [ intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | intros id Hin; apply HnotP, in_app_iff; left; exact Hin | eassumption | eassumption]
      | intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | eassumption | eassumption] ].
    + destruct (ids_disjoint_stmt eb s2) eqn:E2.
      * inversion Haux; subst; eapply Hloop_run; [| | exact Hag | exact Hexec];
        [ intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | exact HnotP | eassumption | eassumption]
        | intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0;
          destruct (exec_stmt_te_agree fe ge eenv s2 l2 l1 m0 t0 l2' m0' o0 Hx0 P (fun id Hid => Hread id (orb_true_intro _ _ (or_intror Hid))) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]];
          exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2] ].
      * destruct (ids_disjoint_stmt einc s1) eqn:E3; inversion Haux; subst.
        -- eapply Hloop_run; [| | exact Hag | exact Hexec];
           [ intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0;
             destruct (exec_stmt_te_agree fe ge eenv s1 l2 l1 m0 t0 l2' m0' o0 Hx0 P (fun id Hid => Hread id (orb_true_intro _ _ (or_introl Hid))) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]];
             exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2]
           | intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption] ].
        -- destruct (exec_stmt_te_agree fe ge eenv (KSLoop s1 s2) le2 le1 m tr le2' m' out Hexec P Hread (te_agree_on_sym _ _ _ Hag)) as [l1' [H1 H2]];
           exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
  - (* KSSwitch *)
    destruct (norm_cases_with norm_nested_sc_aux c cases) as [cs1 ecs] eqn:Hnc; inversion Haux; subst.
    simpl in Hexec; inv Hexec;
    lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (to_clight_expr c) ?v,
      Hsa : Cop.sem_switch_arg ?v _ = Some ?n,
      Hsw0 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ?out0 |- _ =>
      assert (Heve : Clight.eval_expr ge eenv le1 m (to_clight_expr c) v)
        by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hev | reflexivity | intros id Hid; symmetry; apply Hag, Hread; rewrite sc_stmt_reads_id_switch, Hid; reflexivity]);
      assert (Hf : forall k b b' eb, In (k, b) cases -> norm_nested_sc_aux b = (b', eb) ->
        forall l1 l2 m0 t0 l2' m0' o0,
          (forall id, sc_stmt_reads_id id b' = true -> P id) ->
          (forall id, In id eb -> ~ P id) ->
          te_agree_on P l1 l2 ->
          ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt b') t0 l2' m0' o0 ->
          exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt b) t0 l1' m0' o0 /\ te_agree_on P l1' l2')
        by (clear - H; induction cases as [|[k0 b0] tl IHc]; intros k b b' eb Hin0; [inversion Hin0|];
            destruct H as [Hb0 Htl]; destruct Hin0 as [Heq|Hin0]; [inversion Heq; subst; intros Hnb l1 l2 m0 t0 l2' m0' o0 Hrd Hnp H0 Hx0; eapply Hb0; [exact Hnb | exact Hrd | exact Hnp | exact H0 | exact Hx0] | exact (IHc Htl k b b' eb Hin0)]);
      destruct (norm_cases_with_select_switch fe ge eenv norm_nested_sc_aux c cases cs1 ex P n Hf Hnc
                  (fun id Hid => Hread id ltac:(rewrite sc_stmt_reads_id_switch, Hid, orb_true_r; reflexivity))
                  HnotP le1 le2 m tr le2' m' out0 Hag Hsw0) as [le1' [Hsw Hag']];
      exists le1'; split; [eapply ClightBigstep.exec_Sswitch; eassumption | exact Hag'] end.
  - (* KSLabel *)
    destruct (norm_nested_sc_aux s) as [s1' e1]; inversion Haux; subst; simpl in Hexec; inv Hexec.
Qed.

Lemma is_bool01_set_rhs_val : forall ge eenv le m e v,
  is_bool01_set_rhs e = true ->
  Clight.eval_expr ge eenv le m (to_clight_expr e) v ->
  v = Vint Int.zero \/ v = Vint Int.one.
Proof.
  intros ge eenv le m e v Hb Hev.
  destruct e as [v0 ty| | | | | | | | | |a ty| | |]; try (apply (is_bool01_kexpr_val ge eenv le m _ v Hb Hev)).
  - simpl in Hb; apply andb_true_iff in Hb as [_ Hv].
    apply orb_true_iff in Hv as [Hz|Ho]; apply Z.eqb_eq in Hz || apply Z.eqb_eq in Ho; subst v0;
      inv Hev; [left; reflexivity | inv H | right; reflexivity | inv H].
  - destruct ty as [|[] [] []| | | | | | |]; try (apply (is_bool01_kexpr_val ge eenv le m _ v Hb Hev)).
    apply (is_bool01_kexpr_val ge eenv le m (KECast a (BTint BIBool BUnsigned false)) v eq_refl Hev).
Qed.

Lemma self_bool_cast_exec : forall fe ge eenv t s2 le m v,
  is_self_bool_cast_stmt t s2 = true ->
  Maps.PTree.get (pos_of_z t) le = Some v ->
  (v = Vint Int.zero \/ v = Vint Int.one) ->
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s2) E0
    (Maps.PTree.set (pos_of_z t) v le) m Out_normal /\
  te_agree_on (fun _ => True) (Maps.PTree.set (pos_of_z t) v le) le.
Proof.
  intros fe ge eenv t s2 le m v Hs Hget Hv.
  destruct s2 as [| |t1 rhs| | | | | | | | | | | | |]; simpl in Hs; try discriminate.
  destruct rhs as [| | | | | | | | | |a ty| | |]; try discriminate.
  destruct a as [| | | | |t2 ty2| | | | | | | |]; try discriminate.
  destruct ty as [|[] [] []| | | | | | |]; try discriminate.
  repeat rewrite andb_true_iff in Hs; destruct Hs as [[Ht1 Ht2] Hty2].
  apply Z.eqb_eq in Ht1; apply Z.eqb_eq in Ht2; subst t1 t2.
  split.
  - simpl; eapply ClightBigstep.exec_Sset; eapply Clight.eval_Ecast;
      [apply Clight.eval_Etempvar; exact Hget |].
    destruct Hv as [->| ->]; destruct ty2 as [|[] [] []| | | | | | |]; simpl in Hty2; try discriminate; reflexivity.
  - intros id _; destruct (Pos.eq_dec id (pos_of_z t)) as [->|Hne];
      [rewrite Maps.PTree.gss; symmetry; exact Hget | rewrite Maps.PTree.gso by exact Hne; reflexivity].
Qed.

Lemma norm_strip_dup_bool_cast_clight_sound : forall fe ge eenv s le1 le2 m tr le2' m' out,
  te_agree_on (fun _ => True) le1 le2 ->
  ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt (norm_strip_dup_bool_cast_clight s)) tr le2' m' out ->
  exists le1',
    ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt s) tr le1' m' out /\
    te_agree_on (fun _ => True) le1' le2'.
Proof.
  intros fe ge eenv s; induction s using clight_stmt_ind_full;
    intros le1 le2 m tr le2' m' out Hag Hexec; cbn [norm_strip_dup_bool_cast_clight] in Hexec;
    try (destruct (exec_stmt_te_agree fe ge eenv _ le2 le1 m tr le2' m' out Hexec (fun _ => True) (fun _ _ => I) (te_agree_on_sym _ _ _ Hag)) as [lo [Ho Hago]]; exists lo; split; [exact Ho | apply te_agree_on_sym; exact Hago]).
  - (* KSSeq *)
    assert (Hdef : ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt (KSSeq (norm_strip_dup_bool_cast_clight s1) (norm_strip_dup_bool_cast_clight s2))) tr le2' m' out ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\ te_agree_on (fun _ => True) le1' le2').
    { intro Hd; simpl in Hd; inv Hd;
      [ destruct (IHs1 _ _ _ _ _ _ _ Hag ltac:(eassumption)) as [l1m [H1m Hagm]];
        destruct (IHs2 _ _ _ _ _ _ _ Hagm ltac:(eassumption)) as [l1' [H2' Hag']];
        exists l1'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag']
      | destruct (IHs1 _ _ _ _ _ _ _ Hag ltac:(eassumption)) as [l1' [H1' Hag']];
        exists l1'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Hag'] ]. }
    destruct s1 as [| |t rhs| | | | | | | | | | | | |];
      try (cbn [norm_strip_dup_bool_cast_clight] in Hexec; apply Hdef; cbn [norm_strip_dup_bool_cast_clight]; exact Hexec).
    cbn [norm_strip_dup_bool_cast_clight] in Hexec;
      destruct (is_bool01_set_rhs rhs) eqn:Hb0;
      [|apply Hdef; cbn [norm_strip_dup_bool_cast_clight]; exact Hexec].
    remember (norm_strip_dup_bool_cast_clight s2) as b' eqn:Eb'.
    assert (Hpair : forall h tl, b' = KSSeq h tl -> is_self_bool_cast_stmt t h = true ->
      ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt (KSSeq (KSSet t rhs) tl)) tr le2' m' out ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq (KSSet t rhs) s2)) tr le1' m' out /\ te_agree_on (fun _ => True) le1' le2').
    { intros h tl Hb' Hsc Hx; simpl in Hx; inv Hx;
      [| lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hno : out <> Out_normal |- _ => inv Ha; exfalso; apply Hno; reflexivity end ].
      lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ Out_normal,
        Htl : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt tl) ?t2 le2' m' out |- _ =>
        inv Ha; lazymatch goal with Hev : Clight.eval_expr _ _ le2 ?m_a (to_clight_expr rhs) ?v |- _ =>
          assert (Hev1 : Clight.eval_expr ge eenv le1 m_a (to_clight_expr rhs) v)
            by (eapply (proj1 (eval_expr_te_agree ge eenv m_a le2 le1)); [exact Hev | reflexivity | intros id _; symmetry; apply Hag; exact I]);
          pose proof (is_bool01_set_rhs_val ge eenv le2 m_a rhs v Hb0 Hev) as Hv01;
          destruct (self_bool_cast_exec fe ge eenv t h (Maps.PTree.set (pos_of_z t) v le2) m_a v Hsc (Maps.PTree.gss _ _ _) Hv01) as [Hh Hagh];
          destruct (exec_stmt_te_agree fe ge eenv tl (Maps.PTree.set (pos_of_z t) v le2)
                      (Maps.PTree.set (pos_of_z t) v (Maps.PTree.set (pos_of_z t) v le2)) m_a t2 le2' m' out Htl
                      (fun _ => True) (fun _ _ => I) (te_agree_on_sym _ _ _ Hagh)) as [le2b [Htl2 Hagb]];
          assert (Hb'_exec : ClightBigstep.exec_stmt fe ge eenv (Maps.PTree.set (pos_of_z t) v le2) m_a (to_clight_stmt (norm_strip_dup_bool_cast_clight s2)) (E0 ** t2) le2b m' out)
            by (rewrite Hb'; eapply ClightBigstep.exec_Sseq_1; [exact Hh | exact Htl2]);
          assert (Hag_set : te_agree_on (fun _ => True) (Maps.PTree.set (pos_of_z t) v le1) (Maps.PTree.set (pos_of_z t) v le2))
            by (intros id _; destruct (Pos.eq_dec id (pos_of_z t)) as [->|Hne]; [rewrite !Maps.PTree.gss; reflexivity | rewrite !Maps.PTree.gso by exact Hne; apply Hag; exact I]);
          destruct (IHs2 _ _ m_a (E0 ** t2) le2b m' out Hag_set Hb'_exec) as [le1' [Hs2' Hag2]];
          exists le1'; split;
          [ rewrite <- (E0_left (E0 ** t2)); eapply ClightBigstep.exec_Sseq_1; [simpl; eapply ClightBigstep.exec_Sset; exact Hev1 | exact Hs2']
          | intros id _; transitivity (Maps.PTree.get id le2b); [apply Hag2; exact I | symmetry; apply Hagb; exact I] ] end end. }
    assert (Hsingle : is_self_bool_cast_stmt t b' = true ->
      ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt (KSSet t rhs)) tr le2' m' out ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq (KSSet t rhs) s2)) tr le1' m' out /\ te_agree_on (fun _ => True) le1' le2').
    { intros Hsc Hx; simpl in Hx; inv Hx;
      lazymatch goal with Hev : Clight.eval_expr _ _ le2 ?m_a (to_clight_expr rhs) ?v |- _ =>
        assert (Hev1 : Clight.eval_expr ge eenv le1 m_a (to_clight_expr rhs) v)
          by (eapply (proj1 (eval_expr_te_agree ge eenv m_a le2 le1)); [exact Hev | reflexivity | intros id _; symmetry; apply Hag; exact I]);
        pose proof (is_bool01_set_rhs_val ge eenv le2 m_a rhs v Hb0 Hev) as Hv01;
        destruct (self_bool_cast_exec fe ge eenv t (norm_strip_dup_bool_cast_clight s2) (Maps.PTree.set (pos_of_z t) v le2) m_a v Hsc (Maps.PTree.gss _ _ _) Hv01) as [Hb'_exec Hagh];
        assert (Hag_set : te_agree_on (fun _ => True) (Maps.PTree.set (pos_of_z t) v le1) (Maps.PTree.set (pos_of_z t) v le2))
          by (intros id _; destruct (Pos.eq_dec id (pos_of_z t)) as [->|Hne]; [rewrite !Maps.PTree.gss; reflexivity | rewrite !Maps.PTree.gso by exact Hne; apply Hag; exact I]);
        destruct (IHs2 _ _ m_a E0 _ m_a Out_normal Hag_set Hb'_exec) as [le1' [Hs2' Hag2]];
        exists le1'; split;
        [ rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1; [simpl; eapply ClightBigstep.exec_Sset; exact Hev1 | exact Hs2']
        | intros id _; transitivity (Maps.PTree.get id (Maps.PTree.set (pos_of_z t) v (Maps.PTree.set (pos_of_z t) v le2))); [apply Hag2; exact I | apply Hagh; exact I] ] end. }
    destruct b' as [| |t1 r1| | | |b1 b2| | | | | | | | |] eqn:Eb'd;
      try (cbv beta iota zeta in Hexec; cbn [is_self_bool_cast_stmt] in Hexec; cbv beta iota zeta in Hexec;
           apply Hdef; change (norm_strip_dup_bool_cast_clight (KSSet t rhs)) with (KSSet t rhs); exact Hexec).
    + cbv beta iota zeta in Hexec; destruct (is_self_bool_cast_stmt t (KSSet t1 r1)) eqn:Hsc;
        [eapply Hsingle; [reflexivity | exact Hexec] | apply Hdef; change (norm_strip_dup_bool_cast_clight (KSSet t rhs)) with (KSSet t rhs); exact Hexec].
    + cbv beta iota zeta in Hexec; destruct (is_self_bool_cast_stmt t b1) eqn:Hsc;
        [eapply Hpair; [reflexivity | exact Hsc | exact Hexec] | apply Hdef; change (norm_strip_dup_bool_cast_clight (KSSet t rhs)) with (KSSet t rhs); exact Hexec].
  - (* KSIf *)
    simpl in Hexec; inv Hexec;
    lazymatch goal with Hev : Clight.eval_expr _ _ _ _ _ ?v, Hbv : Cop.bool_val ?v _ _ = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      assert (Hev1 : Clight.eval_expr ge eenv le1 m (to_clight_expr c) v)
        by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hev | reflexivity | intros id _; symmetry; apply Hag; exact I]);
      destruct b;
      [ destruct (IHs1 _ _ _ _ _ _ _ Hag Hbr) as [l1' [H1' Hag']]; exists l1'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption | exact Hag']
      | destruct (IHs2 _ _ _ _ _ _ _ Hag Hbr) as [l1' [H2' Hag']]; exists l1'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption | exact Hag'] ] end.
  - (* KSLoop *)
    simpl in Hexec; remember (Clight.Sloop (to_clight_stmt (norm_strip_dup_bool_cast_clight s1)) (to_clight_stmt (norm_strip_dup_bool_cast_clight s2))) as lp eqn:Elp.
    clear - IHs1 IHs2 Hag Hexec Elp; revert IHs1 IHs2 le1 Hag; induction Hexec; intros Hsb Hsi l0_ Hag0; try discriminate; inv Elp.
    + destruct (Hsb _ _ _ _ _ _ _ Hag0 Hexec) as [l1' [Ha Haga]]; exists l1'; split; [eapply ClightBigstep.exec_Sloop_stop1; eassumption | exact Haga].
    + destruct (Hsb _ _ _ _ _ _ _ Hag0 Hexec1) as [l1a [Ha Haga]]; destruct (Hsi _ _ _ _ _ _ _ Haga Hexec2) as [l1' [Hb Hagb]];
      exists l1'; split; [eapply ClightBigstep.exec_Sloop_stop2; eassumption | exact Hagb].
    + destruct (Hsb _ _ _ _ _ _ _ Hag0 Hexec1) as [l1a [Ha Haga]]; destruct (Hsi _ _ _ _ _ _ _ Haga Hexec2) as [l1b [Hb Hagb]];
      destruct (IHHexec3 eq_refl Hsb Hsi l1b Hagb) as [l1' [Hc Hagc]]; exists l1'; split; [eapply ClightBigstep.exec_Sloop_loop; eassumption | exact Hagc].
  - (* KSSwitch *)
    simpl in Hexec; inv Hexec;
    lazymatch goal with Hev : Clight.eval_expr _ _ _ _ _ ?v, Hsa : Cop.sem_switch_arg ?v _ = Some ?n, Hsw : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ?out0 |- _ =>
      assert (Hev1 : Clight.eval_expr ge eenv le1 m (to_clight_expr c) v)
        by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hev | reflexivity | intros id _; symmetry; apply Hag; exact I]);
      assert (Hls : forall sl1 sl2,
        ls_rel (fun b1 b2 => forall l1 l2 m0 t0 l2' m0' o0, te_agree_on (fun _ => True) l1 l2 ->
          ClightBigstep.exec_stmt fe ge eenv l2 m0 b1 t0 l2' m0' o0 ->
          exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 b2 t0 l1' m0' o0 /\ te_agree_on (fun _ => True) l1' l2') sl1 sl2 ->
        forall l1 l2 m0 t0 l2' m0' o0, te_agree_on (fun _ => True) l1 l2 ->
          ClightBigstep.exec_stmt fe ge eenv l2 m0 (Clight.seq_of_labeled_statement sl1) t0 l2' m0' o0 ->
          exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (Clight.seq_of_labeled_statement sl2) t0 l1' m0' o0 /\ te_agree_on (fun _ => True) l1' l2')
        by (induction sl1 as [|k1 b1 t1 IH1]; destruct sl2 as [|k2 b2 t2]; simpl; intros Hr l1 l2 m0 t0 l2' m0' o0 Ha Hx; try contradiction;
            [ inv Hx; exists l1; split; [constructor | exact Ha]
            | destruct Hr as [_ [Hb Ht]]; inv Hx;
              [ destruct (Hb _ _ _ _ _ _ _ Ha ltac:(eassumption)) as [l1m [H1m Hagm]];
                destruct (IH1 _ Ht _ _ _ _ _ _ _ Hagm ltac:(eassumption)) as [l1' [H2' Hag']];
                exists l1'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag']
              | destruct (Hb _ _ _ _ _ _ _ Ha ltac:(eassumption)) as [l1' [H1' Hag']];
                exists l1'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Hag'] ] ]);
      assert (Hrel : ls_rel (fun b1 b2 => forall l1 l2 m0 t0 l2' m0' o0, te_agree_on (fun _ => True) l1 l2 ->
        ClightBigstep.exec_stmt fe ge eenv l2 m0 b1 t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 b2 t0 l1' m0' o0 /\ te_agree_on (fun _ => True) l1' l2')
        ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end)
          ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_strip_dup_bool_cast_clight b) :: go tl end) cases))
        ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end) cases))
        by (clear - H; induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct H as [Hb Htl]; repeat split; [exact Hb | exact (IHc Htl)]]);
      destruct (Hls _ _ (select_switch_rel _ _ _ n Hrel) _ _ _ _ _ _ _ Hag Hsw) as [le1' [Hsw1 Hag']];
      exists le1'; split; [eapply ClightBigstep.exec_Sswitch; [exact Hev1 | exact Hsa | exact Hsw1] | exact Hag'] end.
  - (* KSLabel *)
    simpl in Hexec; inv Hexec.
Qed.

Theorem norm_nested_sc_clight_sound : forall fe ge eenv s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (norm_nested_sc_clight s)) tr le' m' out ->
  exists le_orig,
    ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le_orig m' out.
Proof.
  assert (Hstep : forall fe ge eenv s le m tr le' m' out,
    ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (norm_nested_sc_pass s)) tr le' m' out ->
    exists le_orig, ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le_orig m' out).
  { intros fe ge eenv s le m tr le' m' out Hx; unfold norm_nested_sc_pass in Hx.
    apply (proj2 (norm_reassoc_clight_sound fe ge eenv _ le m tr le' m' out)) in Hx.
    destruct (norm_nested_sc_aux (norm_strip_dup_bool_cast_clight (norm_reassoc_clight s))) as [s' ex] eqn:Haux; simpl in Hx.
    assert (Hdisj : forall id, In id ex -> ~ (sc_stmt_reads_id id s' = true)).
    { intros id Hin Hrd; rewrite (norm_nested_sc_aux_no_read _ _ _ Haux _ Hin) in Hrd; discriminate. }
    destruct (norm_nested_sc_aux_sound fe ge eenv _ s' ex Haux
                (fun id => sc_stmt_reads_id id s' = true) (fun _ H => H) Hdisj
                le le m tr le' m' out (te_agree_on_refl _ _) Hx) as [l1 [H1 _]].
    destruct (norm_strip_dup_bool_cast_clight_sound fe ge eenv (norm_reassoc_clight s)
                le le m tr l1 m' out (te_agree_on_refl _ _) H1) as [l2 [H2 _]].
    exists l2; apply (proj2 (norm_reassoc_clight_sound fe ge eenv s le m tr l2 m' out)); exact H2. }
  intros fe ge eenv s le m tr le' m' out Hx; unfold norm_nested_sc_clight in Hx.
  apply Hstep in Hx as [l1 Hx]; apply Hstep in Hx as [l2 Hx]; apply Hstep in Hx as [l3 Hx];
  apply Hstep in Hx as [l4 Hx]; apply Hstep in Hx; exact Hx.
Qed.

