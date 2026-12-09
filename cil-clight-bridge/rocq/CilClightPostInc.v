(** * CilClightPostInc: Machine-checked CompCert 3.18 ClightBigstep normalizer
      for post-increment/decrement (`$t = x; x = $t +- c` -> `$t = x; x = x +- c`). *)

From Stdlib Require Import ZArith Arith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Events Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit.

Import ListNotations.
Open Scope Z_scope.

Definition is_nonvol_scalar_btype (t : btype) : bool :=
  match t with
  | BTint _ _ false | BTlong _ false | BTpointer _ false => true
  | _ => false
  end.

Definition rewrite_postinc_pair (s1 s2 : clight_stmt) : option clight_stmt :=
  match s1, s2 with
  | KSSet t1 (KEVar x1 tx1),
    KSAssign (KEVar x2 tx2) (KEBinop op (KETemp t2 tt2) rhs rty) =>
      if Z.gtb t1 0 && Z.eqb t1 t2 && Z.gtb x1 0 && Z.eqb x1 x2 &&
         is_nonvol_scalar_btype tx1 && btype_eqb tx1 tx2 && btype_eqb tx1 tt2 then
        Some (KSAssign (KEVar x2 tx2) (KEBinop op (KEVar x1 tx1) rhs rty))
      else None
  | _, _ => None
  end.

Fixpoint norm_postinc_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq s1 s2 =>
      match s2 with
      | KSSeq s2a rest =>
          match rewrite_postinc_pair s1 s2a with
          | Some s2a' => KSSeq s1 (KSSeq s2a' (norm_postinc_clight rest))
          | None => KSSeq (norm_postinc_clight s1) (norm_postinc_clight s2)
          end
      | _ =>
          match rewrite_postinc_pair s1 s2 with
          | Some s2' => KSSeq s1 s2'
          | None => KSSeq (norm_postinc_clight s1) (norm_postinc_clight s2)
          end
      end
  | KSIf c t f => KSIf c (norm_postinc_clight t) (norm_postinc_clight f)
  | KSLoop b inc => KSLoop (norm_postinc_clight b) (norm_postinc_clight inc)
  | other => other
  end.

Lemma eval_evar_nonvol_determ : forall ge e le1 le2 m x tx v1 v2,
  is_nonvol_scalar_btype tx = true ->
  Clight.eval_expr ge e le1 m (Clight.Evar x (to_ctype tx)) v1 ->
  Clight.eval_expr ge e le2 m (Clight.Evar x (to_ctype tx)) v2 ->
  v1 = v2.
Proof.
  intros ge e le1 le2 m x tx v1 v2 Hnv H1 H2.
  inversion H1; subst; inversion H2; subst.
  lazymatch goal with
  | Hlv1 : Clight.eval_lvalue _ _ le1 _ _ ?loc1 ?ofs1 ?bf1,
    Hd1 : Clight.deref_loc _ _ ?loc1 ?ofs1 ?bf1 v1,
    Hlv2 : Clight.eval_lvalue _ _ le2 _ _ ?loc2 ?ofs2 ?bf2,
    Hd2 : Clight.deref_loc _ _ ?loc2 ?ofs2 ?bf2 v2 |- _ =>
      assert (Hloc : loc1 = loc2 /\ ofs1 = ofs2 /\ bf1 = Full /\ bf2 = Full)
        by (inversion Hlv1; inversion Hlv2; subst; try congruence; repeat split; congruence);
      destruct Hloc as [<- [<- [-> ->]]];
      destruct tx as [|sz sg vol|sg vol| |et vol| | | |]; simpl in Hnv; try discriminate;
      destruct vol; try discriminate;
      try destruct sz; try destruct sg;
      inversion Hd1; inversion Hd2; subst;
      simpl in *; unfold Ctypes.access_mode in *; simpl in *; try discriminate;
      repeat match goal with H : Ctypes.By_value _ = Ctypes.By_value _ |- _ => inversion H; subst; clear H end;
      congruence
  end.
Qed.

Lemma rewrite_postinc_pair_sound : forall fe ge e s1 s2 s2' le m tr le' m' out,
  rewrite_postinc_pair s1 s2 = Some s2' ->
  ClightBigstep.exec_stmt fe ge e le m (Clight.Ssequence (to_clight_stmt s1) (to_clight_stmt s2')) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (Clight.Ssequence (to_clight_stmt s1) (to_clight_stmt s2)) tr le' m' out.
Proof.
  intros fe ge e s1 s2 s2' le m tr le' m' out Hrw Hexec.
  unfold rewrite_postinc_pair in Hrw.
  destruct s1 as [| |t1 r1| | | | | | | | | | | |]; try discriminate;
  destruct r1 as [| | | |x1 tx1| | | | | | | | |]; try discriminate.
  destruct s2 as [|l2 r2| | | | | | | | | | | | |]; try discriminate;
  destruct l2 as [| | | |x2 tx2| | | | | | | | |]; try discriminate;
  destruct r2 as [| | | | | | | | |op e1 e2 rty| | | |]; try discriminate;
  destruct e1 as [| | | | |t2 tt2| | | | | | | |]; try discriminate.
  destruct (Z.gtb t1 0 && Z.eqb t1 t2 && Z.gtb x1 0 && Z.eqb x1 x2 &&
            is_nonvol_scalar_btype tx1 && btype_eqb tx1 tx2 && btype_eqb tx1 tt2) eqn:Hg; [|discriminate].
  inversion Hrw; subst s2'.
  repeat rewrite andb_true_iff in Hg; destruct Hg as [[[[[[_ Ht] _] Hx] Hnv] Htx] Htt].
  apply Z.eqb_eq in Ht; apply Z.eqb_eq in Hx; apply btype_eqb_eq in Htx; apply btype_eqb_eq in Htt; subst.
  simpl in Hexec; inversion Hexec; subst;
    [| match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inversion Hs1; subst; contradiction end].
  lazymatch goal with
  | Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal,
    Hs2 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      inversion Hs1; subst; inversion Hs2; subst
  end.
  lazymatch goal with
  | Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      inversion Hb; subst;
      [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inversion Hl end]
  end.
  lazymatch goal with
  | Hev_s : eval_expr _ _ le ?m0 (Evar _ _) ?vs,
    Hev_b : eval_expr _ _ (PTree.set _ ?vs le) ?m0 (Evar _ _) ?vb |- _ =>
      pose proof (eval_evar_nonvol_determ ge e le _ m0 (pos_of_z x2) tt2 vs vb Hnv Hev_s Hev_b) as ->;
      simpl; eapply exec_Sseq_1 with (t1 := E0) (t2 := E0); [eapply exec_Sset; exact Hev_s |];
      eapply exec_Sassign;
        [eassumption
        | eapply eval_Ebinop; [apply eval_Etempvar; rewrite PTree.gss; reflexivity | eassumption | eassumption]
        | eassumption | eassumption]
  end.
Qed.

Lemma norm_postinc_seq_spec : forall s1 s2,
  (exists s2a rest s2a', s2 = KSSeq s2a rest /\ rewrite_postinc_pair s1 s2a = Some s2a' /\
     norm_postinc_clight (KSSeq s1 s2) = KSSeq s1 (KSSeq s2a' (norm_postinc_clight rest))) \/
  (exists s2', rewrite_postinc_pair s1 s2 = Some s2' /\
     norm_postinc_clight (KSSeq s1 s2) = KSSeq s1 s2') \/
  norm_postinc_clight (KSSeq s1 s2) = KSSeq (norm_postinc_clight s1) (norm_postinc_clight s2).
Proof.
  intros s1 [| | | | | |s2a rest| | | | | | | |];
    try (match goal with |- context [norm_postinc_clight (KSSeq ?a ?x)] =>
      change (norm_postinc_clight (KSSeq a x)) with
        (match rewrite_postinc_pair a x with
         | Some s2' => KSSeq a s2'
         | None => KSSeq (norm_postinc_clight a) (norm_postinc_clight x)
         end);
      destruct (rewrite_postinc_pair a x) as [s2'|] eqn:Hrw;
      [right; left; exists s2'; split; reflexivity | right; right; reflexivity]
    end).
  change (norm_postinc_clight (KSSeq s1 (KSSeq s2a rest))) with
    (match rewrite_postinc_pair s1 s2a with
     | Some s2a' => KSSeq s1 (KSSeq s2a' (norm_postinc_clight rest))
     | None => KSSeq (norm_postinc_clight s1) (norm_postinc_clight (KSSeq s2a rest))
     end).
  destruct (rewrite_postinc_pair s1 s2a) as [s2a'|] eqn:Hrw;
    [left; exists s2a, rest, s2a'; repeat split; auto | right; right; reflexivity].
Qed.

Fixpoint postinc_stmt_size (s : clight_stmt) : nat :=
  match s with
  | KSSeq a b | KSIf _ a b | KSLoop a b => S (postinc_stmt_size a + postinc_stmt_size b)
  | _ => 1%nat
  end.

Lemma exec_loop_same_sim : forall fe ge e b1 b2 inc1 inc2,
  (forall le m tr le' m' out,
     ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt b2) tr le' m' out ->
     ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt b1) tr le' m' out) ->
  (forall le m tr le' m' out,
     ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt inc2) tr le' m' out ->
     ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt inc1) tr le' m' out) ->
  forall le m tr le' m' out,
    ClightBigstep.exec_stmt fe ge e le m (Sloop (to_clight_stmt b2) (to_clight_stmt inc2)) tr le' m' out ->
    ClightBigstep.exec_stmt fe ge e le m (Sloop (to_clight_stmt b1) (to_clight_stmt inc1)) tr le' m' out.
Proof.
  intros fe ge e b1 b2 inc1 inc2 Hb Hinc le m tr le' m' out Hexec.
  remember (Sloop (to_clight_stmt b2) (to_clight_stmt inc2)) as sl eqn:Hsl.
  induction Hexec; try discriminate; inversion Hsl; subst.
  - eapply exec_Sloop_stop1; [apply Hb; exact Hexec | assumption].
  - eapply exec_Sloop_stop2; [apply Hb; exact Hexec1 | assumption | apply Hinc; exact Hexec2 | assumption].
  - eapply exec_Sloop_loop; [apply Hb; exact Hexec1 | assumption | apply Hinc; exact Hexec2 | apply IHHexec3; auto].
Qed.

Theorem norm_postinc_clight_sound : forall fe ge e ks le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_postinc_clight ks)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt ks) tr le' m' out.
Proof.
  intros fe ge e ks.
  remember (postinc_stmt_size ks) as n eqn:Hn.
  revert ks Hn.
  induction n as [n IH] using lt_wf_ind.
  intros ks Hn le m tr le' m' out Hexec.
  destruct ks as [| | | | | |ks1 ks2|cond ks1 ks2|kl1 kl2| | | | | |]; try exact Hexec.
  - (* KSSeq *)
    destruct (norm_postinc_seq_spec ks1 ks2) as [[s2a [rest [s2a' [-> [Hrw Hq]]]]] | [[s2' [Hrw Hq]] | Hq]].
    + rewrite Hq in Hexec; simpl in Hexec; inversion Hexec; subst.
      * lazymatch goal with
        | H1 : exec_stmt _ _ _ _ _ (to_clight_stmt ks1) ?t1 ?le1 ?m1 Out_normal,
          H23 : exec_stmt _ _ _ ?le1 ?m1 (Ssequence (to_clight_stmt s2a') (to_clight_stmt (norm_postinc_clight rest))) ?t2 _ _ _ |- _ =>
            inversion H23; subst;
            [ rewrite <- Eapp_assoc;
              lazymatch goal with
              | Ha : exec_stmt _ _ _ le1 m1 (to_clight_stmt s2a') ?ta ?lea ?ma Out_normal,
                Hr : exec_stmt _ _ _ ?lea ?ma (to_clight_stmt (norm_postinc_clight rest)) ?tr0 _ _ _ |- _ =>
                  assert (H12 : exec_stmt fe ge e le m (Ssequence (to_clight_stmt ks1) (to_clight_stmt s2a)) (t1 ** ta) lea ma Out_normal)
                    by (eapply rewrite_postinc_pair_sound; [exact Hrw | eapply exec_Sseq_1; eassumption]);
                  apply exec_stmt_seq_assoc_l2r; eapply exec_Sseq_1;
                    [exact H12 | eapply IH with (m := postinc_stmt_size rest); [simpl; lia | reflexivity | exact Hr]]
              end
            | assert (H12 : exec_stmt fe ge e le m (Ssequence (to_clight_stmt ks1) (to_clight_stmt s2a)) (t1 ** t2) le' m' out)
                by (eapply rewrite_postinc_pair_sound; [exact Hrw | eapply exec_Sseq_1; eassumption]);
              apply exec_stmt_seq_assoc_l2r; eapply exec_Sseq_2; [exact H12 | assumption] ]
        end.
      * eapply exec_Sseq_2; eassumption.
    + rewrite Hq in Hexec; simpl in Hexec; eapply rewrite_postinc_pair_sound; eassumption.
    + rewrite Hq in Hexec; simpl in Hexec; inversion Hexec; subst.
      * eapply exec_Sseq_1;
          [ eapply IH with (m := postinc_stmt_size ks1); [simpl; lia | reflexivity | eassumption]
          | eapply IH with (m := postinc_stmt_size ks2); [simpl; lia | reflexivity | eassumption] ].
      * eapply exec_Sseq_2;
          [ eapply IH with (m := postinc_stmt_size ks1); [simpl; lia | reflexivity | eassumption] | assumption ].
  - (* KSIf *)
    simpl in Hexec; inversion Hexec; subst; destruct b;
      [ eapply exec_Sifthenelse with (b := true); [eassumption | eassumption | eapply IH with (m := postinc_stmt_size ks1); [simpl; lia | reflexivity | eassumption]]
      | eapply exec_Sifthenelse with (b := false); [eassumption | eassumption | eapply IH with (m := postinc_stmt_size ks2); [simpl; lia | reflexivity | eassumption]] ].
  - (* KSLoop *)
    simpl in Hexec; eapply exec_loop_same_sim; [| | exact Hexec]; intros.
    + eapply IH with (m := postinc_stmt_size kl1); [subst; simpl; lia | reflexivity | eassumption].
    + eapply IH with (m := postinc_stmt_size kl2); [subst; simpl; lia | reflexivity | eassumption].
Qed.
