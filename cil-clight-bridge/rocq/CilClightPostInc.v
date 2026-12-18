(** * CilClightPostInc: Machine-checked CompCert 3.18 ClightBigstep normalizer
      for post-increment/decrement (`$t = lv; lv = $t +- c` -> `$t = lv; lv = lv +- c`,
      supporting variables, pointer derefs, struct fields, and `( *p ).f` struct-pointer
      fields, including inside `switch` cases and labeled statements). *)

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

Fixpoint kexpr_eqb (e1 e2 : clight_expr) : bool :=
  match e1, e2 with
  | KEConstInt v1 t1, KEConstInt v2 t2 => Z.eqb v1 v2 && btype_eqb t1 t2
  | KEConstLong v1 t1, KEConstLong v2 t2 => Z.eqb v1 v2 && btype_eqb t1 t2
  | KEConstFloat32 b1 t1, KEConstFloat32 b2 t2 => Z.eqb b1 b2 && btype_eqb t1 t2
  | KEConstFloat64 b1 t1, KEConstFloat64 b2 t2 => Z.eqb b1 b2 && btype_eqb t1 t2
  | KEVar id1 t1, KEVar id2 t2 => Z.eqb id1 id2 && btype_eqb t1 t2
  | KETemp id1 t1, KETemp id2 t2 => Z.eqb id1 id2 && btype_eqb t1 t2
  | KEDeref a1 t1, KEDeref a2 t2 => kexpr_eqb a1 a2 && btype_eqb t1 t2
  | KEAddrof a1 t1, KEAddrof a2 t2 => kexpr_eqb a1 a2 && btype_eqb t1 t2
  | KEUnop o1 a1 t1, KEUnop o2 a2 t2 => bunop_eqb o1 o2 && kexpr_eqb a1 a2 && btype_eqb t1 t2
  | KEBinop o1 a1 b1 t1, KEBinop o2 a2 b2 t2 =>
      bbinop_eqb o1 o2 && kexpr_eqb a1 a2 && kexpr_eqb b1 b2 && btype_eqb t1 t2
  | KECast a1 t1, KECast a2 t2 => kexpr_eqb a1 a2 && btype_eqb t1 t2
  | KEField a1 f1 t1, KEField a2 f2 t2 => Z.eqb f1 f2 && kexpr_eqb a1 a2 && btype_eqb t1 t2
  | KESizeof a1 t1, KESizeof a2 t2 => btype_eqb a1 a2 && btype_eqb t1 t2
  | KEAlignof a1 t1, KEAlignof a2 t2 => btype_eqb a1 a2 && btype_eqb t1 t2
  | _, _ => false
  end.

Lemma kexpr_eqb_eq : forall e1 e2, kexpr_eqb e1 e2 = true -> e1 = e2.
Proof.
  induction e1; destruct e2; simpl; intro H; try discriminate;
    repeat match goal with
    | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
    | H' : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H'
    | H' : btype_eqb _ _ = true |- _ => apply btype_eqb_eq in H'
    | H' : bunop_eqb _ _ = true |- _ => apply bunop_eqb_eq in H'
    | H' : bbinop_eqb _ _ = true |- _ => apply bbinop_eqb_eq in H'
    end;
    try (apply IHe1 in H; subst; reflexivity);
    try (f_equal; auto).
Qed.

Definition is_pure_postinc_lval (lv : clight_expr) : bool :=
  match lv with
  | KEVar x tx => Z.gtb x 0 && is_nonvol_scalar_btype tx
  | KEDeref (KEVar p tp) tx =>
      Z.gtb p 0 && negb (btype_volatile tp) && is_nonvol_scalar_btype tx
  | KEField (KEVar s ts) fid tf =>
      Z.gtb s 0 && Z.gtb fid 0 && negb (btype_volatile ts) && is_nonvol_scalar_btype tf
  | KEField (KEDeref (KEVar p tp) ts) fid tf =>
      Z.gtb p 0 && Z.gtb fid 0 && negb (btype_volatile tp) && negb (btype_volatile ts) &&
      is_nonvol_scalar_btype tf
  | _ => false
  end.

Definition rewrite_postinc_pair (s1 s2 : clight_stmt) : option clight_stmt :=
  match s1, s2 with
  | KSSet t1 lv1, KSAssign lv2 (KEBinop op (KETemp t2 tt2) rhs rty) =>
      if Z.gtb t1 0 && Z.eqb t1 t2 && is_pure_postinc_lval lv1 &&
         kexpr_eqb lv1 lv2 && btype_eqb (clight_typeof lv1) tt2 then
        Some (KSAssign lv2 (KEBinop op lv1 rhs rty))
      else None
  | KSSet t1 lv1, KSAssign lv2 (KECast (KEBinop op (KETemp t2 tt2) rhs rty) tc) =>
      if Z.gtb t1 0 && Z.eqb t1 t2 && is_pure_postinc_lval lv1 &&
         kexpr_eqb lv1 lv2 && btype_eqb (clight_typeof lv1) tt2 then
        Some (KSAssign lv2 (KECast (KEBinop op lv1 rhs rty) tc))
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
  | KSSwitch c cs =>
      KSSwitch c
        ((fix go l :=
            match l with
            | nil => nil
            | (k, b) :: tl => (k, norm_postinc_clight b) :: go tl
            end) cs)
  | KSLabel l s1 => KSLabel l (norm_postinc_clight s1)
  | other => other
  end.

Fixpoint norm_postinc_cases (cs : list (option Z * clight_stmt)) : list (option Z * clight_stmt) :=
  match cs with
  | nil => nil
  | (k, b) :: tl => (k, norm_postinc_clight b) :: norm_postinc_cases tl
  end.

Lemma deref_loc_nonvol_determ : forall ty m loc ofs bf v1 v2,
  btype_volatile ty = false ->
  Clight.deref_loc (to_ctype ty) m loc ofs bf v1 ->
  Clight.deref_loc (to_ctype ty) m loc ofs bf v2 ->
  v1 = v2.
Proof.
  intros ty m loc ofs bf v1 v2 Hnv Hd1 Hd2.
  inversion Hd1; inversion Hd2; subst; try congruence;
    try (destruct H1; discriminate).
  - (* load_bitfield *)
    match goal with
    | Hlb1 : Cop.load_bitfield _ _ _ _ _ _ _ _,
      Hlb2 : Cop.load_bitfield _ _ _ _ _ _ _ _ |- _ =>
        inversion Hlb1; inversion Hlb2; subst; congruence
    end.
Qed.

Lemma eval_evar_any_nonvol_determ : forall ge e le1 le2 m x tx v1 v2,
  btype_volatile tx = false ->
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
      eapply deref_loc_nonvol_determ; [exact Hnv | exact Hd1 | exact Hd2]
  end.
Qed.

Lemma is_nonvol_scalar_btype_nonvol : forall t,
  is_nonvol_scalar_btype t = true -> btype_volatile t = false.
Proof.
  destruct t as [|? ? []|? []| |? []| | | |]; simpl; try discriminate; reflexivity.
Qed.

Lemma eval_efield_determ : forall ge e le1 le2 m a fid tf v1 v2,
  btype_volatile tf = false ->
  (forall va vb,
     Clight.eval_expr ge e le1 m a va ->
     Clight.eval_expr ge e le2 m a vb ->
     va = vb) ->
  Clight.eval_expr ge e le1 m (Clight.Efield a fid (to_ctype tf)) v1 ->
  Clight.eval_expr ge e le2 m (Clight.Efield a fid (to_ctype tf)) v2 ->
  v1 = v2.
Proof.
  intros ge e le1 le2 m a fid tf v1 v2 Hnvf Hbase H1 H2.
  inversion H1; subst; inversion H2; subst.
  cbn [Clight.typeof] in *.
  lazymatch goal with
  | Hl1 : Clight.eval_lvalue _ _ le1 _ (Efield _ _ _) _ _ _,
    Hd1 : Clight.deref_loc _ _ _ _ _ v1,
    Hl2 : Clight.eval_lvalue _ _ le2 _ (Efield _ _ _) _ _ _,
    Hd2 : Clight.deref_loc _ _ _ _ _ v2 |- _ =>
      inversion Hl1; inversion Hl2; subst; try congruence;
      lazymatch goal with
      | Ea1 : Clight.eval_expr _ _ le1 _ a _,
        Ea2 : Clight.eval_expr _ _ le2 _ a _ |- _ =>
          pose proof (Hbase _ _ Ea1 Ea2) as Heq; inversion Heq; subst;
          repeat match goal with
          | Ha : Clight.typeof a = ?u, Hb : Clight.typeof a = ?v |- _ => rewrite Ha in Hb; inversion Hb; subst; clear Hb
          | Ha : ?x = Some ?u, Hb : ?x = Some ?v |- _ => rewrite Ha in Hb; inversion Hb; subst; clear Hb
          | Ha : ?x = Errors.OK ?u, Hb : ?x = Errors.OK ?v |- _ => rewrite Ha in Hb; inversion Hb; subst; clear Hb
          end;
          eapply deref_loc_nonvol_determ; [exact Hnvf | exact Hd1 | exact Hd2]
      end
  end.
Qed.

Lemma eval_ederef_determ : forall ge e le1 le2 m a tx v1 v2,
  btype_volatile tx = false ->
  (forall va vb,
     Clight.eval_expr ge e le1 m a va ->
     Clight.eval_expr ge e le2 m a vb ->
     va = vb) ->
  Clight.eval_expr ge e le1 m (Clight.Ederef a (to_ctype tx)) v1 ->
  Clight.eval_expr ge e le2 m (Clight.Ederef a (to_ctype tx)) v2 ->
  v1 = v2.
Proof.
  intros ge e le1 le2 m a tx v1 v2 Hnvx Hbase H1 H2.
  inversion H1; subst; inversion H2; subst.
  cbn [Clight.typeof] in *.
  lazymatch goal with
  | Hl1 : Clight.eval_lvalue _ _ le1 _ (Ederef _ _) _ _ _,
    Hd1 : Clight.deref_loc _ _ _ _ _ v1,
    Hl2 : Clight.eval_lvalue _ _ le2 _ (Ederef _ _) _ _ _,
    Hd2 : Clight.deref_loc _ _ _ _ _ v2 |- _ =>
      inversion Hl1; inversion Hl2; subst;
      lazymatch goal with
      | Ea1 : Clight.eval_expr _ _ le1 _ a _,
        Ea2 : Clight.eval_expr _ _ le2 _ a _ |- _ =>
          pose proof (Hbase _ _ Ea1 Ea2) as Heq; inversion Heq; subst;
          eapply deref_loc_nonvol_determ; [exact Hnvx | exact Hd1 | exact Hd2]
      end
  end.
Qed.

Lemma eval_postinc_lval_determ : forall ge e le1 le2 m lv v1 v2,
  is_pure_postinc_lval lv = true ->
  Clight.eval_expr ge e le1 m (to_clight_expr lv) v1 ->
  Clight.eval_expr ge e le2 m (to_clight_expr lv) v2 ->
  v1 = v2.
Proof.
  intros ge e le1 le2 m lv v1 v2 Hpure H1 H2.
  destruct lv as [| | | |x tx| |a tx| | | | |a fid tf| |]; simpl in Hpure; try discriminate.
  - (* KEVar *)
    apply andb_true_iff in Hpure as [_ Hnv].
    eapply eval_evar_any_nonvol_determ; [apply is_nonvol_scalar_btype_nonvol; exact Hnv | exact H1 | exact H2].
  - (* KEDeref (KEVar p tp) tx *)
    destruct a as [| | | |p tp| | | | | | | | |]; try discriminate.
    repeat rewrite andb_true_iff in Hpure; destruct Hpure as [[_ Hnvp] Hnvx].
    apply negb_true_iff in Hnvp; apply is_nonvol_scalar_btype_nonvol in Hnvx.
    eapply eval_ederef_determ; [exact Hnvx | | exact H1 | exact H2].
    intros va vb Ha Hb; eapply eval_evar_any_nonvol_determ; [exact Hnvp | exact Ha | exact Hb].
  - (* KEField (KEVar s ts) fid tf  or  KEField (KEDeref (KEVar p tp) ts) fid tf *)
    destruct a as [| | | |s ts| |a2 ts| | | | | | |]; try discriminate.
    + repeat rewrite andb_true_iff in Hpure; destruct Hpure as [[[_ _] Hnvs] Hnvf].
      apply negb_true_iff in Hnvs; apply is_nonvol_scalar_btype_nonvol in Hnvf.
      eapply eval_efield_determ; [exact Hnvf | | exact H1 | exact H2].
      intros va vb Ha Hb; eapply eval_evar_any_nonvol_determ; [exact Hnvs | exact Ha | exact Hb].
    + destruct a2 as [| | | |p tp| | | | | | | | |]; try discriminate.
      repeat rewrite andb_true_iff in Hpure; destruct Hpure as [[[[_ _] Hnvp] Hnvs] Hnvf].
      apply negb_true_iff in Hnvp; apply negb_true_iff in Hnvs; apply is_nonvol_scalar_btype_nonvol in Hnvf.
      eapply eval_efield_determ; [exact Hnvf | | exact H1 | exact H2].
      intros va vb Ha Hb; eapply eval_ederef_determ; [exact Hnvs | | exact Ha | exact Hb].
      intros vc vd Hc Hd; eapply eval_evar_any_nonvol_determ; [exact Hnvp | exact Hc | exact Hd].
Qed.

Lemma rewrite_postinc_pair_sound : forall fe ge e s1 s2 s2' le m tr le' m' out,
  rewrite_postinc_pair s1 s2 = Some s2' ->
  ClightBigstep.exec_stmt fe ge e le m (Clight.Ssequence (to_clight_stmt s1) (to_clight_stmt s2')) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (Clight.Ssequence (to_clight_stmt s1) (to_clight_stmt s2)) tr le' m' out.
Proof.
  intros fe ge e s1 s2 s2' le m tr le' m' out Hrw Hexec.
  unfold rewrite_postinc_pair in Hrw.
  destruct s1 as [| |t1 lv1| | | | | | | | | | | | |]; try discriminate.
  destruct s2 as [|lv2 r2| | | | | | | | | | | | | |]; try discriminate.
  destruct r2 as [| | | | | | | | |op e1 e2 rty|rc tc| | |]; try discriminate.
  - (* KEBinop *)
    destruct e1 as [| | | | |t2 tt2| | | | | | | |]; try discriminate.
    destruct (Z.gtb t1 0 && Z.eqb t1 t2 && is_pure_postinc_lval lv1 &&
              kexpr_eqb lv1 lv2 && btype_eqb (clight_typeof lv1) tt2) eqn:Hg; [|discriminate].
    inversion Hrw; subst s2'.
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[[[_ Ht] Hpure] Hlv] Htt].
    apply Z.eqb_eq in Ht; apply kexpr_eqb_eq in Hlv; apply btype_eqb_eq in Htt; subst.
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
    | Hev_s : eval_expr _ _ le ?m0 (to_clight_expr lv2) ?vs,
      Hev_b : eval_expr _ _ (PTree.set _ ?vs le) ?m0 (to_clight_expr lv2) ?vb |- _ =>
        pose proof (eval_postinc_lval_determ ge e le _ m0 lv2 vs vb Hpure Hev_s Hev_b) as ->;
        simpl; eapply exec_Sseq_1 with (t1 := E0) (t2 := E0); [eapply exec_Sset; exact Hev_s |];
        eapply exec_Sassign;
          [eassumption
          | eapply eval_Ebinop;
            [ apply eval_Etempvar; rewrite PTree.gss; reflexivity
            | eassumption
            | rewrite !to_clight_expr_typeof in *; cbn [Clight.typeof] in *; eassumption ]
          | eassumption | eassumption]
    end.
  - (* KECast (KEBinop ...) tc *)
    destruct rc as [| | | | | | | | |op e1 e2 rty| | | |]; try discriminate.
    destruct e1 as [| | | | |t2 tt2| | | | | | | |]; try discriminate.
    destruct (Z.gtb t1 0 && Z.eqb t1 t2 && is_pure_postinc_lval lv1 &&
              kexpr_eqb lv1 lv2 && btype_eqb (clight_typeof lv1) tt2) eqn:Hg; [|discriminate].
    inversion Hrw; subst s2'.
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[[[_ Ht] Hpure] Hlv] Htt].
    apply Z.eqb_eq in Ht; apply kexpr_eqb_eq in Hlv; apply btype_eqb_eq in Htt; subst.
    simpl in Hexec; inversion Hexec; subst;
      [| match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inversion Hs1; subst; contradiction end].
    lazymatch goal with
    | Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal,
      Hs2 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        inversion Hs1; subst; inversion Hs2; subst
    end.
    lazymatch goal with
    | Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
        inversion Hc; subst;
        [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inversion Hl end]
    end.
    lazymatch goal with
    | Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
        inversion Hb; subst;
        [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inversion Hl end]
    end.
    lazymatch goal with
    | Hev_s : eval_expr _ _ le ?m0 (to_clight_expr lv2) ?vs,
      Hev_b : eval_expr _ _ (PTree.set _ ?vs le) ?m0 (to_clight_expr lv2) ?vb |- _ =>
        pose proof (eval_postinc_lval_determ ge e le _ m0 lv2 vs vb Hpure Hev_s Hev_b) as ->;
        simpl; eapply exec_Sseq_1 with (t1 := E0) (t2 := E0); [eapply exec_Sset; exact Hev_s |];
        eapply exec_Sassign;
          [eassumption
          | eapply eval_Ecast;
            [ eapply eval_Ebinop;
              [ apply eval_Etempvar; rewrite PTree.gss; reflexivity
              | eassumption
              | rewrite !to_clight_expr_typeof in *; cbn [Clight.typeof] in *; eassumption ]
            | eassumption ]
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
  intros s1 [| | | | | |s2a rest| | | | | | | | |];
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
  | KSSwitch _ cs =>
      S ((fix go l := match l with nil => 0%nat | (_, b) :: tl => (postinc_stmt_size b + go tl)%nat end) cs)
  | KSLabel _ s1 => S (postinc_stmt_size s1)
  | _ => 1%nat
  end.

Fixpoint postinc_cases_size (cs : list (option Z * clight_stmt)) : nat :=
  match cs with
  | nil => 0%nat
  | (_, b) :: tl => (postinc_stmt_size b + postinc_cases_size tl)%nat
  end.

Lemma postinc_stmt_size_switch : forall c cs,
  postinc_stmt_size (KSSwitch c cs) = S (postinc_cases_size cs).
Proof.
  intros c cs; simpl; f_equal.
Qed.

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

Lemma norm_postinc_switch_eq : forall c cs,
  norm_postinc_clight (KSSwitch c cs) = KSSwitch c (norm_postinc_cases cs).
Proof. intros c cs; simpl; f_equal. Qed.

Lemma select_switch_norm_postinc : forall n cs,
  exists cs_orig,
    Clight.select_switch n (to_labeled_statements (norm_postinc_cases cs)) =
      to_labeled_statements (norm_postinc_cases cs_orig) /\
    Clight.select_switch n (to_labeled_statements cs) = to_labeled_statements cs_orig /\
    (postinc_cases_size cs_orig <= postinc_cases_size cs)%nat.
Proof.
  intros n cs.
  assert (Hdef : forall l,
    exists l',
      Clight.select_switch_default (to_labeled_statements (norm_postinc_cases l)) =
        to_labeled_statements (norm_postinc_cases l') /\
      Clight.select_switch_default (to_labeled_statements l) = to_labeled_statements l' /\
      (postinc_cases_size l' <= postinc_cases_size l)%nat).
  { induction l as [|[k b] tl IH]; simpl; [exists nil; repeat split; try reflexivity; lia|].
    destruct k; [destruct IH as [l' [H1 [H2 H3]]]; exists l'; repeat split; try assumption; lia
                | exists ((None, b) :: tl); repeat split; try reflexivity; lia]. }
  assert (Hcase : forall l,
    (Clight.select_switch_case n (to_labeled_statements (norm_postinc_cases l)) = None /\
     Clight.select_switch_case n (to_labeled_statements l) = None) \/
    exists l',
      Clight.select_switch_case n (to_labeled_statements (norm_postinc_cases l)) =
        Some (to_labeled_statements (norm_postinc_cases l')) /\
      Clight.select_switch_case n (to_labeled_statements l) = Some (to_labeled_statements l') /\
      (postinc_cases_size l' <= postinc_cases_size l)%nat).
  { induction l as [|[k b] tl IH]; simpl; [left; split; reflexivity|].
    destruct k as [kv|]; simpl.
    - destruct (zeq kv n).
      + right; exists ((Some kv, b) :: tl); repeat split; try reflexivity; lia.
      + destruct IH as [[H1 H2] | [l' [H1 [H2 H3]]]]; [left; auto | right; exists l'; repeat split; try assumption; lia].
    - destruct IH as [[H1 H2] | [l' [H1 [H2 H3]]]]; [left; auto | right; exists l'; repeat split; try assumption; lia]. }
  unfold Clight.select_switch.
  destruct (Hcase cs) as [[H1 H2] | [l' [H1 [H2 H3]]]].
  - rewrite H1, H2; apply Hdef.
  - rewrite H1, H2; exists l'; repeat split; try assumption; lia.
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
  destruct ks as [| | | | | |ks1 ks2|cond ks1 ks2|kl1 kl2|kc kcs| | | | | |klbl ks1]; try exact Hexec.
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
  - (* KSSwitch *)
    rewrite norm_postinc_switch_eq, to_clight_switch_eq in Hexec.
    rewrite to_clight_switch_eq.
    inversion Hexec; subst.
    lazymatch goal with
    | Hev : eval_expr _ _ _ _ _ _,
      Hsa : sem_switch_arg _ _ = Some ?n0,
      Hsw : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch ?n0 _)) _ _ _ _ |- _ =>
        destruct (select_switch_norm_postinc n0 kcs) as [cs_orig [Hsel1 [Hsel2 Hsz]]];
        rewrite Hsel1 in Hsw;
        eapply exec_Sswitch; [exact Hev | exact Hsa |];
        rewrite Hsel2;
        assert (Hseq_sim : forall l,
          (postinc_cases_size l < postinc_stmt_size (KSSwitch kc kcs))%nat ->
          forall le_a m_a tr_a le_b m_b out_b,
            ClightBigstep.exec_stmt fe ge e le_a m_a
              (Clight.seq_of_labeled_statement (to_labeled_statements (norm_postinc_cases l))) tr_a le_b m_b out_b ->
            ClightBigstep.exec_stmt fe ge e le_a m_a
              (Clight.seq_of_labeled_statement (to_labeled_statements l)) tr_a le_b m_b out_b) by
          (induction l as [|[k b] tl IHl]; intros Hlt le_a m_a tr_a le_b m_b out_b Hx; simpl in *; [exact Hx|];
           inversion Hx; subst;
           [ eapply exec_Sseq_1;
               [ eapply IH with (m := postinc_stmt_size b); [lia | reflexivity | eassumption]
               | apply IHl; [lia | eassumption] ]
           | eapply exec_Sseq_2;
               [ eapply IH with (m := postinc_stmt_size b); [lia | reflexivity | eassumption]
               | assumption ] ]);
        apply Hseq_sim; [rewrite postinc_stmt_size_switch; lia | exact Hsw]
    end.
  - (* KSLabel *)
    simpl in Hexec; inversion Hexec.
Qed.
