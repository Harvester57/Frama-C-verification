(** * CilClightTierC2: Wave 2b sound Tier C alignment passes & CompCert 3.18 proofs.

    Provides five unconditionally sound normalization passes with zero Admitted
    and zero custom axioms:
    1. Dead-read-covered Clight KSSet elimination (`norm_tierc2_dead_var_set_clight`):
       drops dead `KSSet kid (KEVar vid ty)` immediately before `KSAssign lhs rhs`
       when `ty` is non-volatile and `rhs` unconditionally evaluates `KEVar vid ty`.
    2. Implicit pointer-to-pointer cast stripping on Clight `KSAssign`
       (`norm_tierc2_ptr_assign_cast_clight`): strips pointer-to-pointer casts on
       assignment to pointer lvals via CompCert `Cop.sem_cast` pointer identity.
    3. Symmetric `*(arr + 0)` -> `*arr` deref alignment on BOTH CIL and Clight
       (`norm_tierc2_deref_arr0_cil` and `norm_tierc2_deref_arr0_clight`).
    4. CIL ternary-to-assign lifting (`norm_tierc2_ternary_assign_cil`): pushes
       `CSAssign (CLVar vid ty) (CETemp tid ty1)` into `CSIf` branches ending in
       `CSSetTemp tid e` when `tid` is dead after the sequence.
    5. Identity volatile-qualifier cast stripping on Clight 32-bit int binops
       (`norm_tierc2_vol_cast_clight`): strips volatile casts on scalar integer
       binops so volatile post-increment `VStore` temp inlining matches CIL. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightNormalize
  CilClightShortCircuit CilClightPreInc CilClightStmtNorm
  CilClightTierCCfgInit ValidatorTierCCfgInitSound.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Dead-read-covered Clight KSSet elimination (fixes empty_cond.c)        *)
(* ========================================================================= *)

Fixpoint expr_always_evals_var (vid : Z) (ty : btype) (e : clight_expr) : bool :=
  match e with
  | KEVar id' ty' => Pos.eqb (pos_of_z id') (pos_of_z vid) && btype_eqb ty' ty
  | KEUnop _ a _ | KECast a _ => expr_always_evals_var vid ty a
  | KEBinop _ a b _ => expr_always_evals_var vid ty a || expr_always_evals_var vid ty b
  | _ => false
  end.

Lemma expr_always_evals_var_sound : forall ge e le m vid ty ex v,
  Clight.eval_expr ge e le m (to_clight_expr ex) v ->
  expr_always_evals_var vid ty ex = true ->
  exists vx, Clight.eval_expr ge e le m (Clight.Evar (pos_of_z vid) (to_ctype ty)) vx.
Proof.
  intros ge e le m vid ty ex; induction ex; intros vv Hev He; simpl in He; try discriminate.
  - apply andb_true_iff in He as [Hid Hty]; apply Pos.eqb_eq in Hid; apply btype_eqb_eq in Hty; subst.
    simpl in Hev; rewrite Hid in Hev; exists vv; exact Hev.
  - simpl in Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
      eapply IHex; eassumption.
  - simpl in Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
      apply orb_true_iff in He as [Ha|Hb]; [eapply IHex1 | eapply IHex2]; eassumption.
  - simpl in Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
      eapply IHex; eassumption.
Qed.

Fixpoint norm_tierc2_dead_var_set_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSSet kid (KEVar vid ty)) rest =>
      let rest' := norm_tierc2_dead_var_set_aux after rest in
      if Z.gtb kid 0 && negb (after (pos_of_z kid)) && negb (btype_volatile ty) then
        match rest' with
        | KSAssign lhs rhs =>
            if negb (sc_expr_reads_id (pos_of_z kid) lhs) &&
               negb (sc_expr_reads_id (pos_of_z kid) rhs) &&
               expr_always_evals_var vid ty rhs
            then KSAssign lhs rhs
            else KSSeq (KSSet kid (KEVar vid ty)) rest'
        | KSSeq (KSAssign lhs rhs) tl =>
            if negb (sc_expr_reads_id (pos_of_z kid) lhs) &&
               negb (sc_expr_reads_id (pos_of_z kid) rhs) &&
               negb (sc_stmt_reads_id (pos_of_z kid) tl) &&
               expr_always_evals_var vid ty rhs
            then KSSeq (KSAssign lhs rhs) tl
            else KSSeq (KSSet kid (KEVar vid ty)) rest'
        | _ => KSSeq (KSSet kid (KEVar vid ty)) rest'
        end
      else KSSeq (KSSet kid (KEVar vid ty)) rest'
  | KSSeq a b =>
      let b' := norm_tierc2_dead_var_set_aux after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      KSSeq (norm_tierc2_dead_var_set_aux la a) b'
  | KSIf c t f => KSIf c (norm_tierc2_dead_var_set_aux after t) (norm_tierc2_dead_var_set_aux after f)
  | KSLoop b i =>
      let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
      KSLoop (norm_tierc2_dead_var_set_aux la b) (norm_tierc2_dead_var_set_aux la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc2_dead_var_set_aux la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc2_dead_var_set_aux after b)
  | other => other
  end.

Definition norm_tierc2_dead_var_set_clight (s : clight_stmt) : clight_stmt :=
  norm_tierc2_dead_var_set_aux (fun _ => false) s.

Lemma norm_tierc2_dead_var_set_aux_reads_sub : forall s after id,
  sc_stmt_reads_id id (norm_tierc2_dead_var_set_aux after s) = true ->
  sc_stmt_reads_id id s = true.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros after id Hrd; cbn [norm_tierc2_dead_var_set_aux sc_stmt_reads_id] in *; try exact Hrd.
  - destruct s1 as [| |kid sub| | | | | | | | | | | | |];
      try (apply orb_true_iff in Hrd as [Hrd|Hrd]; [apply IHs1 in Hrd; rewrite Hrd; reflexivity | apply IHs2 in Hrd; rewrite Hrd, orb_true_r; reflexivity]).
    destruct sub as [| | | |vid ty| | | | | | | | |];
      try (apply orb_true_iff in Hrd as [Hrd|Hrd]; [apply IHs1 in Hrd; rewrite Hrd; reflexivity | apply IHs2 in Hrd; rewrite Hrd, orb_true_r; reflexivity]).
    simpl in Hrd |- *.
    destruct (Z.gtb kid 0 && negb (after (pos_of_z kid)) && negb (btype_volatile ty));
      [|simpl in Hrd; eapply IHs2; exact Hrd].
    destruct (norm_tierc2_dead_var_set_aux after s2) as [|lhs rhs| | | | |r1 r2| | | | | | | | |] eqn:Er;
      try (eapply IHs2; rewrite Er; exact Hrd).
    + destruct (negb (sc_expr_reads_id (pos_of_z kid) lhs) && negb (sc_expr_reads_id (pos_of_z kid) rhs) && expr_always_evals_var vid ty rhs);
        eapply IHs2; rewrite Er; exact Hrd.
    + destruct r1 as [|lhs rhs| | | | | | | | | | | | | |]; try (eapply IHs2; rewrite Er; exact Hrd).
      destruct (negb (sc_expr_reads_id (pos_of_z kid) lhs) && negb (sc_expr_reads_id (pos_of_z kid) rhs) && negb (sc_stmt_reads_id (pos_of_z kid) r2) && expr_always_evals_var vid ty rhs);
        eapply IHs2; rewrite Er; exact Hrd.
  - apply orb_true_iff in Hrd as [Hrd|Hrd];
      [apply orb_true_iff in Hrd as [Hrd|Hrd]; [rewrite Hrd; reflexivity | apply IHs1 in Hrd; rewrite Hrd, orb_true_r; reflexivity]
      |apply IHs2 in Hrd; rewrite Hrd, orb_true_r; reflexivity].
  - apply orb_true_iff in Hrd as [Hrd|Hrd]; [apply IHs1 in Hrd; rewrite Hrd; reflexivity | apply IHs2 in Hrd; rewrite Hrd, orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    apply orb_r; match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id1 => sc_cases_reads_id id1 cs || after id1) in Hcs; clearbody la;
      clear - Hca Hcs; induction cs as [|[k b] tl IHc]; simpl in *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [Hb0|Htl0];
        [rewrite (Hb la id Hb0); reflexivity | rewrite (IHc Htl Htl0), orb_true_r; reflexivity] end.
  - apply IHs in Hrd; exact Hrd.
Qed.

Lemma norm_tierc2_dead_var_set_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierc2_dead_var_set_aux after s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros after P Hna;
    cbn [norm_tierc2_dead_var_set_aux]; try apply clight_te_sim_id.
  - assert (Hgen :
      let b' := norm_tierc2_dead_var_set_aux after s2 in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      clight_te_sim fe ge e (KSSeq (norm_tierc2_dead_var_set_aux la s1) b') (KSSeq s1 s2) P)
      by (intros b' la; apply clight_te_sim_seq;
          [apply IHs1; intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha]; [congruence | exact (Hna id Ha Hp)]
          |apply IHs2; exact Hna]).
    destruct s1 as [| |kid sub| | | | | | | | | | | | |]; try exact Hgen.
    destruct sub as [| | | |vid ty| | | | | | | | |]; try exact Hgen.
    intros le1 le2 m tr le1' m' out Hx Hag.
    assert (Hcol : forall col,
      ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt col) tr le1' m' out ->
      te_agree_on (fun id => sc_stmt_reads_id id col = true \/ P id) le1 le2 ->
      (forall le2a, ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt col) tr le2a m' out ->
         exists le2b, ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSSeq (KSSet kid (KEVar vid ty)) (norm_tierc2_dead_var_set_aux after s2))) tr le2b m' out /\ te_agree_on P le2a le2b) ->
      exists le2', ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSSeq (KSSet kid (KEVar vid ty)) s2)) tr le2' m' out /\ te_agree_on P le1' le2').
    { intros col Hc HagC Hlift.
      destruct (clight_te_sim_id fe ge e col P _ _ _ _ _ _ _ Hc HagC) as [le2a [Hc2 HagA]].
      destruct (Hlift le2a Hc2) as [le2b [Hseq HagB]].
      simpl in Hseq; inv Hseq; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hr : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (norm_tierc2_dead_var_set_aux after s2)) _ _ _ _ |- _ =>
        inv Hset; lazymatch goal with Hev : Clight.eval_expr _ _ _ ?m0 _ ?v |- _ =>
          destruct (IHs2 after P Hna _ _ m0 _ le2b m' out Hr (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]];
          exists le2'; split; [cbn [to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hev | exact Hs2]
                              |eapply te_agree_on_trans; [exact HagA | eapply te_agree_on_trans; eassumption]] end end. }
    cbv zeta in Hx, Hag.
    destruct (Z.gtb kid 0 && negb (after (pos_of_z kid)) && negb (btype_volatile ty)) eqn:Hg0;
      [|eapply Hcol; [exact Hx | exact Hag | intros le2a Hc2; exists le2a; split; [exact Hc2 | apply te_agree_on_refl]]].
    repeat rewrite andb_true_iff in Hg0; destruct Hg0 as [[_ Hna_k] _]; apply negb_true_iff in Hna_k;
      assert (HnotP : ~ P (pos_of_z kid)) by exact (Hna _ Hna_k).
    destruct (norm_tierc2_dead_var_set_aux after s2) as [|lhs rhs| | | | |r1 r2| | | | | | | | |] eqn:Er;
      try (eapply Hcol; [exact Hx | exact Hag | intros le2a Hc2; exists le2a; split; [exact Hc2 | apply te_agree_on_refl]]).
    + destruct (negb (sc_expr_reads_id (pos_of_z kid) lhs) && negb (sc_expr_reads_id (pos_of_z kid) rhs) && expr_always_evals_var vid ty rhs) eqn:Hg;
        [|eapply Hcol; [exact Hx | exact Hag | intros le2a Hc2; exists le2a; split; [exact Hc2 | apply te_agree_on_refl]]].
      repeat rewrite andb_true_iff in Hg; destruct Hg as [[Hnl Hnr] Hev].
      apply negb_true_iff in Hnl; apply negb_true_iff in Hnr.
      eapply Hcol; [exact Hx | exact Hag | intros le2a Hc2].
      assert (Hvv : exists vx, Clight.eval_expr ge e le2 m (Clight.Evar (pos_of_z vid) (to_ctype ty)) vx)
        by (simpl in Hc2; inv Hc2; eapply expr_always_evals_var_sound; eassumption).
      destruct Hvv as [vx Hvx].
      assert (Hc2' : ClightBigstep.exec_stmt fe ge e (Maps.PTree.set (pos_of_z kid) vx le2) m (to_clight_stmt (KSAssign lhs rhs)) tr (Maps.PTree.set (pos_of_z kid) vx le2) m' out).
      { destruct (exec_stmt_te_agree fe ge e (KSAssign lhs rhs) le2 (Maps.PTree.set (pos_of_z kid) vx le2) m tr le2a m' out Hc2 (fun id => id <> pos_of_z kid)
                    (fun id Hid Heq => match eq_ind id (fun x => sc_stmt_reads_id x (KSAssign lhs rhs) = true) Hid (pos_of_z kid) Heq with Hq =>
                       eq_ind true (fun b => if b then True else False) I false (eq_trans (eq_sym Hq) (eq_trans (f_equal2 orb Hnl Hnr) eq_refl)) end)
                    (fun id Hid => eq_sym (Maps.PTree.gso _ _ Hid))) as [le2b [Hb _]].
        assert (le2b = Maps.PTree.set (pos_of_z kid) vx le2) by (inv Hb; reflexivity); subst; exact Hb. }
      assert (Heq_le : le2a = le2) by (inv Hc2; reflexivity); subst le2a.
      exists (Maps.PTree.set (pos_of_z kid) vx le2); split.
      * cbn [to_clight_stmt]; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hvx | exact Hc2'].
      * intros id Hp; symmetry; apply Maps.PTree.gso; intro Heq; subst; contradiction.
    + destruct r1 as [|lhs rhs| | | | | | | | | | | | | |];
        try (eapply Hcol; [exact Hx | exact Hag | intros le2a Hc2; exists le2a; split; [exact Hc2 | apply te_agree_on_refl]]).
      destruct (negb (sc_expr_reads_id (pos_of_z kid) lhs) && negb (sc_expr_reads_id (pos_of_z kid) rhs) && negb (sc_stmt_reads_id (pos_of_z kid) r2) && expr_always_evals_var vid ty rhs) eqn:Hg;
        [|eapply Hcol; [exact Hx | exact Hag | intros le2a Hc2; exists le2a; split; [exact Hc2 | apply te_agree_on_refl]]].
      repeat rewrite andb_true_iff in Hg; destruct Hg as [[[Hnl Hnr] Hnt] Hev].
      apply negb_true_iff in Hnl; apply negb_true_iff in Hnr; apply negb_true_iff in Hnt.
      eapply Hcol; [exact Hx | exact Hag | intros le2a Hc2].
      assert (Hvv : exists vx, Clight.eval_expr ge e le2 m (Clight.Evar (pos_of_z vid) (to_ctype ty)) vx)
        by (simpl in Hc2; inv Hc2; lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Ha; try contradiction; eapply expr_always_evals_var_sound; eassumption end).
      destruct Hvv as [vx Hvx].
      destruct (exec_stmt_te_agree fe ge e (KSSeq (KSAssign lhs rhs) r2) le2 (Maps.PTree.set (pos_of_z kid) vx le2) m tr le2a m' out Hc2 (fun id => id <> pos_of_z kid)
                  (fun id Hid Heq => match eq_ind id (fun x => sc_stmt_reads_id x (KSSeq (KSAssign lhs rhs) r2) = true) Hid (pos_of_z kid) Heq with Hq =>
                     eq_ind true (fun b => if b then True else False) I false (eq_trans (eq_sym Hq) (eq_trans (f_equal2 orb (f_equal2 orb Hnl Hnr) Hnt) eq_refl)) end)
                  (fun id Hid => eq_sym (Maps.PTree.gso _ _ Hid))) as [le2b [Hb HagB]].
      exists le2b; split.
      * cbn [to_clight_stmt]; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hvx | exact Hb].
      * eapply te_agree_on_mono; [|exact HagB]; intros id Hp Heq; subst; contradiction.
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2]; exact Hna.
  - set (la := fun id : ident => sc_stmt_reads_id id s1 || sc_stmt_reads_id id s2 || after id);
    assert (Hna_la : forall id, la id = false -> ~ (sc_stmt_reads_id id (norm_tierc2_dead_var_set_aux la s1) = true \/ sc_stmt_reads_id id (norm_tierc2_dead_var_set_aux la s2) = true \/ P id))
      by (intros id Hf [H1|[H2|Hp]]; unfold la in Hf; apply orb_false_iff in Hf as [H12 Ha]; apply orb_false_iff in H12 as [Hs1 Hs2];
          [pose proof (norm_tierc2_dead_var_set_aux_reads_sub s1 la id H1); congruence
          |pose proof (norm_tierc2_dead_var_set_aux_reads_sub s2 la id H2); congruence
          |exact (Hna id Ha Hp)]);
    apply clight_te_sim_loop; [apply IHs1 | apply IHs2]; exact Hna_la.
  - set (la := fun id : ident => sc_cases_reads_id id cases || after id);
    set (Psw := fun id : ident => sc_cases_reads_id id ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc2_dead_var_set_aux la b) :: go tl end) cases) = true \/ P id);
    assert (Hna_la : forall id, la id = false -> ~ Psw id)
      by (intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hcs Ha];
          [pose proof (sc_cases_reads_id_map_sub _ cases id (fun b => norm_tierc2_dead_var_set_aux_reads_sub b la id) Hr); congruence | exact (Hna id Ha Hp)]);
    eapply clight_te_sim_switch; fold Psw; clearbody Psw la;
    lazymatch goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca Hna_la; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; split; [apply Hb; exact Hna_la | apply IHc; exact Htl] end.
  - intros le1 le2 m tr le1' m' out Hx Hag; simpl in Hx; inv Hx.
Qed.

Lemma norm_tierc2_dead_var_set_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc2_dead_var_set_clight s)) tr le' m' out ->
  exists le_orig', ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig' m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierc2_dead_var_set_aux_sound fe ge e s (fun _ => false) (fun _ => False) (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _)) as [le2 [H2 _]]; exists le2; exact H2.
Qed.

(* ========================================================================= *)
(* 2. Pointer-to-pointer implicit cast strip on Clight KSAssign              *)
(* ========================================================================= *)

Definition strip_ptr_assign_cast_clight (lv rhs : clight_expr) : clight_expr :=
  match clight_typeof lv, rhs with
  | BTpointer _ false, KECast e (BTpointer _ false) =>
      match clight_typeof e with
      | BTpointer _ false => e
      | _ => rhs
      end
  | _, _ => rhs
  end.

Fixpoint norm_tierc2_ptr_assign_cast_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv rhs => KSAssign lv (strip_ptr_assign_cast_clight lv rhs)
  | KSSeq a b => KSSeq (norm_tierc2_ptr_assign_cast_clight a) (norm_tierc2_ptr_assign_cast_clight b)
  | KSIf c t f => KSIf c (norm_tierc2_ptr_assign_cast_clight t) (norm_tierc2_ptr_assign_cast_clight f)
  | KSLoop b i => KSLoop (norm_tierc2_ptr_assign_cast_clight b) (norm_tierc2_ptr_assign_cast_clight i)
  | KSSwitch c cs =>
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc2_ptr_assign_cast_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc2_ptr_assign_cast_clight b)
  | other => other
  end.

Lemma sem_cast_ptr_ptr_factor : forall v a b c m v',
  Cop.sem_cast v (Ctypes.Tpointer a Ctypes.noattr) (Ctypes.Tpointer c Ctypes.noattr) m = Some v' ->
  exists v1,
    Cop.sem_cast v (Ctypes.Tpointer a Ctypes.noattr) (Ctypes.Tpointer b Ctypes.noattr) m = Some v1 /\
    Cop.sem_cast v1 (Ctypes.Tpointer b Ctypes.noattr) (Ctypes.Tpointer c Ctypes.noattr) m = Some v'.
Proof.
  intros v a b c m v' H; unfold Cop.sem_cast in *; simpl in *; change Archi.ptr64 with true in *;
    destruct v; simpl in *; try discriminate; inv H; eexists; split; reflexivity.
Qed.

Lemma norm_tierc2_ptr_assign_cast_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc2_ptr_assign_cast_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc2_ptr_assign_cast_clight] in *; try exact Hx.
  - lazymatch goal with |- ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (KSAssign ?lv ?rhs)) _ _ _ _ =>
      unfold strip_ptr_assign_cast_clight in Hx;
      destruct (clight_typeof lv) as [| | | |el1 [|]| | | |] eqn:Elv; try exact Hx;
      destruct rhs as [| | | | | | | | | |e0 [| | | |el2 [|]| | | |]| | |]; try exact Hx;
      destruct (clight_typeof e0) as [| | | |el0 [|]| | | |] eqn:Ee0; try exact Hx;
      simpl in Hx |- *; inv Hx;
      lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (to_clight_expr lv) _ _ _,
                          Hrv : Clight.eval_expr _ _ _ _ (to_clight_expr e0) ?v0,
                          Hca : Cop.sem_cast ?v0 _ _ m = Some ?v',
                          Has : Clight.assign_loc _ _ m _ _ _ ?v' m' |- _ =>
        rewrite !to_clight_expr_typeof, Elv, Ee0 in Hca; simpl in Hca;
        destruct (sem_cast_ptr_ptr_factor v0 (to_ctype el0) (to_ctype el2) (to_ctype el1) m v' Hca) as [v1 [Hc1 Hc2]];
        eapply ClightBigstep.exec_Sassign;
        [exact Hlv
        |eapply Clight.eval_Ecast; [exact Hrv | rewrite to_clight_expr_typeof, Ee0; exact Hc1]
        |rewrite to_clight_expr_typeof, Elv; simpl; exact Hc2
        |exact Has] end end.
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 3. Symmetric *(arr + 0) -> *arr deref alignment (CIL and Clight)          *)
(* ========================================================================= *)

Definition is_zero_int_btype (z : Z) (t : btype) : bool :=
  match t with
  | BTint _ _ false => Z.eqb z 0
  | _ => false
  end.

Fixpoint norm_tierc2_deref_arr0_expr_cil (e : cil_expr) : cil_expr :=
  match e with
  | CEDeref a t =>
      let a' := norm_tierc2_deref_arr0_expr_cil a in
      match a' with
      | CEBinop BAdd arr (CEConstInt z tz) (BTpointer el false) =>
          match cil_typeof arr with
          | BTarray el0 _ false =>
              if is_zero_int_btype z tz && btype_eqb el el0 && btype_eqb el t && negb (btype_volatile t)
              then CEDeref arr t else CEDeref a' t
          | _ => CEDeref a' t
          end
      | CEBinop BAdd arr (CEConstLong z (BTlong _ false)) (BTpointer el false) =>
          match cil_typeof arr with
          | BTarray el0 _ false =>
              if Z.eqb z 0 && btype_eqb el el0 && btype_eqb el t && negb (btype_volatile t)
              then CEDeref arr t else CEDeref a' t
          | _ => CEDeref a' t
          end
      | _ => CEDeref a' t
      end
  | CEAddrof a t => CEAddrof (norm_tierc2_deref_arr0_expr_cil a) t
  | CEUnop op a t => CEUnop op (norm_tierc2_deref_arr0_expr_cil a) t
  | CEBinop op a b t => CEBinop op (norm_tierc2_deref_arr0_expr_cil a) (norm_tierc2_deref_arr0_expr_cil b) t
  | CECast a t => CECast (norm_tierc2_deref_arr0_expr_cil a) t
  | CEField a fid t => CEField (norm_tierc2_deref_arr0_expr_cil a) fid t
  | CECond c a b t => CECond (norm_tierc2_deref_arr0_expr_cil c) (norm_tierc2_deref_arr0_expr_cil a) (norm_tierc2_deref_arr0_expr_cil b) t
  | CEBitfield a fid t => CEBitfield (norm_tierc2_deref_arr0_expr_cil a) fid t
  | other => other
  end.

Fixpoint norm_tierc2_deref_arr0_lval_cil (lv : cil_lval) : cil_lval :=
  match lv with
  | CLVar id t => CLVar id t
  | CLDeref a t =>
      let a' := norm_tierc2_deref_arr0_expr_cil a in
      match a' with
      | CEBinop BAdd arr (CEConstInt z tz) (BTpointer el false) =>
          match cil_typeof arr with
          | BTarray el0 _ false =>
              if is_zero_int_btype z tz && btype_eqb el el0 && btype_eqb el t && negb (btype_volatile t)
              then CLDeref arr t else CLDeref a' t
          | _ => CLDeref a' t
          end
      | CEBinop BAdd arr (CEConstLong z (BTlong _ false)) (BTpointer el false) =>
          match cil_typeof arr with
          | BTarray el0 _ false =>
              if Z.eqb z 0 && btype_eqb el el0 && btype_eqb el t && negb (btype_volatile t)
              then CLDeref arr t else CLDeref a' t
          | _ => CLDeref a' t
          end
      | _ => CLDeref a' t
      end
  | CLField lv0 fid t => CLField (norm_tierc2_deref_arr0_lval_cil lv0) fid t
  | CLBitfield lv0 fid t => CLBitfield (norm_tierc2_deref_arr0_lval_cil lv0) fid t
  end.

Fixpoint norm_tierc2_deref_arr0_stmt_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv rhs => CSAssign (norm_tierc2_deref_arr0_lval_cil lv) (norm_tierc2_deref_arr0_expr_cil rhs)
  | CSSetTemp t rhs => CSSetTemp t (norm_tierc2_deref_arr0_expr_cil rhs)
  | CSCall ret fn args => CSCall ret (norm_tierc2_deref_arr0_expr_cil fn) (map norm_tierc2_deref_arr0_expr_cil args)
  | CSVolatileLoad r a t => CSVolatileLoad r (norm_tierc2_deref_arr0_expr_cil a) t
  | CSVolatileStore a r t => CSVolatileStore (norm_tierc2_deref_arr0_expr_cil a) (norm_tierc2_deref_arr0_expr_cil r) t
  | CSSeq a b => CSSeq (norm_tierc2_deref_arr0_stmt_cil a) (norm_tierc2_deref_arr0_stmt_cil b)
  | CSIf c t f => CSIf (norm_tierc2_deref_arr0_expr_cil c) (norm_tierc2_deref_arr0_stmt_cil t) (norm_tierc2_deref_arr0_stmt_cil f)
  | CSLoop b i => CSLoop (norm_tierc2_deref_arr0_stmt_cil b) (norm_tierc2_deref_arr0_stmt_cil i)
  | CSSwitch c cs =>
      CSSwitch (norm_tierc2_deref_arr0_expr_cil c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc2_deref_arr0_stmt_cil b) :: go tl end) cs)
  | CSReturn oe => CSReturn (option_map norm_tierc2_deref_arr0_expr_cil oe)
  | CSLabel l b => CSLabel l (norm_tierc2_deref_arr0_stmt_cil b)
  | other => other
  end.

Fixpoint norm_tierc2_deref_arr0_expr_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEDeref a t =>
      let a' := norm_tierc2_deref_arr0_expr_clight a in
      match a' with
      | KEBinop BAdd arr (KEConstInt z tz) (BTpointer el false) =>
          match clight_typeof arr with
          | BTarray el0 _ false =>
              if is_zero_int_btype z tz && btype_eqb el el0 && btype_eqb el t && negb (btype_volatile t)
              then KEDeref arr t else KEDeref a' t
          | _ => KEDeref a' t
          end
      | KEBinop BAdd arr (KEConstLong z (BTlong _ false)) (BTpointer el false) =>
          match clight_typeof arr with
          | BTarray el0 _ false =>
              if Z.eqb z 0 && btype_eqb el el0 && btype_eqb el t && negb (btype_volatile t)
              then KEDeref arr t else KEDeref a' t
          | _ => KEDeref a' t
          end
      | _ => KEDeref a' t
      end
  | KEAddrof a t => KEAddrof (norm_tierc2_deref_arr0_expr_clight a) t
  | KEUnop op a t => KEUnop op (norm_tierc2_deref_arr0_expr_clight a) t
  | KEBinop op a b t => KEBinop op (norm_tierc2_deref_arr0_expr_clight a) (norm_tierc2_deref_arr0_expr_clight b) t
  | KECast a t => KECast (norm_tierc2_deref_arr0_expr_clight a) t
  | KEField a fid t => KEField (norm_tierc2_deref_arr0_expr_clight a) fid t
  | other => other
  end.

Fixpoint norm_tierc2_deref_arr0_stmt_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv rhs => KSAssign (norm_tierc2_deref_arr0_expr_clight lv) (norm_tierc2_deref_arr0_expr_clight rhs)
  | KSSet t rhs => KSSet t (norm_tierc2_deref_arr0_expr_clight rhs)
  | KSCall ret fn args => KSCall ret (norm_tierc2_deref_arr0_expr_clight fn) (map norm_tierc2_deref_arr0_expr_clight args)
  | KSVolatileLoad r a t => KSVolatileLoad r (norm_tierc2_deref_arr0_expr_clight a) t
  | KSVolatileStore a r t => KSVolatileStore (norm_tierc2_deref_arr0_expr_clight a) (norm_tierc2_deref_arr0_expr_clight r) t
  | KSSeq a b => KSSeq (norm_tierc2_deref_arr0_stmt_clight a) (norm_tierc2_deref_arr0_stmt_clight b)
  | KSIf c t f => KSIf (norm_tierc2_deref_arr0_expr_clight c) (norm_tierc2_deref_arr0_stmt_clight t) (norm_tierc2_deref_arr0_stmt_clight f)
  | KSLoop b i => KSLoop (norm_tierc2_deref_arr0_stmt_clight b) (norm_tierc2_deref_arr0_stmt_clight i)
  | KSSwitch c cs =>
      KSSwitch (norm_tierc2_deref_arr0_expr_clight c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc2_deref_arr0_stmt_clight b) :: go tl end) cs)
  | KSReturn oe => KSReturn (option_map norm_tierc2_deref_arr0_expr_clight oe)
  | KSLabel l b => KSLabel l (norm_tierc2_deref_arr0_stmt_clight b)
  | other => other
  end.

Lemma sem_add_array_zero_ptr : forall ce el n sz sg v m v',
  Cop.sem_add ce v (Ctypes.Tarray el n Ctypes.noattr) (Vint Int.zero) (Ctypes.Tint sz sg Ctypes.noattr) m = Some v' ->
  v' = v.
Proof.
  intros ce el n sz sg v m v' H.
  unfold Cop.sem_add, Cop.classify_add, Ctypes.typeconv, Cop.sem_add_ptr_int in H.
  destruct sz, sg; simpl in H; change Archi.ptr64 with true in H; simpl in H;
    destruct v; simpl in H; try discriminate; inv H;
    unfold Ptrofs.of_ints, Ptrofs.of_intu in *;
    rewrite ?Int.signed_zero, ?Int.unsigned_zero;
    try (change (Ptrofs.repr 0) with Ptrofs.zero; rewrite Ptrofs.mul_zero, Ptrofs.add_zero; reflexivity);
    try (change (Int64.repr 0) with Int64.zero; rewrite Int64.mul_zero, Int64.add_zero; reflexivity).
Qed.

Lemma sem_add_array_zero_ptr_rev : forall ce el n sz sg b ofs m,
  Cop.sem_add ce (Vptr b ofs) (Ctypes.Tarray el n Ctypes.noattr) (Vint Int.zero) (Ctypes.Tint sz sg Ctypes.noattr) m = Some (Vptr b ofs).
Proof.
  intros ce el n sz sg b ofs m.
  unfold Cop.sem_add, Cop.classify_add, Ctypes.typeconv, Cop.sem_add_ptr_int.
  destruct sz, sg; simpl; change Archi.ptr64 with true; simpl;
    unfold Ptrofs.of_ints, Ptrofs.of_intu;
    rewrite ?Int.signed_zero, ?Int.unsigned_zero;
    change (Ptrofs.repr 0) with Ptrofs.zero; rewrite Ptrofs.mul_zero, Ptrofs.add_zero; reflexivity.
Qed.

Lemma sem_add_array_zero_long_ptr : forall ce el n sg v m v',
  Cop.sem_add ce v (Ctypes.Tarray el n Ctypes.noattr) (Vlong Int64.zero) (Ctypes.Tlong sg Ctypes.noattr) m = Some v' ->
  v' = v.
Proof.
  intros ce el n sg v m v' H.
  unfold Cop.sem_add, Cop.classify_add, Ctypes.typeconv, Cop.sem_add_ptr_long in H.
  destruct sg; simpl in H; change Archi.ptr64 with true in H; simpl in H;
    destruct v; simpl in H; try discriminate; inv H;
    change (Ptrofs.of_int64 Int64.zero) with Ptrofs.zero;
    try (rewrite Ptrofs.mul_zero, Ptrofs.add_zero; reflexivity);
    try (rewrite Ptrofs.mul_commut, Ptrofs.mul_zero, Ptrofs.add_zero; reflexivity);
    try (rewrite Int64.mul_zero, Int64.add_zero; reflexivity);
    try (rewrite Int64.mul_commut, Int64.mul_zero, Int64.add_zero; reflexivity).
Qed.

Lemma sem_add_array_zero_long_ptr_rev : forall ce el n sg b ofs m,
  Cop.sem_add ce (Vptr b ofs) (Ctypes.Tarray el n Ctypes.noattr) (Vlong Int64.zero) (Ctypes.Tlong sg Ctypes.noattr) m = Some (Vptr b ofs).
Proof.
  intros ce el n sg b ofs m.
  unfold Cop.sem_add, Cop.classify_add, Ctypes.typeconv, Cop.sem_add_ptr_long.
  destruct sg; simpl; change Archi.ptr64 with true; simpl;
    change (Ptrofs.of_int64 Int64.zero) with Ptrofs.zero;
    try (rewrite Ptrofs.mul_zero, Ptrofs.add_zero; reflexivity);
    rewrite Ptrofs.mul_commut, Ptrofs.mul_zero, Ptrofs.add_zero; reflexivity.
Qed.

Lemma norm_tierc2_deref_arr0_expr_cil_typeof : forall e,
  cil_typeof (norm_tierc2_deref_arr0_expr_cil e) = cil_typeof e.
Proof.
  induction e; simpl; try reflexivity.
  repeat (match goal with |- context [match ?x with _ => _ end] => destruct x; simpl; try reflexivity end).
Qed.

Lemma norm_tierc2_deref_arr0_lval_to_expr : forall lv,
  cil_lval_to_expr (norm_tierc2_deref_arr0_lval_cil lv) = norm_tierc2_deref_arr0_expr_cil (cil_lval_to_expr lv).
Proof.
  induction lv; simpl; try reflexivity; [|rewrite IHlv; reflexivity | rewrite IHlv; reflexivity].
  repeat (match goal with |- context [match ?x with _ => _ end] => destruct x; simpl; try reflexivity end).
Qed.

Lemma norm_tierc2_deref_arr0_expr_cil_sound : forall ge eenv le m,
  (forall e v,
    Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v ->
    Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_tierc2_deref_arr0_expr_cil e)) v) /\
  (forall e loc ofs bf,
    Clight.eval_lvalue ge eenv le m (cil_to_clight_expr e) loc ofs bf ->
    Clight.eval_lvalue ge eenv le m (cil_to_clight_expr (norm_tierc2_deref_arr0_expr_cil e)) loc ofs bf).
Proof.
  intros ge eenv le m.
  assert (Hboth : forall e,
    (forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v ->
       Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_tierc2_deref_arr0_expr_cil e)) v) /\
    (forall loc ofs bf, Clight.eval_lvalue ge eenv le m (cil_to_clight_expr e) loc ofs bf ->
       Clight.eval_lvalue ge eenv le m (cil_to_clight_expr (norm_tierc2_deref_arr0_expr_cil e)) loc ofs bf)).
  { induction e; split; intros; try exact H.
    - simpl in H |- *; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ =>
        inv Hlv; lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (cil_to_clight_expr e) _ |- _ =>
          destruct IHe as [IHev _]; apply IHev in Hev;
          destruct (norm_tierc2_deref_arr0_expr_cil e) as [| | | | | | | | |op arr rhs [| | | |el [|]| | | |]| | | | | | |] eqn:Ea;
            try (eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; exact Hev | exact Hd]);
          destruct op; try (eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; exact Hev | exact Hd]);
          destruct rhs as [z tz|z [| |sgl [|]| | | | | |]| | | | | | | | | | | | | | |]; try (eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; exact Hev | exact Hd]);
          [ destruct (cil_typeof arr) as [| | | | |el0 n [|]| | |] eqn:Earr; try (eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; exact Hev | exact Hd]);
            destruct (is_zero_int_btype z tz && btype_eqb el el0 && btype_eqb el ty && negb (btype_volatile ty)) eqn:Eg;
              [|eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; exact Hev | exact Hd]];
            repeat rewrite andb_true_iff in Eg; destruct Eg as [[[Hz _] _] _];
            destruct tz as [|sz sg [|]| | | | | | |]; simpl in Hz; try discriminate; apply Z.eqb_eq in Hz; subst z;
            simpl in Hev; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
            lazymatch goal with Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr arr) _, Hz0 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
              inv Hz0; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
              rewrite cil_to_clight_expr_typeof, Earr in Hs; simpl in Hs;
              unfold Cop.sem_binary_operation in Hs; change (Int.repr 0) with Int.zero in Hs; apply sem_add_array_zero_ptr in Hs; subst;
              eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; exact Ha | exact Hd] end
          | destruct (cil_typeof arr) as [| | | | |el0 n [|]| | |] eqn:Earr; try (eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; exact Hev | exact Hd]);
            destruct (Z.eqb z 0 && btype_eqb el el0 && btype_eqb el ty && negb (btype_volatile ty)) eqn:Eg;
              [|eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; exact Hev | exact Hd]];
            repeat rewrite andb_true_iff in Eg; destruct Eg as [[[Hz _] _] _]; apply Z.eqb_eq in Hz; subst z;
            simpl in Hev; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
            lazymatch goal with Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr arr) _, Hz0 : Clight.eval_expr _ _ _ _ (Clight.Econst_long _ _) _, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
              inv Hz0; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
              rewrite cil_to_clight_expr_typeof, Earr in Hs; simpl in Hs;
              unfold Cop.sem_binary_operation in Hs; change (Int64.repr 0) with Int64.zero in Hs; apply sem_add_array_zero_long_ptr in Hs; subst;
              eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; exact Ha | exact Hd] end ] end end.
    - simpl in H |- *; inv H; lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (cil_to_clight_expr e) _ |- _ =>
        destruct IHe as [IHev _]; apply IHev in Hev;
        destruct (norm_tierc2_deref_arr0_expr_cil e) as [| | | | | | | | |op arr rhs [| | | |el [|]| | | |]| | | | | | |] eqn:Ea;
          try (eapply Clight.eval_Ederef; exact Hev);
        destruct op; try (eapply Clight.eval_Ederef; exact Hev);
        destruct rhs as [z tz|z [| |sgl [|]| | | | | |]| | | | | | | | | | | | | | |]; try (eapply Clight.eval_Ederef; exact Hev);
        [ destruct (cil_typeof arr) as [| | | | |el0 n [|]| | |] eqn:Earr; try (eapply Clight.eval_Ederef; exact Hev);
          destruct (is_zero_int_btype z tz && btype_eqb el el0 && btype_eqb el ty && negb (btype_volatile ty)) eqn:Eg;
            [|eapply Clight.eval_Ederef; exact Hev];
          repeat rewrite andb_true_iff in Eg; destruct Eg as [[[Hz _] _] _];
          destruct tz as [|sz sg [|]| | | | | | |]; simpl in Hz; try discriminate; apply Z.eqb_eq in Hz; subst z;
          simpl in Hev; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
          lazymatch goal with Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr arr) _, Hz0 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
            inv Hz0; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
            rewrite cil_to_clight_expr_typeof, Earr in Hs; simpl in Hs;
            unfold Cop.sem_binary_operation in Hs; change (Int.repr 0) with Int.zero in Hs; apply sem_add_array_zero_ptr in Hs; subst;
            eapply Clight.eval_Ederef; exact Ha end
        | destruct (cil_typeof arr) as [| | | | |el0 n [|]| | |] eqn:Earr; try (eapply Clight.eval_Ederef; exact Hev);
          destruct (Z.eqb z 0 && btype_eqb el el0 && btype_eqb el ty && negb (btype_volatile ty)) eqn:Eg;
            [|eapply Clight.eval_Ederef; exact Hev];
          repeat rewrite andb_true_iff in Eg; destruct Eg as [[[Hz _] _] _]; apply Z.eqb_eq in Hz; subst z;
          simpl in Hev; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
          lazymatch goal with Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr arr) _, Hz0 : Clight.eval_expr _ _ _ _ (Clight.Econst_long _ _) _, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
            inv Hz0; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
            rewrite cil_to_clight_expr_typeof, Earr in Hs; simpl in Hs;
            unfold Cop.sem_binary_operation in Hs; change (Int64.repr 0) with Int64.zero in Hs; apply sem_add_array_zero_long_ptr in Hs; subst;
            eapply Clight.eval_Ederef; exact Ha end ] end.
    - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      destruct IHe as [_ IHlv]; eapply Clight.eval_Eaddrof; apply IHlv; eassumption.
    - simpl in H |- *; inv H.
    - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      destruct IHe as [IHev _]; eapply Clight.eval_Eunop; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_cil_typeof in *; eassumption].
    - simpl in H |- *; inv H.
    - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      destruct IHe1 as [IHev1 _]; destruct IHe2 as [IHev2 _];
        eapply Clight.eval_Ebinop; [apply IHev1; eassumption | apply IHev2; eassumption | rewrite !cil_to_clight_expr_typeof, !norm_tierc2_deref_arr0_expr_cil_typeof in *; eassumption].
    - simpl in H |- *; inv H.
    - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      destruct IHe as [IHev _]; eapply Clight.eval_Ecast; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_cil_typeof in *; eassumption].
    - simpl in H |- *; inv H.
    - simpl in H |- *; inv H; destruct IHe as [IHev _].
      eapply Clight.eval_Elvalue; [|eassumption]; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Efield _ _ _) _ _ _ |- _ => inv Hlv end;
        [eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_cil_typeof in *; eassumption | eassumption | eassumption]
        |eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_cil_typeof in *; eassumption | eassumption | eassumption]].
    - simpl in H |- *; inv H; destruct IHe as [IHev _];
        [eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_cil_typeof in *; eassumption | eassumption | eassumption]
        |eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_cil_typeof in *; eassumption | eassumption | eassumption]]. }
  split; intros e; apply Hboth.
Qed.

Lemma norm_tierc2_deref_arr0_exprlist_cil_sound : forall ge eenv le m es tys vs,
  Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr es) tys vs ->
  Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr (map norm_tierc2_deref_arr0_expr_cil es)) tys vs.
Proof.
  intros ge eenv le m es; induction es as [|eh et IH]; intros tys vs H; simpl in *; inv H; [constructor|];
    econstructor;
    [apply (proj1 (norm_tierc2_deref_arr0_expr_cil_sound ge eenv le m)); eassumption
    |rewrite !cil_to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_cil_typeof in *; eassumption
    |apply IH; eassumption].
Qed.

Lemma norm_tierc2_deref_arr0_stmt_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc2_deref_arr0_stmt_cil s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc2_deref_arr0_stmt_cil] in *; try exact Hx.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sassign;
      [rewrite norm_tierc2_deref_arr0_lval_to_expr; apply (proj2 (norm_tierc2_deref_arr0_expr_cil_sound ge e _ _)); eassumption
      |apply (proj1 (norm_tierc2_deref_arr0_expr_cil_sound ge e _ _)); eassumption
      |rewrite norm_tierc2_deref_arr0_lval_to_expr, !cil_to_clight_expr_typeof, !norm_tierc2_deref_arr0_expr_cil_typeof in *; eassumption
      |rewrite norm_tierc2_deref_arr0_lval_to_expr, !cil_to_clight_expr_typeof, !norm_tierc2_deref_arr0_expr_cil_typeof in *; eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sset; apply (proj1 (norm_tierc2_deref_arr0_expr_cil_sound ge e _ _)); eassumption.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Scall;
      [rewrite !cil_to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_cil_typeof in *; eassumption
      |apply (proj1 (norm_tierc2_deref_arr0_expr_cil_sound ge e _ _)); eassumption
      |apply norm_tierc2_deref_arr0_exprlist_cil_sound; eassumption
      |eassumption | eassumption | eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [apply (norm_tierc2_deref_arr0_exprlist_cil_sound ge e _ _ [_]); eassumption | eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [apply (norm_tierc2_deref_arr0_exprlist_cil_sound ge e _ _ [_; _]); eassumption | eassumption].
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sifthenelse;
      [apply (proj1 (norm_tierc2_deref_arr0_expr_cil_sound ge e _ _)); eassumption
      |rewrite !cil_to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_cil_typeof in *; eassumption
      |destruct b; [apply IHs1 | apply IHs2]; eassumption].
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor;
      [apply (proj1 (norm_tierc2_deref_arr0_expr_cil_sound ge e _ _)); eassumption
      |rewrite !cil_to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_cil_typeof in *; eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - lazymatch goal with |- ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt (CSReturn (option_map _ ?oe))) _ _ _ _ => destruct oe as [r|] end;
      simpl in Hx |- *; inv Hx; [|constructor].
    rewrite cil_to_clight_expr_typeof, <- (norm_tierc2_deref_arr0_expr_cil_typeof r), <- cil_to_clight_expr_typeof;
      eapply ClightBigstep.exec_Sreturn_some; apply (proj1 (norm_tierc2_deref_arr0_expr_cil_sound ge e _ _)); eassumption.
  - inv Hx.
Qed.

Lemma norm_tierc2_deref_arr0_expr_clight_typeof : forall e,
  clight_typeof (norm_tierc2_deref_arr0_expr_clight e) = clight_typeof e.
Proof.
  induction e; simpl; try reflexivity.
  repeat (match goal with |- context [match ?x with _ => _ end] => destruct x; simpl; try reflexivity end).
Qed.

Lemma norm_tierc2_deref_arr0_expr_clight_sound : forall ge eenv le m,
  (forall e v,
    Clight.eval_expr ge eenv le m (to_clight_expr (norm_tierc2_deref_arr0_expr_clight e)) v ->
    Clight.eval_expr ge eenv le m (to_clight_expr e) v) /\
  (forall e loc ofs bf,
    Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_tierc2_deref_arr0_expr_clight e)) loc ofs bf ->
    Clight.eval_lvalue ge eenv le m (to_clight_expr e) loc ofs bf).
Proof.
  intros ge eenv le m.
  assert (Hboth : forall e,
    (forall v, Clight.eval_expr ge eenv le m (to_clight_expr (norm_tierc2_deref_arr0_expr_clight e)) v ->
       Clight.eval_expr ge eenv le m (to_clight_expr e) v) /\
    (forall loc ofs bf, Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_tierc2_deref_arr0_expr_clight e)) loc ofs bf ->
       Clight.eval_lvalue ge eenv le m (to_clight_expr e) loc ofs bf)).
  { induction e; split; intros; try exact H.
    - cbn [norm_tierc2_deref_arr0_expr_clight] in H; destruct IHe as [IHev _].
      remember (norm_tierc2_deref_arr0_expr_clight e) as a' eqn:Ea; clear Ea.
      destruct a';
        try (simpl in H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ => inv Hlv; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; simpl; eassumption | exact Hd] end).
      destruct op; try (simpl in H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ => inv Hlv; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; simpl; eassumption | exact Hd] end).
      destruct a'2 as [z tz|z [| |sgl [|]| | | | | |]| | | | | | | | | | | |]; try (simpl in H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ => inv Hlv; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; simpl; eassumption | exact Hd] end);
      [ destruct ty0 as [| | | |el [|]| | | |]; try (simpl in H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ => inv Hlv; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; simpl; eassumption | exact Hd] end);
        cbv iota in H; destruct (clight_typeof a'1) as [| | | | |el0 n [|]| | |] eqn:Earr; try (simpl in H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ => inv Hlv; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; simpl; eassumption | exact Hd] end);
        cbv iota in H; destruct (is_zero_int_btype z tz && btype_eqb el el0 && btype_eqb el ty && negb (btype_volatile ty)) eqn:Eg;
          [|simpl in H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ => inv Hlv; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; simpl; eassumption | exact Hd] end];
        repeat rewrite andb_true_iff in Eg; destruct Eg as [[[Hz _] _] _];
        destruct tz as [|sz sg [|]| | | | | | |]; simpl in Hz; try discriminate; apply Z.eqb_eq in Hz; subst z;
        simpl in H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ =>
          inv Hlv; eapply Clight.eval_Elvalue; [|exact Hd];
          eapply Clight.eval_Ederef; apply IHev; simpl;
          eapply Clight.eval_Ebinop; [eassumption | constructor | rewrite to_clight_expr_typeof, Earr; change (Int.repr 0) with Int.zero; apply sem_add_array_zero_ptr_rev] end
      | destruct ty0 as [| | | |el [|]| | | |]; try (simpl in H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ => inv Hlv; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; simpl; eassumption | exact Hd] end);
        cbv iota in H; destruct (clight_typeof a'1) as [| | | | |el0 n [|]| | |] eqn:Earr; try (simpl in H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ => inv Hlv; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; simpl; eassumption | exact Hd] end);
        cbv iota in H; destruct (Z.eqb z 0 && btype_eqb el el0 && btype_eqb el ty && negb (btype_volatile ty)) eqn:Eg;
          [|simpl in H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ => inv Hlv; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; simpl; eassumption | exact Hd] end];
        repeat rewrite andb_true_iff in Eg; destruct Eg as [[[Hz _] _] _]; apply Z.eqb_eq in Hz; subst z;
        simpl in H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ =>
          inv Hlv; eapply Clight.eval_Elvalue; [|exact Hd];
          eapply Clight.eval_Ederef; apply IHev; simpl;
          eapply Clight.eval_Ebinop; [eassumption | constructor | rewrite to_clight_expr_typeof, Earr; change (Int64.repr 0) with Int64.zero; apply sem_add_array_zero_long_ptr_rev] end ].
    - cbn [norm_tierc2_deref_arr0_expr_clight] in H; destruct IHe as [IHev _].
      remember (norm_tierc2_deref_arr0_expr_clight e) as a' eqn:Ea; clear Ea.
      destruct a';
        try (simpl in H; inv H; eapply Clight.eval_Ederef; apply IHev; simpl; eassumption).
      destruct op; try (simpl in H; inv H; eapply Clight.eval_Ederef; apply IHev; simpl; eassumption).
      destruct a'2 as [z tz|z [| |sgl [|]| | | | | |]| | | | | | | | | | | |]; try (simpl in H; inv H; eapply Clight.eval_Ederef; apply IHev; simpl; eassumption);
      [ destruct ty0 as [| | | |el [|]| | | |]; try (simpl in H; inv H; eapply Clight.eval_Ederef; apply IHev; simpl; eassumption);
        cbv iota in H; destruct (clight_typeof a'1) as [| | | | |el0 n [|]| | |] eqn:Earr; try (simpl in H; inv H; eapply Clight.eval_Ederef; apply IHev; simpl; eassumption);
        cbv iota in H; destruct (is_zero_int_btype z tz && btype_eqb el el0 && btype_eqb el ty && negb (btype_volatile ty)) eqn:Eg;
          [|simpl in H; inv H; eapply Clight.eval_Ederef; apply IHev; simpl; eassumption];
        repeat rewrite andb_true_iff in Eg; destruct Eg as [[[Hz _] _] _];
        destruct tz as [|sz sg [|]| | | | | | |]; simpl in Hz; try discriminate; apply Z.eqb_eq in Hz; subst z;
        simpl in H; inv H; eapply Clight.eval_Ederef; apply IHev; simpl;
        eapply Clight.eval_Ebinop; [eassumption | constructor | rewrite to_clight_expr_typeof, Earr; change (Int.repr 0) with Int.zero; apply sem_add_array_zero_ptr_rev]
      | destruct ty0 as [| | | |el [|]| | | |]; try (simpl in H; inv H; eapply Clight.eval_Ederef; apply IHev; simpl; eassumption);
        cbv iota in H; destruct (clight_typeof a'1) as [| | | | |el0 n [|]| | |] eqn:Earr; try (simpl in H; inv H; eapply Clight.eval_Ederef; apply IHev; simpl; eassumption);
        cbv iota in H; destruct (Z.eqb z 0 && btype_eqb el el0 && btype_eqb el ty && negb (btype_volatile ty)) eqn:Eg;
          [|simpl in H; inv H; eapply Clight.eval_Ederef; apply IHev; simpl; eassumption];
        repeat rewrite andb_true_iff in Eg; destruct Eg as [[[Hz _] _] _]; apply Z.eqb_eq in Hz; subst z;
        simpl in H; inv H; eapply Clight.eval_Ederef; apply IHev; simpl;
        eapply Clight.eval_Ebinop; [eassumption | constructor | rewrite to_clight_expr_typeof, Earr; change (Int64.repr 0) with Int64.zero; apply sem_add_array_zero_long_ptr_rev] ].
    - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      destruct IHe as [_ IHlv]; eapply Clight.eval_Eaddrof; apply IHlv; eassumption.
    - simpl in H |- *; inv H.
    - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      destruct IHe as [IHev _]; eapply Clight.eval_Eunop; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_clight_typeof in *; eassumption].
    - simpl in H |- *; inv H.
    - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      destruct IHe1 as [IHev1 _]; destruct IHe2 as [IHev2 _];
        eapply Clight.eval_Ebinop; [apply IHev1; eassumption | apply IHev2; eassumption | rewrite !to_clight_expr_typeof, !norm_tierc2_deref_arr0_expr_clight_typeof in *; eassumption].
    - simpl in H |- *; inv H.
    - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      destruct IHe as [IHev _]; eapply Clight.eval_Ecast; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_clight_typeof in *; eassumption].
    - simpl in H |- *; inv H.
    - simpl in H |- *; inv H; destruct IHe as [IHev _].
      eapply Clight.eval_Elvalue; [|eassumption]; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Efield _ _ _) _ _ _ |- _ => inv Hlv end;
        [eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_clight_typeof in *; eassumption | eassumption | eassumption]
        |eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_clight_typeof in *; eassumption | eassumption | eassumption]].
    - simpl in H |- *; inv H; destruct IHe as [IHev _];
        [eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_clight_typeof in *; eassumption | eassumption | eassumption]
        |eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_clight_typeof in *; eassumption | eassumption | eassumption]]. }
  split; intros e; apply Hboth.
Qed.

Lemma norm_tierc2_deref_arr0_exprlist_clight_sound : forall ge eenv le m es tys vs,
  Clight.eval_exprlist ge eenv le m (map to_clight_expr (map norm_tierc2_deref_arr0_expr_clight es)) tys vs ->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr es) tys vs.
Proof.
  intros ge eenv le m es; induction es as [|eh et IH]; intros tys vs H; simpl in *; inv H; [constructor|];
    econstructor;
    [apply (proj1 (norm_tierc2_deref_arr0_expr_clight_sound ge eenv le m)); eassumption
    |rewrite !to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_clight_typeof in *; eassumption
    |apply IH; eassumption].
Qed.

Lemma norm_tierc2_deref_arr0_stmt_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc2_deref_arr0_stmt_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc2_deref_arr0_stmt_clight] in *; try exact Hx.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sassign;
      [apply (proj2 (norm_tierc2_deref_arr0_expr_clight_sound ge e _ _)); eassumption
      |apply (proj1 (norm_tierc2_deref_arr0_expr_clight_sound ge e _ _)); eassumption
      |rewrite !to_clight_expr_typeof, !norm_tierc2_deref_arr0_expr_clight_typeof in *; eassumption
      |rewrite !to_clight_expr_typeof, !norm_tierc2_deref_arr0_expr_clight_typeof in *; eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sset; apply (proj1 (norm_tierc2_deref_arr0_expr_clight_sound ge e _ _)); eassumption.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Scall;
      [rewrite !to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_clight_typeof in *; eassumption
      |apply (proj1 (norm_tierc2_deref_arr0_expr_clight_sound ge e _ _)); eassumption
      |apply norm_tierc2_deref_arr0_exprlist_clight_sound; eassumption
      |eassumption | eassumption | eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [apply (norm_tierc2_deref_arr0_exprlist_clight_sound ge e _ _ [_]); eassumption | eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [apply (norm_tierc2_deref_arr0_exprlist_clight_sound ge e _ _ [_; _]); eassumption | eassumption].
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sifthenelse;
      [apply (proj1 (norm_tierc2_deref_arr0_expr_clight_sound ge e _ _)); eassumption
      |rewrite !to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_clight_typeof in *; eassumption
      |destruct b; [apply IHs1 | apply IHs2]; eassumption].
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor;
      [apply (proj1 (norm_tierc2_deref_arr0_expr_clight_sound ge e _ _)); eassumption
      |rewrite !to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_clight_typeof in *; eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - lazymatch goal with |- ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (KSReturn ?oe)) _ _ _ _ => destruct oe as [r|] end;
      simpl in Hx |- *; inv Hx; [|constructor].
    rewrite to_clight_expr_typeof, norm_tierc2_deref_arr0_expr_clight_typeof, <- to_clight_expr_typeof;
      eapply ClightBigstep.exec_Sreturn_some; apply (proj1 (norm_tierc2_deref_arr0_expr_clight_sound ge e _ _)); eassumption.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 4. CIL ternary-to-assign lifting (papabench/pid.c + freertos/tasks.c)     *)
(* ========================================================================= *)

Fixpoint push_temp_assign_cil (tid : Z) (ty1 : btype) (lv : cil_lval) (s : cil_stmt) : option cil_stmt :=
  match s with
  | CSSetTemp tid' e =>
      if Pos.eqb (pos_of_z tid') (pos_of_z tid) && btype_eqb (cil_typeof e) ty1 &&
         negb (cil_expr_reads_id (pos_of_z tid) e)
      then Some (CSAssign lv e) else None
  | CSVolatileLoad r a t =>
      if Pos.eqb (pos_of_z r) (pos_of_z tid) && btype_eqb t ty1 &&
         negb (cil_expr_reads_id (pos_of_z tid) a)
      then Some (CSSeq (CSVolatileLoad r a t) (CSAssign lv (CETemp tid ty1))) else None
  | CSSeq (CSVolatileLoad r a t) b =>
      if negb (Pos.eqb (pos_of_z r) (pos_of_z tid)) && negb (cil_expr_reads_id (pos_of_z tid) a) then
        match push_temp_assign_cil tid ty1 lv b with
        | Some b' => Some (CSSeq (CSVolatileLoad r a t) b')
        | None => None
        end
      else None
  | CSSeq (CSSetTemp r e) b =>
      if negb (Pos.eqb (pos_of_z r) (pos_of_z tid)) && negb (cil_expr_reads_id (pos_of_z tid) e) then
        match push_temp_assign_cil tid ty1 lv b with
        | Some b' => Some (CSSeq (CSSetTemp r e) b')
        | None => None
        end
      else None
  | CSIf c t f =>
      if negb (cil_expr_reads_id (pos_of_z tid) c) then
        match push_temp_assign_cil tid ty1 lv t, push_temp_assign_cil tid ty1 lv f with
        | Some t', Some f' => Some (CSIf c t' f')
        | _, _ => None
        end
      else None
  | _ => None
  end.

Fixpoint norm_tierc2_ternary_assign_aux (after : ident -> bool) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq (CSIf c t f) (CSAssign (CLVar vid ty) (CETemp tid ty1)) =>
      let la_if := fun id => Pos.eqb id (pos_of_z tid) || after id in
      let t' := norm_tierc2_ternary_assign_aux la_if t in
      let f' := norm_tierc2_ternary_assign_aux la_if f in
      if Z.gtb tid 0 && negb (after (pos_of_z tid)) && negb (btype_volatile ty) then
        match push_temp_assign_cil tid ty1 (CLVar vid ty) (CSIf c t' f') with
        | Some pushed => pushed
        | None => CSSeq (CSIf c t' f') (CSAssign (CLVar vid ty) (CETemp tid ty1))
        end
      else CSSeq (CSIf c t' f') (CSAssign (CLVar vid ty) (CETemp tid ty1))
  | CSSeq (CSIf c t f) (CSSeq (CSAssign (CLVar vid ty) (CETemp tid ty1)) rest) =>
      let rest' := norm_tierc2_ternary_assign_aux after rest in
      let la_if := fun id => Pos.eqb id (pos_of_z tid) || cil_stmt_reads_id id rest || after id in
      let t' := norm_tierc2_ternary_assign_aux la_if t in
      let f' := norm_tierc2_ternary_assign_aux la_if f in
      if Z.gtb tid 0 && negb (cil_stmt_reads_id (pos_of_z tid) rest) && negb (cil_stmt_reads_id (pos_of_z tid) rest') &&
         negb (after (pos_of_z tid)) && negb (btype_volatile ty) then
        match push_temp_assign_cil tid ty1 (CLVar vid ty) (CSIf c t' f') with
        | Some pushed => CSSeq pushed rest'
        | None => CSSeq (CSIf c t' f') (CSSeq (CSAssign (CLVar vid ty) (CETemp tid ty1)) rest')
        end
      else CSSeq (CSIf c t' f') (CSSeq (CSAssign (CLVar vid ty) (CETemp tid ty1)) rest')
  | CSSeq a b =>
      let b' := norm_tierc2_ternary_assign_aux after b in
      let la := fun id => cil_stmt_reads_id id b || after id in
      CSSeq (norm_tierc2_ternary_assign_aux la a) b'
  | CSIf c t f => CSIf c (norm_tierc2_ternary_assign_aux after t) (norm_tierc2_ternary_assign_aux after f)
  | CSLoop b i =>
      let la := fun id => cil_stmt_reads_id id b || cil_stmt_reads_id id i || after id in
      CSLoop (norm_tierc2_ternary_assign_aux la b) (norm_tierc2_ternary_assign_aux la i)
  | CSSwitch c cs =>
      let la := fun id => cil_cases_reads_id id cs || after id in
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc2_ternary_assign_aux la b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc2_ternary_assign_aux after b)
  | other => other
  end.

Definition norm_tierc2_ternary_assign_cil (s : cil_stmt) : cil_stmt :=
  norm_tierc2_ternary_assign_aux (fun _ => false) s.

Lemma push_temp_assign_cil_always_normal : forall tid ty1 vid ty s pushed fe ge e le m tr le' m' out,
  push_temp_assign_cil tid ty1 (CLVar vid ty) s = Some pushed ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  out = ClightBigstep.Out_normal.
Proof.
  intros tid ty1 vid ty s; induction s; intros pushed fe ge eenv le m tr le' m' out Hp Hx; simpl in Hp; try discriminate.
  - inv Hx; reflexivity.
  - inv Hx; reflexivity.
  - destruct s1 as [| |t rhs| |ret addr ty0| | | | | | | | | | | |]; try discriminate;
      [destruct (negb (Pos.eqb (pos_of_z t) (pos_of_z tid)) && negb (cil_expr_reads_id (pos_of_z tid) rhs)); [|discriminate];
       destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s2) as [b'|] eqn:Ep; [|discriminate]; inv Hp;
       simpl in Hx; inv Hx;
         [eapply IHs2; [reflexivity | eassumption]
         |lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end]
      |destruct (negb (Pos.eqb (pos_of_z ret) (pos_of_z tid)) && negb (cil_expr_reads_id (pos_of_z tid) addr)); [|discriminate];
       destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s2) as [b'|] eqn:Ep; [|discriminate]; inv Hp;
       simpl in Hx; inv Hx;
         [eapply IHs2; [reflexivity | eassumption]
         |lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sbuiltin _ _ _ _) _ _ _ _ |- _ => inv H; contradiction end]].
  - destruct (negb (cil_expr_reads_id (pos_of_z tid) cond)); [|discriminate];
      destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s1) as [t'|] eqn:E1; [|discriminate];
      destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s2) as [f'|] eqn:E2; [|discriminate]; inv Hp;
      simpl in Hx; inv Hx; destruct b; [eapply IHs1; [reflexivity | eassumption] | eapply IHs2; [reflexivity | eassumption]].
Qed.

Lemma push_temp_assign_cil_sound : forall tid ty1 vid ty s pushed fe ge eenv le1 le2 m tr le1' m' out P,
  push_temp_assign_cil tid ty1 (CLVar vid ty) s = Some pushed ->
  ~ P (pos_of_z tid) ->
  (forall id, cil_stmt_reads_id id s = true -> id <> pos_of_z tid -> P id) ->
  te_agree_on P le1 le2 ->
  ClightBigstep.exec_stmt fe ge eenv le1 m (cil_to_clight_stmt (CSSeq s (CSAssign (CLVar vid ty) (CETemp tid ty1)))) tr le1' m' out ->
  exists le2',
    ClightBigstep.exec_stmt fe ge eenv le2 m (cil_to_clight_stmt pushed) tr le2' m' out /\
    te_agree_on P le1' le2'.
Proof.
  intros tid ty1 vid ty s; induction s; intros pushed fe ge eenv le1 le2 m tr le1' m' out P Hp HnotP Hrd Hag Hx;
    simpl in Hp; try discriminate.
  - destruct (Pos.eqb (pos_of_z tid0) (pos_of_z tid) && btype_eqb (cil_typeof rhs) ty1 && negb (cil_expr_reads_id (pos_of_z tid) rhs)) eqn:Eg; [|discriminate].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[Ht Hty] Hnr]; apply Pos.eqb_eq in Ht; apply btype_eqb_eq in Hty; apply negb_true_iff in Hnr; inv Hp.
    simpl in Hx; inv Hx; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sset _ _) _ _ _ _,
                        Hass : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Hset; inv Hass end.
    lazymatch goal with Hev : Clight.eval_expr _ _ le1 ?m0 (cil_to_clight_expr rhs) ?v0,
                        Hlv : Clight.eval_lvalue _ _ _ ?m0 (Clight.Evar _ _) ?loc ?ofs ?bf,
                        Hrv : Clight.eval_expr _ _ _ ?m0 (Clight.Etempvar _ _) ?v2,
                        Hca : Cop.sem_cast ?v2 _ _ ?m0 = Some ?v',
                        Has : Clight.assign_loc _ _ ?m0 ?loc ?ofs ?bf ?v' m' |- _ =>
      inv Hrv; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite Ht, Maps.PTree.gss in *; lazymatch goal with Hq : Some v0 = Some v2 |- _ => inv Hq end;
      inv Hlv; exists le2; split;
      [rewrite E0_left; eapply ClightBigstep.exec_Sassign;
       [apply Clight.eval_Evar_local; eassumption
       |eapply (proj1 (cil_eval_expr_te_agree ge eenv m0 le1 le2)); [exact Hev | reflexivity | intros id Hid; apply Hag, Hrd; [exact Hid | intro Heq; subst; congruence]]
       |rewrite cil_to_clight_expr_typeof; exact Hca
       |exact Has]
      |intros id Hid; rewrite Maps.PTree.gso; [apply Hag; exact Hid | intro Heq; subst; exact (HnotP Hid)]
      |rewrite E0_left; eapply ClightBigstep.exec_Sassign;
       [apply Clight.eval_Evar_global; eassumption
       |eapply (proj1 (cil_eval_expr_te_agree ge eenv m0 le1 le2)); [exact Hev | reflexivity | intros id Hid; apply Hag, Hrd; [exact Hid | intro Heq; subst; congruence]]
       |rewrite cil_to_clight_expr_typeof; exact Hca
       |exact Has]
      |intros id Hid; rewrite Maps.PTree.gso; [apply Hag; exact Hid | intro Heq; subst; exact (HnotP Hid)]] end.
  - destruct (Pos.eqb (pos_of_z ret) (pos_of_z tid) && btype_eqb ty0 ty1 && negb (cil_expr_reads_id (pos_of_z tid) addr)) eqn:Eg; [|discriminate].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[Ht Hty] Hnr]; apply Pos.eqb_eq in Ht; apply btype_eqb_eq in Hty; apply negb_true_iff in Hnr; inv Hp.
    simpl in Hx; inv Hx; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sbuiltin _ _ _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with Hvl : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sbuiltin _ _ _ _) _ _ _ _,
                        Hass : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Hvl; inv Hass end.
    lazymatch goal with Hel : Clight.eval_exprlist _ _ le1 ?m0 _ _ _,
                        Hec : Events.external_call _ _ _ ?m0 ?trv ?vres ?m1,
                        Hlv : Clight.eval_lvalue _ _ _ ?m1 (Clight.Evar _ _) ?loc ?ofs ?bf,
                        Hrv : Clight.eval_expr _ _ _ ?m1 (Clight.Etempvar _ _) ?v2,
                        Hca : Cop.sem_cast ?v2 _ _ ?m1 = Some ?v',
                        Has : Clight.assign_loc _ _ ?m1 ?loc ?ofs ?bf ?v' m' |- _ =>
      inv Hrv; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Etempvar _ _) _ _ _ |- _ => inv Hl end];
      simpl in *; rewrite Ht, Maps.PTree.gss in *; lazymatch goal with Hq : Some vres = Some v2 |- _ => inv Hq end;
      inv Hlv;
      exists (Clight.set_opttemp (Some (pos_of_z tid)) v2 le2); split;
      [ cbn [cil_to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1;
        [ eapply ClightBigstep.exec_Sbuiltin; [|exact Hec];
          inv Hel; lazymatch goal with Hel0 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel0 end;
          eapply Clight.eval_Econs; [eapply (proj1 (cil_eval_expr_te_agree ge eenv m0 le1 le2));
            [eassumption | reflexivity | intros id Hid; apply Hag, Hrd; [exact Hid | intro Heq; subst; congruence]] | eassumption | apply Clight.eval_Enil]
        | eapply ClightBigstep.exec_Sassign;
          [ eapply Clight.eval_Evar_local; eassumption
          | apply Clight.eval_Etempvar; simpl; rewrite Maps.PTree.gss; reflexivity
          | exact Hca | exact Has ] ]
      | intros id Hid; simpl; rewrite !Maps.PTree.gso; [apply Hag; exact Hid | intro Heq; subst; exact (HnotP Hid) | intro Heq; subst; exact (HnotP Hid)]
      | cbn [cil_to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1;
        [ eapply ClightBigstep.exec_Sbuiltin; [|exact Hec];
          inv Hel; lazymatch goal with Hel0 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel0 end;
          eapply Clight.eval_Econs; [eapply (proj1 (cil_eval_expr_te_agree ge eenv m0 le1 le2));
            [eassumption | reflexivity | intros id Hid; apply Hag, Hrd; [exact Hid | intro Heq; subst; congruence]] | eassumption | apply Clight.eval_Enil]
        | eapply ClightBigstep.exec_Sassign;
          [ eapply Clight.eval_Evar_global; eassumption
          | apply Clight.eval_Etempvar; simpl; rewrite Maps.PTree.gss; reflexivity
          | exact Hca | exact Has ] ]
      | intros id Hid; simpl; rewrite !Maps.PTree.gso; [apply Hag; exact Hid | intro Heq; subst; exact (HnotP Hid) | intro Heq; subst; exact (HnotP Hid)] ] end.
  - destruct s1 as [| |t rhs| |ret addr ty0| | | | | | | | | | | |]; try discriminate.
    + destruct (negb (Pos.eqb (pos_of_z t) (pos_of_z tid)) && negb (cil_expr_reads_id (pos_of_z tid) rhs)) eqn:Eg; [|discriminate].
      apply andb_true_iff in Eg as [Hne Hnr]; apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne; apply negb_true_iff in Hnr.
      destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s2) as [b'|] eqn:Eb; [|discriminate]; inv Hp.
      simpl in Hx; inv Hx;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence _ _) _ _ _ _ |- _ =>
            pose proof (push_temp_assign_cil_always_normal tid ty1 vid ty (CSSeq (CSSetTemp t rhs) s2) (CSSeq (CSSetTemp t rhs) b') fe ge eenv le1 m tr le1' m' out
              ltac:(simpl; rewrite (proj2 (Pos.eqb_neq _ _) Hne), Hnr, Eb; reflexivity) H); contradiction end].
      lazymatch goal with Hseq : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Ssequence _ _) _ _ _ _,
                          Hass : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) ?tass _ _ _ |- _ =>
        inv Hseq; [|lazymatch goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
        lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sset _ _) _ _ _ _,
                            Hs2  : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s2) ?ts2 _ _ _ |- _ =>
          inv Hset;
          lazymatch goal with Hev : Clight.eval_expr _ _ le1 ?m0 (cil_to_clight_expr rhs) ?v0 |- _ =>
            assert (Hseq2 : ClightBigstep.exec_stmt fe ge eenv (Maps.PTree.set (pos_of_z t) v0 le1) m0
                      (cil_to_clight_stmt (CSSeq s2 (CSAssign (CLVar vid ty) (CETemp tid ty1)))) (ts2 ** tass) le1' m' out)
              by (simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hs2 | exact Hass]);
            destruct (IHs2 b' fe ge eenv (Maps.PTree.set (pos_of_z t) v0 le1) (Maps.PTree.set (pos_of_z t) v0 le2) m0 (ts2 ** tass) le1' m' out P eq_refl HnotP
                        (fun id Hid Hneq => Hrd id (orb_r _ _ Hid) Hneq) (te_agree_on_set_same _ _ _ _ _ Hag) Hseq2) as [le2' [Hb' Hag']];
            exists le2'; split; [|exact Hag'];
            cbn [cil_to_clight_stmt]; rewrite !E0_left; rewrite <- (E0_left (ts2 ** tass)); eapply ClightBigstep.exec_Sseq_1;
              [eapply ClightBigstep.exec_Sset; eapply (proj1 (cil_eval_expr_te_agree ge eenv m0 le1 le2));
                [exact Hev | reflexivity | intros id Hid; apply Hag, Hrd; [simpl; rewrite Hid; reflexivity | intro Heq; subst; congruence]]
              |exact Hb'] end end end.
    + destruct (negb (Pos.eqb (pos_of_z ret) (pos_of_z tid)) && negb (cil_expr_reads_id (pos_of_z tid) addr)) eqn:Eg; [|discriminate].
      apply andb_true_iff in Eg as [Hne Hnr]; apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne; apply negb_true_iff in Hnr.
      destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s2) as [b'|] eqn:Eb; [|discriminate]; inv Hp.
      simpl in Hx; inv Hx;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence _ _) _ _ _ _ |- _ =>
            pose proof (push_temp_assign_cil_always_normal tid ty1 vid ty (CSSeq (CSVolatileLoad ret addr ty0) s2) (CSSeq (CSVolatileLoad ret addr ty0) b') fe ge eenv le1 m tr le1' m' out
              ltac:(simpl; rewrite (proj2 (Pos.eqb_neq _ _) Hne), Hnr, Eb; reflexivity) H); contradiction end].
      lazymatch goal with Hseq : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Ssequence _ _) _ _ _ _,
                          Hass : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) ?tass _ _ _ |- _ =>
        inv Hseq; [|lazymatch goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sbuiltin _ _ _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
        lazymatch goal with Hvl : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sbuiltin _ _ _ _) _ _ _ _,
                            Hs2 : ClightBigstep.exec_stmt _ _ _ _ ?m1 (cil_to_clight_stmt s2) ?ts2 _ _ _ |- _ =>
          inv Hvl;
          lazymatch goal with Hel : Clight.eval_exprlist _ _ le1 ?m0 _ _ _,
                              Hec : Events.external_call _ _ _ _ ?trv ?vres ?m1' |- _ =>
            assert (Hseq2 : ClightBigstep.exec_stmt fe ge eenv (Clight.set_opttemp (Some (pos_of_z ret)) vres le1) m1'
                      (cil_to_clight_stmt (CSSeq s2 (CSAssign (CLVar vid ty) (CETemp tid ty1)))) (ts2 ** tass) le1' m' out)
              by (simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hs2 | exact Hass]);
            destruct (IHs2 b' fe ge eenv (Clight.set_opttemp (Some (pos_of_z ret)) vres le1) (Clight.set_opttemp (Some (pos_of_z ret)) vres le2) m1' (ts2 ** tass) le1' m' out P eq_refl HnotP
                        (fun id Hid Hneq => Hrd id (orb_r _ _ Hid) Hneq) (te_agree_on_set_same _ _ _ _ _ Hag) Hseq2) as [le2' [Hb' Hag']];
            exists le2'; split; [|exact Hag'];
            cbn [cil_to_clight_stmt]; rewrite Eapp_assoc; eapply ClightBigstep.exec_Sseq_1;
              [eapply ClightBigstep.exec_Sbuiltin; [|exact Hec];
                inv Hel; lazymatch goal with Hel0 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel0 end;
                econstructor; [eapply (proj1 (cil_eval_expr_te_agree ge eenv m0 le1 le2));
                  [eassumption | reflexivity | intros id Hid; apply Hag, Hrd; [simpl; rewrite Hid; reflexivity | intro Heq; subst; congruence]] | eassumption | constructor]
              |exact Hb'] end end end.
  - destruct (negb (cil_expr_reads_id (pos_of_z tid) cond)) eqn:Hnc; [|discriminate]; apply negb_true_iff in Hnc.
    destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s1) as [t'|] eqn:Et; [|discriminate].
    destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s2) as [f'|] eqn:Ef; [|discriminate]; inv Hp.
    simpl in Hx; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
          pose proof (push_temp_assign_cil_always_normal tid ty1 vid ty (CSIf cond s1 s2) (CSIf cond t' f') fe ge eenv le1 m tr le1' m' out
            ltac:(simpl; rewrite Hnc, Et, Ef; reflexivity) H); contradiction end].
    lazymatch goal with Hif  : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sifthenelse _ _ _) _ _ _ _,
                        Hass : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) ?tass _ _ _ |- _ =>
      inv Hif;
      lazymatch goal with Hec : Clight.eval_expr _ _ le1 ?m0 (cil_to_clight_expr cond) ?vc,
                          Htb : Cop.bool_val ?vc _ ?m0 = Some ?b,
                          Hbr : ClightBigstep.exec_stmt _ _ _ le1 ?m0 (if ?b then _ else _) ?tbr _ _ _ |- _ =>
        destruct b;
        [assert (Hseq1 : ClightBigstep.exec_stmt fe ge eenv le1 m0 (cil_to_clight_stmt (CSSeq s1 (CSAssign (CLVar vid ty) (CETemp tid ty1)))) (tbr ** tass) le1' m' out)
           by (simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hbr | exact Hass]);
         destruct (IHs1 t' fe ge eenv le1 le2 m0 (tbr ** tass) le1' m' out P eq_refl HnotP
                     (fun id Hid Hneq => Hrd id (orb_l _ _ (orb_r _ _ Hid)) Hneq) Hag Hseq1) as [le2' [Ht' Hag']];
         exists le2'; split; [|exact Hag'];
         eapply ClightBigstep.exec_Sifthenelse with (b := true);
           [eapply (proj1 (cil_eval_expr_te_agree ge eenv m0 le1 le2)); [exact Hec | reflexivity | intros id Hid; apply Hag, Hrd; [simpl; rewrite Hid; reflexivity | intro Heq; subst; congruence]]
           |exact Htb | exact Ht']
        |assert (Hseq2 : ClightBigstep.exec_stmt fe ge eenv le1 m0 (cil_to_clight_stmt (CSSeq s2 (CSAssign (CLVar vid ty) (CETemp tid ty1)))) (tbr ** tass) le1' m' out)
           by (simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hbr | exact Hass]);
         destruct (IHs2 f' fe ge eenv le1 le2 m0 (tbr ** tass) le1' m' out P eq_refl HnotP
                     (fun id Hid Hneq => Hrd id (orb_r _ _ Hid) Hneq) Hag Hseq2) as [le2' [Hf' Hag']];
         exists le2'; split; [|exact Hag'];
         eapply ClightBigstep.exec_Sifthenelse with (b := false);
           [eapply (proj1 (cil_eval_expr_te_agree ge eenv m0 le1 le2)); [exact Hec | reflexivity | intros id Hid; apply Hag, Hrd; [simpl; rewrite Hid; reflexivity | intro Heq; subst; congruence]]
           |exact Htb | exact Hf']] end end.
Qed.

Definition cil_te_sim (fe : Clight.genv -> Clight.function -> list val -> mem -> Clight.env -> Clight.temp_env -> mem -> Prop)
  (ge : Clight.genv) (e : Clight.env) (s1 s2 : cil_stmt) (P : ident -> Prop) : Prop :=
  forall le1 le2 m tr le1' m' out,
    ClightBigstep.exec_stmt fe ge e le1 m (cil_to_clight_stmt s1) tr le1' m' out ->
    te_agree_on (fun id => cil_stmt_reads_id id s1 = true \/ P id) le1 le2 ->
    exists le2',
      ClightBigstep.exec_stmt fe ge e le2 m (cil_to_clight_stmt s2) tr le2' m' out /\
      te_agree_on P le1' le2'.

Lemma cil_te_sim_id : forall fe ge e s P, cil_te_sim fe ge e s s P.
Proof.
  intros fe ge e s P le1 le2 m tr le1' m' out Hx Hag.
  destruct (cil_exec_stmt_te_agree fe ge e s le1 le2 m tr le1' m' out Hx (fun id => cil_stmt_reads_id id s = true \/ P id) (fun id Hid => or_introl Hid) Hag) as [le2' [H2 Hag2]].
  exists le2'; split; [exact H2 | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp].
Qed.

Lemma cil_te_sim_seq : forall fe ge e a1 a2 b1 b2 P,
  cil_te_sim fe ge e a1 a2 (fun id => cil_stmt_reads_id id b1 = true \/ P id) ->
  cil_te_sim fe ge e b1 b2 P ->
  cil_te_sim fe ge e (CSSeq a1 b1) (CSSeq a2 b2) P.
Proof.
  intros fe ge e a1 a2 b1 b2 P Ha Hb le1 le2 m tr le1' m' out Hx Hag.
  simpl in Hx; inv Hx.
  - lazymatch goal with Ha1 : ClightBigstep.exec_stmt _ _ _ le1 m (cil_to_clight_stmt a1) ?t1 ?le0 ?m1 ClightBigstep.Out_normal,
                        Hb1 : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1 (cil_to_clight_stmt b1) ?t2 le1' m' out |- _ =>
      destruct (Ha le1 le2 m t1 le0 m1 ClightBigstep.Out_normal Ha1
        (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H1 => or_introl (orb_l _ _ H1) | or_intror (or_introl H2) => or_introl (orb_r _ _ H2) | or_intror (or_intror Hp) => or_intror Hp end) Hag)) as [le2m [Ha2 Hagm]];
      destruct (Hb le0 le2m m1 t2 le1' m' out Hb1 Hagm) as [le2' [Hb2 Hag']];
      exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_1; [exact Ha2 | exact Hb2] | exact Hag'] end.
  - lazymatch goal with Ha1 : ClightBigstep.exec_stmt _ _ _ le1 m (cil_to_clight_stmt a1) tr le1' m' out,
                        Hno : out <> ClightBigstep.Out_normal |- _ =>
      destruct (Ha le1 le2 m tr le1' m' out Ha1
        (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H1 => or_introl (orb_l _ _ H1) | or_intror (or_introl H2) => or_introl (orb_r _ _ H2) | or_intror (or_intror Hp) => or_intror Hp end) Hag)) as [le2' [Ha2 Hag']];
      exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_2; [exact Ha2 | exact Hno] | eapply te_agree_on_mono; [|exact Hag']; intros id Hp; right; exact Hp] end.
Qed.

Lemma cil_te_sim_if : forall fe ge e c t1 t2 f1 f2 P,
  cil_te_sim fe ge e t1 t2 P ->
  cil_te_sim fe ge e f1 f2 P ->
  cil_te_sim fe ge e (CSIf c t1 f1) (CSIf c t2 f2) P.
Proof.
  intros fe ge e c t1 t2 f1 f2 P Ht Hf le1 le2 m tr le1' m' out Hx Hag.
  simpl in Hx; inv Hx.
  lazymatch goal with Hec : Clight.eval_expr _ _ le1 m (cil_to_clight_expr c) ?v1,
                      Htb : Cop.bool_val ?v1 _ m = Some ?b,
                      Hbr : ClightBigstep.exec_stmt _ _ _ le1 m (if ?b then _ else _) tr le1' m' out |- _ =>
    assert (Hc2 : Clight.eval_expr ge e le2 m (cil_to_clight_expr c) v1)
      by (eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [exact Hec | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
    destruct b;
      [destruct (Ht le1 le2 m tr le1' m' out Hbr (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_l _ _ (orb_r _ _ Hr)) | or_intror Hp => or_intror Hp end) Hag)) as [le2' [Hb' Hag']]
      |destruct (Hf le1 le2 m tr le1' m' out Hbr (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_r _ _ Hr) | or_intror Hp => or_intror Hp end) Hag)) as [le2' [Hb' Hag']]];
      (exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse; [exact Hc2 | exact Htb | exact Hb'] | exact Hag']) end.
Qed.

Lemma cil_te_sim_loop : forall fe ge e b1 b2 i1 i2 P,
  let Ploop := fun id => cil_stmt_reads_id id b1 = true \/ cil_stmt_reads_id id i1 = true \/ P id in
  cil_te_sim fe ge e b1 b2 Ploop ->
  cil_te_sim fe ge e i1 i2 Ploop ->
  cil_te_sim fe ge e (CSLoop b1 i1) (CSLoop b2 i2) P.
Proof.
  intros fe ge e b1 b2 i1 i2 P Ploop Hb Hi le1 le2 m tr le1' m' out Hx Hag.
  assert (HagP : te_agree_on Ploop le1 le2)
    by (eapply te_agree_on_mono; [|exact Hag]; intros id [H1|[H2|Hp]]; [left; simpl; rewrite H1; reflexivity | left; simpl; rewrite H2, orb_true_r; reflexivity | right; exact Hp]).
  destruct (exec_Sloop_te_sim fe ge e Ploop (cil_to_clight_stmt b1) (cil_to_clight_stmt b2) (cil_to_clight_stmt i1) (cil_to_clight_stmt i2)
              (fun l1 l2 m0 t l1' m0' o0 H0 Hg => Hb l1 l2 m0 t l1' m0' o0 H0 (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl Hr | or_intror Hp => Hp end) Hg))
              (fun l1 l2 m0 t l1' m0' o0 H0 Hg => Hi l1 l2 m0 t l1' m0' o0 H0 (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_intror (or_introl Hr) | or_intror Hp => Hp end) Hg))
              le1 le2 m tr le1' m' out Hx HagP) as [le2' [Hl Hag']].
  exists le2'; split; [exact Hl | eapply te_agree_on_mono; [|exact Hag']; intros id Hp; right; right; exact Hp].
Qed.

Lemma cil_te_sim_switch : forall fe ge e (f : cil_stmt -> cil_stmt) c cases P,
  let Psw := fun id => cil_cases_reads_id id cases = true \/ P id in
  (fix all_ok (cs : list (option Z * cil_stmt)) : Prop :=
     match cs with nil => True | (_, b) :: tl => cil_te_sim fe ge e b (f b) Psw /\ all_ok tl end) cases ->
  cil_te_sim fe ge e (CSSwitch c cases) (CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, f b) :: go tl end) cases)) P.
Proof.
  intros fe ge e f c cases P Psw Hall le1 le2 m tr le1' m' out Hx Hag.
  simpl in Hx; inv Hx.
  lazymatch goal with Hec : Clight.eval_expr _ _ le1 m (cil_to_clight_expr c) ?v,
                      Hsa : Cop.sem_switch_arg ?v _ = Some ?n,
                      Hsw : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.seq_of_labeled_statement _) tr le1' m' ?out0 |- _ =>
    assert (Hc2 : Clight.eval_expr ge e le2 m (cil_to_clight_expr c) v)
      by (eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [exact Hec | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
    assert (HagP : te_agree_on Psw le1 le2)
      by (eapply te_agree_on_mono; [|exact Hag]; intros id [Hr|Hp]; [left; simpl; assert (Hgo : (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_reads_id id b || go tl end) cases = cil_cases_reads_id id cases) by (clear; induction cases as [|[? ?] ? IH]; simpl; [reflexivity | rewrite IH; reflexivity]); rewrite Hgo, Hr, orb_true_r; reflexivity | right; exact Hp]);
    assert (Hrel : ls_rel (fun b1 b2 => forall l1 l2 m0 t l1' m0' o0, ClightBigstep.exec_stmt fe ge e l1 m0 b1 t l1' m0' o0 -> te_agree_on Psw l1 l2 -> exists l2', ClightBigstep.exec_stmt fe ge e l2 m0 b2 t l2' m0' o0 /\ te_agree_on Psw l1' l2')
                     ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) cases)
                     ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end)
                        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, f b) :: go tl end) cases)));
    [ assert (Hsub : forall cs, (forall id, cil_cases_reads_id id cs = true -> cil_cases_reads_id id cases = true) ->
        (fix all_ok (l : list (option Z * cil_stmt)) : Prop := match l with nil => True | (_, b) :: tl => cil_te_sim fe ge e b (f b) Psw /\ all_ok tl end) cs ->
        ls_rel (fun b1 b2 => forall l1 l2 m0 t l1' m0' o0, ClightBigstep.exec_stmt fe ge e l1 m0 b1 t l1' m0' o0 -> te_agree_on Psw l1 l2 -> exists l2', ClightBigstep.exec_stmt fe ge e l2 m0 b2 t l2' m0' o0 /\ te_agree_on Psw l1' l2')
          ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) cs)
          ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end)
             ((fix go l := match l with nil => nil | (k, b) :: tl => (k, f b) :: go tl end) cs)));
      [ induction cs as [|[k b] tl IHc]; intros Hcs Ha; simpl in *; [exact I|]; destruct Ha as [Hb Htl]; repeat split;
        [ intros l1 l2 m0 t l1' m0' o0 H0 Hg; apply (Hb l1 l2 m0 t l1' m0' o0 H0);
            eapply te_agree_on_mono; [|exact Hg]; intros id [Hr|Hp]; [left; apply Hcs; simpl; rewrite Hr; reflexivity | exact Hp]
        | apply IHc; [intros id Hr; apply Hcs; simpl; rewrite Hr, orb_true_r; reflexivity | exact Htl]]
      | apply Hsub; [intros id Hr; exact Hr | exact Hall]]
    | destruct (seq_of_ls_te_sim fe ge e Psw _ _ (select_switch_rel _ _ _ n Hrel) le1 le2 m tr le1' m' out0 Hsw HagP) as [le2' [Hs Hag']];
      exists le2'; split; [simpl; econstructor; [exact Hc2 | exact Hsa | exact Hs] | eapply te_agree_on_mono; [|exact Hag']; intros id Hp; right; exact Hp]] end.
Qed.

Lemma norm_tierc2_ternary_assign_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  cil_te_sim fe ge e s (norm_tierc2_ternary_assign_aux after s) P.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full; intros after P Hna;
    cbn [norm_tierc2_ternary_assign_aux]; try apply cil_te_sim_id.
  - assert (Hgen :
      let b' := norm_tierc2_ternary_assign_aux after s2 in
      let la := fun id => cil_stmt_reads_id id s2 || after id in
      cil_te_sim fe ge e (CSSeq s1 s2) (CSSeq (norm_tierc2_ternary_assign_aux la s1) b') P)
      by (intros b' la; apply cil_te_sim_seq;
          [apply IHs1; intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha]; [congruence | exact (Hna id Ha Hp)]
          |apply IHs2; exact Hna]).
    destruct s1 as [| | | | | | |c t f| | | | | | | | |]; try exact Hgen.
    destruct s2 as [|lv rhs| | | | |s2a rest| | | | | | | | | |]; try exact Hgen.
    + destruct lv as [vid ty| | |]; try exact Hgen.
      destruct rhs as [| | | | |tid ty1| | | | | | | | | | |]; try exact Hgen.
      cbv zeta;
      set (la_if := fun id : positive => Pos.eqb id (pos_of_z tid) || after id).
      set (t' := norm_tierc2_ternary_assign_aux la_if t); set (f' := norm_tierc2_ternary_assign_aux la_if f).
      assert (Hif_sim : cil_te_sim fe ge e (CSIf c t f) (CSIf c t' f') (fun id => Pos.eqb (pos_of_z tid) id = true \/ P id))
        by (apply IHs1; intros id Hf [Ht|Hp]; unfold la_if in Hf; apply orb_false_iff in Hf as [H1 H2]; [rewrite Pos.eqb_sym in H1; congruence | exact (Hna id H2 Hp)]).
      assert (Hseq_if : cil_te_sim fe ge e (CSSeq (CSIf c t f) (CSAssign (CLVar vid ty) (CETemp tid ty1)))
                          (CSSeq (CSIf c t' f') (CSAssign (CLVar vid ty) (CETemp tid ty1))) P)
        by (apply cil_te_sim_seq; [simpl; exact Hif_sim | apply cil_te_sim_id]).
      destruct (Z.gtb tid 0 && negb (after (pos_of_z tid)) && negb (btype_volatile ty)) eqn:Hg0; [|exact Hseq_if].
      repeat rewrite andb_true_iff in Hg0; destruct Hg0 as [[_ Hna_t] _]; apply negb_true_iff in Hna_t.
      destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) (CSIf c t' f')) as [pushed|] eqn:Ep; [|exact Hseq_if].
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (Hseq_if le1 le2 m tr le1' m' out Hx Hag) as [le2a [Hsa Haga]].
      destruct (push_temp_assign_cil_sound tid ty1 vid ty (CSIf c t' f') pushed fe ge e le2 le2 m tr le2a m' out
                  (fun id => (cil_stmt_reads_id id (CSIf c t' f') = true /\ id <> pos_of_z tid) \/ P id)
                  Ep (fun H => match H with or_introl (conj _ Hne) => Hne eq_refl | or_intror Hp => Hna _ Hna_t Hp end)
                  (fun id Hid Hne => or_introl (conj Hid Hne)) (te_agree_on_refl _ _) Hsa) as [le2' [Hpu Hagp]].
      exists le2'; split; [exact Hpu | eapply te_agree_on_trans; [exact Haga | eapply te_agree_on_mono; [|exact Hagp]; intros id Hp; right; exact Hp]].
    + destruct s2a as [|lhs rhs| | | | | | | | | | | | | | |]; try exact Hgen.
      destruct lhs as [vid ty| | |]; try exact Hgen.
      destruct rhs as [| | | | |tid ty1| | | | | | | | | | |]; try exact Hgen.
      cbv zeta;
      set (rest' := norm_tierc2_ternary_assign_aux after rest).
      set (la_if := fun id : positive => Pos.eqb id (pos_of_z tid) || cil_stmt_reads_id id rest || after id).
      set (t' := norm_tierc2_ternary_assign_aux la_if t); set (f' := norm_tierc2_ternary_assign_aux la_if f).
      assert (Hif_sim : cil_te_sim fe ge e (CSIf c t f) (CSIf c t' f') (fun id => Pos.eqb (pos_of_z tid) id = true \/ cil_stmt_reads_id id rest = true \/ P id))
        by (apply IHs1; intros id Hf [Ht|[Hr|Hp]]; unfold la_if in Hf; apply orb_false_iff in Hf as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; [rewrite Pos.eqb_sym in H1; congruence | congruence | exact (Hna id H3 Hp)]).
      assert (Hseq_if : cil_te_sim fe ge e (CSSeq (CSIf c t f) (CSSeq (CSAssign (CLVar vid ty) (CETemp tid ty1)) rest))
                          (CSSeq (CSIf c t' f') (CSSeq (CSAssign (CLVar vid ty) (CETemp tid ty1)) rest')) P).
      { apply cil_te_sim_seq;
          [intros l1 l2 m0 t0 l1' m0' o0 H0 Hg;
           destruct (Hif_sim l1 l2 m0 t0 l1' m0' o0 H0
             (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hi => or_introl Hi | or_intror (or_introl Ht) => or_intror (or_introl (orb_l _ _ Ht)) | or_intror (or_intror (or_introl Hr)) => or_intror (or_introl (orb_r _ _ Hr)) | or_intror (or_intror (or_intror Hp)) => or_intror (or_intror Hp) end) Hg))
             as [l2' [Hif2 Hag2]];
           exists l2'; split; [exact Hif2 | eapply te_agree_on_mono; [|exact Hag2]; intros id [H12|Hp]; [simpl in H12; apply orb_true_iff in H12 as [Ht|Hr]; [left; exact Ht | right; left; exact Hr] | right; right; exact Hp]]
          |apply IHs2; exact Hna]. }
      destruct (Z.gtb tid 0 && negb (cil_stmt_reads_id (pos_of_z tid) rest) && negb (cil_stmt_reads_id (pos_of_z tid) rest') && negb (after (pos_of_z tid)) && negb (btype_volatile ty)) eqn:Hg0; [|exact Hseq_if].
      repeat rewrite andb_true_iff in Hg0; destruct Hg0 as [[[[_ Hnr] Hnr'] Hna_t] _];
        apply negb_true_iff in Hnr; apply negb_true_iff in Hnr'; apply negb_true_iff in Hna_t.
      destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) (CSIf c t' f')) as [pushed|] eqn:Ep; [|exact Hseq_if].
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (Hseq_if le1 le2 m tr le1' m' out Hx Hag) as [le2a [Hsa Haga]].
      simpl in Hsa; inv Hsa;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
            pose proof (push_temp_assign_cil_always_normal tid ty1 vid ty (CSIf c t' f') pushed fe ge e le2 m tr le2a m' out Ep H); contradiction end].
      lazymatch goal with Hif  : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sifthenelse _ _ _) ?t1 ?le0 ?m1 ClightBigstep.Out_normal,
                          Hsq  : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1 (Clight.Ssequence _ _) _ le2a m' out |- _ =>
        inv Hsq; [|lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end];
        lazymatch goal with Hass : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1 (Clight.Sassign _ _) ?t2 ?le3 ?m2 ClightBigstep.Out_normal,
                            Hrt  : ClightBigstep.exec_stmt _ _ _ ?le3 ?m2 (cil_to_clight_stmt rest') ?t3 le2a m' out |- _ =>
          assert (Hta : t2 = E0) by (inv Hass; reflexivity); subst t2;
          assert (Hseq_ia : ClightBigstep.exec_stmt fe ge e le2 m
            (cil_to_clight_stmt (CSSeq (CSIf c t' f') (CSAssign (CLVar vid ty) (CETemp tid ty1)))) (t1 ** E0) le3 m2 ClightBigstep.Out_normal)
            by (simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hif | exact Hass]);
          destruct (push_temp_assign_cil_sound tid ty1 vid ty (CSIf c t' f') pushed fe ge e le2 le2 m (t1 ** E0) le3 m2 ClightBigstep.Out_normal
                      (fun id => id <> pos_of_z tid) Ep (fun H => H eq_refl)
                      (fun _ _ Hne => Hne) (te_agree_on_refl _ _) Hseq_ia) as [le2p [Hpu Hagp]];
          destruct (cil_exec_stmt_te_agree fe ge e rest' le3 le2p m2 t3 le2a m' out Hrt
                      (fun id => id <> pos_of_z tid)
                      (fun id Hid Heq => match eq_ind id (fun x => cil_stmt_reads_id x rest' = true) Hid (pos_of_z tid) Heq with Hq =>
                         eq_ind true (fun b => if b then True else False) I false (eq_trans (eq_sym Hq) Hnr') end)
                      Hagp) as [le2' [Hrst Hag2]];
          exists le2'; split;
          [ rewrite E0_left; rewrite E0_right in Hpu;
              cbn [cil_to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1; [exact Hpu | exact Hrst]
          | eapply te_agree_on_trans; [exact Haga | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp Heq; subst; exact (Hna _ Hna_t Hp)]] end end.
  - apply cil_te_sim_if; [apply IHs1 | apply IHs2]; exact Hna.
  - set (la := fun id : ident => cil_stmt_reads_id id s1 || cil_stmt_reads_id id s2 || after id);
    assert (Hna_la : forall id, la id = false -> ~ (cil_stmt_reads_id id s1 = true \/ cil_stmt_reads_id id s2 = true \/ P id))
      by (intros id Hf [H1|[H2|Hp]]; unfold la in Hf; apply orb_false_iff in Hf as [H12 Ha]; apply orb_false_iff in H12 as [Hs1 Hs2];
          [congruence | congruence | exact (Hna id Ha Hp)]);
    apply cil_te_sim_loop; [apply IHs1 | apply IHs2]; exact Hna_la.
  - set (la := fun id : ident => cil_cases_reads_id id cases || after id);
    set (Psw := fun id : ident => cil_cases_reads_id id cases = true \/ P id);
    assert (Hna_la : forall id, la id = false -> ~ Psw id)
      by (intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hcs Ha]; [congruence | exact (Hna id Ha Hp)]);
    eapply cil_te_sim_switch; fold Psw; clearbody Psw la;
    lazymatch goal with Hca : cil_cases_all _ ?cs |- _ =>
      clear - Hca Hna_la; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; split; [apply Hb; exact Hna_la | apply IHc; exact Htl] end.
  - intros le1 le2 m tr le1' m' out Hx Hag; simpl in Hx; inv Hx.
Qed.

Lemma norm_tierc2_ternary_assign_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le2', ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc2_ternary_assign_cil s)) tr le2' m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierc2_ternary_assign_aux_sound fe ge e s (fun _ => false) (fun _ => False) (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _)) as [le2' [H2 _]]; exists le2'; exact H2.
Qed.

(* ========================================================================= *)
(* 5. Identity volatile-qualifier cast strip on Clight i32/u32 binops        *)
(*    (fixes oscs_microstrain/ring_buffer.c volatile_field++ VStore inline)  *)
(* ========================================================================= *)

Definition is_i32_int_btype_nv (t : btype) : bool :=
  match t with
  | BTint BI32 _ false | BTint BI16 _ false | BTint BI8 _ false | BTint BIBool _ false => true
  | _ => false
  end.

Definition is_pure_i32_binop (op : bbinop) : bool :=
  match op with
  | BAdd | BSub | BMul | BAnd | BOr | BXor | BShl | BShr => true
  | _ => false
  end.

Definition bsigned_eqb (s1 s2 : bsignedness) : bool :=
  match s1, s2 with BSigned, BSigned | BUnsigned, BUnsigned => true | _, _ => false end.

Definition strip_vol_i32_cast_clight (e : clight_expr) : clight_expr :=
  match e with
  | KECast (KEBinop op a b (BTint BI32 sg false) as inner) (BTint BI32 sg' true) =>
      if is_pure_i32_binop op && bsigned_eqb sg sg' &&
         is_i32_int_btype_nv (clight_typeof a) && is_i32_int_btype_nv (clight_typeof b)
      then inner else e
  | _ => e
  end.

Fixpoint norm_tierc2_vol_cast_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSet kid rhs => KSSet kid (strip_vol_i32_cast_clight rhs)
  | KSSeq a b => KSSeq (norm_tierc2_vol_cast_clight a) (norm_tierc2_vol_cast_clight b)
  | KSIf c t f => KSIf c (norm_tierc2_vol_cast_clight t) (norm_tierc2_vol_cast_clight f)
  | KSLoop b i => KSLoop (norm_tierc2_vol_cast_clight b) (norm_tierc2_vol_cast_clight i)
  | KSSwitch c cs =>
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc2_vol_cast_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc2_vol_cast_clight b)
  | other => other
  end.

Lemma sem_binop_i32_returns_vint : forall ce op v1 t1 v2 t2 m v,
  is_pure_i32_binop op = true ->
  is_i32_int_btype_nv t1 = true ->
  is_i32_int_btype_nv t2 = true ->
  Cop.sem_binary_operation ce (to_clight_binop op) v1 (to_ctype t1) v2 (to_ctype t2) m = Some v ->
  exists n, v = Vint n.
Proof.
  intros ce op v1 t1 v2 t2 m v Hop Ht1 Ht2 H.
  assert (Hca : Cop.classify_add (to_ctype t1) (to_ctype t2) = Cop.add_default)
    by (destruct t1 as [|[] [] [|]| | | | | | |]; try discriminate; destruct t2 as [|[] [] [|]| | | | | | |]; try discriminate; reflexivity).
  assert (Hcs : Cop.classify_sub (to_ctype t1) (to_ctype t2) = Cop.sub_default)
    by (destruct t1 as [|[] [] [|]| | | | | | |]; try discriminate; destruct t2 as [|[] [] [|]| | | | | | |]; try discriminate; reflexivity).
  assert (Hcb : exists s, Cop.classify_binarith (to_ctype t1) (to_ctype t2) = Cop.bin_case_i s)
    by (destruct t1 as [|[] [] [|]| | | | | | |]; try discriminate; destruct t2 as [|[] [] [|]| | | | | | |]; try discriminate; eexists; reflexivity).
  assert (Hsh : exists s, Cop.classify_shift (to_ctype t1) (to_ctype t2) = Cop.shift_case_ii s)
    by (destruct t1 as [|[] [] [|]| | | | | | |]; try discriminate; destruct t2 as [|[] [] [|]| | | | | | |]; try discriminate; eexists; reflexivity).
  destruct Hcb as [sb Hcb]; destruct Hsh as [ss Hsh].
  destruct op; simpl in Hop; try discriminate;
    unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
           Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr,
           Cop.sem_binarith, Cop.sem_shift in H;
    rewrite ?Hca, ?Hcs, ?Hcb, ?Hsh in H;
    try (destruct (Cop.sem_cast v1 (to_ctype t1) _ m) as [[|n1| | | |]|]; try discriminate;
         destruct (Cop.sem_cast v2 (to_ctype t2) _ m) as [[|n2| | | |]|]; try discriminate;
         inv H; eexists; reflexivity);
    destruct v1; try discriminate; destruct v2; try discriminate;
    (destruct (Int.ltu _ Int.iwordsize); [inv H; eexists; reflexivity | discriminate]).
Qed.

Lemma norm_tierc2_vol_cast_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc2_vol_cast_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc2_vol_cast_clight] in *; try exact Hx.
  - lazymatch goal with |- ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (KSSet ?kid ?rhs)) _ _ _ _ =>
      unfold strip_vol_i32_cast_clight in Hx;
      destruct rhs as [| | | | | | | | | |inner [|[] sg' [|]| | | | | | |]| | |]; try exact Hx;
      destruct inner as [| | | | | | | | |op0 a0 b0 [|[] sg0 [|]| | | | | | |]| | | |]; try exact Hx;
      destruct (is_pure_i32_binop op0 && bsigned_eqb sg0 sg' && is_i32_int_btype_nv (clight_typeof a0) && is_i32_int_btype_nv (clight_typeof b0)) eqn:Eg; [|exact Hx];
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[[Hop Hsg] Hta] Htb];
      assert (sg0 = sg') by (destruct sg0, sg'; simpl in Hsg; congruence); subst sg';
      simpl in Hx |- *; inv Hx;
      lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (Clight.Ebinop _ _ _ _) _ |- _ =>
        inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        lazymatch goal with He1 : Clight.eval_expr _ _ _ _ (to_clight_expr a0) ?v1,
                            He2 : Clight.eval_expr _ _ _ _ (to_clight_expr b0) ?v2,
                            Hs  : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ ?m0 = Some ?v |- _ =>
          rewrite !to_clight_expr_typeof in Hs;
          destruct (sem_binop_i32_returns_vint (Clight.genv_cenv ge) op0 v1 (clight_typeof a0) v2 (clight_typeof b0) m0 v Hop Hta Htb Hs) as [n ->];
          eapply ClightBigstep.exec_Sset; eapply Clight.eval_Ecast;
            [eapply Clight.eval_Ebinop; [exact He1 | exact He2 | rewrite !to_clight_expr_typeof; exact Hs]
            |simpl; unfold Cop.sem_cast; simpl; destruct sg0; reflexivity] end end end.
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 6. CIL forward-simulation dead CSIf c CSSkip CSSkip -> CSSkip             *)
(*    (Unconditional in forward sim; Clight backward sim stays strict!)      *)
(* ========================================================================= *)

Definition is_nested_dead_skip_if (t f : cil_stmt) : bool :=
  match t, f with
  | CSIf _ CSSkip CSSkip, CSSkip => true
  | _, _ => false
  end.

Fixpoint norm_tierc2_dead_skip_if_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq a b => CSSeq (norm_tierc2_dead_skip_if_cil a) (norm_tierc2_dead_skip_if_cil b)
  | CSIf c t f =>
      if is_nested_dead_skip_if t f then CSIf c t f
      else match norm_tierc2_dead_skip_if_cil t, norm_tierc2_dead_skip_if_cil f with
           | CSSkip, CSSkip => CSSkip
           | t', f' => CSIf c t' f'
           end
  | CSLoop b i => CSLoop (norm_tierc2_dead_skip_if_cil b) (norm_tierc2_dead_skip_if_cil i)
  | CSSwitch c cs =>
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc2_dead_skip_if_cil b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc2_dead_skip_if_cil b)
  | other => other
  end.

Lemma norm_tierc2_dead_skip_if_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc2_dead_skip_if_cil s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc2_dead_skip_if_cil] in *; try exact Hx.
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - destruct (is_nested_dead_skip_if s1 s2); [exact Hx|].
    simpl in Hx; inv Hx.
    assert (Hbr : ClightBigstep.exec_stmt fe ge e le m
      (if b then cil_to_clight_stmt (norm_tierc2_dead_skip_if_cil s1) else cil_to_clight_stmt (norm_tierc2_dead_skip_if_cil s2))
      tr le' m' out) by (destruct b; [apply IHs1 | apply IHs2]; eassumption).
    destruct (norm_tierc2_dead_skip_if_cil s1) eqn:E1;
      try (eapply ClightBigstep.exec_Sifthenelse; [eassumption | eassumption | exact Hbr]).
    destruct (norm_tierc2_dead_skip_if_cil s2) eqn:E2;
      try (eapply ClightBigstep.exec_Sifthenelse; [eassumption | eassumption | exact Hbr]).
    destruct b; exact Hbr.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.
