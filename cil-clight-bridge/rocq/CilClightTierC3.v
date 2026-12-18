(** * CilClightTierC3: Wave 2b round-2 sound Tier C alignment passes & CompCert 3.18 proofs.

    Provides six unconditionally sound normalization passes with zero Admitted
    and zero custom axioms:
    1. CIL constant-temp inlining (`norm_tierc3_const_temp_inline_cil`):
       inlines `CSSetTemp tid (CEConstInt v cty)` into an immediately following
       `CSAssign` when `tid` is dead after (fixes `oscs_qlz/quicklz.c`).
    2. Clight negated-condition branch flip (`norm_tierc3_if_notbool_clight`):
       rewrites `KSIf (KEUnop BNotbool c i32) t f` -> `KSIf c f t`
       (matches CIL `mk_if_notbool_cil`, unlocks `oscs_chrony/array.c`).
    3. CIL nested ternary temp-to-temp lifting (`norm_tierc3_nested_ternary_cil`):
       pushes `CSSetTemp dst (CETemp tid ty1)` into preceding `CSIf` branches
       ending in `CSSetTemp tid e` (unlocks `oscs_libyaml/writer.c`).
    4. Clight pure binop temp propagation across `KSVolatileStore` into `KSIf`
       (`norm_tierc3_vstore_temp_prop_clight`, unlocks `oscs_microstrain/ring_buffer.c`).
    5. Clight post-assign temp-to-var alignment (`norm_tierc3_assign_use_clight`):
       after `KSAssign (KEVar vid ty) (KETemp tid ty1)`, replaces `KETemp tid ty1`
       (or `KECast (KETemp tid *void) ty`) with `KEVar vid ty` in immediately
       following `KSIf` condition or `KSAssign (KEDeref ...) _` so Clight temp
       inlining matches CIL (unlocks `mbedtls/asn1parse.c` & `mbedtls/bignum.c`).
    6. CIL local struct-field constant store-load forwarding
       (`norm_tierc3_field_store_load_const_cil`): forwards `v.f = c; lv = v.f`
       when `c` fits in non-volatile integer field `f` (`mbedtls/bignum.c`). *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightNormalize
  CilClightShortCircuit CilClightPreInc CilClightStmtNorm
  CilClightTierCCfgInit ValidatorTierCCfgInitSound CilClightTierC2.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.

(* ========================================================================= *)
(* 1. CIL constant-temp inlining into following CSAssign (fixes quicklz.c)   *)
(* ========================================================================= *)

Fixpoint subst_cil_const_expr (tid v : Z) (cty : btype) (e : cil_expr) : cil_expr :=
  match e with
  | CETemp t' ty' =>
      if Pos.eqb (pos_of_z t') (pos_of_z tid) && btype_eqb ty' cty then CEConstInt v cty else e
  | CEDeref a t => CEDeref (subst_cil_const_expr tid v cty a) t
  | CEAddrof a t => CEAddrof (subst_cil_const_expr tid v cty a) t
  | CEUnop op a t => CEUnop op (subst_cil_const_expr tid v cty a) t
  | CEBinop op a b t =>
      CEBinop op (subst_cil_const_expr tid v cty a) (subst_cil_const_expr tid v cty b) t
  | CECast a t => CECast (subst_cil_const_expr tid v cty a) t
  | CEField a f t => CEField (subst_cil_const_expr tid v cty a) f t
  | other => other
  end.

Fixpoint subst_cil_const_lval (tid v : Z) (cty : btype) (lv : cil_lval) : cil_lval :=
  match lv with
  | CLVar x t => CLVar x t
  | CLDeref a t => CLDeref (subst_cil_const_expr tid v cty a) t
  | CLField base f t => CLField (subst_cil_const_lval tid v cty base) f t
  | CLBitfield base f t => CLBitfield base f t
  end.

Definition is_nv_int_btype (t : btype) : bool :=
  match t with
  | BTint _ _ false => true
  | _ => false
  end.

Fixpoint norm_tierc3_const_temp_aux (after : ident -> bool) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq (CSSetTemp tid (CEConstInt v cty)) (CSAssign lv rhs) =>
      let lv' := subst_cil_const_lval tid v cty lv in
      let rhs' := subst_cil_const_expr tid v cty rhs in
      if Z.gtb tid 0 && is_nv_int_btype cty && negb (after (pos_of_z tid)) &&
         negb (cil_lval_reads_id (pos_of_z tid) lv') &&
         negb (cil_expr_reads_id (pos_of_z tid) rhs') then
        CSAssign lv' rhs'
      else s
  | CSSeq (CSSetTemp tid (CEConstInt v cty)) (CSSeq (CSAssign lv rhs) rest) =>
      let rest' := norm_tierc3_const_temp_aux after rest in
      let lv' := subst_cil_const_lval tid v cty lv in
      let rhs' := subst_cil_const_expr tid v cty rhs in
      if Z.gtb tid 0 && is_nv_int_btype cty &&
         negb (cil_lval_reads_id (pos_of_z tid) lv') &&
         negb (cil_expr_reads_id (pos_of_z tid) rhs') &&
         negb (cil_stmt_reads_id (pos_of_z tid) rest) &&
         negb (cil_stmt_reads_id (pos_of_z tid) rest') &&
         negb (after (pos_of_z tid)) then
        CSSeq (CSAssign lv' rhs') rest'
      else CSSeq (CSSetTemp tid (CEConstInt v cty)) (CSSeq (CSAssign lv rhs) rest')
  | CSSeq a b =>
      let b' := norm_tierc3_const_temp_aux after b in
      let la := fun id => cil_stmt_reads_id id b || after id in
      CSSeq (norm_tierc3_const_temp_aux la a) b'
  | CSIf c t f => CSIf c (norm_tierc3_const_temp_aux after t) (norm_tierc3_const_temp_aux after f)
  | CSLoop b i =>
      let la := fun id => cil_stmt_reads_id id b || cil_stmt_reads_id id i || after id in
      CSLoop (norm_tierc3_const_temp_aux la b) (norm_tierc3_const_temp_aux la i)
  | CSSwitch c cs =>
      let la := fun id => cil_cases_reads_id id cs || after id in
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc3_const_temp_aux la b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc3_const_temp_aux after b)
  | other => other
  end.

Definition norm_tierc3_const_temp_inline_cil (s : cil_stmt) : cil_stmt :=
  norm_tierc3_const_temp_aux (fun _ => false) s.

Lemma subst_cil_const_expr_typeof : forall tid v cty e,
  cil_typeof (subst_cil_const_expr tid v cty e) = cil_typeof e.
Proof.
  intros tid v cty; induction e; simpl; try reflexivity.
  destruct (Pos.eqb (pos_of_z tid0) (pos_of_z tid) && btype_eqb ty cty) eqn:Eg; [|reflexivity].
  apply andb_true_iff in Eg as [_ Ht]; apply btype_eqb_eq in Ht; symmetry; exact Ht.
Qed.

Lemma subst_cil_const_lval_to_expr : forall tid v cty lv,
  cil_lval_to_expr (subst_cil_const_lval tid v cty lv) = subst_cil_const_expr tid v cty (cil_lval_to_expr lv).
Proof.
  intros tid v cty; induction lv; simpl; try reflexivity; rewrite IHlv; reflexivity.
Qed.

Lemma subst_cil_const_expr_eval : forall ge eenv m le1 le2 tid v cty,
  is_nv_int_btype cty = true ->
  Maps.PTree.get (pos_of_z tid) le1 = Some (Vint (Int.repr v)) ->
  forall e,
    cil_expr_reads_id (pos_of_z tid) (subst_cil_const_expr tid v cty e) = false ->
    (forall id, cil_expr_reads_id id e = true -> id <> pos_of_z tid -> Maps.PTree.get id le1 = Maps.PTree.get id le2) ->
    (forall val0, Clight.eval_expr ge eenv le1 m (cil_to_clight_expr e) val0 ->
       Clight.eval_expr ge eenv le2 m (cil_to_clight_expr (subst_cil_const_expr tid v cty e)) val0) /\
    (forall loc ofs bf, Clight.eval_lvalue ge eenv le1 m (cil_to_clight_expr e) loc ofs bf ->
       Clight.eval_lvalue ge eenv le2 m (cil_to_clight_expr (subst_cil_const_expr tid v cty e)) loc ofs bf).
Proof.
  intros ge eenv m le1 le2 tid v cty Hcty Hget e; induction e; intros Hnr Hag; split; intros;
    try solve [simpl in H |- *; inv H; try constructor; match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  - simpl in H |- *; inv H;
      lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Evar _ _) _ _ _ |- _ => inv Hl;
        [eapply Clight.eval_Elvalue; [eapply Clight.eval_Evar_local; eassumption | eassumption]
        |eapply Clight.eval_Elvalue; [eapply Clight.eval_Evar_global; eassumption | eassumption]] end.
  - simpl in H |- *; inv H; [eapply Clight.eval_Evar_local; eassumption | eapply Clight.eval_Evar_global; eassumption].
  - simpl in H, Hnr |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    destruct (Pos.eqb (pos_of_z tid0) (pos_of_z tid) && btype_eqb ty cty) eqn:Eg.
    + apply andb_true_iff in Eg as [Ht Hty]; apply Pos.eqb_eq in Ht; apply btype_eqb_eq in Hty; subst ty.
      lazymatch goal with Hg : Maps.PTree.get _ le1 = Some _ |- _ => rewrite Ht, Hget in Hg; inv Hg end.
      destruct cty as [|sz sg [|]| | | | | | |]; try discriminate; constructor.
    + simpl in Hnr; apply Clight.eval_Etempvar; rewrite <- Hag; [eassumption | simpl; rewrite Pos.eqb_refl; reflexivity | intro Heq; rewrite Heq, Pos.eqb_refl in Hnr; discriminate].
  - simpl in H, Hnr |- *; inv H; destruct (IHe Hnr Hag) as [IHev _];
      lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _ |- _ => inv Hl end;
      eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; eassumption | eassumption].
  - simpl in H, Hnr |- *; inv H; destruct (IHe Hnr Hag) as [IHev _]; eapply Clight.eval_Ederef; apply IHev; eassumption.
  - simpl in H, Hnr |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      destruct (IHe Hnr Hag) as [_ IHlv]; eapply Clight.eval_Eaddrof; apply IHlv; eassumption.
  - simpl in H, Hnr |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      destruct (IHe Hnr Hag) as [IHev _]; eapply Clight.eval_Eunop;
      [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, subst_cil_const_expr_typeof in *; eassumption].
  - simpl in H, Hnr |- *; apply orb_false_iff in Hnr as [Hnr1 Hnr2];
      inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      destruct (IHe1 Hnr1 (fun id Hid Hne => Hag id (orb_l _ _ Hid) Hne)) as [IHev1 _];
      destruct (IHe2 Hnr2 (fun id Hid Hne => Hag id (orb_r _ _ Hid) Hne)) as [IHev2 _];
      eapply Clight.eval_Ebinop; [apply IHev1; eassumption | apply IHev2; eassumption | rewrite !cil_to_clight_expr_typeof, !subst_cil_const_expr_typeof in *; eassumption].
  - simpl in H, Hnr |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      destruct (IHe Hnr Hag) as [IHev _]; eapply Clight.eval_Ecast;
      [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, subst_cil_const_expr_typeof in *; eassumption].
  - simpl in H, Hnr |- *; inv H; destruct (IHe Hnr Hag) as [IHev _];
      eapply Clight.eval_Elvalue; [|eassumption];
      lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Efield _ _ _) _ _ _ |- _ => inv Hl end;
      [eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, subst_cil_const_expr_typeof in *; eassumption | eassumption | eassumption]
      |eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, subst_cil_const_expr_typeof in *; eassumption | eassumption | eassumption]].
  - simpl in H, Hnr |- *; inv H; destruct (IHe Hnr Hag) as [IHev _];
      [eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, subst_cil_const_expr_typeof in *; eassumption | eassumption | eassumption]
      |eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite !cil_to_clight_expr_typeof, subst_cil_const_expr_typeof in *; eassumption | eassumption | eassumption]].
Qed.

Lemma norm_tierc3_const_temp_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  cil_te_sim fe ge e s (norm_tierc3_const_temp_aux after s) P.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full; intros after P Hna;
    cbn [norm_tierc3_const_temp_aux]; try apply cil_te_sim_id.
  - assert (Hgen :
      let b' := norm_tierc3_const_temp_aux after s2 in
      let la := fun id => cil_stmt_reads_id id s2 || after id in
      cil_te_sim fe ge e (CSSeq s1 s2) (CSSeq (norm_tierc3_const_temp_aux la s1) b') P)
      by (intros b' la; apply cil_te_sim_seq;
          [apply IHs1; intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha]; [congruence | exact (Hna id Ha Hp)]
          |apply IHs2; exact Hna]).
    destruct s1 as [| |tid sub| | | | | | | | | | | | | |]; try exact Hgen.
    destruct sub as [v cty| | | | | | | | | | | | | | | |]; try exact Hgen.
    destruct s2 as [|lv rhs| | | | |s2a rest| | | | | | | | | |]; try exact Hgen.
    + cbv zeta; set (lv' := subst_cil_const_lval tid v cty lv); set (rhs' := subst_cil_const_expr tid v cty rhs).
      destruct (Z.gtb tid 0 && is_nv_int_btype cty && negb (after (pos_of_z tid)) &&
                negb (cil_lval_reads_id (pos_of_z tid) lv') && negb (cil_expr_reads_id (pos_of_z tid) rhs')) eqn:Eg;
        [|apply cil_te_sim_id].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[_ Hcty] Hna_t] Hnlv] Hnrhs].
      apply negb_true_iff in Hna_t; apply negb_true_iff in Hnlv; apply negb_true_iff in Hnrhs.
      intros le1 le2 m tr le1' m' out Hx Hag.
      simpl in Hx; inv Hx;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with Hs : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sset _ _) _ _ _ _,
                          Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Hs; inv Ha end.
      lazymatch goal with Hc  : Clight.eval_expr _ _ le1 ?m0 (Clight.Econst_int _ _) ?v0,
                          Hlv : Clight.eval_lvalue _ _ _ ?m0 (cil_to_clight_expr (cil_lval_to_expr lv)) ?loc ?ofs ?bf,
                          Hrv : Clight.eval_expr _ _ _ ?m0 (cil_to_clight_expr rhs) ?vr,
                          Hca : Cop.sem_cast ?vr _ _ ?m0 = Some ?vc,
                          Has : Clight.assign_loc _ _ ?m0 ?loc ?ofs ?bf ?vc m' |- _ =>
        inv Hc; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        assert (Hget : Maps.PTree.get (pos_of_z tid) (Maps.PTree.set (pos_of_z tid) (Vint (Int.repr v)) le1) = Some (Vint (Int.repr v)))
          by (rewrite Maps.PTree.gss; reflexivity);
        exists le2; split;
        [ rewrite E0_left; cbn [cil_to_clight_stmt]; eapply ClightBigstep.exec_Sassign;
          [ unfold lv'; rewrite subst_cil_const_lval_to_expr;
            eapply (proj2 (subst_cil_const_expr_eval ge e m0 _ le2 tid v cty Hcty Hget (cil_lval_to_expr lv)
              (eq_trans (f_equal (cil_expr_reads_id (pos_of_z tid)) (eq_sym (subst_cil_const_lval_to_expr tid v cty lv)))
                (eq_trans (cil_lval_reads_id_to_expr (pos_of_z tid) lv') Hnlv))
              (fun id Hid Hne => eq_trans (Maps.PTree.gso _ _ Hne)
                (Hag id (or_introl (eq_trans (f_equal (fun b => b || cil_expr_reads_id id rhs) (eq_trans (eq_sym (cil_lval_reads_id_to_expr id lv)) Hid)) eq_refl))))));
            exact Hlv
          | eapply (proj1 (subst_cil_const_expr_eval ge e m0 _ le2 tid v cty Hcty Hget rhs Hnrhs
              (fun id Hid Hne => eq_trans (Maps.PTree.gso _ _ Hne)
                (Hag id (or_introl (eq_trans (f_equal (fun b => cil_lval_reads_id id lv || b) Hid) (orb_true_r _)))))));
            exact Hrv
          | unfold lv', rhs'; rewrite subst_cil_const_lval_to_expr, !cil_to_clight_expr_typeof, !subst_cil_const_expr_typeof in *; exact Hca
          | unfold lv'; rewrite subst_cil_const_lval_to_expr, !cil_to_clight_expr_typeof, !subst_cil_const_expr_typeof in *; exact Has ]
        | intros id Hp; rewrite Maps.PTree.gso; [apply Hag; right; exact Hp | intro Heq; subst; exact (Hna _ Hna_t Hp)] ] end.
    + destruct s2a as [|lv rhs| | | | | | | | | | | | | | |]; try exact Hgen.
      cbv zeta; set (rest' := norm_tierc3_const_temp_aux after rest);
      set (lv' := subst_cil_const_lval tid v cty lv); set (rhs' := subst_cil_const_expr tid v cty rhs).
      assert (Hseq_keep : cil_te_sim fe ge e (CSSeq (CSSetTemp tid (CEConstInt v cty)) (CSSeq (CSAssign lv rhs) rest))
                                             (CSSeq (CSSetTemp tid (CEConstInt v cty)) (CSSeq (CSAssign lv rhs) rest')) P)
        by (apply cil_te_sim_seq; [apply cil_te_sim_id | apply IHs2; exact Hna]).
      destruct (Z.gtb tid 0 && is_nv_int_btype cty &&
                negb (cil_lval_reads_id (pos_of_z tid) lv') &&
                negb (cil_expr_reads_id (pos_of_z tid) rhs') &&
                negb (cil_stmt_reads_id (pos_of_z tid) rest) &&
                negb (cil_stmt_reads_id (pos_of_z tid) rest') &&
                negb (after (pos_of_z tid))) eqn:Eg; [|exact Hseq_keep].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[[[_ Hcty] Hnlv] Hnrhs] Hnr] Hnr'] Hna_t].
      apply negb_true_iff in Hnlv; apply negb_true_iff in Hnrhs;
      apply negb_true_iff in Hnr; apply negb_true_iff in Hnr'; apply negb_true_iff in Hna_t.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (Hseq_keep le1 le2 m tr le1' m' out Hx Hag) as [le2a [Hsa Haga]].
      simpl in Hsa; inv Hsa;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with Hs  : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sset _ _) _ _ _ _,
                          Hsq : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence _ _) _ _ _ _ |- _ =>
        inv Hs; inv Hsq;
        [|lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end] end.
      lazymatch goal with Hc  : Clight.eval_expr _ _ le2 ?m0 (Clight.Econst_int _ _) _,
                          Ha  : ClightBigstep.exec_stmt _ _ _ _ ?m0 (Clight.Sassign _ _) _ _ ?m1 _,
                          Hrt : ClightBigstep.exec_stmt _ _ _ _ ?m1 (cil_to_clight_stmt rest') ?t3 le2a m' out |- _ =>
        inv Hc; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        inv Ha;
        lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ ?m0 (cil_to_clight_expr (cil_lval_to_expr lv)) ?loc ?ofs ?bf,
                            Hrv : Clight.eval_expr _ _ _ ?m0 (cil_to_clight_expr rhs) ?vr,
                            Hca : Cop.sem_cast ?vr _ _ ?m0 = Some ?vc,
                            Has : Clight.assign_loc _ _ ?m0 ?loc ?ofs ?bf ?vc ?m1' |- _ =>
          assert (Hget : Maps.PTree.get (pos_of_z tid) (Maps.PTree.set (pos_of_z tid) (Vint (Int.repr v)) le2) = Some (Vint (Int.repr v)))
            by (rewrite Maps.PTree.gss; reflexivity);
          destruct (cil_exec_stmt_te_agree fe ge e rest' (Maps.PTree.set (pos_of_z tid) (Vint (Int.repr v)) le2) le2 m1' t3 le2a m' out Hrt
                      (fun id => id <> pos_of_z tid)
                      (fun id Hid Heq => match eq_ind id (fun x => cil_stmt_reads_id x rest' = true) Hid (pos_of_z tid) Heq with Hq =>
                         eq_ind true (fun b => if b then True else False) I false (eq_trans (eq_sym Hq) Hnr') end)
                      (fun id Hid => Maps.PTree.gso _ _ Hid)) as [le2' [Hrst Hag2]];
          exists le2'; split;
          [ rewrite !E0_left; rewrite <- (E0_left t3); cbn [cil_to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1;
            [ eapply ClightBigstep.exec_Sassign;
              [ unfold lv'; rewrite subst_cil_const_lval_to_expr;
                eapply (proj2 (subst_cil_const_expr_eval ge e m0 _ le2 tid v cty Hcty Hget (cil_lval_to_expr lv)
                  (eq_trans (f_equal (cil_expr_reads_id (pos_of_z tid)) (eq_sym (subst_cil_const_lval_to_expr tid v cty lv)))
                    (eq_trans (cil_lval_reads_id_to_expr (pos_of_z tid) lv') Hnlv))
                  (fun id _ Hne => Maps.PTree.gso _ _ Hne)));
                exact Hlv
              | eapply (proj1 (subst_cil_const_expr_eval ge e m0 _ le2 tid v cty Hcty Hget rhs Hnrhs
                  (fun id _ Hne => Maps.PTree.gso _ _ Hne)));
                exact Hrv
              | unfold lv', rhs'; rewrite subst_cil_const_lval_to_expr, !cil_to_clight_expr_typeof, !subst_cil_const_expr_typeof in *; exact Hca
              | unfold lv'; rewrite subst_cil_const_lval_to_expr, !cil_to_clight_expr_typeof, !subst_cil_const_expr_typeof in *; exact Has ]
            | exact Hrst ]
          | eapply te_agree_on_trans; [exact Haga | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp Heq; subst; exact (Hna _ Hna_t Hp)] ] end end.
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

Lemma norm_tierc3_const_temp_inline_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le2', ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc3_const_temp_inline_cil s)) tr le2' m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierc3_const_temp_aux_sound fe ge e s (fun _ => false) (fun _ => False) (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _)) as [le2' [H2 _]]; exists le2'; exact H2.
Qed.

(* ========================================================================= *)
(* 2. Clight negated-condition branch flip: KSIf (!c) t f -> KSIf c f t      *)
(*    (matches CIL mk_if_notbool_cil, unlocks oscs_chrony/array.c)           *)
(* ========================================================================= *)

Fixpoint norm_tierc3_if_notbool_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq a b => KSSeq (norm_tierc3_if_notbool_clight a) (norm_tierc3_if_notbool_clight b)
  | KSIf (KEUnop BNotbool c (BTint BI32 BSigned false)) t f =>
      KSIf c (norm_tierc3_if_notbool_clight f) (norm_tierc3_if_notbool_clight t)
  | KSIf c t f => KSIf c (norm_tierc3_if_notbool_clight t) (norm_tierc3_if_notbool_clight f)
  | KSLoop b i => KSLoop (norm_tierc3_if_notbool_clight b) (norm_tierc3_if_notbool_clight i)
  | KSSwitch c cs =>
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc3_if_notbool_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc3_if_notbool_clight b)
  | other => other
  end.

Lemma norm_tierc3_if_notbool_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc3_if_notbool_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc3_if_notbool_clight] in *; try exact Hx.
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - destruct c as [| | | | | | | |op c0 ty| | | | |];
      try (simpl in Hx |- *; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption).
    destruct op;
      try (simpl in Hx |- *; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption).
    destruct ty as [|[] [] [|]| | | | | | |];
      try (simpl in Hx |- *; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption).
    simpl in Hx |- *; inv Hx;
      lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (to_clight_expr c0) ?v1,
                          Hbv : Cop.bool_val ?v1 _ m = Some ?b,
                          Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
        eapply ClightBigstep.exec_Sifthenelse with (b := negb b);
        [ eapply Clight.eval_Eunop; [exact Hev | cbn [to_clight_unop Cop.sem_unary_operation]; unfold Cop.sem_notbool; rewrite Hbv; reflexivity]
        | destruct b; reflexivity
        | destruct b; [apply IHs2 | apply IHs1]; exact Hbr ] end.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 3. CIL nested ternary temp-to-temp lifting (unlocks libyaml/writer.c)     *)
(* ========================================================================= *)

Fixpoint push_temp_set_cil (tid : Z) (ty1 : btype) (dst : Z) (s : cil_stmt) : option cil_stmt :=
  match s with
  | CSSetTemp t rhs =>
      if Pos.eqb (pos_of_z t) (pos_of_z tid) && btype_eqb (cil_typeof rhs) ty1 &&
         negb (cil_expr_reads_id (pos_of_z tid) rhs) then
        Some (CSSetTemp dst rhs)
      else None
  | CSSeq (CSSetTemp t rhs) rest =>
      if negb (Pos.eqb (pos_of_z t) (pos_of_z tid)) &&
         negb (Pos.eqb (pos_of_z t) (pos_of_z dst)) &&
         negb (cil_expr_reads_id (pos_of_z tid) rhs) then
        match push_temp_set_cil tid ty1 dst rest with
        | Some rest' => Some (CSSeq (CSSetTemp t rhs) rest')
        | None => None
        end
      else None
  | CSIf c t f =>
      if negb (cil_expr_reads_id (pos_of_z tid) c) then
        match push_temp_set_cil tid ty1 dst t, push_temp_set_cil tid ty1 dst f with
        | Some t', Some f' => Some (CSIf c t' f')
        | _, _ => None
        end
      else None
  | _ => None
  end.

Fixpoint norm_tierc3_nested_ternary_aux (after : ident -> bool) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq (CSIf c t f) (CSSetTemp dst (CETemp tid ty1)) =>
      let la_if := fun id => Pos.eqb id (pos_of_z tid) || after id in
      let t' := norm_tierc3_nested_ternary_aux la_if t in
      let f' := norm_tierc3_nested_ternary_aux la_if f in
      if Z.gtb tid 0 && Z.gtb dst 0 && negb (Pos.eqb (pos_of_z dst) (pos_of_z tid)) &&
         negb (after (pos_of_z tid)) then
        match push_temp_set_cil tid ty1 dst (CSIf c t' f') with
        | Some pushed => pushed
        | None => CSSeq (CSIf c t' f') (CSSetTemp dst (CETemp tid ty1))
        end
      else CSSeq (CSIf c t' f') (CSSetTemp dst (CETemp tid ty1))
  | CSSeq (CSIf c t f) (CSSeq (CSSetTemp dst (CETemp tid ty1)) rest) =>
      let rest' := norm_tierc3_nested_ternary_aux after rest in
      let la_if := fun id => Pos.eqb id (pos_of_z tid) || cil_stmt_reads_id id rest || after id in
      let t' := norm_tierc3_nested_ternary_aux la_if t in
      let f' := norm_tierc3_nested_ternary_aux la_if f in
      if Z.gtb tid 0 && Z.gtb dst 0 && negb (Pos.eqb (pos_of_z dst) (pos_of_z tid)) &&
         negb (cil_stmt_reads_id (pos_of_z tid) rest) &&
         negb (cil_stmt_reads_id (pos_of_z tid) rest') &&
         negb (after (pos_of_z tid)) then
        match push_temp_set_cil tid ty1 dst (CSIf c t' f') with
        | Some pushed => CSSeq pushed rest'
        | None => CSSeq (CSIf c t' f') (CSSeq (CSSetTemp dst (CETemp tid ty1)) rest')
        end
      else CSSeq (CSIf c t' f') (CSSeq (CSSetTemp dst (CETemp tid ty1)) rest')
  | CSSeq a b =>
      let b' := norm_tierc3_nested_ternary_aux after b in
      let la := fun id => cil_stmt_reads_id id b || after id in
      CSSeq (norm_tierc3_nested_ternary_aux la a) b'
  | CSIf c t f => CSIf c (norm_tierc3_nested_ternary_aux after t) (norm_tierc3_nested_ternary_aux after f)
  | CSLoop b i =>
      let la := fun id => cil_stmt_reads_id id b || cil_stmt_reads_id id i || after id in
      CSLoop (norm_tierc3_nested_ternary_aux la b) (norm_tierc3_nested_ternary_aux la i)
  | CSSwitch c cs =>
      let la := fun id => cil_cases_reads_id id cs || after id in
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc3_nested_ternary_aux la b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc3_nested_ternary_aux after b)
  | other => other
  end.

Definition norm_tierc3_nested_ternary_cil (s : cil_stmt) : cil_stmt :=
  norm_tierc3_nested_ternary_aux (fun _ => false) s.

Lemma push_temp_set_cil_always_normal : forall tid ty1 dst s pushed fe ge eenv le m tr le' m' out,
  push_temp_set_cil tid ty1 dst s = Some pushed ->
  ClightBigstep.exec_stmt fe ge eenv le m (cil_to_clight_stmt s) tr le' m' out ->
  out = ClightBigstep.Out_normal.
Proof.
  intros tid ty1 dst s; induction s; intros pushed fe ge eenv le m tr le' m' out Hp Hx; simpl in Hp; try discriminate.
  - inv Hx; reflexivity.
  - destruct s1 as [| |t rhs| | | | | | | | | | | | | |]; try discriminate.
    destruct (negb (Pos.eqb (pos_of_z t) (pos_of_z tid)) && negb (Pos.eqb (pos_of_z t) (pos_of_z dst)) && negb (cil_expr_reads_id (pos_of_z tid) rhs)); [|discriminate].
    destruct (push_temp_set_cil tid ty1 dst s2) as [b'|] eqn:Ep; [|discriminate]; inv Hp.
    simpl in Hx; inv Hx;
      [eapply IHs2; [reflexivity | eassumption]
      |lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
  - destruct (negb (cil_expr_reads_id (pos_of_z tid) cond)); [|discriminate].
    destruct (push_temp_set_cil tid ty1 dst s1) as [t'|] eqn:E1; [|discriminate].
    destruct (push_temp_set_cil tid ty1 dst s2) as [f'|] eqn:E2; [|discriminate]; inv Hp.
    simpl in Hx; inv Hx; destruct b; [eapply IHs1; [reflexivity | eassumption] | eapply IHs2; [reflexivity | eassumption]].
Qed.

Lemma push_temp_set_cil_sound : forall tid ty1 dst s pushed fe ge eenv le1 le2 m tr le1' m' out P,
  push_temp_set_cil tid ty1 dst s = Some pushed ->
  pos_of_z dst <> pos_of_z tid ->
  ~ P (pos_of_z tid) ->
  (forall id, cil_stmt_reads_id id s = true -> id <> pos_of_z tid -> P id) ->
  te_agree_on P le1 le2 ->
  ClightBigstep.exec_stmt fe ge eenv le1 m (cil_to_clight_stmt (CSSeq s (CSSetTemp dst (CETemp tid ty1)))) tr le1' m' out ->
  exists le2',
    ClightBigstep.exec_stmt fe ge eenv le2 m (cil_to_clight_stmt pushed) tr le2' m' out /\
    te_agree_on P le1' le2'.
Proof.
  intros tid ty1 dst s; induction s; intros pushed fe ge eenv le1 le2 m tr le1' m' out P Hp Hdst HnotP Hrd Hag Hx;
    simpl in Hp; try discriminate.
  - destruct (Pos.eqb (pos_of_z tid0) (pos_of_z tid) && btype_eqb (cil_typeof rhs) ty1 && negb (cil_expr_reads_id (pos_of_z tid) rhs)) eqn:Eg; [|discriminate].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[Ht Hty] Hnr]; apply Pos.eqb_eq in Ht; apply btype_eqb_eq in Hty; apply negb_true_iff in Hnr; inv Hp.
    simpl in Hx; inv Hx; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with Hs1 : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sset _ _) _ _ _ _,
                        Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv Hs1; inv Hs2 end.
    lazymatch goal with Hev : Clight.eval_expr _ _ le1 ?m0 (cil_to_clight_expr rhs) ?v0,
                        Hrv : Clight.eval_expr _ _ _ ?m0 (Clight.Etempvar _ _) ?v2 |- _ =>
      inv Hrv; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite Ht, Maps.PTree.gss in *; lazymatch goal with Hq : Some v0 = Some v2 |- _ => inv Hq end;
      exists (Maps.PTree.set (pos_of_z dst) v2 le2); split;
      [ rewrite E0_left; eapply ClightBigstep.exec_Sset;
        eapply (proj1 (cil_eval_expr_te_agree ge eenv m0 le1 le2)); [exact Hev | reflexivity | intros id Hid; apply Hag, Hrd; [exact Hid | intro Heq; subst; congruence]]
      | intros id Hp; destruct (Pos.eq_dec id (pos_of_z dst)) as [->|Hnd];
        [ rewrite !Maps.PTree.gss; reflexivity
        | rewrite !Maps.PTree.gso; [apply Hag; exact Hp | exact Hnd | intro Heq; subst; exact (HnotP Hp) | exact Hnd] ] ] end.
  - destruct s1 as [| |t rhs| | | | | | | | | | | | | |]; try discriminate.
    destruct (negb (Pos.eqb (pos_of_z t) (pos_of_z tid)) && negb (Pos.eqb (pos_of_z t) (pos_of_z dst)) && negb (cil_expr_reads_id (pos_of_z tid) rhs)) eqn:Eg; [|discriminate].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[Hnt Hnd] Hnr];
      apply negb_true_iff in Hnt; apply Pos.eqb_neq in Hnt; apply negb_true_iff in Hnd; apply Pos.eqb_neq in Hnd; apply negb_true_iff in Hnr.
    destruct (push_temp_set_cil tid ty1 dst s2) as [b'|] eqn:Eb; [|discriminate]; inv Hp.
    simpl in Hx; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence _ _) _ _ _ _ |- _ =>
          pose proof (push_temp_set_cil_always_normal tid ty1 dst (CSSeq (CSSetTemp t rhs) s2) (CSSeq (CSSetTemp t rhs) b') fe ge eenv le1 m tr le1' m' out
            ltac:(simpl; rewrite (proj2 (Pos.eqb_neq _ _) Hnt), (proj2 (Pos.eqb_neq _ _) Hnd), Hnr, Eb; reflexivity) H); contradiction end].
    lazymatch goal with Hseq : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Ssequence _ _) _ _ _ _,
                        Hst  : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) ?tst _ _ _ |- _ =>
      inv Hseq; [|lazymatch goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
      lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sset _ _) _ _ _ _,
                          Hs2  : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s2) ?ts2 _ _ _ |- _ =>
        inv Hset;
        lazymatch goal with Hev : Clight.eval_expr _ _ le1 ?m0 (cil_to_clight_expr rhs) ?v0 |- _ =>
          assert (Hseq2 : ClightBigstep.exec_stmt fe ge eenv (Maps.PTree.set (pos_of_z t) v0 le1) m0
                    (cil_to_clight_stmt (CSSeq s2 (CSSetTemp dst (CETemp tid ty1)))) (ts2 ** tst) le1' m' out)
            by (simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hs2 | exact Hst]);
          destruct (IHs2 b' fe ge eenv (Maps.PTree.set (pos_of_z t) v0 le1) (Maps.PTree.set (pos_of_z t) v0 le2) m0 (ts2 ** tst) le1' m' out P eq_refl Hdst HnotP
                      (fun id Hid Hneq => Hrd id (orb_r _ _ Hid) Hneq) (te_agree_on_set_same _ _ _ _ _ Hag) Hseq2) as [le2' [Hb' Hag']];
          exists le2'; split; [|exact Hag'];
          cbn [cil_to_clight_stmt]; rewrite !E0_left; rewrite <- (E0_left (ts2 ** tst)); eapply ClightBigstep.exec_Sseq_1;
            [eapply ClightBigstep.exec_Sset; eapply (proj1 (cil_eval_expr_te_agree ge eenv m0 le1 le2));
              [exact Hev | reflexivity | intros id Hid; apply Hag, Hrd; [simpl; rewrite Hid; reflexivity | intro Heq; subst; congruence]]
            |exact Hb'] end end end.
  - destruct (negb (cil_expr_reads_id (pos_of_z tid) cond)) eqn:Hnc; [|discriminate]; apply negb_true_iff in Hnc.
    destruct (push_temp_set_cil tid ty1 dst s1) as [t'|] eqn:Et; [|discriminate].
    destruct (push_temp_set_cil tid ty1 dst s2) as [f'|] eqn:Ef; [|discriminate]; inv Hp.
    simpl in Hx; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
          pose proof (push_temp_set_cil_always_normal tid ty1 dst (CSIf cond s1 s2) (CSIf cond t' f') fe ge eenv le1 m tr le1' m' out
            ltac:(simpl; rewrite Hnc, Et, Ef; reflexivity) H); contradiction end].
    lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sifthenelse _ _ _) _ _ _ _,
                        Hst : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) ?tst _ _ _ |- _ =>
      inv Hif;
      lazymatch goal with Hec : Clight.eval_expr _ _ le1 ?m0 (cil_to_clight_expr cond) ?vc,
                          Htb : Cop.bool_val ?vc _ ?m0 = Some ?b,
                          Hbr : ClightBigstep.exec_stmt _ _ _ le1 ?m0 (if ?b then _ else _) ?tbr _ _ _ |- _ =>
        destruct b;
        [assert (Hseq1 : ClightBigstep.exec_stmt fe ge eenv le1 m0 (cil_to_clight_stmt (CSSeq s1 (CSSetTemp dst (CETemp tid ty1)))) (tbr ** tst) le1' m' out)
           by (simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hbr | exact Hst]);
         destruct (IHs1 t' fe ge eenv le1 le2 m0 (tbr ** tst) le1' m' out P eq_refl Hdst HnotP
                     (fun id Hid Hneq => Hrd id (orb_l _ _ (orb_r _ _ Hid)) Hneq) Hag Hseq1) as [le2' [Ht' Hag']];
         exists le2'; split; [|exact Hag'];
         eapply ClightBigstep.exec_Sifthenelse with (b := true);
           [eapply (proj1 (cil_eval_expr_te_agree ge eenv m0 le1 le2)); [exact Hec | reflexivity | intros id Hid; apply Hag, Hrd; [simpl; rewrite Hid; reflexivity | intro Heq; subst; congruence]]
           |exact Htb | exact Ht']
        |assert (Hseq2 : ClightBigstep.exec_stmt fe ge eenv le1 m0 (cil_to_clight_stmt (CSSeq s2 (CSSetTemp dst (CETemp tid ty1)))) (tbr ** tst) le1' m' out)
           by (simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hbr | exact Hst]);
         destruct (IHs2 f' fe ge eenv le1 le2 m0 (tbr ** tst) le1' m' out P eq_refl Hdst HnotP
                     (fun id Hid Hneq => Hrd id (orb_r _ _ Hid) Hneq) Hag Hseq2) as [le2' [Hf' Hag']];
         exists le2'; split; [|exact Hag'];
         eapply ClightBigstep.exec_Sifthenelse with (b := false);
           [eapply (proj1 (cil_eval_expr_te_agree ge eenv m0 le1 le2)); [exact Hec | reflexivity | intros id Hid; apply Hag, Hrd; [simpl; rewrite Hid; reflexivity | intro Heq; subst; congruence]]
           |exact Htb | exact Hf']] end end.
Qed.

Lemma norm_tierc3_nested_ternary_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  cil_te_sim fe ge e s (norm_tierc3_nested_ternary_aux after s) P.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full; intros after P Hna;
    cbn [norm_tierc3_nested_ternary_aux]; try apply cil_te_sim_id.
  - assert (Hgen :
      let b' := norm_tierc3_nested_ternary_aux after s2 in
      let la := fun id => cil_stmt_reads_id id s2 || after id in
      cil_te_sim fe ge e (CSSeq s1 s2) (CSSeq (norm_tierc3_nested_ternary_aux la s1) b') P)
      by (intros b' la; apply cil_te_sim_seq;
          [apply IHs1; intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha]; [congruence | exact (Hna id Ha Hp)]
          |apply IHs2; exact Hna]).
    destruct s1 as [| | | | | | |c t f| | | | | | | | |]; try exact Hgen.
    destruct s2 as [| |dst rhs| | | |s2a rest| | | | | | | | | |]; try exact Hgen.
    + destruct rhs as [| | | | |tid ty1| | | | | | | | | | |]; try exact Hgen.
      cbv zeta;
      set (la_if := fun id : positive => Pos.eqb id (pos_of_z tid) || after id);
      set (t' := norm_tierc3_nested_ternary_aux la_if t); set (f' := norm_tierc3_nested_ternary_aux la_if f).
      assert (Hif_sim : cil_te_sim fe ge e (CSIf c t f) (CSIf c t' f') (fun id => Pos.eqb (pos_of_z tid) id = true \/ P id))
        by (apply IHs1; intros id Hf [Ht|Hp]; unfold la_if in Hf; apply orb_false_iff in Hf as [H1 H2]; [rewrite Pos.eqb_sym in H1; congruence | exact (Hna id H2 Hp)]).
      assert (Hseq_if : cil_te_sim fe ge e (CSSeq (CSIf c t f) (CSSetTemp dst (CETemp tid ty1)))
                          (CSSeq (CSIf c t' f') (CSSetTemp dst (CETemp tid ty1))) P)
        by (apply cil_te_sim_seq; [simpl; exact Hif_sim | apply cil_te_sim_id]).
      destruct (Z.gtb tid 0 && Z.gtb dst 0 && negb (Pos.eqb (pos_of_z dst) (pos_of_z tid)) && negb (after (pos_of_z tid))) eqn:Hg0; [|exact Hseq_if].
      repeat rewrite andb_true_iff in Hg0; destruct Hg0 as [[[_ _] Hnd] Hna_t]; apply negb_true_iff in Hnd; apply Pos.eqb_neq in Hnd; apply negb_true_iff in Hna_t.
      destruct (push_temp_set_cil tid ty1 dst (CSIf c t' f')) as [pushed|] eqn:Ep; [|exact Hseq_if].
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (Hseq_if le1 le2 m tr le1' m' out Hx Hag) as [le2a [Hsa Haga]].
      destruct (push_temp_set_cil_sound tid ty1 dst (CSIf c t' f') pushed fe ge e le2 le2 m tr le2a m' out
                  (fun id => (cil_stmt_reads_id id (CSIf c t' f') = true /\ id <> pos_of_z tid) \/ P id)
                  Ep Hnd (fun H => match H with or_introl (conj _ Hne) => Hne eq_refl | or_intror Hp => Hna _ Hna_t Hp end)
                  (fun id Hid Hne => or_introl (conj Hid Hne)) (te_agree_on_refl _ _) Hsa) as [le2' [Hpu Hagp]].
      exists le2'; split; [exact Hpu | eapply te_agree_on_trans; [exact Haga | eapply te_agree_on_mono; [|exact Hagp]; intros id Hp; right; exact Hp]].
    + destruct s2a as [| |dst rhs| | | | | | | | | | | | | |]; try exact Hgen.
      destruct rhs as [| | | | |tid ty1| | | | | | | | | | |]; try exact Hgen.
      cbv zeta;
      set (rest' := norm_tierc3_nested_ternary_aux after rest);
      set (la_if := fun id : positive => Pos.eqb id (pos_of_z tid) || cil_stmt_reads_id id rest || after id);
      set (t' := norm_tierc3_nested_ternary_aux la_if t); set (f' := norm_tierc3_nested_ternary_aux la_if f).
      assert (Hif_sim : cil_te_sim fe ge e (CSIf c t f) (CSIf c t' f') (fun id => Pos.eqb (pos_of_z tid) id = true \/ cil_stmt_reads_id id rest = true \/ P id))
        by (apply IHs1; intros id Hf [Ht|[Hr|Hp]]; unfold la_if in Hf; apply orb_false_iff in Hf as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; [rewrite Pos.eqb_sym in H1; congruence | congruence | exact (Hna id H3 Hp)]).
      assert (Hseq_if : cil_te_sim fe ge e (CSSeq (CSIf c t f) (CSSeq (CSSetTemp dst (CETemp tid ty1)) rest))
                          (CSSeq (CSIf c t' f') (CSSeq (CSSetTemp dst (CETemp tid ty1)) rest')) P).
      { apply cil_te_sim_seq;
          [intros l1 l2 m0 t0 l1' m0' o0 H0 Hg;
           destruct (Hif_sim l1 l2 m0 t0 l1' m0' o0 H0
             (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hi => or_introl Hi | or_intror (or_introl Ht) => or_intror (or_introl (orb_l _ _ Ht)) | or_intror (or_intror (or_introl Hr)) => or_intror (or_introl (orb_r _ _ Hr)) | or_intror (or_intror (or_intror Hp)) => or_intror (or_intror Hp) end) Hg))
             as [l2' [Hif2 Hag2]];
           exists l2'; split; [exact Hif2 | eapply te_agree_on_mono; [|exact Hag2]; intros id [H12|Hp]; [simpl in H12; apply orb_true_iff in H12 as [Ht|Hr]; [left; exact Ht | right; left; exact Hr] | right; right; exact Hp]]
          |apply IHs2; exact Hna]. }
      destruct (Z.gtb tid 0 && Z.gtb dst 0 && negb (Pos.eqb (pos_of_z dst) (pos_of_z tid)) &&
                negb (cil_stmt_reads_id (pos_of_z tid) rest) && negb (cil_stmt_reads_id (pos_of_z tid) rest') &&
                negb (after (pos_of_z tid))) eqn:Hg0; [|exact Hseq_if].
      repeat rewrite andb_true_iff in Hg0; destruct Hg0 as [[[[[_ _] Hnd] Hnr] Hnr'] Hna_t];
        apply negb_true_iff in Hnd; apply Pos.eqb_neq in Hnd;
        apply negb_true_iff in Hnr; apply negb_true_iff in Hnr'; apply negb_true_iff in Hna_t.
      destruct (push_temp_set_cil tid ty1 dst (CSIf c t' f')) as [pushed|] eqn:Ep; [|exact Hseq_if].
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (Hseq_if le1 le2 m tr le1' m' out Hx Hag) as [le2a [Hsa Haga]].
      simpl in Hsa; inv Hsa;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
            pose proof (push_temp_set_cil_always_normal tid ty1 dst (CSIf c t' f') pushed fe ge e le2 m tr le2a m' out Ep H); contradiction end].
      lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sifthenelse _ _ _) ?t1 ?le0 ?m1 ClightBigstep.Out_normal,
                          Hsq : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1 (Clight.Ssequence _ _) _ le2a m' out |- _ =>
        inv Hsq; [|lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv Ha; contradiction end];
        lazymatch goal with Hst : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1 (Clight.Sset _ _) ?t2 ?le3 ?m2 ClightBigstep.Out_normal,
                            Hrt : ClightBigstep.exec_stmt _ _ _ ?le3 ?m2 (cil_to_clight_stmt rest') ?t3 le2a m' out |- _ =>
          assert (Hta : t2 = E0) by (inv Hst; reflexivity); subst t2;
          assert (Hseq_ia : ClightBigstep.exec_stmt fe ge e le2 m
            (cil_to_clight_stmt (CSSeq (CSIf c t' f') (CSSetTemp dst (CETemp tid ty1)))) (t1 ** E0) le3 m2 ClightBigstep.Out_normal)
            by (simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hif | exact Hst]);
          destruct (push_temp_set_cil_sound tid ty1 dst (CSIf c t' f') pushed fe ge e le2 le2 m (t1 ** E0) le3 m2 ClightBigstep.Out_normal
                      (fun id => id <> pos_of_z tid) Ep Hnd (fun H => H eq_refl)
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

Lemma norm_tierc3_nested_ternary_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le2', ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc3_nested_ternary_cil s)) tr le2' m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierc3_nested_ternary_aux_sound fe ge e s (fun _ => false) (fun _ => False) (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _)) as [le2' [H2 _]]; exists le2'; exact H2.
Qed.

(* ========================================================================= *)
(* 4. Clight pure i32 binop temp propagation across KSVolatileStore -> KSIf  *)
(*    (unlocks oscs_microstrain/ring_buffer.c ++buffer->position >= max)     *)
(* ========================================================================= *)

Fixpoint subst_clight_temp_expr (kid : Z) (rep : clight_expr) (e : clight_expr) : clight_expr :=
  match e with
  | KETemp t ty =>
      if Pos.eqb (pos_of_z t) (pos_of_z kid) && btype_eqb ty (clight_typeof rep) then rep else e
  | KEDeref a t => KEDeref (subst_clight_temp_expr kid rep a) t
  | KEAddrof a t => KEAddrof (subst_clight_temp_expr kid rep a) t
  | KEUnop op a t => KEUnop op (subst_clight_temp_expr kid rep a) t
  | KEBinop op a b t => KEBinop op (subst_clight_temp_expr kid rep a) (subst_clight_temp_expr kid rep b) t
  | KECast a t => KECast (subst_clight_temp_expr kid rep a) t
  | KEField a f t => KEField (subst_clight_temp_expr kid rep a) f t
  | other => other
  end.

Lemma subst_clight_temp_expr_typeof : forall kid rep e,
  clight_typeof (subst_clight_temp_expr kid rep e) = clight_typeof e.
Proof.
  intros kid rep; induction e; simpl; try reflexivity.
  destruct (Pos.eqb (pos_of_z tid) (pos_of_z kid) && btype_eqb ty (clight_typeof rep)) eqn:Eg; [|reflexivity].
  apply andb_true_iff in Eg as [_ Ht]; apply btype_eqb_eq in Ht; symmetry; exact Ht.
Qed.

Lemma sem_binop_i32_mem_indep : forall ce op v1 t1 v2 t2 m1 m2 v,
  is_pure_i32_binop op = true ->
  is_i32_int_btype_nv t1 = true ->
  is_i32_int_btype_nv t2 = true ->
  Cop.sem_binary_operation ce (to_clight_binop op) v1 (to_ctype t1) v2 (to_ctype t2) m1 = Some v ->
  Cop.sem_binary_operation ce (to_clight_binop op) v1 (to_ctype t1) v2 (to_ctype t2) m2 = Some v.
Proof.
  intros ce op v1 t1 v2 t2 m1 m2 v Hop Ht1 Ht2 H.
  assert (Hca : Cop.classify_add (to_ctype t1) (to_ctype t2) = Cop.add_default)
    by (destruct t1 as [|[] [] [|]| | | | | | |]; try discriminate; destruct t2 as [|[] [] [|]| | | | | | |]; try discriminate; reflexivity).
  assert (Hcs : Cop.classify_sub (to_ctype t1) (to_ctype t2) = Cop.sub_default)
    by (destruct t1 as [|[] [] [|]| | | | | | |]; try discriminate; destruct t2 as [|[] [] [|]| | | | | | |]; try discriminate; reflexivity).
  assert (Hcb : exists s, Cop.classify_binarith (to_ctype t1) (to_ctype t2) = Cop.bin_case_i s)
    by (destruct t1 as [|[] [] [|]| | | | | | |]; try discriminate; destruct t2 as [|[] [] [|]| | | | | | |]; try discriminate; eexists; reflexivity).
  assert (Hsh : exists s, Cop.classify_shift (to_ctype t1) (to_ctype t2) = Cop.shift_case_ii s)
    by (destruct t1 as [|[] [] [|]| | | | | | |]; try discriminate; destruct t2 as [|[] [] [|]| | | | | | |]; try discriminate; eexists; reflexivity).
  assert (Hcast_mi : forall vv t s, is_i32_int_btype_nv t = true ->
    Cop.sem_cast vv (to_ctype t) (Ctypes.Tint Ctypes.I32 s Ctypes.noattr) m1 =
    Cop.sem_cast vv (to_ctype t) (Ctypes.Tint Ctypes.I32 s Ctypes.noattr) m2)
    by (intros vv t s Ht; destruct t as [|[] [] [|]| | | | | | |]; try discriminate; unfold Cop.sem_cast; simpl; destruct vv; reflexivity).
  destruct Hcb as [sb Hcb]; destruct Hsh as [ss Hsh].
  destruct op; simpl in Hop; try discriminate;
    cbn [to_clight_binop] in H |- *;
    unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
           Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr,
           Cop.sem_binarith, Cop.sem_shift in H |- *;
    rewrite ?Hca, ?Hcs, ?Hcb, ?Hsh in H |- *;
    cbn [Cop.binarith_type] in H |- *;
    try (rewrite (Hcast_mi v1 t1 sb Ht1), (Hcast_mi v2 t2 sb Ht2) in H; exact H);
    exact H.
Qed.

Lemma subst_clight_temp_expr_eval : forall ge eenv m le1 le2 kid rep vrep,
  Maps.PTree.get (pos_of_z kid) le1 = Some vrep ->
  (forall vr, Clight.eval_expr ge eenv le2 m (to_clight_expr rep) vr -> vr = vrep) ->
  (forall loc ofs bf, ~ Clight.eval_lvalue ge eenv le2 m (to_clight_expr rep) loc ofs bf) ->
  forall e,
    sc_expr_reads_id (pos_of_z kid) (subst_clight_temp_expr kid rep e) = false ->
    (forall id, sc_expr_reads_id id e = true -> id <> pos_of_z kid -> Maps.PTree.get id le1 = Maps.PTree.get id le2) ->
    (forall val0, Clight.eval_expr ge eenv le2 m (to_clight_expr (subst_clight_temp_expr kid rep e)) val0 ->
       Clight.eval_expr ge eenv le1 m (to_clight_expr e) val0) /\
    (forall loc ofs bf, Clight.eval_lvalue ge eenv le2 m (to_clight_expr (subst_clight_temp_expr kid rep e)) loc ofs bf ->
       Clight.eval_lvalue ge eenv le1 m (to_clight_expr e) loc ofs bf).
Proof.
  intros ge eenv m le1 le2 kid rep vrep Hget Hrep Hnlv e; induction e; intros Hnr Hag; split; intros;
    try solve [simpl in H |- *; inv H; try constructor; match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  - simpl in H |- *; inv H;
      lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Evar _ _) _ _ _ |- _ => inv Hl;
        [eapply Clight.eval_Elvalue; [eapply Clight.eval_Evar_local; eassumption | eassumption]
        |eapply Clight.eval_Elvalue; [eapply Clight.eval_Evar_global; eassumption | eassumption]] end.
  - simpl in H |- *; inv H; [eapply Clight.eval_Evar_local; eassumption | eapply Clight.eval_Evar_global; eassumption].
  - simpl in H, Hnr |- *; destruct (Pos.eqb (pos_of_z tid) (pos_of_z kid) && btype_eqb ty (clight_typeof rep)) eqn:Eg.
    + apply andb_true_iff in Eg as [Ht _]; apply Pos.eqb_eq in Ht.
      rewrite (Hrep _ H); apply Clight.eval_Etempvar; rewrite Ht; exact Hget.
    + simpl in Hnr; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      apply Clight.eval_Etempvar; rewrite Hag; [eassumption | simpl; rewrite Pos.eqb_refl; reflexivity | intro Heq; rewrite Heq, Pos.eqb_refl in Hnr; discriminate].
  - simpl in H |- *; destruct (Pos.eqb (pos_of_z tid) (pos_of_z kid) && btype_eqb ty (clight_typeof rep)); [exfalso; exact (Hnlv _ _ _ H) | inv H].
  - simpl in H, Hnr |- *; inv H; destruct (IHe Hnr Hag) as [IHev _];
      lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _ |- _ => inv Hl end;
      eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; eassumption | eassumption].
  - simpl in H, Hnr |- *; inv H; destruct (IHe Hnr Hag) as [IHev _]; eapply Clight.eval_Ederef; apply IHev; eassumption.
  - simpl in H, Hnr |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      destruct (IHe Hnr Hag) as [_ IHlv]; eapply Clight.eval_Eaddrof; apply IHlv; eassumption.
  - simpl in H, Hnr |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      destruct (IHe Hnr Hag) as [IHev _]; eapply Clight.eval_Eunop;
      [apply IHev; eassumption | rewrite !to_clight_expr_typeof, subst_clight_temp_expr_typeof in *; eassumption].
  - simpl in H, Hnr |- *; apply orb_false_iff in Hnr as [Hnr1 Hnr2];
      inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      destruct (IHe1 Hnr1 (fun id Hid Hne => Hag id (orb_l _ _ Hid) Hne)) as [IHev1 _];
      destruct (IHe2 Hnr2 (fun id Hid Hne => Hag id (orb_r _ _ Hid) Hne)) as [IHev2 _];
      eapply Clight.eval_Ebinop; [apply IHev1; eassumption | apply IHev2; eassumption | rewrite !to_clight_expr_typeof, !subst_clight_temp_expr_typeof in *; eassumption].
  - simpl in H, Hnr |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      destruct (IHe Hnr Hag) as [IHev _]; eapply Clight.eval_Ecast;
      [apply IHev; eassumption | rewrite !to_clight_expr_typeof, subst_clight_temp_expr_typeof in *; eassumption].
  - simpl in H, Hnr |- *; inv H; destruct (IHe Hnr Hag) as [IHev _];
      eapply Clight.eval_Elvalue; [|eassumption];
      lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Efield _ _ _) _ _ _ |- _ => inv Hl end;
      [eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, subst_clight_temp_expr_typeof in *; eassumption | eassumption | eassumption]
      |eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, subst_clight_temp_expr_typeof in *; eassumption | eassumption | eassumption]].
  - simpl in H, Hnr |- *; inv H; destruct (IHe Hnr Hag) as [IHev _];
      [eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, subst_clight_temp_expr_typeof in *; eassumption | eassumption | eassumption]
      |eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite !to_clight_expr_typeof, subst_clight_temp_expr_typeof in *; eassumption | eassumption | eassumption]].
Qed.

Lemma subst_clight_temp_expr_reads : forall kid rep e id0,
  sc_expr_reads_id id0 (subst_clight_temp_expr kid rep e) = true ->
  sc_expr_reads_id id0 e = true \/ sc_expr_reads_id id0 rep = true.
Proof.
  intros kid rep e; induction e; intros id0 Hr; simpl in Hr |- *; try (left; exact Hr).
  - destruct (Pos.eqb (pos_of_z tid) (pos_of_z kid) && btype_eqb ty (clight_typeof rep)); [right; exact Hr | left; exact Hr].
  - apply IHe; exact Hr.
  - apply IHe; exact Hr.
  - apply IHe; exact Hr.
  - apply orb_true_iff in Hr as [H1|H2];
      [destruct (IHe1 id0 H1) as [A|B]; [left; rewrite A; reflexivity | right; exact B]
      |destruct (IHe2 id0 H2) as [A|B]; [left; rewrite A, orb_true_r; reflexivity | right; exact B]].
  - apply IHe; exact Hr.
  - apply IHe; exact Hr.
Qed.

Lemma subst_clight_temp_expr_reads_other : forall kid rep e id0,
  id0 <> pos_of_z kid ->
  sc_expr_reads_id id0 e = true ->
  sc_expr_reads_id id0 (subst_clight_temp_expr kid rep e) = true.
Proof.
  intros kid rep e; induction e; intros id0 Hne Hr; simpl in Hr |- *; try exact Hr.
  - apply Pos.eqb_eq in Hr; subst id0.
    destruct (Pos.eqb (pos_of_z tid) (pos_of_z kid) && btype_eqb ty (clight_typeof rep)) eqn:Eg.
    + apply andb_true_iff in Eg as [Ht _]; apply Pos.eqb_eq in Ht; contradiction.
    + simpl; rewrite Pos.eqb_refl; reflexivity.
  - apply IHe; assumption.
  - apply IHe; assumption.
  - apply IHe; assumption.
  - apply orb_true_iff in Hr as [H1|H2];
      [rewrite (IHe1 id0 Hne H1); reflexivity | rewrite (IHe2 id0 Hne H2), orb_true_r; reflexivity].
  - apply IHe; assumption.
  - apply IHe; assumption.
Qed.

Definition try_vstore_prop_seq (after : ident -> bool) (a b : clight_stmt) : clight_stmt :=
  match a, b with
  | KSSet kid (KEBinop op (KETemp t1 t1ty) (KEConstInt k kty) rty as rep),
    KSSeq (KSVolatileStore addr (KETemp kid' rty') vty) (KSIf c bt bf) =>
      let c' := subst_clight_temp_expr kid rep c in
      if Z.gtb kid 0 && Pos.eqb (pos_of_z kid) (pos_of_z kid') &&
         negb (Pos.eqb (pos_of_z t1) (pos_of_z kid)) &&
         is_pure_i32_binop op && is_i32_int_btype_nv t1ty && is_i32_int_btype_nv kty &&
         btype_eqb rty rty' && negb (btype_volatile rty) &&
         negb (sc_expr_reads_id (pos_of_z kid) addr) &&
         negb (sc_expr_reads_id (pos_of_z kid) c') &&
         negb (sc_stmt_reads_id (pos_of_z kid) bt) &&
         negb (sc_stmt_reads_id (pos_of_z kid) bf) &&
         negb (after (pos_of_z kid)) then
        KSSeq (KSVolatileStore addr rep vty) (KSIf c' bt bf)
      else KSSeq a b
  | KSSet kid (KEBinop op (KETemp t1 t1ty) (KEConstInt k kty) rty as rep),
    KSSeq (KSVolatileStore addr (KETemp kid' rty') vty) (KSSeq (KSIf c bt bf) rest) =>
      let c' := subst_clight_temp_expr kid rep c in
      if Z.gtb kid 0 && Pos.eqb (pos_of_z kid) (pos_of_z kid') &&
         negb (Pos.eqb (pos_of_z t1) (pos_of_z kid)) &&
         is_pure_i32_binop op && is_i32_int_btype_nv t1ty && is_i32_int_btype_nv kty &&
         btype_eqb rty rty' && negb (btype_volatile rty) &&
         negb (sc_expr_reads_id (pos_of_z kid) addr) &&
         negb (sc_expr_reads_id (pos_of_z kid) c') &&
         negb (sc_stmt_reads_id (pos_of_z kid) bt) &&
         negb (sc_stmt_reads_id (pos_of_z kid) bf) &&
         negb (sc_stmt_reads_id (pos_of_z kid) rest) &&
         negb (after (pos_of_z kid)) then
        KSSeq (KSVolatileStore addr rep vty) (KSSeq (KSIf c' bt bf) rest)
      else KSSeq a b
  | _, _ => KSSeq a b
  end.

Fixpoint norm_tierc3_vstore_prop_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq a b =>
      let b' := norm_tierc3_vstore_prop_aux after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      let a' := norm_tierc3_vstore_prop_aux la a in
      try_vstore_prop_seq after a' b'
  | KSIf c t f => KSIf c (norm_tierc3_vstore_prop_aux after t) (norm_tierc3_vstore_prop_aux after f)
  | KSLoop b i =>
      let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
      KSLoop (norm_tierc3_vstore_prop_aux la b) (norm_tierc3_vstore_prop_aux la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc3_vstore_prop_aux la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc3_vstore_prop_aux after b)
  | other => other
  end.

Definition norm_tierc3_vstore_temp_prop_clight (s : clight_stmt) : clight_stmt :=
  norm_tierc3_vstore_prop_aux (fun _ => false) s.

Lemma try_vstore_prop_seq_reads_sub : forall after a b id,
  sc_stmt_reads_id id (try_vstore_prop_seq after a b) = true ->
  sc_stmt_reads_id id (KSSeq a b) = true.
Proof.
  intros after a b id Hr; unfold try_vstore_prop_seq in Hr.
  destruct a as [| |kid sub| | | | | | | | | | | | |]; try exact Hr.
  destruct sub as [| | | | | | | | |op x y rty| | | |]; try exact Hr.
  destruct x as [| | | | |t1 t1ty| | | | | | | |]; try exact Hr.
  destruct y as [k kty| | | | | | | | | | | | |]; try exact Hr.
  destruct b as [| | | | | |b1 b2| | | | | | | | |]; try exact Hr.
  destruct b1 as [| | | | |addr val vty| | | | | | | | | |]; try exact Hr.
  destruct val as [| | | | |kid' rty'| | | | | | | |]; try exact Hr.
  destruct b2 as [| | | | | |b2a rest|c bt bf| | | | | | | |]; try exact Hr.
  - destruct b2a as [| | | | | | |c bt bf| | | | | | | |]; try exact Hr.
    cbv zeta in Hr.
    destruct (Z.gtb kid 0 && Pos.eqb (pos_of_z kid) (pos_of_z kid') &&
              negb (Pos.eqb (pos_of_z t1) (pos_of_z kid)) &&
              is_pure_i32_binop op && is_i32_int_btype_nv t1ty && is_i32_int_btype_nv kty &&
              btype_eqb rty rty' && negb (btype_volatile rty) &&
              negb (sc_expr_reads_id (pos_of_z kid) addr) &&
              negb (sc_expr_reads_id (pos_of_z kid) (subst_clight_temp_expr kid (KEBinop op (KETemp t1 t1ty) (KEConstInt k kty) rty) c)) &&
              negb (sc_stmt_reads_id (pos_of_z kid) bt) &&
              negb (sc_stmt_reads_id (pos_of_z kid) bf) &&
              negb (sc_stmt_reads_id (pos_of_z kid) rest) &&
              negb (after (pos_of_z kid))); [|exact Hr].
    simpl in Hr |- *; repeat rewrite orb_true_iff in *;
    destruct Hr as [[Ha|[Ht1|Hf]]|[[[Hc|Hbt]|Hbf]|Hrst]]; try discriminate;
      try tauto.
    destruct (subst_clight_temp_expr_reads _ _ _ _ Hc) as [H0|H1]; [tauto | simpl in H1; rewrite !orb_true_iff in H1; tauto].
  - cbv zeta in Hr.
    destruct (Z.gtb kid 0 && Pos.eqb (pos_of_z kid) (pos_of_z kid') &&
              negb (Pos.eqb (pos_of_z t1) (pos_of_z kid)) &&
              is_pure_i32_binop op && is_i32_int_btype_nv t1ty && is_i32_int_btype_nv kty &&
              btype_eqb rty rty' && negb (btype_volatile rty) &&
              negb (sc_expr_reads_id (pos_of_z kid) addr) &&
              negb (sc_expr_reads_id (pos_of_z kid) (subst_clight_temp_expr kid (KEBinop op (KETemp t1 t1ty) (KEConstInt k kty) rty) c)) &&
              negb (sc_stmt_reads_id (pos_of_z kid) bt) &&
              negb (sc_stmt_reads_id (pos_of_z kid) bf) &&
              negb (after (pos_of_z kid))); [|exact Hr].
    simpl in Hr |- *; repeat rewrite orb_true_iff in *;
    destruct Hr as [[Ha|[Ht1|Hf]]|[[Hc|Hbt]|Hbf]]; try discriminate;
      try tauto.
    destruct (subst_clight_temp_expr_reads _ _ _ _ Hc) as [H0|H1]; [tauto | simpl in H1; rewrite !orb_true_iff in H1; tauto].
Qed.

Lemma norm_tierc3_vstore_prop_reads_sub : forall s after id,
  sc_stmt_reads_id id (norm_tierc3_vstore_prop_aux after s) = true ->
  sc_stmt_reads_id id s = true.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros after id Hr;
    cbn [norm_tierc3_vstore_prop_aux] in Hr; try exact Hr.
  - apply try_vstore_prop_seq_reads_sub in Hr; simpl in Hr |- *.
    apply orb_true_iff in Hr as [H1|H2];
      [rewrite (IHs1 _ _ H1); reflexivity | rewrite (IHs2 _ _ H2), orb_true_r; reflexivity].
  - simpl in Hr |- *; repeat rewrite orb_true_iff in Hr |- *.
    destruct Hr as [[Hc|Ht]|Hf];
      [left; left; exact Hc | left; right; apply IHs1 in Ht; exact Ht | right; apply IHs2 in Hf; exact Hf].
  - simpl in Hr |- *; apply orb_true_iff in Hr as [H1|H2];
      [rewrite (IHs1 _ _ H1); reflexivity | rewrite (IHs2 _ _ H2), orb_true_r; reflexivity].
  - cbn [sc_stmt_reads_id] in Hr |- *; apply orb_true_iff in Hr as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    rewrite orb_true_iff; right;
    set (la := fun id0 : ident => sc_cases_reads_id id0 cases || after id0);
    change (fun id0 : ident => sc_cases_reads_id id0 cases || after id0) with la in Hcs;
    clearbody la;
    lazymatch goal with Hca : clight_cases_all _ cases |- _ =>
      clear - Hca Hcs; induction cases as [|[k b0] tl IHc]; simpl in Hcs |- *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [H1|H2];
      [rewrite (Hb la id H1); reflexivity | rewrite (IHc Htl H2), orb_true_r; reflexivity] end.
  - apply IHs in Hr; exact Hr.
Qed.

Lemma clight_te_sim_trans : forall fe ge e s1 s2 s3 P,
  clight_te_sim fe ge e s1 s2 P ->
  clight_te_sim fe ge e s2 s3 P ->
  clight_te_sim fe ge e s1 s3 P.
Proof.
  intros fe ge e s1 s2 s3 P H1 H2 le1 le2 m tr le1' m' out Hx Hag.
  destruct (H1 le1 le2 m tr le1' m' out Hx Hag) as [le2a [Hx2 Hag1]].
  destruct (H2 le2 le2 m tr le2a m' out Hx2 (te_agree_on_refl _ _)) as [le2' [Hx3 Hag2]].
  exists le2'; split; [exact Hx3 | eapply te_agree_on_trans; [exact Hag1 | exact Hag2]].
Qed.

Lemma vstore_prop_rep_det : forall ge e le m1 m2 op t1 t1ty k kty rty vrep,
  is_pure_i32_binop op = true ->
  is_i32_int_btype_nv t1ty = true ->
  is_i32_int_btype_nv kty = true ->
  Clight.eval_expr ge e le m1 (to_clight_expr (KEBinop op (KETemp t1 t1ty) (KEConstInt k kty) rty)) vrep ->
  forall vr,
    Clight.eval_expr ge e le m2 (to_clight_expr (KEBinop op (KETemp t1 t1ty) (KEConstInt k kty) rty)) vr ->
    vr = vrep.
Proof.
  intros ge e le m1 m2 op t1 t1ty k kty rty vrep Hop Ht1 Hk H1 vr H2.
  simpl in H1, H2.
  inv H1; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  inv H2; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  lazymatch goal with
  | Ha1 : Clight.eval_expr _ _ le m1 (Clight.Etempvar _ _) ?vt1,
    Hb1 : Clight.eval_expr _ _ le m1 (Clight.Econst_int _ _) ?vk1,
    Hbo1 : Cop.sem_binary_operation _ _ ?vt1 _ ?vk1 _ m1 = Some vrep,
    Ha2 : Clight.eval_expr _ _ le m2 (Clight.Etempvar _ _) ?vt2,
    Hb2 : Clight.eval_expr _ _ le m2 (Clight.Econst_int _ _) ?vk2,
    Hbo2 : Cop.sem_binary_operation _ _ ?vt2 _ ?vk2 _ m2 = Some vr |- _ =>
    inv Ha1; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    inv Hb1; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    inv Ha2; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    inv Hb2; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    assert (vt2 = vt1) by congruence; subst vt2;
    simpl in Hbo1, Hbo2;
    pose proof (sem_binop_i32_mem_indep (Clight.genv_cenv ge) op vt1 t1ty (Vint (Int.repr k)) kty m1 m2 vrep Hop Ht1 Hk Hbo1) as Hbo1';
    congruence end.
Qed.

Lemma try_vstore_prop_seq_sound : forall fe ge e after a b P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (try_vstore_prop_seq after a b) (KSSeq a b) P.
Proof.
  intros fe ge e after a b P Hna; unfold try_vstore_prop_seq.
  destruct a as [| |kid sub| | | | | | | | | | | | |]; try apply clight_te_sim_id.
  destruct sub as [| | | | | | | | |op x y rty| | | |]; try apply clight_te_sim_id.
  destruct x as [| | | | |t1 t1ty| | | | | | | |]; try apply clight_te_sim_id.
  destruct y as [k kty| | | | | | | | | | | | |]; try apply clight_te_sim_id.
  destruct b as [| | | | | |b1 b2| | | | | | | | |]; try apply clight_te_sim_id.
  destruct b1 as [| | | | |addr val vty| | | | | | | | | |]; try apply clight_te_sim_id.
  destruct val as [| | | | |kid' rty'| | | | | | | |]; try apply clight_te_sim_id.
  set (rep := KEBinop op (KETemp t1 t1ty) (KEConstInt k kty) rty).
  destruct b2 as [| | | | | |b2a rest|c bt bf| | | | | | | |]; try apply clight_te_sim_id.
  - destruct b2a as [| | | | | | |c bt bf| | | | | | | |]; try apply clight_te_sim_id.
    cbv zeta.
    destruct (Z.gtb kid 0 && Pos.eqb (pos_of_z kid) (pos_of_z kid') &&
              negb (Pos.eqb (pos_of_z t1) (pos_of_z kid)) &&
              is_pure_i32_binop op && is_i32_int_btype_nv t1ty && is_i32_int_btype_nv kty &&
              btype_eqb rty rty' && negb (btype_volatile rty) &&
              negb (sc_expr_reads_id (pos_of_z kid) addr) &&
              negb (sc_expr_reads_id (pos_of_z kid) (subst_clight_temp_expr kid rep c)) &&
              negb (sc_stmt_reads_id (pos_of_z kid) bt) &&
              negb (sc_stmt_reads_id (pos_of_z kid) bf) &&
              negb (sc_stmt_reads_id (pos_of_z kid) rest) &&
              negb (after (pos_of_z kid))) eqn:Eg; [|apply clight_te_sim_id].
    repeat rewrite andb_true_iff in Eg.
    destruct Eg as [[[[[[[[[[[[[_ Hkk'] Hnt1] Hop] Ht1] Hk] Hrr'] _] Hna_addr] Hnc'] Hnbt] Hnbf] Hnrst] Hna_k].
    apply Pos.eqb_eq in Hkk'; apply negb_true_iff in Hnt1; apply Pos.eqb_neq in Hnt1;
      apply btype_eqb_eq in Hrr'; subst rty';
      apply negb_true_iff in Hna_addr; apply negb_true_iff in Hnc';
      apply negb_true_iff in Hnbt; apply negb_true_iff in Hnbf;
      apply negb_true_iff in Hnrst; apply negb_true_iff in Hna_k.
    intros le1 le2 m tr le1' m' out Hx Hag.
    simpl in Hx; inv Hx; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sbuiltin _ _ _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with Hvs : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sbuiltin _ _ _ _) ?tr1 ?le1a ?m1 ClightBigstep.Out_normal,
                        Hsq : ClightBigstep.exec_stmt _ _ _ ?le1a ?m1 (Clight.Ssequence _ _) ?tr2 le1' m' out |- _ =>
      inv Hvs;
      lazymatch goal with Hel : Clight.eval_exprlist _ _ le1 m _ _ _,
                          Hec : Events.external_call _ _ _ m tr1 _ m1 |- _ =>
        inv Hel; lazymatch goal with Hel2 : Clight.eval_exprlist _ _ le1 m (_ :: nil) _ _ |- _ => inv Hel2 end;
        lazymatch goal with Hel0 : Clight.eval_exprlist _ _ le1 m nil _ _ |- _ => inv Hel0 end;
        lazymatch goal with
        | Ha_ev : Clight.eval_expr _ _ le1 m (to_clight_expr addr) ?vaddr,
          Ha_ca : Cop.sem_cast ?vaddr _ _ m = Some ?vaddr_c,
          Hr_ev : Clight.eval_expr _ _ le1 m (Clight.Ebinop _ _ _ _) ?vrep,
          Hr_ca : Cop.sem_cast ?vrep _ _ m = Some ?vrep_c |- _ =>
          set (le2s := Maps.PTree.set (pos_of_z kid) vrep le2);
          assert (Hr_ev' : Clight.eval_expr ge e le1 m (to_clight_expr rep) vrep) by exact Hr_ev;
          assert (Hr_ev2 : Clight.eval_expr ge e le2 m (to_clight_expr rep) vrep)
            by (eapply (proj1 (eval_expr_te_agree ge e m le1 le2)); [exact Hr_ev' | reflexivity | intros id Hid; apply Hag; left; simpl in Hid |- *; rewrite Hid, orb_true_r; reflexivity]);
          assert (Ha_ev2 : Clight.eval_expr ge e le2s m (to_clight_expr addr) vaddr)
            by (eapply (proj1 (eval_expr_te_agree ge e m le1 le2s)); [exact Ha_ev | reflexivity | intros id Hid; unfold le2s; rewrite Maps.PTree.gso; [apply Hag; left; simpl; rewrite Hid; reflexivity | intro Heq; subst; congruence]]);
          assert (Hvs2 : ClightBigstep.exec_stmt fe ge e le2s m (to_clight_stmt (KSVolatileStore addr (KETemp kid' rty) vty)) tr1 le2s m1 ClightBigstep.Out_normal)
            by (simpl in Hr_ca |- *;
                change le2s with (Clight.set_opttemp None vres le2s) at 2;
                eapply ClightBigstep.exec_Sbuiltin;
                [eapply Clight.eval_Econs; [exact Ha_ev2 | exact Ha_ca | eapply Clight.eval_Econs; [apply Clight.eval_Etempvar; unfold le2s; rewrite <- Hkk', Maps.PTree.gss; reflexivity | exact Hr_ca | apply Clight.eval_Enil]]
                |exact Hec]);
          assert (Hget_k : Maps.PTree.get (pos_of_z kid) le2s = Some vrep)
            by (unfold le2s; rewrite Maps.PTree.gss; reflexivity);
          assert (H_ag_c : forall id, sc_expr_reads_id id c = true -> id <> pos_of_z kid -> Maps.PTree.get id le2s = Maps.PTree.get id le1)
            by (intros id Hid Hne; unfold le2s; rewrite Maps.PTree.gso; [symmetry; apply Hag; left; simpl; rewrite (subst_clight_temp_expr_reads_other kid rep c id Hne Hid), !orb_true_r; reflexivity | exact Hne]);
          assert (Hc_ok : forall vc, Clight.eval_expr ge e le1 m1 (to_clight_expr (subst_clight_temp_expr kid rep c)) vc ->
                    Clight.eval_expr ge e le2s m1 (to_clight_expr c) vc)
            by (intros vc Hcv; eapply (proj1 (subst_clight_temp_expr_eval ge e m1 le2s le1 kid rep vrep Hget_k
                  (vstore_prop_rep_det ge e le1 m m1 op t1 t1ty k kty rty vrep Hop Ht1 Hk Hr_ev')
                  (fun _ _ _ Hl => match Hl with end) c Hnc' H_ag_c)); exact Hcv);
          assert (Hsq2 : exists le2', ClightBigstep.exec_stmt fe ge e le2s m1 (to_clight_stmt (KSSeq (KSIf c bt bf) rest)) tr2 le2' m' out /\ te_agree_on P le1' le2')
          end end end.
    + lazymatch goal with Hsq : ClightBigstep.exec_stmt _ _ _ _ ?m1 (Clight.Ssequence _ _) ?tr2 le1' m' out |- _ =>
        simpl in Hsq; inv Hsq;
        [lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m1 (Clight.Sifthenelse _ _ _) ?tif ?le1b ?m2 ClightBigstep.Out_normal,
                             Hrt : ClightBigstep.exec_stmt _ _ _ ?le1b ?m2 (to_clight_stmt rest) ?trt le1' m' out |- _ =>
           simpl in Hif; inv Hif;
           lazymatch goal with Hec0 : Clight.eval_expr _ _ le1 m1 (to_clight_expr (subst_clight_temp_expr kid rep c)) ?vc,
                               Hbv  : Cop.bool_val ?vc _ m1 = Some ?b0,
                               Hbr  : ClightBigstep.exec_stmt _ _ _ le1 m1 (if ?b0 then _ else _) tif le1b m2 ClightBigstep.Out_normal |- _ =>
            set (br := if b0 then bt else bf);
            assert (Hnbr : sc_stmt_reads_id (pos_of_z kid) br = false) by (unfold br; destruct b0; assumption);
            assert (Hbr_ag : te_agree_on (fun id => sc_stmt_reads_id id br = true \/ (sc_stmt_reads_id id rest = true \/ P id)) le1 le2s)
              by (intros id Hid; unfold le2s; rewrite Maps.PTree.gso;
                  [apply Hag; destruct Hid as [H1|[H2|Hp]]; [left; simpl; unfold br in H1; destruct b0; rewrite H1, !orb_true_r; reflexivity | left; simpl; rewrite H2, !orb_true_r; reflexivity | right; exact Hp]
                  |intro Heq; subst; destruct Hid as [H1|[H2|Hp]]; [congruence | congruence | exact (Hna _ Hna_k Hp)]]);
            destruct (exec_stmt_te_agree fe ge e br le1 le2s m1 tif le1b m2 ClightBigstep.Out_normal
                        (match b0 as x return (ClightBigstep.exec_stmt fe ge e le1 m1 (if x then to_clight_stmt bt else to_clight_stmt bf) tif le1b m2 ClightBigstep.Out_normal -> ClightBigstep.exec_stmt fe ge e le1 m1 (to_clight_stmt (if x then bt else bf)) tif le1b m2 ClightBigstep.Out_normal) with true => fun h => h | false => fun h => h end Hbr)
                        (fun id => sc_stmt_reads_id id br = true \/ (sc_stmt_reads_id id rest = true \/ P id))
                        (fun _ H => or_introl H) Hbr_ag) as [le2b [Hbr2 Hagb]];
             destruct (exec_stmt_te_agree fe ge e rest le1b le2b m2 trt le1' m' out Hrt
                         (fun id => sc_stmt_reads_id id rest = true \/ P id)
                         (fun _ H => or_introl H)
                         (fun id Hid => Hagb id (or_intror Hid))) as [le2' [Hrt2 Hag2]];
             exists le2'; split; [|eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp];
             simpl; eapply ClightBigstep.exec_Sseq_1;
               [eapply ClightBigstep.exec_Sifthenelse with (b := b0);
                 [apply Hc_ok; exact Hec0
                 |rewrite to_clight_expr_typeof, subst_clight_temp_expr_typeof in Hbv; rewrite to_clight_expr_typeof; exact Hbv
                 |destruct b0; exact Hbr2]
               |exact Hrt2] end end
        |lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m1 (Clight.Sifthenelse _ _ _) tr2 le1' m' out,
                             Hnn : out <> ClightBigstep.Out_normal |- _ =>
           simpl in Hif; inv Hif;
           lazymatch goal with Hec0 : Clight.eval_expr _ _ le1 m1 (to_clight_expr (subst_clight_temp_expr kid rep c)) ?vc,
                               Hbv  : Cop.bool_val ?vc _ m1 = Some ?b0,
                               Hbr  : ClightBigstep.exec_stmt _ _ _ le1 m1 (if ?b0 then _ else _) tr2 le1' m' out |- _ =>
             set (br := if b0 then bt else bf);
             assert (Hnbr : sc_stmt_reads_id (pos_of_z kid) br = false) by (unfold br; destruct b0; assumption);
             assert (Hbr_ag : te_agree_on (fun id => sc_stmt_reads_id id br = true \/ P id) le1 le2s)
               by (intros id Hid; unfold le2s; rewrite Maps.PTree.gso;
                   [apply Hag; destruct Hid as [H1|Hp]; [left; simpl; unfold br in H1; destruct b0; rewrite H1, !orb_true_r; reflexivity | right; exact Hp]
                   |intro Heq; subst; destruct Hid as [H1|Hp]; [congruence | exact (Hna _ Hna_k Hp)]]);
             destruct (exec_stmt_te_agree fe ge e br le1 le2s m1 tr2 le1' m' out
                         (match b0 as x return (ClightBigstep.exec_stmt fe ge e le1 m1 (if x then to_clight_stmt bt else to_clight_stmt bf) tr2 le1' m' out -> ClightBigstep.exec_stmt fe ge e le1 m1 (to_clight_stmt (if x then bt else bf)) tr2 le1' m' out) with true => fun h => h | false => fun h => h end Hbr)
                         (fun id => sc_stmt_reads_id id br = true \/ P id)
                         (fun _ H => or_introl H) Hbr_ag) as [le2' [Hbr2 Hag2]];
             exists le2'; split; [|eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp];
             simpl; eapply ClightBigstep.exec_Sseq_2;
               [eapply ClightBigstep.exec_Sifthenelse with (b := b0);
                 [apply Hc_ok; exact Hec0
                 |rewrite to_clight_expr_typeof, subst_clight_temp_expr_typeof in Hbv; rewrite to_clight_expr_typeof; exact Hbv
                 |destruct b0; exact Hbr2]
               |exact Hnn] end end] end.
    + destruct Hsq2 as [le2' [Hsq2 Hag2]].
      exists le2'; split; [|exact Hag2].
      cbn [to_clight_stmt]; rewrite <- (E0_left (_ ** _)); eapply ClightBigstep.exec_Sseq_1;
        [eapply ClightBigstep.exec_Sset; exact Hr_ev2
        |eapply ClightBigstep.exec_Sseq_1; [exact Hvs2 | exact Hsq2]].
  - cbv zeta.
    destruct (Z.gtb kid 0 && Pos.eqb (pos_of_z kid) (pos_of_z kid') &&
              negb (Pos.eqb (pos_of_z t1) (pos_of_z kid)) &&
              is_pure_i32_binop op && is_i32_int_btype_nv t1ty && is_i32_int_btype_nv kty &&
              btype_eqb rty rty' && negb (btype_volatile rty) &&
              negb (sc_expr_reads_id (pos_of_z kid) addr) &&
              negb (sc_expr_reads_id (pos_of_z kid) (subst_clight_temp_expr kid rep c)) &&
              negb (sc_stmt_reads_id (pos_of_z kid) bt) &&
              negb (sc_stmt_reads_id (pos_of_z kid) bf) &&
              negb (after (pos_of_z kid))) eqn:Eg; [|apply clight_te_sim_id].
    repeat rewrite andb_true_iff in Eg.
    destruct Eg as [[[[[[[[[[[[_ Hkk'] Hnt1] Hop] Ht1] Hk] Hrr'] _] Hna_addr] Hnc'] Hnbt] Hnbf] Hna_k].
    apply Pos.eqb_eq in Hkk'; apply negb_true_iff in Hnt1; apply Pos.eqb_neq in Hnt1;
      apply btype_eqb_eq in Hrr'; subst rty';
      apply negb_true_iff in Hna_addr; apply negb_true_iff in Hnc';
      apply negb_true_iff in Hnbt; apply negb_true_iff in Hnbf; apply negb_true_iff in Hna_k.
    intros le1 le2 m tr le1' m' out Hx Hag.
    simpl in Hx; inv Hx; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sbuiltin _ _ _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with Hvs : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sbuiltin _ _ _ _) ?tr1 ?le1a ?m1 ClightBigstep.Out_normal,
                        Hif : ClightBigstep.exec_stmt _ _ _ ?le1a ?m1 (Clight.Sifthenelse _ _ _) ?tr2 le1' m' out |- _ =>
      inv Hvs;
      lazymatch goal with Hel : Clight.eval_exprlist _ _ le1 m _ _ _,
                          Hec : Events.external_call _ _ _ m tr1 _ m1 |- _ =>
        inv Hel; lazymatch goal with Hel2 : Clight.eval_exprlist _ _ le1 m (_ :: nil) _ _ |- _ => inv Hel2 end;
        lazymatch goal with Hel0 : Clight.eval_exprlist _ _ le1 m nil _ _ |- _ => inv Hel0 end;
        lazymatch goal with
        | Ha_ev : Clight.eval_expr _ _ le1 m (to_clight_expr addr) ?vaddr,
          Ha_ca : Cop.sem_cast ?vaddr _ _ m = Some ?vaddr_c,
          Hr_ev : Clight.eval_expr _ _ le1 m (Clight.Ebinop _ _ _ _) ?vrep,
          Hr_ca : Cop.sem_cast ?vrep _ _ m = Some ?vrep_c |- _ =>
          set (le2s := Maps.PTree.set (pos_of_z kid) vrep le2);
          assert (Hr_ev' : Clight.eval_expr ge e le1 m (to_clight_expr rep) vrep) by exact Hr_ev;
          assert (Hr_ev2 : Clight.eval_expr ge e le2 m (to_clight_expr rep) vrep)
            by (eapply (proj1 (eval_expr_te_agree ge e m le1 le2)); [exact Hr_ev' | reflexivity | intros id Hid; apply Hag; left; simpl in Hid |- *; rewrite Hid, orb_true_r; reflexivity]);
          assert (Ha_ev2 : Clight.eval_expr ge e le2s m (to_clight_expr addr) vaddr)
            by (eapply (proj1 (eval_expr_te_agree ge e m le1 le2s)); [exact Ha_ev | reflexivity | intros id Hid; unfold le2s; rewrite Maps.PTree.gso; [apply Hag; left; simpl; rewrite Hid; reflexivity | intro Heq; subst; congruence]]);
          assert (Hvs2 : ClightBigstep.exec_stmt fe ge e le2s m (to_clight_stmt (KSVolatileStore addr (KETemp kid' rty) vty)) tr1 le2s m1 ClightBigstep.Out_normal)
            by (simpl in Hr_ca |- *;
                change le2s with (Clight.set_opttemp None vres le2s) at 2;
                eapply ClightBigstep.exec_Sbuiltin;
                [eapply Clight.eval_Econs; [exact Ha_ev2 | exact Ha_ca | eapply Clight.eval_Econs; [apply Clight.eval_Etempvar; unfold le2s; rewrite <- Hkk', Maps.PTree.gss; reflexivity | exact Hr_ca | apply Clight.eval_Enil]]
                |exact Hec]);
          assert (Hget_k : Maps.PTree.get (pos_of_z kid) le2s = Some vrep)
            by (unfold le2s; rewrite Maps.PTree.gss; reflexivity);
          assert (H_ag_c : forall id, sc_expr_reads_id id c = true -> id <> pos_of_z kid -> Maps.PTree.get id le2s = Maps.PTree.get id le1)
            by (intros id Hid Hne; unfold le2s; rewrite Maps.PTree.gso; [symmetry; apply Hag; left; simpl; rewrite (subst_clight_temp_expr_reads_other kid rep c id Hne Hid), !orb_true_r; reflexivity | exact Hne]);
          simpl in Hif; inv Hif;
          lazymatch goal with Hec0 : Clight.eval_expr _ _ le1 m1 (to_clight_expr (subst_clight_temp_expr kid rep c)) ?vc,
                              Hbv  : Cop.bool_val ?vc _ m1 = Some ?b0,
                              Hbr  : ClightBigstep.exec_stmt _ _ _ le1 m1 (if ?b0 then _ else _) tr2 le1' m' out |- _ =>
            set (br := if b0 then bt else bf);
            assert (Hnbr : sc_stmt_reads_id (pos_of_z kid) br = false) by (unfold br; destruct b0; assumption);
            assert (Hbr_ag : te_agree_on (fun id => sc_stmt_reads_id id br = true \/ P id) le1 le2s)
              by (intros id Hid; unfold le2s; rewrite Maps.PTree.gso;
                  [apply Hag; destruct Hid as [H1|Hp]; [left; simpl; unfold br in H1; destruct b0; rewrite H1, !orb_true_r; reflexivity | right; exact Hp]
                  |intro Heq; subst; destruct Hid as [H1|Hp]; [congruence | exact (Hna _ Hna_k Hp)]]);
            destruct (exec_stmt_te_agree fe ge e br le1 le2s m1 tr2 le1' m' out
                        (match b0 as x return (ClightBigstep.exec_stmt fe ge e le1 m1 (if x then to_clight_stmt bt else to_clight_stmt bf) tr2 le1' m' out -> ClightBigstep.exec_stmt fe ge e le1 m1 (to_clight_stmt (if x then bt else bf)) tr2 le1' m' out) with true => fun h => h | false => fun h => h end Hbr)
                        (fun id => sc_stmt_reads_id id br = true \/ P id)
                        (fun _ H => or_introl H) Hbr_ag) as [le2' [Hbr2 Hag2]];
            exists le2'; split; [|eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp];
            cbn [to_clight_stmt]; rewrite <- (E0_left (tr1 ** tr2)); eapply ClightBigstep.exec_Sseq_1;
              [eapply ClightBigstep.exec_Sset; exact Hr_ev2
              |eapply ClightBigstep.exec_Sseq_1;
                [exact Hvs2
                |eapply ClightBigstep.exec_Sifthenelse with (b := b0);
                  [eapply (proj1 (subst_clight_temp_expr_eval ge e m1 le2s le1 kid rep vrep Hget_k
                     (vstore_prop_rep_det ge e le1 m m1 op t1 t1ty k kty rty vrep Hop Ht1 Hk Hr_ev')
                     (fun _ _ _ Hl => match Hl with end) c Hnc' H_ag_c)); exact Hec0
                  |rewrite to_clight_expr_typeof, subst_clight_temp_expr_typeof in Hbv; rewrite to_clight_expr_typeof; exact Hbv
                  |destruct b0; exact Hbr2]]] end end end end.
Qed.

Lemma norm_tierc3_vstore_prop_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierc3_vstore_prop_aux after s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros after P Hna;
    cbn [norm_tierc3_vstore_prop_aux]; try apply clight_te_sim_id.
  - cbv zeta.
    eapply clight_te_sim_trans; [apply try_vstore_prop_seq_sound; exact Hna|].
    apply clight_te_sim_seq.
    + apply IHs1; intros id Hf [Hr|Hp]; apply orb_false_iff in Hf as [Hb Ha]; [congruence | exact (Hna id Ha Hp)].
    + apply IHs2; exact Hna.
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2]; exact Hna.
  - set (la := fun id : ident => sc_stmt_reads_id id s1 || sc_stmt_reads_id id s2 || after id);
    assert (Hna_la : forall id, la id = false -> ~ (sc_stmt_reads_id id (norm_tierc3_vstore_prop_aux la s1) = true \/ sc_stmt_reads_id id (norm_tierc3_vstore_prop_aux la s2) = true \/ P id))
      by (intros id Hf [H1|[H2|Hp]]; unfold la in Hf; apply orb_false_iff in Hf as [H12 Ha]; apply orb_false_iff in H12 as [Hs1 Hs2];
          [pose proof (norm_tierc3_vstore_prop_reads_sub s1 la id H1); congruence
          |pose proof (norm_tierc3_vstore_prop_reads_sub s2 la id H2); congruence
          |exact (Hna id Ha Hp)]);
    apply clight_te_sim_loop; [apply IHs1 | apply IHs2]; exact Hna_la.
  - set (la := fun id : ident => sc_cases_reads_id id cases || after id);
    set (Psw := fun id : ident => sc_cases_reads_id id ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc3_vstore_prop_aux la b) :: go tl end) cases) = true \/ P id);
    assert (Hna_la : forall id, la id = false -> ~ Psw id)
      by (intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hcs Ha];
          [pose proof (sc_cases_reads_id_map_sub _ cases id (fun b => norm_tierc3_vstore_prop_reads_sub b la id) Hr); congruence | exact (Hna id Ha Hp)]);
    eapply clight_te_sim_switch; fold Psw; clearbody Psw la;
    lazymatch goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca Hna_la; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; split; [apply Hb; exact Hna_la | apply IHc; exact Htl] end.
  - intros le1 le2 m tr le1' m' out Hx Hag; simpl in Hx; inv Hx.
Qed.

Lemma norm_tierc3_vstore_temp_prop_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc3_vstore_temp_prop_clight s)) tr le' m' out ->
  exists le_orig', ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig' m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierc3_vstore_prop_aux_sound fe ge e s (fun _ => false) (fun _ => False) (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _)) as [le2 [H2 _]]; exists le2; exact H2.
Qed.

(* ========================================================================= *)
(* 5. Redundant top-level cast strip on CIL CSAssign                         *)
(*    (unlocks writer.c and reader.c cast-wrapped ternary assignments)       *)
(* ========================================================================= *)

Definition is_cast_idem_btype (t : btype) : bool :=
  match t with
  | BTint BI32 _ false | BTlong _ false | BTfloat _ false | BTpointer _ false => true
  | _ => false
  end.

Fixpoint norm_tierc3_strip_assign_cast_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv (CECast (CETemp tid tty) ty) =>
      if is_cast_idem_btype ty && btype_eqb (cil_lval_typeof lv) ty &&
         negb (btype_volatile tty) then
        CSAssign lv (CETemp tid tty)
      else s
  | CSSeq a b => CSSeq (norm_tierc3_strip_assign_cast_cil a) (norm_tierc3_strip_assign_cast_cil b)
  | CSIf c t f => CSIf c (norm_tierc3_strip_assign_cast_cil t) (norm_tierc3_strip_assign_cast_cil f)
  | CSLoop b i => CSLoop (norm_tierc3_strip_assign_cast_cil b) (norm_tierc3_strip_assign_cast_cil i)
  | CSSwitch c cs =>
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc3_strip_assign_cast_cil b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc3_strip_assign_cast_cil b)
  | other => other
  end.

Lemma sem_cast_idem_btype_self : forall ty v1 v2 m,
  is_cast_idem_btype ty = true ->
  Cop.sem_cast v1 (to_ctype ty) (to_ctype ty) m = Some v2 ->
  v2 = v1.
Proof.
  intros ty v1 v2 m Hty Hc.
  destruct ty as [|[] [] []|[] []|[] []|? []| | | |]; simpl in Hty; try discriminate;
    unfold Cop.sem_cast in Hc; simpl in Hc; change Archi.ptr64 with true in Hc;
    destruct v1; try discriminate; inv Hc; reflexivity.
Qed.

Lemma norm_tierc3_strip_assign_cast_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc3_strip_assign_cast_cil s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hx; try exact Hx.
  - destruct r; try (cbn [norm_tierc3_strip_assign_cast_cil]; exact Hx).
    lazymatch goal with |- context [CECast ?e0 ?ty0] =>
      destruct e0; try (cbn [norm_tierc3_strip_assign_cast_cil]; exact Hx);
      lazymatch goal with |- context [CECast (CETemp ?tid0 ?tty0) ty0] =>
        cbn [norm_tierc3_strip_assign_cast_cil];
        destruct (is_cast_idem_btype ty0 && btype_eqb (cil_lval_typeof lv) ty0 && negb (btype_volatile tty0)) eqn:Eg; [|exact Hx];
        repeat rewrite andb_true_iff in Eg; destruct Eg as [[Hty Hlv] _]; apply btype_eqb_eq in Hlv;
        simpl in Hx |- *; inv Hx;
        lazymatch goal with Hrv : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) _ |- _ =>
          inv Hrv; [|lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ecast _ _) _ _ _ |- _ => inv Hl end] end;
        simpl in *;
        lazymatch goal with Hc2 : Cop.sem_cast ?v2 (to_ctype (cil_lval_typeof lv)) _ _ = Some ?v3,
                            Hc1 : Cop.sem_cast ?v1 _ (to_ctype (cil_lval_typeof lv)) _ = Some ?v2 |- _ =>
          assert (Hlt : Clight.typeof (cil_to_clight_expr (cil_lval_to_expr lv)) = to_ctype (cil_lval_typeof lv))
            by (destruct lv; reflexivity);
          rewrite Hlt in Hc2;
          pose proof (sem_cast_idem_btype_self (cil_lval_typeof lv) v2 v3 _ Hty Hc2) as ->;
          eapply ClightBigstep.exec_Sassign;
            [eassumption | eassumption | rewrite Hlt; exact Hc1 | eassumption] end end end.
  - cbn [norm_tierc3_strip_assign_cast_cil]; simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - cbn [norm_tierc3_strip_assign_cast_cil]; simpl in Hx |- *; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse;
      [eassumption | eassumption | apply IHs1; eassumption
      |eassumption | eassumption | apply IHs2; eassumption].
  - cbn [norm_tierc3_strip_assign_cast_cil]; eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - cbn [norm_tierc3_strip_assign_cast_cil]; simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption];
      match goal with Hca : cil_cases_all _ ?cs |- _ =>
        clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - cbn [norm_tierc3_strip_assign_cast_cil]; inv Hx.
Qed.


