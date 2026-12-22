(** * CilClightTierDNorm2: Additional CompCert 3.18 ClightBigstep-proved
      Tier D normalizers targeting live corpus clusters:
      1. Volatile load temp-copy collapsing (`norm_tierd_vload_copy_clight`):
         collapses `KSVolatileLoad k1 addr ty; KSSet k2 (KETemp k1 _)` ->
         `KSVolatileLoad k2 addr ty` when `k1` is dead afterward (unlocks
         `freertos/tasks.c`).
      2. Self-cast-set collapsing, pure `BNotbool`/bool-cast constant folding,
         and `KEDeref` pointer-cast stripping (`norm_tierd_self_cast_set_clight`,
         `norm_tierd_deref_ptrcast_clight`): unlocks `papabench/main.c` and
         `freertos/tasks.c` volatile pointer derefs.
      3. Trivial 1-iteration / empty `do { ... } while (0)` loop & skip
         elimination on both Clight and CIL (`norm_tierd_trivial_loop_clight`,
         `norm_tierd_trivial_loop_cil`): unlocks `DEBUG_LOG` in 8 `chrony` TUs.

    All passes are unconditionally sound in CompCert 3.18 `ClightBigstep` with
    zero Admitted and zero custom axioms. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit
  CilClightNormalize CilClightStmtNorm CilClightTierCCfgInit
  ValidatorTierCCfgInitSound.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.
Ltac inv_eval H :=
  inv H;
  try match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end.
Ltac inv_temp H :=
  inv H; [|match goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Etempvar _ _) _ _ _ |- _ => inv Hlv end].

(* ========================================================================= *)
(* 1. Volatile load temp-copy collapsing (`freertos/tasks.c`)                *)
(* ========================================================================= *)

Definition is_ptr_btype (t : btype) : bool :=
  match t with
  | BTpointer _ _ => true
  | _ => false
  end.

Definition is_ptr_or_long_val (v : val) : Prop :=
  match v with
  | Vlong _ | Vptr _ _ => True
  | _ => False
  end.

Lemma sem_cast_ptr_ptr_id : forall t1 t2 v m,
  is_ptr_btype t1 = true ->
  is_ptr_btype t2 = true ->
  is_ptr_or_long_val v ->
  Cop.sem_cast v (to_ctype t1) (to_ctype t2) m = Some v.
Proof.
  intros [| | | |p1 v1| | | |] [| | | |p2 v2| | | |] v m Ht1 Ht2 Hv;
    simpl in Ht1, Ht2; try discriminate.
  destruct v; simpl in Hv; try contradiction;
    unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity.
Qed.

Fixpoint expr_derefs_ptr_temp (kid : Z) (e : clight_expr) : bool :=
  match e with
  | KEDeref (KETemp k _) _ => Pos.eqb (pos_of_z k) (pos_of_z kid)
  | KEDeref a _ | KEAddrof a _ | KEUnop _ a _ | KECast a _ | KEField a _ _ =>
      expr_derefs_ptr_temp kid a
  | KEBinop _ a b _ => expr_derefs_ptr_temp kid a || expr_derefs_ptr_temp kid b
  | _ => false
  end.

Definition expr_forces_ptr_temp (kid : Z) (e : clight_expr) : bool :=
  match e with
  | KECast (KETemp k ty1) ty2 =>
      Pos.eqb (pos_of_z k) (pos_of_z kid) && is_ptr_btype ty1 && is_ptr_btype ty2
  | _ => expr_derefs_ptr_temp kid e
  end.

Fixpoint stmt_preserves_ktemp_normal (kid : Z) (s : clight_stmt) : bool :=
  match s with
  | KSSkip | KSAssign _ _ | KSVolatileStore _ _ _ => true
  | KSSet t _ => negb (Pos.eqb (pos_of_z t) (pos_of_z kid))
  | KSVolatileLoad r _ _ => negb (Pos.eqb (pos_of_z r) (pos_of_z kid))
  | KSCall None _ _ => true
  | KSCall (Some r) _ _ => negb (Pos.eqb (pos_of_z r) (pos_of_z kid))
  | KSSeq a b => stmt_preserves_ktemp_normal kid a && stmt_preserves_ktemp_normal kid b
  | _ => false
  end.

Lemma stmt_preserves_ktemp_normal_sound : forall fe ge e kid s le m tr le' m' out,
  stmt_preserves_ktemp_normal kid s = true ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out ->
  out = ClightBigstep.Out_normal /\
  Maps.PTree.get (pos_of_z kid) le' = Maps.PTree.get (pos_of_z kid) le.
Proof.
  intros fe ge e kid s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hp Hx; cbn [stmt_preserves_ktemp_normal] in Hp; try discriminate.
  - simpl in Hx; inv Hx; split; reflexivity.
  - simpl in Hx; inv Hx; split; reflexivity.
  - apply negb_true_iff in Hp; apply Pos.eqb_neq in Hp; simpl in Hx; inv Hx;
      split; [reflexivity | apply Maps.PTree.gso; intro Heq; exact (Hp (eq_sym Heq))].
  - lazymatch goal with Hx : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (KSCall ?or _ _)) _ _ _ _ |- _ =>
      destruct or as [r|]; simpl in Hx; inv Hx;
      [apply negb_true_iff in Hp; apply Pos.eqb_neq in Hp; split; [reflexivity | cbn [Clight.set_opttemp]; apply Maps.PTree.gso; intro Heq; exact (Hp (eq_sym Heq))]
      |split; reflexivity] end.
  - apply negb_true_iff in Hp; apply Pos.eqb_neq in Hp; simpl in Hx; inv Hx;
      split; [reflexivity | cbn [Clight.set_opttemp]; apply Maps.PTree.gso; intro Heq; exact (Hp (eq_sym Heq))].
  - simpl in Hx; inv Hx; split; reflexivity.
  - apply andb_true_iff in Hp as [Hp1 Hp2]; simpl in Hx; inv Hx.
    + destruct (IHs1 _ _ _ _ _ _ Hp1 ltac:(eassumption)) as [_ Hg1].
      destruct (IHs2 _ _ _ _ _ _ Hp2 ltac:(eassumption)) as [Ho2 Hg2].
      split; [exact Ho2 | rewrite Hg2, Hg1; reflexivity].
    + destruct (IHs1 _ _ _ _ _ _ Hp1 ltac:(eassumption)) as [Ho1 _]; contradiction.
Qed.

Fixpoint stmt_forces_ptr_defined (kid : Z) (s : clight_stmt) : bool :=
  match s with
  | KSAssign lv rhs =>
      expr_derefs_ptr_temp kid lv || expr_forces_ptr_temp kid rhs ||
      match rhs with
      | KETemp k ty => Pos.eqb (pos_of_z k) (pos_of_z kid) && is_ptr_btype ty && is_ptr_btype (clight_typeof lv)
      | _ => false
      end
  | KSSet _ rhs => expr_forces_ptr_temp kid rhs
  | KSCall _ fn args =>
      expr_derefs_ptr_temp kid fn || existsb (expr_derefs_ptr_temp kid) args
  | KSVolatileLoad _ addr _ =>
      expr_derefs_ptr_temp kid addr ||
      match addr with
      | KETemp k _ => Pos.eqb (pos_of_z k) (pos_of_z kid)
      | _ => false
      end
  | KSVolatileStore addr rhs _ =>
      expr_derefs_ptr_temp kid addr || expr_forces_ptr_temp kid rhs
  | KSIf c _ _ =>
      expr_forces_ptr_temp kid c ||
      match c with
      | KETemp k ty => Pos.eqb (pos_of_z k) (pos_of_z kid) && is_ptr_btype ty
      | KEBinop (BEq | BNe) (KETemp k ty) _ _ => Pos.eqb (pos_of_z k) (pos_of_z kid) && is_ptr_btype ty
      | KEBinop (BEq | BNe) _ (KETemp k ty) _ => Pos.eqb (pos_of_z k) (pos_of_z kid) && is_ptr_btype ty
      | _ => false
      end
  | KSReturn (Some e) => expr_forces_ptr_temp kid e
  | KSSeq a b =>
      stmt_forces_ptr_defined kid a ||
      (stmt_preserves_ktemp_normal kid a && stmt_forces_ptr_defined kid b)
  | _ => false
  end.

Lemma expr_derefs_ptr_temp_sound : forall ge e le m kid ex,
  expr_derefs_ptr_temp kid ex = true ->
  (forall v, Clight.eval_expr ge e le m (to_clight_expr ex) v ->
     exists vk, Maps.PTree.get (pos_of_z kid) le = Some vk /\ is_ptr_or_long_val vk) /\
  (forall loc ofs bf, Clight.eval_lvalue ge e le m (to_clight_expr ex) loc ofs bf ->
     exists vk, Maps.PTree.get (pos_of_z kid) le = Some vk /\ is_ptr_or_long_val vk).
Proof.
  intros ge e le m kid ex; induction ex; simpl; intro Hd; try discriminate; split.
  - intros v Hev; inv Hev; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _ |- _ =>
      inv Hl; destruct ex; try (eapply (proj1 (IHex Hd)); eassumption);
      apply Pos.eqb_eq in Hd; simpl in *;
      lazymatch goal with Ht : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) _ |- _ =>
        inv_temp Ht; rewrite <- Hd; eexists; split; [eassumption | exact I] end end.
  - intros loc ofs bf Hlv; inv Hlv; destruct ex; try (eapply (proj1 (IHex Hd)); eassumption);
      apply Pos.eqb_eq in Hd; simpl in *;
      lazymatch goal with Ht : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) _ |- _ =>
        inv_temp Ht; rewrite <- Hd; eexists; split; [eassumption | exact I] end.
  - intros v Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv H end];
      eapply (proj2 (IHex Hd)); eassumption.
  - intros loc ofs bf Hlv; inv Hlv.
  - intros v Hev; inv_eval Hev; eapply (proj1 (IHex Hd)); eassumption.
  - intros loc ofs bf Hlv; inv Hlv.
  - intros v Hev; inv_eval Hev; apply orb_true_iff in Hd as [H1|H2];
      [eapply (proj1 (IHex1 H1)); eassumption | eapply (proj1 (IHex2 H2)); eassumption].
  - intros loc ofs bf Hlv; inv Hlv.
  - intros v Hev; inv_eval Hev; eapply (proj1 (IHex Hd)); eassumption.
  - intros loc ofs bf Hlv; inv Hlv.
  - intros v Hev; inv Hev; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Efield _ _ _) _ _ _ |- _ =>
      inv Hl; eapply (proj1 (IHex Hd)); eassumption end.
  - intros loc ofs bf Hlv; inv Hlv; eapply (proj1 (IHex Hd)); eassumption.
Qed.

Lemma expr_forces_ptr_temp_sound : forall ge e le m kid ex v,
  expr_forces_ptr_temp kid ex = true ->
  Clight.eval_expr ge e le m (to_clight_expr ex) v ->
  exists vk, Maps.PTree.get (pos_of_z kid) le = Some vk /\ is_ptr_or_long_val vk.
Proof.
  intros ge e le m kid ex v Hf Hev; destruct ex; try exact (proj1 (expr_derefs_ptr_temp_sound ge e le m kid _ Hf) v Hev).
  unfold expr_forces_ptr_temp in Hf; destruct ex as [| | | | |k ty1| | | | | | | |];
    try exact (proj1 (expr_derefs_ptr_temp_sound ge e le m kid _ Hf) v Hev).
  repeat rewrite andb_true_iff in Hf; destruct Hf as [[Hk Ht1] Ht2]; apply Pos.eqb_eq in Hk.
  destruct ty1; try discriminate; destruct ty; try discriminate.
  simpl in Hev; inv_eval Hev;
    lazymatch goal with H1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?vx,
                        Hc : Cop.sem_cast ?vx _ _ _ = Some v |- _ =>
      inv_temp H1; rewrite <- Hk; exists vx; split; [eassumption|];
      unfold Cop.sem_cast in Hc; simpl in Hc; change Archi.ptr64 with true in Hc;
      destruct vx; simpl in Hc; try discriminate; exact I end.
Qed.

Lemma stmt_forces_ptr_defined_sound : forall fe ge e kid s le m tr le' m' out,
  stmt_forces_ptr_defined kid s = true ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out ->
  exists vk, Maps.PTree.get (pos_of_z kid) le = Some vk /\ is_ptr_or_long_val vk.
Proof.
  intros fe ge e kid s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hf Hx; cbn [stmt_forces_ptr_defined] in Hf; try discriminate.
  - simpl in Hx; inv Hx; apply orb_true_iff in Hf as [Hf|Hf].
    + apply orb_true_iff in Hf as [Hl|Hr];
        [eapply (proj2 (expr_derefs_ptr_temp_sound ge e _ m kid l Hl)); eassumption
        |eapply expr_forces_ptr_temp_sound; eassumption].
    + destruct r as [| | | | |k ty| | | | | | | |]; try discriminate.
      repeat rewrite andb_true_iff in Hf; destruct Hf as [[Hk Hty] Hlv].
      apply Pos.eqb_eq in Hk; destruct ty; try discriminate; destruct (clight_typeof l) eqn:El; try discriminate; simpl in *.
      lazymatch goal with Hr : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?vx,
                          Hc : Cop.sem_cast ?vx _ _ _ = Some _ |- _ =>
        inv_temp Hr; rewrite to_clight_expr_typeof, El in Hc;
        unfold Cop.sem_cast in Hc; simpl in Hc; change Archi.ptr64 with true in Hc;
        rewrite <- Hk; exists vx; split; [eassumption | destruct vx; simpl in Hc; try discriminate; exact I] end.
  - simpl in Hx; inv Hx; eapply expr_forces_ptr_temp_sound; eassumption.
  - simpl in Hx; inv Hx; apply orb_true_iff in Hf as [Hf|Ha].
    + eapply (proj1 (expr_derefs_ptr_temp_sound ge e _ m kid f Hf)); eassumption.
    + lazymatch goal with Hel : Clight.eval_exprlist _ _ _ _ (map to_clight_expr args) _ _ |- _ =>
        clear - Ha Hel; revert Ha Hel; generalize vargs; generalize tyargs;
        induction args as [|a0 atl IH]; intros ? ? Ha Hel; simpl in Ha, Hel; [discriminate|]; inv Hel;
        apply orb_true_iff in Ha as [H0|Htl];
          [eapply (proj1 (expr_derefs_ptr_temp_sound ge e _ _ kid a0 H0)); eassumption | eapply IH; eassumption] end.
  - simpl in Hx; inv Hx;
      lazymatch goal with Hel : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ =>
        inv Hel; lazymatch goal with Hec : Events.external_call _ _ _ _ _ _ _ |- _ =>
          apply orb_true_iff in Hf as [Hd|Ht];
          [eapply (proj1 (expr_derefs_ptr_temp_sound ge e _ _ kid a Hd)); eassumption
          |destruct a as [| | | | |k ty0| | | | | | | |]; try discriminate;
           apply Pos.eqb_eq in Ht; simpl in *;
           lazymatch goal with Hev0 : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?vx,
                               Hca0 : Cop.sem_cast ?vx _ _ _ = Some _ |- _ =>
             inv_temp Hev0; inv Hec;
             lazymatch goal with Hvl : Events.volatile_load _ _ _ _ _ _ _ |- _ =>
               inv Hvl; (unfold Cop.sem_cast in Hca0; simpl in Hca0; change Archi.ptr64 with true in Hca0;
                         rewrite <- Ht; exists vx; split;
                         [eassumption
                         |destruct ty0 as [|[] ? ?| |[] ?| | | | |]; simpl in Hca0;
                          destruct vx; simpl in Hca0; try discriminate; exact I]) end end ] end end.
  - simpl in Hx; inv Hx;
      lazymatch goal with Hel : Clight.eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ =>
        inv Hel; lazymatch goal with Hel2 : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hel2 end;
        apply orb_true_iff in Hf as [Ha|Hr];
        [eapply (proj1 (expr_derefs_ptr_temp_sound ge e _ _ kid a Ha)); eassumption
        |eapply expr_forces_ptr_temp_sound; eassumption] end.
  - apply orb_true_iff in Hf as [Hf1|Hf2].
    + simpl in Hx; inv Hx; (eapply IHs1; [exact Hf1 | eassumption]).
    + apply andb_true_iff in Hf2 as [Hp Hf2]; simpl in Hx; inv Hx.
      * destruct (stmt_preserves_ktemp_normal_sound _ _ _ _ _ _ _ _ _ _ _ Hp ltac:(eassumption)) as [_ Hg].
        destruct (IHs2 _ _ _ _ _ _ Hf2 ltac:(eassumption)) as [vk [Hgk Hpl]].
        rewrite Hg in Hgk; exists vk; split; [exact Hgk | exact Hpl].
      * destruct (stmt_preserves_ktemp_normal_sound _ _ _ _ _ _ _ _ _ _ _ Hp ltac:(eassumption)) as [Ho _]; contradiction.
  - simpl in Hx; inv Hx; apply orb_true_iff in Hf as [Hf|Hf].
    + eapply expr_forces_ptr_temp_sound; eassumption.
    + destruct c as [| | | | |k ty| | | |op a0 b0 ty0| | | |]; try discriminate.
      * apply andb_true_iff in Hf as [Hk Hty]; apply Pos.eqb_eq in Hk; destruct ty; try discriminate; simpl in *.
        lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?vx,
                            Hbv : Cop.bool_val ?vx _ _ = Some _ |- _ =>
          inv_temp Hev; unfold Cop.bool_val in Hbv; simpl in Hbv; change Archi.ptr64 with true in Hbv;
          rewrite <- Hk; exists vx; split; [eassumption | destruct vx; simpl in Hbv; try discriminate; exact I] end.
      * assert (Hcmpl : forall c0 vx t1 vy t2 rv,
          is_ptr_btype t1 = true ->
          Cop.sem_cmp c0 vx (to_ctype t1) vy (to_ctype t2) m = Some rv ->
          is_ptr_or_long_val vx).
        { intros c0 vx t1 vy t2 rv Ht1 Hc; destruct t1; try discriminate;
          unfold Cop.sem_cmp, Cop.classify_cmp in Hc; simpl in Hc; change Archi.ptr64 with true in Hc;
          destruct (Ctypes.typeconv (to_ctype t2)) as [|[] []|[]| | | | | |]; simpl in Hc;
            try (unfold Cop.sem_binarith, Cop.classify_binarith in Hc; simpl in Hc; discriminate);
            try (destruct vy; try discriminate);
            unfold Cop.cmp_ptr, Val.cmplu, Val.cmplu_bool in Hc;
            destruct vx; simpl in Hc; try discriminate; exact I. }
        assert (Hcmpr : forall c0 vx t1 vy t2 rv,
          is_ptr_btype t2 = true ->
          Cop.sem_cmp c0 vx (to_ctype t1) vy (to_ctype t2) m = Some rv ->
          is_ptr_or_long_val vy).
        { intros c0 vx t1 vy t2 rv Ht2 Hc; destruct t2; try discriminate;
          unfold Cop.sem_cmp, Cop.classify_cmp in Hc; simpl in Hc; change Archi.ptr64 with true in Hc;
          destruct t1 as [|[] ? ?| |[] ?| | | | |]; simpl in Hc;
            try (unfold Cop.sem_binarith, Cop.classify_binarith in Hc; simpl in Hc; discriminate);
            try (destruct vx; try discriminate);
            unfold Cop.cmp_ptr, Val.cmplu, Val.cmplu_bool in Hc;
            destruct vy; try destruct vx; simpl in Hc; try discriminate; exact I. }
        destruct op; try discriminate;
        (lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (to_clight_expr (KEBinop _ _ _ _)) _ |- _ =>
           cbn [to_clight_expr to_clight_binop] in Hev; inv_eval Hev;
           destruct a0 as [| | | | |k1 ty1| | | | | | | |];
           try (cbn [stmt_forces_ptr_defined] in Hf; apply andb_true_iff in Hf as [Hk Hty]; apply Pos.eqb_eq in Hk;
                match goal with H1 : Clight.eval_expr _ _ _ _ (to_clight_expr (KETemp _ _)) ?vx,
                                Hb : Cop.sem_binary_operation _ _ ?vx _ _ _ _ = Some _ |- _ =>
                  cbn [to_clight_expr] in H1; inv_temp H1;
                  rewrite !to_clight_expr_typeof in Hb; cbn [Cop.sem_binary_operation clight_typeof] in Hb;
                  rewrite <- Hk; exists vx; split; [eassumption | eapply Hcmpl; [exact Hty | exact Hb]] end);
           destruct b0 as [| | | | |k2 ty2| | | | | | | |]; try discriminate;
           cbn [stmt_forces_ptr_defined] in Hf; apply andb_true_iff in Hf as [Hk Hty]; apply Pos.eqb_eq in Hk;
           match goal with H2 : Clight.eval_expr _ _ _ _ (to_clight_expr (KETemp _ _)) ?vy,
                           Hb : Cop.sem_binary_operation _ _ _ _ ?vy _ _ = Some _ |- _ =>
             cbn [to_clight_expr] in H2; inv_temp H2;
             rewrite !to_clight_expr_typeof in Hb; cbn [Cop.sem_binary_operation clight_typeof] in Hb;
             rewrite <- Hk; exists vy; split; [eassumption | eapply Hcmpr; [exact Hty | exact Hb]] end end).
  - lazymatch goal with Hx : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (KSReturn ?oe)) _ _ _ _ |- _ =>
      destruct oe as [e0|]; [|discriminate]; simpl in Hx; inv Hx; eapply expr_forces_ptr_temp_sound; eassumption end.
Qed.

Fixpoint try_vload_cast_branch (after : ident -> bool) (s : clight_stmt) (rest : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSVolatileLoad k1 addr ty) (KSSet k2 (KECast (KETemp k1' ty1) ty2)) =>
      if Z.gtb k1 0 && Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
         negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
         negb (after (pos_of_z k1)) && negb (sc_stmt_reads_id (pos_of_z k1) rest) &&
         is_ptr_btype ty1 && is_ptr_btype ty2 &&
         stmt_forces_ptr_defined k2 rest then
        KSVolatileLoad k2 addr ty
      else s
  | KSSeq a b => KSSeq a (try_vload_cast_branch after b rest)
  | _ => s
  end.

Fixpoint norm_tierd_vload_copy_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSVolatileLoad k1 addr ty) rest =>
      let rest' := norm_tierd_vload_copy_aux after rest in
      if Z.gtb k1 0 && negb (after (pos_of_z k1)) then
        match rest' with
        | KSSet k2 (KETemp k1' _) =>
            if Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
               negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) then
              KSVolatileLoad k2 addr ty
            else KSSeq (KSVolatileLoad k1 addr ty) rest'
        | KSSeq (KSSet k2 (KETemp k1' _)) tl =>
            if Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
               negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
               negb (sc_stmt_reads_id (pos_of_z k1) tl) then
              KSSeq (KSVolatileLoad k2 addr ty) tl
            else KSSeq (KSVolatileLoad k1 addr ty) rest'
        | KSSeq (KSSet k2 (KECast (KETemp k1' ty1) ty2)) tl =>
            if Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
               negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
               negb (sc_stmt_reads_id (pos_of_z k1) tl) &&
               is_ptr_btype ty1 && is_ptr_btype ty2 &&
               stmt_forces_ptr_defined k2 tl then
              KSSeq (KSVolatileLoad k2 addr ty) tl
            else KSSeq (KSVolatileLoad k1 addr ty) rest'
        | _ => KSSeq (KSVolatileLoad k1 addr ty) rest'
        end
      else KSSeq (KSVolatileLoad k1 addr ty) rest'
  | KSSeq (KSIf c t f) rest =>
      let rest' := norm_tierd_vload_copy_aux after rest in
      let la := fun id => sc_stmt_reads_id id rest' || after id in
      let t' := try_vload_cast_branch after (norm_tierd_vload_copy_aux la t) rest' in
      let f' := try_vload_cast_branch after (norm_tierd_vload_copy_aux la f) rest' in
      KSSeq (KSIf c t' f') rest'
  | KSSeq a b =>
      let b' := norm_tierd_vload_copy_aux after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      KSSeq (norm_tierd_vload_copy_aux la a) b'
  | KSIf c t f =>
      KSIf c (norm_tierd_vload_copy_aux after t) (norm_tierd_vload_copy_aux after f)
  | KSLoop b i =>
      let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
      KSLoop (norm_tierd_vload_copy_aux la b) (norm_tierd_vload_copy_aux la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_vload_copy_aux la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_vload_copy_aux after b)
  | other => other
  end.

Definition norm_tierd_vload_copy_clight (s : clight_stmt) : clight_stmt :=
  norm_tierd_vload_copy_aux (fun _ => false) s.

Lemma try_vload_cast_branch_reads_sub : forall after s rest id,
  sc_stmt_reads_id id (try_vload_cast_branch after s rest) = true ->
  sc_stmt_reads_id id s = true.
Proof.
  intros after s; induction s using clight_stmt_ind_full; intros rest id Hrd;
    cbn [try_vload_cast_branch] in Hrd; try exact Hrd.
  assert (Hrec : sc_stmt_reads_id id (KSSeq s1 (try_vload_cast_branch after s2 rest)) = true ->
                 sc_stmt_reads_id id (KSSeq s1 s2) = true)
    by (intro H; simpl in H |- *; apply orb_true_iff in H as [H1|H2];
        [rewrite H1; reflexivity | rewrite (IHs2 rest id H2), orb_true_r; reflexivity]).
  destruct s1 as [| | | |k1 addr ty| | | | | | | | | | |]; try exact (Hrec Hrd).
  destruct s2 as [| |k2 e2| | | | | | | | | | | | |]; try exact (Hrec Hrd).
  destruct e2 as [| | | | | | | | | |e0 ty2| | |]; try exact (Hrec Hrd).
  destruct e0 as [| | | | |k1' ty1| | | | | | | |]; try exact (Hrec Hrd).
  destruct (Z.gtb k1 0 && Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
            negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
            negb (after (pos_of_z k1)) && negb (sc_stmt_reads_id (pos_of_z k1) rest) &&
            is_ptr_btype ty1 && is_ptr_btype ty2 &&
            stmt_forces_ptr_defined k2 rest); [|exact Hrd].
  simpl in Hrd |- *; rewrite Hrd; reflexivity.
Qed.

Lemma norm_tierd_vload_copy_aux_reads_sub : forall s after id,
  sc_stmt_reads_id id (norm_tierd_vload_copy_aux after s) = true ->
  sc_stmt_reads_id id s = true.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros after id Hrd;
    cbn [norm_tierd_vload_copy_aux] in Hrd; try exact Hrd.
  - assert (Hseq : forall a b a' b',
      (sc_stmt_reads_id id a' = true -> sc_stmt_reads_id id a = true) ->
      (sc_stmt_reads_id id b' = true -> sc_stmt_reads_id id b = true) ->
      sc_stmt_reads_id id (KSSeq a' b') = true ->
      sc_stmt_reads_id id (KSSeq a b) = true)
      by (intros a b a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [Ha|Hb];
          [rewrite (H1 Ha); reflexivity | rewrite (H2 Hb), orb_true_r; reflexivity]).
    destruct s1 as [| | | |k1 addr ty| | |c bt bf| | | | | | | |];
      try (eapply Hseq; [apply IHs1 | apply IHs2 | exact Hrd]).
    + destruct (Z.gtb k1 0 && negb (after (pos_of_z k1)));
        [|exact (Hseq _ _ _ _ (fun H => H) (IHs2 after id) Hrd)].
      set (r' := norm_tierd_vload_copy_aux after s2) in *.
      assert (IHr' : sc_stmt_reads_id id r' = true -> sc_stmt_reads_id id s2 = true) by exact (IHs2 after id).
      revert IHr' Hrd; generalize r'; intros r0 IHr' Hrd; destruct r0 as [| |k2 e2| | | |t1 t2| | | | | | | | |];
        try (exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)).
      * destruct e2 as [| | | | |k1' ty1'| | | | | | | |];
          try (exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)).
        destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') && negb (Pos.eqb (pos_of_z k1) (pos_of_z k2))).
        -- simpl in Hrd |- *; rewrite Hrd; reflexivity.
        -- exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      * destruct t1 as [| |k2 e2| | | | | | | | | | | | |];
          try (exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)).
        destruct e2 as [| | | | |k1' ty1'| | | | |e0 ty2| | |];
          try (exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)).
        -- destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
                     negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
                     negb (sc_stmt_reads_id (pos_of_z k1) t2)).
           ++ simpl in Hrd |- *; apply orb_true_iff in Hrd as [Ha|Ht]; [rewrite Ha; reflexivity|].
              assert (Hr : sc_stmt_reads_id id (KSSeq (KSSet k2 (KETemp k1' ty1')) t2) = true)
                by (simpl; rewrite Ht, orb_true_r; reflexivity).
              rewrite (IHr' Hr), orb_true_r; reflexivity.
           ++ exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
        -- destruct e0 as [| | | | |k1' ty1| | | | | | | |];
             try (exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)).
           destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
                     negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
                     negb (sc_stmt_reads_id (pos_of_z k1) t2) &&
                     is_ptr_btype ty1 && is_ptr_btype ty2 &&
                     stmt_forces_ptr_defined k2 t2).
           ++ simpl in Hrd |- *; apply orb_true_iff in Hrd as [Ha|Ht]; [rewrite Ha; reflexivity|].
              assert (Hr : sc_stmt_reads_id id (KSSeq (KSSet k2 (KECast (KETemp k1' ty1) ty2)) t2) = true)
                by (simpl; rewrite Ht, orb_true_r; reflexivity).
              rewrite (IHr' Hr), orb_true_r; reflexivity.
           ++ exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    + simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hif|Hr];
        [|rewrite (IHs2 after id Hr), orb_true_r; reflexivity].
      apply orb_true_iff in Hif as [Hif|Hf].
      * apply orb_true_iff in Hif as [Hc|Ht]; [rewrite Hc; reflexivity|].
        apply try_vload_cast_branch_reads_sub in Ht.
        assert (Hif0 : sc_stmt_reads_id id (KSIf c (norm_tierd_vload_copy_aux (fun id0 => sc_stmt_reads_id id0 (norm_tierd_vload_copy_aux after s2) || after id0) bt)
                         (norm_tierd_vload_copy_aux (fun id0 => sc_stmt_reads_id id0 (norm_tierd_vload_copy_aux after s2) || after id0) bf)) = true)
          by (simpl; rewrite Ht, orb_true_r; reflexivity).
        pose proof (IHs1 _ _ Hif0) as H1; simpl in H1; rewrite H1; reflexivity.
      * apply try_vload_cast_branch_reads_sub in Hf.
        assert (Hif0 : sc_stmt_reads_id id (KSIf c (norm_tierd_vload_copy_aux (fun id0 => sc_stmt_reads_id id0 (norm_tierd_vload_copy_aux after s2) || after id0) bt)
                         (norm_tierd_vload_copy_aux (fun id0 => sc_stmt_reads_id id0 (norm_tierd_vload_copy_aux after s2) || after id0) bf)) = true)
          by (simpl; rewrite Hf, orb_true_r; reflexivity).
        pose proof (IHs1 _ _ Hif0) as H1; simpl in H1; rewrite H1; reflexivity.
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [apply orb_true_iff in Hrd as [Hrd|Hrd]; [rewrite Hrd; reflexivity | rewrite (IHs1 _ _ Hrd), orb_true_r; reflexivity]
      |rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [rewrite (IHs1 _ _ Hrd); reflexivity | rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    apply orb_r; match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id1 => sc_cases_reads_id id1 cs || after id1) in Hcs; clearbody la;
      clear - Hca Hcs; induction cs as [|[k b] tl IHc]; simpl in *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [Hb0|Htl0];
        [rewrite (Hb la id Hb0); reflexivity | rewrite (IHc Htl Htl0), orb_true_r; reflexivity] end.
  - apply IHs in Hrd; exact Hrd.
Qed.

Lemma try_vload_cast_branch_seq_sound : forall fe ge e after P br rest,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (KSSeq (try_vload_cast_branch after br rest) rest) (KSSeq br rest) P.
Proof.
  intros fe ge e after P br; induction br using clight_stmt_ind_full; intros rest Hna;
    cbn [try_vload_cast_branch]; try apply clight_te_sim_id.
  assert (Hrec : clight_te_sim fe ge e (KSSeq (KSSeq br1 (try_vload_cast_branch after br2 rest)) rest)
                                       (KSSeq (KSSeq br1 br2) rest) P).
  { intros le1 le2 m tr le1' m' out Hx Hag.
    destruct (clight_te_sim_id fe ge e (KSSeq (KSSeq br1 (try_vload_cast_branch after br2 rest)) rest) P _ _ _ _ _ _ _ Hx Hag)
      as [le2a [Hx2 HagA]].
    simpl in Hx2; inv Hx2.
    - lazymatch goal with
      | Hs12 : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Ssequence _ _) _ ?lm ?m1 ClightBigstep.Out_normal,
        Hr : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (to_clight_stmt rest) _ le2a m' out |- _ =>
        inv Hs12; [|contradiction];
        lazymatch goal with
        | Ha : ClightBigstep.exec_stmt _ _ _ le2 m (to_clight_stmt br1) ?t1 ?la ?ma ClightBigstep.Out_normal,
          Hb : ClightBigstep.exec_stmt _ _ _ ?la ?ma (to_clight_stmt (try_vload_cast_branch after br2 rest)) ?t2 ?lm ?m1 ClightBigstep.Out_normal |- _ =>
          assert (Hbr : ClightBigstep.exec_stmt fe ge e la ma (to_clight_stmt (KSSeq (try_vload_cast_branch after br2 rest) rest)) (t2 ** _) le2a m' out)
            by (simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hb | exact Hr]);
          destruct (IHbr2 rest Hna _ _ _ _ _ _ _ Hbr (te_agree_on_refl _ _)) as [le2' [Hbr' Hag']];
          simpl in Hbr'; inv Hbr';
          [ lazymatch goal with Heq_t : _ ** _ = t2 ** _ |- _ =>
              exists le2'; split;
              [simpl; rewrite Eapp_assoc, <- Heq_t, <- Eapp_assoc;
               eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sseq_1; [exact Ha | eassumption] | eassumption]
              |intros id Hid; rewrite (HagA id Hid); exact (Hag' id Hid)] end
          | exists le2'; split;
            [simpl; rewrite Eapp_assoc; eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sseq_1; [exact Ha | eassumption] | assumption]
            |intros id Hid; rewrite (HagA id Hid); exact (Hag' id Hid)] ] end end.
    - lazymatch goal with
      | Hs12 : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Ssequence _ _) tr le2a m' out,
        Hno : out <> ClightBigstep.Out_normal |- _ =>
        inv Hs12;
        [ lazymatch goal with
          | Ha : ClightBigstep.exec_stmt _ _ _ le2 m (to_clight_stmt br1) ?t1 ?la ?ma ClightBigstep.Out_normal,
            Hb : ClightBigstep.exec_stmt _ _ _ ?la ?ma (to_clight_stmt (try_vload_cast_branch after br2 rest)) ?t2 le2a m' out |- _ =>
            assert (Hbr : ClightBigstep.exec_stmt fe ge e la ma (to_clight_stmt (KSSeq (try_vload_cast_branch after br2 rest) rest)) t2 le2a m' out)
              by (simpl; eapply ClightBigstep.exec_Sseq_2; [exact Hb | exact Hno]);
            destruct (IHbr2 rest Hna _ _ _ _ _ _ _ Hbr (te_agree_on_refl _ _)) as [le2' [Hbr' Hag']];
            simpl in Hbr'; inv Hbr';
            [ exists le2'; split;
              [simpl; rewrite <- Eapp_assoc; eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sseq_1; [exact Ha | eassumption] | eassumption]
              |intros id Hid; rewrite (HagA id Hid); exact (Hag' id Hid)]
            | exists le2'; split;
              [simpl; eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sseq_1; [exact Ha | eassumption] | assumption]
              |intros id Hid; rewrite (HagA id Hid); exact (Hag' id Hid)] ] end
        | exists le2a; split; [simpl; eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Hno] | exact HagA] ] end. }
  destruct br1 as [| | | |k1 addr ty| | | | | | | | | | |]; try exact Hrec.
  destruct br2 as [| |k2 e2| | | | | | | | | | | | |]; try exact Hrec.
  destruct e2 as [| | | | | | | | | |e0 ty2| | |]; try exact Hrec.
  destruct e0 as [| | | | |k1' ty1| | | | | | | |]; try exact Hrec.
  destruct (Z.gtb k1 0 && Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
            negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
            negb (after (pos_of_z k1)) && negb (sc_stmt_reads_id (pos_of_z k1) rest) &&
            is_ptr_btype ty1 && is_ptr_btype ty2 &&
            stmt_forces_ptr_defined k2 rest) eqn:Eg; [|apply clight_te_sim_id].
  repeat rewrite andb_true_iff in Eg;
    destruct Eg as [[[[[[[[_ _] Heq] Hne] Haf] Hnr] Ht1] Ht2] Hfd].
  apply Pos.eqb_eq in Heq; apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne;
    apply negb_true_iff in Haf; apply negb_true_iff in Hnr.
  assert (Hnp : ~ P (pos_of_z k1)) by (exact (Hna _ Haf)).
  intros le1 le2 m tr le1' m' out Hx Hag.
  destruct (clight_te_sim_id fe ge e (KSSeq (KSVolatileLoad k2 addr ty) rest) P _ _ _ _ _ _ _ Hx Hag)
    as [le2a [HseqA HagA]].
  simpl in HseqA; inv HseqA;
    [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sbuiltin _ _ _ _) _ _ _ _ |- _ => inv H; contradiction end].
  lazymatch goal with
  | Hvl : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sbuiltin _ _ _ _) ?tv ?lm ?m1 ClightBigstep.Out_normal,
    Hr : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (to_clight_stmt rest) ?tr2 le2a m' out |- _ =>
    inv Hvl; cbn [Clight.set_opttemp] in Hr;
    destruct (stmt_forces_ptr_defined_sound _ _ _ _ _ _ _ _ _ _ _ Hfd Hr) as [vk [Hgk Hpl]];
    rewrite Maps.PTree.gss in Hgk; inv Hgk;
    set (le_s := Maps.PTree.set (pos_of_z k2) vk (Maps.PTree.set (pos_of_z k1) vk le2));
    assert (Hag_s : te_agree_on (fun id => id <> pos_of_z k1) (Maps.PTree.set (pos_of_z k2) vk le2) le_s)
      by (intros id Hid; unfold le_s; destruct (Pos.eq_dec id (pos_of_z k2)) as [->|Hne2];
          [rewrite !Maps.PTree.gss; reflexivity | rewrite !Maps.PTree.gso; try assumption; reflexivity]);
    destruct (exec_stmt_te_agree fe ge e rest _ le_s _ _ _ _ _ Hr (fun id => id <> pos_of_z k1)
                (fun id Hid Heq0 => ltac:(subst; congruence)) Hag_s) as [le_t [Hr' Hag_t]];
    exists le_t; split;
    [ simpl; eapply ClightBigstep.exec_Sseq_1;
      [ rewrite <- (E0_right tv); eapply ClightBigstep.exec_Sseq_1;
        [ eapply ClightBigstep.exec_Sbuiltin; eassumption
        | eapply ClightBigstep.exec_Sset; eapply Clight.eval_Ecast;
          [ apply Clight.eval_Etempvar; cbn [Clight.set_opttemp]; rewrite <- Heq, Maps.PTree.gss; reflexivity
          | exact (sem_cast_ptr_ptr_id _ _ _ _ Ht1 Ht2 Hpl) ] ]
      | exact Hr' ]
    | intros id Hid; rewrite (HagA id Hid); exact (Hag_t id (fun Heq0 => ltac:(subst; exact (Hnp Hid)))) ] end.
Qed.

Lemma norm_tierd_vload_copy_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierd_vload_copy_aux after s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros after P Hna;
    cbn [norm_tierd_vload_copy_aux]; try apply clight_te_sim_id.
  - assert (Hgen :
      let b' := norm_tierd_vload_copy_aux after s2 in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      clight_te_sim fe ge e (KSSeq (norm_tierd_vload_copy_aux la s1) b') (KSSeq s1 s2) P)
      by (intros b' la; apply clight_te_sim_seq;
          [apply IHs1; intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha];
            [congruence | exact (Hna id Ha Hp)]
          |apply IHs2; exact Hna]).
    destruct s1 as [| | | |k1 addr ty| | |c bt bf| | | | | | | |]; try exact Hgen.
    + set (r' := norm_tierd_vload_copy_aux after s2).
      assert (Hdef : clight_te_sim fe ge e (KSSeq (KSVolatileLoad k1 addr ty) r') (KSSeq (KSVolatileLoad k1 addr ty) s2) P)
        by (apply clight_te_sim_seq; [apply clight_te_sim_id | apply IHs2; exact Hna]).
      destruct (Z.gtb k1 0 && negb (after (pos_of_z k1))) eqn:Ek1; [|exact Hdef].
      apply andb_true_iff in Ek1 as [_ Haf]; apply negb_true_iff in Haf.
      assert (Hnp : ~ P (pos_of_z k1)) by (exact (Hna _ Haf)).
      destruct r' as [| |k2 e2| | | |t1 t2| | | | | | | | |] eqn:Er; try exact Hdef.
      * destruct e2 as [| | | | |k1' ty1| | | | | | | |]; try exact Hdef.
        destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
                  negb (Pos.eqb (pos_of_z k1) (pos_of_z k2))) eqn:Eg; [|exact Hdef].
        repeat rewrite andb_true_iff in Eg; destruct Eg as [[_ Heq] Hne].
        apply Pos.eqb_eq in Heq; apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne.
        intros le1 le2 m tr le1' m' out Hx Hag.
        destruct (clight_te_sim_id fe ge e (KSVolatileLoad k2 addr ty) P _ _ _ _ _ _ _ Hx Hag)
          as [le2a [Hvl HagA]].
        simpl in Hvl; inv Hvl.
        assert (Hseq_r' : ClightBigstep.exec_stmt fe ge e le2 m
          (to_clight_stmt (KSSeq (KSVolatileLoad k1 addr ty) (KSSet k2 (KETemp k1' ty1))))
          tr (Maps.PTree.set (pos_of_z k2) vres (Maps.PTree.set (pos_of_z k1) vres le2)) m' ClightBigstep.Out_normal).
        { simpl; rewrite <- (E0_right tr); eapply ClightBigstep.exec_Sseq_1.
          - eapply ClightBigstep.exec_Sbuiltin; eassumption.
          - eapply ClightBigstep.exec_Sset; apply Clight.eval_Etempvar; rewrite <- Heq, Maps.PTree.gss; reflexivity. }
        simpl in Hseq_r'; inv Hseq_r';
          [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sbuiltin _ _ _ _) _ _ _ _ |- _ => inv H; contradiction end].
        lazymatch goal with
        | Hv0 : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sbuiltin _ _ _ _) ?t1 ?lm ?m1 ClightBigstep.Out_normal,
          Hs0 : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (Clight.Sset _ _) ?t2 _ m' ClightBigstep.Out_normal |- _ =>
          assert (Hr0 : ClightBigstep.exec_stmt fe ge e lm m1 (to_clight_stmt (norm_tierd_vload_copy_aux after s2))
                          t2 (Maps.PTree.set (pos_of_z k2) vres (Maps.PTree.set (pos_of_z k1) vres le2)) m' ClightBigstep.Out_normal)
            by (change (norm_tierd_vload_copy_aux after s2) with r'; rewrite Er; exact Hs0);
          destruct (IHs2 after P Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]];
          exists le2'; split;
          [ eapply ClightBigstep.exec_Sseq_1; [exact Hv0 | exact Hs2]
          | intros id Hid; rewrite (HagA id Hid); rewrite <- (Hag2 id Hid);
            cbn [Clight.set_opttemp];
            destruct (Pos.eq_dec id (pos_of_z k2)) as [->|Hne2];
            [rewrite !Maps.PTree.gss; reflexivity
            |rewrite !Maps.PTree.gso by exact Hne2; rewrite Maps.PTree.gso; [reflexivity | intro Heq1; subst; exact (Hnp Hid)]] ] end.
      * destruct t1 as [| |k2 e2| | | | | | | | | | | | |]; try exact Hdef.
        destruct e2 as [| | | | |k1' ty1| | | | |e0 ty2| | |]; try exact Hdef.
        -- destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
                     negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
                     negb (sc_stmt_reads_id (pos_of_z k1) t2)) eqn:Eg; [|exact Hdef].
           repeat rewrite andb_true_iff in Eg; destruct Eg as [[[_ Heq] Hne] Hnr2].
           apply Pos.eqb_eq in Heq; apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne; apply negb_true_iff in Hnr2.
           intros le1 le2 m tr le1' m' out Hx Hag.
           destruct (clight_te_sim_id fe ge e (KSSeq (KSVolatileLoad k2 addr ty) t2) P _ _ _ _ _ _ _ Hx Hag)
             as [le2a [HseqA HagA]].
           simpl in HseqA; inv HseqA;
             [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sbuiltin _ _ _ _) _ _ _ _ |- _ => inv H; contradiction end].
           lazymatch goal with
           | Hvl : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sbuiltin _ _ _ _) ?tv ?lm ?m1 ClightBigstep.Out_normal,
             Ht2 : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (to_clight_stmt t2) ?tt2 le2a m' out |- _ =>
             inv Hvl; cbn [Clight.set_opttemp] in Ht2;
             set (le_s := Maps.PTree.set (pos_of_z k2) vres (Maps.PTree.set (pos_of_z k1) vres le2));
             assert (Hag_s : te_agree_on (fun id => id <> pos_of_z k1) (Maps.PTree.set (pos_of_z k2) vres le2) le_s)
               by (intros id Hid; unfold le_s; destruct (Pos.eq_dec id (pos_of_z k2)) as [->|Hne2];
                   [rewrite !Maps.PTree.gss; reflexivity | rewrite !Maps.PTree.gso; try assumption; reflexivity]);
             destruct (exec_stmt_te_agree fe ge e t2 _ le_s _ _ _ _ _ Ht2 (fun id => id <> pos_of_z k1)
                         (fun id Hid Heq0 => ltac:(subst; congruence)) Hag_s) as [le_t [Ht2' Hag_t]];
             assert (Hr0 : ClightBigstep.exec_stmt fe ge e (Maps.PTree.set (pos_of_z k1) vres le2) m1
                             (to_clight_stmt (norm_tierd_vload_copy_aux after s2)) tt2 le_t m' out)
               by (change (norm_tierd_vload_copy_aux after s2) with r'; rewrite Er; simpl;
                   rewrite <- (E0_left tt2); eapply ClightBigstep.exec_Sseq_1;
                     [ eapply ClightBigstep.exec_Sset; apply Clight.eval_Etempvar; rewrite <- Heq, Maps.PTree.gss; reflexivity
                     | exact Ht2' ]);
             destruct (IHs2 after P Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]];
             exists le2'; split;
             [ simpl; eapply ClightBigstep.exec_Sseq_1;
                 [eapply ClightBigstep.exec_Sbuiltin; eassumption | exact Hs2]
             | intros id Hid; rewrite (HagA id Hid), (Hag_t id (fun Heq0 => ltac:(subst; exact (Hnp Hid))));
               exact (Hag2 id Hid) ] end.
        -- destruct e0 as [| | | | |k1' ty1| | | | | | | |]; try exact Hdef.
           destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
                     negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
                     negb (sc_stmt_reads_id (pos_of_z k1) t2) &&
                     is_ptr_btype ty1 && is_ptr_btype ty2 &&
                     stmt_forces_ptr_defined k2 t2) eqn:Eg; [|exact Hdef].
           repeat rewrite andb_true_iff in Eg;
             destruct Eg as [[[[[[_ Heq] Hne] Hnr2] Hty1] Hty2] Hfd].
           apply Pos.eqb_eq in Heq; apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne;
             apply negb_true_iff in Hnr2.
           intros le1 le2 m tr le1' m' out Hx Hag.
           destruct (clight_te_sim_id fe ge e (KSSeq (KSVolatileLoad k2 addr ty) t2) P _ _ _ _ _ _ _ Hx Hag)
             as [le2a [HseqA HagA]].
           simpl in HseqA; inv HseqA;
             [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sbuiltin _ _ _ _) _ _ _ _ |- _ => inv H; contradiction end].
           lazymatch goal with
           | Hvl : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sbuiltin _ _ _ _) ?tv ?lm ?m1 ClightBigstep.Out_normal,
             Ht2 : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (to_clight_stmt t2) ?tt2 le2a m' out |- _ =>
             inv Hvl; cbn [Clight.set_opttemp] in Ht2;
             destruct (stmt_forces_ptr_defined_sound _ _ _ _ _ _ _ _ _ _ _ Hfd Ht2) as [vk [Hgk Hpl]];
             rewrite Maps.PTree.gss in Hgk; inv Hgk;
             set (le_s := Maps.PTree.set (pos_of_z k2) vk (Maps.PTree.set (pos_of_z k1) vk le2));
             assert (Hag_s : te_agree_on (fun id => id <> pos_of_z k1) (Maps.PTree.set (pos_of_z k2) vk le2) le_s)
               by (intros id Hid; unfold le_s; destruct (Pos.eq_dec id (pos_of_z k2)) as [->|Hne2];
                   [rewrite !Maps.PTree.gss; reflexivity | rewrite !Maps.PTree.gso; try assumption; reflexivity]);
             destruct (exec_stmt_te_agree fe ge e t2 _ le_s _ _ _ _ _ Ht2 (fun id => id <> pos_of_z k1)
                         (fun id Hid Heq0 => ltac:(subst; congruence)) Hag_s) as [le_t [Ht2' Hag_t]];
             assert (Hr0 : ClightBigstep.exec_stmt fe ge e (Maps.PTree.set (pos_of_z k1) vk le2) m1
                             (to_clight_stmt (norm_tierd_vload_copy_aux after s2)) tt2 le_t m' out)
               by (change (norm_tierd_vload_copy_aux after s2) with r'; rewrite Er; simpl;
                   rewrite <- (E0_left tt2); eapply ClightBigstep.exec_Sseq_1;
                     [ eapply ClightBigstep.exec_Sset; eapply Clight.eval_Ecast;
                       [ apply Clight.eval_Etempvar; rewrite <- Heq, Maps.PTree.gss; reflexivity
                       | exact (sem_cast_ptr_ptr_id _ _ _ _ Hty1 Hty2 Hpl) ]
                     | exact Ht2' ]);
             destruct (IHs2 after P Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]];
             exists le2'; split;
             [ simpl; eapply ClightBigstep.exec_Sseq_1;
                 [eapply ClightBigstep.exec_Sbuiltin; eassumption | exact Hs2]
             | intros id Hid; rewrite (HagA id Hid), (Hag_t id (fun Heq0 => ltac:(subst; exact (Hnp Hid))));
               exact (Hag2 id Hid) ] end.
    + set (rest' := norm_tierd_vload_copy_aux after s2).
      set (la := fun id => sc_stmt_reads_id id rest' || after id).
      set (bt0 := norm_tierd_vload_copy_aux la bt).
      set (bf0 := norm_tierd_vload_copy_aux la bf).
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (clight_te_sim_id fe ge e
                  (KSSeq (KSIf c (try_vload_cast_branch after bt0 rest')
                                 (try_vload_cast_branch after bf0 rest')) rest') P _ _ _ _ _ _ _ Hx Hag)
        as [le2a [Hx2 HagA]].
      assert (Hmid : exists lm',
        ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSSeq (KSIf c bt0 bf0) rest')) tr lm' m' out /\
        te_agree_on P le2a lm').
      { simpl in Hx2; inv Hx2.
        - lazymatch goal with
          | Hif : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sifthenelse _ _ _) ?t1 ?lm ?m1 ClightBigstep.Out_normal,
            Hr : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (to_clight_stmt rest') ?t2 le2a m' out |- _ =>
            inv Hif; destruct b;
            [ assert (Hseq1 : ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSSeq (try_vload_cast_branch after bt0 rest') rest')) (t1 ** t2) le2a m' out)
                by (simpl; eapply ClightBigstep.exec_Sseq_1; eassumption);
              destruct (try_vload_cast_branch_seq_sound fe ge e after P bt0 rest' Hna _ _ _ _ _ _ _ Hseq1 (te_agree_on_refl _ _))
                as [le2' [Hs2 Hag2]];
              simpl in Hs2; inv Hs2;
              [ exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption | eassumption] | exact Hag2]
              | exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption | assumption] | exact Hag2] ]
            | assert (Hseq1 : ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSSeq (try_vload_cast_branch after bf0 rest') rest')) (t1 ** t2) le2a m' out)
                by (simpl; eapply ClightBigstep.exec_Sseq_1; eassumption);
              destruct (try_vload_cast_branch_seq_sound fe ge e after P bf0 rest' Hna _ _ _ _ _ _ _ Hseq1 (te_agree_on_refl _ _))
                as [le2' [Hs2 Hag2]];
              simpl in Hs2; inv Hs2;
              [ exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption | eassumption] | exact Hag2]
              | exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption | assumption] | exact Hag2] ] ] end.
        - lazymatch goal with
          | Hif : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sifthenelse _ _ _) tr le2a m' out,
            Hno : out <> ClightBigstep.Out_normal |- _ =>
            inv Hif; destruct b;
            [ assert (Hseq1 : ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSSeq (try_vload_cast_branch after bt0 rest') rest')) tr le2a m' out)
                by (simpl; eapply ClightBigstep.exec_Sseq_2; eassumption);
              destruct (try_vload_cast_branch_seq_sound fe ge e after P bt0 rest' Hna _ _ _ _ _ _ _ Hseq1 (te_agree_on_refl _ _))
                as [le2' [Hs2 Hag2]];
              simpl in Hs2; inv Hs2;
              [ exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption | eassumption] | exact Hag2]
              | exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption | assumption] | exact Hag2] ]
            | assert (Hseq1 : ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSSeq (try_vload_cast_branch after bf0 rest') rest')) tr le2a m' out)
                by (simpl; eapply ClightBigstep.exec_Sseq_2; eassumption);
              destruct (try_vload_cast_branch_seq_sound fe ge e after P bf0 rest' Hna _ _ _ _ _ _ _ Hseq1 (te_agree_on_refl _ _))
                as [le2' [Hs2 Hag2]];
              simpl in Hs2; inv Hs2;
              [ exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption | eassumption] | exact Hag2]
              | exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption | assumption] | exact Hag2] ] ] end. }
      destruct Hmid as [lm' [H0 Hag0]].
      destruct (Hgen _ _ _ _ _ _ _ H0 (te_agree_on_refl _ _)) as [le2' [Hfin Hagfin]].
      exists le2'; split; [exact Hfin | intros id Hid; rewrite (HagA id Hid), (Hag0 id Hid); exact (Hagfin id Hid)].
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2]; exact Hna.
  - apply clight_te_sim_loop; [apply IHs1 | apply IHs2];
      intros id Hf [Hr1|[Hr2|Hp]];
      repeat rewrite orb_false_iff in Hf; destruct Hf as [[Hb Hi] Ha];
      try (apply norm_tierd_vload_copy_aux_reads_sub in Hr1; congruence);
      try (apply norm_tierd_vload_copy_aux_reads_sub in Hr2; congruence);
      exact (Hna id Ha Hp).
  - apply clight_te_sim_switch.
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id => sc_cases_reads_id id cs || after id);
      eapply clight_cases_all_mono; [|exact Hca];
      intros b Hb; apply Hb; intros id Hf [Hcs|Hp];
      unfold la in Hf; apply orb_false_iff in Hf as [Hc Ha];
      [pose proof (sc_cases_reads_id_map_sub (norm_tierd_vload_copy_aux la) cs id
                     (fun b0 H0 => norm_tierd_vload_copy_aux_reads_sub b0 la id H0) Hcs); congruence
      |exact (Hna id Ha Hp)] end.
  - intros le1 le2 m tr le1' m' out Hx; simpl in Hx; inv Hx.
Qed.

Theorem norm_tierd_vload_copy_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_vload_copy_clight s)) tr le' m' out ->
  exists le0, ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le0 m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierd_vload_copy_aux_sound fe ge e s (fun _ => false) (fun _ => False)
              (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _))
    as [le0 [H0 _]].
  exists le0; exact H0.
Qed.

(* ========================================================================= *)
(* 2. Self-cast-set collapse, const bool fold, & deref ptr-cast strip        *)
(* ========================================================================= *)

Definition rewrite_self_cast_set_clight (a b : clight_stmt) : clight_stmt :=
  match a, b with
  | KSSet t1 e, KSSet t2 (KECast (KETemp t3 ty1) ty2) =>
      if Pos.eqb (pos_of_z t1) (pos_of_z t2) && Pos.eqb (pos_of_z t1) (pos_of_z t3) &&
         btype_eqb (clight_typeof e) ty1 then
        KSSet t1 (KECast e ty2)
      else KSSeq a b
  | KSSet t1 e, KSSeq (KSSet t2 (KECast (KETemp t3 ty1) ty2)) rest =>
      if Pos.eqb (pos_of_z t1) (pos_of_z t2) && Pos.eqb (pos_of_z t1) (pos_of_z t3) &&
         btype_eqb (clight_typeof e) ty1 then
        KSSeq (KSSet t1 (KECast e ty2)) rest
      else KSSeq a b
  | _, _ => KSSeq a b
  end.

Fixpoint norm_tierd_self_cast_set_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq a b =>
      rewrite_self_cast_set_clight
        (norm_tierd_self_cast_set_clight a)
        (norm_tierd_self_cast_set_clight b)
  | KSIf c t f => KSIf c (norm_tierd_self_cast_set_clight t) (norm_tierd_self_cast_set_clight f)
  | KSLoop b i => KSLoop (norm_tierd_self_cast_set_clight b) (norm_tierd_self_cast_set_clight i)
  | KSSwitch c cs =>
      KSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_self_cast_set_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_self_cast_set_clight b)
  | other => other
  end.

Lemma ptree_set_override : forall (A : Type) k (v1 v2 : A) t,
  Maps.PTree.set k v2 (Maps.PTree.set k v1 t) = Maps.PTree.set k v2 t.
Proof.
  intros A k v1 v2 t; apply Maps.PTree.extensionality; intro i.
  destruct (Pos.eq_dec i k) as [->|Hne];
    [rewrite !Maps.PTree.gss; reflexivity | rewrite !Maps.PTree.gso by exact Hne; reflexivity].
Qed.

Lemma rewrite_self_cast_set_clight_sound : forall fe ge e a b le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (rewrite_self_cast_set_clight a b)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq a b)) tr le' m' out.
Proof.
  intros fe ge e a b le m tr le' m' out Hx; unfold rewrite_self_cast_set_clight in Hx.
  destruct a as [| |t1 ex| | | | | | | | | | | | |]; try exact Hx.
  destruct b as [| |t2 e2| | | |b1 b2| | | | | | | | |]; try exact Hx.
  - destruct e2 as [| | | | | | | | | |inner ty2| | |]; try exact Hx.
    destruct inner as [| | | | |t3 ty1| | | | | | | |]; try exact Hx.
    destruct (Pos.eqb (pos_of_z t1) (pos_of_z t2) && Pos.eqb (pos_of_z t1) (pos_of_z t3) &&
              btype_eqb (clight_typeof ex) ty1) eqn:Eg; [|exact Hx].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[H12 H13] Hty].
    apply Pos.eqb_eq in H12; apply Pos.eqb_eq in H13; apply btype_eqb_eq in Hty; subst ty1.
    simpl in Hx |- *; inv Hx;
      lazymatch goal with Hc : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) _ |- _ => inv_eval Hc end.
    lazymatch goal with He0 : Clight.eval_expr _ _ _ _ (to_clight_expr ex) ?v1,
                        Hca : Cop.sem_cast ?v1 _ _ _ = Some ?v |- _ =>
      rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact He0|];
      rewrite <- H12, <- (ptree_set_override _ (pos_of_z t1) v1 v le);
      eapply ClightBigstep.exec_Sset; eapply Clight.eval_Ecast;
        [rewrite <- H13; apply Clight.eval_Etempvar; apply Maps.PTree.gss
        |rewrite to_clight_expr_typeof in *; exact Hca] end.
  - destruct b1 as [| |t2 e2| | | | | | | | | | | | |]; try exact Hx.
    destruct e2 as [| | | | | | | | | |inner ty2| | |]; try exact Hx.
    destruct inner as [| | | | |t3 ty1| | | | | | | |]; try exact Hx.
    destruct (Pos.eqb (pos_of_z t1) (pos_of_z t2) && Pos.eqb (pos_of_z t1) (pos_of_z t3) &&
              btype_eqb (clight_typeof ex) ty1) eqn:Eg; [|exact Hx].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[H12 H13] Hty].
    apply Pos.eqb_eq in H12; apply Pos.eqb_eq in H13; apply btype_eqb_eq in Hty; subst ty1.
    simpl in Hx |- *; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with Hs : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sset _ _) _ ?lm ?m1 ClightBigstep.Out_normal,
                        Hr : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (to_clight_stmt b2) ?tr2 le' m' out |- _ =>
      inv Hs;
      lazymatch goal with Hc : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) _ |- _ => inv_eval Hc end;
      lazymatch goal with He0 : Clight.eval_expr _ _ _ _ (to_clight_expr ex) ?v1,
                          Hca : Cop.sem_cast ?v1 _ _ _ = Some ?v |- _ =>
        rewrite <- (E0_left tr2); eapply ClightBigstep.exec_Sseq_1;
        [eapply ClightBigstep.exec_Sset; exact He0
        |rewrite <- (E0_left tr2); eapply ClightBigstep.exec_Sseq_1;
          [rewrite <- H12; eapply ClightBigstep.exec_Sset; eapply Clight.eval_Ecast;
             [rewrite <- H13; apply Clight.eval_Etempvar; apply Maps.PTree.gss
             |rewrite to_clight_expr_typeof in *; exact Hca]
          |rewrite ptree_set_override; exact Hr]] end end.
Qed.

Theorem norm_tierd_self_cast_set_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_self_cast_set_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierd_self_cast_set_clight] in *; try exact Hx.
  - apply rewrite_self_cast_set_clight_sound in Hx; simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx; inv Hx; econstructor; [eassumption | eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ cases |- _ =>
      clear - Hca; induction cases as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

(* Pure constant bool/int cast & `!const` folding + deref ptr-cast strip *)

Fixpoint norm_tierd_expr_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEDeref a ty =>
      match norm_tierd_expr_clight a with
      | KECast inner (BTpointer pt2 false) =>
          match clight_typeof inner with
          | BTpointer pt1 false =>
              if btype_eqb pt1 pt2 then KEDeref inner ty
              else KEDeref (KECast inner (BTpointer pt2 false)) ty
          | _ => KEDeref (KECast inner (BTpointer pt2 false)) ty
          end
      | a' => KEDeref a' ty
      end
  | KEAddrof a ty => KEAddrof (norm_tierd_expr_clight a) ty
  | KEUnop BNotbool a (BTint BI32 BSigned false) =>
      match norm_tierd_expr_clight a with
      | KEConstInt v (BTint _ _ false) =>
          KEConstInt (if Z.eqb (Z.modulo v 4294967296) 0 then 1 else 0) (BTint BI32 BSigned false)
      | a' => KEUnop BNotbool a' (BTint BI32 BSigned false)
      end
  | KEUnop op a ty => KEUnop op (norm_tierd_expr_clight a) ty
  | KEBinop op a b ty => KEBinop op (norm_tierd_expr_clight a) (norm_tierd_expr_clight b) ty
  | KECast a ty =>
      let a' := norm_tierd_expr_clight a in
      match a', ty with
      | KEConstInt v (BTint BI32 sg false), BTint BI32 sg' false =>
          if bsignedness_eqb sg sg' then KEConstInt v (BTint BI32 sg false)
          else KECast a' ty
      | KEConstInt v (BTint _ _ false), BTint BIBool BUnsigned false =>
          KEConstInt (if Z.eqb (Z.modulo v 4294967296) 0 then 0 else 1) (BTint BIBool BUnsigned false)
      | _, _ => KECast a' ty
      end
  | KEField a f ty => KEField (norm_tierd_expr_clight a) f ty
  | other => other
  end.

Fixpoint norm_tierd_stmt_expr_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv rhs => KSAssign (norm_tierd_expr_clight lv) (norm_tierd_expr_clight rhs)
  | KSSet t rhs => KSSet t (norm_tierd_expr_clight rhs)
  | KSCall r fn args => KSCall r (norm_tierd_expr_clight fn) (map norm_tierd_expr_clight args)
  | KSVolatileLoad r addr ty => KSVolatileLoad r (norm_tierd_expr_clight addr) ty
  | KSVolatileStore addr rhs ty => KSVolatileStore (norm_tierd_expr_clight addr) (norm_tierd_expr_clight rhs) ty
  | KSSeq a b => KSSeq (norm_tierd_stmt_expr_clight a) (norm_tierd_stmt_expr_clight b)
  | KSIf c t f => KSIf (norm_tierd_expr_clight c) (norm_tierd_stmt_expr_clight t) (norm_tierd_stmt_expr_clight f)
  | KSLoop b i => KSLoop (norm_tierd_stmt_expr_clight b) (norm_tierd_stmt_expr_clight i)
  | KSSwitch c cs =>
      KSSwitch (norm_tierd_expr_clight c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_stmt_expr_clight b) :: go tl end) cs)
  | KSReturn oe => KSReturn (option_map norm_tierd_expr_clight oe)
  | KSLabel l b => KSLabel l (norm_tierd_stmt_expr_clight b)
  | other => other
  end.

Lemma norm_tierd_expr_clight_typeof : forall e,
  clight_typeof (norm_tierd_expr_clight e) = clight_typeof e.
Proof.
  induction e; simpl; try reflexivity.
  - destruct (norm_tierd_expr_clight e) as [| | | | | | | | | |e0 ty0| | |]; try reflexivity.
    destruct ty0 as [| | | |pt2 [|]| | | |]; try reflexivity.
    destruct (clight_typeof e0) as [| | | |pt1 [|]| | | |]; try reflexivity.
    destruct (btype_eqb pt1 pt2); reflexivity.
  - destruct op; try reflexivity.
    destruct ty as [|[] [] [|]| | | | | | |]; try reflexivity.
    destruct (norm_tierd_expr_clight e) as [v [|? ? [|]| | | | | | |]| | | | | | | | | | | | |]; reflexivity.
  - destruct (norm_tierd_expr_clight e) as [v [|[] sg [|]| | | | | | |]| | | | | | | | | | | | |];
      destruct ty as [|[] [] [|]| | | | | | |]; simpl; try reflexivity;
      destruct sg; reflexivity.
Qed.

Lemma norm_tierd_expr_clight_eval : forall ge eenv le m a,
  (forall v, Clight.eval_expr ge eenv le m (to_clight_expr (norm_tierd_expr_clight a)) v ->
             Clight.eval_expr ge eenv le m (to_clight_expr a) v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_tierd_expr_clight a)) loc ofs bf ->
                      Clight.eval_lvalue ge eenv le m (to_clight_expr a) loc ofs bf).
Proof.
  intros ge eenv le m a; induction a; split; intros; try exact H.
  - (* KEDeref rval *)
    assert (Hbase : forall a',
      Clight.eval_expr ge eenv le m (to_clight_expr (KEDeref a' ty)) v ->
      (forall v0, Clight.eval_expr ge eenv le m (to_clight_expr a') v0 -> Clight.eval_expr ge eenv le m (to_clight_expr a) v0) ->
      Clight.eval_expr ge eenv le m (to_clight_expr (KEDeref a ty)) v).
    { intros a' Hev Hsub; simpl in Hev |- *; inv Hev;
        lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _ |- _ =>
          inv Hlv; eapply Clight.eval_Elvalue; [constructor; apply Hsub; eassumption | eassumption] end. }
    cbn [norm_tierd_expr_clight] in H; revert H; destruct (norm_tierd_expr_clight a) as [| | | | | | | | | |inner ty0| | |] eqn:Ea; intro H; cbv iota in H;
      try (eapply Hbase; [exact H | exact (proj1 IHa)]).
    revert H; destruct ty0 as [| | | |pt2 [|]| | | |]; intro H; cbv iota in H;
      try (eapply Hbase; [exact H | exact (proj1 IHa)]).
    revert H; destruct (clight_typeof inner) as [| | | |pt1 [|]| | | |] eqn:Hti; intro H; cbv iota in H;
      try (eapply Hbase; [exact H | exact (proj1 IHa)]).
    revert H; destruct (btype_eqb pt1 pt2) eqn:Ept; intro H; cbv iota in H;
      [|eapply Hbase; [exact H | exact (proj1 IHa)]].
    simpl in H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _ |- _ =>
      inv Hlv end.
    eapply Clight.eval_Elvalue; [constructor | eassumption].
    apply (proj1 IHa); simpl.
    eapply Clight.eval_Ecast; [eassumption|].
    rewrite to_clight_expr_typeof, Hti; unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity.
  - (* KEDeref lval *)
    cbn [norm_tierd_expr_clight] in H; revert H; destruct (norm_tierd_expr_clight a) as [| | | | | | | | | |inner ty0| | |] eqn:Ea; intro H; cbv iota in H;
      try (simpl in H |- *; inv H; constructor; apply (proj1 IHa); eassumption).
    revert H; destruct ty0 as [| | | |pt2 [|]| | | |]; intro H; cbv iota in H;
      try (simpl in H |- *; inv H; constructor; apply (proj1 IHa); eassumption).
    revert H; destruct (clight_typeof inner) as [| | | |pt1 [|]| | | |] eqn:Hti; intro H; cbv iota in H;
      try (simpl in H |- *; inv H; constructor; apply (proj1 IHa); eassumption).
    revert H; destruct (btype_eqb pt1 pt2) eqn:Ept; intro H; cbv iota in H;
      [|simpl in H |- *; inv H; constructor; apply (proj1 IHa); eassumption].
    simpl in H |- *; inv H; constructor; apply (proj1 IHa); simpl.
    eapply Clight.eval_Ecast; [eassumption|].
    rewrite to_clight_expr_typeof, Hti; unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity.
  - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv Hl end];
      constructor; apply (proj2 IHa); eassumption.
  - simpl in H; inv H.
  - (* KEUnop rval *)
    assert (Hdef : Clight.eval_expr ge eenv le m (to_clight_expr (KEUnop op (norm_tierd_expr_clight a) ty)) v ->
                   Clight.eval_expr ge eenv le m (to_clight_expr (KEUnop op a ty)) v).
    { intros Hev; simpl in Hev |- *; inv_eval Hev; econstructor;
        [apply (proj1 IHa); eassumption | rewrite !to_clight_expr_typeof, norm_tierd_expr_clight_typeof in *; eassumption]. }
    cbn [norm_tierd_expr_clight] in H; destruct op; try (apply Hdef; exact H).
    destruct ty as [|[] [] [|]| | | | | | |]; try (apply Hdef; exact H).
    revert H; destruct (norm_tierd_expr_clight a) as [va ta| | | | | | | | | | | | |] eqn:Ea; intro H; cbv iota in H; try (apply Hdef; exact H).
    revert H; destruct ta as [|sz sg [|]| | | | | | |]; intro H; cbv iota in H; try (apply Hdef; exact H).
    inv_eval H; simpl; eapply Clight.eval_Eunop;
      [apply (proj1 IHa); constructor|].
    rewrite to_clight_expr_typeof, <- norm_tierd_expr_clight_typeof, Ea; simpl.
    unfold Cop.sem_unary_operation, Cop.sem_notbool, Cop.bool_val; destruct sz; simpl;
      unfold Int.eq; rewrite Int.unsigned_zero, Int.unsigned_repr_eq; change Int.modulus with 4294967296;
      (destruct (Z.eqb (Z.modulo va 4294967296) 0) eqn:Ez;
       [apply Z.eqb_eq in Ez; rewrite Ez, zeq_true; reflexivity
       |apply Z.eqb_neq in Ez; rewrite zeq_false by exact Ez; reflexivity]).
  - (* KEUnop lval *)
    cbn [norm_tierd_expr_clight] in H; destruct op; try (simpl in H; inv H; fail).
    destruct ty as [|[] [] [|]| | | | | | |]; try (simpl in H; inv H; fail).
    destruct (norm_tierd_expr_clight a) as [va ta| | | | | | | | | | | | |]; try (simpl in H; inv H; fail).
    destruct ta as [|sz sg [|]| | | | | | |]; simpl in H; inv H.
  - simpl in H |- *; inv_eval H; econstructor;
      [apply (proj1 IHa1); eassumption | apply (proj1 IHa2); eassumption
      | rewrite !to_clight_expr_typeof, !norm_tierd_expr_clight_typeof in *; eassumption].
  - simpl in H; inv H.
  - (* KECast rval *)
    assert (Hdef : Clight.eval_expr ge eenv le m (to_clight_expr (KECast (norm_tierd_expr_clight a) ty)) v ->
                   Clight.eval_expr ge eenv le m (to_clight_expr (KECast a ty)) v).
    { intros Hev; simpl in Hev |- *; inv_eval Hev; econstructor;
        [apply (proj1 IHa); eassumption | rewrite !to_clight_expr_typeof, norm_tierd_expr_clight_typeof in *; eassumption]. }
    cbn [norm_tierd_expr_clight] in H; cbv zeta in H; revert H;
    destruct (norm_tierd_expr_clight a) as [va ta| | | | | | | | | | | | |] eqn:Ea; intro H; cbv iota in H;
      try (apply Hdef; exact H).
    revert H; destruct ta as [|sz sg [|]| | | | | | |]; intro H;
      try (destruct sz; cbv iota in H; apply Hdef; exact H);
      try (cbv iota in H; apply Hdef; exact H).
    revert H; destruct ty as [|sz2 sg2 [|]| | | | | | |]; intro H;
      try (destruct sz, sz2, sg2; cbv iota in H; apply Hdef; exact H);
      try (destruct sz; cbv iota in H; apply Hdef; exact H).
    revert H; destruct sz, sz2; intro H; cbv iota in H; try (apply Hdef; exact H).
    + (* BI8 -> BIBool *)
      destruct sg2; [apply Hdef; exact H|].
      inv_eval H; simpl; eapply Clight.eval_Ecast; [apply (proj1 IHa); constructor|].
      rewrite to_clight_expr_typeof, <- norm_tierd_expr_clight_typeof, Ea; simpl.
      unfold Cop.sem_cast; simpl; unfold Int.eq; rewrite Int.unsigned_zero, Int.unsigned_repr_eq;
        change Int.modulus with 4294967296;
        destruct (Z.eqb (Z.modulo va 4294967296) 0) eqn:Ez;
        [apply Z.eqb_eq in Ez; rewrite Ez, zeq_true; reflexivity
        |apply Z.eqb_neq in Ez; rewrite zeq_false by exact Ez; reflexivity].
    + (* BI16 -> BIBool *)
      destruct sg2; [apply Hdef; exact H|].
      inv_eval H; simpl; eapply Clight.eval_Ecast; [apply (proj1 IHa); constructor|].
      rewrite to_clight_expr_typeof, <- norm_tierd_expr_clight_typeof, Ea; simpl.
      unfold Cop.sem_cast; simpl; unfold Int.eq; rewrite Int.unsigned_zero, Int.unsigned_repr_eq;
        change Int.modulus with 4294967296;
        destruct (Z.eqb (Z.modulo va 4294967296) 0) eqn:Ez;
        [apply Z.eqb_eq in Ez; rewrite Ez, zeq_true; reflexivity
        |apply Z.eqb_neq in Ez; rewrite zeq_false by exact Ez; reflexivity].
    + (* BI32 -> BI32 *)
      destruct (bsignedness_eqb sg sg2) eqn:Esg; [|apply Hdef; exact H].
      apply bsignedness_eqb_eq in Esg; subst sg2.
      inv_eval H; simpl; eapply Clight.eval_Ecast; [apply (proj1 IHa); constructor|].
      rewrite to_clight_expr_typeof, <- norm_tierd_expr_clight_typeof, Ea; simpl; reflexivity.
    + (* BI32 -> BIBool *)
      destruct sg2; [apply Hdef; exact H|].
      inv_eval H; simpl; eapply Clight.eval_Ecast; [apply (proj1 IHa); constructor|].
      rewrite to_clight_expr_typeof, <- norm_tierd_expr_clight_typeof, Ea; simpl.
      unfold Cop.sem_cast; simpl; unfold Int.eq; rewrite Int.unsigned_zero, Int.unsigned_repr_eq;
        change Int.modulus with 4294967296;
        destruct (Z.eqb (Z.modulo va 4294967296) 0) eqn:Ez;
        [apply Z.eqb_eq in Ez; rewrite Ez, zeq_true; reflexivity
        |apply Z.eqb_neq in Ez; rewrite zeq_false by exact Ez; reflexivity].
    + (* BIBool -> BIBool *)
      destruct sg2; [apply Hdef; exact H|].
      inv_eval H; simpl; eapply Clight.eval_Ecast; [apply (proj1 IHa); constructor|].
      rewrite to_clight_expr_typeof, <- norm_tierd_expr_clight_typeof, Ea; simpl.
      unfold Cop.sem_cast; simpl; unfold Int.eq; rewrite Int.unsigned_zero, Int.unsigned_repr_eq;
        change Int.modulus with 4294967296;
        destruct (Z.eqb (Z.modulo va 4294967296) 0) eqn:Ez;
        [apply Z.eqb_eq in Ez; rewrite Ez, zeq_true; reflexivity
        |apply Z.eqb_neq in Ez; rewrite zeq_false by exact Ez; reflexivity].
  - (* KECast lval *)
    simpl in H; destruct (norm_tierd_expr_clight a) as [va [|[] sg [|]| | | | | | |]| | | | | | | | | | | | |];
      destruct ty as [|[] [] [|]| | | | | | |]; simpl in H; try (inv H; fail);
      destruct sg; simpl in H; inv H.
  - simpl in H |- *; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      inv Hlv;
      [eapply Clight.eval_Elvalue; [eapply Clight.eval_Efield_struct; [apply (proj1 IHa); eassumption | rewrite !to_clight_expr_typeof, norm_tierd_expr_clight_typeof in *; eassumption | eassumption | eassumption] | eassumption]
      |eapply Clight.eval_Elvalue; [eapply Clight.eval_Efield_union; [apply (proj1 IHa); eassumption | rewrite !to_clight_expr_typeof, norm_tierd_expr_clight_typeof in *; eassumption | eassumption | eassumption] | eassumption]] end.
  - simpl in H |- *; inv H;
      [eapply Clight.eval_Efield_struct; [apply (proj1 IHa); eassumption | rewrite !to_clight_expr_typeof, norm_tierd_expr_clight_typeof in *; eassumption | eassumption | eassumption]
      |eapply Clight.eval_Efield_union; [apply (proj1 IHa); eassumption | rewrite !to_clight_expr_typeof, norm_tierd_expr_clight_typeof in *; eassumption | eassumption | eassumption]].
Qed.

Lemma norm_tierd_expr_clight_list_eval : forall ge eenv le m args tys vs,
  Clight.eval_exprlist ge eenv le m (map to_clight_expr (map norm_tierd_expr_clight args)) tys vs ->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr args) tys vs.
Proof.
  intros ge eenv le m args; induction args as [|a tl IH]; intros tys vs H; simpl in H |- *; inv H; [constructor|].
  econstructor;
    [apply (proj1 (norm_tierd_expr_clight_eval ge eenv le m a)); eassumption
    |rewrite !to_clight_expr_typeof, norm_tierd_expr_clight_typeof in *; eassumption
    |apply IH; eassumption].
Qed.

Theorem norm_tierd_stmt_expr_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_stmt_expr_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierd_stmt_expr_clight] in Hx; try exact Hx.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sassign;
      [apply (proj2 (norm_tierd_expr_clight_eval ge e _ _ _)); eassumption
      |apply (proj1 (norm_tierd_expr_clight_eval ge e _ _ _)); eassumption
      |rewrite !to_clight_expr_typeof, !norm_tierd_expr_clight_typeof in *; eassumption
      |rewrite !to_clight_expr_typeof, norm_tierd_expr_clight_typeof in *; eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sset;
      apply (proj1 (norm_tierd_expr_clight_eval ge e _ _ _)); eassumption.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Scall;
      [rewrite !to_clight_expr_typeof, norm_tierd_expr_clight_typeof in *; eassumption
      |apply (proj1 (norm_tierd_expr_clight_eval ge e _ _ _)); eassumption
      |apply norm_tierd_expr_clight_list_eval; eassumption
      |eassumption | eassumption | eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [apply (norm_tierd_expr_clight_list_eval ge e _ _ [_]); eassumption | eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [apply (norm_tierd_expr_clight_list_eval ge e _ _ [_; _]); eassumption | eassumption].
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse;
      [apply (proj1 (norm_tierd_expr_clight_eval ge e _ _ _)); eassumption
      |rewrite !to_clight_expr_typeof, norm_tierd_expr_clight_typeof in *; eassumption
      |apply IHs1; eassumption
      |apply (proj1 (norm_tierd_expr_clight_eval ge e _ _ _)); eassumption
      |rewrite !to_clight_expr_typeof, norm_tierd_expr_clight_typeof in *; eassumption
      |apply IHs2; eassumption].
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor;
      [apply (proj1 (norm_tierd_expr_clight_eval ge e _ _ _)); eassumption
      |rewrite !to_clight_expr_typeof, norm_tierd_expr_clight_typeof in *; eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ cases |- _ =>
      clear - Hca; induction cases as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - destruct oe as [ex|]; simpl in Hx |- *; inv Hx; [|constructor].
    rewrite to_clight_expr_typeof, norm_tierd_expr_clight_typeof, <- to_clight_expr_typeof.
    apply ClightBigstep.exec_Sreturn_some; apply (proj1 (norm_tierd_expr_clight_eval ge e _ _ ex)); eassumption.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 3. Trivial 1-iteration `do { ... } while (0)` & skip elimination          *)
(* ========================================================================= *)

Fixpoint stmt_no_loop_exit_clight (s : clight_stmt) : bool :=
  match s with
  | KSBreak | KSContinue => false
  | KSSeq a b => stmt_no_loop_exit_clight a && stmt_no_loop_exit_clight b
  | KSIf _ t f => stmt_no_loop_exit_clight t && stmt_no_loop_exit_clight f
  | KSSwitch _ cs =>
      (fix go l := match l with nil => true | (_, b) :: tl => stmt_no_loop_exit_clight b && go tl end) cs
  | KSLabel _ b => stmt_no_loop_exit_clight b
  | _ => true
  end.

Fixpoint stmt_no_loop_exit_cil (s : cil_stmt) : bool :=
  match s with
  | CSBreak | CSContinue => false
  | CSSeq a b => stmt_no_loop_exit_cil a && stmt_no_loop_exit_cil b
  | CSIf _ t f => stmt_no_loop_exit_cil t && stmt_no_loop_exit_cil f
  | CSSwitch _ cs =>
      (fix go l := match l with nil => true | (_, b) :: tl => stmt_no_loop_exit_cil b && go tl end) cs
  | CSLabel _ b => stmt_no_loop_exit_cil b
  | _ => true
  end.

Lemma stmt_no_loop_exit_clight_out : forall fe ge e s le m tr le' m' out,
  stmt_no_loop_exit_clight s = true ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out ->
  out = ClightBigstep.Out_normal \/ exists ov, out = ClightBigstep.Out_return ov.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hn Hx; simpl in Hn; try discriminate;
    try (simpl in Hx; inv Hx; [left; reflexivity]);
    try (simpl in Hx; inv Hx; right; eexists; reflexivity).
  - apply andb_true_iff in Hn as [H1 H2]; simpl in Hx; inv Hx;
      [eapply IHs2; [exact H2 | eassumption] | eapply IHs1; [exact H1 | eassumption]].
  - apply andb_true_iff in Hn as [H1 H2]; simpl in Hx; inv Hx; destruct b;
      [eapply IHs1; [exact H1 | eassumption] | eapply IHs2; [exact H2 | eassumption]].
  - clear - Hx; simpl in Hx; remember (Clight.Sloop (to_clight_stmt s1) (to_clight_stmt s2)) as sl eqn:Esl;
      induction Hx; try discriminate; inv Esl;
      [ lazymatch goal with H : ClightBigstep.out_break_or_return _ _ |- _ => inv H; [left; reflexivity | right; eexists; reflexivity] end
      | lazymatch goal with H : ClightBigstep.out_break_or_return _ _ |- _ => inv H; [left; reflexivity | right; eexists; reflexivity] end
      | exact (IHHx3 eq_refl) ].
  - simpl in Hx; inv Hx.
    assert (Hls : forall ls0,
      ls_rel (fun b1 _ => forall l0 m0 t0 l0' m0' o0,
        ClightBigstep.exec_stmt fe ge e l0 m0 b1 t0 l0' m0' o0 ->
        o0 = ClightBigstep.Out_normal \/ exists ov, o0 = ClightBigstep.Out_return ov) ls0 ls0 ->
      forall l0 m0 t0 l0' m0' o0,
        ClightBigstep.exec_stmt fe ge e l0 m0 (Clight.seq_of_labeled_statement ls0) t0 l0' m0' o0 ->
        o0 = ClightBigstep.Out_normal \/ exists ov, o0 = ClightBigstep.Out_return ov).
    { clear; induction ls0 as [|k b tl IH]; intros Hr l0 m0 t0 l0' m0' o0 H0; simpl in *;
        [inv H0; left; reflexivity|]; destruct Hr as [_ [Hb Htl]]; inv H0;
        [eapply IH; [exact Htl | eassumption] | eapply Hb; eassumption]. }
    assert (Hrel : ls_rel (fun b1 _ => forall l0 m0 t0 l0' m0' o0,
        ClightBigstep.exec_stmt fe ge e l0 m0 b1 t0 l0' m0' o0 ->
        o0 = ClightBigstep.Out_normal \/ exists ov, o0 = ClightBigstep.Out_return ov)
      ((fix to_ls l0 := match l0 with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end) cases)
      ((fix to_ls l0 := match l0 with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end) cases)).
    { match goal with Hca : clight_cases_all _ cases |- _ =>
        clear - Hca Hn; induction cases as [|[k b] tl IH]; simpl in *; [exact I|];
        apply andb_true_iff in Hn as [Hb0 Htl0]; destruct Hca as [Hb Htl];
        repeat split; [intros; eapply Hb; [exact Hb0 | eassumption] | apply IH; assumption] end. }
    destruct (Hls _ (select_switch_rel _ _ _ _ Hrel) _ _ _ _ _ _ ltac:(eassumption)) as [->|[ov ->]];
      [left; reflexivity | right; exists ov; reflexivity].
Qed.

Lemma stmt_no_loop_exit_cil_out : forall fe ge e s le m tr le' m' out,
  stmt_no_loop_exit_cil s = true ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  out = ClightBigstep.Out_normal \/ exists ov, out = ClightBigstep.Out_return ov.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hn Hx; simpl in Hn; try discriminate;
    try (simpl in Hx; inv Hx; [left; reflexivity]);
    try (simpl in Hx; inv Hx; right; eexists; reflexivity).
  - apply andb_true_iff in Hn as [H1 H2]; simpl in Hx; inv Hx;
      [eapply IHs2; [exact H2 | eassumption] | eapply IHs1; [exact H1 | eassumption]].
  - apply andb_true_iff in Hn as [H1 H2]; simpl in Hx; inv Hx; destruct b;
      [eapply IHs1; [exact H1 | eassumption] | eapply IHs2; [exact H2 | eassumption]].
  - clear - Hx; simpl in Hx; remember (Clight.Sloop (cil_to_clight_stmt s1) (cil_to_clight_stmt s2)) as sl eqn:Esl;
      induction Hx; try discriminate; inv Esl;
      [ lazymatch goal with H : ClightBigstep.out_break_or_return _ _ |- _ => inv H; [left; reflexivity | right; eexists; reflexivity] end
      | lazymatch goal with H : ClightBigstep.out_break_or_return _ _ |- _ => inv H; [left; reflexivity | right; eexists; reflexivity] end
      | exact (IHHx3 eq_refl) ].
  - simpl in Hx; inv Hx.
    assert (Hls : forall ls0,
      ls_rel (fun b1 _ => forall l0 m0 t0 l0' m0' o0,
        ClightBigstep.exec_stmt fe ge e l0 m0 b1 t0 l0' m0' o0 ->
        o0 = ClightBigstep.Out_normal \/ exists ov, o0 = ClightBigstep.Out_return ov) ls0 ls0 ->
      forall l0 m0 t0 l0' m0' o0,
        ClightBigstep.exec_stmt fe ge e l0 m0 (Clight.seq_of_labeled_statement ls0) t0 l0' m0' o0 ->
        o0 = ClightBigstep.Out_normal \/ exists ov, o0 = ClightBigstep.Out_return ov).
    { clear; induction ls0 as [|k b tl IH]; intros Hr l0 m0 t0 l0' m0' o0 H0; simpl in *;
        [inv H0; left; reflexivity|]; destruct Hr as [_ [Hb Htl]]; inv H0;
        [eapply IH; [exact Htl | eassumption] | eapply Hb; eassumption]. }
    assert (Hrel : ls_rel (fun b1 _ => forall l0 m0 t0 l0' m0' o0,
        ClightBigstep.exec_stmt fe ge e l0 m0 b1 t0 l0' m0' o0 ->
        o0 = ClightBigstep.Out_normal \/ exists ov, o0 = ClightBigstep.Out_return ov)
      (cil_to_clight_ls cases) (cil_to_clight_ls cases)).
    { match goal with Hca : cil_cases_all _ cases |- _ =>
        clear - Hca Hn; induction cases as [|[k b] tl IH]; simpl in *; [exact I|];
        apply andb_true_iff in Hn as [Hb0 Htl0]; destruct Hca as [Hb Htl];
        repeat split; [intros; eapply Hb; [exact Hb0 | eassumption] | apply IH; assumption] end. }
    destruct (Hls _ (select_switch_rel _ _ _ _ Hrel) _ _ _ _ _ _ ltac:(eassumption)) as [->|[ov ->]];
      [left; reflexivity | right; exists ov; reflexivity].
Qed.

Fixpoint norm_tierd_trivial_loop_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq a b =>
      match norm_tierd_trivial_loop_clight a, norm_tierd_trivial_loop_clight b with
      | KSSkip, b' => b'
      | a', KSSkip => a'
      | a', b' => KSSeq a' b'
      end
  | KSIf c t f => KSIf c (norm_tierd_trivial_loop_clight t) (norm_tierd_trivial_loop_clight f)
  | KSLoop b i =>
      match norm_tierd_trivial_loop_clight b, norm_tierd_trivial_loop_clight i with
      | KSBreak, _ => KSSkip
      | KSSkip, KSBreak => KSSkip
      | b', KSBreak => if stmt_no_loop_exit_clight b' then b' else KSLoop b' KSBreak
      | b', i' => KSLoop b' i'
      end
  | KSSwitch c cs =>
      KSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_trivial_loop_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_trivial_loop_clight b)
  | other => other
  end.

Fixpoint norm_tierd_trivial_loop_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq a b =>
      match norm_tierd_trivial_loop_cil a, norm_tierd_trivial_loop_cil b with
      | CSSkip, b' => b'
      | a', CSSkip => a'
      | a', b' => CSSeq a' b'
      end
  | CSIf c t f => CSIf c (norm_tierd_trivial_loop_cil t) (norm_tierd_trivial_loop_cil f)
  | CSLoop b i =>
      match norm_tierd_trivial_loop_cil b, norm_tierd_trivial_loop_cil i with
      | CSBreak, _ => CSSkip
      | CSSkip, CSBreak => CSSkip
      | b', CSBreak => if stmt_no_loop_exit_cil b' then b' else CSLoop b' CSBreak
      | b', i' => CSLoop b' i'
      end
  | CSSwitch c cs =>
      CSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_trivial_loop_cil b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierd_trivial_loop_cil b)
  | other => other
  end.

Theorem norm_tierd_trivial_loop_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_trivial_loop_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierd_trivial_loop_clight] in Hx; try exact Hx.
  - assert (Hseq : ClightBigstep.exec_stmt fe ge e le m
      (to_clight_stmt (KSSeq (norm_tierd_trivial_loop_clight s1) (norm_tierd_trivial_loop_clight s2))) tr le' m' out ->
      ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq s1 s2)) tr le' m' out).
    { intro H0; simpl in H0 |- *; inv H0;
        [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
        |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]]. }
    destruct (norm_tierd_trivial_loop_clight s1) eqn:E1;
      destruct (norm_tierd_trivial_loop_clight s2) eqn:E2;
      try (apply Hseq; exact Hx);
      try (apply Hseq; simpl; rewrite <- (E0_left tr);
           eapply ClightBigstep.exec_Sseq_1; [apply ClightBigstep.exec_Sskip | exact Hx]);
      (apply Hseq; simpl;
       destruct out;
       try (eapply ClightBigstep.exec_Sseq_2; [exact Hx | discriminate]);
       rewrite <- (E0_right tr); eapply ClightBigstep.exec_Sseq_1; [exact Hx | apply ClightBigstep.exec_Sskip]).
  - simpl in Hx |- *; inv Hx; destruct b;
      eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - assert (Hlp : ClightBigstep.exec_stmt fe ge e le m
      (Clight.Sloop (to_clight_stmt (norm_tierd_trivial_loop_clight s1)) (to_clight_stmt (norm_tierd_trivial_loop_clight s2))) tr le' m' out ->
      ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop (to_clight_stmt s1) (to_clight_stmt s2)) tr le' m' out)
      by (intro H0; eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact H0]).
    assert (Hbreak_body : forall b',
      stmt_no_loop_exit_clight b' = true ->
      ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt b') tr le' m' out ->
      ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop (to_clight_stmt b') Clight.Sbreak) tr le' m' out).
    { intros b' Hnl Hb'.
      destruct (stmt_no_loop_exit_clight_out _ _ _ _ _ _ _ _ _ _ Hnl Hb') as [->|[ov ->]].
      - rewrite <- (E0_right tr); eapply ClightBigstep.exec_Sloop_stop2;
          [exact Hb' | constructor | apply ClightBigstep.exec_Sbreak | constructor].
      - eapply ClightBigstep.exec_Sloop_stop1; [exact Hb' | constructor]. }
    set (b' := norm_tierd_trivial_loop_clight s1) in *.
    set (i' := norm_tierd_trivial_loop_clight s2) in *.
    destruct b', i';
      try (apply Hlp; exact Hx);
      try (simpl in Hx; inv Hx; apply Hlp; simpl;
           eapply ClightBigstep.exec_Sloop_stop1; [apply ClightBigstep.exec_Sbreak | constructor]);
      try (simpl in Hx; inv Hx; apply Hlp; simpl;
           rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sloop_stop2;
             [apply ClightBigstep.exec_Sskip | constructor | apply ClightBigstep.exec_Sbreak | constructor]);
      (destruct (stmt_no_loop_exit_clight _) eqn:Hnl; [apply Hlp; exact (Hbreak_body _ Hnl Hx) | apply Hlp; exact Hx]).
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ cases |- _ =>
      clear - Hca; induction cases as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

Theorem norm_tierd_trivial_loop_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierd_trivial_loop_cil s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierd_trivial_loop_cil] in *; try exact Hx.
  - assert (Hseq : ClightBigstep.exec_stmt fe ge e le m
      (cil_to_clight_stmt (CSSeq (norm_tierd_trivial_loop_cil s1) (norm_tierd_trivial_loop_cil s2))) tr le' m' out).
    { simpl in Hx |- *; inv Hx;
        [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
        |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]]. }
    destruct (norm_tierd_trivial_loop_cil s1) eqn:E1;
      destruct (norm_tierd_trivial_loop_cil s2) eqn:E2;
      try exact Hseq;
      try (simpl in Hseq; inv Hseq;
           [lazymatch goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sskip _ _ _ _ |- _ =>
              inv Hs; rewrite E0_left; assumption end
           |lazymatch goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sskip _ _ _ _ |- _ =>
              inv Hs; contradiction end]);
      (simpl in Hseq; inv Hseq;
       [lazymatch goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sskip _ _ _ _ |- _ =>
          inv Hs; rewrite E0_right; assumption end
       |assumption]).
  - simpl in Hx |- *; inv Hx; destruct b;
      eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - assert (Hlp : ClightBigstep.exec_stmt fe ge e le m
      (Clight.Sloop (cil_to_clight_stmt (norm_tierd_trivial_loop_cil s1)) (cil_to_clight_stmt (norm_tierd_trivial_loop_cil s2))) tr le' m' out)
      by (eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx]).
    assert (Hbreak_body : forall b',
      stmt_no_loop_exit_cil b' = true ->
      ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop (cil_to_clight_stmt b') Clight.Sbreak) tr le' m' out ->
      ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt b') tr le' m' out).
    { intros b' Hnl H0; inv H0.
      - lazymatch goal with
        | Hb : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt b') _ _ _ _,
          Ho : ClightBigstep.out_break_or_return _ _ |- _ =>
          destruct (stmt_no_loop_exit_cil_out _ _ _ _ _ _ _ _ _ _ Hnl Hb) as [->|[ov ->]]; inv Ho; exact Hb end.
      - lazymatch goal with
        | Hb : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt b') _ _ _ _,
          Hn : ClightBigstep.out_normal_or_continue _,
          Hs : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sbreak _ _ _ _,
          Ho : ClightBigstep.out_break_or_return _ _ |- _ =>
          destruct (stmt_no_loop_exit_cil_out _ _ _ _ _ _ _ _ _ _ Hnl Hb) as [->|[ov ->]]; [|inv Hn];
          inv Hs; inv Ho; rewrite E0_right; exact Hb end.
      - lazymatch goal with
        | Hs : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sbreak _ _ _ _,
          Hn : ClightBigstep.out_normal_or_continue _ |- _ =>
          inv Hs; inv Hn end. }
    set (b' := norm_tierd_trivial_loop_cil s1) in *.
    set (i' := norm_tierd_trivial_loop_cil s2) in *.
    destruct b', i';
      try exact Hlp;
      try (simpl in Hlp; inv Hlp;
           repeat match goal with
           | H : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sskip _ _ _ _ |- _ => inv H
           | H : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sbreak _ _ _ _ |- _ => inv H
           | H : ClightBigstep.out_break_or_return _ _ |- _ => inv H
           | H : ClightBigstep.out_normal_or_continue _ |- _ => inv H
           end; simpl; apply ClightBigstep.exec_Sskip);
      (destruct (stmt_no_loop_exit_cil _) eqn:Hnl; [exact (Hbreak_body _ Hnl Hlp) | exact Hlp]).
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ cases |- _ =>
      clear - Hca; induction cases as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - inv Hx.
Qed.
