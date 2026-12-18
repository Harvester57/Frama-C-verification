(** * CilClightPreInc: Machine-checked CompCert 3.18 ClightBigstep
      normalizer for Tier B pre-increment ++x/--x temp folding and composed
      Tier B normalization entry points. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Errors Values AST Events Globalenvs Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit CilClightPostInc
  CilClightNormalize CilClightExprNorm CilClightStmtNorm CilClightTierBNorm
  CilClightNestedSc.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 3. Pass T4: Pre-increment ++x / --x temp folding on Clight                *)
(* ========================================================================= *)

Definition is_i32_or_i64_nv (t : btype) : bool :=
  match t with
  | BTint BI32 _ false | BTlong _ false => true
  | _ => false
  end.

Fixpoint subst_temp_kexpr (t x : Z) (ty : btype) (e : clight_expr) : clight_expr :=
  match e with
  | KETemp k tyk =>
      if Z.eqb k t && btype_eqb tyk ty then KEVar x ty else e
  | KEDeref a ty0 => KEDeref (subst_temp_kexpr t x ty a) ty0
  | KEAddrof a ty0 => KEAddrof a ty0
  | KEUnop op a ty0 => KEUnop op (subst_temp_kexpr t x ty a) ty0
  | KEBinop op a b ty0 =>
      KEBinop op (subst_temp_kexpr t x ty a) (subst_temp_kexpr t x ty b) ty0
  | KECast a ty0 => KECast (subst_temp_kexpr t x ty a) ty0
  | KEField a fid ty0 => KEField (subst_temp_kexpr t x ty a) fid ty0
  | other => other
  end.

Definition subst_temp_in_use_stmt (t x : Z) (ty : btype) (s : clight_stmt)
  : option clight_stmt :=
  let tid := pos_of_z t in
  match s with
  | KSAssign lv rhs =>
      let rhs' := subst_temp_kexpr t x ty rhs in
      if negb (sc_expr_reads_id tid lv) && negb (sc_expr_reads_id tid rhs') then
        Some (KSAssign lv rhs')
      else None
  | KSSet t2 rhs =>
      let rhs' := subst_temp_kexpr t x ty rhs in
      if negb (Z.eqb t2 t) && negb (sc_expr_reads_id tid rhs') then
        Some (KSSet t2 rhs')
      else None
  | KSReturn (Some rhs) =>
      let rhs' := subst_temp_kexpr t x ty rhs in
      if negb (sc_expr_reads_id tid rhs') then Some (KSReturn (Some rhs')) else None
  | KSIf c tb fb =>
      let c' := subst_temp_kexpr t x ty c in
      if negb (sc_expr_reads_id tid c') &&
         negb (sc_stmt_reads_id tid tb) && negb (sc_stmt_reads_id tid fb) then
        Some (KSIf c' tb fb)
      else None
  | _ => None
  end.

Definition rewrite_preinc_triple (s1 s2 s3 : clight_stmt)
  : option (ident * clight_stmt) :=
  match s1, s2 with
  | KSSet t rhs, KSAssign (KEVar x ty) (KETemp t' ty') =>
      let tid := pos_of_z t in
      if Z.gtb t 0 && Z.gtb x 0 && Z.eqb t t' &&
         is_i32_or_i64_nv ty && btype_eqb ty ty' && btype_eqb (clight_typeof rhs) ty &&
         negb (sc_expr_reads_id tid rhs) then
        match subst_temp_in_use_stmt t x ty s3 with
        | Some s3' => Some (tid, KSSeq (KSAssign (KEVar x ty) rhs) s3')
        | None => None
        end
      else None
  | _, _ => None
  end.

Definition norm_preinc_seq_direct (a b : clight_stmt) : option (clight_stmt * list ident) :=
  match is_ksseq b with
  | Some (b1_0, b2_0) =>
      match is_ksseq b2_0 with
      | Some (b2_1, b3_0) =>
          match rewrite_preinc_triple a b1_0 b2_1 with
          | Some (tid, merged) =>
              if negb (sc_stmt_reads_id tid b3_0) then Some (KSSeq merged b3_0, [tid])
              else None
          | None => None
          end
      | None =>
          match rewrite_preinc_triple a b1_0 b2_0 with
          | Some (tid, merged) => Some (merged, [tid])
          | None => None
          end
      end
  | None => None
  end.

Fixpoint norm_preinc_aux (s : clight_stmt) : clight_stmt * list ident :=
  match s with
  | KSSeq a b =>
      let '(a1, ea) := norm_preinc_aux a in
      let '(b1, eb) := norm_preinc_aux b in
      match norm_preinc_seq_direct a b with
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
      let '(t1, et) := norm_preinc_aux t in
      let '(f1, ef) := norm_preinc_aux f in
      if ids_disjoint_expr et c && ids_disjoint_stmt et f1 &&
         ids_disjoint_expr ef c && ids_disjoint_stmt ef t1 then
        (KSIf c t1 f1, et ++ ef)
      else if ids_disjoint_expr et c && ids_disjoint_stmt et f then
        (KSIf c t1 f, et)
      else if ids_disjoint_expr ef c && ids_disjoint_stmt ef t then
        (KSIf c t f1, ef)
      else (KSIf c t f, nil)
  | KSLoop b inc =>
      let '(b1, eb) := norm_preinc_aux b in
      let '(inc1, einc) := norm_preinc_aux inc in
      if ids_disjoint_stmt eb inc1 && ids_disjoint_stmt einc b1 then
        (KSLoop b1 inc1, eb ++ einc)
      else if ids_disjoint_stmt eb inc then
        (KSLoop b1 inc, eb)
      else if ids_disjoint_stmt einc b then
        (KSLoop b inc1, einc)
      else (KSLoop b inc, nil)
  | KSLabel l s1 =>
      let '(s1', e1) := norm_preinc_aux s1 in
      (KSLabel l s1', e1)
  | KSSwitch e cs =>
      let '(cs1, ecs) := norm_cases_with norm_preinc_aux e cs in
      (KSSwitch e cs1, ecs)
  | other => (other, nil)
  end.

Definition norm_preinc_clight (s : clight_stmt) : clight_stmt :=
  fst (norm_preinc_aux (fst (norm_preinc_aux s))).

(* ========================================================================= *)
(* 5. Soundness proofs for Pass T4 (pre-increment ++x / --x temp folding)    *)
(* ========================================================================= *)

Lemma subst_temp_kexpr_typeof : forall t x ty e,
  clight_typeof (subst_temp_kexpr t x ty e) = clight_typeof e.
Proof.
  intros t x ty e; destruct e; simpl; try reflexivity.
  destruct (Z.eqb tid t && btype_eqb ty0 ty) eqn:Hg; [|reflexivity].
  apply andb_true_iff in Hg as [_ Ht]; apply btype_eqb_eq in Ht; subst; reflexivity.
Qed.

Lemma subst_temp_kexpr_eval : forall ge eenv m le1 le2 t x ty v,
  is_i32_or_i64_nv ty = true ->
  Maps.PTree.get (pos_of_z t) le1 = Some v ->
  Clight.eval_expr ge eenv le2 m (Clight.Evar (pos_of_z x) (to_ctype ty)) v ->
  forall e,
    (forall id, sc_expr_reads_id id (subst_temp_kexpr t x ty e) = true ->
                Maps.PTree.get id le1 = Maps.PTree.get id le2) ->
    forall w,
      Clight.eval_expr ge eenv le2 m (to_clight_expr (subst_temp_kexpr t x ty e)) w ->
      Clight.eval_expr ge eenv le1 m (to_clight_expr e) w.
Proof.
  intros ge eenv m le1 le2 t x ty v Hty Hget Hvar e.
  assert (Hnv : btype_volatile ty = false) by (destruct ty as [|[] ? []|? []| | | | | |]; simpl in Hty; try discriminate; reflexivity).
  induction e; intros Hag w Hw; simpl in *;
    try (inv Hw; [solve [constructor] | match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end]).
  - (* KEVar *)
    inv Hw; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ =>
      inv Hl; [eapply Clight.eval_Elvalue; [eapply Clight.eval_Evar_local; eassumption | exact Hd]
              | eapply Clight.eval_Elvalue; [eapply Clight.eval_Evar_global; eassumption | exact Hd]] end.
  - (* KETemp *)
    destruct (Z.eqb tid t && btype_eqb ty0 ty) eqn:Hg.
    + apply andb_true_iff in Hg as [Ht Hy]; apply Z.eqb_eq in Ht; apply btype_eqb_eq in Hy; subst tid ty0.
      pose proof (eval_evar_any_nonvol_determ ge eenv le2 le2 m (pos_of_z x) ty v w Hnv Hvar Hw) as ->.
      constructor; exact Hget.
    + inv Hw; [lazymatch goal with Hg2 : Maps.PTree.get _ le2 = Some w |- _ =>
        constructor; rewrite (Hag (pos_of_z tid) ltac:(simpl; apply Pos.eqb_refl)); exact Hg2 end
      | match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  - (* KEDeref *)
    inv Hw; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ =>
      inv Hl; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; eapply IHe; eassumption | exact Hd] end.
  - (* KEAddrof *)
    inv Hw; [lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
        eapply Clight.eval_Eaddrof; eapply (proj2 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hl | reflexivity | intros id Hid; symmetry; apply Hag, Hid] end
      | match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  - (* KEUnop *)
    inv Hw; [lazymatch goal with He : Clight.eval_expr _ _ _ _ _ _, Hs : Cop.sem_unary_operation _ _ _ _ = Some w |- _ =>
        eapply Clight.eval_Eunop; [eapply IHe; eassumption | rewrite !to_clight_expr_typeof, subst_temp_kexpr_typeof in *; exact Hs] end
      | match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  - (* KEBinop *)
    inv Hw; [lazymatch goal with Hs : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some w,
        Ha : Clight.eval_expr _ _ _ _ _ ?v1, Hb : Clight.eval_expr _ _ _ _ _ ?v2 |- _ =>
        eapply Clight.eval_Ebinop;
        [ eapply IHe1; [intros id Hid; apply Hag; rewrite Hid; reflexivity | exact Ha]
        | eapply IHe2; [intros id Hid; apply Hag; rewrite Hid, orb_true_r; reflexivity | exact Hb]
        | rewrite !to_clight_expr_typeof, !subst_temp_kexpr_typeof in *; exact Hs ] end
      | match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  - (* KECast *)
    inv Hw; [lazymatch goal with He : Clight.eval_expr _ _ _ _ _ _, Hs : Cop.sem_cast _ _ _ _ = Some w |- _ =>
        eapply Clight.eval_Ecast; [eapply IHe; eassumption | rewrite !to_clight_expr_typeof, subst_temp_kexpr_typeof in *; exact Hs] end
      | match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  - (* KEField *)
    inv Hw; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hd : Clight.deref_loc _ _ _ _ _ _ |- _ =>
      inv Hl;
      [ lazymatch goal with He : Clight.eval_expr _ _ _ _ _ _ |- _ =>
          eapply Clight.eval_Elvalue; [eapply Clight.eval_Efield_struct; [eapply IHe; [exact Hag | exact He] | rewrite !to_clight_expr_typeof, subst_temp_kexpr_typeof in *; eassumption | eassumption | eassumption] | exact Hd] end
      | lazymatch goal with He : Clight.eval_expr _ _ _ _ _ _ |- _ =>
          eapply Clight.eval_Elvalue; [eapply Clight.eval_Efield_union; [eapply IHe; [exact Hag | exact He] | rewrite !to_clight_expr_typeof, subst_temp_kexpr_typeof in *; eassumption | eassumption | eassumption] | exact Hd] end ] end.
Qed.

Lemma assign_loc_i32_i64_load_back : forall ge ty m loc ofs v m1,
  is_i32_or_i64_nv ty = true ->
  Cop.sem_cast v (to_ctype ty) (to_ctype ty) m = Some v ->
  Clight.assign_loc ge (to_ctype ty) m loc ofs Full v m1 ->
  Clight.deref_loc (to_ctype ty) m1 loc ofs Full v.
Proof.
  intros ge ty m loc ofs v m1 Hty Hc Ha.
  destruct ty as [|[] sg []|sg []| | | | | |]; simpl in Hty; try discriminate;
    destruct sg;
    unfold Cop.sem_cast, Cop.classify_cast in Hc; simpl in Hc; destruct v; try discriminate; inv Hc;
    inv Ha; simpl in *; try discriminate;
    (eapply Clight.deref_loc_value;
    [ exact H
    | inv H; unfold Mem.loadv, Mem.storev in *; simpl in *;
      destruct (zle _ _) eqn:Hzle in H0; [|discriminate];
      rewrite Hzle; eapply Mem.load_store_same in H0; simpl in H0; exact H0 ]).
Qed.

Lemma sem_cast_i32_i64_id : forall ty v v' m,
  is_i32_or_i64_nv ty = true ->
  Cop.sem_cast v (to_ctype ty) (to_ctype ty) m = Some v' ->
  v' = v.
Proof.
  intros ty v v' m Hty Hc; destruct ty as [|[] sg []|sg []| | | | | |]; simpl in Hty; try discriminate;
    unfold Cop.sem_cast, Cop.classify_cast in Hc; simpl in Hc; destruct v; try discriminate; inv Hc; reflexivity.
Qed.

Lemma rewrite_preinc_triple_sound : forall fe ge eenv s1 s2 s3 tid merged le1 le2 m tr le2' m' out,
  rewrite_preinc_triple s1 s2 s3 = Some (tid, merged) ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id merged = true -> P id) ->
    ~ P tid ->
    te_agree_on P le1 le2 ->
    ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt merged) tr le2' m' out ->
    exists le1',
      ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 (KSSeq s2 s3))) tr le1' m' out /\
      te_agree_on P le1' le2'.
Proof.
  intros fe ge eenv s1 s2 s3 tid merged le1 le2 m tr le2' m' out Hrw P Hread HnotP Hag Hexec.
  unfold rewrite_preinc_triple in Hrw.
  destruct s1 as [| |t rhs| | | | | | | | | | | | |]; try discriminate.
  destruct s2 as [|lv2 rhs2| | | | | | | | | | | | | |]; try discriminate.
  destruct lv2 as [| | | |x ty| | | | | | | | |]; try discriminate.
  destruct rhs2 as [| | | | |t' ty'| | | | | | | |]; try discriminate.
  destruct (Z.gtb t 0 && Z.gtb x 0 && Z.eqb t t' && is_i32_or_i64_nv ty && btype_eqb ty ty' &&
            btype_eqb (clight_typeof rhs) ty && negb (sc_expr_reads_id (pos_of_z t) rhs)) eqn:Hg; [|discriminate].
  repeat rewrite andb_true_iff in Hg; destruct Hg as [[[[[[_ _] Htt] Hty] Htyeq] Hrhsty] Hnrr].
  apply Z.eqb_eq in Htt; apply btype_eqb_eq in Htyeq; subst t' ty'.
  destruct (subst_temp_in_use_stmt t x ty s3) as [s3'|] eqn:Hsu; [|discriminate].
  inversion Hrw; subst tid merged; simpl in Hexec; inv Hexec;
    [| lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _, Hno : out <> Out_normal |- _ => inv Ha; exfalso; apply Hno; reflexivity end ].
  lazymatch goal with
  | Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ ?m1 Out_normal,
    Hb : ClightBigstep.exec_stmt _ _ _ _ ?m1 (to_clight_stmt s3') ?t2 _ _ _ |- _ =>
    inv Ha;
    lazymatch goal with
    | Hlv : Clight.eval_lvalue _ _ ?le_a _ (Clight.Evar _ _) ?loc ?ofs ?bf,
      Hrhs : Clight.eval_expr _ _ ?le_a _ (to_clight_expr rhs) ?v2,
      Hcast : Cop.sem_cast ?v2 _ _ _ = Some ?v,
      Hass : Clight.assign_loc _ _ _ ?loc ?ofs ?bf ?v m1 |- _ =>
      apply btype_eqb_eq in Hrhsty;
      rewrite to_clight_expr_typeof, Hrhsty in Hcast; clear Hrhsty;
      pose proof (sem_cast_i32_i64_id ty v2 v m Hty Hcast) as ->;
      assert (Hrhs1 : Clight.eval_expr ge eenv le1 m (to_clight_expr rhs) v2)
        by (eapply (proj1 (eval_expr_te_agree ge eenv m le_a le1)); [exact Hrhs | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl; rewrite Hid; reflexivity]);
      assert (Hlv_same : forall le_any, Clight.eval_lvalue ge eenv le_any m (Clight.Evar (pos_of_z x) (to_ctype ty)) loc ofs bf)
        by (intro le_any; inv Hlv; [eapply Clight.eval_Evar_local | eapply Clight.eval_Evar_global]; eassumption);
      assert (Hbf : bf = Full) by (inv Hlv; reflexivity); subst bf;
      assert (Hofs : ofs = Ptrofs.zero) by (inv Hlv; reflexivity); subst ofs;
      assert (Hvar_m1 : Clight.eval_expr ge eenv le_a m1 (Clight.Evar (pos_of_z x) (to_ctype ty)) v2)
        by (eapply Clight.eval_Elvalue; [inv Hlv; [eapply Clight.eval_Evar_local | eapply Clight.eval_Evar_global]; eassumption | eapply assign_loc_i32_i64_load_back; [exact Hty | exact Hcast | exact Hass]]);
      set (le1m := Maps.PTree.set (pos_of_z t) v2 le1);
      assert (Hagm : te_agree_on P le1m le_a)
        by (intros id Hid; unfold le1m; rewrite Maps.PTree.gso; [apply Hag, Hid | intro Heq; subst; contradiction]);
      assert (Hstep12 : ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSet t rhs)) E0 le1m m Out_normal) by (simpl; unfold le1m; eapply ClightBigstep.exec_Sset; exact Hrhs1);
      assert (Hstep2 : ClightBigstep.exec_stmt fe ge eenv le1m m (to_clight_stmt (KSAssign (KEVar x ty) (KETemp t ty))) E0 le1m m1 Out_normal)
        by (simpl; eapply ClightBigstep.exec_Sassign with (loc := loc) (ofs := Ptrofs.zero) (bf := Full) (v2 := v2) (v := v2); [apply Hlv_same | constructor; unfold le1m; rewrite Maps.PTree.gss; reflexivity | exact Hcast | exact Hass]);
      assert (Hwrap : forall le1',
        ClightBigstep.exec_stmt fe ge eenv le1m m1 (to_clight_stmt s3) t2 le1' m' out ->
        te_agree_on P le1' le2' ->
        exists le1'', ClightBigstep.exec_stmt fe ge eenv le1 m
          (to_clight_stmt (KSSeq (KSSet t rhs) (KSSeq (KSAssign (KEVar x ty) (KETemp t ty)) s3))) (E0 ** t2) le1'' m' out /\ te_agree_on P le1'' le2')
        by (intros le1' H3 Hag'; exists le1'; split; [|exact Hag']; eapply ClightBigstep.exec_Sseq_1; [exact Hstep12 | rewrite <- (E0_left t2); eapply ClightBigstep.exec_Sseq_1; [exact Hstep2 | exact H3]]);
      clear Hstep12 Hstep2
    end end.
  unfold subst_temp_in_use_stmt in Hsu.
  destruct s3 as [|kl kr|id ke| | | | |c s3_1 s3_2| | | | |koe| | |]; try discriminate.
  - destruct (negb (sc_expr_reads_id (pos_of_z t) kl) && negb (sc_expr_reads_id (pos_of_z t) (subst_temp_kexpr t x ty kr))) eqn:Hs; [|discriminate].
    inversion Hsu; subst s3';
    lazymatch goal with Hb : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (KSAssign _ _)) _ _ _ _ |- _ => simpl in Hb; inv Hb end.
    lazymatch goal with
    | Hla : Clight.eval_lvalue _ _ ?le_a ?m1 (to_clight_expr kl) ?loc2 ?ofs2 ?bf2,
      Hra : Clight.eval_expr _ _ ?le_a ?m1 (to_clight_expr (subst_temp_kexpr t x ty kr)) ?v2a,
      Hca : Cop.sem_cast ?v2a _ _ ?m1 = Some ?va,
      Haa : Clight.assign_loc _ _ ?m1 ?loc2 ?ofs2 ?bf2 ?va m' |- _ =>
      eapply Hwrap; [|exact Hagm]; simpl;
      eapply ClightBigstep.exec_Sassign with (loc := loc2) (ofs := ofs2) (bf := bf2) (v2 := v2a) (v := va);
      [ eapply (proj2 (eval_expr_te_agree ge eenv m1 le_a le1m)); [exact Hla | reflexivity | intros id Hid; symmetry; apply Hagm, Hread; simpl; rewrite Hid, orb_true_r; reflexivity]
      | eapply subst_temp_kexpr_eval; [exact Hty | unfold le1m; rewrite Maps.PTree.gss; reflexivity | exact Hvar_m1 | intros id Hid; apply Hagm, Hread; simpl; rewrite Hid, !orb_true_r; reflexivity | exact Hra]
      | rewrite !to_clight_expr_typeof, subst_temp_kexpr_typeof in *; exact Hca
      | exact Haa ] end.
  - destruct (negb (Z.eqb id t) && negb (sc_expr_reads_id (pos_of_z t) (subst_temp_kexpr t x ty ke))) eqn:Hs; [|discriminate].
    inversion Hsu; subst s3';
    lazymatch goal with Hb : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (KSSet _ _)) _ _ _ _ |- _ => simpl in Hb; inv Hb end.
    lazymatch goal with Hra : Clight.eval_expr _ _ _ _ (to_clight_expr (subst_temp_kexpr t x ty ke)) ?va |- _ =>
      eapply Hwrap; [|apply te_agree_on_set_same; exact Hagm];
      simpl; eapply ClightBigstep.exec_Sset; eapply subst_temp_kexpr_eval; [exact Hty | unfold le1m; rewrite Maps.PTree.gss; reflexivity | exact Hvar_m1 | intros id0 Hid0; apply Hagm, Hread; simpl; rewrite Hid0, orb_true_r; reflexivity | exact Hra] end.
  - destruct (negb (sc_expr_reads_id (pos_of_z t) (subst_temp_kexpr t x ty c)) &&
              negb (sc_stmt_reads_id (pos_of_z t) s3_1) && negb (sc_stmt_reads_id (pos_of_z t) s3_2)) eqn:Hs; [|discriminate].
    inversion Hsu; subst s3';
    lazymatch goal with Hb : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (KSIf _ _ _)) _ _ _ _ |- _ => simpl in Hb; inv Hb end.
    lazymatch goal with Hec : Clight.eval_expr _ _ ?le_a ?m1 (to_clight_expr (subst_temp_kexpr t x ty c)) ?v1, Hbv : Cop.bool_val ?v1 _ ?m1 = Some ?b, Hbr0 : ClightBigstep.exec_stmt _ _ _ ?le_a ?m1 _ _ _ _ _ |- _ =>
      assert (Hevc : Clight.eval_expr ge eenv le1m m1 (to_clight_expr c) v1)
        by (eapply subst_temp_kexpr_eval; [exact Hty | unfold le1m; rewrite Maps.PTree.gss; reflexivity | exact Hvar_m1 | intros id Hid; apply Hagm, Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact Hec]);
      assert (Hbr0' : ClightBigstep.exec_stmt fe ge eenv le_a m1 (to_clight_stmt (if b then s3_1 else s3_2)) t2 le2' m' out)
        by (destruct b; exact Hbr0);
      destruct (exec_stmt_te_agree fe ge eenv (if b then s3_1 else s3_2) le_a le1m m1 t2 le2' m' out Hbr0' P
                  (fun id Hid => Hread id ltac:(simpl; destruct b; rewrite Hid, !orb_true_r; reflexivity))
                  (te_agree_on_sym _ _ _ Hagm)) as [le1' [Hbr Hag']];
      eapply Hwrap; [|apply te_agree_on_sym; exact Hag'];
      simpl; eapply ClightBigstep.exec_Sifthenelse with (b := b); [exact Hevc | rewrite !to_clight_expr_typeof, subst_temp_kexpr_typeof in *; exact Hbv | destruct b; exact Hbr] end.
  - destruct koe as [re|]; [|discriminate].
    destruct (negb (sc_expr_reads_id (pos_of_z t) (subst_temp_kexpr t x ty re))) eqn:Hs; [|discriminate].
    inversion Hsu; subst s3';
    lazymatch goal with Hb : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (KSReturn (Some _))) _ _ _ _ |- _ => simpl in Hb; inv Hb end.
    lazymatch goal with Hre : Clight.eval_expr _ _ _ _ (to_clight_expr (subst_temp_kexpr t x ty re)) ?va |- _ =>
      eapply Hwrap; [|exact Hagm];
      simpl; rewrite !to_clight_expr_typeof, subst_temp_kexpr_typeof;
      rewrite <- to_clight_expr_typeof; eapply ClightBigstep.exec_Sreturn_some;
      eapply subst_temp_kexpr_eval; [exact Hty | unfold le1m; rewrite Maps.PTree.gss; reflexivity | exact Hvar_m1 | intros id Hid; apply Hagm, Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact Hre] end.
Qed.

Lemma rewrite_preinc_triple_no_read : forall s1 s2 s3 tid merged,
  rewrite_preinc_triple s1 s2 s3 = Some (tid, merged) ->
  sc_stmt_reads_id tid merged = false.
Proof.
  intros s1 s2 s3 tid merged H; unfold rewrite_preinc_triple in H.
  destruct s1 as [| |id ke| | | | | | | | | | | | |]; try discriminate;
    destruct s2 as [|kl kr| | | | | | | | | | | | | |]; try discriminate;
    destruct kl as [| | | |id0 ty| | | | | | | | |]; try discriminate;
    destruct kr as [| | | | |tid' ty'| | | | | | | |]; try discriminate.
  destruct (_ && _ && _ && _ && _ && _ && negb (sc_expr_reads_id (pos_of_z id) ke)) eqn:Hg; [|discriminate].
  repeat rewrite andb_true_iff in Hg; destruct Hg as [_ Hnr]; apply negb_true_iff in Hnr.
  destruct (subst_temp_in_use_stmt id id0 ty s3) as [s3'|] eqn:Hsu; [|discriminate].
  inversion H; subst tid merged; simpl; rewrite Hnr; simpl.
  unfold subst_temp_in_use_stmt in Hsu; destruct s3 as [|kl3 kr3|t3 ke3| | | | |c3 tb3 fb3| | | | |koe| | |]; try discriminate.
  - destruct (negb (sc_expr_reads_id _ kl3) && negb (sc_expr_reads_id _ _)) eqn:Hs; [|discriminate];
    inversion Hsu; subst; apply andb_true_iff in Hs as [H1 H2]; apply negb_true_iff in H1; apply negb_true_iff in H2; simpl; rewrite H1, H2; reflexivity.
  - destruct (negb _ && negb (sc_expr_reads_id _ _)) eqn:Hs; [|discriminate];
    inversion Hsu; subst; apply andb_true_iff in Hs as [_ H2]; apply negb_true_iff in H2; exact H2.
  - destruct (negb (sc_expr_reads_id _ _) && negb (sc_stmt_reads_id _ _) && negb (sc_stmt_reads_id _ _)) eqn:Hs; [|discriminate];
    inversion Hsu; subst; repeat rewrite andb_true_iff in Hs; destruct Hs as [[H1 H2] H3];
    apply negb_true_iff in H1; apply negb_true_iff in H2; apply negb_true_iff in H3; simpl; rewrite H1, H2, H3; reflexivity.
  - destruct koe; [|discriminate]; destruct (negb (sc_expr_reads_id _ _)) eqn:Hs; [|discriminate];
    inversion Hsu; subst; apply negb_true_iff in Hs; exact Hs.
Qed.

Lemma norm_preinc_aux_no_read : forall s s' ex,
  norm_preinc_aux s = (s', ex) ->
  forall id, In id ex -> sc_stmt_reads_id id s' = false.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros s' ex Haux id Hin; simpl in Haux;
    try (inversion Haux; subst; inversion Hin).
  - destruct (norm_preinc_aux s1) as [a1 ea] eqn:Ha; destruct (norm_preinc_aux s2) as [b1 eb] eqn:Hb.
    destruct (norm_preinc_seq_direct s1 s2) as [[ds dex]|] eqn:Hdir.
    + inversion Haux; subst ds dex; unfold norm_preinc_seq_direct in Hdir.
      destruct (is_ksseq s2) as [[b1_0 b2_0]|] eqn:Hs2; [|discriminate].
      destruct (is_ksseq b2_0) as [[b2_1 b3_0]|] eqn:Hb2.
      * destruct (rewrite_preinc_triple s1 b1_0 b2_1) as [[tid merged]|] eqn:Hr; [|discriminate].
        destruct (negb (sc_stmt_reads_id tid b3_0)) eqn:Hnr; [|discriminate]; inversion Hdir; subst.
        destruct Hin as [<-|[]]; simpl; rewrite (rewrite_preinc_triple_no_read _ _ _ _ _ Hr), (proj1 (negb_true_iff _) Hnr); reflexivity.
      * destruct (rewrite_preinc_triple s1 b1_0 b2_0) as [[tid merged]|] eqn:Hr; [|discriminate].
        inversion Hdir; subst; destruct Hin as [<-|[]]; eapply rewrite_preinc_triple_no_read; exact Hr.
    + destruct (ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1) eqn:E1.
      * inversion Haux; subst; apply andb_true_iff in E1 as [H1 H2]; simpl; apply in_app_iff in Hin as [Hin|Hin];
        [ rewrite (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ H1 Hin); reflexivity
        | rewrite (ids_disjoint_stmt_in _ _ _ H2 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity ].
      * destruct (ids_disjoint_stmt ea s2) eqn:E2.
        -- inversion Haux; subst; simpl; rewrite (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ E2 Hin); reflexivity.
        -- destruct (ids_disjoint_stmt eb s1) eqn:E3; inversion Haux; subst;
             [ simpl; rewrite (ids_disjoint_stmt_in _ _ _ E3 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity | contradiction ].
  - destruct (norm_preinc_aux s1) as [t1 et] eqn:Ht; destruct (norm_preinc_aux s2) as [f1 ef] eqn:Hf.
    destruct (ids_disjoint_expr et c && ids_disjoint_stmt et f1 && ids_disjoint_expr ef c && ids_disjoint_stmt ef t1) eqn:E1.
    + inversion Haux; subst; repeat rewrite andb_true_iff in E1; destruct E1 as [[[H1 H2] H3] H4]; simpl; apply in_app_iff in Hin as [Hin|Hin];
      [ rewrite (ids_disjoint_expr_in _ _ _ H1 Hin), (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ H2 Hin); reflexivity
      | rewrite (ids_disjoint_expr_in _ _ _ H3 Hin), (ids_disjoint_stmt_in _ _ _ H4 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity ].
    + destruct (ids_disjoint_expr et c && ids_disjoint_stmt et s2) eqn:E2.
      * inversion Haux; subst; apply andb_true_iff in E2 as [H1 H2]; simpl;
        rewrite (ids_disjoint_expr_in _ _ _ H1 Hin), (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ H2 Hin); reflexivity.
      * destruct (ids_disjoint_expr ef c && ids_disjoint_stmt ef s1) eqn:E3; inversion Haux; subst; [|contradiction];
        apply andb_true_iff in E3 as [H1 H2]; simpl;
        rewrite (ids_disjoint_expr_in _ _ _ H1 Hin), (ids_disjoint_stmt_in _ _ _ H2 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity.
  - destruct (norm_preinc_aux s1) as [b1 eb] eqn:Hb; destruct (norm_preinc_aux s2) as [inc1 einc] eqn:Hi.
    destruct (ids_disjoint_stmt eb inc1 && ids_disjoint_stmt einc b1) eqn:E1.
    + inversion Haux; subst; apply andb_true_iff in E1 as [H1 H2]; simpl; apply in_app_iff in Hin as [Hin|Hin];
      [ rewrite (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ H1 Hin); reflexivity
      | rewrite (ids_disjoint_stmt_in _ _ _ H2 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity ].
    + destruct (ids_disjoint_stmt eb s2) eqn:E2.
      * inversion Haux; subst; simpl; rewrite (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ E2 Hin); reflexivity.
      * destruct (ids_disjoint_stmt einc s1) eqn:E3; inversion Haux; subst;
          [ simpl; rewrite (ids_disjoint_stmt_in _ _ _ E3 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity | contradiction ].
  - destruct (norm_cases_with norm_preinc_aux c cases) as [cs1 ecs] eqn:Hnc; inversion Haux; subst.
    rewrite sc_stmt_reads_id_switch.
    assert (Hf : forall k b b' eb, In (k, b) cases -> norm_preinc_aux b = (b', eb) ->
      forall id0, In id0 eb -> sc_stmt_reads_id id0 b' = false).
    { clear - H; induction cases as [|[k0 b0] tl IHc]; intros k b b' eb Hin0; [inversion Hin0|].
      destruct H as [Hb0 Htl]; destruct Hin0 as [Heq|Hin0]; [inversion Heq; subst; apply Hb0 | exact (IHc Htl k b b' eb Hin0)]. }
    destruct (norm_cases_with_no_read norm_preinc_aux c cases cs1 ex Hf Hnc id Hin) as [He Hcs];
    rewrite He, Hcs; reflexivity.
  - destruct (norm_preinc_aux s) as [s1' e1] eqn:Hs; inversion Haux; subst; simpl; eapply IHs; [exact eq_refl | exact Hin].
Qed.

Lemma norm_preinc_aux_sound : forall fe ge eenv s s' ex,
  norm_preinc_aux s = (s', ex) ->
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
  - destruct (norm_preinc_aux s1) as [a1 ea] eqn:Ha; destruct (norm_preinc_aux s2) as [b1 eb] eqn:Hb.
    destruct (norm_preinc_seq_direct s1 s2) as [[ds dex]|] eqn:Hdir.
    + inversion Haux; subst ds dex; unfold norm_preinc_seq_direct in Hdir.
      destruct (is_ksseq s2) as [[s2_1 b2_0]|] eqn:Hs2; [|discriminate].
      assert (Hs2eq : s2 = KSSeq s2_1 b2_0) by (destruct s2; simpl in Hs2; try discriminate; inversion Hs2; reflexivity); subst s2.
      destruct (is_ksseq b2_0) as [[s2_2_1 s2_2_2]|] eqn:Hb2;
        [ assert (Hb2eq : b2_0 = KSSeq s2_2_1 s2_2_2) by (destruct b2_0; simpl in Hb2; try discriminate; inversion Hb2; reflexivity); subst b2_0
        | destruct (rewrite_preinc_triple s1 s2_1 b2_0) as [[tid merged]|] eqn:Hr; [|discriminate];
          inversion Hdir; subst; eapply rewrite_preinc_triple_sound;
          [exact Hr | exact Hread | apply HnotP; left; reflexivity | exact Hag | exact Hexec] ].
      destruct (rewrite_preinc_triple s1 s2_1 s2_2_1) as [[tid merged]|] eqn:Hr; [|discriminate].
      destruct (negb (sc_stmt_reads_id tid s2_2_2)); [|discriminate]; inversion Hdir; subst s' ex.
      simpl in Hexec; inv Hexec.
      * lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt merged) ?t1 ?le1' ?m1 Out_normal,
          Hb : ClightBigstep.exec_stmt _ _ _ ?le1' ?m1 (to_clight_stmt s2_2_2) ?t2 _ _ _ |- _ =>
          destruct (rewrite_preinc_triple_sound fe ge eenv s1 s2_1 s2_2_1 tid merged le1 le2 m t1 le1' m1 Out_normal Hr P
                      (fun k Hk => Hread k (orb_true_intro _ _ (or_introl Hk))) (HnotP tid (or_introl eq_refl)) Hag Ha) as [l1m [H1m Hagm]];
          destruct (exec_stmt_te_agree fe ge eenv s2_2_2 le1' l1m m1 t2 le2' m' out Hb P
                      (fun k Hk => Hread k (orb_true_intro _ _ (or_intror Hk))) (te_agree_on_sym _ _ _ Hagm)) as [l1' [H2' Hag']];
          exists l1'; split; [|apply te_agree_on_sym; exact Hag'];
          simpl in H1m; inv H1m;
          [ lazymatch goal with Hx1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s1) _ _ _ Out_normal,
              Hx23 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence (to_clight_stmt s2_1) (to_clight_stmt s2_2_1)) _ _ _ Out_normal |- _ =>
              inv Hx23;
              [ lazymatch goal with Hx2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s2_1) _ _ _ Out_normal,
                  Hx3 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s2_2_1) _ _ _ Out_normal |- _ =>
                  repeat rewrite Eapp_assoc; eapply ClightBigstep.exec_Sseq_1; [exact Hx1|];
                  eapply ClightBigstep.exec_Sseq_1; [exact Hx2|];
                  eapply ClightBigstep.exec_Sseq_1; [exact Hx3 | exact H2'] end
              | contradiction ] end
          | contradiction ] end.
      * lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt merged) _ _ _ _, Hno : out <> Out_normal |- _ =>
          destruct (rewrite_preinc_triple_sound fe ge eenv s1 s2_1 s2_2_1 tid merged le1 le2 m tr le2' m' out Hr P
                      (fun k Hk => Hread k (orb_true_intro _ _ (or_introl Hk))) (HnotP tid (or_introl eq_refl)) Hag Ha) as [l1' [H1' Hag']];
          exists l1'; split; [|exact Hag'];
          simpl in H1'; inv H1';
          [ lazymatch goal with Hx1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s1) _ _ _ Out_normal,
              Hx23 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence (to_clight_stmt s2_1) (to_clight_stmt s2_2_1)) _ _ _ out |- _ =>
              inv Hx23;
              [ lazymatch goal with Hx2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s2_1) _ _ _ Out_normal,
                  Hx3 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s2_2_1) _ _ _ out |- _ =>
                  eapply ClightBigstep.exec_Sseq_1; [exact Hx1|];
                  eapply ClightBigstep.exec_Sseq_1; [exact Hx2|];
                  apply ClightBigstep.exec_Sseq_2; [exact Hx3 | exact Hno] end
              | lazymatch goal with Hx2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s2_1) _ _ _ out |- _ =>
                  eapply ClightBigstep.exec_Sseq_1; [exact Hx1|]; apply ClightBigstep.exec_Sseq_2; [exact Hx2 | exact Hno] end ] end
          | apply ClightBigstep.exec_Sseq_2; assumption ] end.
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
  - destruct (norm_preinc_aux s1) as [t1 et] eqn:Ht; destruct (norm_preinc_aux s2) as [f1 ef] eqn:Hf.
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
  - destruct (norm_preinc_aux s1) as [b1 eb] eqn:Hb; destruct (norm_preinc_aux s2) as [inc1 einc] eqn:Hi.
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
  - destruct (norm_cases_with norm_preinc_aux c cases) as [cs1 ecs] eqn:Hnc; inversion Haux; subst.
    simpl in Hexec; inv Hexec;
    lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (to_clight_expr c) ?v,
      Hsa : Cop.sem_switch_arg ?v _ = Some ?n,
      Hsw0 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ?out0 |- _ =>
      assert (Heve : Clight.eval_expr ge eenv le1 m (to_clight_expr c) v)
        by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hev | reflexivity | intros id Hid; symmetry; apply Hag, Hread; rewrite sc_stmt_reads_id_switch, Hid; reflexivity]);
      assert (Hf : forall k b b' eb, In (k, b) cases -> norm_preinc_aux b = (b', eb) ->
        forall l1 l2 m0 t0 l2' m0' o0,
          (forall id, sc_stmt_reads_id id b' = true -> P id) ->
          (forall id, In id eb -> ~ P id) ->
          te_agree_on P l1 l2 ->
          ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt b') t0 l2' m0' o0 ->
          exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt b) t0 l1' m0' o0 /\ te_agree_on P l1' l2')
        by (clear - H; induction cases as [|[k0 b0] tl IHc]; intros k b b' eb Hin0; [inversion Hin0|];
            destruct H as [Hb0 Htl]; destruct Hin0 as [Heq|Hin0]; [inversion Heq; subst; intros Hnb l1 l2 m0 t0 l2' m0' o0 Hrd Hnp H0 Hx0; eapply Hb0; [exact Hnb | exact Hrd | exact Hnp | exact H0 | exact Hx0] | exact (IHc Htl k b b' eb Hin0)]);
      destruct (norm_cases_with_select_switch fe ge eenv norm_preinc_aux c cases cs1 ex P n Hf Hnc
                  (fun id Hid => Hread id ltac:(rewrite sc_stmt_reads_id_switch, Hid, orb_true_r; reflexivity))
                  HnotP le1 le2 m tr le2' m' out0 Hag Hsw0) as [le1' [Hsw Hag']];
      exists le1'; split; [eapply ClightBigstep.exec_Sswitch; eassumption | exact Hag'] end.
  - destruct (norm_preinc_aux s) as [s1' e1]; inversion Haux; subst; simpl in Hexec; inv Hexec.
Qed.

Theorem norm_preinc_clight_sound : forall fe ge eenv s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (norm_preinc_clight s)) tr le' m' out ->
  exists le_orig,
    ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le_orig m' out.
Proof.
  assert (Hstep : forall fe ge eenv s le m tr le' m' out,
    ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (fst (norm_preinc_aux s))) tr le' m' out ->
    exists le_orig, ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le_orig m' out).
  { intros fe ge eenv s le m tr le' m' out Hx.
    destruct (norm_preinc_aux s) as [s' ex] eqn:Haux; simpl in Hx.
    assert (Hdisj : forall id, In id ex -> ~ (sc_stmt_reads_id id s' = true)).
    { intros id Hin Hrd; rewrite (norm_preinc_aux_no_read _ _ _ Haux _ Hin) in Hrd; discriminate. }
    destruct (norm_preinc_aux_sound fe ge eenv s s' ex Haux
                (fun id => sc_stmt_reads_id id s' = true) (fun _ H => H) Hdisj
                le le m tr le' m' out (te_agree_on_refl _ _) Hx) as [lo [Ho _]]; exists lo; exact Ho. }
  intros fe ge eenv s le m tr le' m' out Hx; unfold norm_preinc_clight in Hx.
  apply Hstep in Hx as [l1 Hx]; apply Hstep in Hx; exact Hx.
Qed.

(* ========================================================================= *)
(* 6. Composed Tier B normalization entry points & end-to-end soundness      *)
(* ========================================================================= *)

Definition norm_cil_expr_tierb (e : cil_expr) : cil_expr :=
  norm_expr_tierb_cil (norm_cil_expr_full e).

Definition norm_clight_expr_tierb (e : clight_expr) : clight_expr :=
  norm_expr_tierb_clight (norm_clight_expr_full e).

Definition norm_cil_stmt_tierb (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  norm_voidptr_call_cil ret_ty
    (norm_stmt_tierb_expr_cil ret_ty (norm_cil_stmt_w26 ret_ty (norm_cil_body ret_ty s))).

Definition norm_clight_stmt_tierb (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  norm_reassoc_clight
    (norm_nested_sc_clight
      (norm_preinc_clight
        (norm_stmt_tierb_expr_clight ret_ty
          (norm_strip_trailing_void_return_clight ret_ty
            (norm_clight_stmt_w26 ret_ty (norm_clight_body s)))))).

Definition norm_cil_function_tierb (cf : cil_function) : cil_function :=
  mk_cil_function (cf_id cf) (cf_return cf) (cf_params cf) (cf_vars cf)
    (norm_cil_stmt_tierb (cf_return cf) (cf_body cf)).

Definition norm_clight_function_tierb (kf : clight_function) : clight_function :=
  mk_clight_function (kf_id kf) (kf_return kf) (kf_params kf) (kf_vars kf) (kf_temps kf)
    (norm_clight_stmt_tierb (kf_return kf) (kf_body kf)).

Definition norm_cil_program_tierb (cp : cil_program) : cil_program :=
  mk_cil_program (cp_machdep cp) (cp_composites cp) (cp_globals cp)
    (map norm_cil_function_tierb (cp_functions cp)) (cp_main cp).

Definition norm_clight_program_tierb (kp : clight_program) : clight_program :=
  mk_clight_program (kp_target kp) (kp_composites kp) (kp_globals kp)
    (map norm_clight_function_tierb (kp_functions kp)) (kp_main kp).

Lemma expr_eval_equiv_trans : forall ge eenv le m a b c,
  expr_eval_equiv ge eenv le m a b ->
  expr_eval_equiv ge eenv le m b c ->
  expr_eval_equiv ge eenv le m a c.
Proof.
  intros ge eenv le m a b c [H1e H1l] [H2e H2l]; split;
    [intro v; rewrite H1e, H2e; tauto | intros loc ofs bf; rewrite H1l, H2l; tauto].
Qed.

Theorem norm_cil_expr_tierb_sound : forall ge eenv le m e,
  expr_eval_equiv ge eenv le m (cil_to_clight_expr e) (cil_to_clight_expr (norm_cil_expr_tierb e)).
Proof.
  intros ge eenv le m e; unfold norm_cil_expr_tierb, norm_cil_expr_full.
  eapply expr_eval_equiv_trans; [apply norm_expr_cil_sound | ].
  eapply expr_eval_equiv_trans; [apply norm_expr_w26_cil_sound | apply norm_expr_tierb_cil_sound].
Qed.

Theorem norm_clight_expr_tierb_sound : forall ge eenv le m e,
  expr_eval_equiv ge eenv le m (to_clight_expr e) (to_clight_expr (norm_clight_expr_tierb e)).
Proof.
  intros ge eenv le m e; unfold norm_clight_expr_tierb, norm_clight_expr_full.
  eapply expr_eval_equiv_trans; [apply norm_expr_clight_sound | ].
  eapply expr_eval_equiv_trans; [apply norm_expr_w26_clight_sound | apply norm_expr_tierb_clight_sound].
Qed.

Theorem norm_cil_function_tierb_sound : forall fe ge e cf le m t le' m' out vres,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (cf_body cf)) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (cf_return cf)) vres m' ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (cf_body (norm_cil_function_tierb cf))) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (cf_return cf)) vres m'.
Proof.
  intros fe ge e cf le m t le' m' out vres Hexec Hres.
  destruct (norm_cil_function_stmt_sound fe ge e cf le m t le' m' out vres Hexec Hres) as [le1 [out1 [H1 Hres1]]].
  cbn [cf_body] in H1; unfold norm_cil_function_tierb; cbn [cf_body]; unfold norm_cil_stmt_tierb.
  destruct (proj1 (norm_stmt_tierb_expr_cil_sound fe ge e (cf_return cf) _) _ _ _ _ _ _ H1
              (outcome_result_value_cast_ok _ _ _ _ Hres1)) as [out2 [H2 Heq2]].
  assert (Hres2 : ClightBigstep.outcome_result_value out2 (to_ctype (cf_return cf)) vres m')
    by (apply (proj1 (outcome_ret_equiv_result_value _ _ _ _ _ Heq2)); exact Hres1).
  destruct (proj1 (norm_voidptr_call_cil_sound fe ge e (cf_return cf) _) _ _ _ _ _ _ H2
              (outcome_result_value_cast_ok _ _ _ _ Hres2)) as [out3 [H3 Heq3]].
  exists le1, out3; split; [exact H3 | apply (proj1 (outcome_ret_equiv_result_value _ _ _ _ _ Heq3)); exact Hres2].
Qed.

Theorem norm_clight_function_tierb_sound : forall fe ge e kf le m t le' m' out vres,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (kf_body (norm_clight_function_tierb kf))) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (kf_return kf)) vres m' ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (kf_body kf)) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (kf_return kf)) vres m'.
Proof.
  intros fe ge e kf le m t le' m' out vres Hx Hres.
  unfold norm_clight_function_tierb in Hx; cbn [kf_body] in Hx; unfold norm_clight_stmt_tierb in Hx.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t le' m' out)) in Hx.
  destruct (norm_nested_sc_clight_sound _ _ _ _ _ _ _ _ _ _ Hx) as [l1 Hx1].
  destruct (norm_preinc_clight_sound _ _ _ _ _ _ _ _ _ _ Hx1) as [l2 Hx2].
  destruct (proj2 (norm_stmt_tierb_expr_clight_sound fe ge e (kf_return kf) _) _ _ _ _ _ _ Hx2
              (outcome_result_value_cast_ok _ _ _ _ Hres)) as [o3 [Hx3 Ho3]].
  assert (Hres3 : ClightBigstep.outcome_result_value o3 (to_ctype (kf_return kf)) vres m')
    by (apply (proj1 (outcome_ret_equiv_result_value _ _ _ _ _ Ho3)); exact Hres).
  destruct (norm_strip_trailing_void_return_clight_sound fe ge e (kf_return kf) _ _ _ _ _ _ _ Hx3) as [o4 [Hx4 Ho4]].
  assert (Hres4 : ClightBigstep.outcome_result_value o4 (to_ctype (kf_return kf)) vres m')
    by (apply (proj1 (Ho4 vres m')); exact Hres3).
  exact (norm_clight_function_stmt_sound fe ge e kf le m t l2 m' o4 vres Hx4 Hres4).
Qed.

(* ========================================================================= *)
(* 6. Exact 3-channel backward temp liveness for CIL statements              *)
(* ========================================================================= *)

Definition out_agree (an ab ac : ident -> bool) (out : ClightBigstep.outcome)
  (le1 le2 : Clight.temp_env) : Prop :=
  match out with
  | Out_normal => te_agree_on (fun id => an id = true) le1 le2
  | Out_break => te_agree_on (fun id => ab id = true) le1 le2
  | Out_continue => te_agree_on (fun id => ac id = true) le1 le2
  | Out_return _ => True
  end.

Lemma out_agree_trans : forall an ab ac out le1 le2 le3,
  out_agree an ab ac out le1 le2 ->
  out_agree an ab ac out le2 le3 ->
  out_agree an ab ac out le1 le3.
Proof.
  intros an ab ac [| | |ov] le1 le2 le3 H1 H2; simpl in *; try exact I;
    intros id Hid; (transitivity (Maps.PTree.get id le2); [apply H1, Hid | apply H2, Hid]).
Qed.

Lemma out_agree_mono : forall an1 ab1 ac1 an2 ab2 ac2 out le1 le2,
  (forall id, an2 id = true -> an1 id = true) ->
  (forall id, ab2 id = true -> ab1 id = true) ->
  (forall id, ac2 id = true -> ac1 id = true) ->
  out_agree an1 ab1 ac1 out le1 le2 ->
  out_agree an2 ab2 ac2 out le1 le2.
Proof.
  intros an1 ab1 ac1 an2 ab2 ac2 [| | |ov] le1 le2 Hn Hb Hc H; simpl in *; try exact I;
    intros id Hid; apply H; auto.
Qed.

Fixpoint cil_stmt_live_in2 (id : ident) (an ab ac : bool) (s : cil_stmt) : bool :=
  match s with
  | CSSkip => an
  | CSBreak => ab
  | CSContinue => ac
  | CSReturn None => false
  | CSReturn (Some e) => cil_expr_reads_id id e
  | CSAssign lv r => cil_lval_reads_id id lv || cil_expr_reads_id id r || an
  | CSSetTemp t r => cil_expr_reads_id id r || (if Pos.eqb (pos_of_z t) id then false else an)
  | CSCall (Some t) fn args =>
      cil_expr_reads_id id fn || cil_expr_list_reads_id id args ||
      (if Pos.eqb (pos_of_z t) id then false else an)
  | CSCall None fn args => cil_expr_reads_id id fn || cil_expr_list_reads_id id args || an
  | CSVolatileLoad r a _ => cil_expr_reads_id id a || (if Pos.eqb (pos_of_z r) id then false else an)
  | CSVolatileStore a r _ => cil_expr_reads_id id a || cil_expr_reads_id id r || an
  | CSSeq a b => cil_stmt_live_in2 id (cil_stmt_live_in2 id an ab ac b) ab ac a
  | CSIf c t f => cil_expr_reads_id id c || cil_stmt_live_in2 id an ab ac t || cil_stmt_live_in2 id an ab ac f
  | CSLoop b inc =>
      let inc0 := cil_stmt_live_in2 id false an an inc in
      cil_stmt_live_in2 id inc0 an inc0 b
  | CSSwitch c cs => cil_expr_reads_id id c || cil_cases_reads_id id cs || an || ac
  | CSLabel _ b => cil_stmt_live_in2 id an ab ac b
  | CSGoto _ | CSAsm _ | CSGnuExt _ => an
  end.

Definition cil_loop_live_in2 (id : ident) (an : bool) (b inc : cil_stmt) : bool :=
  let inc0 := cil_stmt_live_in2 id false an an inc in
  cil_stmt_live_in2 id inc0 an inc0 b.

Lemma cil_stmt_live_in2_mono : forall s id an1 ab1 ac1 an2 ab2 ac2,
  (an1 = true -> an2 = true) ->
  (ab1 = true -> ab2 = true) ->
  (ac1 = true -> ac2 = true) ->
  cil_stmt_live_in2 id an1 ab1 ac1 s = true ->
  cil_stmt_live_in2 id an2 ab2 ac2 s = true.
Proof.
  intro s; induction s using cil_stmt_ind_full;
    intros id an1 ab1 ac1 an2 ab2 ac2 Hn Hb Hc Hl; simpl in *;
    try exact (Hn Hl); try exact (Hb Hl); try exact (Hc Hl); try exact Hl.
  - repeat rewrite orb_true_iff in *; destruct Hl as [[H1|H1]|H1]; auto.
  - rewrite orb_true_iff in *; destruct Hl as [H1|H1]; [left; exact H1 | right; destruct (Pos.eqb _ _); auto].
  - destruct ret; repeat rewrite orb_true_iff in *; [destruct Hl as [[H1|H1]|H1]; [left; left; exact H1 | left; right; exact H1 | right; destruct (Pos.eqb _ _); auto] | destruct Hl as [[H1|H1]|H1]; auto].
  - rewrite orb_true_iff in *; destruct Hl as [H1|H1]; [left; exact H1 | right; destruct (Pos.eqb _ _); auto].
  - repeat rewrite orb_true_iff in *; destruct Hl as [[H1|H1]|H1]; auto.
  - eapply IHs1; [|exact Hb|exact Hc|exact Hl]; intro H1; eapply IHs2; [exact Hn|exact Hb|exact Hc|exact H1].
  - repeat rewrite orb_true_iff in *; destruct Hl as [[H1|H1]|H1];
      [left; left; exact H1 | left; right; eapply IHs1; eauto | right; eapply IHs2; eauto].
  - eapply IHs1; [|exact Hn| |exact Hl]; intro H1; (eapply IHs2; [intro Hf; exact Hf|exact Hn|exact Hn|exact H1]).
  - repeat rewrite orb_true_iff in *; destruct Hl as [[[H1|H1]|H1]|H1]; auto.
  - eapply IHs; eauto.
Qed.

Lemma cil_loop_live_in2_fp : forall id an b inc,
  cil_stmt_live_in2 id
    (cil_stmt_live_in2 id (cil_loop_live_in2 id an b inc) an an inc) an
    (cil_stmt_live_in2 id (cil_loop_live_in2 id an b inc) an an inc) b =
  cil_loop_live_in2 id an b inc.
Proof.
  intros id an b inc; unfold cil_loop_live_in2.
  destruct (cil_stmt_live_in2 id (cil_stmt_live_in2 id false an an inc) an (cil_stmt_live_in2 id false an an inc) b) eqn:HL.
  - eapply cil_stmt_live_in2_mono; [|intro H; exact H| |exact HL];
      intro H1; (eapply cil_stmt_live_in2_mono; [intro; reflexivity|intro H; exact H|intro H; exact H|exact H1]).
  - exact HL.
Qed.

Lemma exec_Sloop_live_sim : forall fe ge eenv (L inc_L an : ident -> bool) b1 b2 inc1 inc2,
  (forall le1 le2 m tr le1' m' out,
     ClightBigstep.exec_stmt fe ge eenv le1 m b1 tr le1' m' out ->
     te_agree_on (fun id => L id = true) le1 le2 ->
     exists le2', ClightBigstep.exec_stmt fe ge eenv le2 m b2 tr le2' m' out /\
       out_agree inc_L an inc_L out le1' le2') ->
  (forall le1 le2 m tr le1' m' out,
     ClightBigstep.exec_stmt fe ge eenv le1 m inc1 tr le1' m' out ->
     te_agree_on (fun id => inc_L id = true) le1 le2 ->
     exists le2', ClightBigstep.exec_stmt fe ge eenv le2 m inc2 tr le2' m' out /\
       out_agree L an an out le1' le2') ->
  forall le1 le2 m tr le1' m' out,
    ClightBigstep.exec_stmt fe ge eenv le1 m (Clight.Sloop b1 inc1) tr le1' m' out ->
    te_agree_on (fun id => L id = true) le1 le2 ->
    forall ab ac,
    exists le2', ClightBigstep.exec_stmt fe ge eenv le2 m (Clight.Sloop b2 inc2) tr le2' m' out /\
      out_agree an ab ac out le1' le2'.
Proof.
  intros fe ge eenv L inc_L an b1 b2 inc1 inc2 Hb Hinc le1 le2 m tr le1' m' out Hx.
  remember (Clight.Sloop b1 inc1) as sl eqn:Hsl; revert le2.
  induction Hx; try discriminate; inv Hsl; intros leB Hag ab ac.
  - destruct (Hb _ _ _ _ _ _ _ Hx Hag) as [le2' [Hb2 Hago]].
    exists le2'; split; [eapply ClightBigstep.exec_Sloop_stop1; [exact Hb2 | exact H] | inv H; exact Hago].
  - destruct (Hb _ _ _ _ _ _ _ Hx1 Hag) as [le2m [Hb2 Hagm]].
    assert (Hag_inc : te_agree_on (fun id => inc_L id = true) le1 le2m) by (inv H; exact Hagm).
    destruct (Hinc _ _ _ _ _ _ _ Hx2 Hag_inc) as [le2' [Hi2 Hago]].
    exists le2'; split; [eapply ClightBigstep.exec_Sloop_stop2; [exact Hb2 | exact H | exact Hi2 | exact H0] | inv H0; exact Hago].
  - destruct (Hb _ _ _ _ _ _ _ Hx1 Hag) as [le2m [Hb2 Hagm]].
    assert (Hag_inc : te_agree_on (fun id => inc_L id = true) le1 le2m) by (inv H; exact Hagm).
    destruct (Hinc _ _ _ _ _ _ _ Hx2 Hag_inc) as [le2n [Hi2 Hagn]].
    destruct (IHHx3 Hb Hinc eq_refl le2n Hagn ab ac) as [le2' [Hl2 Hago]].
    exists le2'; split; [eapply ClightBigstep.exec_Sloop_loop; [exact Hb2 | exact H | exact Hi2 | exact Hl2] | exact Hago].
Qed.

Lemma cil_exec_stmt_te_agree_live : forall fe ge e cs le1 le2 m tr le1' m' out an ab ac,
  ClightBigstep.exec_stmt fe ge e le1 m (cil_to_clight_stmt cs) tr le1' m' out ->
  te_agree_on (fun id => cil_stmt_live_in2 id (an id) (ab id) (ac id) cs = true) le1 le2 ->
  exists le2',
    ClightBigstep.exec_stmt fe ge e le2 m (cil_to_clight_stmt cs) tr le2' m' out /\
    out_agree an ab ac out le1' le2'.
Proof.
  intros fe ge e cs; induction cs using cil_stmt_ind_full;
    intros le1 le2 m tr le1' m' out an ab ac Hexec Hag; simpl in *.
  - inv Hexec; exists le2; split; [constructor | exact Hag].
  - inv Hexec; exists le2; split;
    [ eapply ClightBigstep.exec_Sassign;
      [ eapply (proj2 (cil_eval_expr_te_agree ge e m _ le2)); [eassumption | reflexivity | intros id Hid; apply Hag; rewrite cil_lval_reads_id_to_expr in Hid; rewrite Hid; reflexivity]
      | eapply (proj1 (cil_eval_expr_te_agree ge e m _ le2)); [eassumption | reflexivity | intros id Hid; apply Hag; rewrite Hid, orb_true_r; reflexivity]
      | eassumption | eassumption ]
    | intros id Hid; apply Hag; rewrite Hid, orb_true_r; reflexivity ].
  - inv Hexec; exists (Maps.PTree.set (pos_of_z t) v le2); split;
    [ eapply ClightBigstep.exec_Sset; eapply (proj1 (cil_eval_expr_te_agree ge e _ _ le2)); [eassumption | reflexivity | intros id Hid; apply Hag; rewrite Hid; reflexivity]
    | intros id Hid; destruct (Pos.eqb (pos_of_z t) id) eqn:Eq;
      [ apply Pos.eqb_eq in Eq; subst; rewrite !Maps.PTree.gss; reflexivity
      | apply Pos.eqb_neq in Eq; rewrite !Maps.PTree.gso by (intro Heq; apply Eq; symmetry; exact Heq); apply Hag; rewrite (proj2 (Pos.eqb_neq _ _) Eq), Hid, orb_true_r; reflexivity ] ].
  - inv Hexec; exists (Clight.set_opttemp (option_map pos_of_z ret) vres le2); split;
    [ eapply ClightBigstep.exec_Scall;
      [ eassumption
      | eapply (proj1 (cil_eval_expr_te_agree ge e m _ le2)); [eassumption | reflexivity | intros id Hid; apply Hag; destruct ret; rewrite Hid; reflexivity]
      | eapply cil_eval_exprlist_te_agree; [eassumption | intros id Hid; apply Hag; destruct ret; rewrite Hid, orb_true_r; reflexivity]
      | eassumption | eassumption | eassumption ]
    | destruct ret as [t|]; simpl;
      [ intros id Hid; destruct (Pos.eqb (pos_of_z t) id) eqn:Eq;
        [ apply Pos.eqb_eq in Eq; subst; rewrite !Maps.PTree.gss; reflexivity
        | apply Pos.eqb_neq in Eq; rewrite !Maps.PTree.gso by (intro Heq; apply Eq; symmetry; exact Heq); apply Hag; rewrite (proj2 (Pos.eqb_neq _ _) Eq), Hid, orb_true_r; reflexivity ]
      | intros id Hid; apply Hag; rewrite Hid, orb_true_r; reflexivity ] ].
  - inv Hexec; exists (Clight.set_opttemp (Some (pos_of_z r)) vres le2); split;
    [ eapply ClightBigstep.exec_Sbuiltin; [eapply cil_eval_exprlist_te_agree with (es := [a]); [eassumption | intros id Hid; apply Hag; simpl in *; rewrite orb_false_r in Hid; rewrite Hid; reflexivity] | eassumption]
    | simpl; intros id Hid; destruct (Pos.eqb (pos_of_z r) id) eqn:Eq;
      [ apply Pos.eqb_eq in Eq; subst; rewrite !Maps.PTree.gss; reflexivity
      | apply Pos.eqb_neq in Eq; rewrite !Maps.PTree.gso by (intro Heq; apply Eq; symmetry; exact Heq); apply Hag; rewrite (proj2 (Pos.eqb_neq _ _) Eq), Hid, orb_true_r; reflexivity ] ].
  - inv Hexec; exists le2; split;
    [ change le2 with (Clight.set_opttemp None vres le2); eapply ClightBigstep.exec_Sbuiltin;
      [ eapply cil_eval_exprlist_te_agree with (es := [a; r]); [eassumption | intros id Hid; apply Hag; simpl in *; rewrite orb_false_r in Hid; rewrite Hid; reflexivity] | eassumption ]
    | intros id Hid; apply Hag; rewrite Hid, orb_true_r; reflexivity ].
  - inv Hexec;
    [ lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt cs1) _ _ _ Out_normal, H2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt cs2) _ _ _ _ |- _ =>
        destruct (IHcs1 _ _ _ _ _ _ _ (fun id => cil_stmt_live_in2 id (an id) (ab id) (ac id) cs2) ab ac H1 Hag) as [le2m [Hs1 Hag1]];
        destruct (IHcs2 _ _ _ _ _ _ _ an ab ac H2 Hag1) as [le2' [Hs2 Hag2]];
        exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2] end
    | lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt cs1) _ _ _ _, Hno : out <> Out_normal |- _ =>
        destruct (IHcs1 _ _ _ _ _ _ _ (fun id => cil_stmt_live_in2 id (an id) (ab id) (ac id) cs2) ab ac H1 Hag) as [le2' [Hs1 Hag1]];
        exists le2'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | destruct out; try contradiction; exact Hag1] end ].
  - inv Hexec; lazymatch goal with Hc : Clight.eval_expr _ _ _ _ _ ?v, Hb : Cop.bool_val ?v _ _ = Some ?b, Hs : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      assert (Hc2 : Clight.eval_expr ge e le2 m (cil_to_clight_expr c) v)
        by (eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [exact Hc | reflexivity | intros id Hid; apply Hag; rewrite Hid; reflexivity]);
      destruct b;
      [ destruct (IHcs1 _ _ _ _ _ _ _ an ab ac Hs (te_agree_on_mono _ _ _ _ (fun id Hid => orb_l _ _ (orb_r _ _ Hid)) Hag)) as [le2' [H1 Hag1]];
        exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hc2 | exact Hb | exact H1] | exact Hag1]
      | destruct (IHcs2 _ _ _ _ _ _ _ an ab ac Hs (te_agree_on_mono _ _ _ _ (fun id Hid => orb_r _ _ Hid) Hag)) as [le2' [H2 Hag2]];
        exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hc2 | exact Hb | exact H2] | exact Hag2] ] end.
  - set (L := fun id => cil_loop_live_in2 id (an id) cs1 cs2).
    set (inc_L := fun id => cil_stmt_live_in2 id (L id) (an id) (an id) cs2).
    eapply (exec_Sloop_live_sim fe ge e L inc_L an (cil_to_clight_stmt cs1) (cil_to_clight_stmt cs1) (cil_to_clight_stmt cs2) (cil_to_clight_stmt cs2)).
    + intros leA leB m0 t0 leA' m0' out0 Hs HagA.
      apply (IHcs1 _ _ _ _ _ _ _ inc_L an inc_L Hs).
      eapply te_agree_on_mono; [|exact HagA]; intros id Hid; unfold inc_L in Hid; unfold L in Hid |- *; rewrite cil_loop_live_in2_fp in Hid; exact Hid.
    + intros leA leB m0 t0 leA' m0' out0 Hs HagA.
      exact (IHcs2 _ _ _ _ _ _ _ L an an Hs HagA).
    + exact Hexec.
    + exact Hag.
  - set (Psw := fun id => cil_expr_reads_id id c || cil_cases_reads_id id cases || an id || ac id = true).
    assert (Hread : forall id, cil_stmt_reads_id id (CSSwitch c cases) = true -> Psw id).
    { intros id Hid; unfold Psw; simpl in Hid.
      assert (Hcs : (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_reads_id id b || go tl end) cases = cil_cases_reads_id id cases)
        by (clear; induction cases as [|[k b] tl IH]; [reflexivity | simpl; rewrite IH; reflexivity]).
      rewrite Hcs in Hid; rewrite Hid; reflexivity. }
    destruct (cil_exec_stmt_te_agree fe ge e (CSSwitch c cases) le1 le2 m tr le1' m' out Hexec Psw Hread Hag) as [le2' [Hsw Hag2]].
    exists le2'; split; [exact Hsw |].
    inv Hexec; lazymatch goal with Hsw0 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement _) _ _ _ ?o0 |- _ =>
      destruct o0; simpl in *; try exact I;
        intros id Hid; apply Hag2; unfold Psw; rewrite Hid, !orb_true_r; reflexivity end.
  - inv Hexec; exists le2; split; [constructor | exact Hag].
  - inv Hexec; exists le2; split; [constructor | exact Hag].
  - destruct oe; [inv Hexec; exists le2; split; [eapply ClightBigstep.exec_Sreturn_some; eapply (proj1 (cil_eval_expr_te_agree ge e _ _ le2)); [eassumption | reflexivity | exact Hag] | exact I] | inv Hexec; exists le2; split; [constructor | exact I]].
  - inv Hexec; exists le2; split; [constructor | exact Hag].
  - inv Hexec.
  - inv Hexec; exists le2; split; [constructor | exact Hag].
  - inv Hexec.
Qed.

Lemma cil_stmt_live_in2_le_reads : forall s id an ab ac,
  cil_stmt_live_in2 id an ab ac s = true ->
  cil_stmt_reads_id id s = true \/ an = true \/ ab = true \/ ac = true.
Proof.
  intro s; induction s using cil_stmt_ind_full; intros id an ab ac Hl; simpl in *;
    try solve [right; auto]; try solve [left; exact Hl].
  - repeat rewrite orb_true_iff in Hl; destruct Hl as [[H1|H1]|H1]; [left; rewrite H1; reflexivity | left; rewrite H1, orb_true_r; reflexivity | right; left; exact H1].
  - rewrite orb_true_iff in Hl; destruct Hl as [H1|H1]; [left; exact H1 | destruct (Pos.eqb _ _); [discriminate | right; left; exact H1]].
  - destruct ret; repeat rewrite orb_true_iff in Hl;
    [ destruct Hl as [[H1|H1]|H1]; [left; rewrite H1; reflexivity | left; rewrite H1, orb_true_r; reflexivity | destruct (Pos.eqb _ _); [discriminate | right; left; exact H1]]
    | destruct Hl as [[H1|H1]|H1]; [left; rewrite H1; reflexivity | left; rewrite H1, orb_true_r; reflexivity | right; left; exact H1] ].
  - rewrite orb_true_iff in Hl; destruct Hl as [H1|H1]; [left; exact H1 | destruct (Pos.eqb _ _); [discriminate | right; left; exact H1]].
  - repeat rewrite orb_true_iff in Hl; destruct Hl as [[H1|H1]|H1]; [left; rewrite H1; reflexivity | left; rewrite H1, orb_true_r; reflexivity | right; left; exact H1].
  - destruct (IHs1 _ _ _ _ Hl) as [H1|[H2|[H3|H4]]];
    [ left; rewrite H1; reflexivity
    | destruct (IHs2 _ _ _ _ H2) as [H2a|H2b]; [left; rewrite H2a, orb_true_r; reflexivity | right; exact H2b]
    | right; right; left; exact H3
    | right; right; right; exact H4 ].
  - repeat rewrite orb_true_iff in Hl; destruct Hl as [[H1|H1]|H1];
    [ left; rewrite H1; reflexivity
    | destruct (IHs1 _ _ _ _ H1) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2]
    | destruct (IHs2 _ _ _ _ H1) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2] ].
  - destruct (IHs1 _ _ _ _ Hl) as [H1|[H2|[H3|H4]]];
    [ left; rewrite H1; reflexivity
    | destruct (IHs2 _ _ _ _ H2) as [H2a|[Hf|[H2b|H2c]]]; try discriminate; [left; rewrite H2a, orb_true_r; reflexivity | right; left; exact H2b | right; left; exact H2c]
    | right; left; exact H3
    | destruct (IHs2 _ _ _ _ H4) as [H2a|[Hf|[H2b|H2c]]]; try discriminate; [left; rewrite H2a, orb_true_r; reflexivity | right; left; exact H2b | right; left; exact H2c] ].
  - repeat rewrite orb_true_iff in Hl; destruct Hl as [[[H1|H1]|H1]|H1];
    [ left; rewrite H1; reflexivity
    | left; assert (Hcs : (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_reads_id id b || go tl end) cases = cil_cases_reads_id id cases)
        by (clear; induction cases as [|[k b] tl IH]; [reflexivity | simpl; rewrite IH; reflexivity]);
      rewrite Hcs, H1, orb_true_r; reflexivity
    | right; left; exact H1
    | right; right; right; exact H1 ].
  - exact (IHs _ _ _ _ Hl).
Qed.

Lemma seq_of_ls_live_sim : forall fe ge eenv (la an ac : ident -> bool) ls1 ls2,
  ls_rel (fun s1 s2 => forall le1 le2 m tr le1' m' out,
    ClightBigstep.exec_stmt fe ge eenv le1 m s1 tr le1' m' out ->
    te_agree_on (fun id => la id = true) le1 le2 ->
    exists le2', ClightBigstep.exec_stmt fe ge eenv le2 m s2 tr le2' m' out /\
      out_agree la an ac out le1' le2') ls1 ls2 ->
  forall le1 le2 m tr le1' m' out,
    ClightBigstep.exec_stmt fe ge eenv le1 m (Clight.seq_of_labeled_statement ls1) tr le1' m' out ->
    te_agree_on (fun id => la id = true) le1 le2 ->
    exists le2', ClightBigstep.exec_stmt fe ge eenv le2 m (Clight.seq_of_labeled_statement ls2) tr le2' m' out /\
      out_agree la an ac out le1' le2'.
Proof.
  intros fe ge eenv la an ac ls1; induction ls1 as [|k1 b1 t1 IH]; destruct ls2 as [|k2 b2 t2];
    simpl; intros Hr le1 le2 m tr le1' m' out Hx Hag; try contradiction.
  - inv Hx; exists le2; split; [constructor | exact Hag].
  - destruct Hr as [_ [Hb Ht]]; inv Hx.
    + destruct (Hb _ _ _ _ _ _ _ ltac:(eassumption) Hag) as [le2m [Hb2 Hagm]].
      destruct (IH _ Ht _ _ _ _ _ _ _ ltac:(eassumption) Hagm) as [le2' [Ht2 Hag2]].
      exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2].
    + destruct (Hb _ _ _ _ _ _ _ ltac:(eassumption) Hag) as [le2' [Hb2 Hag2]].
      exists le2'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Hag2].
Qed.

Lemma sem_cast_to_bool_of_bool_val : forall v ty m b,
  Cop.bool_val v ty m = Some b ->
  Cop.sem_cast v ty (Ctypes.Tint Ctypes.IBool Ctypes.Unsigned Ctypes.noattr) m =
  Some (Values.Vint (if b then Integers.Int.one else Integers.Int.zero)).
Proof.
  intros v ty m b Hb; unfold Cop.bool_val in Hb; unfold Cop.sem_cast.
  destruct ty as [|[] [] ?|[] ?|[] ?|? ?|? ? ?|? ?|? ?|? ?];
    simpl in *; try discriminate;
    destruct v; simpl in *; try discriminate;
    try (inv Hb; destruct (Integers.Int.eq _ _); reflexivity);
    try (inv Hb; destruct (Integers.Int64.eq _ _); reflexivity);
    try (inv Hb; destruct (Floats.Float.cmp _ _ _); reflexivity);
    try (inv Hb; destruct (Floats.Float32.cmp _ _ _); reflexivity);
    try (destruct (Memory.Mem.weak_valid_pointer m b0 (Integers.Ptrofs.unsigned i)); inv Hb; reflexivity).
Qed.

Fixpoint subst_cil_set_to_assign (t : Z) (lv : cil_lval) (ty : btype) (s : cil_stmt) : option cil_stmt :=
  match s with
  | CSSetTemp t1 e1 =>
      if Z.eqb t1 t && btype_eqb (cil_typeof e1) ty then Some (CSAssign lv e1) else None
  | CSIf c st sf =>
      match subst_cil_set_to_assign t lv ty st, subst_cil_set_to_assign t lv ty sf with
      | Some st', Some sf' => Some (CSIf c st' sf')
      | _, _ => None
      end
  | CSSeq a b =>
      match subst_cil_set_to_assign t lv ty b with
      | Some b' => Some (CSSeq a b')
      | None => None
      end
  | _ => None
  end.

Lemma subst_cil_set_to_assign_sound : forall fe ge eenv t lv ty s s' le1 le2 m tr le1' m' out P,
  subst_cil_set_to_assign t lv ty s = Some s' ->
  cil_lval_reads_id (pos_of_z t) lv = false ->
  ~ P (pos_of_z t) ->
  te_agree_on (fun id => cil_stmt_reads_id id s = true \/ cil_lval_reads_id id lv = true \/ P id) le1 le2 ->
  ClightBigstep.exec_stmt fe ge eenv le1 m
    (cil_to_clight_stmt (CSSeq s (CSAssign lv (CETemp t ty)))) tr le1' m' out ->
  exists le2',
    ClightBigstep.exec_stmt fe ge eenv le2 m (cil_to_clight_stmt s') tr le2' m' out /\
    te_agree_on P le1' le2'.
Proof.
  intros fe ge eenv t lv ty s;
    induction s as [| |t1 e1| | | |s1 IHs1 s2 IHs2|c s1 IHs1 s2 IHs2| | | | | | | | |];
    intros s' le1 le2 m tr le1' m' out P Hsub Hnlv Hnp Hag Hx; simpl in Hsub; try discriminate.
  - destruct (Z.eqb t1 t && btype_eqb (cil_typeof e1) ty) eqn:Hg; [|discriminate].
    apply andb_true_iff in Hg as [Ht1 He1]; apply Z.eqb_eq in Ht1; apply btype_eqb_eq in He1; subst t1; inv Hsub.
    simpl in Hx; inv Hx; [|lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hno : out <> Out_normal |- _ => inv Ha; exfalso; apply Hno; reflexivity end].
    lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sset _ _) _ _ _ Out_normal, Hb : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ =>
      inv Ha; inv Hb; lazymatch goal with
      | Hrv : Clight.eval_expr _ _ le1 ?m0 (cil_to_clight_expr e1) ?v1,
        Hlv : Clight.eval_lvalue _ _ _ ?m0 _ ?loc ?ofs ?bf,
        He2 : Clight.eval_expr _ _ _ ?m0 (Clight.Etempvar _ _) ?v2,
        Hca : Cop.sem_cast ?v2 _ _ ?m0 = Some ?v,
        Haa : Clight.assign_loc _ _ ?m0 ?loc ?ofs ?bf ?v m' |- _ =>
        inv He2; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
        rewrite Maps.PTree.gss in *; lazymatch goal with Hq : Some v1 = Some v2 |- _ => injection Hq as <- end;
        exists le2; split;
        [ rewrite E0_left; simpl; eapply ClightBigstep.exec_Sassign;
          [ eapply (proj2 (cil_eval_expr_te_agree ge eenv m0 (Maps.PTree.set (pos_of_z t) v1 le1) le2));
            [ exact Hlv | reflexivity | intros id Hid; rewrite cil_lval_reads_id_to_expr in Hid; rewrite Maps.PTree.gso; [apply Hag; right; left; exact Hid | intro Heq; subst; congruence] ]
          | eapply (proj1 (cil_eval_expr_te_agree ge eenv m0 le1 le2)); [exact Hrv | reflexivity | intros id Hid; apply Hag; left; exact Hid]
          | rewrite cil_to_clight_expr_typeof; exact Hca
          | exact Haa ]
        | intros id Hp; rewrite Maps.PTree.gso; [apply Hag; right; right; exact Hp | intro Heq; subst; contradiction] ] end end.
  - destruct (subst_cil_set_to_assign t lv ty s2) as [s2'|] eqn:Hs2; [|discriminate]; inv Hsub.
    simpl in Hx; inv Hx.
    + lazymatch goal with H12 : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Ssequence _ _) _ _ _ Out_normal, Hasg : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ =>
        inv H12; [|lazymatch goal with Hno : Out_normal <> Out_normal |- _ => exfalso; apply Hno; reflexivity end];
        lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ le1 m (cil_to_clight_stmt s1) ?ta ?le1a ?m1 Out_normal, Hb : ClightBigstep.exec_stmt _ _ _ ?le1a ?m1 (cil_to_clight_stmt s2) ?tb ?le1b ?m2 Out_normal |- _ =>
          destruct (cil_exec_stmt_te_agree fe ge eenv s1 le1 le2 m ta le1a m1 Out_normal Ha
                      (fun id => cil_stmt_reads_id id s1 = true \/ cil_stmt_reads_id id s2 = true \/ cil_lval_reads_id id lv = true \/ P id)
                      (fun id Hid => or_introl Hid)
                      (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_l _ _ H') | or_intror (or_introl H') => or_introl (orb_r _ _ H') | or_intror (or_intror H') => or_intror H' end) Hag))
            as [le2a [Hx1 Hag1]];
          destruct (IHs2 s2' le1a le2a m1 _ le1' m' out P eq_refl Hnlv Hnp
                      (te_agree_on_mono _ _ _ _ (fun id H => or_intror H) Hag1)
                      ltac:(eapply ClightBigstep.exec_Sseq_1; [exact Hb | exact Hasg])) as [le2' [Hx2 Hag2]];
          exists le2'; split; [rewrite Eapp_assoc; eapply ClightBigstep.exec_Sseq_1; [exact Hx1 | exact Hx2] | exact Hag2] end end.
    + lazymatch goal with H12 : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Ssequence _ _) tr le1' m' out, Hno : out <> Out_normal |- _ =>
        inv H12;
        [ lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ le1 m (cil_to_clight_stmt s1) ?ta ?le1a ?m1 Out_normal, Hb : ClightBigstep.exec_stmt _ _ _ ?le1a ?m1 (cil_to_clight_stmt s2) ?tb le1' m' out |- _ =>
            destruct (cil_exec_stmt_te_agree fe ge eenv s1 le1 le2 m ta le1a m1 Out_normal Ha
                        (fun id => cil_stmt_reads_id id s1 = true \/ cil_stmt_reads_id id s2 = true \/ cil_lval_reads_id id lv = true \/ P id)
                        (fun id Hid => or_introl Hid)
                        (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_l _ _ H') | or_intror (or_introl H') => or_introl (orb_r _ _ H') | or_intror (or_intror H') => or_intror H' end) Hag))
              as [le2a [Hx1 Hag1]];
            destruct (IHs2 s2' le1a le2a m1 tb le1' m' out P eq_refl Hnlv Hnp
                        (te_agree_on_mono _ _ _ _ (fun id H => or_intror H) Hag1)
                        ltac:(eapply ClightBigstep.exec_Sseq_2; [exact Hb | exact Hno])) as [le2' [Hx2 Hag2]];
            exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; [exact Hx1 | exact Hx2] | exact Hag2] end
        | lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ le1 m (cil_to_clight_stmt s1) tr le1' m' out |- _ =>
            destruct (cil_exec_stmt_te_agree fe ge eenv s1 le1 le2 m tr le1' m' out Ha
                        (fun id => cil_stmt_reads_id id s1 = true \/ P id) (fun id Hid => or_introl Hid)
                        (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_l _ _ H') | or_intror Hp => or_intror (or_intror Hp) end) Hag))
              as [le2' [Hx1 Hag1]];
            exists le2'; split; [eapply ClightBigstep.exec_Sseq_2; [exact Hx1 | exact Hno] | eapply te_agree_on_mono; [|exact Hag1]; intros id Hp; right; exact Hp] end ] end.
  - destruct (subst_cil_set_to_assign t lv ty s1) as [s1'|] eqn:Hs1; [|discriminate].
    destruct (subst_cil_set_to_assign t lv ty s2) as [s2'|] eqn:Hs2; [|discriminate]; inv Hsub.
    simpl in Hx; inv Hx;
    [ lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sifthenelse _ _ _) _ _ _ Out_normal, Hasg : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ =>
        inv Hif; lazymatch goal with Hev : Clight.eval_expr _ _ le1 m (cil_to_clight_expr c) ?v, Hbv : Cop.bool_val ?v _ m = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ le1 m _ _ _ _ Out_normal |- _ =>
          assert (Hev2 : Clight.eval_expr ge eenv le2 m (cil_to_clight_expr c) v)
            by (eapply (proj1 (cil_eval_expr_te_agree ge eenv m le1 le2)); [exact Hev | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
          destruct b;
          [ destruct (IHs1 s1' le1 le2 m _ le1' m' out P eq_refl Hnlv Hnp (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_l _ _ (orb_r _ _ H')) | or_intror H' => or_intror H' end) Hag) ltac:(eapply ClightBigstep.exec_Sseq_1; [exact Hbr | exact Hasg])) as [le2' [H1' Hag1]];
            exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hev2 | exact Hbv | exact H1'] | exact Hag1]
          | destruct (IHs2 s2' le1 le2 m _ le1' m' out P eq_refl Hnlv Hnp (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_r _ _ H') | or_intror H' => or_intror H' end) Hag) ltac:(eapply ClightBigstep.exec_Sseq_1; [exact Hbr | exact Hasg])) as [le2' [H2' Hag2]];
            exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hev2 | exact Hbv | exact H2'] | exact Hag2] ] end end
    | lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sifthenelse _ _ _) tr le1' m' out, Hno : out <> Out_normal |- _ =>
        inv Hif; lazymatch goal with Hev : Clight.eval_expr _ _ le1 m (cil_to_clight_expr c) ?v, Hbv : Cop.bool_val ?v _ m = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ le1 m _ tr le1' m' out |- _ =>
          assert (Hev2 : Clight.eval_expr ge eenv le2 m (cil_to_clight_expr c) v)
            by (eapply (proj1 (cil_eval_expr_te_agree ge eenv m le1 le2)); [exact Hev | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
          destruct b;
          [ destruct (IHs1 s1' le1 le2 m tr le1' m' out P eq_refl Hnlv Hnp (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_l _ _ (orb_r _ _ H')) | or_intror H' => or_intror H' end) Hag) ltac:(eapply ClightBigstep.exec_Sseq_2; [exact Hbr | exact Hno])) as [le2' [H1' Hag1]];
            exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hev2 | exact Hbv | exact H1'] | exact Hag1]
          | destruct (IHs2 s2' le1 le2 m tr le1' m' out P eq_refl Hnlv Hnp (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_r _ _ H') | or_intror H' => or_intror H' end) Hag) ltac:(eapply ClightBigstep.exec_Sseq_2; [exact Hbr | exact Hno])) as [le2' [H2' Hag2]];
            exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hev2 | exact Hbv | exact H2'] | exact Hag2] ] end end ].
Qed.
