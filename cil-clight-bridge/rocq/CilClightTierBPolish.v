(** * CilClightTierBPolish: Round-2 CompCert 3.18 ClightBigstep normalizers
      completing Tier B corpus coverage (`oscs_jsmn`, `oscs_khash`, `oscs_qlz`,
      `oscs_x509_parser`):
      - Pass P1: Generalized Clight `KSIf` temp-to-assign (any pure non-volatile
        lvalue including `p->f`) and `KSIf` temp-to-return folding.
      - Pass P2: Clight constant-condition `KSIf` folding (`if (1)`, `if (0)`,
        `if (a == b)` / `if (a != b)`), double-negation break/continue flip
        (`if (!e) skip else break` -> `if (e) break else skip`), and `void*`
        call-return implicit pointer cast stripping / temp retyping.
      - Pass P3: CIL boolean-temp `CSIf` normalization (`if (c) t=0 else t=1`
        -> `t = !c`; `if (c) t=1 else t=0` -> `t = (_Bool)c`), dead temp-to-
        assign/return folding, and ternary-return `CSIf` folding.
      - Composed Round-2 Tier B entry points & end-to-end soundness theorems. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Errors Values AST Events Globalenvs Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit CilClightPostInc
  CilClightNormalize CilClightExprNorm CilClightStmtNorm CilClightTierBNorm
  CilClightNestedSc CilClightPreInc.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.

(* ========================================================================= *)
(* 1. Pass P1: Generalized Clight KSIf -> KSAssign / KSReturn folding        *)
(* ========================================================================= *)

Fixpoint subst_set_to_assign_gen (t : Z) (lv : clight_expr) (tlv : btype) (s : clight_stmt)
  : option clight_stmt :=
  match s with
  | KSSet t1 e1 =>
      if Z.eqb t1 t && btype_eqb (clight_typeof e1) tlv && negb (sc_expr_reads_id (pos_of_z t) e1) then
        Some (KSAssign lv e1)
      else None
  | KSIf c st sf =>
      if negb (sc_expr_reads_id (pos_of_z t) c) then
        match subst_set_to_assign_gen t lv tlv st, subst_set_to_assign_gen t lv tlv sf with
        | Some st', Some sf' => Some (KSIf c st' sf')
        | _, _ => None
        end
      else None
  | KSSeq a b =>
      if negb (sc_stmt_reads_id (pos_of_z t) a) then
        match subst_set_to_assign_gen t lv tlv b with
        | Some b' => Some (KSSeq a b')
        | None => None
        end
      else None
  | _ => None
  end.

Fixpoint subst_set_to_return (t : Z) (ret_ty : btype) (s : clight_stmt)
  : option clight_stmt :=
  match s with
  | KSSet t1 e1 =>
      if Z.eqb t1 t && negb (sc_expr_reads_id (pos_of_z t) e1) then
        if btype_eqb (clight_typeof e1) ret_ty then
          Some (KSReturn (Some e1))
        else if btype_eqb ret_ty (BTint BI32 BSigned false) then
          match e1 with
          | KECast e (BTint BIBool BUnsigned false) =>
              Some (KSIf e
                (KSReturn (Some (KEConstInt 1 (BTint BI32 BSigned false))))
                (KSReturn (Some (KEConstInt 0 (BTint BI32 BSigned false)))))
          | KEConstInt v (BTint BIBool BUnsigned false) =>
              if Z.eqb v 0 || Z.eqb v 1 then
                Some (KSReturn (Some (KEConstInt v (BTint BI32 BSigned false))))
              else None
          | _ => None
          end
        else None
      else None
  | KSIf c st sf =>
      if negb (sc_expr_reads_id (pos_of_z t) c) then
        match subst_set_to_return t ret_ty st, subst_set_to_return t ret_ty sf with
        | Some st', Some sf' => Some (KSIf c st' sf')
        | _, _ => None
        end
      else None
  | KSSeq a b =>
      if negb (sc_stmt_reads_id (pos_of_z t) a) then
        match subst_set_to_return t ret_ty b with
        | Some b' => Some (KSSeq a b')
        | None => None
        end
      else None
  | _ => None
  end.

Definition rewrite_tierb_if_pair (ret_ty : btype) (s1 s2 : clight_stmt)
  : option (ident * clight_stmt) :=
  match s1, s2 with
  | KSIf _ _ _, KSAssign lv (KETemp t3 tt3) =>
      let tid := pos_of_z t3 in
      if Z.gtb t3 0 && negb (btype_volatile (clight_typeof lv)) &&
         negb (btype_volatile tt3) && negb (sc_expr_reads_id tid lv) then
        match subst_set_to_assign_gen t3 lv tt3 s1 with
        | Some merged => if negb (sc_stmt_reads_id tid merged) then Some (tid, merged) else None
        | None => None
        end
      else None
  | KSIf _ _ _, KSReturn (Some (KETemp t3 tt3)) =>
      let tid := pos_of_z t3 in
      if Z.gtb t3 0 && btype_eqb tt3 ret_ty && negb (btype_volatile ret_ty) then
        match subst_set_to_return t3 ret_ty s1 with
        | Some merged => if negb (sc_stmt_reads_id tid merged) then Some (tid, merged) else None
        | None => None
        end
      else None
  | _, _ => None
  end.

Definition norm_if_fold_seq_direct (ret_ty : btype) (a b : clight_stmt)
  : option (clight_stmt * list ident) :=
  match is_ksseq b with
  | Some (b1, b2) =>
      match rewrite_tierb_if_pair ret_ty a b1 with
      | Some (tid, merged) =>
          if negb (sc_stmt_reads_id tid b2) then Some (KSSeq merged b2, [tid]) else None
      | None => None
      end
  | None =>
      match rewrite_tierb_if_pair ret_ty a b with
      | Some (tid, merged) => Some (merged, [tid])
      | None => None
      end
  end.

Fixpoint norm_tierb_if_fold_aux (ret_ty : btype) (s : clight_stmt) : clight_stmt * list ident :=
  match s with
  | KSSeq a b =>
      let '(a1, ea) := norm_tierb_if_fold_aux ret_ty a in
      let '(b1, eb) := norm_tierb_if_fold_aux ret_ty b in
      let direct :=
        match ea, eb with
        | nil, nil => norm_if_fold_seq_direct ret_ty a b
        | _, _ => None
        end in
      match direct with
      | Some res => res
      | None =>
          if ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1 then (KSSeq a1 b1, ea ++ eb)
          else if ids_disjoint_stmt ea b then (KSSeq a1 b, ea)
          else if ids_disjoint_stmt eb a then (KSSeq a b1, eb)
          else (KSSeq a b, nil)
      end
  | KSIf c t f =>
      let '(t1, et) := norm_tierb_if_fold_aux ret_ty t in
      let '(f1, ef) := norm_tierb_if_fold_aux ret_ty f in
      if ids_disjoint_expr et c && ids_disjoint_stmt et f1 &&
         ids_disjoint_expr ef c && ids_disjoint_stmt ef t1 then (KSIf c t1 f1, et ++ ef)
      else if ids_disjoint_expr et c && ids_disjoint_stmt et f then (KSIf c t1 f, et)
      else if ids_disjoint_expr ef c && ids_disjoint_stmt ef t then (KSIf c t f1, ef)
      else (KSIf c t f, nil)
  | KSLoop b inc =>
      let '(b1, eb) := norm_tierb_if_fold_aux ret_ty b in
      let '(inc1, einc) := norm_tierb_if_fold_aux ret_ty inc in
      if ids_disjoint_stmt eb inc1 && ids_disjoint_stmt einc b1 then (KSLoop b1 inc1, eb ++ einc)
      else if ids_disjoint_stmt eb inc then (KSLoop b1 inc, eb)
      else if ids_disjoint_stmt einc b then (KSLoop b inc1, einc)
      else (KSLoop b inc, nil)
  | KSLabel l s1 =>
      let '(s1', e1) := norm_tierb_if_fold_aux ret_ty s1 in (KSLabel l s1', e1)
  | KSSwitch e cs =>
      let '(cs1, ecs) := norm_cases_with (norm_tierb_if_fold_aux ret_ty) e cs in
      (KSSwitch e cs1, ecs)
  | other => (other, nil)
  end.

Definition norm_tierb_if_fold_clight (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  let step x := norm_reassoc_clight (fst (norm_tierb_if_fold_aux ret_ty x)) in
  step (step s).

(* ========================================================================= *)
(* 2. Pass P2: Clight constant-condition KSIf, neg-break flip, void* cast    *)
(* ========================================================================= *)

Definition retype_call_use_clight (tid : Z) (fn_ret : btype) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv (KETemp t2 ty2) =>
      if Z.eqb t2 tid && btype_eqb (clight_typeof lv) ty2 && is_voidptr_compat fn_ret ty2 then
        KSAssign lv (KETemp t2 fn_ret)
      else s
  | _ => s
  end.

Fixpoint norm_tierb_const_if_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv (KECast (KETemp tid (BTpointer BTvoid false)) ty) =>
      if btype_eqb ty (clight_typeof lv) &&
         match ty with BTpointer pt false => negb (btype_volatile pt) | _ => false end then
        KSAssign lv (KETemp tid (BTpointer BTvoid false))
      else s
  | KSSeq (KSCall (Some tid) fn args) rest =>
      let rest' := norm_tierb_const_if_clight rest in
      match ret_ty_of_fn_btype (clight_typeof fn) with
      | Some fn_ret =>
          KSSeq (KSCall (Some tid) fn args)
            (match rest' with
             | KSSeq h tl => KSSeq (retype_call_use_clight tid fn_ret h) tl
             | _ => retype_call_use_clight tid fn_ret rest'
             end)
      | None => KSSeq (KSCall (Some tid) fn args) rest'
      end
  | KSSeq a b => KSSeq (norm_tierb_const_if_clight a) (norm_tierb_const_if_clight b)
  | KSIf (KEConstInt k (BTint BI32 sg false)) t f =>
      if Z.eqb k 0 then norm_tierb_const_if_clight f
      else if z_in_int_btype k (BTint BI32 sg false) then norm_tierb_const_if_clight t
      else KSIf (KEConstInt k (BTint BI32 sg false))
                (norm_tierb_const_if_clight t) (norm_tierb_const_if_clight f)
  | KSIf (KEBinop BEq (KEConstInt a (BTint BI32 BSigned false))
                      (KEConstInt b (BTint BI32 BSigned false))
                      (BTint BI32 BSigned false)) t f =>
      if z_in_int_btype a (BTint BI32 BSigned false) && z_in_int_btype b (BTint BI32 BSigned false) then
        if Z.eqb a b then norm_tierb_const_if_clight t else norm_tierb_const_if_clight f
      else KSIf (KEBinop BEq (KEConstInt a (BTint BI32 BSigned false))
                             (KEConstInt b (BTint BI32 BSigned false))
                             (BTint BI32 BSigned false))
                (norm_tierb_const_if_clight t) (norm_tierb_const_if_clight f)
  | KSIf (KEBinop BNe (KEConstInt a (BTint BI32 BSigned false))
                      (KEConstInt b (BTint BI32 BSigned false))
                      (BTint BI32 BSigned false)) t f =>
      if z_in_int_btype a (BTint BI32 BSigned false) && z_in_int_btype b (BTint BI32 BSigned false) then
        if Z.eqb a b then norm_tierb_const_if_clight f else norm_tierb_const_if_clight t
      else KSIf (KEBinop BNe (KEConstInt a (BTint BI32 BSigned false))
                             (KEConstInt b (BTint BI32 BSigned false))
                             (BTint BI32 BSigned false))
                (norm_tierb_const_if_clight t) (norm_tierb_const_if_clight f)
  | KSIf c t f => KSIf c (norm_tierb_const_if_clight t) (norm_tierb_const_if_clight f)
  | KSLoop b inc => KSLoop (norm_tierb_const_if_clight b) (norm_tierb_const_if_clight inc)
  | KSSwitch c cs =>
      KSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierb_const_if_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierb_const_if_clight b)
  | other => other
  end.

(* ========================================================================= *)
(* 3. Pass P3: CIL boolean-temp CSIf + dead temp inline + ternary-return     *)
(* ========================================================================= *)

Fixpoint norm_bool_if_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSIf c (CSSetTemp t1 (CEConstInt v1 (BTint BI32 BSigned false)))
           (CSSetTemp t2 (CEConstInt v2 (BTint BI32 BSigned false))) =>
      if Z.eqb t1 t2 then
        if Z.eqb v1 0 && Z.eqb v2 1 then
          CSSetTemp t1 (CEUnop BNotbool c (BTint BI32 BSigned false))
        else if Z.eqb v1 1 && Z.eqb v2 0 then
          CSSetTemp t1 (CECast c (BTint BIBool BUnsigned false))
        else s
      else s
  | CSSeq a b => CSSeq (norm_bool_if_cil a) (norm_bool_if_cil b)
  | CSIf c t f => CSIf c (norm_bool_if_cil t) (norm_bool_if_cil f)
  | CSLoop b i => CSLoop (norm_bool_if_cil b) (norm_bool_if_cil i)
  | CSSwitch c cs =>
      CSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_bool_if_cil b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_bool_if_cil b)
  | other => other
  end.

Fixpoint subst_cil_set_to_return (t : Z) (ret_ty : btype) (s : cil_stmt) : option cil_stmt :=
  match s with
  | CSSetTemp t1 e1 =>
      if Z.eqb t1 t && btype_eqb (cil_typeof e1) ret_ty && negb (cil_expr_reads_id (pos_of_z t) e1) then
        Some (CSReturn (Some e1))
      else None
  | CSIf c st sf =>
      if negb (cil_expr_reads_id (pos_of_z t) c) then
        match subst_cil_set_to_return t ret_ty st, subst_cil_set_to_return t ret_ty sf with
        | Some st', Some sf' => Some (CSIf c st' sf')
        | _, _ => None
        end
      else None
  | CSSeq a b =>
      if negb (cil_stmt_reads_id (pos_of_z t) a) then
        match subst_cil_set_to_return t ret_ty b with
        | Some b' => Some (CSSeq a b')
        | None => None
        end
      else None
  | _ => None
  end.

Definition is_flat_bool10_if_cil (s : cil_stmt) : bool :=
  match s with
  | CSIf _ (CSSetTemp t1 (CEConstInt 1 (BTint BI32 BSigned false)))
           (CSSetTemp t2 (CEConstInt 0 (BTint BI32 BSigned false))) => Z.eqb t1 t2
  | _ => false
  end.

Definition try_inline_cil_seq (do_if_assign : bool) (ret_ty : btype)
  (an ab ac : ident -> bool) (a b : cil_stmt) : cil_stmt :=
  match a, b with
  | CSSetTemp t rhs, CSAssign lv (CETemp t' ty) =>
      if Z.eqb t t' && btype_eqb (cil_typeof rhs) ty &&
         negb (an (pos_of_z t)) && negb (cil_lval_reads_id (pos_of_z t) lv) then
        CSAssign lv rhs
      else CSSeq a b
  | CSSetTemp t rhs, CSSeq (CSAssign lv (CETemp t' ty)) rest =>
      let tid := pos_of_z t in
      if Z.eqb t t' && btype_eqb (cil_typeof rhs) ty &&
         negb (cil_stmt_live_in2 tid (an tid) (ab tid) (ac tid) rest) &&
         negb (cil_lval_reads_id tid lv) then
        CSSeq (CSAssign lv rhs) rest
      else CSSeq a b
  | CSSetTemp t rhs, CSIf (CETemp t' ty) s1 s2 =>
      let tid := pos_of_z t in
      if Z.eqb t t' && btype_eqb (cil_typeof rhs) ty &&
         negb (cil_stmt_live_in2 tid (an tid) (ab tid) (ac tid) s1 ||
               cil_stmt_live_in2 tid (an tid) (ab tid) (ac tid) s2) then
        CSIf rhs s1 s2
      else CSSeq a b
  | CSSetTemp t rhs, CSSeq (CSIf (CETemp t' ty) s1 s2) rest =>
      let tid := pos_of_z t in
      let lan := cil_stmt_live_in2 tid (an tid) (ab tid) (ac tid) rest in
      if Z.eqb t t' && btype_eqb (cil_typeof rhs) ty &&
         negb (cil_stmt_live_in2 tid lan (ab tid) (ac tid) s1 ||
               cil_stmt_live_in2 tid lan (ab tid) (ac tid) s2) then
        CSSeq (CSIf rhs s1 s2) rest
      else CSSeq a b
  | CSSetTemp t rhs, CSReturn (Some (CETemp t' ty)) =>
      if Z.eqb t t' && btype_eqb (cil_typeof rhs) ty then CSReturn (Some rhs)
      else CSSeq a b
  | CSIf _ _ _, CSReturn (Some (CETemp t ty)) =>
      let tid := pos_of_z t in
      if Z.gtb t 0 && btype_eqb ty ret_ty && negb (btype_volatile ret_ty) &&
         negb (ab tid || ac tid) then
        match subst_cil_set_to_return t ret_ty a with
        | Some merged => merged
        | None => CSSeq a b
        end
      else CSSeq a b
  | CSIf _ _ _, CSAssign lv (CETemp t ty) =>
      let tid := pos_of_z t in
      if (do_if_assign || is_flat_bool10_if_cil a) && Z.gtb t 0 && negb (an tid || ab tid || ac tid) &&
         negb (cil_lval_reads_id tid lv) then
        match subst_cil_set_to_assign t lv ty a with
        | Some merged => merged
        | None => CSSeq a b
        end
      else CSSeq a b
  | CSIf _ _ _, CSSeq (CSAssign lv (CETemp t ty)) rest =>
      let tid := pos_of_z t in
      if (do_if_assign || is_flat_bool10_if_cil a) && Z.gtb t 0 &&
         negb (cil_stmt_live_in2 tid (an tid) (ab tid) (ac tid) rest || ab tid || ac tid) &&
         negb (cil_lval_reads_id tid lv) then
        match subst_cil_set_to_assign t lv ty a with
        | Some merged => CSSeq merged rest
        | None => CSSeq a b
        end
      else CSSeq a b
  | _, _ => CSSeq a b
  end.

Fixpoint norm_inline_temp_cil_aux (do_if_assign : bool) (ret_ty : btype)
  (an ab ac : ident -> bool) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq a b =>
      let b' := norm_inline_temp_cil_aux do_if_assign ret_ty an ab ac b in
      let la := fun id => cil_stmt_live_in2 id (an id) (ab id) (ac id) b in
      let a' := norm_inline_temp_cil_aux do_if_assign ret_ty la ab ac a in
      try_inline_cil_seq do_if_assign ret_ty an ab ac a' b'
  | CSIf c t f =>
      CSIf c (norm_inline_temp_cil_aux do_if_assign ret_ty an ab ac t)
             (norm_inline_temp_cil_aux do_if_assign ret_ty an ab ac f)
  | CSLoop b inc =>
      let L := fun id => cil_loop_live_in2 id (an id) b inc in
      let inc_L := fun id => cil_stmt_live_in2 id (L id) (an id) (an id) inc in
      CSLoop (norm_inline_temp_cil_aux do_if_assign ret_ty inc_L an inc_L b)
             (norm_inline_temp_cil_aux do_if_assign ret_ty L an an inc)
  | CSSwitch c cs =>
      let la := fun id => cil_cases_reads_id id cs || an id || ac id in
      CSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_inline_temp_cil_aux do_if_assign ret_ty la an ac b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_inline_temp_cil_aux do_if_assign ret_ty an ab ac b)
  | other => other
  end.

Definition norm_tierb_cil_polish (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  let dead := fun _ : ident => false in
  norm_reassoc_cil
    (norm_inline_temp_cil_aux true ret_ty dead dead dead
      (norm_reassoc_cil
        (norm_bool_if_cil
          (norm_inline_temp_cil_aux false ret_ty dead dead dead
            (norm_reassoc_cil s))))).

(* ========================================================================= *)
(* 4. Soundness of Pass P1 (generalized Clight KSIf -> KSAssign / KSReturn)  *)
(* ========================================================================= *)

Lemma subst_set_to_assign_gen_sound : forall fe ge eenv t lv tlv s s' le1 le2 m tr le2' m' out,
  subst_set_to_assign_gen t lv tlv s = Some s' ->
  sc_expr_reads_id (pos_of_z t) lv = false ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id s' = true -> P id) ->
    ~ P (pos_of_z t) ->
    te_agree_on P le1 le2 ->
    ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt s') tr le2' m' out ->
    exists le1',
      ClightBigstep.exec_stmt fe ge eenv le1 m
        (to_clight_stmt (KSSeq s (KSAssign lv (KETemp t tlv)))) tr le1' m' out /\
      te_agree_on P le1' le2'.
Proof.
  intros fe ge eenv t lv tlv s;
    induction s as [| |t1 e1| | | |s1 IHs1 s2 IHs2|c s1 IHs1 s2 IHs2| | | | | | | |];
    intros s' le1 le2 m tr le2' m' out Hsub Hnrlv P Hread HnotP Hag Hexec;
    simpl in Hsub; try discriminate.
  - (* KSSet *)
    destruct (Z.eqb t1 t && btype_eqb (clight_typeof e1) tlv && negb (sc_expr_reads_id (pos_of_z t) e1)) eqn:Hg; [|discriminate].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[Ht1 He1] Hnr1].
    apply Z.eqb_eq in Ht1; apply btype_eqb_eq in He1; subst t1; inv Hsub; simpl in Hexec; inv Hexec.
    lazymatch goal with
    | Hlv : Clight.eval_lvalue _ _ ?le_a m (to_clight_expr lv) ?loc ?ofs ?bf,
      Hrv : Clight.eval_expr _ _ ?le_a m (to_clight_expr e1) ?v2,
      Hca : Cop.sem_cast ?v2 _ _ m = Some ?v,
      Haa : Clight.assign_loc _ _ m ?loc ?ofs ?bf ?v m' |- _ =>
      set (le1m := Maps.PTree.set (pos_of_z t) v2 le1);
      assert (Hev1 : Clight.eval_expr ge eenv le1 m (to_clight_expr e1) v2)
        by (eapply (proj1 (eval_expr_te_agree ge eenv m le_a le1)); [exact Hrv | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl; rewrite Hid, orb_true_r; reflexivity]);
      assert (Hagm : te_agree_on P le1m le_a)
        by (intros id Hid; unfold le1m; rewrite Maps.PTree.gso; [apply Hag, Hid | intro Heq; subst; contradiction]);
      assert (Hlv1 : Clight.eval_lvalue ge eenv le1m m (to_clight_expr lv) loc ofs bf)
        by (eapply (proj2 (eval_expr_te_agree ge eenv m le_a le1m)); [exact Hlv | reflexivity | intros id Hid; symmetry; apply Hagm, Hread; simpl; rewrite Hid; reflexivity]);
      exists le1m; split; [|exact Hagm];
      rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
      [ simpl; unfold le1m; eapply ClightBigstep.exec_Sset; exact Hev1
      | simpl; eapply ClightBigstep.exec_Sassign;
        [ exact Hlv1
        | eapply Clight.eval_Etempvar; unfold le1m; rewrite Maps.PTree.gss; reflexivity
        | rewrite to_clight_expr_typeof in Hca; exact Hca
        | exact Haa ] ] end.
  - (* KSSeq *)
    destruct (negb (sc_stmt_reads_id (pos_of_z t) s1)) eqn:H1; [|discriminate].
    destruct (subst_set_to_assign_gen t lv tlv s2) as [s2'|] eqn:Hs2; [|discriminate].
    inv Hsub; simpl in Hexec; inv Hexec.
    + lazymatch goal with
      | Ha : ClightBigstep.exec_stmt _ _ _ le2 m (to_clight_stmt s1) ?t1 ?le2m ?m1 Out_normal,
        Hb : ClightBigstep.exec_stmt _ _ _ ?le2m ?m1 (to_clight_stmt s2') ?t2 le2' m' out |- _ =>
        destruct (exec_stmt_te_agree fe ge eenv s1 le2 le1 m t1 le2m m1 Out_normal Ha P
                    (fun id Hid => Hread id ltac:(simpl; rewrite Hid; reflexivity))
                    (te_agree_on_sym _ _ _ Hag)) as [le1m [Hx1 Hag1]];
        destruct (IHs2 s2' le1m le2m m1 t2 le2' m' out eq_refl Hnrlv P
                    (fun id Hid => Hread id ltac:(simpl; rewrite Hid, orb_true_r; reflexivity)) HnotP
                    (te_agree_on_sym _ _ _ Hag1) Hb) as [le1' [Hx2 Hag2]];
        simpl in Hx2; inv Hx2;
        [ lazymatch goal with
          | Hx2a : ClightBigstep.exec_stmt _ _ _ le1m m1 (to_clight_stmt s2) ?ta ?le1b ?m2 Out_normal,
            Hx2b : ClightBigstep.exec_stmt _ _ _ ?le1b ?m2 _ ?tb le1' m' out |- _ =>
            exists le1'; split; [|exact Hag2]; rewrite <- Eapp_assoc;
            eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sseq_1; [exact Hx1 | exact Hx2a] | exact Hx2b] end
        | lazymatch goal with
          | Hx2a : ClightBigstep.exec_stmt _ _ _ le1m m1 (to_clight_stmt s2) t2 le1' m' out, Hno : out <> Out_normal |- _ =>
            exists le1'; split; [|exact Hag2]; eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sseq_1; [exact Hx1 | exact Hx2a] | exact Hno] end ] end.
    + lazymatch goal with
      | Ha : ClightBigstep.exec_stmt _ _ _ le2 m (to_clight_stmt s1) tr le2' m' out, Hno : out <> Out_normal |- _ =>
        destruct (exec_stmt_te_agree fe ge eenv s1 le2 le1 m tr le2' m' out Ha P
                    (fun id Hid => Hread id ltac:(simpl; rewrite Hid; reflexivity))
                    (te_agree_on_sym _ _ _ Hag)) as [le1' [Hx1 Hag1]];
        exists le1'; split; [eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sseq_2; [exact Hx1 | exact Hno] | exact Hno] | apply te_agree_on_sym; exact Hag1] end.
  - (* KSIf *)
    destruct (negb (sc_expr_reads_id (pos_of_z t) c)) eqn:Hc; [|discriminate].
    destruct (subst_set_to_assign_gen t lv tlv s1) as [s1'|] eqn:Hs1; [|discriminate].
    destruct (subst_set_to_assign_gen t lv tlv s2) as [s2'|] eqn:Hs2; [|discriminate].
    inv Hsub; simpl in Hexec; inv Hexec.
    lazymatch goal with
    | Hev : Clight.eval_expr _ _ le2 m (to_clight_expr c) ?v1,
      Hbv : Cop.bool_val ?v1 _ m = Some ?b,
      Hbr : ClightBigstep.exec_stmt _ _ _ le2 m _ tr le2' m' out |- _ =>
      assert (Hevc : Clight.eval_expr ge eenv le1 m (to_clight_expr c) v1)
        by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hev | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl; rewrite Hid; reflexivity]);
      destruct b;
      [ destruct (IHs1 s1' le1 le2 m tr le2' m' out eq_refl Hnrlv P
                    (fun id Hid => Hread id ltac:(simpl; rewrite Hid, orb_true_r; reflexivity)) HnotP Hag Hbr)
          as [le1' [Hx Hag']];
        simpl in Hx; inv Hx;
        [ exists le1'; split; [eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hevc | exact Hbv | eassumption] | eassumption] | exact Hag']
        | exists le1'; split; [eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hevc | exact Hbv | eassumption] | assumption] | exact Hag'] ]
      | destruct (IHs2 s2' le1 le2 m tr le2' m' out eq_refl Hnrlv P
                    (fun id Hid => Hread id ltac:(simpl; rewrite Hid, !orb_true_r; reflexivity)) HnotP Hag Hbr)
          as [le1' [Hx Hag']];
        simpl in Hx; inv Hx;
        [ exists le1'; split; [eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hevc | exact Hbv | eassumption] | eassumption] | exact Hag']
        | exists le1'; split; [eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hevc | exact Hbv | eassumption] | assumption] | exact Hag'] ] ] end.
Qed.

Lemma subst_set_to_return_sound : forall fe ge eenv t ret_ty s s' le1 le2 m tr le2' m' out,
  subst_set_to_return t ret_ty s = Some s' ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id s' = true -> P id) ->
    ~ P (pos_of_z t) ->
    te_agree_on P le1 le2 ->
    ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt s') tr le2' m' out ->
    exists le1',
      ClightBigstep.exec_stmt fe ge eenv le1 m
        (to_clight_stmt (KSSeq s (KSReturn (Some (KETemp t ret_ty))))) tr le1' m' out /\
      te_agree_on P le1' le2'.
Proof.
  intros fe ge eenv t ret_ty s;
    induction s as [| |t1 e1| | | |s1 IHs1 s2 IHs2|c s1 IHs1 s2 IHs2| | | | | | | |];
    intros s' le1 le2 m tr le2' m' out Hsub P Hread HnotP Hag Hexec;
    simpl in Hsub; try discriminate.
  - (* KSSet *)
    destruct (Z.eqb t1 t && negb (sc_expr_reads_id (pos_of_z t) e1)) eqn:Hg; [|discriminate].
    apply andb_true_iff in Hg as [Ht1 Hnr1]; apply Z.eqb_eq in Ht1; subst t1.
    destruct (btype_eqb (clight_typeof e1) ret_ty) eqn:He1.
    + apply btype_eqb_eq in He1; inv Hsub; simpl in Hexec; inv Hexec.
      lazymatch goal with Hrv : Clight.eval_expr _ _ ?le_a ?m_a (to_clight_expr e1) ?v2 |- _ =>
        set (le1m := Maps.PTree.set (pos_of_z t) v2 le1);
        assert (Hev1 : Clight.eval_expr ge eenv le1 m_a (to_clight_expr e1) v2)
          by (eapply (proj1 (eval_expr_te_agree ge eenv m_a le_a le1)); [exact Hrv | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl; exact Hid]);
        assert (Hagm : te_agree_on P le1m le_a)
          by (intros id Hid; unfold le1m; rewrite Maps.PTree.gso; [apply Hag, Hid | intro Heq; subst; contradiction]);
        exists le1m; split; [|exact Hagm];
        rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
        [ simpl; unfold le1m; eapply ClightBigstep.exec_Sset; exact Hev1
        | simpl; rewrite to_clight_expr_typeof;
          change (to_ctype (clight_typeof e1)) with (Clight.typeof (Clight.Etempvar (pos_of_z t) (to_ctype (clight_typeof e1))));
          eapply ClightBigstep.exec_Sreturn_some; eapply Clight.eval_Etempvar; unfold le1m; rewrite Maps.PTree.gss; reflexivity ] end.
    + destruct (btype_eqb ret_ty (BTint BI32 BSigned false)) eqn:Hrty; [|discriminate]; apply btype_eqb_eq in Hrty; subst ret_ty.
      destruct e1 as [v tb| | | | | | | | | |e tb| | |]; try discriminate; destruct tb as [|[] [] []| | | | | | |]; try discriminate.
      * destruct (Z.eqb v 0 || Z.eqb v 1) eqn:Hv01; [|discriminate]; inv Hsub; simpl in Hexec; inv Hexec.
        lazymatch goal with Hrv : Clight.eval_expr _ _ ?le_a ?m_a (Clight.Econst_int _ _) ?v2 |- _ =>
          inv Hrv; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
          set (le1m := Maps.PTree.set (pos_of_z t) (Values.Vint (Integers.Int.repr v)) le1);
          assert (Hagm : te_agree_on P le1m le_a)
            by (intros id Hid; unfold le1m; rewrite Maps.PTree.gso; [apply Hag, Hid | intro Heq; subst; contradiction]);
          exists le1m; split; [|exact Hagm];
          rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
          [ simpl; unfold le1m; eapply ClightBigstep.exec_Sset; constructor
          | simpl; change (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) with (Clight.typeof (Clight.Etempvar (pos_of_z t) (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr)));
            eapply ClightBigstep.exec_Sreturn_some; eapply Clight.eval_Etempvar; unfold le1m; rewrite Maps.PTree.gss; reflexivity ] end.
      * inv Hsub; simpl in Hexec; inv Hexec.
        lazymatch goal with Hev : Clight.eval_expr _ _ le2 m (to_clight_expr e) ?v1, Hbv : Cop.bool_val ?v1 _ m = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ le2 m _ tr le2' m' out |- _ =>
          assert (Hev1 : Clight.eval_expr ge eenv le1 m (to_clight_expr e) v1)
            by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hev | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl; rewrite Hid; reflexivity]);
          assert (Hcast : Cop.sem_cast v1 (Clight.typeof (to_clight_expr e)) (Ctypes.Tint Ctypes.IBool Ctypes.Unsigned Ctypes.noattr) m = Some (Values.Vint (if b then Integers.Int.one else Integers.Int.zero)))
            by (apply sem_cast_to_bool_of_bool_val; exact Hbv);
          destruct b; inv Hbr; lazymatch goal with Hrv : Clight.eval_expr _ _ ?le_a ?m_a (Clight.Econst_int ?n _) _ |- _ =>
            inv Hrv; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
            set (le1m := Maps.PTree.set (pos_of_z t) (Values.Vint n) le1);
            assert (Hagm : te_agree_on P le1m le_a)
              by (intros id Hid; unfold le1m; rewrite Maps.PTree.gso; [apply Hag, Hid | intro Heq; subst; contradiction]);
            exists le1m; split; [|exact Hagm];
            rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
            [ simpl; unfold le1m; eapply ClightBigstep.exec_Sset; eapply Clight.eval_Ecast; [exact Hev1 | exact Hcast]
            | simpl; change (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) with (Clight.typeof (Clight.Etempvar (pos_of_z t) (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr)));
              eapply ClightBigstep.exec_Sreturn_some; eapply Clight.eval_Etempvar; unfold le1m; rewrite Maps.PTree.gss; reflexivity ] end end.
  - (* KSSeq *)
    destruct (negb (sc_stmt_reads_id (pos_of_z t) s1)) eqn:H1; [|discriminate].
    destruct (subst_set_to_return t ret_ty s2) as [s2'|] eqn:Hs2; [|discriminate].
    inv Hsub; simpl in Hexec; inv Hexec.
    + lazymatch goal with
      | Ha : ClightBigstep.exec_stmt _ _ _ le2 m (to_clight_stmt s1) ?t1 ?le2m ?m1 Out_normal,
        Hb : ClightBigstep.exec_stmt _ _ _ ?le2m ?m1 (to_clight_stmt s2') ?t2 le2' m' out |- _ =>
        destruct (exec_stmt_te_agree fe ge eenv s1 le2 le1 m t1 le2m m1 Out_normal Ha P
                    (fun id Hid => Hread id ltac:(simpl; rewrite Hid; reflexivity))
                    (te_agree_on_sym _ _ _ Hag)) as [le1m [Hx1 Hag1]];
        destruct (IHs2 s2' le1m le2m m1 t2 le2' m' out eq_refl P
                    (fun id Hid => Hread id ltac:(simpl; rewrite Hid, orb_true_r; reflexivity)) HnotP
                    (te_agree_on_sym _ _ _ Hag1) Hb) as [le1' [Hx2 Hag2]];
        simpl in Hx2; inv Hx2;
        [ lazymatch goal with
          | Hx2a : ClightBigstep.exec_stmt _ _ _ le1m m1 (to_clight_stmt s2) ?ta ?le1b ?m2 Out_normal,
            Hx2b : ClightBigstep.exec_stmt _ _ _ ?le1b ?m2 _ ?tb le1' m' out |- _ =>
            exists le1'; split; [|exact Hag2]; rewrite <- Eapp_assoc;
            eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sseq_1; [exact Hx1 | exact Hx2a] | exact Hx2b] end
        | lazymatch goal with
          | Hx2a : ClightBigstep.exec_stmt _ _ _ le1m m1 (to_clight_stmt s2) t2 le1' m' out, Hno : out <> Out_normal |- _ =>
            exists le1'; split; [|exact Hag2]; eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sseq_1; [exact Hx1 | exact Hx2a] | exact Hno] end ] end.
    + lazymatch goal with
      | Ha : ClightBigstep.exec_stmt _ _ _ le2 m (to_clight_stmt s1) tr le2' m' out, Hno : out <> Out_normal |- _ =>
        destruct (exec_stmt_te_agree fe ge eenv s1 le2 le1 m tr le2' m' out Ha P
                    (fun id Hid => Hread id ltac:(simpl; rewrite Hid; reflexivity))
                    (te_agree_on_sym _ _ _ Hag)) as [le1' [Hx1 Hag1]];
        exists le1'; split; [eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sseq_2; [exact Hx1 | exact Hno] | exact Hno] | apply te_agree_on_sym; exact Hag1] end.
  - (* KSIf *)
    destruct (negb (sc_expr_reads_id (pos_of_z t) c)) eqn:Hc; [|discriminate].
    destruct (subst_set_to_return t ret_ty s1) as [s1'|] eqn:Hs1; [|discriminate].
    destruct (subst_set_to_return t ret_ty s2) as [s2'|] eqn:Hs2; [|discriminate].
    inv Hsub; simpl in Hexec; inv Hexec.
    lazymatch goal with
    | Hev : Clight.eval_expr _ _ le2 m (to_clight_expr c) ?v1,
      Hbv : Cop.bool_val ?v1 _ m = Some ?b,
      Hbr : ClightBigstep.exec_stmt _ _ _ le2 m _ tr le2' m' out |- _ =>
      assert (Hevc : Clight.eval_expr ge eenv le1 m (to_clight_expr c) v1)
        by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hev | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl; rewrite Hid; reflexivity]);
      destruct b;
      [ destruct (IHs1 s1' le1 le2 m tr le2' m' out eq_refl P
                    (fun id Hid => Hread id ltac:(simpl; rewrite Hid, orb_true_r; reflexivity)) HnotP Hag Hbr)
          as [le1' [Hx Hag']];
        simpl in Hx; inv Hx;
        [ exists le1'; split; [eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hevc | exact Hbv | eassumption] | eassumption] | exact Hag']
        | exists le1'; split; [eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hevc | exact Hbv | eassumption] | assumption] | exact Hag'] ]
      | destruct (IHs2 s2' le1 le2 m tr le2' m' out eq_refl P
                    (fun id Hid => Hread id ltac:(simpl; rewrite Hid, !orb_true_r; reflexivity)) HnotP Hag Hbr)
          as [le1' [Hx Hag']];
        simpl in Hx; inv Hx;
        [ exists le1'; split; [eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hevc | exact Hbv | eassumption] | eassumption] | exact Hag']
        | exists le1'; split; [eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hevc | exact Hbv | eassumption] | assumption] | exact Hag'] ] ] end.
Qed.

Lemma rewrite_tierb_if_pair_no_read : forall ret_ty s1 s2 tid merged,
  rewrite_tierb_if_pair ret_ty s1 s2 = Some (tid, merged) ->
  sc_stmt_reads_id tid merged = false.
Proof.
  intros ret_ty s1 s2 tid merged H; unfold rewrite_tierb_if_pair in H.
  destruct s1; try discriminate; destruct s2; try discriminate.
  - destruct rhs; try discriminate.
    destruct (Z.gtb tid0 0 && negb (btype_volatile (clight_typeof lhs)) && negb (btype_volatile ty) && negb (sc_expr_reads_id (pos_of_z tid0) lhs)); [|discriminate].
    destruct (subst_set_to_assign_gen tid0 lhs ty (KSIf cond s1_1 s1_2)); [|discriminate].
    destruct (negb (sc_stmt_reads_id (pos_of_z tid0) c)) eqn:E; [|discriminate]; inv H; apply negb_true_iff; exact E.
  - destruct e as [re|]; [|discriminate]; destruct re; try discriminate.
    destruct (Z.gtb tid0 0 && btype_eqb ty ret_ty && negb (btype_volatile ret_ty)); [|discriminate].
    destruct (subst_set_to_return tid0 ret_ty (KSIf cond s1_1 s1_2)); [|discriminate].
    destruct (negb (sc_stmt_reads_id (pos_of_z tid0) c)) eqn:E; [|discriminate]; inv H; apply negb_true_iff; exact E.
Qed.

Lemma rewrite_tierb_if_pair_sound : forall fe ge eenv ret_ty s1 s2 tid merged le1 le2 m tr le2' m' out,
  rewrite_tierb_if_pair ret_ty s1 s2 = Some (tid, merged) ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id merged = true -> P id) ->
    ~ P tid ->
    te_agree_on P le1 le2 ->
    ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt merged) tr le2' m' out ->
    exists le1',
      ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\
      te_agree_on P le1' le2'.
Proof.
  intros fe ge eenv ret_ty s1 s2 tid merged le1 le2 m tr le2' m' out Hrw P Hread HnotP Hag Hexec.
  unfold rewrite_tierb_if_pair in Hrw.
  destruct s1; try discriminate; destruct s2; try discriminate.
  - destruct rhs; try discriminate.
    destruct (Z.gtb tid0 0 && negb (btype_volatile (clight_typeof lhs)) && negb (btype_volatile ty) && negb (sc_expr_reads_id (pos_of_z tid0) lhs)) eqn:Hg; [|discriminate].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[[_ _] _] Hnr]; apply negb_true_iff in Hnr.
    destruct (subst_set_to_assign_gen tid0 lhs ty (KSIf cond s1_1 s1_2)) as [m0|] eqn:Hsub; [|discriminate].
    destruct (negb (sc_stmt_reads_id (pos_of_z tid0) m0)); [|discriminate]; inv Hrw.
    eapply subst_set_to_assign_gen_sound; [exact Hsub | exact Hnr | exact Hread | exact HnotP | exact Hag | exact Hexec].
  - destruct e as [re|]; [|discriminate]; destruct re; try discriminate.
    destruct (Z.gtb tid0 0 && btype_eqb ty ret_ty && negb (btype_volatile ret_ty)) eqn:Hg; [|discriminate].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[_ Hty] _]; apply btype_eqb_eq in Hty; subst ty.
    destruct (subst_set_to_return tid0 ret_ty (KSIf cond s1_1 s1_2)) as [m0|] eqn:Hsub; [|discriminate].
    destruct (negb (sc_stmt_reads_id (pos_of_z tid0) m0)); [|discriminate]; inv Hrw.
    eapply subst_set_to_return_sound; [exact Hsub | exact Hread | exact HnotP | exact Hag | exact Hexec].
Qed.

Lemma norm_if_fold_seq_direct_no_read : forall ret_ty a b s' ex,
  norm_if_fold_seq_direct ret_ty a b = Some (s', ex) ->
  forall id, In id ex -> sc_stmt_reads_id id s' = false.
Proof.
  intros ret_ty a b s' ex H id Hin; unfold norm_if_fold_seq_direct in H.
  destruct (is_ksseq b) as [[b1 b2]|].
  - destruct (rewrite_tierb_if_pair ret_ty a b1) as [[tid m]|] eqn:Hr; [|discriminate].
    destruct (negb (sc_stmt_reads_id tid b2)) eqn:Hb2; [|discriminate]; inv H.
    destruct Hin as [<-|[]]; simpl; rewrite (rewrite_tierb_if_pair_no_read _ _ _ _ _ Hr), (proj1 (negb_true_iff _) Hb2); reflexivity.
  - destruct (rewrite_tierb_if_pair ret_ty a b) as [[tid m]|] eqn:Hr; [|discriminate]; inv H.
    destruct Hin as [<-|[]]; exact (rewrite_tierb_if_pair_no_read _ _ _ _ _ Hr).
Qed.

Lemma norm_tierb_if_fold_aux_no_read : forall ret_ty s s' ex,
  norm_tierb_if_fold_aux ret_ty s = (s', ex) ->
  forall id, In id ex -> sc_stmt_reads_id id s' = false.
Proof.
  intros ret_ty s; induction s using clight_stmt_ind_full; intros s' ex Haux id Hin; simpl in Haux;
    try (inv Haux; inversion Hin).
  - destruct (norm_tierb_if_fold_aux ret_ty s1) as [a1 ea] eqn:Ha; destruct (norm_tierb_if_fold_aux ret_ty s2) as [b1 eb] eqn:Hb.
    assert (Hnd : (if ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1 then (KSSeq a1 b1, ea ++ eb)
                   else if ids_disjoint_stmt ea s2 then (KSSeq a1 s2, ea)
                   else if ids_disjoint_stmt eb s1 then (KSSeq s1 b1, eb) else (KSSeq s1 s2, nil)) = (s', ex) ->
                   sc_stmt_reads_id id s' = false).
    { intro Hn; destruct (ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1) eqn:E1.
      - inv Hn; apply andb_true_iff in E1 as [E1a E1b]; simpl; apply in_app_iff in Hin as [Hin|Hin];
        [rewrite (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ E1a Hin) | rewrite (ids_disjoint_stmt_in _ _ _ E1b Hin), (IHs2 _ _ eq_refl _ Hin)]; reflexivity.
      - destruct (ids_disjoint_stmt ea s2) eqn:E2; [inv Hn; simpl; rewrite (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ E2 Hin); reflexivity|].
        destruct (ids_disjoint_stmt eb s1) eqn:E3; inv Hn; [simpl; rewrite (ids_disjoint_stmt_in _ _ _ E3 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity | inversion Hin]. }
    destruct ea, eb; try (apply Hnd; exact Haux).
    destruct (norm_if_fold_seq_direct ret_ty s1 s2) as [[sd exd]|] eqn:Hd; [inv Haux; eapply norm_if_fold_seq_direct_no_read; eassumption | apply Hnd; exact Haux].
  - destruct (norm_tierb_if_fold_aux ret_ty s1) as [t1 et] eqn:Ht; destruct (norm_tierb_if_fold_aux ret_ty s2) as [f1 ef] eqn:Hf.
    destruct (ids_disjoint_expr et c && ids_disjoint_stmt et f1 && ids_disjoint_expr ef c && ids_disjoint_stmt ef t1) eqn:E1.
    + inv Haux; repeat rewrite andb_true_iff in E1; destruct E1 as [[[H1 H2] H3] H4]; simpl; apply in_app_iff in Hin as [Hin|Hin];
      [rewrite (ids_disjoint_expr_in _ _ _ H1 Hin), (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ H2 Hin)
      | rewrite (ids_disjoint_expr_in _ _ _ H3 Hin), (ids_disjoint_stmt_in _ _ _ H4 Hin), (IHs2 _ _ eq_refl _ Hin)]; reflexivity.
    + destruct (ids_disjoint_expr et c && ids_disjoint_stmt et s2) eqn:E2; [inv Haux; apply andb_true_iff in E2 as [H1 H2]; simpl; rewrite (ids_disjoint_expr_in _ _ _ H1 Hin), (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ H2 Hin); reflexivity|].
      destruct (ids_disjoint_expr ef c && ids_disjoint_stmt ef s1) eqn:E3; inv Haux; [apply andb_true_iff in E3 as [H1 H2]; simpl; rewrite (ids_disjoint_expr_in _ _ _ H1 Hin), (ids_disjoint_stmt_in _ _ _ H2 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity | inversion Hin].
  - destruct (norm_tierb_if_fold_aux ret_ty s1) as [b1 eb] eqn:Hb; destruct (norm_tierb_if_fold_aux ret_ty s2) as [i1 ei] eqn:Hi.
    destruct (ids_disjoint_stmt eb i1 && ids_disjoint_stmt ei b1) eqn:E1.
    + inv Haux; apply andb_true_iff in E1 as [H1 H2]; simpl; apply in_app_iff in Hin as [Hin|Hin];
      [rewrite (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ H1 Hin) | rewrite (ids_disjoint_stmt_in _ _ _ H2 Hin), (IHs2 _ _ eq_refl _ Hin)]; reflexivity.
    + destruct (ids_disjoint_stmt eb s2) eqn:E2; [inv Haux; simpl; rewrite (IHs1 _ _ eq_refl _ Hin), (ids_disjoint_stmt_in _ _ _ E2 Hin); reflexivity|].
      destruct (ids_disjoint_stmt ei s1) eqn:E3; inv Haux; [simpl; rewrite (ids_disjoint_stmt_in _ _ _ E3 Hin), (IHs2 _ _ eq_refl _ Hin); reflexivity | inversion Hin].
  - destruct (norm_cases_with (norm_tierb_if_fold_aux ret_ty) c cases) as [cs1 ecs] eqn:Hnc; inv Haux.
    assert (Hf : forall k b b' eb, In (k, b) cases -> norm_tierb_if_fold_aux ret_ty b = (b', eb) -> forall id0, In id0 eb -> sc_stmt_reads_id id0 b' = false).
    { clear - H; induction cases as [|[k0 b0] tl IHc]; intros k b b' eb Hin0; [inversion Hin0|]; destruct H as [Hb0 Htl];
      destruct Hin0 as [Heq|Hin0]; [inv Heq; exact (Hb0 b' eb) | exact (IHc Htl k b b' eb Hin0)]. }
    destruct (norm_cases_with_no_read _ _ _ _ _ Hf Hnc id Hin) as [He Hcs]; rewrite sc_stmt_reads_id_switch, He, Hcs; reflexivity.
  - destruct (norm_tierb_if_fold_aux ret_ty s) as [s1' e1] eqn:Hs; inv Haux; simpl; apply (IHs _ _ eq_refl _ Hin).
Qed.

Lemma norm_if_fold_seq_direct_sound : forall fe ge eenv ret_ty a b s' ex,
  norm_if_fold_seq_direct ret_ty a b = Some (s', ex) ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id s' = true -> P id) ->
    (forall id, In id ex -> ~ P id) ->
    forall le1 le2 m tr le2' m' out,
      te_agree_on P le1 le2 ->
      ClightBigstep.exec_stmt fe ge eenv le2 m (to_clight_stmt s') tr le2' m' out ->
      exists le1',
        ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq a b)) tr le1' m' out /\
        te_agree_on P le1' le2'.
Proof.
  intros fe ge eenv ret_ty a b s' ex Hd P Hread HnotP le1 le2 m tr le2' m' out Hag Hexec.
  unfold norm_if_fold_seq_direct in Hd; destruct (is_ksseq b) as [[b1 b2]|] eqn:Hseq;
    [destruct b; try discriminate; inv Hseq | ].
  - destruct (rewrite_tierb_if_pair ret_ty a b1) as [[tid merged]|] eqn:Hrw; [|discriminate].
    destruct (negb (sc_stmt_reads_id tid b2)); [|discriminate]; inv Hd; simpl in Hexec; inv Hexec.
    + lazymatch goal with
      | Ha : ClightBigstep.exec_stmt _ _ _ le2 m (to_clight_stmt merged) ?t1 ?le2m ?m1 Out_normal,
        Hb : ClightBigstep.exec_stmt _ _ _ ?le2m ?m1 (to_clight_stmt b2) ?t2 le2' m' out |- _ =>
        destruct (rewrite_tierb_if_pair_sound fe ge eenv ret_ty a b1 tid merged le1 le2 m t1 le2m m1 Out_normal Hrw P
                    (fun id Hid => Hread id ltac:(simpl; rewrite Hid; reflexivity)) (HnotP tid (or_introl eq_refl)) Hag Ha) as [le1m [Hx1 Hag1]];
        destruct (exec_stmt_te_agree fe ge eenv b2 le2m le1m m1 t2 le2' m' out Hb P
                    (fun id Hid => Hread id ltac:(simpl; rewrite Hid, orb_true_r; reflexivity)) (te_agree_on_sym _ _ _ Hag1)) as [le1' [Hx2 Hag2]];
        simpl in Hx1; inv Hx1; [|lazymatch goal with Hno : Out_normal <> Out_normal |- _ => exfalso; apply Hno; reflexivity end];
        exists le1'; split; [rewrite Eapp_assoc; eapply ClightBigstep.exec_Sseq_1; [eassumption | eapply ClightBigstep.exec_Sseq_1; [eassumption | exact Hx2]] | apply te_agree_on_sym; exact Hag2] end.
    + lazymatch goal with
      | Ha : ClightBigstep.exec_stmt _ _ _ le2 m (to_clight_stmt merged) tr le2' m' out, Hno : out <> Out_normal |- _ =>
        destruct (rewrite_tierb_if_pair_sound fe ge eenv ret_ty a b1 tid merged le1 le2 m tr le2' m' out Hrw P
                    (fun id Hid => Hread id ltac:(simpl; rewrite Hid; reflexivity)) (HnotP tid (or_introl eq_refl)) Hag Ha) as [le1' [Hx1 Hag1]];
        simpl in Hx1; inv Hx1;
        [ exists le1'; split; [eapply ClightBigstep.exec_Sseq_1; [eassumption | apply ClightBigstep.exec_Sseq_2; [eassumption | exact Hno]] | exact Hag1]
        | exists le1'; split; [apply ClightBigstep.exec_Sseq_2; [eassumption | exact Hno] | exact Hag1] ] end.
  - destruct (rewrite_tierb_if_pair ret_ty a b) as [[tid merged]|] eqn:Hrw; [|discriminate]; inv Hd.
    eapply rewrite_tierb_if_pair_sound; [exact Hrw | exact Hread | exact (HnotP tid (or_introl eq_refl)) | exact Hag | exact Hexec].
Qed.

Lemma norm_tierb_if_fold_aux_sound : forall fe ge eenv ret_ty s s' ex,
  norm_tierb_if_fold_aux ret_ty s = (s', ex) ->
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
  intros fe ge eenv ret_ty s; induction s using clight_stmt_ind_full;
    intros s' ex Haux P Hread HnotP le1 le2 m tr le2' m' out Hag Hexec; simpl in Haux;
    try (inv Haux; destruct (exec_stmt_te_agree fe ge eenv _ le2 le1 m tr le2' m' out Hexec P Hread (te_agree_on_sym _ _ _ Hag)) as [lo [Ho Hago]]; exists lo; split; [exact Ho | apply te_agree_on_sym; exact Hago]).
  - (* KSSeq *)
    destruct (norm_tierb_if_fold_aux ret_ty s1) as [a1 ea] eqn:Ha; destruct (norm_tierb_if_fold_aux ret_ty s2) as [b1 eb] eqn:Hb.
    assert (Hseq_pair : forall a' b',
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 -> ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt a') t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s1) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 -> ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt b') t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s2) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      s' = KSSeq a' b' ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2').
    { intros a' b' Hsa Hsb ->; simpl in Hexec; inv Hexec;
      [ lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt a') _ _ _ Out_normal, H2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt b') _ _ _ _ |- _ =>
          destruct (Hsa _ _ _ _ _ _ _ Hag H1) as [l1m [H1m Hagm]]; destruct (Hsb _ _ _ _ _ _ _ Hagm H2) as [l1' [H2' Hag']]; exists l1'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag'] end
      | lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt a') _ _ _ _ |- _ =>
          destruct (Hsa _ _ _ _ _ _ _ Hag H1) as [l1' [H1' Hag']]; exists l1'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Hag'] end ]. }
    assert (Hfb : (if ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1 then (KSSeq a1 b1, ea ++ eb)
                   else if ids_disjoint_stmt ea s2 then (KSSeq a1 s2, ea)
                   else if ids_disjoint_stmt eb s1 then (KSSeq s1 b1, eb) else (KSSeq s1 s2, nil)) = (s', ex) ->
                  exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2').
    { intro Hn; destruct (ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1) eqn:E1;
      [ inv Hn; eapply Hseq_pair; [intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | intros id Hin; apply HnotP, in_app_iff; left; exact Hin | eassumption | eassumption]
          | intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | eassumption | eassumption] | reflexivity]
      | destruct (ids_disjoint_stmt ea s2) eqn:E2;
        [ inv Hn; eapply Hseq_pair; [intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | exact HnotP | eassumption | eassumption]
            | intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0; destruct (exec_stmt_te_agree fe ge eenv s2 l2 l1 m0 t0 l2' m0' o0 Hx0 P (fun id Hid => Hread id ltac:(simpl; rewrite Hid, orb_true_r; reflexivity)) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]]; exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2] | reflexivity]
        | destruct (ids_disjoint_stmt eb s1) eqn:E3; inv Hn;
          [ eapply Hseq_pair; [intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0; destruct (exec_stmt_te_agree fe ge eenv s1 l2 l1 m0 t0 l2' m0' o0 Hx0 P (fun id Hid => Hread id ltac:(simpl; rewrite Hid; reflexivity)) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]]; exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2]
              | intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption] | reflexivity]
          | destruct (exec_stmt_te_agree fe ge eenv (KSSeq s1 s2) le2 le1 m tr le2' m' out Hexec P Hread (te_agree_on_sym _ _ _ Hag)) as [lo [Ho Hago]]; exists lo; split; [exact Ho | apply te_agree_on_sym; exact Hago] ] ] ]. }
    destruct ea, eb; try (apply Hfb; exact Haux).
    destruct (norm_if_fold_seq_direct ret_ty s1 s2) as [[sd exd]|] eqn:Hd; [inv Haux; eapply norm_if_fold_seq_direct_sound; eassumption | apply Hfb; exact Haux].
  - (* KSIf *)
    destruct (norm_tierb_if_fold_aux ret_ty s1) as [t1 et] eqn:Ht; destruct (norm_tierb_if_fold_aux ret_ty s2) as [f1 ef] eqn:Hf.
    assert (Hif_pair : forall t' f',
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 -> ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt t') t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s1) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 -> ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt f') t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s2) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      s' = KSIf c t' f' ->
      exists le1', ClightBigstep.exec_stmt fe ge eenv le1 m (to_clight_stmt (KSIf c s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2').
    { intros t' f' Hst Hsf ->; simpl in Hexec; inv Hexec;
      lazymatch goal with Hev : Clight.eval_expr _ _ _ _ _ ?v1, Hbv : Cop.bool_val ?v1 _ _ = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
        assert (Hevc : Clight.eval_expr ge eenv le1 m (to_clight_expr c) v1)
          by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hev | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl; rewrite Hid; reflexivity]);
        destruct b;
        [ destruct (Hst _ _ _ _ _ _ _ Hag Hbr) as [l1' [H1' Hag']]; exists l1'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption | exact Hag']
        | destruct (Hsf _ _ _ _ _ _ _ Hag Hbr) as [l1' [H1' Hag']]; exists l1'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption | exact Hag'] ] end. }
    destruct (ids_disjoint_expr et c && ids_disjoint_stmt et f1 && ids_disjoint_expr ef c && ids_disjoint_stmt ef t1) eqn:E1;
    [ inv Haux; eapply Hif_pair;
      [ intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | intros id Hin; apply HnotP, in_app_iff; left; exact Hin | eassumption | eassumption]
      | intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | eassumption | eassumption] | reflexivity]
    | destruct (ids_disjoint_expr et c && ids_disjoint_stmt et s2) eqn:E2;
      [ inv Haux; eapply Hif_pair;
        [ intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption]
        | intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0; destruct (exec_stmt_te_agree fe ge eenv s2 l2 l1 m0 t0 l2' m0' o0 Hx0 P (fun id Hid => Hread id ltac:(simpl; rewrite Hid, !orb_true_r; reflexivity)) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]]; exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2] | reflexivity]
      | destruct (ids_disjoint_expr ef c && ids_disjoint_stmt ef s1) eqn:E3; inv Haux;
        [ eapply Hif_pair;
          [ intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0; destruct (exec_stmt_te_agree fe ge eenv s1 l2 l1 m0 t0 l2' m0' o0 Hx0 P (fun id Hid => Hread id ltac:(simpl; rewrite Hid, orb_true_r; reflexivity)) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]]; exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2]
          | intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity | exact HnotP | eassumption | eassumption] | reflexivity]
        | destruct (exec_stmt_te_agree fe ge eenv (KSIf c s1 s2) le2 le1 m tr le2' m' out Hexec P Hread (te_agree_on_sym _ _ _ Hag)) as [lo [Ho Hago]]; exists lo; split; [exact Ho | apply te_agree_on_sym; exact Hago] ] ] ].
  - (* KSLoop *)
    destruct (norm_tierb_if_fold_aux ret_ty s1) as [b1 eb] eqn:Hb; destruct (norm_tierb_if_fold_aux ret_ty s2) as [i1 ei] eqn:Hi.
    assert (Hlp : forall b' i',
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 -> ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt b') t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s1) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      (forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 -> ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt i') t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt s2) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      forall l1 l2 m0 t0 l2' m0' o0, te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge eenv l2 m0 (Clight.Sloop (to_clight_stmt b') (to_clight_stmt i')) t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (Clight.Sloop (to_clight_stmt s1) (to_clight_stmt s2)) t0 l1' m0' o0 /\ te_agree_on P l1' l2').
    { intros b' i' Hsb Hsi l1 l2 m0 t0 l2' m0' o0 Hag0 Hxl;
      clear - Hsb Hsi Hag0 Hxl;
      remember (Clight.Sloop (to_clight_stmt b') (to_clight_stmt i')) as lp eqn:Elp;
      revert l1 Hag0; induction Hxl; intros l1 Hag0; try discriminate; inv Elp.
      - destruct (Hsb _ _ _ _ _ _ _ Hag0 Hxl) as [l1' [Ha Haga]]; exists l1'; split; [eapply ClightBigstep.exec_Sloop_stop1; eassumption | exact Haga].
      - destruct (Hsb _ _ _ _ _ _ _ Hag0 Hxl1) as [l1a [Ha Haga]]; destruct (Hsi _ _ _ _ _ _ _ Haga Hxl2) as [l1' [Hb0 Hagb]];
        exists l1'; split; [eapply ClightBigstep.exec_Sloop_stop2; eassumption | exact Hagb].
      - destruct (Hsb _ _ _ _ _ _ _ Hag0 Hxl1) as [l1a [Ha Haga]]; destruct (Hsi _ _ _ _ _ _ _ Haga Hxl2) as [l1b [Hb0 Hagb]];
        destruct (IHHxl3 Hsb Hsi eq_refl l1b Hagb) as [l1' [Hc Hagc]]; exists l1'; split; [eapply ClightBigstep.exec_Sloop_loop; eassumption | exact Hagc]. }
    destruct (ids_disjoint_stmt eb i1 && ids_disjoint_stmt ei b1) eqn:E1;
    [ inv Haux; eapply Hlp;
      [ intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | intros id Hin; apply HnotP, in_app_iff; left; exact Hin | eassumption | eassumption]
      | intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | eassumption | eassumption] | exact Hag | exact Hexec]
    | destruct (ids_disjoint_stmt eb s2) eqn:E2;
      [ inv Haux; eapply Hlp;
        [ intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | exact HnotP | eassumption | eassumption]
        | intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0; destruct (exec_stmt_te_agree fe ge eenv s2 l2 l1 m0 t0 l2' m0' o0 Hx0 P (fun id Hid => Hread id ltac:(simpl; rewrite Hid, orb_true_r; reflexivity)) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]]; exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2] | exact Hag | exact Hexec]
      | destruct (ids_disjoint_stmt ei s1) eqn:E3; inv Haux;
        [ eapply Hlp;
          [ intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0; destruct (exec_stmt_te_agree fe ge eenv s1 l2 l1 m0 t0 l2' m0' o0 Hx0 P (fun id Hid => Hread id ltac:(simpl; rewrite Hid; reflexivity)) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]]; exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2]
          | intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption] | exact Hag | exact Hexec]
        | destruct (exec_stmt_te_agree fe ge eenv (KSLoop s1 s2) le2 le1 m tr le2' m' out Hexec P Hread (te_agree_on_sym _ _ _ Hag)) as [lo [Ho Hago]]; exists lo; split; [exact Ho | apply te_agree_on_sym; exact Hago] ] ] ].
  - (* KSSwitch *)
    destruct (norm_cases_with (norm_tierb_if_fold_aux ret_ty) c cases) as [cs1 ecs] eqn:Hnc; inv Haux; simpl in Hexec; inv Hexec.
    lazymatch goal with Hev : Clight.eval_expr _ _ _ _ _ ?v, Hsa : Cop.sem_switch_arg ?v _ = Some ?n,
      Hsw0 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ?out0 |- _ =>
      assert (Heve : Clight.eval_expr ge eenv le1 m (to_clight_expr c) v)
        by (eapply (proj1 (eval_expr_te_agree ge eenv m le2 le1)); [exact Hev | reflexivity | intros id Hid; symmetry; apply Hag, Hread; rewrite sc_stmt_reads_id_switch, Hid; reflexivity]);
      assert (Hf : forall k b b' eb, In (k, b) cases -> norm_tierb_if_fold_aux ret_ty b = (b', eb) ->
        forall l1 l2 m0 t0 l2' m0' o0, (forall id, sc_stmt_reads_id id b' = true -> P id) -> (forall id, In id eb -> ~ P id) ->
          te_agree_on P l1 l2 -> ClightBigstep.exec_stmt fe ge eenv l2 m0 (to_clight_stmt b') t0 l2' m0' o0 ->
          exists l1', ClightBigstep.exec_stmt fe ge eenv l1 m0 (to_clight_stmt b) t0 l1' m0' o0 /\ te_agree_on P l1' l2')
        by (clear - H; induction cases as [|[k0 b0] tl IHc]; intros k b b' eb Hin0; [inversion Hin0|]; destruct H as [Hb0 Htl]; destruct Hin0 as [Heq|Hin0]; [inv Heq; intros; eapply Hb0; eassumption | exact (IHc Htl k b b' eb Hin0)]);
      destruct (norm_cases_with_select_switch fe ge eenv (norm_tierb_if_fold_aux ret_ty) c cases cs1 ex P n Hf Hnc
                  (fun id Hid => Hread id ltac:(rewrite sc_stmt_reads_id_switch, Hid, orb_true_r; reflexivity)) HnotP le1 le2 m tr le2' m' out0 Hag Hsw0) as [le1' [Hsw Hag']];
      exists le1'; split; [eapply ClightBigstep.exec_Sswitch; eassumption | exact Hag'] end.
  - (* KSLabel *)
    destruct (norm_tierb_if_fold_aux ret_ty s) as [s1' e1]; inv Haux; simpl in Hexec; inv Hexec.
Qed.

Theorem norm_tierb_if_fold_clight_sound : forall fe ge eenv ret_ty s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (norm_tierb_if_fold_clight ret_ty s)) tr le' m' out ->
  exists le_orig,
    ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le_orig m' out.
Proof.
  assert (Hstep : forall fe ge eenv ret_ty s le m tr le' m' out,
    ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (norm_reassoc_clight (fst (norm_tierb_if_fold_aux ret_ty s)))) tr le' m' out ->
    exists le_orig, ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le_orig m' out).
  { intros fe ge eenv ret_ty s le m tr le' m' out Hx.
    apply (proj2 (norm_reassoc_clight_sound fe ge eenv _ le m tr le' m' out)) in Hx.
    destruct (norm_tierb_if_fold_aux ret_ty s) as [s' ex] eqn:Haux; simpl in Hx.
    assert (Hdisj : forall id, In id ex -> ~ (sc_stmt_reads_id id s' = true)).
    { intros id Hin Hrd; rewrite (norm_tierb_if_fold_aux_no_read _ _ _ _ Haux _ Hin) in Hrd; discriminate. }
    destruct (norm_tierb_if_fold_aux_sound fe ge eenv ret_ty s s' ex Haux
                (fun id => sc_stmt_reads_id id s' = true) (fun _ H => H) Hdisj
                le le m tr le' m' out (te_agree_on_refl _ _) Hx) as [lo [Ho _]]; exists lo; exact Ho. }
  intros fe ge eenv ret_ty s le m tr le' m' out Hx; unfold norm_tierb_if_fold_clight in Hx.
  apply Hstep in Hx as [l1 Hx]; apply Hstep in Hx; exact Hx.
Qed.

(* ========================================================================= *)
(* 5. Soundness of Pass P2 (constant KSIf, neg-break flip, void* cast)       *)
(* ========================================================================= *)

Lemma z_in_i32_nonzero_bool : forall sg k m,
  Z.eqb k 0 = false ->
  z_in_int_btype k (BTint BI32 sg false) = true ->
  Cop.bool_val (Vint (Int.repr k)) (to_ctype (BTint BI32 sg false)) m = Some true.
Proof.
  intros sg k m Hnz Hin; destruct sg; simpl in *;
    apply andb_true_iff in Hin as [Hlo Hhi]; apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
  - assert (Hne : Int.repr k <> Int.zero).
    { intro Heq; apply Z.eqb_neq in Hnz; pose proof (f_equal Int.signed Heq) as Hs;
      rewrite Int.signed_repr in Hs; [rewrite Int.signed_zero in Hs; lia | change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia]. }
    unfold Cop.bool_val; simpl; destruct (Int.eq (Int.repr k) Int.zero) eqn:E; [apply Int.same_if_eq in E; contradiction | reflexivity].
  - assert (Hne : Int.repr k <> Int.zero).
    { intro Heq; apply Z.eqb_neq in Hnz; pose proof (f_equal Int.unsigned Heq) as Hu;
      rewrite Int.unsigned_repr in Hu; [rewrite Int.unsigned_zero in Hu; lia | change Int.max_unsigned with 4294967295; lia]. }
    unfold Cop.bool_val; simpl; destruct (Int.eq (Int.repr k) Int.zero) eqn:E; [apply Int.same_if_eq in E; contradiction | reflexivity].
Qed.

Lemma z_in_i32s_cmp_eq : forall a b,
  z_in_int_btype a (BTint BI32 BSigned false) = true ->
  z_in_int_btype b (BTint BI32 BSigned false) = true ->
  Int.eq (Int.repr a) (Int.repr b) = Z.eqb a b.
Proof.
  intros a b Ha Hb; simpl in Ha, Hb.
  apply andb_true_iff in Ha as [Ha1 Ha2]; apply Z.leb_le in Ha1; apply Z.leb_le in Ha2.
  apply andb_true_iff in Hb as [Hb1 Hb2]; apply Z.leb_le in Hb1; apply Z.leb_le in Hb2.
  destruct (Z.eqb a b) eqn:E.
  - apply Z.eqb_eq in E; subst; apply Int.eq_true.
  - apply Z.eqb_neq in E; destruct (Int.eq (Int.repr a) (Int.repr b)) eqn:Ei; [|reflexivity].
    apply Int.same_if_eq in Ei; pose proof (f_equal Int.signed Ei) as Hs.
    rewrite !Int.signed_repr in Hs; [lia | change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia | change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia].
Qed.

Lemma sem_cmp_i32s_eq_ne : forall ce va vb m b,
  z_in_int_btype va (BTint BI32 BSigned false) = true ->
  z_in_int_btype vb (BTint BI32 BSigned false) = true ->
  Z.eqb va vb = b ->
  Cop.sem_binary_operation ce Cop.Oeq (Vint (Int.repr va)) (Tint I32 Signed noattr)
    (Vint (Int.repr vb)) (Tint I32 Signed noattr) m = Some (Val.of_bool b) /\
  Cop.sem_binary_operation ce Cop.One (Vint (Int.repr va)) (Tint I32 Signed noattr)
    (Vint (Int.repr vb)) (Tint I32 Signed noattr) m = Some (Val.of_bool (negb b)).
Proof.
  intros ce va vb m b Ha Hb Hab; split;
    unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp, Cop.sem_binarith,
      Cop.classify_binarith, Cop.binarith_type, Cop.sem_cast, Cop.classify_cast, Cop.cast_int_int,
      Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes, Int.cmp;
    change Archi.ptr64 with true; cbv beta iota;
    rewrite (z_in_i32s_cmp_eq va vb Ha Hb), Hab; reflexivity.
Qed.

Lemma retype_call_use_clight_sound : forall fe ge eenv tid fn_ret s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (retype_call_use_clight tid fn_ret s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge eenv tid fn_ret s le m tr le' m' out Hx; unfold retype_call_use_clight in Hx.
  destruct s as [|lv rhs| | | | | | | | | | | | | |]; try exact Hx.
  destruct rhs as [| | | | |t2 ty2| | | | | | | |]; try exact Hx.
  destruct (Z.eqb t2 tid && btype_eqb (clight_typeof lv) ty2 && is_voidptr_compat fn_ret ty2) eqn:Hg; [|exact Hx].
  repeat rewrite andb_true_iff in Hg; destruct Hg as [[_ Hty] Hvc]; apply btype_eqb_eq in Hty.
  unfold is_voidptr_compat in Hvc;
    destruct fn_ret as [| | | |pt1 []| | | |]; try discriminate; try (destruct pt1; discriminate);
    destruct ty2 as [| | | |pt2 []| | | |]; try discriminate; try (destruct pt1; discriminate); try (destruct pt1, pt2; discriminate).
  simpl in Hx; inv Hx.
  lazymatch goal with
  | Hlv : Clight.eval_lvalue _ _ _ _ (to_clight_expr lv) ?loc ?ofs ?bf,
    Hev : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?v2,
    Hca : Cop.sem_cast ?v2 _ _ _ = Some ?v,
    Haa : Clight.assign_loc _ _ _ ?loc ?ofs ?bf ?v m' |- _ =>
    inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
    simpl; eapply ClightBigstep.exec_Sassign;
    [ exact Hlv | eapply Clight.eval_Etempvar; eassumption
    | rewrite to_clight_expr_typeof, Hty in Hca |- *; exact Hca
    | exact Haa ] end.
Qed.

Theorem norm_tierb_const_if_clight_sound : forall fe ge eenv s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (norm_tierb_const_if_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge eenv s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierb_const_if_clight] in Hx; try exact Hx.
  - (* KSAssign *)
    destruct r as [| | | | | | | | | |inner ty| | |]; try exact Hx.
    destruct inner as [| | | | |tid ti| | | | | | | |]; try exact Hx.
    destruct ti as [| | | |[] []| | | |]; try exact Hx.
    destruct (btype_eqb ty (clight_typeof l) && match ty with BTpointer pt false => negb (btype_volatile pt) | _ => false end) eqn:Hg; [|exact Hx].
    apply andb_true_iff in Hg as [Hty Hpt]; apply btype_eqb_eq in Hty; subst ty.
    destruct (clight_typeof l) as [| | | |pt []| | | |] eqn:Htl; try discriminate.
    simpl in Hx; inv Hx;
    lazymatch goal with
    | Hlv : Clight.eval_lvalue _ _ _ _ (to_clight_expr l) ?loc ?ofs ?bf,
      Hev : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?v2,
      Hca : Cop.sem_cast ?v2 _ _ _ = Some ?v,
      Haa : Clight.assign_loc _ _ _ ?loc ?ofs ?bf ?v m' |- _ =>
      simpl; eapply ClightBigstep.exec_Sassign;
      [ exact Hlv
      | eapply Clight.eval_Ecast; [exact Hev | rewrite to_clight_expr_typeof, Htl in Hca; exact Hca]
      | rewrite to_clight_expr_typeof, Htl in Hca |- *; unfold Cop.sem_cast, Cop.classify_cast in Hca |- *; simpl in *;
        change Archi.ptr64 with true in *; destruct v2; try discriminate; inv Hca; reflexivity
      | exact Haa ] end.
  - (* KSSeq *)
    assert (Hgen : ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (KSSeq (norm_tierb_const_if_clight s1) (norm_tierb_const_if_clight s2))) tr le' m' out ->
      ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (KSSeq s1 s2)) tr le' m' out).
    { intro Hg; simpl in Hg; inv Hg; [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption | eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]]. }
    destruct s1 as [| | |ret fn args| | | | | | | | | | | |]; try (apply Hgen; exact Hx).
    destruct ret as [tid|]; try (apply Hgen; exact Hx).
    destruct (ret_ty_of_fn_btype (clight_typeof fn)) as [fn_ret|]; try (apply Hgen; exact Hx).
    assert (Hrt : forall s0 l0 m0 t0 l0' m0' o0,
      ClightBigstep.exec_stmt fe ge eenv l0 m0 (to_clight_stmt (match s0 with KSSeq h tl => KSSeq (retype_call_use_clight tid fn_ret h) tl | _ => retype_call_use_clight tid fn_ret s0 end)) t0 l0' m0' o0 ->
      ClightBigstep.exec_stmt fe ge eenv l0 m0 (to_clight_stmt s0) t0 l0' m0' o0).
    { intros s0 l0 m0 t0 l0' m0' o0 Hs0; destruct s0; try (apply retype_call_use_clight_sound in Hs0; exact Hs0).
      simpl in Hs0; inv Hs0; [eapply ClightBigstep.exec_Sseq_1; [eapply retype_call_use_clight_sound; eassumption | eassumption] | eapply ClightBigstep.exec_Sseq_2; [eapply retype_call_use_clight_sound; eassumption | assumption]]. }
    simpl in Hx; inv Hx; [eapply ClightBigstep.exec_Sseq_1; [eassumption | apply IHs2, Hrt; eassumption] | eapply ClightBigstep.exec_Sseq_2; [eassumption | assumption]].
  - (* KSIf *)
    assert (Hdef : ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (KSIf c (norm_tierb_const_if_clight s1) (norm_tierb_const_if_clight s2))) tr le' m' out ->
      ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (KSIf c s1 s2)) tr le' m' out).
    { intro Hd; simpl in Hd; inv Hd; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption. }
    destruct c as [k ty| | | | | | | | |op a b ty| | | |]; try (apply Hdef; exact Hx).
    + destruct ty as [|[] sg []| | | | | | |]; try (apply Hdef; exact Hx).
      destruct (Z.eqb k 0) eqn:Hk0.
      * apply Z.eqb_eq in Hk0; subst k; eapply ClightBigstep.exec_Sifthenelse with (b := false);
          [constructor | destruct sg; reflexivity | apply IHs2; exact Hx].
      * destruct (z_in_int_btype k (BTint BI32 sg false)) eqn:Hin; [|apply Hdef; exact Hx].
        eapply ClightBigstep.exec_Sifthenelse with (b := true);
          [constructor | apply z_in_i32_nonzero_bool; assumption | apply IHs1; exact Hx].
    + destruct op; try (apply Hdef; exact Hx);
      destruct a as [va tya| | | | | | | | | | | | |]; try (apply Hdef; exact Hx);
      destruct b as [vb tyb| | | | | | | | | | | | |]; try (apply Hdef; exact Hx);
      destruct tya as [|[] [] []| | | | | | |]; try (apply Hdef; exact Hx);
      destruct tyb as [|[] [] []| | | | | | |]; try (apply Hdef; exact Hx);
      destruct ty as [|[] [] []| | | | | | |]; try (apply Hdef; exact Hx);
      destruct (z_in_int_btype va (BTint BI32 BSigned false) && z_in_int_btype vb (BTint BI32 BSigned false)) eqn:Hin; try (apply Hdef; exact Hx);
      apply andb_true_iff in Hin as [Hina Hinb];
      destruct (Z.eqb va vb) eqn:Eab;
      [ simpl; eapply ClightBigstep.exec_Sifthenelse with (b := true);
        [ eapply Clight.eval_Ebinop; [apply Clight.eval_Econst_int | apply Clight.eval_Econst_int | exact (proj1 (sem_cmp_i32s_eq_ne _ _ _ _ _ Hina Hinb Eab))]
        | reflexivity | apply IHs1; exact Hx ]
      | simpl; eapply ClightBigstep.exec_Sifthenelse with (b := false);
        [ eapply Clight.eval_Ebinop; [apply Clight.eval_Econst_int | apply Clight.eval_Econst_int | exact (proj1 (sem_cmp_i32s_eq_ne _ _ _ _ _ Hina Hinb Eab))]
        | reflexivity | apply IHs2; exact Hx ]
      | simpl; eapply ClightBigstep.exec_Sifthenelse with (b := false);
        [ eapply Clight.eval_Ebinop; [apply Clight.eval_Econst_int | apply Clight.eval_Econst_int | exact (proj2 (sem_cmp_i32s_eq_ne _ _ _ _ _ Hina Hinb Eab))]
        | reflexivity | apply IHs2; exact Hx ]
      | simpl; eapply ClightBigstep.exec_Sifthenelse with (b := true);
        [ eapply Clight.eval_Ebinop; [apply Clight.eval_Econst_int | apply Clight.eval_Econst_int | exact (proj2 (sem_cmp_i32s_eq_ne _ _ _ _ _ Hina Hinb Eab))]
        | reflexivity | apply IHs1; exact Hx ] ].
  - (* KSLoop *)
    eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - (* KSSwitch *)
    inv Hx; econstructor; [eassumption | eassumption | ]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ => clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - (* KSLabel *)
    inv Hx.
Qed.

(* ========================================================================= *)
(* 6. Soundness of Pass P3 (CIL bool-temp CSIf + dead temp inline + ret if)  *)
(* ========================================================================= *)

Theorem norm_bool_if_cil_sound : forall fe ge eenv s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge eenv le m (cil_to_clight_stmt (norm_bool_if_cil s)) tr le' m' out.
Proof.
  intros fe ge eenv s; induction s using cil_stmt_ind_full; intros le m tr le' m' out Hx; simpl in *; try exact Hx.
  - inv Hx; [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption | eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - assert (Hdef : ClightBigstep.exec_stmt fe ge eenv le m (cil_to_clight_stmt (CSIf c (norm_bool_if_cil s1) (norm_bool_if_cil s2))) tr le' m' out).
    { inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption. }
    destruct s1 as [| |t1 e1| | | | | | | | | | | | | |]; try exact Hdef;
    destruct e1 as [v1 ty1| | | | | | | | | | | | | | | |]; try exact Hdef;
    destruct ty1 as [|[] [] []| | | | | | |]; try exact Hdef;
    destruct s2 as [| |t2 e2| | | | | | | | | | | | | |]; try exact Hdef;
    destruct e2 as [v2 ty2| | | | | | | | | | | | | | | |]; try exact Hdef;
    destruct ty2 as [|[] [] []| | | | | | |]; try exact Hdef.
    destruct (Z.eqb t1 t2) eqn:Et; [|exact Hdef]; apply Z.eqb_eq in Et; subst t2.
    destruct (Z.eqb v1 0 && Z.eqb v2 1) eqn:E01.
    + apply andb_true_iff in E01 as [Hv1 Hv2]; apply Z.eqb_eq in Hv1; apply Z.eqb_eq in Hv2; subst v1 v2.
      inv Hx; lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (cil_to_clight_expr c) ?v, Hbv : Cop.bool_val ?v _ m = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct b; (inv Hbr; lazymatch goal with Hc : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _ |- _ => inv Hc; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end;
          simpl; eapply ClightBigstep.exec_Sset; eapply Clight.eval_Eunop; [exact Hev | cbn [to_clight_unop Cop.sem_unary_operation]; unfold Cop.sem_notbool; rewrite Hbv; reflexivity]) end.
    + destruct (Z.eqb v1 1 && Z.eqb v2 0) eqn:E10; [|exact Hdef].
      apply andb_true_iff in E10 as [Hv1 Hv2]; apply Z.eqb_eq in Hv1; apply Z.eqb_eq in Hv2; subst v1 v2.
      inv Hx; lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (cil_to_clight_expr c) ?v, Hbv : Cop.bool_val ?v _ m = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct b; (inv Hbr; lazymatch goal with Hc : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _ |- _ => inv Hc; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end;
          simpl; eapply ClightBigstep.exec_Sset; eapply Clight.eval_Ecast; [exact Hev | exact (sem_cast_to_bool_of_bool_val _ _ _ _ Hbv)]) end.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - inv Hx; econstructor; [eassumption | eassumption | ]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ ?cs |- _ => clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.

Lemma subst_cil_set_to_return_sound : forall fe ge eenv t ret_ty s s' le1 le2 m tr le1' m' out P,
  subst_cil_set_to_return t ret_ty s = Some s' ->
  ~ P (pos_of_z t) ->
  te_agree_on (fun id => cil_stmt_reads_id id s = true \/ P id) le1 le2 ->
  ClightBigstep.exec_stmt fe ge eenv le1 m
    (cil_to_clight_stmt (CSSeq s (CSReturn (Some (CETemp t ret_ty))))) tr le1' m' out ->
  exists le2',
    ClightBigstep.exec_stmt fe ge eenv le2 m (cil_to_clight_stmt s') tr le2' m' out /\
    te_agree_on P le1' le2'.
Proof.
  intros fe ge eenv t ret_ty s;
    induction s as [| |t1 e1| | | |s1 IHs1 s2 IHs2|c s1 IHs1 s2 IHs2| | | | | | | | |];
    intros s' le1 le2 m tr le1' m' out P Hsub Hnp Hag Hx; simpl in Hsub; try discriminate.
  - (* CSSetTemp *)
    destruct (Z.eqb t1 t && btype_eqb (cil_typeof e1) ret_ty && negb (cil_expr_reads_id (pos_of_z t) e1)) eqn:Hg; [|discriminate].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[Ht1 He1] _]; apply Z.eqb_eq in Ht1; apply btype_eqb_eq in He1; subst t1; inv Hsub.
    simpl in Hx; inv Hx; [|lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hno : out <> Out_normal |- _ => inv Ha; exfalso; apply Hno; reflexivity end].
    lazymatch goal with
    | Ha : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sset _ _) _ _ _ Out_normal,
      Hb : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn (Some _)) _ _ _ _ |- _ =>
      inv Ha; inv Hb; lazymatch goal with
      | Hev1 : Clight.eval_expr _ _ le1 ?m_a (cil_to_clight_expr e1) ?v1,
        Hev2 : Clight.eval_expr _ _ _ ?m_a (Clight.Etempvar _ _) ?v2 |- _ =>
        inv Hev2; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
        rewrite Maps.PTree.gss in *; lazymatch goal with Hq : Some v1 = Some v2 |- _ => injection Hq as <- end;
        exists le2; split;
        [ rewrite E0_left; simpl; rewrite <- cil_to_clight_expr_typeof; eapply ClightBigstep.exec_Sreturn_some;
          eapply (proj1 (cil_eval_expr_te_agree ge eenv m_a le1 le2)); [exact Hev1 | reflexivity | intros id Hid; apply Hag; left; exact Hid]
        | intros id Hp; rewrite Maps.PTree.gso; [apply Hag; right; exact Hp | intro Heq; subst; contradiction] ] end end.
  - (* CSSeq *)
    destruct (negb (cil_stmt_reads_id (pos_of_z t) s1)) eqn:H1; [|discriminate].
    destruct (subst_cil_set_to_return t ret_ty s2) as [s2'|] eqn:Hs2; [|discriminate]; inv Hsub.
    simpl in Hx; inv Hx.
    + lazymatch goal with H12 : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Ssequence _ _) _ _ _ Out_normal, Hret : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn _) _ _ _ _ |- _ =>
        inv H12; [|lazymatch goal with Hno : Out_normal <> Out_normal |- _ => exfalso; apply Hno; reflexivity end];
        lazymatch goal with
        | Ha : ClightBigstep.exec_stmt _ _ _ le1 m (cil_to_clight_stmt s1) ?ta ?le1a ?m1 Out_normal,
          Hb : ClightBigstep.exec_stmt _ _ _ ?le1a ?m1 (cil_to_clight_stmt s2) ?tb ?le1b ?m2 Out_normal |- _ =>
          destruct (cil_exec_stmt_te_agree fe ge eenv s1 le1 le2 m ta le1a m1 Out_normal Ha
                      (fun id => cil_stmt_reads_id id s1 = true \/ cil_stmt_reads_id id s2 = true \/ P id)
                      (fun id Hid => or_introl Hid)
                      (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_l _ _ H') | or_intror (or_introl H') => or_introl (orb_r _ _ H') | or_intror (or_intror Hp) => or_intror Hp end) Hag))
            as [le2a [Hx1 Hag1]];
          destruct (IHs2 s2' le1a le2a m1 _ le1' m' out P eq_refl Hnp
                      (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_intror (or_introl H') | or_intror Hp => or_intror (or_intror Hp) end) Hag1)
                      ltac:(eapply ClightBigstep.exec_Sseq_1; [exact Hb | exact Hret])) as [le2' [Hx2 Hag2]];
          exists le2'; split; [rewrite Eapp_assoc; eapply ClightBigstep.exec_Sseq_1; [exact Hx1 | exact Hx2] | exact Hag2] end end.
    + lazymatch goal with H12 : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Ssequence _ _) tr le1' m' out, Hno : out <> Out_normal |- _ =>
        inv H12;
        [ lazymatch goal with
          | Ha : ClightBigstep.exec_stmt _ _ _ le1 m (cil_to_clight_stmt s1) ?ta ?le1a ?m1 Out_normal,
            Hb : ClightBigstep.exec_stmt _ _ _ ?le1a ?m1 (cil_to_clight_stmt s2) ?tb le1' m' out |- _ =>
            destruct (cil_exec_stmt_te_agree fe ge eenv s1 le1 le2 m ta le1a m1 Out_normal Ha
                        (fun id => cil_stmt_reads_id id s1 = true \/ cil_stmt_reads_id id s2 = true \/ P id)
                        (fun id Hid => or_introl Hid)
                        (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_l _ _ H') | or_intror (or_introl H') => or_introl (orb_r _ _ H') | or_intror (or_intror Hp) => or_intror Hp end) Hag))
              as [le2a [Hx1 Hag1]];
            destruct (IHs2 s2' le1a le2a m1 tb le1' m' out P eq_refl Hnp
                        (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_intror (or_introl H') | or_intror Hp => or_intror (or_intror Hp) end) Hag1)
                        ltac:(eapply ClightBigstep.exec_Sseq_2; [exact Hb | exact Hno])) as [le2' [Hx2 Hag2]];
            exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; [exact Hx1 | exact Hx2] | exact Hag2] end
        | lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ le1 m (cil_to_clight_stmt s1) tr le1' m' out |- _ =>
            destruct (cil_exec_stmt_te_agree fe ge eenv s1 le1 le2 m tr le1' m' out Ha
                        (fun id => cil_stmt_reads_id id s1 = true \/ P id) (fun id Hid => or_introl Hid)
                        (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_l _ _ H') | or_intror Hp => or_intror Hp end) Hag))
              as [le2' [Hx1 Hag1]];
            exists le2'; split; [eapply ClightBigstep.exec_Sseq_2; [exact Hx1 | exact Hno] | eapply te_agree_on_mono; [|exact Hag1]; intros id Hp; right; exact Hp] end ] end.
  - (* CSIf *)
    destruct (negb (cil_expr_reads_id (pos_of_z t) c)) eqn:Hc; [|discriminate].
    destruct (subst_cil_set_to_return t ret_ty s1) as [s1'|] eqn:Hs1; [|discriminate].
    destruct (subst_cil_set_to_return t ret_ty s2) as [s2'|] eqn:Hs2; [|discriminate]; inv Hsub.
    simpl in Hx; inv Hx;
    [ lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sifthenelse _ _ _) _ _ _ Out_normal, Hret : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn _) _ _ _ _ |- _ =>
        inv Hif; lazymatch goal with Hev : Clight.eval_expr _ _ le1 m (cil_to_clight_expr c) ?v, Hbv : Cop.bool_val ?v _ m = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ le1 m _ _ _ _ Out_normal |- _ =>
          assert (Hev2 : Clight.eval_expr ge eenv le2 m (cil_to_clight_expr c) v)
            by (eapply (proj1 (cil_eval_expr_te_agree ge eenv m le1 le2)); [exact Hev | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
          destruct b;
          [ destruct (IHs1 s1' le1 le2 m _ le1' m' out P eq_refl Hnp (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_l _ _ (orb_r _ _ H')) | or_intror Hp => or_intror Hp end) Hag) ltac:(eapply ClightBigstep.exec_Sseq_1; [exact Hbr | exact Hret])) as [le2' [H1' Hag1]];
            exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hev2 | exact Hbv | exact H1'] | exact Hag1]
          | destruct (IHs2 s2' le1 le2 m _ le1' m' out P eq_refl Hnp (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_r _ _ H') | or_intror Hp => or_intror Hp end) Hag) ltac:(eapply ClightBigstep.exec_Sseq_1; [exact Hbr | exact Hret])) as [le2' [H2' Hag2]];
            exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hev2 | exact Hbv | exact H2'] | exact Hag2] ] end end
    | lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sifthenelse _ _ _) tr le1' m' out, Hno : out <> Out_normal |- _ =>
        inv Hif; lazymatch goal with Hev : Clight.eval_expr _ _ le1 m (cil_to_clight_expr c) ?v, Hbv : Cop.bool_val ?v _ m = Some ?b, Hbr : ClightBigstep.exec_stmt _ _ _ le1 m _ tr le1' m' out |- _ =>
          assert (Hev2 : Clight.eval_expr ge eenv le2 m (cil_to_clight_expr c) v)
            by (eapply (proj1 (cil_eval_expr_te_agree ge eenv m le1 le2)); [exact Hev | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
          destruct b;
          [ destruct (IHs1 s1' le1 le2 m tr le1' m' out P eq_refl Hnp (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_l _ _ (orb_r _ _ H')) | or_intror Hp => or_intror Hp end) Hag) ltac:(eapply ClightBigstep.exec_Sseq_2; [exact Hbr | exact Hno])) as [le2' [H1' Hag1]];
            exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hev2 | exact Hbv | exact H1'] | exact Hag1]
          | destruct (IHs2 s2' le1 le2 m tr le1' m' out P eq_refl Hnp (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H' => or_introl (orb_r _ _ H') | or_intror Hp => or_intror Hp end) Hag) ltac:(eapply ClightBigstep.exec_Sseq_2; [exact Hbr | exact Hno])) as [le2' [H2' Hag2]];
            exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hev2 | exact Hbv | exact H2'] | exact Hag2] ] end end ].
Qed.

Lemma try_inline_cil_seq_sound : forall fe ge eenv do_if_assign ret_ty an ab ac a b le1 m tr le1' m' out,
  ClightBigstep.exec_stmt fe ge eenv le1 m (cil_to_clight_stmt (CSSeq a b)) tr le1' m' out ->
  exists le2',
    ClightBigstep.exec_stmt fe ge eenv le1 m (cil_to_clight_stmt (try_inline_cil_seq do_if_assign ret_ty an ab ac a b)) tr le2' m' out /\
    out_agree an ab ac out le1' le2'.
Proof.
  intros fe ge eenv do_if_assign ret_ty an ab ac a b le1 m tr le1' m' out Hx; unfold try_inline_cil_seq.
  assert (Hkeep : exists le2', ClightBigstep.exec_stmt fe ge eenv le1 m (cil_to_clight_stmt (CSSeq a b)) tr le2' m' out /\ out_agree an ab ac out le1' le2')
    by (exists le1'; split; [exact Hx | destruct out; simpl; try exact I; apply te_agree_on_refl]).
  destruct a as [| |t rhs| | | | |c sa sb| | | | | | | | |]; try exact Hkeep;
    destruct b as [|lv r2| | | | |b1 b2|cb s1 s2| | | | |oe| | | |]; try exact Hkeep.
  - (* CSSetTemp; CSAssign *)
    destruct r2 as [| | | | |t' ty| | | | | | | | | | |]; try exact Hkeep.
    destruct (Z.eqb t t' && btype_eqb (cil_typeof rhs) ty && negb (an (pos_of_z t)) && negb (cil_lval_reads_id (pos_of_z t) lv)) eqn:Hg; [|exact Hkeep].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[[Ht Hty] Hnaf] Hnlv]; apply Z.eqb_eq in Ht; apply btype_eqb_eq in Hty; apply negb_true_iff in Hnaf; apply negb_true_iff in Hnlv; subst t'.
    simpl in Hx; inv Hx; [|lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hno : out <> Out_normal |- _ => inv Ha; exfalso; apply Hno; reflexivity end].
    lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ Out_normal, Hb : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ =>
      inv Ha; inv Hb; lazymatch goal with
      | Hrv : Clight.eval_expr _ _ le1 ?m0 (cil_to_clight_expr rhs) ?v1,
        Hlv : Clight.eval_lvalue _ _ _ ?m0 _ ?loc ?ofs ?bf,
        He2 : Clight.eval_expr _ _ _ ?m0 (Clight.Etempvar _ _) ?v2,
        Hca : Cop.sem_cast ?v2 _ _ ?m0 = Some ?v,
        Haa : Clight.assign_loc _ _ ?m0 ?loc ?ofs ?bf ?v m' |- _ =>
        inv He2; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
        rewrite Maps.PTree.gss in *; lazymatch goal with Hq : Some v1 = Some v2 |- _ => injection Hq as <- end;
        exists le1; split;
        [ rewrite E0_left; simpl; eapply ClightBigstep.exec_Sassign;
          [ eapply (proj2 (cil_eval_expr_te_agree ge eenv m0 (Maps.PTree.set (pos_of_z t) v1 le1) le1));
            [ exact Hlv | reflexivity | intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; rewrite cil_lval_reads_id_to_expr in Hid; congruence] ]
          | exact Hrv
          | rewrite cil_to_clight_expr_typeof; exact Hca
          | exact Haa ]
        | simpl; intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; congruence] ] end end.
  - (* CSSetTemp; (CSAssign | CSIf ; rest) *)
    destruct b1 as [|lv r2| | | | | |cb s1 s2| | | | | | | | |]; try exact Hkeep.
    + destruct r2 as [| | | | |t' ty| | | | | | | | | | |]; try exact Hkeep.
      destruct (Z.eqb t t' && btype_eqb (cil_typeof rhs) ty && negb (cil_stmt_live_in2 (pos_of_z t) (an (pos_of_z t)) (ab (pos_of_z t)) (ac (pos_of_z t)) b2) && negb (cil_lval_reads_id (pos_of_z t) lv)) eqn:Hg; [|exact Hkeep].
      repeat rewrite andb_true_iff in Hg; destruct Hg as [[[Ht Hty] Hnl] Hnlv]; apply Z.eqb_eq in Ht; apply btype_eqb_eq in Hty; apply negb_true_iff in Hnl; apply negb_true_iff in Hnlv; subst t'.
      simpl in Hx; inv Hx; [|lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hno : out <> Out_normal |- _ => inv Ha; exfalso; apply Hno; reflexivity end].
      lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ Out_normal, Hb : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence (Clight.Sassign _ _) (cil_to_clight_stmt b2)) _ _ _ _ |- _ =>
        inv Ha; inv Hb; [|lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _, Hno : out <> Out_normal |- _ => inv H1; exfalso; apply Hno; reflexivity end];
        lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ ?m1 Out_normal, H2 : ClightBigstep.exec_stmt _ _ _ _ ?m1 (cil_to_clight_stmt b2) ?t2 le1' m' out |- _ =>
          inv H1; lazymatch goal with
          | Hrv : Clight.eval_expr _ _ le1 ?m0 (cil_to_clight_expr rhs) ?v1,
            Hlv : Clight.eval_lvalue _ _ _ ?m0 _ ?loc ?ofs ?bf,
            He2 : Clight.eval_expr _ _ _ ?m0 (Clight.Etempvar _ _) ?v2,
            Hca : Cop.sem_cast ?v2 _ _ ?m0 = Some ?v,
            Haa : Clight.assign_loc _ _ ?m0 ?loc ?ofs ?bf ?v m1 |- _ =>
            inv He2; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
            rewrite Maps.PTree.gss in *; lazymatch goal with Hq : Some v1 = Some v2 |- _ => injection Hq as <- end;
            destruct (cil_exec_stmt_te_agree_live fe ge eenv b2 (Maps.PTree.set (pos_of_z t) v1 le1) le1 m1 t2 le1' m' out an ab ac H2) as [le2' [Hb2' Hag2]];
            [ intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; congruence]
            | exists le2'; split;
              [ simpl; rewrite <- (E0_left t2); eapply ClightBigstep.exec_Sseq_1;
                [ eapply ClightBigstep.exec_Sassign;
                  [ eapply (proj2 (cil_eval_expr_te_agree ge eenv m0 (Maps.PTree.set (pos_of_z t) v1 le1) le1));
                    [ exact Hlv | reflexivity | intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; rewrite cil_lval_reads_id_to_expr in Hid; congruence] ]
                  | exact Hrv
                  | rewrite cil_to_clight_expr_typeof; exact Hca
                  | exact Haa ]
                | exact Hb2' ]
              | exact Hag2 ] ] end end end.
    + destruct cb as [| | | | |t' ty| | | | | | | | | | |]; try exact Hkeep.
      destruct (Z.eqb t t' && btype_eqb (cil_typeof rhs) ty && negb (cil_stmt_live_in2 (pos_of_z t) (cil_stmt_live_in2 (pos_of_z t) (an (pos_of_z t)) (ab (pos_of_z t)) (ac (pos_of_z t)) b2) (ab (pos_of_z t)) (ac (pos_of_z t)) s1 || cil_stmt_live_in2 (pos_of_z t) (cil_stmt_live_in2 (pos_of_z t) (an (pos_of_z t)) (ab (pos_of_z t)) (ac (pos_of_z t)) b2) (ab (pos_of_z t)) (ac (pos_of_z t)) s2)) eqn:Hg; [|exact Hkeep].
      repeat rewrite andb_true_iff in Hg; destruct Hg as [[Ht Hty] Hnl]; apply Z.eqb_eq in Ht; apply btype_eqb_eq in Hty; apply negb_true_iff in Hnl; apply orb_false_iff in Hnl as [Hnl1 Hnl2]; subst t'.
      simpl in Hx; inv Hx; [|lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hno : out <> Out_normal |- _ => inv Ha; exfalso; apply Hno; reflexivity end].
      lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ Out_normal, Hb : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence (Clight.Sifthenelse _ _ _) (cil_to_clight_stmt b2)) _ _ _ _ |- _ =>
        inv Ha; inv Hb;
        [ lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) ?t1 ?le1m ?m1 Out_normal, H2 : ClightBigstep.exec_stmt _ _ _ ?le1m ?m1 (cil_to_clight_stmt b2) ?t2 le1' m' out |- _ =>
            inv Hif; lazymatch goal with Hrv : Clight.eval_expr _ _ le1 ?m0 (cil_to_clight_expr rhs) ?v1, He2 : Clight.eval_expr _ _ _ ?m0 (Clight.Etempvar _ _) ?v2, Hbv : Cop.bool_val ?v2 _ ?m0 = Some ?bv, Hbr : ClightBigstep.exec_stmt _ _ _ _ ?m0 _ ?t1 ?le1m ?m1 Out_normal |- _ =>
              inv He2; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
              rewrite Maps.PTree.gss in *; lazymatch goal with Hq : Some v1 = Some v2 |- _ => injection Hq as <- end;
              destruct bv;
              [ destruct (cil_exec_stmt_te_agree_live fe ge eenv s1 (Maps.PTree.set (pos_of_z t) v1 le1) le1 m0 t1 le1m m1 Out_normal (fun id => cil_stmt_live_in2 id (an id) (ab id) (ac id) b2) ab ac Hbr) as [le2m [Hs1' Hagm]];
                [ intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; congruence]
                | destruct (cil_exec_stmt_te_agree_live fe ge eenv b2 le1m le2m m1 t2 le1' m' out an ab ac H2 Hagm) as [le2' [Hb2' Hag2]];
                  exists le2'; split; [rewrite E0_left; simpl; eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hrv | rewrite cil_to_clight_expr_typeof; exact Hbv | exact Hs1'] | exact Hb2'] | exact Hag2] ]
              | destruct (cil_exec_stmt_te_agree_live fe ge eenv s2 (Maps.PTree.set (pos_of_z t) v1 le1) le1 m0 t1 le1m m1 Out_normal (fun id => cil_stmt_live_in2 id (an id) (ab id) (ac id) b2) ab ac Hbr) as [le2m [Hs2' Hagm]];
                [ intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; congruence]
                | destruct (cil_exec_stmt_te_agree_live fe ge eenv b2 le1m le2m m1 t2 le1' m' out an ab ac H2 Hagm) as [le2' [Hb2' Hag2]];
                  exists le2'; split; [rewrite E0_left; simpl; eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hrv | rewrite cil_to_clight_expr_typeof; exact Hbv | exact Hs2'] | exact Hb2'] | exact Hag2] ] ] end end
        | lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) ?t1 le1' m' out, Hno : out <> Out_normal |- _ =>
            inv Hif; lazymatch goal with Hrv : Clight.eval_expr _ _ le1 ?m0 (cil_to_clight_expr rhs) ?v1, He2 : Clight.eval_expr _ _ _ ?m0 (Clight.Etempvar _ _) ?v2, Hbv : Cop.bool_val ?v2 _ ?m0 = Some ?bv, Hbr : ClightBigstep.exec_stmt _ _ _ _ ?m0 _ ?t1 le1' m' out |- _ =>
              inv He2; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
              rewrite Maps.PTree.gss in *; lazymatch goal with Hq : Some v1 = Some v2 |- _ => injection Hq as <- end;
              destruct bv;
              [ destruct (cil_exec_stmt_te_agree_live fe ge eenv s1 (Maps.PTree.set (pos_of_z t) v1 le1) le1 m0 t1 le1' m' out (fun id => cil_stmt_live_in2 id (an id) (ab id) (ac id) b2) ab ac Hbr) as [le2' [Hs1' Hag2]];
                [ intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; congruence]
                | exists le2'; split; [rewrite E0_left; simpl; eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hrv | rewrite cil_to_clight_expr_typeof; exact Hbv | exact Hs1'] | exact Hno] | destruct out; try contradiction; exact Hag2] ]
              | destruct (cil_exec_stmt_te_agree_live fe ge eenv s2 (Maps.PTree.set (pos_of_z t) v1 le1) le1 m0 t1 le1' m' out (fun id => cil_stmt_live_in2 id (an id) (ab id) (ac id) b2) ab ac Hbr) as [le2' [Hs2' Hag2]];
                [ intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; congruence]
                | exists le2'; split; [rewrite E0_left; simpl; eapply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hrv | rewrite cil_to_clight_expr_typeof; exact Hbv | exact Hs2'] | exact Hno] | destruct out; try contradiction; exact Hag2] ] ] end end ] end.
  - (* CSSetTemp; CSIf *)
    destruct cb as [| | | | |t' ty| | | | | | | | | | |]; try exact Hkeep.
    destruct (Z.eqb t t' && btype_eqb (cil_typeof rhs) ty && negb (cil_stmt_live_in2 (pos_of_z t) (an (pos_of_z t)) (ab (pos_of_z t)) (ac (pos_of_z t)) s1 || cil_stmt_live_in2 (pos_of_z t) (an (pos_of_z t)) (ab (pos_of_z t)) (ac (pos_of_z t)) s2)) eqn:Hg; [|exact Hkeep].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[Ht Hty] Hnl]; apply Z.eqb_eq in Ht; apply btype_eqb_eq in Hty; apply negb_true_iff in Hnl; apply orb_false_iff in Hnl as [Hnl1 Hnl2]; subst t'.
    simpl in Hx; inv Hx; [|lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hno : out <> Out_normal |- _ => inv Ha; exfalso; apply Hno; reflexivity end].
    lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ Out_normal, Hb : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
      inv Ha; inv Hb; lazymatch goal with Hrv : Clight.eval_expr _ _ le1 ?m0 (cil_to_clight_expr rhs) ?v1, He2 : Clight.eval_expr _ _ _ ?m0 (Clight.Etempvar _ _) ?v2, Hbv : Cop.bool_val ?v2 _ ?m0 = Some ?bv, Hbr : ClightBigstep.exec_stmt _ _ _ _ ?m0 _ ?t2 le1' m' out |- _ =>
        inv He2; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
        rewrite Maps.PTree.gss in *; lazymatch goal with Hq : Some v1 = Some v2 |- _ => injection Hq as <- end;
        destruct bv;
        [ destruct (cil_exec_stmt_te_agree_live fe ge eenv s1 (Maps.PTree.set (pos_of_z t) v1 le1) le1 m0 t2 le1' m' out an ab ac Hbr) as [le2' [Hs1' Hag2]];
          [ intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; congruence]
          | exists le2'; split; [rewrite E0_left; simpl; eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hrv | rewrite cil_to_clight_expr_typeof; exact Hbv | exact Hs1'] | exact Hag2] ]
        | destruct (cil_exec_stmt_te_agree_live fe ge eenv s2 (Maps.PTree.set (pos_of_z t) v1 le1) le1 m0 t2 le1' m' out an ab ac Hbr) as [le2' [Hs2' Hag2]];
          [ intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; congruence]
          | exists le2'; split; [rewrite E0_left; simpl; eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hrv | rewrite cil_to_clight_expr_typeof; exact Hbv | exact Hs2'] | exact Hag2] ] ] end end.
  - (* CSSetTemp; CSReturn *)
    destruct oe as [re|]; try exact Hkeep; destruct re as [| | | | |t' ty| | | | | | | | | | |]; try exact Hkeep.
    destruct (Z.eqb t t' && btype_eqb (cil_typeof rhs) ty) eqn:Hg; [|exact Hkeep].
    apply andb_true_iff in Hg as [Ht Hty]; apply Z.eqb_eq in Ht; apply btype_eqb_eq in Hty; subst t'.
    simpl in Hx; inv Hx; [|lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hno : out <> Out_normal |- _ => inv Ha; exfalso; apply Hno; reflexivity end].
    lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ Out_normal, Hb : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn (Some _)) _ _ _ _ |- _ =>
      inv Ha; inv Hb; lazymatch goal with Hrv : Clight.eval_expr _ _ le1 ?m_a (cil_to_clight_expr rhs) ?v1, He2 : Clight.eval_expr _ _ _ ?m_a (Clight.Etempvar _ _) ?v2 |- _ =>
        inv He2; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
        rewrite Maps.PTree.gss in *; lazymatch goal with Hq : Some v1 = Some v2 |- _ => injection Hq as <- end;
        exists le1; split; [rewrite E0_left; simpl; rewrite <- cil_to_clight_expr_typeof; eapply ClightBigstep.exec_Sreturn_some; exact Hrv | exact I] end end.
  - (* CSIf; CSAssign *)
    destruct r2 as [| | | | |t ty| | | | | | | | | | |]; try exact Hkeep.
    destruct ((do_if_assign || is_flat_bool10_if_cil (CSIf c sa sb)) && Z.gtb t 0 && negb (an (pos_of_z t) || ab (pos_of_z t) || ac (pos_of_z t)) && negb (cil_lval_reads_id (pos_of_z t) lv)) eqn:Hg; [|exact Hkeep].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[[_ _] Hnd] Hnlv]; apply negb_true_iff in Hnd; apply orb_false_iff in Hnd as [Hnab Hnac]; apply orb_false_iff in Hnab as [Hnan Hnab]; apply negb_true_iff in Hnlv.
    destruct (subst_cil_set_to_assign t lv ty (CSIf c sa sb)) as [merged|] eqn:Hsub; [|exact Hkeep].
    destruct (subst_cil_set_to_assign_sound fe ge eenv t lv ty (CSIf c sa sb) merged le1 le1 m tr le1' m' out
                (fun id => an id = true \/ ab id = true \/ ac id = true) Hsub Hnlv
                (fun H => match H with or_introl h => ltac:(congruence) | or_intror (or_introl h) => ltac:(congruence) | or_intror (or_intror h) => ltac:(congruence) end)
                (te_agree_on_refl _ _) Hx) as [le2' [Hmrg Hag]].
    exists le2'; split; [exact Hmrg | destruct out; simpl; try exact I; intros id Hid; apply Hag; auto].
  - (* CSIf; (CSAssign; rest) *)
    destruct b1 as [|lv r2| | | | | | | | | | | | | | |]; try exact Hkeep.
    destruct r2 as [| | | | |t ty| | | | | | | | | | |]; try exact Hkeep.
    destruct ((do_if_assign || is_flat_bool10_if_cil (CSIf c sa sb)) && Z.gtb t 0 && negb (cil_stmt_live_in2 (pos_of_z t) (an (pos_of_z t)) (ab (pos_of_z t)) (ac (pos_of_z t)) b2 || ab (pos_of_z t) || ac (pos_of_z t)) && negb (cil_lval_reads_id (pos_of_z t) lv)) eqn:Hg; [|exact Hkeep].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[[_ _] Hnd] Hnlv]; apply negb_true_iff in Hnd; apply orb_false_iff in Hnd as [Hnlb Hnac]; apply orb_false_iff in Hnlb as [Hnl Hnab]; apply negb_true_iff in Hnlv.
    destruct (subst_cil_set_to_assign t lv ty (CSIf c sa sb)) as [merged|] eqn:Hsub; [|exact Hkeep].
    simpl in Hx; inv Hx.
    + lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sifthenelse _ _ _) ?t1 ?le1a ?m1 Out_normal, Hbr : ClightBigstep.exec_stmt _ _ _ ?le1a ?m1 (Clight.Ssequence _ _) ?t23 le1' m' out |- _ =>
        inv Hbr; [|lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _, Hno : out <> Out_normal |- _ => inv H1; exfalso; apply Hno; reflexivity end];
        lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ ?le1a ?m1 (Clight.Sassign _ _) ?t2 ?le1b ?m2 Out_normal, H2 : ClightBigstep.exec_stmt _ _ _ ?le1b ?m2 (cil_to_clight_stmt b2) ?t3 le1' m' out |- _ =>
          destruct (subst_cil_set_to_assign_sound fe ge eenv t lv ty (CSIf c sa sb) merged le1 le1 m (t1 ** t2) le1b m2 Out_normal
                      (fun id => cil_stmt_live_in2 id (an id) (ab id) (ac id) b2 = true) Hsub Hnlv
                      ltac:(congruence) (te_agree_on_refl _ _)
                      ltac:(eapply ClightBigstep.exec_Sseq_1; [exact Hif | exact H1])) as [le2b [Hmrg Hagb]];
          destruct (cil_exec_stmt_te_agree_live fe ge eenv b2 le1b le2b m2 t3 le1' m' out an ab ac H2 Hagb) as [le2' [Hb2' Hag2]];
          exists le2'; split; [rewrite <- Eapp_assoc; eapply ClightBigstep.exec_Sseq_1; [exact Hmrg | exact Hb2'] | exact Hag2] end end.
    + lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sifthenelse _ _ _) tr le1' m' out, Hno : out <> Out_normal |- _ =>
        destruct (subst_cil_set_to_assign_sound fe ge eenv t lv ty (CSIf c sa sb) merged le1 le1 m tr le1' m' out
                    (fun id => ab id = true \/ ac id = true) Hsub Hnlv
                    (fun H => match H with or_introl h => ltac:(congruence) | or_intror h => ltac:(congruence) end)
                    (te_agree_on_refl _ _) ltac:(eapply ClightBigstep.exec_Sseq_2; [exact Hif | exact Hno])) as [le2' [Hmrg Hag]];
        exists le2'; split; [eapply ClightBigstep.exec_Sseq_2; [exact Hmrg | exact Hno] | destruct out; simpl; try contradiction; try exact I; intros id Hid; apply Hag; auto] end.
  - (* CSIf; CSReturn *)
    destruct oe as [re|]; try exact Hkeep; destruct re as [| | | | |t ty| | | | | | | | | | |]; try exact Hkeep.
    destruct (Z.gtb t 0 && btype_eqb ty ret_ty && negb (btype_volatile ret_ty) && negb (ab (pos_of_z t) || ac (pos_of_z t))) eqn:Hg; [|exact Hkeep].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[[_ Hty] _] Hnd]; apply btype_eqb_eq in Hty; apply negb_true_iff in Hnd; apply orb_false_iff in Hnd as [Hnab Hnac]; subst ty.
    destruct (subst_cil_set_to_return t ret_ty (CSIf c sa sb)) as [merged|] eqn:Hsub; [|exact Hkeep].
    destruct (subst_cil_set_to_return_sound fe ge eenv t ret_ty (CSIf c sa sb) merged le1 le1 m tr le1' m' out
                (fun id => ab id = true \/ ac id = true) Hsub
                (fun H => match H with or_introl h => ltac:(congruence) | or_intror h => ltac:(congruence) end)
                (te_agree_on_refl _ _) Hx) as [le2' [Hmrg Hag]].
    exists le2'; split; [exact Hmrg |].
    destruct out; simpl; try exact I; [intros id Hid; apply Hag; auto|intros id Hid; apply Hag; auto|].
    cbn [cil_to_clight_stmt option_map] in Hx; inv Hx; [lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn _) _ _ _ _ |- _ => inv H end | congruence].
Qed.

Lemma norm_inline_temp_cil_aux_sound : forall fe ge eenv do_if_assign ret_ty s an ab ac le1 le2 m tr le1' m' out,
  ClightBigstep.exec_stmt fe ge eenv le1 m (cil_to_clight_stmt s) tr le1' m' out ->
  te_agree_on (fun id => cil_stmt_live_in2 id (an id) (ab id) (ac id) s = true) le1 le2 ->
  exists le2',
    ClightBigstep.exec_stmt fe ge eenv le2 m (cil_to_clight_stmt (norm_inline_temp_cil_aux do_if_assign ret_ty an ab ac s)) tr le2' m' out /\
    out_agree an ab ac out le1' le2'.
Proof.
  intros fe ge eenv do_if_assign ret_ty s; induction s using cil_stmt_ind_full;
    intros an ab ac le1 le2 m tr le1' m' out Hexec Hag; cbn [norm_inline_temp_cil_aux] in *;
    try (match type of Hexec with ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt ?cs0) _ _ _ _ =>
      exact (cil_exec_stmt_te_agree_live fe ge eenv cs0 le1 le2 m tr le1' m' out an ab ac Hexec Hag) end).
  - (* CSSeq *)
    set (la := fun id : ident => cil_stmt_live_in2 id (an id) (ab id) (ac id) s2).
    assert (Hseq : exists le2',
      ClightBigstep.exec_stmt fe ge eenv le2 m
        (cil_to_clight_stmt (CSSeq (norm_inline_temp_cil_aux do_if_assign ret_ty la ab ac s1) (norm_inline_temp_cil_aux do_if_assign ret_ty an ab ac s2))) tr le2' m' out /\
      out_agree an ab ac out le1' le2').
    { simpl in Hexec; inv Hexec;
      [ lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ _ _ Out_normal, H2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s2) _ _ _ _ |- _ =>
          destruct (IHs1 la ab ac le1 le2 m _ _ _ _ H1 Hag) as [le2m [Hs1 Hag1]];
          destruct (IHs2 an ab ac _ le2m _ _ le1' m' out H2 Hag1) as [le2' [Hs2 Hag2]];
          exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2] end
      | lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ _ _ _, Hno : out <> Out_normal |- _ =>
          destruct (IHs1 la ab ac le1 le2 m tr le1' m' out H1 Hag) as [le2' [Hs1 Hag1]];
          exists le2'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | destruct out; try contradiction; exact Hag1] end ]. }
    destruct Hseq as [le2a [Hx2a Hag2a]].
    destruct (try_inline_cil_seq_sound fe ge eenv do_if_assign ret_ty an ab ac _ _ le2 m tr le2a m' out Hx2a) as [le2b [Hx2b Hag2b]].
    exists le2b; split; [exact Hx2b | eapply out_agree_trans; [exact Hag2a | exact Hag2b]].
  - (* CSIf *)
    simpl in Hexec; inv Hexec; lazymatch goal with Hc : Clight.eval_expr _ _ _ _ _ ?v, Hb : Cop.bool_val ?v _ _ = Some ?b, Hs : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      assert (Hc2 : Clight.eval_expr ge eenv le2 m (cil_to_clight_expr c) v)
        by (eapply (proj1 (cil_eval_expr_te_agree ge eenv m le1 le2)); [exact Hc | reflexivity | intros id Hid; apply Hag; simpl; rewrite Hid; reflexivity]);
      destruct b;
      [ destruct (IHs1 an ab ac le1 le2 m tr le1' m' out Hs (te_agree_on_mono _ _ _ _ (fun id H => orb_l _ _ (orb_r _ _ H)) Hag)) as [le2' [H1 Hag1]];
        exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hc2 | exact Hb | exact H1] | exact Hag1]
      | destruct (IHs2 an ab ac le1 le2 m tr le1' m' out Hs (te_agree_on_mono _ _ _ _ (fun id H => orb_r _ _ H) Hag)) as [le2' [H2 Hag2]];
        exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hc2 | exact Hb | exact H2] | exact Hag2] ] end.
  - (* CSLoop *)
    set (L := fun id => cil_loop_live_in2 id (an id) s1 s2).
    set (inc_L := fun id => cil_stmt_live_in2 id (L id) (an id) (an id) s2).
    eapply (exec_Sloop_live_sim fe ge eenv L inc_L an (cil_to_clight_stmt s1) _ (cil_to_clight_stmt s2) _).
    + intros leA leB m0 t0 leA' m0' out0 Hs HagL.
      apply (IHs1 inc_L an inc_L leA leB m0 t0 leA' m0' out0 Hs).
      eapply te_agree_on_mono; [|exact HagL]; intros id Hid; unfold inc_L in Hid; unfold L in Hid |- *; rewrite cil_loop_live_in2_fp in Hid; exact Hid.
    + intros leA leB m0 t0 leA' m0' out0 Hs HagL.
      exact (IHs2 L an an leA leB m0 t0 leA' m0' out0 Hs HagL).
    + exact Hexec.
    + exact Hag.
  - (* CSSwitch *)
    set (la := fun id : ident => cil_cases_reads_id id cases || an id || ac id).
    simpl in Hexec; inv Hexec; lazymatch goal with Hc : Clight.eval_expr _ _ _ _ _ ?v, Hsa : Cop.sem_switch_arg ?v _ = Some ?n, Hsw : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ?out0 |- _ =>
      assert (Hc2 : Clight.eval_expr ge eenv le2 m (cil_to_clight_expr c) v)
        by (eapply (proj1 (cil_eval_expr_te_agree ge eenv m le1 le2)); [exact Hc | reflexivity | intros id Hid; apply Hag; simpl; rewrite Hid; reflexivity]);
      assert (HagP : te_agree_on (fun id => la id = true) le1 le2)
        by (eapply te_agree_on_mono; [|exact Hag]; intros id Hid; unfold la in Hid; simpl;
            repeat rewrite orb_true_iff in *; destruct Hid as [[H1|H1]|H1]; auto);
      assert (Hsim : exists le2', ClightBigstep.exec_stmt fe ge eenv le2 m
        (Clight.seq_of_labeled_statement (Clight.select_switch n ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_inline_temp_cil_aux do_if_assign ret_ty la an ac b) :: go tl end) cases)))) tr le2' m' out0 /\ out_agree la an ac out0 le1' le2')
        by (eapply seq_of_ls_live_sim; [apply select_switch_rel | exact Hsw | exact HagP];
            match goal with Hca : cil_cases_all _ cases |- _ =>
              assert (Hsub0 : forall id, cil_cases_reads_id id cases = true \/ an id = true \/ ac id = true -> la id = true)
                by (intros id [H1|[H1|H1]]; unfold la; rewrite H1, ?orb_true_r; reflexivity);
              clearbody la; clear - Hca Hsub0; induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split;
                [ intros leA leB m0 tr0 leA' m0' out1 Hs HagA; apply (Hb la an ac leA leB m0 tr0 leA' m0' out1 Hs);
                  eapply te_agree_on_mono; [|exact HagA]; intros id Hid; destruct (cil_stmt_live_in2_le_reads _ _ _ _ _ Hid) as [Hr|[Hla|[Han|Hac]]];
                  [ apply Hsub0; left; rewrite Hr; reflexivity | exact Hla | apply Hsub0; right; left; exact Han | apply Hsub0; right; right; exact Hac ]
                | apply IHc; [exact Htl | intros id [Hr|Hrest]; apply Hsub0; [left; rewrite Hr, orb_true_r; reflexivity | right; exact Hrest]] ]] end);
      destruct Hsim as [le2' [Hsw2 Hag2]]; exists le2'; split; [eapply ClightBigstep.exec_Sswitch; [exact Hc2 | exact Hsa | exact Hsw2] |];
      destruct out0; simpl in *; try exact I; try exact Hag2;
      intros id Hid; apply Hag2; unfold la; rewrite Hid, !orb_true_r; reflexivity end.
  - (* CSLabel *)
    simpl in Hexec; inv Hexec.
Qed.

Theorem norm_tierb_cil_polish_sound : forall fe ge eenv ret_ty s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le2',
    ClightBigstep.exec_stmt fe ge eenv le m (cil_to_clight_stmt (norm_tierb_cil_polish ret_ty s)) tr le2' m' out.
Proof.
  intros fe ge eenv ret_ty s le m tr le' m' out Hx; unfold norm_tierb_cil_polish; set (dead := fun _ : ident => false).
  apply (proj1 (norm_reassoc_cil_sound fe ge eenv _ le m tr le' m' out)) in Hx.
  destruct (norm_inline_temp_cil_aux_sound fe ge eenv false ret_ty _ dead dead dead le le m tr le' m' out Hx (te_agree_on_refl _ _)) as [le1 [H1 _]].
  apply norm_bool_if_cil_sound in H1.
  apply (proj1 (norm_reassoc_cil_sound fe ge eenv _ le m tr le1 m' out)) in H1.
  destruct (norm_inline_temp_cil_aux_sound fe ge eenv true ret_ty _ dead dead dead le le m tr le1 m' out H1 (te_agree_on_refl _ _)) as [le2 [H2 _]].
  exists le2; apply (proj1 (norm_reassoc_cil_sound fe ge eenv _ le m tr le2 m' out)); exact H2.
Qed.

(* ========================================================================= *)
(* 7. Composed Round-2 Tier B entry points & end-to-end soundness            *)
(* ========================================================================= *)

Definition norm_cil_stmt_tierb2 (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  norm_tierb_cil_polish ret_ty (norm_cil_stmt_tierb ret_ty s).

Definition norm_clight_stmt_tierb2_core (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  norm_reassoc_clight
    (norm_tierb_const_if_clight
      (norm_tierb_if_fold_clight ret_ty
        (norm_nested_sc_clight
          (norm_tierb_const_if_clight
            (norm_preinc_clight
              (norm_stmt_tierb_expr_clight ret_ty s)))))).

Definition norm_clight_stmt_tierb2 (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  norm_clight_stmt_tierb2_core ret_ty
    (norm_strip_trailing_void_return_clight ret_ty
      (norm_clight_stmt_w26 ret_ty (norm_clight_body s))).

Definition norm_clight_stmt_tierb2_keep_ret (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  norm_clight_stmt_tierb2_core ret_ty
    (norm_clight_stmt_w26 ret_ty (norm_clight_body s)).

Definition norm_cil_function_tierb2 (cf : cil_function) : cil_function :=
  mk_cil_function (cf_id cf) (cf_return cf) (cf_params cf) (cf_vars cf)
    (norm_cil_stmt_tierb2 (cf_return cf) (cf_body cf)).

Definition norm_clight_function_tierb2 (kf : clight_function) : clight_function :=
  mk_clight_function (kf_id kf) (kf_return kf) (kf_params kf) (kf_vars kf) (kf_temps kf)
    (norm_clight_stmt_tierb2 (kf_return kf) (kf_body kf)).

Definition norm_cil_program_tierb2 (cp : cil_program) : cil_program :=
  mk_cil_program (cp_machdep cp) (cp_composites cp) (cp_globals cp)
    (map norm_cil_function_tierb2 (cp_functions cp)) (cp_main cp).

Theorem norm_cil_function_tierb2_sound : forall fe ge e cf le m t le' m' out vres,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (cf_body cf)) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (cf_return cf)) vres m' ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (cf_body (norm_cil_function_tierb2 cf))) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (cf_return cf)) vres m'.
Proof.
  intros fe ge e cf le m t le' m' out vres Hx Hres.
  destruct (norm_cil_function_tierb_sound fe ge e cf le m t le' m' out vres Hx Hres) as [l1 [o1 [H1 Hres1]]].
  destruct (norm_tierb_cil_polish_sound fe ge e (cf_return cf) _ le m t l1 m' o1 H1) as [l2 H2].
  exists l2, o1; split; [exact H2 | exact Hres1].
Qed.

Theorem norm_clight_function_tierb2_sound : forall fe ge e kf le m t le' m' out vres,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (kf_body (norm_clight_function_tierb2 kf))) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (kf_return kf)) vres m' ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (kf_body kf)) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (kf_return kf)) vres m'.
Proof.
  intros fe ge e kf le m t le' m' out vres Hx Hres.
  unfold norm_clight_function_tierb2 in Hx; cbn [kf_body] in Hx;
    unfold norm_clight_stmt_tierb2, norm_clight_stmt_tierb2_core in Hx.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t le' m' out)) in Hx.
  apply norm_tierb_const_if_clight_sound in Hx.
  destruct (norm_tierb_if_fold_clight_sound _ _ _ _ _ _ _ _ _ _ _ Hx) as [l0 Hx0].
  destruct (norm_nested_sc_clight_sound _ _ _ _ _ _ _ _ _ _ Hx0) as [l1 Hx1].
  apply norm_tierb_const_if_clight_sound in Hx1.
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

