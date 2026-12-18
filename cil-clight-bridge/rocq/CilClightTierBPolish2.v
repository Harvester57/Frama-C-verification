(** * CilClightTierBPolish2: Round-3 Tier B verified normalizers for CIL
      constant-condition / skip-if folding, Clight pointer-add commutativity
      (i + p -> p + i), and Clight array-plus-zero stripping (arr + 0 -> arr).

    Directly imports upstream coq-compcert.3.18 with zero manual mirrors,
    zero Admitted, and zero custom axioms. Pure and extractable to OCaml 5.5. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit
  CilClightPostInc CilClightNormalize CilClightExprNorm CilClightStmtNorm
  CilClightTierBNorm CilClightNestedSc CilClightPreInc CilClightTierBPolish.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. CIL constant-condition CSIf folding & empty CSIf _ CSSkip CSSkip drop  *)
(* ========================================================================= *)

Definition const_if_cil_branch (c : cil_expr) : option bool :=
  match c with
  | CEConstInt k (BTint BI32 sg false) =>
      if Z.eqb k 0 then Some false
      else if z_in_int_btype k (BTint BI32 sg false) then Some true
      else None
  | CEBinop BEq (CEConstInt a (BTint BI32 BSigned false))
                (CEConstInt b (BTint BI32 BSigned false))
                (BTint BI32 BSigned false) =>
      if z_in_int_btype a (BTint BI32 BSigned false) &&
         z_in_int_btype b (BTint BI32 BSigned false) then Some (Z.eqb a b)
      else None
  | CEBinop BNe (CEConstInt a (BTint BI32 BSigned false))
                (CEConstInt b (BTint BI32 BSigned false))
                (BTint BI32 BSigned false) =>
      if z_in_int_btype a (BTint BI32 BSigned false) &&
         z_in_int_btype b (BTint BI32 BSigned false) then Some (negb (Z.eqb a b))
      else None
  | _ => None
  end.

Definition mk_if_notbool_cil (c : cil_expr) (t f : cil_stmt) : cil_stmt :=
  match t, f with
  | CSSkip, CSSkip => CSSkip
  | _, _ =>
      match c with
      | CEUnop BNotbool c0 (BTint BI32 BSigned false) => CSIf c0 f t
      | _ => CSIf c t f
      end
  end.

Fixpoint norm_const_if_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq a b => CSSeq (norm_const_if_cil a) (norm_const_if_cil b)
  | CSIf c t f =>
      match const_if_cil_branch c with
      | Some true => norm_const_if_cil t
      | Some false => norm_const_if_cil f
      | None => mk_if_notbool_cil c (norm_const_if_cil t) (norm_const_if_cil f)
      end
  | CSLoop b inc => CSLoop (norm_const_if_cil b) (norm_const_if_cil inc)
  | CSSwitch c cs =>
      CSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_const_if_cil b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_const_if_cil b)
  | other => other
  end.

(* ========================================================================= *)
(* 2. Clight pointer-add commutativity (i + p -> p + i) & arr + 0 -> arr     *)
(* ========================================================================= *)

Definition is_int_or_long_nv (t : btype) : bool :=
  match t with
  | BTint _ _ false | BTlong _ false => true
  | _ => false
  end.

Definition is_ptr_or_arr_nv (t : btype) : bool :=
  match t with
  | BTpointer _ false | BTarray _ _ false => true
  | _ => false
  end.

Definition comm_ptr_add_expr (a b : clight_expr) (ty : btype) : clight_expr :=
  if is_int_or_long_nv (clight_typeof a) && is_ptr_or_arr_nv (clight_typeof b) then
    KEBinop BAdd b a ty
  else KEBinop BAdd a b ty.

Definition is_nonfn_nonvol (t : btype) : bool :=
  match t with
  | BTfunction _ _ => false
  | _ => negb (btype_volatile t)
  end.

Definition strip_arr_add0_one (e : clight_expr) : clight_expr :=
  match e with
  | KEBinop BAdd (KEVar arr (BTarray elem len false))
                 (KEConstInt v (BTint BI32 _ false))
                 (BTpointer elem' false) =>
      if Z.eqb v 0 && btype_eqb elem elem' && is_nonfn_nonvol elem then
        KEVar arr (BTarray elem len false)
      else e
  | _ => e
  end.

Definition strip_ptr_u64_cast (e : clight_expr) : clight_expr :=
  match e with
  | KECast inner (BTlong BUnsigned false) =>
      if is_ptr_or_arr_nv (clight_typeof inner) then inner else e
  | _ => e
  end.

Fixpoint norm_ptr_add_lval_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEDeref a ty => KEDeref (norm_ptr_add_lval_clight a) ty
  | KEAddrof a ty => KEAddrof (norm_ptr_add_lval_clight a) ty
  | KEField a fid ty => KEField (norm_ptr_add_rval_clight a) fid ty
  | KEUnop op a ty => KEUnop op (norm_ptr_add_rval_clight a) ty
  | KEBinop BAdd a b ty =>
      comm_ptr_add_expr (norm_ptr_add_rval_clight a) (norm_ptr_add_rval_clight b) ty
  | KEBinop op a b ty =>
      KEBinop op (norm_ptr_add_rval_clight a) (norm_ptr_add_rval_clight b) ty
  | KECast a ty =>
      let a' := norm_ptr_add_rval_clight a in
      match ty with
      | BTpointer _ false => KECast (strip_ptr_u64_cast a') ty
      | _ => KECast a' ty
      end
  | other => other
  end
with norm_ptr_add_rval_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEDeref a ty => KEDeref (norm_ptr_add_lval_clight a) ty
  | KEAddrof a ty => KEAddrof (norm_ptr_add_lval_clight a) ty
  | KEField a fid ty => KEField (norm_ptr_add_rval_clight a) fid ty
  | KEUnop op a ty => KEUnop op (norm_ptr_add_rval_clight a) ty
  | KEBinop BAdd a b ty =>
      strip_arr_add0_one
        (comm_ptr_add_expr (norm_ptr_add_rval_clight a) (norm_ptr_add_rval_clight b) ty)
  | KEBinop op a b ty =>
      KEBinop op (norm_ptr_add_rval_clight a) (norm_ptr_add_rval_clight b) ty
  | KECast a ty =>
      let a' := norm_ptr_add_rval_clight a in
      match ty with
      | BTpointer _ false => KECast (strip_ptr_u64_cast a') ty
      | _ => KECast a' ty
      end
  | other => other
  end.

Fixpoint norm_ptr_add_clight_stmt (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv rhs =>
      let lv' := norm_ptr_add_lval_clight lv in
      let rhs' := norm_ptr_add_rval_clight rhs in
      let rhs'' := match clight_typeof lv with
                   | BTpointer _ false => strip_ptr_u64_cast rhs'
                   | _ => rhs'
                   end in
      KSAssign lv' rhs''
  | KSSet t rhs => KSSet t (norm_ptr_add_rval_clight rhs)
  | KSCall ret fn args =>
      KSCall ret (norm_ptr_add_rval_clight fn) (map norm_ptr_add_rval_clight args)
  | KSVolatileLoad ret addr ty =>
      KSVolatileLoad ret (norm_ptr_add_rval_clight addr) ty
  | KSVolatileStore addr rhs ty =>
      KSVolatileStore (norm_ptr_add_rval_clight addr) (norm_ptr_add_rval_clight rhs) ty
  | KSSeq a b => KSSeq (norm_ptr_add_clight_stmt a) (norm_ptr_add_clight_stmt b)
  | KSIf c t f =>
      match c with
      | KEUnop BNotbool c0 (BTint BI32 BSigned false) =>
          KSIf (norm_ptr_add_rval_clight c0)
               (norm_ptr_add_clight_stmt f) (norm_ptr_add_clight_stmt t)
      | _ =>
          KSIf (norm_ptr_add_rval_clight c)
               (norm_ptr_add_clight_stmt t) (norm_ptr_add_clight_stmt f)
      end
  | KSLoop b inc =>
      KSLoop (norm_ptr_add_clight_stmt b) (norm_ptr_add_clight_stmt inc)
  | KSReturn (Some e) => KSReturn (Some (norm_ptr_add_rval_clight e))
  | KSSwitch c cs =>
      KSSwitch (norm_ptr_add_rval_clight c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_ptr_add_clight_stmt b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_ptr_add_clight_stmt b)
  | other => other
  end.

(* ========================================================================= *)
(* 3. Soundness of norm_const_if_cil                                         *)
(* ========================================================================= *)

Lemma const_if_cil_branch_sound : forall ge eenv le m c b0 v b,
  const_if_cil_branch c = Some b0 ->
  Clight.eval_expr ge eenv le m (cil_to_clight_expr c) v ->
  Cop.bool_val v (Clight.typeof (cil_to_clight_expr c)) m = Some b ->
  b = b0.
Proof.
  intros ge eenv le m c b0 v b Hbr Hev Hbv.
  unfold const_if_cil_branch in Hbr.
  destruct c as [k ty| | | | | | | | |op a e2 ty| | | | | | |]; try discriminate.
  - destruct ty as [|[] sg []| | | | | | |]; try discriminate.
    inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    destruct (Z.eqb k 0) eqn:Hk0.
    + inv Hbr; apply Z.eqb_eq in Hk0; subst k; destruct sg; simpl in Hbv; inv Hbv; reflexivity.
    + destruct (z_in_int_btype k (BTint BI32 sg false)) eqn:Hin; [|discriminate]; inv Hbr.
      pose proof (z_in_i32_nonzero_bool sg k m Hk0 Hin) as Hbt.
      simpl in Hbv, Hbt; rewrite Hbt in Hbv; inv Hbv; reflexivity.
  - destruct op; try discriminate;
    destruct a as [va tya| | | | | | | | | | | | | | | |]; try discriminate;
    destruct e2 as [vb tyb| | | | | | | | | | | | | | | |]; try discriminate;
    destruct tya as [|[] [] []| | | | | | |]; try discriminate;
    destruct tyb as [|[] [] []| | | | | | |]; try discriminate;
    destruct ty as [|[] [] []| | | | | | |]; try discriminate;
    destruct (z_in_int_btype va (BTint BI32 BSigned false) && z_in_int_btype vb (BTint BI32 BSigned false)) eqn:Hin; try discriminate;
    apply andb_true_iff in Hin as [Hina Hinb]; inv Hbr;
    (inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
     lazymatch goal with
     | H1 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _,
       H2 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _,
       Hs : Cop.sem_binary_operation _ _ _ _ _ _ m = Some v |- _ =>
       inv H1; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
       inv H2; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
       cbn [Clight.typeof to_ctype to_intsize to_signedness to_attr to_clight_binop] in Hs;
       destruct (Z.eqb va vb) eqn:Eab;
       (rewrite (proj1 (sem_cmp_i32s_eq_ne _ _ _ _ _ Hina Hinb Eab)) in Hs ||
        rewrite (proj2 (sem_cmp_i32s_eq_ne _ _ _ _ _ Hina Hinb Eab)) in Hs);
       inv Hs; simpl in Hbv; inv Hbv; reflexivity end).
Qed.

Lemma mk_if_notbool_cil_sound : forall fe ge eenv c t f le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (cil_to_clight_stmt (CSIf c t f)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge eenv le m (cil_to_clight_stmt (mk_if_notbool_cil c t f)) tr le' m' out.
Proof.
  intros fe ge eenv c t f le m tr le' m' out Hx; unfold mk_if_notbool_cil.
  assert (Hflip : ClightBigstep.exec_stmt fe ge eenv le m
    (cil_to_clight_stmt (match c with CEUnop BNotbool c0 (BTint BI32 BSigned false) => CSIf c0 f t | _ => CSIf c t f end))
    tr le' m' out).
  { destruct c as [| | | | | | | |op c0 ty| | | | | | | |]; try exact Hx.
    destruct op; try exact Hx; destruct ty as [|[] [] []| | | | | | |]; try exact Hx.
    simpl in Hx; inv Hx; lazymatch goal with
    | Hev : Clight.eval_expr _ _ _ _ (Clight.Eunop Cop.Onotbool _ _) ?v,
      Hbv : Cop.bool_val ?v _ m = Some ?b,
      Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ tr le' m' out |- _ =>
      inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      lazymatch goal with Hev0 : Clight.eval_expr _ _ _ _ (cil_to_clight_expr c0) ?v0,
        Hun : Cop.sem_unary_operation Cop.Onotbool ?v0 _ m = Some v |- _ =>
        unfold Cop.sem_unary_operation, Cop.sem_notbool in Hun;
        destruct (Cop.bool_val v0 (Clight.typeof (cil_to_clight_expr c0)) m) as [b0|] eqn:Hb0; [|discriminate];
        inv Hun; destruct b0; simpl in Hbv; inv Hbv;
        [ eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hev0 | exact Hb0 | exact Hbr]
        | eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hev0 | exact Hb0 | exact Hbr] ] end end. }
  destruct t; try exact Hflip; destruct f; try exact Hflip.
  simpl in Hx; inv Hx; destruct b; lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sskip _ _ _ _ |- _ => inv H; apply ClightBigstep.exec_Sskip end.
Qed.

Theorem norm_const_if_cil_sound : forall fe ge eenv s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge eenv le m (cil_to_clight_stmt (norm_const_if_cil s)) tr le' m' out.
Proof.
  intros fe ge eenv s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_const_if_cil] in *; try exact Hx.
  - inv Hx; [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
            | eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - inv Hx; lazymatch goal with
      | Hev : Clight.eval_expr _ _ _ _ (cil_to_clight_expr c) ?v,
        Hbv : Cop.bool_val ?v _ m = Some ?b,
        Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct (const_if_cil_branch c) as [[|]|] eqn:Ec;
        [ pose proof (const_if_cil_branch_sound _ _ _ _ _ _ _ _ Ec Hev Hbv) as ->; apply IHs1; exact Hbr
        | pose proof (const_if_cil_branch_sound _ _ _ _ _ _ _ _ Ec Hev Hbv) as ->; apply IHs2; exact Hbr
        | apply mk_if_notbool_cil_sound; destruct b;
          [ eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hev | exact Hbv | apply IHs1; exact Hbr]
          | eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hev | exact Hbv | apply IHs2; exact Hbr] ] ] end.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - inv Hx; econstructor; [eassumption | eassumption | ]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ ?cs |- _ => clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 4. Soundness of Clight pointer-add commutativity & arr + 0 -> arr         *)
(* ========================================================================= *)

Definition arr_ptr_ty_compat (t1 t2 : Ctypes.type) : Prop :=
  t1 = t2 \/ exists el len,
    (match el with Ctypes.Tfunction _ _ _ => False | _ => True end) /\
    t1 = Ctypes.Tpointer el Ctypes.noattr /\ t2 = Ctypes.Tarray el len Ctypes.noattr.

Lemma arr_ptr_ty_compat_refl : forall t, arr_ptr_ty_compat t t.
Proof. left; reflexivity. Qed.

Lemma arr_ptr_ty_compat_typeconv : forall t1 t2,
  arr_ptr_ty_compat t1 t2 -> Ctypes.typeconv t1 = Ctypes.typeconv t2.
Proof.
  intros t1 t2 [-> | [el [len [_ [-> ->]]]]]; reflexivity.
Qed.

Lemma arr_ptr_ty_compat_classify_bool : forall t1 t2,
  arr_ptr_ty_compat t1 t2 -> Cop.classify_bool t1 = Cop.classify_bool t2.
Proof.
  intros t1 t2 [-> | [el [len [_ [-> ->]]]]]; reflexivity.
Qed.

Lemma arr_ptr_ty_compat_bool_val : forall v t1 t2 m,
  arr_ptr_ty_compat t1 t2 -> Cop.bool_val v t1 m = Cop.bool_val v t2 m.
Proof.
  intros v t1 t2 m H; unfold Cop.bool_val; rewrite (arr_ptr_ty_compat_classify_bool _ _ H); reflexivity.
Qed.

Lemma arr_ptr_ty_compat_classify_cast : forall t1 t2 dst,
  arr_ptr_ty_compat t1 t2 -> Cop.classify_cast t1 dst = Cop.classify_cast t2 dst.
Proof.
  intros t1 t2 dst [-> | [el [len [_ [-> ->]]]]]; [reflexivity|].
  destruct dst as [|[] [] ?|? ?|[] ?|? ?|? ? ?|? ?|? ?|? ?]; reflexivity.
Qed.

Lemma arr_ptr_ty_compat_sem_cast : forall v t1 t2 dst m,
  arr_ptr_ty_compat t1 t2 -> Cop.sem_cast v t1 dst m = Cop.sem_cast v t2 dst m.
Proof.
  intros v t1 t2 dst m H; unfold Cop.sem_cast; rewrite (arr_ptr_ty_compat_classify_cast _ _ dst H); reflexivity.
Qed.

Lemma arr_ptr_ty_compat_sem_unop : forall op v t1 t2 m,
  arr_ptr_ty_compat t1 t2 ->
  Cop.sem_unary_operation op v t1 m = Cop.sem_unary_operation op v t2 m.
Proof.
  intros op v t1 t2 m [-> | [el [len [Hnf [-> ->]]]]]; [reflexivity|].
  destruct op; simpl; unfold Cop.sem_notbool, Cop.sem_neg, Cop.sem_notint, Cop.sem_absfloat;
    try reflexivity;
    rewrite (arr_ptr_ty_compat_bool_val v _ _ m (or_intror (ex_intro _ el (ex_intro _ len (conj Hnf (conj eq_refl eq_refl))))));
    reflexivity.
Qed.

Lemma arr_ptr_ty_compat_sem_binop : forall ce op v1 t1 t1' v2 t2 t2' m,
  arr_ptr_ty_compat t1 t1' ->
  arr_ptr_ty_compat t2 t2' ->
  Cop.sem_binary_operation ce op v1 t1 v2 t2 m =
  Cop.sem_binary_operation ce op v1 t1' v2 t2' m.
Proof.
  intros ce op v1 t1 t1' v2 t2 t2' m H1 H2.
  pose proof (arr_ptr_ty_compat_typeconv _ _ H1) as Hc1.
  pose proof (arr_ptr_ty_compat_typeconv _ _ H2) as Hc2.
  destruct op; simpl;
    try (unfold Cop.sem_add, Cop.classify_add; rewrite Hc1, Hc2;
         destruct H1 as [-> | [e1 [l1 [_ [-> ->]]]]], H2 as [-> | [e2 [l2 [_ [-> ->]]]]]; reflexivity);
    try (unfold Cop.sem_sub, Cop.classify_sub; rewrite Hc1, Hc2;
         destruct H1 as [-> | [e1 [l1 [_ [-> ->]]]]], H2 as [-> | [e2 [l2 [_ [-> ->]]]]]; reflexivity);
    try (unfold Cop.sem_cmp, Cop.classify_cmp; rewrite Hc1, Hc2;
         destruct H1 as [-> | [e1 [l1 [_ [-> ->]]]]], H2 as [-> | [e2 [l2 [_ [-> ->]]]]]; reflexivity);
    try (destruct H1 as [-> | [e1 [l1 [_ [-> ->]]]]], H2 as [-> | [e2 [l2 [_ [-> ->]]]]]; reflexivity).
Qed.

Lemma arr_ptr_ty_compat_sem_switch_arg : forall v t1 t2,
  arr_ptr_ty_compat t1 t2 ->
  Cop.sem_switch_arg v t1 = Cop.sem_switch_arg v t2.
Proof.
  intros v t1 t2 [-> | [el [len [_ [-> ->]]]]]; reflexivity.
Qed.

Lemma arr_ptr_ty_compat_classify_fun : forall t1 t2,
  arr_ptr_ty_compat t1 t2 ->
  Cop.classify_fun t1 = Cop.classify_fun t2.
Proof.
  intros t1 t2 [-> | [el [len [Hnf [-> ->]]]]]; [reflexivity|].
  destruct el; try contradiction; reflexivity.
Qed.

Lemma sem_add_int_ptr_comm : forall ce ti tp v1 v2 m,
  is_int_or_long_nv ti = true ->
  is_ptr_or_arr_nv tp = true ->
  Cop.sem_add ce v2 (to_ctype tp) v1 (to_ctype ti) m =
  Cop.sem_add ce v1 (to_ctype ti) v2 (to_ctype tp) m.
Proof.
  intros ce ti tp v1 v2 m Hi Hp.
  destruct ti as [|[] [] []|[] []| | | | | |]; simpl in Hi; try discriminate;
    destruct tp as [| | | |el []|el len []| | |]; simpl in Hp; try discriminate;
    unfold Cop.sem_add, Cop.classify_add, Ctypes.typeconv; reflexivity.
Qed.

Lemma strip_arr_add0_one_sound : forall ge eenv le m e v,
  Clight.eval_expr ge eenv le m (to_clight_expr (strip_arr_add0_one e)) v ->
  Clight.eval_expr ge eenv le m (to_clight_expr e) v /\
  arr_ptr_ty_compat (to_ctype (clight_typeof e)) (to_ctype (clight_typeof (strip_arr_add0_one e))).
Proof.
  intros ge eenv le m e v Hev; unfold strip_arr_add0_one in *.
  destruct e as [| | | | | | | | |op a b ty| | | |]; try (split; [exact Hev | apply arr_ptr_ty_compat_refl]).
  destruct op; try (split; [exact Hev | apply arr_ptr_ty_compat_refl]).
  destruct a as [| | | |arr tya| | | | | | | | |]; try (split; [exact Hev | apply arr_ptr_ty_compat_refl]).
  destruct tya as [| | | | |elem len []| | |]; try (split; [exact Hev | apply arr_ptr_ty_compat_refl]).
  destruct b as [vc tyb| | | | | | | | | | | | |]; try (split; [exact Hev | apply arr_ptr_ty_compat_refl]).
  destruct tyb as [|[] sg []| | | | | | |]; try (split; [exact Hev | apply arr_ptr_ty_compat_refl]).
  destruct ty as [| | | |elem' []| | | |]; try (split; [exact Hev | apply arr_ptr_ty_compat_refl]).
  destruct (Z.eqb vc 0 && btype_eqb elem elem' && is_nonfn_nonvol elem) eqn:Hg;
    [|split; [exact Hev | apply arr_ptr_ty_compat_refl]].
  repeat rewrite andb_true_iff in Hg; destruct Hg as [[Hvc Hel] Hnf].
  apply Z.eqb_eq in Hvc; apply btype_eqb_eq in Hel; subst vc elem'.
  split.
  - simpl in Hev; inv Hev; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hdr : Clight.deref_loc _ _ _ _ _ _ |- _ =>
      inv Hdr; simpl in *; try discriminate; try (now (exfalso; inv Hlv));
      simpl; eapply Clight.eval_Ebinop;
      [ eapply Clight.eval_Elvalue; [exact Hlv | simpl; apply Clight.deref_loc_reference; reflexivity]
      | apply Clight.eval_Econst_int
      | unfold Cop.sem_binary_operation, Cop.sem_add, Cop.classify_add, Ctypes.typeconv,
          Cop.sem_add_ptr_int; change Archi.ptr64 with true; simpl;
        destruct sg; simpl; unfold Ptrofs.of_ints, Ptrofs.of_intu;
        rewrite ?Int.signed_zero, ?Int.unsigned_zero;
        change (Ptrofs.repr 0) with Ptrofs.zero;
        rewrite Ptrofs.mul_zero, Ptrofs.add_zero; reflexivity ] end.
  - right; exists (to_ctype elem), len; split; [destruct elem; simpl in Hnf; try discriminate; exact I | split; reflexivity].
Qed.

Lemma strip_ptr_u64_cast_sound : forall ge eenv le m e pt v v',
  Clight.eval_expr ge eenv le m (to_clight_expr (strip_ptr_u64_cast e)) v ->
  Cop.sem_cast v (Clight.typeof (to_clight_expr (strip_ptr_u64_cast e))) (Ctypes.Tpointer pt Ctypes.noattr) m = Some v' ->
  exists v1,
    Clight.eval_expr ge eenv le m (to_clight_expr e) v1 /\
    Cop.sem_cast v1 (Clight.typeof (to_clight_expr e)) (Ctypes.Tpointer pt Ctypes.noattr) m = Some v'.
Proof.
  intros ge eenv le m e pt v v' Hev Hca; unfold strip_ptr_u64_cast in *.
  destruct e as [| | | | | | | | | |inner ty| | |]; try (exists v; split; assumption).
  destruct ty as [| |[] []| | | | | |]; try (exists v; split; assumption).
  destruct (is_ptr_or_arr_nv (clight_typeof inner)) eqn:Hp; [|exists v; split; assumption].
  rewrite to_clight_expr_typeof in Hca.
  assert (Hv : Cop.sem_cast v (to_ctype (clight_typeof inner)) (Ctypes.Tlong Unsigned Ctypes.noattr) m = Some v' /\
               Cop.sem_cast v' (Ctypes.Tlong Unsigned Ctypes.noattr) (Ctypes.Tpointer pt Ctypes.noattr) m = Some v').
  { destruct (clight_typeof inner) as [| | | |el []|el len []| | |]; simpl in Hp; try discriminate;
      unfold Cop.sem_cast, Cop.classify_cast in *; simpl in *;
      change Archi.ptr64 with true in *; destruct v; try discriminate; inv Hca; split; reflexivity. }
  destruct Hv as [Hc1 Hc2]; exists v'; split.
  - simpl; eapply Clight.eval_Ecast; [exact Hev | rewrite to_clight_expr_typeof; exact Hc1].
  - simpl; exact Hc2.
Qed.

Lemma norm_ptr_add_typeof : forall e,
  clight_typeof (norm_ptr_add_lval_clight e) = clight_typeof e /\
  arr_ptr_ty_compat (to_ctype (clight_typeof e)) (to_ctype (clight_typeof (norm_ptr_add_rval_clight e))).
Proof.
  induction e; simpl;
    try (split; [reflexivity | apply arr_ptr_ty_compat_refl]).
  - destruct op; [|split; [reflexivity | apply arr_ptr_ty_compat_refl] ..].
    split.
    + unfold comm_ptr_add_expr; destruct (is_int_or_long_nv _ && is_ptr_or_arr_nv _); reflexivity.
    + set (c := comm_ptr_add_expr (norm_ptr_add_rval_clight e1) (norm_ptr_add_rval_clight e2) ty).
      assert (Hc : clight_typeof c = ty)
        by (unfold c, comm_ptr_add_expr; destruct (is_int_or_long_nv _ && is_ptr_or_arr_nv _); reflexivity).
      unfold strip_arr_add0_one.
      destruct c as [| | | | | | | | |op0 a0 b0 ty0| | | |]; simpl in Hc; subst; try apply arr_ptr_ty_compat_refl.
      destruct op0; try apply arr_ptr_ty_compat_refl.
      destruct a0 as [| | | |arr tya| | | | | | | | |]; try apply arr_ptr_ty_compat_refl.
      destruct tya as [| | | | |elem len []| | |]; try apply arr_ptr_ty_compat_refl.
      destruct b0 as [vc tyb| | | | | | | | | | | | |]; try apply arr_ptr_ty_compat_refl.
      destruct tyb as [|[] sg []| | | | | | |]; try apply arr_ptr_ty_compat_refl.
      destruct ty as [| | | |elem' []| | | |]; try apply arr_ptr_ty_compat_refl.
      destruct (Z.eqb vc 0 && btype_eqb elem elem' && is_nonfn_nonvol elem) eqn:Hg;
        [|apply arr_ptr_ty_compat_refl].
      repeat rewrite andb_true_iff in Hg; destruct Hg as [[_ Hel] Hnf]; apply btype_eqb_eq in Hel; subst elem'.
      right; exists (to_ctype elem), len; split; [destruct elem; simpl in Hnf; try discriminate; exact I | split; reflexivity].
  - destruct ty as [| | | |pt []| | | |]; split; try reflexivity; apply arr_ptr_ty_compat_refl.
Qed.

Lemma norm_ptr_add_expr_sound_aux : forall ge eenv le m e,
  (forall v, Clight.eval_expr ge eenv le m (to_clight_expr (norm_ptr_add_rval_clight e)) v ->
             Clight.eval_expr ge eenv le m (to_clight_expr e) v) /\
  (forall v, Clight.eval_expr ge eenv le m (to_clight_expr (norm_ptr_add_lval_clight e)) v ->
             Clight.eval_expr ge eenv le m (to_clight_expr e) v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_ptr_add_lval_clight e)) loc ofs bf ->
                      Clight.eval_lvalue ge eenv le m (to_clight_expr e) loc ofs bf).
Proof.
  intros ge eenv le m e; induction e;
    try (repeat split; [intros val0 H; exact H | intros val0 H; exact H | intros loc ofs bf H; exact H]).
  - (* KEDeref *)
    destruct IHe as [_ [IHlr _]]; repeat split.
    + intros v H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hdr : Clight.deref_loc _ _ _ _ _ _ |- _ =>
        inv Hlv; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHlr; eassumption | exact Hdr] end.
    + intros v H; inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hdr : Clight.deref_loc _ _ _ _ _ _ |- _ =>
        inv Hlv; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHlr; eassumption | exact Hdr] end.
    + intros loc ofs bf H; inv H; eapply Clight.eval_Ederef; apply IHlr; eassumption.
  - (* KEAddrof *)
    destruct IHe as [_ [_ IHl]]; repeat split.
    + intros v H; inv H; [|match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end];
      eapply Clight.eval_Eaddrof; apply IHl; eassumption.
    + intros v H; inv H; [|match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end];
      eapply Clight.eval_Eaddrof; apply IHl; eassumption.
    + intros loc ofs bf H; inv H.
  - (* KEUnop *)
    destruct IHe as [IHr [_ _]].
    assert (Hu : forall v, Clight.eval_expr ge eenv le m (to_clight_expr (KEUnop op (norm_ptr_add_rval_clight e) ty)) v ->
      Clight.eval_expr ge eenv le m (to_clight_expr (KEUnop op e ty)) v).
    { intros v H; inv H; [|match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end].
      lazymatch goal with Hev : Clight.eval_expr _ _ _ _ _ ?v1, Hs : Cop.sem_unary_operation _ ?v1 _ m = Some v |- _ =>
        eapply Clight.eval_Eunop; [apply IHr; exact Hev |];
        rewrite !to_clight_expr_typeof in Hs |- *;
        rewrite (arr_ptr_ty_compat_sem_unop _ _ _ _ m (proj2 (norm_ptr_add_typeof e))); exact Hs end. }
    repeat split; [exact Hu | exact Hu | intros loc ofs bf H; inv H].
  - (* KEBinop *)
    destruct IHe1 as [IH1 [_ _]], IHe2 as [IH2 [_ _]].
    assert (Hbin : forall a' b' v,
      (forall v1, Clight.eval_expr ge eenv le m (to_clight_expr a') v1 -> Clight.eval_expr ge eenv le m (to_clight_expr e1) v1) ->
      (forall v2, Clight.eval_expr ge eenv le m (to_clight_expr b') v2 -> Clight.eval_expr ge eenv le m (to_clight_expr e2) v2) ->
      arr_ptr_ty_compat (to_ctype (clight_typeof e1)) (to_ctype (clight_typeof a')) ->
      arr_ptr_ty_compat (to_ctype (clight_typeof e2)) (to_ctype (clight_typeof b')) ->
      Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op a' b' ty)) v ->
      Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op e1 e2 ty)) v).
    { intros a' b' v Ha Hb Hta Htb Hx; inv Hx; [|match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end];
      lazymatch goal with H1 : Clight.eval_expr _ _ _ _ (to_clight_expr a') ?v1,
        H2 : Clight.eval_expr _ _ _ _ (to_clight_expr b') ?v2,
        Hs : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ m = Some v |- _ =>
        eapply Clight.eval_Ebinop; [apply Ha; exact H1 | apply Hb; exact H2 |];
        rewrite !to_clight_expr_typeof in Hs |- *;
        rewrite (arr_ptr_ty_compat_sem_binop _ _ _ _ _ _ _ _ m Hta Htb); exact Hs end. }
    assert (Hl_ev : forall v,
      Clight.eval_expr ge eenv le m (to_clight_expr (norm_ptr_add_lval_clight (KEBinop op e1 e2 ty))) v ->
      Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op e1 e2 ty)) v).
    { intros v H; simpl in H;
      destruct op; try (eapply Hbin; [exact IH1 | exact IH2 | exact (proj2 (norm_ptr_add_typeof e1)) | exact (proj2 (norm_ptr_add_typeof e2)) | exact H]).
      unfold comm_ptr_add_expr in H.
      destruct (is_int_or_long_nv (clight_typeof (norm_ptr_add_rval_clight e1)) &&
                is_ptr_or_arr_nv (clight_typeof (norm_ptr_add_rval_clight e2))) eqn:Hsw.
      + apply andb_true_iff in Hsw as [Hi Hp].
        inv H; [|match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end].
        lazymatch goal with H2 : Clight.eval_expr _ _ _ _ (to_clight_expr (norm_ptr_add_rval_clight e2)) ?v2,
          H1 : Clight.eval_expr _ _ _ _ (to_clight_expr (norm_ptr_add_rval_clight e1)) ?v1,
          Hs : Cop.sem_binary_operation _ Cop.Oadd ?v2 _ ?v1 _ m = Some v |- _ =>
          eapply Clight.eval_Ebinop; [apply IH1; exact H1 | apply IH2; exact H2 |];
          rewrite !to_clight_expr_typeof in Hs |- *;
          cbn [to_clight_binop Cop.sem_binary_operation] in Hs |- *;
          rewrite (sem_add_int_ptr_comm _ _ _ v1 v2 m Hi Hp) in Hs;
          change (Cop.sem_add ge v1 (to_ctype (clight_typeof e1)) v2 (to_ctype (clight_typeof e2)) m = Some v)
            with (Cop.sem_binary_operation ge Cop.Oadd v1 (to_ctype (clight_typeof e1)) v2 (to_ctype (clight_typeof e2)) m = Some v);
          rewrite (arr_ptr_ty_compat_sem_binop _ Cop.Oadd _ _ _ _ _ _ m (proj2 (norm_ptr_add_typeof e1)) (proj2 (norm_ptr_add_typeof e2)));
          exact Hs end.
      + eapply Hbin; [exact IH1 | exact IH2 | exact (proj2 (norm_ptr_add_typeof e1)) | exact (proj2 (norm_ptr_add_typeof e2)) | exact H]. }
    repeat split.
    + intros v H; destruct op; [|apply Hl_ev; exact H ..].
      simpl in H; destruct (strip_arr_add0_one_sound ge eenv le m _ v H) as [Hcomm _]; apply Hl_ev; exact Hcomm.
    + exact Hl_ev.
    + intros loc ofs bf H; simpl in H; destruct op;
        [unfold comm_ptr_add_expr in H; destruct (is_int_or_long_nv _ && is_ptr_or_arr_nv _); inv H | inv H ..].
  - (* KECast *)
    destruct IHe as [IHr [_ _]].
    assert (Hc_ev : forall v,
      Clight.eval_expr ge eenv le m
        (to_clight_expr (match ty with BTpointer _ false => KECast (strip_ptr_u64_cast (norm_ptr_add_rval_clight e)) ty | _ => KECast (norm_ptr_add_rval_clight e) ty end)) v ->
      Clight.eval_expr ge eenv le m (to_clight_expr (KECast e ty)) v).
    { intros v H; destruct ty as [| | | |pt []| | | |];
      try (inv H; [|match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end];
           lazymatch goal with Hev : Clight.eval_expr _ _ _ _ _ ?v1, Hc : Cop.sem_cast ?v1 _ _ m = Some v |- _ =>
             eapply Clight.eval_Ecast; [apply IHr; exact Hev |];
             rewrite !to_clight_expr_typeof in Hc |- *;
             rewrite (arr_ptr_ty_compat_sem_cast _ _ _ _ m (proj2 (norm_ptr_add_typeof e))); exact Hc end).
      inv H; [|match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end].
      lazymatch goal with Hev : Clight.eval_expr _ _ _ _ _ ?v1, Hc : Cop.sem_cast ?v1 _ _ m = Some v |- _ =>
        destruct (strip_ptr_u64_cast_sound ge eenv le m (norm_ptr_add_rval_clight e) (to_ctype pt) v1 v Hev Hc) as [v2 [Hev2 Hc2]];
        eapply Clight.eval_Ecast; [apply IHr; exact Hev2 |];
        rewrite !to_clight_expr_typeof in Hc2 |- *;
        rewrite (arr_ptr_ty_compat_sem_cast _ _ _ _ m (proj2 (norm_ptr_add_typeof e))); exact Hc2 end. }
    repeat split; [exact Hc_ev | exact Hc_ev | intros loc ofs bf H; destruct ty as [| | | |pt []| | | |]; inv H].
  - (* KEField *)
    destruct IHe as [IHr [_ _]].
    assert (Hlv_ok : forall loc ofs bf,
      Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_ptr_add_lval_clight (KEField e fid ty))) loc ofs bf ->
      Clight.eval_lvalue ge eenv le m (to_clight_expr (KEField e fid ty)) loc ofs bf).
    { intros loc ofs bf H; simpl in H; inv H;
      [ eapply Clight.eval_Efield_struct;
        [ apply IHr; eassumption
        | rewrite to_clight_expr_typeof in *; destruct (proj2 (norm_ptr_add_typeof e)) as [-> | [el [len [_ [_ Heq]]]]]; [eassumption | rewrite Heq in *; discriminate]
        | eassumption | eassumption ]
      | eapply Clight.eval_Efield_union;
        [ apply IHr; eassumption
        | rewrite to_clight_expr_typeof in *; destruct (proj2 (norm_ptr_add_typeof e)) as [-> | [el [len [_ [_ Heq]]]]]; [eassumption | rewrite Heq in *; discriminate]
        | eassumption | eassumption ] ]. }
    repeat split;
      [ intros v H; simpl in H; inv H; eapply Clight.eval_Elvalue; [apply Hlv_ok; eassumption | eassumption]
      | intros v H; simpl in H; inv H; eapply Clight.eval_Elvalue; [apply Hlv_ok; eassumption | eassumption]
      | exact Hlv_ok ].
Qed.

Lemma norm_ptr_add_expr_sound : forall ge eenv le m e,
  (forall v, Clight.eval_expr ge eenv le m (to_clight_expr (norm_ptr_add_rval_clight e)) v ->
             Clight.eval_expr ge eenv le m (to_clight_expr e) v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_ptr_add_lval_clight e)) loc ofs bf ->
                      Clight.eval_lvalue ge eenv le m (to_clight_expr e) loc ofs bf).
Proof.
  intros ge eenv le m e; destruct (norm_ptr_add_expr_sound_aux ge eenv le m e) as [H1 [_ H3]]; split; [exact H1 | exact H3].
Qed.

Lemma norm_ptr_add_eval_exprlist_sound : forall ge eenv le m args tys vargs,
  Clight.eval_exprlist ge eenv le m (map to_clight_expr (map norm_ptr_add_rval_clight args)) tys vargs ->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr args) tys vargs.
Proof.
  intros ge eenv le m args; induction args as [|a tl IH]; intros tys vargs H; simpl in H; inv H.
  - constructor.
  - econstructor.
    + apply (proj1 (norm_ptr_add_expr_sound ge eenv le m a)); eassumption.
    + rewrite !to_clight_expr_typeof in *.
      rewrite (arr_ptr_ty_compat_sem_cast _ _ _ _ m (proj2 (norm_ptr_add_typeof a))); eassumption.
    + apply IH; eassumption.
Qed.

Definition out_arr_ptr_compat (o1 o2 : ClightBigstep.outcome) : Prop :=
  match o1, o2 with
  | Out_normal, Out_normal => True
  | Out_break, Out_break => True
  | Out_continue, Out_continue => True
  | Out_return None, Out_return None => True
  | Out_return (Some (v1, t1)), Out_return (Some (v2, t2)) =>
      v1 = v2 /\ arr_ptr_ty_compat t2 t1
  | _, _ => False
  end.

Lemma out_arr_ptr_compat_refl : forall o, out_arr_ptr_compat o o.
Proof. intros [| | |[[v t]|]]; simpl; auto; split; [reflexivity | left; reflexivity]. Qed.

Lemma out_arr_ptr_compat_result_value : forall o1 o2 ty vres m,
  out_arr_ptr_compat o1 o2 ->
  (ClightBigstep.outcome_result_value o1 ty vres m <->
   ClightBigstep.outcome_result_value o2 ty vres m).
Proof.
  intros [| | |[[v1 t1]|]] [| | |[[v2 t2]|]] ty vres m H; simpl in H; try contradiction;
    try (split; exact (fun X => X)).
  destruct H as [<- Hc]; split; intro Hr; inv Hr; constructor; try assumption;
    [ rewrite (arr_ptr_ty_compat_sem_cast _ _ _ _ m Hc)
    | rewrite <- (arr_ptr_ty_compat_sem_cast _ _ _ _ m Hc) ]; eassumption.
Qed.

Lemma norm_ptr_add_clight_stmt_aux : forall fe ge eenv s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (norm_ptr_add_clight_stmt s)) tr le' m' out ->
  exists out',
    ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le' m' out' /\
    out_arr_ptr_compat out out'.
Proof.
  intros fe ge eenv s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_ptr_add_clight_stmt] in Hx;
    try (exists out; split; [exact Hx | apply out_arr_ptr_compat_refl]).
  - (* KSAssign *)
    destruct (clight_typeof l) as [| | | |pt []| | | |] eqn:Htl;
      try (simpl in Hx; inv Hx; exists Out_normal; split; [|exact I];
           eapply ClightBigstep.exec_Sassign;
           [ apply (proj2 (norm_ptr_add_expr_sound ge eenv _ _ l)); eassumption
           | apply (proj1 (norm_ptr_add_expr_sound ge eenv _ _ r)); eassumption
           | rewrite !to_clight_expr_typeof, (proj1 (norm_ptr_add_typeof l)) in *;
             rewrite (arr_ptr_ty_compat_sem_cast _ _ _ _ _ (proj2 (norm_ptr_add_typeof r))); eassumption
           | rewrite !to_clight_expr_typeof, (proj1 (norm_ptr_add_typeof l)) in *; eassumption ]).
    simpl in Hx; inv Hx; exists Out_normal; split; [|exact I].
    lazymatch goal with
    | Hlv : Clight.eval_lvalue _ _ _ _ _ ?loc ?ofs ?bf,
      Hev : Clight.eval_expr _ _ _ _ _ ?v1,
      Hca : Cop.sem_cast ?v1 _ _ _ = Some ?v,
      Haa : Clight.assign_loc _ _ _ ?loc ?ofs ?bf ?v m' |- _ =>
      rewrite (to_clight_expr_typeof (norm_ptr_add_lval_clight l)), (proj1 (norm_ptr_add_typeof l)), Htl in Hca;
      destruct (strip_ptr_u64_cast_sound ge eenv _ _ (norm_ptr_add_rval_clight r) (to_ctype pt) v1 v Hev Hca) as [v_raw [Hev2 Hc2]];
      eapply ClightBigstep.exec_Sassign;
      [ apply (proj2 (norm_ptr_add_expr_sound ge eenv _ _ l)); exact Hlv
      | apply (proj1 (norm_ptr_add_expr_sound ge eenv _ _ r)); exact Hev2
      | rewrite !to_clight_expr_typeof in Hc2; rewrite !to_clight_expr_typeof, Htl;
        rewrite (arr_ptr_ty_compat_sem_cast _ _ _ _ _ (proj2 (norm_ptr_add_typeof r))); exact Hc2
      | rewrite !to_clight_expr_typeof, (proj1 (norm_ptr_add_typeof l)) in *; exact Haa ] end.
  - (* KSSet *)
    simpl in Hx; inv Hx; exists Out_normal; split; [|exact I].
    eapply ClightBigstep.exec_Sset; apply (proj1 (norm_ptr_add_expr_sound ge eenv _ _ r)); eassumption.
  - (* KSCall *)
    simpl in Hx; inv Hx; exists Out_normal; split; [|exact I].
    eapply ClightBigstep.exec_Scall.
    + rewrite !to_clight_expr_typeof in *; rewrite (arr_ptr_ty_compat_classify_fun _ _ (proj2 (norm_ptr_add_typeof _))); eassumption.
    + eapply (proj1 (norm_ptr_add_expr_sound ge eenv _ _ _)); eassumption.
    + apply norm_ptr_add_eval_exprlist_sound; eassumption.
    + eassumption.
    + eassumption.
    + eassumption.
  - (* KSVolatileLoad *)
    simpl in Hx; inv Hx; exists Out_normal; split; [|exact I].
    eapply ClightBigstep.exec_Sbuiltin; [|eassumption].
    lazymatch goal with H : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv H; econstructor;
      [ eapply (proj1 (norm_ptr_add_expr_sound ge eenv _ _ _)); eassumption
      | rewrite !to_clight_expr_typeof in *; rewrite (arr_ptr_ty_compat_sem_cast _ _ _ _ _ (proj2 (norm_ptr_add_typeof _))); eassumption
      | match goal with H2 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H2; constructor end ] end.
  - (* KSVolatileStore *)
    simpl in Hx; inv Hx; exists Out_normal; split; [|exact I].
    eapply ClightBigstep.exec_Sbuiltin; [|eassumption].
    lazymatch goal with H : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv H; econstructor;
      [ eapply (proj1 (norm_ptr_add_expr_sound ge eenv _ _ _)); eassumption
      | rewrite !to_clight_expr_typeof in *; rewrite (arr_ptr_ty_compat_sem_cast _ _ _ _ _ (proj2 (norm_ptr_add_typeof _))); eassumption
      | match goal with H2 : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ =>
          inv H2; econstructor;
          [ eapply (proj1 (norm_ptr_add_expr_sound ge eenv _ _ _)); eassumption
          | rewrite !to_clight_expr_typeof in *; rewrite (arr_ptr_ty_compat_sem_cast _ _ _ _ _ (proj2 (norm_ptr_add_typeof _))); eassumption
          | match goal with H3 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv H3; constructor end ] end ] end.
  - (* KSSeq *)
    simpl in Hx; inv Hx.
    + destruct (IHs1 _ _ _ _ _ _ ltac:(eassumption)) as [o1 [H1 Ho1]].
      destruct o1; simpl in Ho1; try contradiction.
      destruct (IHs2 _ _ _ _ _ _ ltac:(eassumption)) as [o2 [H2 Ho2]].
      exists o2; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Ho2].
    + destruct (IHs1 _ _ _ _ _ _ ltac:(eassumption)) as [o1 [H1 Ho1]].
      assert (Hne : o1 <> Out_normal) by (destruct out as [| | |[[v1 t1]|]], o1 as [| | |[[v2 t2]|]]; simpl in Ho1; try contradiction; try congruence; discriminate).
      exists o1; split; [eapply ClightBigstep.exec_Sseq_2; [exact H1 | exact Hne] | exact Ho1].
  - (* KSIf *)
    assert (Hstd : ClightBigstep.exec_stmt fe ge eenv le m
      (to_clight_stmt (KSIf (norm_ptr_add_rval_clight c) (norm_ptr_add_clight_stmt s1) (norm_ptr_add_clight_stmt s2))) tr le' m' out ->
      exists out', ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (KSIf c s1 s2)) tr le' m' out' /\ out_arr_ptr_compat out out').
    { intro Hx0; simpl in Hx0; inv Hx0; destruct b;
      [ destruct (IHs1 _ _ _ _ _ _ ltac:(eassumption)) as [o1 [H1 Ho1]];
        exists o1; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true);
          [ apply (proj1 (norm_ptr_add_expr_sound ge eenv _ _ c)); eassumption
          | rewrite !to_clight_expr_typeof in *; rewrite (arr_ptr_ty_compat_bool_val _ _ _ _ (proj2 (norm_ptr_add_typeof c))); eassumption
          | exact H1 ] | exact Ho1]
      | destruct (IHs2 _ _ _ _ _ _ ltac:(eassumption)) as [o2 [H2 Ho2]];
        exists o2; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false);
          [ apply (proj1 (norm_ptr_add_expr_sound ge eenv _ _ c)); eassumption
          | rewrite !to_clight_expr_typeof in *; rewrite (arr_ptr_ty_compat_bool_val _ _ _ _ (proj2 (norm_ptr_add_typeof c))); eassumption
          | exact H2 ] | exact Ho2] ]. }
    destruct c as [| | | | | | | |op c0 ty| | | | |]; try (apply Hstd; exact Hx).
    destruct op; try (apply Hstd; exact Hx); destruct ty as [|[] [] []| | | | | | |]; try (apply Hstd; exact Hx).
    simpl in Hx; inv Hx; lazymatch goal with
    | Hev : Clight.eval_expr _ _ _ _ (to_clight_expr (norm_ptr_add_rval_clight c0)) ?v,
      Hbv : Cop.bool_val ?v _ m = Some ?b,
      Hbr : ClightBigstep.exec_stmt _ _ _ _ _ _ tr le' m' out |- _ =>
      assert (Hev0 : Clight.eval_expr ge eenv le m (to_clight_expr c0) v)
        by (apply (proj1 (norm_ptr_add_expr_sound ge eenv _ _ c0)); exact Hev);
      assert (Hbv0 : Cop.bool_val v (Clight.typeof (to_clight_expr c0)) m = Some b)
        by (rewrite !to_clight_expr_typeof in Hbv |- *; rewrite (arr_ptr_ty_compat_bool_val _ _ _ _ (proj2 (norm_ptr_add_typeof c0))); exact Hbv);
      assert (Hevn : Clight.eval_expr ge eenv le m (Clight.Eunop Cop.Onotbool (to_clight_expr c0) (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr)) (Values.Val.of_bool (negb b)))
        by (eapply Clight.eval_Eunop; [exact Hev0 | unfold Cop.sem_unary_operation, Cop.sem_notbool; rewrite Hbv0; reflexivity]);
      destruct b;
      [ destruct (IHs2 _ _ _ _ _ _ Hbr) as [o2 [H2 Ho2]];
        exists o2; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hevn | reflexivity | exact H2] | exact Ho2]
      | destruct (IHs1 _ _ _ _ _ _ Hbr) as [o1 [H1 Ho1]];
        exists o1; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hevn | reflexivity | exact H1] | exact Ho1] ] end.
  - (* KSLoop *)
    simpl in Hx; remember (Clight.Sloop (to_clight_stmt (norm_ptr_add_clight_stmt s1)) (to_clight_stmt (norm_ptr_add_clight_stmt s2))) as lp eqn:Elp.
    clear - IHs1 IHs2 Hx Elp; revert IHs1 IHs2; induction Hx; intros Hsb Hsi; try discriminate; inv Elp.
    + destruct (Hsb _ _ _ _ _ _ Hx) as [o1' [H1' Ho1]].
      lazymatch goal with Hb : ClightBigstep.out_break_or_return _ _ |- _ =>
        inv Hb;
        [ destruct o1'; simpl in Ho1; try contradiction;
          exists Out_normal; split; [eapply ClightBigstep.exec_Sloop_stop1; [exact H1' | exact ClightBigstep.Out_break_or_return_B] | exact I]
        | destruct ov as [[v1 t1]|], o1' as [| | |[[v2 t2]|]]; simpl in Ho1; try contradiction;
          [ exists (Out_return (Some (v2, t2))); split; [eapply ClightBigstep.exec_Sloop_stop1; [exact H1' | apply ClightBigstep.Out_break_or_return_R] | exact Ho1]
          | exists (Out_return None); split; [eapply ClightBigstep.exec_Sloop_stop1; [exact H1' | apply ClightBigstep.Out_break_or_return_R] | exact I] ] ] end.
    + destruct (Hsb _ _ _ _ _ _ Hx1) as [o1' [H1' Ho1]].
      assert (Ho1_nc : ClightBigstep.out_normal_or_continue o1')
        by (lazymatch goal with Hn : ClightBigstep.out_normal_or_continue _ |- _ => inv Hn; destruct o1'; simpl in Ho1; try contradiction; constructor end).
      destruct (Hsi _ _ _ _ _ _ Hx2) as [o2' [H2' Ho2]].
      lazymatch goal with Hb : ClightBigstep.out_break_or_return _ _ |- _ =>
        inv Hb;
        [ destruct o2'; simpl in Ho2; try contradiction;
          exists Out_normal; split; [eapply ClightBigstep.exec_Sloop_stop2; [exact H1' | exact Ho1_nc | exact H2' | exact ClightBigstep.Out_break_or_return_B] | exact I]
        | destruct ov as [[v1 ty1]|], o2' as [| | |[[v2 ty2]|]]; simpl in Ho2; try contradiction;
          [ exists (Out_return (Some (v2, ty2))); split; [eapply ClightBigstep.exec_Sloop_stop2; [exact H1' | exact Ho1_nc | exact H2' | apply ClightBigstep.Out_break_or_return_R] | exact Ho2]
          | exists (Out_return None); split; [eapply ClightBigstep.exec_Sloop_stop2; [exact H1' | exact Ho1_nc | exact H2' | apply ClightBigstep.Out_break_or_return_R] | exact I] ] ] end.
    + destruct (Hsb _ _ _ _ _ _ Hx1) as [o1' [H1' Ho1]].
      assert (Ho1_nc : ClightBigstep.out_normal_or_continue o1')
        by (lazymatch goal with Hn : ClightBigstep.out_normal_or_continue _ |- _ => inv Hn; destruct o1'; simpl in Ho1; try contradiction; constructor end).
      destruct (Hsi _ _ _ _ _ _ Hx2) as [o2' [H2' Ho2]].
      destruct o2'; simpl in Ho2; try contradiction.
      destruct (IHHx3 eq_refl Hsb Hsi) as [o3' [H3' Ho3]].
      exists o3'; split; [eapply ClightBigstep.exec_Sloop_loop; [exact H1' | exact Ho1_nc | exact H2' | exact H3'] | exact Ho3].
  - (* KSSwitch *)
    simpl in Hx; inv Hx;
    lazymatch goal with Hev : Clight.eval_expr _ _ _ _ _ ?v, Hsa : Cop.sem_switch_arg ?v _ = Some ?n, Hsw : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ?out0 |- _ =>
      assert (Hls : forall sl1 sl2,
        ls_rel (fun b1 b2 => forall l0 m0 t0 l0' m0' o0,
          ClightBigstep.exec_stmt fe ge eenv l0 m0 b1 t0 l0' m0' o0 ->
          exists o0', ClightBigstep.exec_stmt fe ge eenv l0 m0 b2 t0 l0' m0' o0' /\ out_arr_ptr_compat o0 o0') sl1 sl2 ->
        forall l0 m0 t0 l0' m0' o0,
          ClightBigstep.exec_stmt fe ge eenv l0 m0 (Clight.seq_of_labeled_statement sl1) t0 l0' m0' o0 ->
          exists o0', ClightBigstep.exec_stmt fe ge eenv l0 m0 (Clight.seq_of_labeled_statement sl2) t0 l0' m0' o0' /\ out_arr_ptr_compat o0 o0')
        by (induction sl1 as [|k1 b1 t1 IH1]; destruct sl2 as [|k2 b2 t2]; simpl; intros Hr l0 m0 t0 l0' m0' o0 Hs; try contradiction;
            [ inv Hs; exists Out_normal; split; [apply ClightBigstep.exec_Sskip | exact I]
            | destruct Hr as [_ [Hb Ht]]; inv Hs;
              [ destruct (Hb _ _ _ _ _ _ ltac:(eassumption)) as [oa [Ha Hoa]];
                destruct oa; simpl in Hoa; try contradiction;
                destruct (IH1 _ Ht _ _ _ _ _ _ ltac:(eassumption)) as [ob [Hb' Hob]];
                exists ob; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hob]
              | destruct (Hb _ _ _ _ _ _ ltac:(eassumption)) as [oa [Ha Hoa]];
                assert (Hne : oa <> Out_normal) by (destruct o0 as [| | |[[v1 ty1]|]], oa as [| | |[[v2 ty2]|]]; simpl in Hoa; try contradiction; try congruence; discriminate);
                exists oa; split; [eapply ClightBigstep.exec_Sseq_2; [exact Ha | exact Hne] | exact Hoa] ] ]);
      assert (Hrel : ls_rel (fun b1 b2 => forall l0 m0 t0 l0' m0' o0,
        ClightBigstep.exec_stmt fe ge eenv l0 m0 b1 t0 l0' m0' o0 ->
        exists o0', ClightBigstep.exec_stmt fe ge eenv l0 m0 b2 t0 l0' m0' o0' /\ out_arr_ptr_compat o0 o0')
        ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end)
          ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_ptr_add_clight_stmt b) :: go tl end) cases))
        ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end) cases))
        by (clear - H; induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct H as [Hb Htl]; repeat split; [exact Hb | exact (IHc Htl)]]);
      destruct (Hls _ _ (select_switch_rel _ _ _ n Hrel) _ _ _ _ _ _ Hsw) as [out0' [Hsw' Ho0]];
      exists (ClightBigstep.outcome_switch out0'); split;
      [ eapply ClightBigstep.exec_Sswitch;
        [ apply (proj1 (norm_ptr_add_expr_sound ge eenv _ _ c)); exact Hev
        | rewrite !to_clight_expr_typeof in *; rewrite (arr_ptr_ty_compat_sem_switch_arg _ _ _ (proj2 (norm_ptr_add_typeof c))); exact Hsa
        | exact Hsw' ]
      | destruct out0 as [| | |[[v1 t1]|]], out0' as [| | |[[v2 t2]|]]; simpl in *; try contradiction; exact Ho0 || exact I ] end.
  - (* KSReturn *)
    destruct oe as [re|]; [|exists out; split; [exact Hx | apply out_arr_ptr_compat_refl]].
    simpl in Hx; inv Hx.
    exists (Out_return (Some (v, Clight.typeof (to_clight_expr re)))); split.
    + eapply ClightBigstep.exec_Sreturn_some; apply (proj1 (norm_ptr_add_expr_sound ge eenv _ _ re)); eassumption.
    + simpl; split; [reflexivity | rewrite !to_clight_expr_typeof; exact (proj2 (norm_ptr_add_typeof re))].
  - (* KSLabel *)
    inv Hx.
Qed.

Theorem norm_ptr_add_clight_stmt_sound : forall fe ge eenv ret_ty s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (norm_ptr_add_clight_stmt s)) tr le' m' out ->
  exists out',
    ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le' m' out' /\
    (forall vres m0,
       ClightBigstep.outcome_result_value out (to_ctype ret_ty) vres m0 <->
       ClightBigstep.outcome_result_value out' (to_ctype ret_ty) vres m0).
Proof.
  intros fe ge eenv ret_ty s le m tr le' m' out Hx.
  destruct (norm_ptr_add_clight_stmt_aux fe ge eenv s le m tr le' m' out Hx) as [out' [H' Ho]].
  exists out'; split; [exact H' | intros vres m0; apply out_arr_ptr_compat_result_value; exact Ho].
Qed.

(* ========================================================================= *)
(* 5. Clight boolean-temp KSIf mirror (`norm_bool_if_clight`)                *)
(* ========================================================================= *)

Fixpoint norm_bool_if_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSIf c (KSSet t1 (KEConstInt v1 (BTint BI32 BSigned false)))
           (KSSet t2 (KEConstInt v2 (BTint BI32 BSigned false))) =>
      if Z.eqb t1 t2 then
        if Z.eqb v1 0 && Z.eqb v2 1 then
          KSSet t1 (KEUnop BNotbool c (BTint BI32 BSigned false))
        else if Z.eqb v1 1 && Z.eqb v2 0 then
          KSSet t1 (KECast c (BTint BIBool BUnsigned false))
        else s
      else s
  | KSSeq a b => KSSeq (norm_bool_if_clight a) (norm_bool_if_clight b)
  | KSIf c t f => KSIf c (norm_bool_if_clight t) (norm_bool_if_clight f)
  | KSLoop b i => KSLoop (norm_bool_if_clight b) (norm_bool_if_clight i)
  | KSSwitch c cs =>
      KSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_bool_if_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_bool_if_clight b)
  | other => other
  end.

Lemma bool_val_of_sem_cast_to_bool : forall v ty m vr,
  Cop.sem_cast v ty (Ctypes.Tint Ctypes.IBool Ctypes.Unsigned Ctypes.noattr) m = Some vr ->
  exists b, Cop.bool_val v ty m = Some b /\
    vr = Values.Vint (if b then Integers.Int.one else Integers.Int.zero).
Proof.
  intros v ty m vr Hc; unfold Cop.sem_cast in Hc; unfold Cop.bool_val.
  destruct ty as [|[] [] ?|[] ?|[] ?|? ?|? ? ?|? ?|? ?|? ?];
    simpl in *; try discriminate; destruct v; simpl in *; try discriminate;
    try (inv Hc; eexists; split; [reflexivity | destruct (Integers.Int.eq _ _); reflexivity]);
    try (inv Hc; eexists; split; [reflexivity | destruct (Integers.Int64.eq _ _); reflexivity]);
    try (inv Hc; eexists; split; [reflexivity | destruct (Floats.Float.cmp _ _ _); reflexivity]);
    try (inv Hc; eexists; split; [reflexivity | destruct (Floats.Float32.cmp _ _ _); reflexivity]);
    try (destruct (Memory.Mem.weak_valid_pointer m b (Integers.Ptrofs.unsigned i)); inv Hc; exists true; split; reflexivity).
Qed.

Theorem norm_bool_if_clight_sound : forall fe ge eenv s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (norm_bool_if_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge eenv s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_bool_if_clight] in *; try exact Hx.
  - inv Hx; [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
            | eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - assert (Hrec : ClightBigstep.exec_stmt fe ge eenv le m
      (to_clight_stmt (KSIf c (norm_bool_if_clight s1) (norm_bool_if_clight s2))) tr le' m' out ->
      ClightBigstep.exec_stmt fe ge eenv le m (to_clight_stmt (KSIf c s1 s2)) tr le' m' out)
      by (intro H0; inv H0; destruct b; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [eassumption | eassumption | apply IHs1; eassumption]
                                        | eapply ClightBigstep.exec_Sifthenelse with (b := false); [eassumption | eassumption | apply IHs2; eassumption]]).
    destruct s1 as [| |t1 e1| | | | | | | | | | | | |]; try (apply Hrec; exact Hx).
    destruct e1 as [v1 ty1| | | | | | | | | | | | |]; try (apply Hrec; exact Hx).
    destruct ty1 as [|[] [] []| | | | | | |]; try (apply Hrec; exact Hx).
    destruct s2 as [| |t2 e2| | | | | | | | | | | | |]; try (apply Hrec; exact Hx).
    destruct e2 as [v2 ty2| | | | | | | | | | | | |]; try (apply Hrec; exact Hx).
    destruct ty2 as [|[] [] []| | | | | | |]; try (apply Hrec; exact Hx).
    destruct (Z.eqb t1 t2) eqn:Ht; [|exact Hx]; apply Z.eqb_eq in Ht; subst t2.
    destruct (Z.eqb v1 0 && Z.eqb v2 1) eqn:H01.
    + apply andb_true_iff in H01 as [Hv1 Hv2]; apply Z.eqb_eq in Hv1; apply Z.eqb_eq in Hv2; subst v1 v2.
      simpl in Hx; inv Hx; lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (Clight.Eunop Cop.Onotbool _ _) ?v |- _ =>
        inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        lazymatch goal with Hevc : Clight.eval_expr _ _ _ _ (to_clight_expr c) ?vc, Hun : Cop.sem_unary_operation Cop.Onotbool ?vc _ m' = Some v |- _ =>
          unfold Cop.sem_unary_operation, Cop.sem_notbool in Hun;
          destruct (Cop.bool_val vc (Clight.typeof (to_clight_expr c)) m') as [b|] eqn:Hb; [|discriminate];
          inv Hun; destruct b;
          [ eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hevc | exact Hb | eapply ClightBigstep.exec_Sset; constructor]
          | eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hevc | exact Hb | eapply ClightBigstep.exec_Sset; constructor] ] end end.
    + destruct (Z.eqb v1 1 && Z.eqb v2 0) eqn:H10; [|exact Hx].
      apply andb_true_iff in H10 as [Hv1 Hv2]; apply Z.eqb_eq in Hv1; apply Z.eqb_eq in Hv2; subst v1 v2.
      simpl in Hx; inv Hx; lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v |- _ =>
        inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        lazymatch goal with Hevc : Clight.eval_expr _ _ _ _ (to_clight_expr c) ?vc, Hca : Cop.sem_cast ?vc _ _ m' = Some v |- _ =>
          destruct (bool_val_of_sem_cast_to_bool _ _ _ _ Hca) as [b [Hb ->]];
          destruct b;
          [ eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hevc | exact Hb | eapply ClightBigstep.exec_Sset; constructor]
          | eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hevc | exact Hb | eapply ClightBigstep.exec_Sset; constructor] ] end end.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - inv Hx; econstructor; [eassumption | eassumption |]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ => clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 6. Composed Round-3 Tier B entry points & end-to-end soundness            *)
(* ========================================================================= *)

Definition norm_clight_expr_tierb3 (e : clight_expr) : clight_expr :=
  norm_ptr_add_rval_clight (norm_clight_expr_tierb e).

Definition norm_cil_stmt_tierb3 (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  norm_reassoc_cil
    (norm_const_if_cil
      (norm_tierb_cil_polish ret_ty
        (norm_reassoc_cil
          (norm_const_if_cil (norm_cil_stmt_tierb ret_ty s))))).

Definition norm_clight_stmt_tierb3_core (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  norm_bool_if_clight (norm_ptr_add_clight_stmt (norm_clight_stmt_tierb2_core ret_ty s)).

Definition norm_clight_stmt_tierb3 (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  norm_clight_stmt_tierb3_core ret_ty
    (norm_strip_trailing_void_return_clight ret_ty
      (norm_clight_stmt_w26 ret_ty (norm_clight_body s))).

Definition norm_clight_stmt_tierb3_keep_ret (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  norm_clight_stmt_tierb3_core ret_ty
    (norm_clight_stmt_w26 ret_ty (norm_clight_body s)).

Definition norm_cil_function_tierb3 (cf : cil_function) : cil_function :=
  mk_cil_function (cf_id cf) (cf_return cf) (cf_params cf) (cf_vars cf)
    (norm_cil_stmt_tierb3 (cf_return cf) (cf_body cf)).

Definition norm_clight_function_tierb3 (kf : clight_function) : clight_function :=
  mk_clight_function (kf_id kf) (kf_return kf) (kf_params kf) (kf_vars kf) (kf_temps kf)
    (norm_clight_stmt_tierb3 (kf_return kf) (kf_body kf)).

Definition norm_cil_program_tierb3 (cp : cil_program) : cil_program :=
  mk_cil_program (cp_machdep cp) (cp_composites cp) (cp_globals cp)
    (map norm_cil_function_tierb3 (cp_functions cp)) (cp_main cp).

Theorem norm_cil_function_tierb3_sound : forall fe ge e cf le m t le' m' out vres,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (cf_body cf)) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (cf_return cf)) vres m' ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (cf_body (norm_cil_function_tierb3 cf))) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (cf_return cf)) vres m'.
Proof.
  intros fe ge e cf le m t le' m' out vres Hx Hres.
  destruct (norm_cil_function_tierb_sound fe ge e cf le m t le' m' out vres Hx Hres) as [l1 [o1 [H1 Hres1]]].
  apply norm_const_if_cil_sound in H1.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l1 m' o1)) in H1.
  destruct (norm_tierb_cil_polish_sound fe ge e (cf_return cf) _ le m t l1 m' o1 H1) as [l2 H2].
  apply norm_const_if_cil_sound in H2.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l2 m' o1)) in H2.
  exists l2, o1; split; [exact H2 | exact Hres1].
Qed.

Theorem norm_clight_function_tierb3_sound : forall fe ge e kf le m t le' m' out vres,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (kf_body (norm_clight_function_tierb3 kf))) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (kf_return kf)) vres m' ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (kf_body kf)) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (kf_return kf)) vres m'.
Proof.
  intros fe ge e kf le m t le' m' out vres Hx Hres.
  unfold norm_clight_function_tierb3 in Hx; cbn [kf_body] in Hx;
    unfold norm_clight_stmt_tierb3, norm_clight_stmt_tierb3_core in Hx.
  apply norm_bool_if_clight_sound in Hx.
  destruct (norm_ptr_add_clight_stmt_sound fe ge e (kf_return kf) _ le m t le' m' out Hx) as [o1 [H1 Ho1]].
  assert (Hres1 : ClightBigstep.outcome_result_value o1 (to_ctype (kf_return kf)) vres m')
    by (apply (proj1 (Ho1 vres m')); exact Hres).
  exact (norm_clight_function_tierb2_sound fe ge e kf le m t le' m' o1 vres H1 Hres1).
Qed.

