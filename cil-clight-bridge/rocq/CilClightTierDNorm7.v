(** * CilClightTierDNorm7: Round-6 CompCert 3.18 ClightBigstep-proved
      Tier D normalizers:
      1. CIL `_Bool` constant integer assignment normalization
         (`norm_tierd_bool_const_assign_cil`, `saveload/bool.c`).
      2. CIL UAC redundant `(int)` cast stripping on narrow integer operands
         (`norm_tierd_uac_strip_int_cast_cil`, `freertos/tasks.c`,
         `papabench/gps_ubx.c`).
      3. Clight redundant self-set stripping (`norm_tierd_self_set_clight`,
         `chrony/sources.c`).
      4. CIL if-set temp-copy collapsing (`norm_tierd_if_set_copy_cil`,
         `chrony/sources.c`).

    All passes are unconditionally sound in CompCert 3.18 `ClightBigstep`
    with zero Admitted, zero custom axioms, and zero section-scoped variables. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit
  CilClightNormalize CilClightExprNorm CilClightStmtNorm CilClightTierCCfgInit
  ValidatorTierCCfgInitSound CilClightTierDNorm2 CilClightTierDNorm3
  CilClightTierDNorm5.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.
Ltac inv_eval H :=
  inv H;
  try match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end.

(* ========================================================================= *)
(* 1. CIL _Bool constant integer assignment normalization (`saveload/bool.c`) *)
(* ========================================================================= *)

Fixpoint norm_tierd_bool_const_assign_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv (CEConstInt v (BTint BI32 BSigned false)) =>
      if btype_eqb (cil_typeof (cil_lval_to_expr lv)) (BTint BIBool BUnsigned false) then
        CSAssign lv (CEConstInt (if const_int_is_zero v then 0 else 1) (BTint BIBool BUnsigned false))
      else s
  | CSSeq a b => CSSeq (norm_tierd_bool_const_assign_cil a) (norm_tierd_bool_const_assign_cil b)
  | CSIf c t f => CSIf c (norm_tierd_bool_const_assign_cil t) (norm_tierd_bool_const_assign_cil f)
  | CSLoop b i => CSLoop (norm_tierd_bool_const_assign_cil b) (norm_tierd_bool_const_assign_cil i)
  | CSSwitch c cs =>
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_bool_const_assign_cil b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierd_bool_const_assign_cil b)
  | other => other
  end.

Lemma sem_cast_i32_to_bool_const_any : forall v m,
  Cop.sem_cast (Vint (Int.repr v)) (to_ctype (BTint BI32 BSigned false))
    (to_ctype (BTint BIBool BUnsigned false)) m =
  Cop.sem_cast (Vint (Int.repr (if const_int_is_zero v then 0 else 1)))
    (to_ctype (BTint BIBool BUnsigned false))
    (to_ctype (BTint BIBool BUnsigned false)) m.
Proof.
  intros v m; unfold Cop.sem_cast, Cop.classify_cast, Cop.cast_int_int, const_int_is_zero; simpl.
  unfold Int.eq; rewrite Int.unsigned_repr_eq, Int.unsigned_zero; change Int.modulus with 4294967296.
  destruct (Z.eqb (v mod 4294967296) 0) eqn:Ez.
  - apply Z.eqb_eq in Ez; rewrite Ez; simpl; reflexivity.
  - apply Z.eqb_neq in Ez; destruct (zeq (v mod 4294967296) 0); [lia|]; simpl; reflexivity.
Qed.

Theorem norm_tierd_bool_const_assign_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierd_bool_const_assign_cil s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full; intros le m tr le' m' out Hx;
    cbn [norm_tierd_bool_const_assign_cil]; try exact Hx.
  - destruct r as [v [|[] [] [|]| | | | | | |]| | | | | | | | | | | | | | | |]; try exact Hx.
    destruct (btype_eqb (cil_typeof (cil_lval_to_expr lv)) (BTint BIBool BUnsigned false)) eqn:Eb; [|exact Hx].
    apply btype_eqb_eq in Eb.
    cbn [cil_to_clight_stmt cil_to_clight_expr] in Hx |- *; inv Hx.
    lazymatch goal with
    | Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _,
      Hev : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _,
      Hca : Cop.sem_cast _ _ _ _ = Some _,
      Has : Clight.assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Hev; [|match goal with Hx0 : Clight.eval_lvalue _ _ _ _ (Clight.Econst_int _ _) _ _ _ |- _ => inv Hx0 end];
      rewrite cil_to_clight_expr_typeof, Eb in Hca;
      eapply ClightBigstep.exec_Sassign;
        [exact Hlv | apply Clight.eval_Econst_int
        |rewrite cil_to_clight_expr_typeof, Eb; cbn [Clight.typeof]; rewrite <- sem_cast_i32_to_bool_const_any; exact Hca
        |exact Has] end.
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sifthenelse;
      [eassumption | eassumption | destruct b; [apply IHs1 | apply IHs2]; eassumption].
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption |];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 2. CIL UAC redundant (int) cast stripping on narrow integer operands      *)
(*    (`freertos/tasks.c`, `papabench/gps_ubx.c`)                            *)
(* ========================================================================= *)

Definition strip_narrow_int_cast_cil (e : cil_expr) : cil_expr :=
  match e with
  | CECast a0 (BTint BI32 BSigned false) =>
      if is_narrow_int_nv_btype (cil_typeof a0) then a0 else e
  | _ => e
  end.

Definition norm_uac_binop_cil (op : bbinop) (a b : cil_expr) (ty : btype) : cil_expr :=
  if binop_uses_uac op &&
     is_narrow_or_i32s_btype (cil_typeof a) &&
     is_narrow_or_i32s_btype (cil_typeof b) then
    CEBinop op (strip_narrow_int_cast_cil a) (strip_narrow_int_cast_cil b) ty
  else CEBinop op a b ty.

Fixpoint norm_tierd_uac_expr_cil (e : cil_expr) : cil_expr :=
  match e with
  | CEDeref a ty => CEDeref (norm_tierd_uac_expr_cil a) ty
  | CEAddrof a ty => CEAddrof (norm_tierd_uac_expr_cil a) ty
  | CEUnop op a ty => CEUnop op (norm_tierd_uac_expr_cil a) ty
  | CEBinop op a b ty => norm_uac_binop_cil op (norm_tierd_uac_expr_cil a) (norm_tierd_uac_expr_cil b) ty
  | CECast a ty => CECast (norm_tierd_uac_expr_cil a) ty
  | CEField a f ty => CEField (norm_tierd_uac_expr_cil a) f ty
  | CEBitfield a f ty => CEBitfield (norm_tierd_uac_expr_cil a) f ty
  | other => other
  end.

Fixpoint norm_tierd_uac_lval_cil (lv : cil_lval) : cil_lval :=
  match lv with
  | CLVar x ty => CLVar x ty
  | CLDeref a ty => CLDeref (norm_tierd_uac_expr_cil a) ty
  | CLField b f ty => CLField (norm_tierd_uac_lval_cil b) f ty
  | CLBitfield b f ty => CLBitfield (norm_tierd_uac_lval_cil b) f ty
  end.

Fixpoint norm_tierd_uac_strip_int_cast_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv rhs => CSAssign (norm_tierd_uac_lval_cil lv) (norm_tierd_uac_expr_cil rhs)
  | CSSetTemp t rhs => CSSetTemp t (norm_tierd_uac_expr_cil rhs)
  | CSCall r fn args => CSCall r (norm_tierd_uac_expr_cil fn) (map norm_tierd_uac_expr_cil args)
  | CSVolatileLoad r addr ty => CSVolatileLoad r (norm_tierd_uac_expr_cil addr) ty
  | CSVolatileStore addr rhs ty => CSVolatileStore (norm_tierd_uac_expr_cil addr) (norm_tierd_uac_expr_cil rhs) ty
  | CSSeq a b => CSSeq (norm_tierd_uac_strip_int_cast_cil a) (norm_tierd_uac_strip_int_cast_cil b)
  | CSIf c t f => CSIf (norm_tierd_uac_expr_cil c) (norm_tierd_uac_strip_int_cast_cil t) (norm_tierd_uac_strip_int_cast_cil f)
  | CSLoop b i => CSLoop (norm_tierd_uac_strip_int_cast_cil b) (norm_tierd_uac_strip_int_cast_cil i)
  | CSSwitch c cs =>
      CSSwitch (norm_tierd_uac_expr_cil c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_uac_strip_int_cast_cil b) :: go tl end) cs)
  | CSReturn oe => CSReturn (option_map norm_tierd_uac_expr_cil oe)
  | CSLabel l b => CSLabel l (norm_tierd_uac_strip_int_cast_cil b)
  | other => other
  end.

Lemma norm_tierd_uac_expr_cil_typeof : forall e,
  cil_typeof (norm_tierd_uac_expr_cil e) = cil_typeof e.
Proof.
  induction e; simpl; try reflexivity.
  unfold norm_uac_binop_cil; destruct (_ && _ && _); reflexivity.
Qed.

Lemma norm_tierd_uac_lval_to_expr : forall lv,
  cil_lval_to_expr (norm_tierd_uac_lval_cil lv) = norm_tierd_uac_expr_cil (cil_lval_to_expr lv).
Proof.
  induction lv; simpl; try reflexivity; rewrite IHlv; reflexivity.
Qed.

Lemma strip_narrow_int_cast_cil_eval : forall ge e le m a v,
  is_narrow_or_i32s_btype (cil_typeof a) = true ->
  Clight.eval_expr ge e le m (cil_to_clight_expr a) v ->
  exists v',
    Clight.eval_expr ge e le m (cil_to_clight_expr (strip_narrow_int_cast_cil a)) v' /\
    is_narrow_or_i32s_btype (cil_typeof (strip_narrow_int_cast_cil a)) = true /\
    Cop.sem_cast v' (to_ctype (cil_typeof (strip_narrow_int_cast_cil a))) (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m =
    Cop.sem_cast v (to_ctype (cil_typeof a)) (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m.
Proof.
  intros ge e le m a v Hn Hev.
  destruct a as [| | | | | | | | | |a0 ty0| | | | | |];
    try (cbn [strip_narrow_int_cast_cil]; exists v; split; [exact Hev | split; [exact Hn | reflexivity]]).
  destruct ty0 as [|[] [] [|]| | | | | | |];
    try (cbn [strip_narrow_int_cast_cil]; exists v; split; [exact Hev | split; [exact Hn | reflexivity]]).
  cbn [strip_narrow_int_cast_cil].
  destruct (is_narrow_int_nv_btype (cil_typeof a0)) eqn:Ha0;
    [|exists v; split; [exact Hev | split; [exact Hn | reflexivity]]].
  simpl in Hev; inv_eval Hev.
  lazymatch goal with
  | H0 : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a0) ?v0,
    Hc : Cop.sem_cast ?v0 _ _ m = Some v |- _ =>
    rewrite cil_to_clight_expr_typeof in Hc; unfold to_attr in Hc; change (Ctypes.mk_attr false None) with Ctypes.noattr in Hc;
    exists v0; split; [exact H0 | split; [destruct (cil_typeof a0) as [|[] ? ?| | | | | | |]; simpl in Ha0 |- *; try discriminate; reflexivity |]];
    cbn [cil_typeof to_ctype]; unfold to_attr; change (Ctypes.mk_attr false None) with Ctypes.noattr; rewrite Hc; symmetry;
    destruct (cil_typeof a0) as [|[] ? ?| | | | | | |]; simpl in Ha0; try discriminate;
    unfold Cop.sem_cast in Hc |- *; simpl in Hc |- *; destruct v0; simpl in Hc; try discriminate; inv Hc; reflexivity end.
Qed.

Lemma sem_binop_narrow_cast_fwd : forall cenv op v1 v1' v2 v2' t1 t1' t2 t2' m rv,
  binop_uses_uac op = true ->
  is_narrow_or_i32s_btype t1 = true ->
  is_narrow_or_i32s_btype t1' = true ->
  is_narrow_or_i32s_btype t2 = true ->
  is_narrow_or_i32s_btype t2' = true ->
  Cop.sem_cast v1' (to_ctype t1') (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m =
    Cop.sem_cast v1 (to_ctype t1) (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m ->
  Cop.sem_cast v2' (to_ctype t2') (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m =
    Cop.sem_cast v2 (to_ctype t2) (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m ->
  Cop.sem_binary_operation cenv (to_clight_binop op) v1 (to_ctype t1) v2 (to_ctype t2) m = Some rv ->
  Cop.sem_binary_operation cenv (to_clight_binop op) v1' (to_ctype t1') v2' (to_ctype t2') m = Some rv.
Proof.
  intros cenv op v1 v1' v2 v2' t1 t1' t2 t2' m rv Hu H1 H1' H2 H2' Hs1 Hs2 Hb.
  pose proof (typeconv_narrow_or_i32s t1 H1) as Hc1.
  pose proof (typeconv_narrow_or_i32s t1' H1') as Hc1'.
  pose proof (typeconv_narrow_or_i32s t2 H2) as Hc2.
  pose proof (typeconv_narrow_or_i32s t2' H2') as Hc2'.
  pose proof (classify_binarith_narrow_or_i32s t1 t2 H1 H2) as Hba.
  pose proof (classify_binarith_narrow_or_i32s t1' t2' H1' H2') as Hba'.
  destruct op; simpl in Hu; try discriminate;
    unfold Cop.sem_binary_operation in Hb |- *;
    unfold Cop.sem_add, Cop.classify_add, Cop.sem_sub, Cop.classify_sub,
           Cop.sem_mul, Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor,
           Cop.sem_cmp, Cop.classify_cmp in Hb |- *;
    try (rewrite Hc1, Hc2 in Hb; rewrite Hc1', Hc2'; simpl in Hb |- *);
    unfold Cop.sem_binarith in Hb |- *;
    rewrite Hba in Hb; rewrite Hba'; simpl in Hb |- *;
    rewrite Hs1, Hs2; exact Hb.
Qed.

Lemma norm_tierd_uac_expr_cil_sound : forall ge e le m ex,
  (forall v, Clight.eval_expr ge e le m (cil_to_clight_expr ex) v ->
             Clight.eval_expr ge e le m (cil_to_clight_expr (norm_tierd_uac_expr_cil ex)) v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge e le m (cil_to_clight_expr ex) loc ofs bf ->
                      Clight.eval_lvalue ge e le m (cil_to_clight_expr (norm_tierd_uac_expr_cil ex)) loc ofs bf).
Proof.
  intros ge e le m ex; induction ex; split; intros;
    try exact H; try (inv H; fail).
  - simpl in H |- *; inv H; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _ |- _ =>
      inv Hl; eapply Clight.eval_Elvalue; [apply Clight.eval_Ederef; apply (proj1 IHex); eassumption | exact H1] end.
  - simpl in H |- *; inv H; apply Clight.eval_Ederef; apply (proj1 IHex); eassumption.
  - simpl in H |- *; inv H; [|match goal with Hx : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv Hx end];
      constructor; apply (proj2 IHex); eassumption.
  - simpl in H |- *; inv_eval H; econstructor; [apply (proj1 IHex); eassumption | rewrite cil_to_clight_expr_typeof, norm_tierd_uac_expr_cil_typeof, <- cil_to_clight_expr_typeof; eassumption].
  - simpl in H |- *; inv_eval H; unfold norm_uac_binop_cil.
    destruct (binop_uses_uac op && is_narrow_or_i32s_btype (cil_typeof (norm_tierd_uac_expr_cil ex1)) &&
              is_narrow_or_i32s_btype (cil_typeof (norm_tierd_uac_expr_cil ex2))) eqn:Eg.
    + repeat rewrite andb_true_iff in Eg; destruct Eg as [[Hu H1] H2].
      pose proof (proj1 IHex1 _ ltac:(eassumption)) as He1.
      pose proof (proj1 IHex2 _ ltac:(eassumption)) as He2.
      destruct (strip_narrow_int_cast_cil_eval ge e le m _ _ H1 He1) as [v1' [He1' [H1' Hs1]]].
      destruct (strip_narrow_int_cast_cil_eval ge e le m _ _ H2 He2) as [v2' [He2' [H2' Hs2]]].
      eapply Clight.eval_Ebinop; [exact He1' | exact He2'|].
      repeat rewrite cil_to_clight_expr_typeof in *; rewrite norm_tierd_uac_expr_cil_typeof in H1, Hs1; rewrite norm_tierd_uac_expr_cil_typeof in H2, Hs2.
      eapply sem_binop_narrow_cast_fwd; [exact Hu | exact H1 | exact H1' | exact H2 | exact H2' | exact Hs1 | exact Hs2 | eassumption].
    + eapply Clight.eval_Ebinop; [apply (proj1 IHex1); eassumption | apply (proj1 IHex2); eassumption | repeat rewrite cil_to_clight_expr_typeof in *; rewrite !norm_tierd_uac_expr_cil_typeof; eassumption].
  - simpl in H |- *; inv_eval H; econstructor; [apply (proj1 IHex); eassumption | rewrite cil_to_clight_expr_typeof, norm_tierd_uac_expr_cil_typeof, <- cil_to_clight_expr_typeof; eassumption].
  - simpl in H |- *; inv H; eapply Clight.eval_Elvalue; [|exact H1];
      lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Efield _ _ _) _ _ _ |- _ =>
        inv Hl;
        [eapply Clight.eval_Efield_struct; [apply (proj1 IHex); eassumption | rewrite cil_to_clight_expr_typeof, norm_tierd_uac_expr_cil_typeof, <- cil_to_clight_expr_typeof; eassumption | eassumption | eassumption]
        |eapply Clight.eval_Efield_union; [apply (proj1 IHex); eassumption | rewrite cil_to_clight_expr_typeof, norm_tierd_uac_expr_cil_typeof, <- cil_to_clight_expr_typeof; eassumption | eassumption | eassumption]] end.
  - simpl in H |- *; inv H;
      [eapply Clight.eval_Efield_struct; [apply (proj1 IHex); eassumption | rewrite cil_to_clight_expr_typeof, norm_tierd_uac_expr_cil_typeof, <- cil_to_clight_expr_typeof; eassumption | eassumption | eassumption]
      |eapply Clight.eval_Efield_union; [apply (proj1 IHex); eassumption | rewrite cil_to_clight_expr_typeof, norm_tierd_uac_expr_cil_typeof, <- cil_to_clight_expr_typeof; eassumption | eassumption | eassumption]].
Qed.

Lemma eval_exprlist_uac_cil : forall ge e le m args tyargs vargs,
  Clight.eval_exprlist ge e le m (map cil_to_clight_expr args) tyargs vargs ->
  Clight.eval_exprlist ge e le m (map cil_to_clight_expr (map norm_tierd_uac_expr_cil args)) tyargs vargs.
Proof.
  intros ge e le m args; induction args as [|a atl IH]; intros tyargs vargs Hel; simpl in *; inv Hel; [constructor|].
  econstructor;
    [apply (proj1 (norm_tierd_uac_expr_cil_sound ge e le m a)); eassumption
    |rewrite cil_to_clight_expr_typeof, norm_tierd_uac_expr_cil_typeof, <- cil_to_clight_expr_typeof; eassumption
    |apply IH; eassumption].
Qed.

Theorem norm_tierd_uac_strip_int_cast_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierd_uac_strip_int_cast_cil s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full; intros le m tr le' m' out Hx;
    cbn [norm_tierd_uac_strip_int_cast_cil]; try exact Hx.
  - simpl in Hx |- *; inv Hx; rewrite norm_tierd_uac_lval_to_expr;
      eapply ClightBigstep.exec_Sassign;
        [apply (proj2 (norm_tierd_uac_expr_cil_sound ge e _ _ (cil_lval_to_expr lv))); eassumption
        |apply (proj1 (norm_tierd_uac_expr_cil_sound ge e _ _ r)); eassumption
        |repeat rewrite cil_to_clight_expr_typeof in *; rewrite !norm_tierd_uac_expr_cil_typeof; eassumption
        |repeat rewrite cil_to_clight_expr_typeof in *; rewrite !norm_tierd_uac_expr_cil_typeof; eassumption].
  - simpl in Hx |- *; inv Hx; constructor; apply (proj1 (norm_tierd_uac_expr_cil_sound ge e _ _ r)); eassumption.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Scall;
      [repeat rewrite cil_to_clight_expr_typeof in *; rewrite !norm_tierd_uac_expr_cil_typeof; eassumption
      |apply (proj1 (norm_tierd_uac_expr_cil_sound ge e _ _ f)); eassumption
      |apply eval_exprlist_uac_cil; eassumption
      |eassumption | eassumption | eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [change (cil_to_clight_expr (norm_tierd_uac_expr_cil a) :: nil) with (map cil_to_clight_expr (map norm_tierd_uac_expr_cil (a :: nil)));
       apply eval_exprlist_uac_cil; eassumption
      |eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [change (cil_to_clight_expr (norm_tierd_uac_expr_cil a) :: cil_to_clight_expr (norm_tierd_uac_expr_cil r) :: nil)
         with (map cil_to_clight_expr (map norm_tierd_uac_expr_cil (a :: r :: nil)));
       apply eval_exprlist_uac_cil; eassumption
      |eassumption].
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sifthenelse;
      [apply (proj1 (norm_tierd_uac_expr_cil_sound ge e _ _ c)); eassumption
      |repeat rewrite cil_to_clight_expr_typeof in *; rewrite !norm_tierd_uac_expr_cil_typeof; eassumption
      |destruct b; [apply IHs1 | apply IHs2]; eassumption].
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor;
      [apply (proj1 (norm_tierd_uac_expr_cil_sound ge e _ _ c)); eassumption
      |repeat rewrite cil_to_clight_expr_typeof in *; rewrite !norm_tierd_uac_expr_cil_typeof; eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - lazymatch goal with |- ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt (CSReturn (option_map _ ?oe))) _ _ _ _ =>
      destruct oe as [a|]; [|exact Hx]; simpl in Hx |- *; inv Hx;
      replace (Clight.typeof (cil_to_clight_expr a)) with (Clight.typeof (cil_to_clight_expr (norm_tierd_uac_expr_cil a)))
        by (rewrite !cil_to_clight_expr_typeof, norm_tierd_uac_expr_cil_typeof; reflexivity);
      eapply ClightBigstep.exec_Sreturn_some; apply (proj1 (norm_tierd_uac_expr_cil_sound ge e _ _ a)); eassumption end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 3. Clight redundant self-set stripping (`chrony/sources.c`)               *)
(*    `KSSet k e; KSSet k (KETemp k _)` -> `KSSet k e`                       *)
(* ========================================================================= *)

Fixpoint norm_tierd_self_set_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSSet k e) rest =>
      let rest' := norm_tierd_self_set_clight rest in
      match rest' with
      | KSSet k' (KETemp k'' _) =>
          if Pos.eqb (pos_of_z k) (pos_of_z k') && Pos.eqb (pos_of_z k) (pos_of_z k'') then
            KSSet k e
          else KSSeq (KSSet k e) rest'
      | KSSeq (KSSet k' (KETemp k'' _)) tl =>
          if Pos.eqb (pos_of_z k) (pos_of_z k') && Pos.eqb (pos_of_z k) (pos_of_z k'') then
            KSSeq (KSSet k e) tl
          else KSSeq (KSSet k e) rest'
      | _ => KSSeq (KSSet k e) rest'
      end
  | KSSeq a b => KSSeq (norm_tierd_self_set_clight a) (norm_tierd_self_set_clight b)
  | KSIf c t f => KSIf c (norm_tierd_self_set_clight t) (norm_tierd_self_set_clight f)
  | KSLoop b i => KSLoop (norm_tierd_self_set_clight b) (norm_tierd_self_set_clight i)
  | KSSwitch c cs =>
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_self_set_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_self_set_clight b)
  | other => other
  end.

Lemma norm_tierd_self_set_clight_sim : forall fe ge e s P,
  clight_te_sim fe ge e (norm_tierd_self_set_clight s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros P;
    cbn [norm_tierd_self_set_clight]; try apply clight_te_sim_id.
  - assert (Hgen : clight_te_sim fe ge e (KSSeq (norm_tierd_self_set_clight s1) (norm_tierd_self_set_clight s2)) (KSSeq s1 s2) P)
      by (apply clight_te_sim_seq; [apply IHs1 | apply IHs2]).
    destruct s1 as [| |k rhs| | | | | | | | | | | | |]; try exact Hgen.
    set (r' := norm_tierd_self_set_clight s2).
    assert (Hdef : clight_te_sim fe ge e (KSSeq (KSSet k rhs) r') (KSSeq (KSSet k rhs) s2) P)
      by (apply clight_te_sim_seq; [apply clight_te_sim_id | apply IHs2]).
    destruct r' as [| |k' e2| | | |t1 t2| | | | | | | | |] eqn:Er; try exact Hdef.
    + destruct e2 as [| | | | |k'' ty''| | | | | | | |]; try exact Hdef.
      destruct (Pos.eqb (pos_of_z k) (pos_of_z k') && Pos.eqb (pos_of_z k) (pos_of_z k'')) eqn:Eg; [|exact Hdef].
      apply andb_true_iff in Eg as [Hk1 Hk2]; apply Pos.eqb_eq in Hk1; apply Pos.eqb_eq in Hk2.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (clight_te_sim_id fe ge e (KSSet k rhs) P _ _ _ _ _ _ _ Hx Hag) as [le2a [Hs HagA]].
      simpl in Hs; inv Hs.
      set (le_s := Maps.PTree.set (pos_of_z k) v le2).
      assert (Hr0 : ClightBigstep.exec_stmt fe ge e le_s m' (to_clight_stmt (norm_tierd_self_set_clight s2)) E0
                      (Maps.PTree.set (pos_of_z k') v le_s) m' ClightBigstep.Out_normal)
        by (change (norm_tierd_self_set_clight s2) with r'; rewrite Er; simpl;
            eapply ClightBigstep.exec_Sset; apply Clight.eval_Etempvar; unfold le_s; rewrite <- Hk2, Maps.PTree.gss; reflexivity).
      destruct (IHs2 P _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]].
      exists le2'; split.
      * simpl; rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
          [eapply ClightBigstep.exec_Sset; eassumption | exact Hs2].
      * intros id Hid; rewrite (HagA id Hid), <- (Hag2 id Hid), <- Hk1; unfold le_s.
        destruct (Pos.eq_dec id (pos_of_z k)) as [->|Hne]; [rewrite !Maps.PTree.gss; reflexivity | rewrite !Maps.PTree.gso by exact Hne; reflexivity].
    + destruct t1 as [| |k' e2| | | | | | | | | | | | |]; try exact Hdef.
      destruct e2 as [| | | | |k'' ty''| | | | | | | |]; try exact Hdef.
      destruct (Pos.eqb (pos_of_z k) (pos_of_z k') && Pos.eqb (pos_of_z k) (pos_of_z k'')) eqn:Eg; [|exact Hdef].
      apply andb_true_iff in Eg as [Hk1 Hk2]; apply Pos.eqb_eq in Hk1; apply Pos.eqb_eq in Hk2.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (clight_te_sim_id fe ge e (KSSeq (KSSet k rhs) t2) P _ _ _ _ _ _ _ Hx Hag) as [le2a [HseqA HagA]].
      simpl in HseqA; inv HseqA;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with
      | Hs : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sset _ _) _ ?lm ?m1 ClightBigstep.Out_normal,
        Ht2 : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (to_clight_stmt t2) ?tt2 le2a m' out |- _ =>
        inv Hs;
        set (le_s := Maps.PTree.set (pos_of_z k) v le2) in *;
        assert (Hag_s : te_agree_on (fun _ => True) le_s (Maps.PTree.set (pos_of_z k') v le_s))
          by (intros id _; rewrite <- Hk1; unfold le_s;
              destruct (Pos.eq_dec id (pos_of_z k)) as [->|Hne]; [rewrite !Maps.PTree.gss; reflexivity | rewrite !Maps.PTree.gso by exact Hne; reflexivity]);
        destruct (exec_stmt_te_agree fe ge e t2 le_s (Maps.PTree.set (pos_of_z k') v le_s) _ tt2 le2a m' out Ht2
                    (fun _ => True) (fun _ _ => I) Hag_s) as [le_t [Ht2' Hag_t]];
        assert (Hr0 : ClightBigstep.exec_stmt fe ge e le_s _ (to_clight_stmt (norm_tierd_self_set_clight s2)) tt2 le_t m' out)
          by (change (norm_tierd_self_set_clight s2) with r'; rewrite Er; simpl;
              rewrite <- (E0_left tt2); eapply ClightBigstep.exec_Sseq_1;
                [eapply ClightBigstep.exec_Sset; apply Clight.eval_Etempvar; unfold le_s; rewrite <- Hk2, Maps.PTree.gss; reflexivity
                |exact Ht2']);
        destruct (IHs2 P _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]];
        exists le2'; split;
        [ simpl; rewrite <- (E0_left tt2); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; eassumption | exact Hs2]
        | intros id Hid; rewrite (HagA id Hid), (Hag_t id I); exact (Hag2 id Hid) ] end.
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2].
  - apply clight_te_sim_loop; [apply IHs1 | apply IHs2].
  - apply clight_te_sim_switch.
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      eapply clight_cases_all_mono; [|exact Hca]; intros b Hb; apply Hb end.
  - intros le1 le2 m tr le1' m' out Hx; simpl in Hx; inv Hx.
Qed.

Theorem norm_tierd_self_set_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_self_set_clight s)) tr le' m' out ->
  exists le0, ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le0 m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierd_self_set_clight_sim fe ge e s (fun _ => False) le le m tr le' m' out Hx (te_agree_on_refl _ _))
    as [le0 [H0 _]].
  exists le0; exact H0.
Qed.

(* ========================================================================= *)
(* 4. CIL if-set temp-copy collapsing (`chrony/sources.c`)                   *)
(*    `CSIf c (CSSetTemp k1 e1) (CSSetTemp k1 e2); CSSetTemp k2 (CETemp k1)` *)
(*    -> `CSIf c (CSSetTemp k2 e1) (CSSetTemp k2 e2)`                        *)
(* ========================================================================= *)

Fixpoint norm_tierd_if_set_copy_cil_aux (after : ident -> bool) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq (CSIf c (CSSetTemp k1 e1) (CSSetTemp k1' e2)) rest =>
      let rest' := norm_tierd_if_set_copy_cil_aux after rest in
      if Z.gtb k1 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') && negb (after (pos_of_z k1)) then
        match rest' with
        | CSSetTemp k2 (CETemp k1'' _) =>
            if Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1'') &&
               negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) then
              CSIf c (CSSetTemp k2 e1) (CSSetTemp k2 e2)
            else CSSeq (CSIf c (CSSetTemp k1 e1) (CSSetTemp k1' e2)) rest'
        | CSSeq (CSSetTemp k2 (CETemp k1'' _)) tl =>
            if Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1'') &&
               negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
               negb (cil_stmt_reads_id (pos_of_z k1) tl) then
              CSSeq (CSIf c (CSSetTemp k2 e1) (CSSetTemp k2 e2)) tl
            else CSSeq (CSIf c (CSSetTemp k1 e1) (CSSetTemp k1' e2)) rest'
        | _ => CSSeq (CSIf c (CSSetTemp k1 e1) (CSSetTemp k1' e2)) rest'
        end
      else CSSeq (CSIf c (CSSetTemp k1 e1) (CSSetTemp k1' e2)) rest'
  | CSSeq a b =>
      let b' := norm_tierd_if_set_copy_cil_aux after b in
      let la := fun id => cil_stmt_reads_id id b' || after id in
      CSSeq (norm_tierd_if_set_copy_cil_aux la a) b'
  | CSIf c t f =>
      CSIf c (norm_tierd_if_set_copy_cil_aux after t) (norm_tierd_if_set_copy_cil_aux after f)
  | CSLoop b i =>
      let la := fun id => cil_stmt_reads_id id b || cil_stmt_reads_id id i || after id in
      CSLoop (norm_tierd_if_set_copy_cil_aux la b) (norm_tierd_if_set_copy_cil_aux la i)
  | CSSwitch c cs =>
      let la := fun id => cil_cases_reads_id id cs || after id in
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_if_set_copy_cil_aux la b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierd_if_set_copy_cil_aux after b)
  | other => other
  end.

Definition norm_tierd_if_set_copy_cil (s : cil_stmt) : cil_stmt :=
  norm_tierd_if_set_copy_cil_aux (fun _ => false) s.

Lemma norm_tierd_if_set_copy_cil_aux_reads_sub : forall s after id,
  cil_stmt_reads_id id (norm_tierd_if_set_copy_cil_aux after s) = true ->
  cil_stmt_reads_id id s = true.
Proof.
  intros s; induction s using cil_stmt_ind_full; intros after id Hrd;
    cbn [norm_tierd_if_set_copy_cil_aux] in Hrd; try exact Hrd.
  - assert (Hseq : forall a b a' b',
      (cil_stmt_reads_id id a' = true -> cil_stmt_reads_id id a = true) ->
      (cil_stmt_reads_id id b' = true -> cil_stmt_reads_id id b = true) ->
      cil_stmt_reads_id id (CSSeq a' b') = true ->
      cil_stmt_reads_id id (CSSeq a b) = true)
      by (intros a b a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [Ha|Hb];
          [rewrite (H1 Ha); reflexivity | rewrite (H2 Hb), orb_true_r; reflexivity]).
    destruct s1 as [| | | | | | |c bt bf| | | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd).
    destruct bt as [| |k1 e1| | | | | | | | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd).
    destruct bf as [| |k1' e2| | | | | | | | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd).
    set (r' := norm_tierd_if_set_copy_cil_aux after s2) in *.
    assert (IHr' : cil_stmt_reads_id id r' = true -> cil_stmt_reads_id id s2 = true) by exact (IHs2 after id).
    destruct (Z.gtb k1 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') && negb (after (pos_of_z k1)));
      [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
    revert IHr' Hrd; generalize r'; intros r0 IHr' Hrd.
    destruct r0 as [| |k2 rhs| | | |t1 t2| | | | | | | | | |];
      try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    + destruct rhs as [| | | | |k1'' ty''| | | | | | | | | | |];
        try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1'') && negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)));
        [simpl in Hrd |- *; rewrite Hrd; reflexivity | exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
    + destruct t1 as [| |k2 rhs| | | | | | | | | | | | | |];
        try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct rhs as [| | | | |k1'' ty''| | | | | | | | | | |];
        try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1'') &&
                negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) && negb (cil_stmt_reads_id (pos_of_z k1) t2));
        [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
      simpl in Hrd |- *; apply orb_true_iff in Hrd as [Ha|Ht]; [rewrite Ha; reflexivity|].
      assert (Hr : cil_stmt_reads_id id (CSSeq (CSSetTemp k2 (CETemp k1'' ty'')) t2) = true)
        by (simpl; rewrite Ht, orb_true_r; reflexivity).
      rewrite (IHr' Hr), orb_true_r; reflexivity.
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [apply orb_true_iff in Hrd as [Hrd|Hrd]; [rewrite Hrd; reflexivity | rewrite (IHs1 _ _ Hrd), orb_true_r; reflexivity]
      |rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [rewrite (IHs1 _ _ Hrd); reflexivity | rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    apply orb_true_intro; right; match goal with Hca : cil_cases_all _ ?cs |- _ =>
      set (la := fun id1 => cil_cases_reads_id id1 cs || after id1) in Hcs; clearbody la;
      clear - Hca Hcs; induction cs as [|[k b] tl IHc]; simpl in *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [Hb0|Htl0];
        [rewrite (Hb la id Hb0); reflexivity | rewrite (IHc Htl Htl0), orb_true_r; reflexivity] end.
  - apply IHs in Hrd; exact Hrd.
Qed.

Lemma norm_tierd_if_set_copy_cil_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  cil_te_sim_fwd fe ge e s (norm_tierd_if_set_copy_cil_aux after s) P.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full; intros after P Hna;
    cbn [norm_tierd_if_set_copy_cil_aux]; try apply cil_te_sim_fwd_id.
  - assert (Hgen :
      let b' := norm_tierd_if_set_copy_cil_aux after s2 in
      let la := fun id => cil_stmt_reads_id id b' || after id in
      cil_te_sim_fwd fe ge e (CSSeq s1 s2) (CSSeq (norm_tierd_if_set_copy_cil_aux la s1) b') P).
    { intros b' la le1 le2 m tr le1' m' out Hx Hag.
      assert (Hag1 : te_agree_on (fun id => cil_stmt_reads_id id s1 = true \/ (cil_stmt_reads_id id b' = true \/ P id)) le1 le2)
        by (intros id [H0|[Hb|Hp]]; apply Hag;
            [left; simpl; rewrite H0; reflexivity
            |left; simpl; rewrite (norm_tierd_if_set_copy_cil_aux_reads_sub s2 after id Hb), orb_true_r; reflexivity
            |right; exact Hp]).
      assert (Hna1 : forall id, la id = false -> ~ (cil_stmt_reads_id id b' = true \/ P id))
        by (intros id Hf [Hb|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb' Ha']; [congruence | exact (Hna id Ha' Hp)]).
      simpl in Hx; inv Hx.
      - lazymatch goal with
        | H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ ?le0 _ ClightBigstep.Out_normal,
          H2 : ClightBigstep.exec_stmt _ _ _ ?le0 _ (cil_to_clight_stmt s2) _ _ _ _ |- _ =>
          destruct (IHs1 la (fun id => cil_stmt_reads_id id b' = true \/ P id) Hna1 le1 le2 m _ le0 _ ClightBigstep.Out_normal H1 Hag1) as [lem [H1' Hagm]];
          destruct (IHs2 after P Hna le0 le0 _ _ le1' m' out H2 (te_agree_on_refl _ _)) as [le2b [Hb' Hagb]];
          destruct (cil_exec_stmt_te_agree fe ge e b' le0 lem _ _ le2b m' out Hb'
                      (fun id => cil_stmt_reads_id id b' = true \/ P id) (fun id Hid => or_introl Hid) Hagm) as [le2' [Hb'' Hag'']];
          exists le2'; split;
            [simpl; eapply ClightBigstep.exec_Sseq_1; [exact H1' | exact Hb'']
            |intros id Hp; rewrite (Hagb id Hp); apply Hag''; right; exact Hp] end.
      - lazymatch goal with
        | H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ _ _ _ |- _ =>
          destruct (IHs1 la (fun id => cil_stmt_reads_id id b' = true \/ P id) Hna1 le1 le2 m tr le1' m' out H1 Hag1) as [le2' [H1' Hag']];
          exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_2; eassumption | intros id Hp; apply Hag'; right; exact Hp] end. }
    destruct s1 as [| | | | | | |c bt bf| | | | | | | | |]; try exact Hgen.
    destruct bt as [| |k1 e1| | | | | | | | | | | | | |]; try exact Hgen.
    destruct bf as [| |k1' e2| | | | | | | | | | | | | |]; try exact Hgen.
    set (r' := norm_tierd_if_set_copy_cil_aux after s2).
    assert (Hdef : cil_te_sim_fwd fe ge e (CSSeq (CSIf c (CSSetTemp k1 e1) (CSSetTemp k1' e2)) s2)
                                          (CSSeq (CSIf c (CSSetTemp k1 e1) (CSSetTemp k1' e2)) r') P)
      by (apply cil_te_sim_fwd_seq; [apply cil_te_sim_fwd_id | apply IHs2; exact Hna]).
    destruct (Z.gtb k1 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') && negb (after (pos_of_z k1))) eqn:Ek; [|exact Hdef].
    repeat rewrite andb_true_iff in Ek; destruct Ek as [[_ Hk1'] Haf]; apply Pos.eqb_eq in Hk1'; apply negb_true_iff in Haf.
    assert (Hnp : ~ P (pos_of_z k1)) by (exact (Hna _ Haf)).
    destruct r' as [| |k2 rhs| | | |t1 t2| | | | | | | | | |] eqn:Er; try exact Hdef.
    + destruct rhs as [| | | | |k1'' ty''| | | | | | | | | | |]; try exact Hdef.
      destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1'') &&
                negb (Pos.eqb (pos_of_z k1) (pos_of_z k2))) eqn:Eg; [|exact Hdef].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[_ Hk1''] Hne]; apply Pos.eqb_eq in Hk1''; apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (Hdef le1 le2 m tr le1' m' out Hx Hag) as [le2a [HseqA HagA]].
      simpl in HseqA; inv HseqA;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
            inv H; destruct b; match goal with H0 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H0; contradiction end end].
      lazymatch goal with
      | Hif : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sifthenelse _ _ _) _ ?lm ?m1 ClightBigstep.Out_normal,
        Hs2 : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (Clight.Sset _ _) _ le2a m' out |- _ =>
        inv Hif; inv Hs2; destruct b;
        lazymatch goal with
        | Hbr : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sset _ _) _ _ _ ClightBigstep.Out_normal,
          Hev : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?v2 |- _ =>
          inv Hbr; inv_eval Hev;
          lazymatch goal with Hg : Maps.PTree.get (pos_of_z k1'') _ = Some v2 |- _ =>
            try rewrite <- Hk1' in Hg; rewrite <- Hk1'', Maps.PTree.gss in Hg; inv Hg;
            exists (Maps.PTree.set (pos_of_z k2) v2 le2); split;
            [ simpl; eapply ClightBigstep.exec_Sifthenelse; [eassumption | eassumption | apply ClightBigstep.exec_Sset; eassumption]
            | intros id Hp; rewrite (HagA id Hp); try rewrite <- Hk1';
              destruct (Pos.eq_dec id (pos_of_z k2)) as [->|Hne2];
              [rewrite !Maps.PTree.gss; reflexivity
              |rewrite Maps.PTree.gso with (i := id) (j := pos_of_z k2) by exact Hne2;
               rewrite Maps.PTree.gso with (i := id) (j := pos_of_z k2) by exact Hne2;
               rewrite Maps.PTree.gso; [reflexivity | intro Heq0; subst; exact (Hnp Hp)]] ] end end end.
    + destruct t1 as [| |k2 rhs| | | | | | | | | | | | | |]; try exact Hdef.
      destruct rhs as [| | | | |k1'' ty''| | | | | | | | | | |]; try exact Hdef.
      destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1'') &&
                negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) && negb (cil_stmt_reads_id (pos_of_z k1) t2)) eqn:Eg; [|exact Hdef].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[[_ Hk1''] Hne] Hnr2];
        apply Pos.eqb_eq in Hk1''; apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne; apply negb_true_iff in Hnr2.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (Hdef le1 le2 m tr le1' m' out Hx Hag) as [le2a [HseqA HagA]].
      simpl in HseqA; inv HseqA;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
            inv H; destruct b; match goal with H0 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H0; contradiction end end].
      lazymatch goal with
      | Hif : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sifthenelse _ _ _) _ ?lm ?m1 ClightBigstep.Out_normal,
        Hr  : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (Clight.Ssequence _ _) _ le2a m' out |- _ =>
        inv Hif; inv Hr;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end];
        lazymatch goal with
        | Hs2 : ClightBigstep.exec_stmt _ _ _ lm m1 (Clight.Sset _ _) _ _ _ ClightBigstep.Out_normal,
          Ht2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt t2) ?tt2 le2a m' out |- _ =>
          inv Hs2; destruct b;
          lazymatch goal with
          | Hbr : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sset _ _) _ _ _ ClightBigstep.Out_normal,
            Hev : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?v2 |- _ =>
            inv Hbr; inv_eval Hev;
            lazymatch goal with Hg : Maps.PTree.get (pos_of_z k1'') _ = Some v2 |- _ =>
              try rewrite <- Hk1' in *; rewrite <- Hk1'', Maps.PTree.gss in Hg; inv Hg;
              assert (Hag_s : te_agree_on (fun id => id <> pos_of_z k1)
                                (Maps.PTree.set (pos_of_z k2) v2 (Maps.PTree.set (pos_of_z k1) v2 le2))
                                (Maps.PTree.set (pos_of_z k2) v2 le2))
                by (intros id Hid; destruct (Pos.eq_dec id (pos_of_z k2)) as [->|Hne2];
                    [rewrite !Maps.PTree.gss; reflexivity | rewrite !Maps.PTree.gso; try assumption; reflexivity]);
              destruct (cil_exec_stmt_te_agree fe ge e t2 _ (Maps.PTree.set (pos_of_z k2) v2 le2) _ tt2 le2a m' out Ht2
                          (fun id => id <> pos_of_z k1) (fun id Hid Heq0 => ltac:(subst; congruence)) Hag_s) as [le2' [Ht2' Hag_t]];
              exists le2'; split;
              [ simpl; rewrite <- (E0_left tt2); eapply ClightBigstep.exec_Sseq_1;
                  [eapply ClightBigstep.exec_Sifthenelse; [eassumption | eassumption | apply ClightBigstep.exec_Sset; eassumption] | exact Ht2']
              | intros id Hp; rewrite (HagA id Hp); exact (Hag_t id (fun Heq0 => ltac:(subst; exact (Hnp Hp)))) ] end end end end.
  - apply cil_te_sim_fwd_if; [apply IHs1 | apply IHs2]; exact Hna.
  - set (la := fun id => cil_stmt_reads_id id s1 || cil_stmt_reads_id id s2 || after id).
    apply cil_te_sim_fwd_loop; [apply IHs1 | apply IHs2];
      intros id Hf [H1|[H2|Hp]]; unfold la in Hf;
      repeat rewrite orb_false_iff in Hf; destruct Hf as [[Hb Hi] Ha];
      try congruence; exact (Hna id Ha Hp).
  - apply cil_te_sim_fwd_switch.
    lazymatch goal with Hca : cil_cases_all _ ?cs |- _ =>
      set (la := fun id => cil_cases_reads_id id cs || after id);
      assert (Hna_la : forall id, la id = false -> ~ (cil_cases_reads_id id cs = true \/ P id))
        by (intros id Hf [Hcs|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hc Ha];
            [congruence | exact (Hna id Ha Hp)]);
      set (Q := fun id => cil_cases_reads_id id cs = true \/ P id);
      assert (Hna_q : forall id, la id = false -> ~ Q id) by exact Hna_la;
      change (fun id => cil_cases_reads_id id cs = true \/ P id) with Q;
      change (fun id => cil_cases_reads_id id cs || after id) with la;
      clearbody la Q; clear - Hca Hna_q; induction cs as [|[k b] tl IHc];
      [apply Forall2_nil | destruct Hca as [Hb Htl]; apply Forall2_cons;
       [split; [reflexivity | exact (Hb la Q Hna_q)] | exact (IHc Htl)]] end.
  - intros le1 le2 m tr le1' m' out Hx; inv Hx.
Qed.

Theorem norm_tierd_if_set_copy_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le_norm,
    ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierd_if_set_copy_cil s)) tr le_norm m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierd_if_set_copy_cil_aux_sound fe ge e s (fun _ => false) (fun _ => False)
              (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _)) as [le2 [Hx2 _]].
  exists le2; exact Hx2.
Qed.
