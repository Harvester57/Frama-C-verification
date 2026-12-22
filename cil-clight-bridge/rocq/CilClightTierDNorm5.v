(** * CilClightTierDNorm5: Round-4 CompCert 3.18 ClightBigstep-proved
      Tier D normalizers:
      1. Bare-zero NULL pointer call-argument retargeting on CIL & Clight
         (`norm_tierd_call_null_cil`, `norm_tierd_call_null_clight`):
         normalizes bare integer `0`/`0L` passed to a `BTpointer pt false`
         parameter to `(pt* )0` (`ptests/libc/regex_h.c`, `libyaml`).
      2. `_Bool` constant integer assignment normalization
         (`norm_tierd_bool_const_assign_clight`): normalizes
         `KSAssign (lv : _Bool) (KEConstInt v i32s)` to
         `KSAssign lv (KEConstInt (if v mod 2^32 = 0 then 0 else 1) _Bool)`
         (`ptests/saveload/bool.c`).
      3. UAC constant operand promotion on Clight
         (`norm_tierd_uac_const_clight`):
         - widens narrow in-range `KEConstInt v (u8/i8/u16/i16/_Bool)` to
           `i32s` when the sibling operand in a UAC binop is also a narrow
           non-volatile integer (`freertos/tasks.c :: xTaskGenericNotifyWait`),
         - promotes exact in-range `KEConstInt v` to `KEConstFloat32` /
           `KEConstFloat64` when the sibling operand in a float UAC binop is
           `f32` / `f64` (`papabench/gps_ubx.c :: parse_gps_msg`).
      4. CIL volatile-load temp-copy collapsing (`norm_tierd_vload_copy_cil`):
         collapses `CSSeq (CSVolatileLoad k1 addr ty) (CSSetTemp k2 (CETemp k1 _))`
         to `CSVolatileLoad k2 addr ty` when `k1` is dead afterward
         (`freertos/tasks.c :: uxTask*PriorityGet*`).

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
  ValidatorTierCCfgInitSound CilClightTierDNorm2 CilClightTierDNorm3.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.
Ltac inv_eval H :=
  inv H;
  try match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end.

(* ========================================================================= *)
(* 1. Bare-zero NULL pointer call-argument retargeting (CIL & Clight)        *)
(* ========================================================================= *)

Definition retarget_call_null_cil (pty : btype) (e : cil_expr) : cil_expr :=
  match pty with
  | BTpointer pt false =>
      match e with
      | CEConstInt v (BTint _ _ false) =>
          if Z.eqb v 0 then CECast (CEConstInt 0 (BTint BI32 BSigned false)) (BTpointer pt false) else e
      | CEConstLong v (BTlong _ false) =>
          if Z.eqb v 0 then CECast (CEConstInt 0 (BTint BI32 BSigned false)) (BTpointer pt false) else e
      | _ => e
      end
  | _ => e
  end.

Definition retarget_call_null_clight (pty : btype) (e : clight_expr) : clight_expr :=
  match pty with
  | BTpointer pt false =>
      match e with
      | KEConstInt v (BTint _ _ false) =>
          if Z.eqb v 0 then KECast (KEConstInt 0 (BTint BI32 BSigned false)) (BTpointer pt false) else e
      | KEConstLong v (BTlong _ false) =>
          if Z.eqb v 0 then KECast (KEConstInt 0 (BTint BI32 BSigned false)) (BTpointer pt false) else e
      | _ => e
      end
  | _ => e
  end.

Fixpoint norm_call_null_args_cil (pts : list btype) (args : list cil_expr) : list cil_expr :=
  match pts, args with
  | pty :: pt_tl, a :: a_tl => retarget_call_null_cil pty a :: norm_call_null_args_cil pt_tl a_tl
  | _, _ => args
  end.

Fixpoint norm_call_null_args_clight (pts : list btype) (args : list clight_expr) : list clight_expr :=
  match pts, args with
  | pty :: pt_tl, a :: a_tl => retarget_call_null_clight pty a :: norm_call_null_args_clight pt_tl a_tl
  | _, _ => args
  end.

Fixpoint norm_tierd_call_null_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSCall ret fn args =>
      match param_tys_of_fn_btype (cil_typeof fn) with
      | Some pts =>
          if Nat.eqb (length pts) (length args) then
            CSCall ret fn (norm_call_null_args_cil pts args)
          else s
      | None => s
      end
  | CSSeq a b => CSSeq (norm_tierd_call_null_cil a) (norm_tierd_call_null_cil b)
  | CSIf c t f => CSIf c (norm_tierd_call_null_cil t) (norm_tierd_call_null_cil f)
  | CSLoop b i => CSLoop (norm_tierd_call_null_cil b) (norm_tierd_call_null_cil i)
  | CSSwitch c cs =>
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_call_null_cil b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierd_call_null_cil b)
  | other => other
  end.

Fixpoint norm_tierd_call_null_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSCall ret fn args =>
      match param_tys_of_fn_btype (clight_typeof fn) with
      | Some pts =>
          if Nat.eqb (length pts) (length args) then
            KSCall ret fn (norm_call_null_args_clight pts args)
          else s
      | None => s
      end
  | KSSeq a b => KSSeq (norm_tierd_call_null_clight a) (norm_tierd_call_null_clight b)
  | KSIf c t f => KSIf c (norm_tierd_call_null_clight t) (norm_tierd_call_null_clight f)
  | KSLoop b i => KSLoop (norm_tierd_call_null_clight b) (norm_tierd_call_null_clight i)
  | KSSwitch c cs =>
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_call_null_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_call_null_clight b)
  | other => other
  end.

Lemma classify_fun_param_tys : forall t pts tyargs tyres cconv,
  param_tys_of_fn_btype t = Some pts ->
  Cop.classify_fun (to_ctype t) = Cop.fun_case_f tyargs tyres cconv ->
  tyargs = map to_ctype pts.
Proof.
  intros t pts tyargs tyres cconv Hp Hc.
  destruct t as [| | | |p v| | | |args res]; simpl in Hp; try discriminate.
  - destruct p as [| | | | | | | |args res]; simpl in Hp; try discriminate.
    inv Hp; simpl in Hc; inv Hc; reflexivity.
  - inv Hp; simpl in Hc; inv Hc; reflexivity.
Qed.

Lemma eval_exprlist_call_null_cil : forall ge e le m pts args vargs,
  length pts = length args ->
  Clight.eval_exprlist ge e le m (map cil_to_clight_expr args) (map to_ctype pts) vargs ->
  Clight.eval_exprlist ge e le m (map cil_to_clight_expr (norm_call_null_args_cil pts args)) (map to_ctype pts) vargs.
Proof.
  intros ge e le m pts; induction pts as [|pty ptl IH]; intros [|a atl] vargs Hlen Hel;
    simpl in *; try discriminate; inv Hel; [constructor|].
  assert (Hhead : exists v1',
    Clight.eval_expr ge e le m (cil_to_clight_expr (retarget_call_null_cil pty a)) v1' /\
    Cop.sem_cast v1' (Clight.typeof (cil_to_clight_expr (retarget_call_null_cil pty a))) (to_ctype pty) m = Some v2).
  { unfold retarget_call_null_cil.
    destruct pty as [| | | |pt [|]| | | |]; try (exists v1; split; assumption).
    destruct a as [v [|sz sg [|]| | | | | | |]|v [| |sg [|]| | | | | |]| | | | | | | | | | | | | | |];
      try (exists v1; split; assumption);
      destruct (Z.eqb v 0) eqn:Ez; try (exists v1; split; assumption);
      apply Z.eqb_eq in Ez; subst v;
      simpl in H3, H5 |- *; inv_eval H3;
      unfold Cop.sem_cast in H5; simpl in H5; change Archi.ptr64 with true in H5;
      try (destruct sz; try destruct sg; simpl in H5);
      inv H5;
      (exists (Vlong Int64.zero); split;
       [eapply Clight.eval_Ecast; [apply Clight.eval_Econst_int | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity]
       |unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity]). }
  destruct Hhead as [v1' [Hev1 Hca1]].
  econstructor; [exact Hev1 | exact Hca1 | apply IH; [lia | eassumption]].
Qed.

Lemma eval_exprlist_call_null_clight : forall ge e le m pts args vargs,
  length pts = length args ->
  Clight.eval_exprlist ge e le m (map to_clight_expr (norm_call_null_args_clight pts args)) (map to_ctype pts) vargs ->
  Clight.eval_exprlist ge e le m (map to_clight_expr args) (map to_ctype pts) vargs.
Proof.
  intros ge e le m pts; induction pts as [|pty ptl IH]; intros [|a atl] vargs Hlen Hel;
    simpl in *; try discriminate; inv Hel; [constructor|].
  assert (Hhead : exists v1',
    Clight.eval_expr ge e le m (to_clight_expr a) v1' /\
    Cop.sem_cast v1' (Clight.typeof (to_clight_expr a)) (to_ctype pty) m = Some v2).
  { unfold retarget_call_null_clight in H3, H5.
    destruct pty as [| | | |pt [|]| | | |]; try (exists v1; split; assumption).
    destruct a as [v [|sz sg [|]| | | | | | |]|v [| |sg [|]| | | | | |]| | | | | | | | | | | |];
      try (exists v1; split; assumption);
      destruct (Z.eqb v 0) eqn:Ez; try (exists v1; split; assumption);
      apply Z.eqb_eq in Ez; subst v;
      simpl in H3, H5; inv_eval H3;
      lazymatch goal with H0 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) ?v0,
                          Hc : Cop.sem_cast ?v0 _ _ _ = Some v1 |- _ =>
        inv_eval H0; unfold Cop.sem_cast in Hc, H5; simpl in Hc, H5;
        change Archi.ptr64 with true in Hc, H5; inv Hc; inv H5 end.
    - exists (Vint Int.zero); split;
        [apply Clight.eval_Econst_int
        |simpl; unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; destruct sz; try destruct sg; reflexivity].
    - exists (Vlong Int64.zero); split;
        [apply Clight.eval_Econst_long
        |simpl; unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; destruct sg; reflexivity]. }
  destruct Hhead as [v1' [Hev1 Hca1]].
  econstructor; [exact Hev1 | exact Hca1 | apply IH; [lia | eassumption]].
Qed.

Theorem norm_tierd_call_null_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierd_call_null_cil s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full; intros le m tr le' m' out Hx;
    cbn [norm_tierd_call_null_cil]; try exact Hx.
  - destruct (param_tys_of_fn_btype (cil_typeof f)) as [pts|] eqn:Hp; [|exact Hx].
    destruct (Nat.eqb (length pts) (length args)) eqn:Hl; [|exact Hx].
    apply Nat.eqb_eq in Hl.
    simpl in Hx |- *; inv Hx.
    lazymatch goal with
    | Hcf : Cop.classify_fun _ = Cop.fun_case_f _ _ _,
      Hel : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
      rewrite cil_to_clight_expr_typeof in Hcf;
      pose proof (classify_fun_param_tys _ _ _ _ _ Hp Hcf) as Hty; subst tyargs;
      eapply ClightBigstep.exec_Scall;
        [rewrite cil_to_clight_expr_typeof; exact Hcf
        |eassumption
        |apply eval_exprlist_call_null_cil; [exact Hl | exact Hel]
        |eassumption | eassumption | eassumption] end.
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

Theorem norm_tierd_call_null_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_call_null_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros le m tr le' m' out Hx;
    cbn [norm_tierd_call_null_clight] in Hx; try exact Hx.
  - destruct (param_tys_of_fn_btype (clight_typeof f)) as [pts|] eqn:Hp; [|exact Hx].
    destruct (Nat.eqb (length pts) (length args)) eqn:Hl; [|exact Hx].
    apply Nat.eqb_eq in Hl.
    simpl in Hx |- *; inv Hx.
    lazymatch goal with
    | Hcf : Cop.classify_fun _ = Cop.fun_case_f _ _ _,
      Hel : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
      rewrite to_clight_expr_typeof in Hcf;
      pose proof (classify_fun_param_tys _ _ _ _ _ Hp Hcf) as Hty; subst tyargs;
      eapply ClightBigstep.exec_Scall;
        [rewrite to_clight_expr_typeof; exact Hcf
        |eassumption
        |apply eval_exprlist_call_null_clight; [exact Hl | exact Hel]
        |eassumption | eassumption | eassumption] end.
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sifthenelse;
      [eassumption | eassumption | destruct b; [apply IHs1 | apply IHs2]; eassumption].
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption |];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 2. _Bool constant integer assignment normalization (`saveload/bool.c`)    *)
(* ========================================================================= *)

Fixpoint norm_tierd_bool_const_assign_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv (KEConstInt v (BTint BI32 BSigned false)) =>
      if (Z.eqb v 0 || Z.eqb v 1) && btype_eqb (clight_typeof lv) (BTint BIBool BUnsigned false) then
        KSAssign lv (KEConstInt v (BTint BIBool BUnsigned false))
      else s
  | KSSeq a b => KSSeq (norm_tierd_bool_const_assign_clight a) (norm_tierd_bool_const_assign_clight b)
  | KSIf c t f => KSIf c (norm_tierd_bool_const_assign_clight t) (norm_tierd_bool_const_assign_clight f)
  | KSLoop b i => KSLoop (norm_tierd_bool_const_assign_clight b) (norm_tierd_bool_const_assign_clight i)
  | KSSwitch c cs =>
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_bool_const_assign_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_bool_const_assign_clight b)
  | other => other
  end.

Lemma sem_cast_i32_to_bool_const : forall v m,
  (Z.eqb v 0 || Z.eqb v 1) = true ->
  Cop.sem_cast (Vint (Int.repr v)) (to_ctype (BTint BI32 BSigned false))
    (to_ctype (BTint BIBool BUnsigned false)) m =
  Cop.sem_cast (Vint (Int.repr v))
    (to_ctype (BTint BIBool BUnsigned false))
    (to_ctype (BTint BIBool BUnsigned false)) m.
Proof.
  intros v m Hv; apply orb_true_iff in Hv as [Hv|Hv]; apply Z.eqb_eq in Hv; subst v; reflexivity.
Qed.

Theorem norm_tierd_bool_const_assign_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_bool_const_assign_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros le m tr le' m' out Hx;
    cbn [norm_tierd_bool_const_assign_clight] in Hx; try exact Hx.
  - destruct r as [v [|[] [] [|]| | | | | | |]| | | | | | | | | | | | |]; try exact Hx.
    destruct ((Z.eqb v 0 || Z.eqb v 1) && btype_eqb (clight_typeof l) (BTint BIBool BUnsigned false)) eqn:Eb; [|exact Hx].
    apply andb_true_iff in Eb as [Hv Eb]; apply btype_eqb_eq in Eb.
    cbn [to_clight_stmt to_clight_expr] in Hx |- *; inv Hx.
    lazymatch goal with
    | Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _,
      Hev : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _,
      Hca : Cop.sem_cast _ _ _ _ = Some _,
      Has : Clight.assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Hev; [|match goal with Hx0 : Clight.eval_lvalue _ _ _ _ (Clight.Econst_int _ _) _ _ _ |- _ => inv Hx0 end];
      rewrite to_clight_expr_typeof, Eb in Hca;
      eapply ClightBigstep.exec_Sassign;
        [exact Hlv | apply Clight.eval_Econst_int | rewrite to_clight_expr_typeof, Eb; cbn [Clight.typeof]; rewrite (sem_cast_i32_to_bool_const v _ Hv); exact Hca | exact Has] end.
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sifthenelse;
      [eassumption | eassumption | destruct b; [apply IHs1 | apply IHs2]; eassumption].
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption |];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 3. UAC constant operand promotion on Clight (narrow int & f32/f64)        *)
(* ========================================================================= *)

Definition is_narrow_int_nv_btype (t : btype) : bool :=
  match t with
  | BTint BI8 _ _ | BTint BI16 _ _ | BTint BIBool _ _ => true
  | _ => false
  end.

Definition is_float_uac_binop (op : bbinop) : bool :=
  match op with
  | BAdd | BSub | BMul | BDiv | BEq | BNe | BLt | BGt | BLe | BGe => true
  | _ => false
  end.

Definition widen_narrow_const_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEConstInt v (BTint BI8 _ false as st)
  | KEConstInt v (BTint BI16 _ false as st)
  | KEConstInt v (BTint BIBool _ false as st) =>
      if z_in_int_btype v st then KEConstInt v (BTint BI32 BSigned false) else e
  | _ => e
  end.

Definition promote_int_const_f32_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEConstInt v (BTint _ _ false as st) =>
      if z_in_int_btype v st && Z.ltb (Z.abs v) 16777216 then
        KEConstFloat32 (z_to_f32_bits v) (BTfloat BF32 false)
      else e
  | _ => e
  end.

Definition promote_int_const_f64_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEConstInt v (BTint _ _ false as st) =>
      if z_in_int_btype v st then
        KEConstFloat64 (z_to_f64_bits v) (BTfloat BF64 false)
      else e
  | _ => e
  end.

Definition norm_uac_binop_clight (op : bbinop) (a b : clight_expr) (ty : btype) : clight_expr :=
  let ta := clight_typeof a in
  let tb := clight_typeof b in
  if binop_uses_uac op then
    if is_narrow_int_nv_btype ta && is_narrow_int_nv_btype tb then
      KEBinop op (widen_narrow_const_clight a) (widen_narrow_const_clight b) ty
    else if is_float_uac_binop op then
      match ta, tb with
      | BTfloat BF32 false, BTint _ _ false => KEBinop op a (promote_int_const_f32_clight b) ty
      | BTint _ _ false, BTfloat BF32 false => KEBinop op (promote_int_const_f32_clight a) b ty
      | BTfloat BF64 false, BTint _ _ false => KEBinop op a (promote_int_const_f64_clight b) ty
      | BTint _ _ false, BTfloat BF64 false => KEBinop op (promote_int_const_f64_clight a) b ty
      | _, _ => KEBinop op a b ty
      end
    else KEBinop op a b ty
  else KEBinop op a b ty.

Fixpoint norm_tierd_uac_expr_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEDeref a ty => KEDeref (norm_tierd_uac_expr_clight a) ty
  | KEAddrof a ty => KEAddrof (norm_tierd_uac_expr_clight a) ty
  | KEUnop op a ty => KEUnop op (norm_tierd_uac_expr_clight a) ty
  | KEBinop op a b ty => norm_uac_binop_clight op (norm_tierd_uac_expr_clight a) (norm_tierd_uac_expr_clight b) ty
  | KECast a ty => KECast (norm_tierd_uac_expr_clight a) ty
  | KEField a f ty => KEField (norm_tierd_uac_expr_clight a) f ty
  | other => other
  end.

Fixpoint norm_tierd_uac_const_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv rhs => KSAssign (norm_tierd_uac_expr_clight lv) (norm_tierd_uac_expr_clight rhs)
  | KSSet t rhs => KSSet t (norm_tierd_uac_expr_clight rhs)
  | KSCall r fn args => KSCall r (norm_tierd_uac_expr_clight fn) (map norm_tierd_uac_expr_clight args)
  | KSVolatileLoad r addr ty => KSVolatileLoad r (norm_tierd_uac_expr_clight addr) ty
  | KSVolatileStore addr rhs ty => KSVolatileStore (norm_tierd_uac_expr_clight addr) (norm_tierd_uac_expr_clight rhs) ty
  | KSSeq a b => KSSeq (norm_tierd_uac_const_clight a) (norm_tierd_uac_const_clight b)
  | KSIf c t f => KSIf (norm_tierd_uac_expr_clight c) (norm_tierd_uac_const_clight t) (norm_tierd_uac_const_clight f)
  | KSLoop b i => KSLoop (norm_tierd_uac_const_clight b) (norm_tierd_uac_const_clight i)
  | KSSwitch c cs =>
      KSSwitch (norm_tierd_uac_expr_clight c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_uac_const_clight b) :: go tl end) cs)
  | KSReturn oe => KSReturn (option_map norm_tierd_uac_expr_clight oe)
  | KSLabel l b => KSLabel l (norm_tierd_uac_const_clight b)
  | other => other
  end.

Lemma norm_tierd_uac_expr_typeof : forall e,
  clight_typeof (norm_tierd_uac_expr_clight e) = clight_typeof e.
Proof.
  induction e; simpl; try reflexivity.
  unfold norm_uac_binop_clight; destruct (binop_uses_uac op); [|reflexivity].
  destruct (is_narrow_int_nv_btype (clight_typeof (norm_tierd_uac_expr_clight e1)) &&
            is_narrow_int_nv_btype (clight_typeof (norm_tierd_uac_expr_clight e2))); [reflexivity|].
  destruct (is_float_uac_binop op); [|reflexivity].
  destruct (clight_typeof (norm_tierd_uac_expr_clight e1)) as [|? ? []| |[] []| | | | |];
    destruct (clight_typeof (norm_tierd_uac_expr_clight e2)) as [|? ? []| |[] []| | | | |]; reflexivity.
Qed.

Definition is_narrow_or_i32s_btype (t : btype) : bool :=
  match t with
  | BTint BI8 _ _ | BTint BI16 _ _ | BTint BIBool _ _ | BTint BI32 BSigned false => true
  | _ => false
  end.

Lemma typeconv_narrow_or_i32s : forall t,
  is_narrow_or_i32s_btype t = true ->
  Ctypes.typeconv (to_ctype t) = Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr.
Proof.
  intros [|[] [] []| | | | | | |] H; simpl in H; try discriminate; reflexivity.
Qed.

Lemma classify_binarith_narrow_or_i32s : forall t1 t2,
  is_narrow_or_i32s_btype t1 = true ->
  is_narrow_or_i32s_btype t2 = true ->
  Cop.classify_binarith (to_ctype t1) (to_ctype t2) = Cop.bin_case_i Ctypes.Signed.
Proof.
  intros [|[] [] []| | | | | | |] [|[] [] []| | | | | | |] H1 H2;
    simpl in H1, H2; try discriminate; reflexivity.
Qed.

Lemma widen_narrow_const_eval_cast : forall ge e le m a v1,
  is_narrow_int_nv_btype (clight_typeof a) = true ->
  Clight.eval_expr ge e le m (to_clight_expr (widen_narrow_const_clight a)) v1 ->
  Clight.eval_expr ge e le m (to_clight_expr a) v1 /\
  is_narrow_or_i32s_btype (clight_typeof (widen_narrow_const_clight a)) = true /\
  is_narrow_or_i32s_btype (clight_typeof a) = true /\
  (forall m', Cop.sem_cast v1 (to_ctype (clight_typeof (widen_narrow_const_clight a)))
                (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m' =
              Cop.sem_cast v1 (to_ctype (clight_typeof a))
                (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m').
Proof.
  intros ge e le m a v1 Hn Hev.
  assert (Hni : forall t, is_narrow_int_nv_btype t = true -> is_narrow_or_i32s_btype t = true)
    by (intros [|[] [] []| | | | | | |] H; simpl in H; try discriminate; reflexivity).
  destruct a as [v [|[] sg [|]| | | | | | |]| | | | | | | | | | | | |];
    simpl in Hn; try discriminate;
    try (repeat split; try exact Hev; try (apply Hni; exact Hn); reflexivity);
    unfold widen_narrow_const_clight in Hev |- *;
    destruct (z_in_int_btype v _) eqn:Hz;
    try (repeat split; try exact Hev; try (apply Hni; exact Hn); reflexivity);
    simpl in Hev; inv_eval Hev;
    repeat split; try apply Clight.eval_Econst_int; try reflexivity;
    intro m'; unfold Cop.sem_cast; simpl; reflexivity.
Qed.

Lemma sem_binop_narrow_const_compat : forall cenv op v1 v2 t1 t1' t2 t2' m rv,
  binop_uses_uac op = true ->
  is_narrow_or_i32s_btype t1' = true ->
  is_narrow_or_i32s_btype t1 = true ->
  is_narrow_or_i32s_btype t2' = true ->
  is_narrow_or_i32s_btype t2 = true ->
  Cop.sem_cast v1 (to_ctype t1') (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m =
    Cop.sem_cast v1 (to_ctype t1) (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m ->
  Cop.sem_cast v2 (to_ctype t2') (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m =
    Cop.sem_cast v2 (to_ctype t2) (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m ->
  Cop.sem_binary_operation cenv (to_clight_binop op) v1 (to_ctype t1') v2 (to_ctype t2') m = Some rv ->
  Cop.sem_binary_operation cenv (to_clight_binop op) v1 (to_ctype t1) v2 (to_ctype t2) m = Some rv.
Proof.
  intros cenv op v1 v2 t1 t1' t2 t2' m rv Hu H1' H1 H2' H2 Hs1 Hs2 Hb.
  pose proof (typeconv_narrow_or_i32s t1' H1') as Hc1'.
  pose proof (typeconv_narrow_or_i32s t1 H1) as Hc1.
  pose proof (typeconv_narrow_or_i32s t2' H2') as Hc2'.
  pose proof (typeconv_narrow_or_i32s t2 H2) as Hc2.
  pose proof (classify_binarith_narrow_or_i32s t1' t2' H1' H2') as Hba'.
  pose proof (classify_binarith_narrow_or_i32s t1 t2 H1 H2) as Hba.
  destruct op; simpl in Hu; try discriminate;
    unfold Cop.sem_binary_operation in Hb |- *;
    unfold Cop.sem_add, Cop.classify_add, Cop.sem_sub, Cop.classify_sub,
           Cop.sem_mul, Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor,
           Cop.sem_cmp, Cop.classify_cmp in Hb |- *;
    try (rewrite Hc1', Hc2' in Hb; rewrite Hc1, Hc2; simpl in Hb |- *);
    unfold Cop.sem_binarith in Hb |- *;
    rewrite Hba' in Hb; rewrite Hba; simpl in Hb |- *;
    rewrite Hs1, Hs2 in Hb; exact Hb.
Qed.

Lemma promote_int_const_f32_cast : forall v sz sg m,
  z_in_int_btype v (BTint sz sg false) = true ->
  Z.abs v < 16777216 ->
  Cop.sem_cast (Vint (Int.repr v)) (to_ctype (BTint sz sg false))
    (Ctypes.Tfloat Ctypes.F32 Ctypes.noattr) m =
  Some (Vsingle (Float32.of_bits (Int.repr (z_to_f32_bits v)))).
Proof.
  intros v sz sg m Hz Hab.
  unfold Cop.sem_cast, Cop.classify_cast; simpl.
  f_equal; f_equal; apply (z_in_int_btype_cast_int_single v sz sg Hz Hab).
Qed.

Lemma promote_int_const_f64_cast : forall v sz sg m,
  z_in_int_btype v (BTint sz sg false) = true ->
  Cop.sem_cast (Vint (Int.repr v)) (to_ctype (BTint sz sg false))
    (Ctypes.Tfloat Ctypes.F64 Ctypes.noattr) m =
  Some (Vfloat (Float.of_bits (Int64.repr (z_to_f64_bits v)))).
Proof.
  intros v sz sg m Hz.
  unfold Cop.sem_cast, Cop.classify_cast; simpl.
  f_equal; f_equal; apply (z_in_int_btype_cast_int_float v sz sg Hz).
Qed.

Lemma sem_binop_float_promote_l : forall cenv op vf v1 v2 fsz sz sg m rv,
  is_float_uac_binop op = true ->
  Cop.sem_cast v1 (to_ctype (BTint sz sg false)) (to_ctype (BTfloat fsz false)) m = Some vf ->
  Cop.sem_binary_operation cenv (to_clight_binop op) vf (to_ctype (BTfloat fsz false)) v2 (to_ctype (BTfloat fsz false)) m = Some rv ->
  Cop.sem_binary_operation cenv (to_clight_binop op) v1 (to_ctype (BTint sz sg false)) v2 (to_ctype (BTfloat fsz false)) m = Some rv.
Proof.
  intros cenv op vf v1 v2 fsz sz sg m rv Hfl Hpc Hb.
  assert (Hcf : Cop.classify_binarith (to_ctype (BTint sz sg false)) (to_ctype (BTfloat fsz false)) =
                Cop.classify_binarith (to_ctype (BTfloat fsz false)) (to_ctype (BTfloat fsz false)))
    by (destruct fsz, sz, sg; reflexivity).
  assert (Hbt : Cop.binarith_type (Cop.classify_binarith (to_ctype (BTfloat fsz false)) (to_ctype (BTfloat fsz false))) =
                to_ctype (BTfloat fsz false))
    by (destruct fsz; reflexivity).
  assert (Hvf : Cop.sem_cast vf (to_ctype (BTfloat fsz false)) (to_ctype (BTfloat fsz false)) m = Some vf)
    by (eapply sem_cast_idempotent_scalar; [destruct fsz; reflexivity | exact Hpc]).
  destruct op; simpl in Hfl; try discriminate;
    unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_cmp in Hb |- *;
    assert (Hda : Cop.classify_add (to_ctype (BTint sz sg false)) (to_ctype (BTfloat fsz false)) = Cop.add_default /\
                  Cop.classify_add (to_ctype (BTfloat fsz false)) (to_ctype (BTfloat fsz false)) = Cop.add_default /\
                  Cop.classify_sub (to_ctype (BTint sz sg false)) (to_ctype (BTfloat fsz false)) = Cop.sub_default /\
                  Cop.classify_sub (to_ctype (BTfloat fsz false)) (to_ctype (BTfloat fsz false)) = Cop.sub_default /\
                  Cop.classify_cmp (to_ctype (BTint sz sg false)) (to_ctype (BTfloat fsz false)) = Cop.cmp_default /\
                  Cop.classify_cmp (to_ctype (BTfloat fsz false)) (to_ctype (BTfloat fsz false)) = Cop.cmp_default)
      by (destruct fsz, sz, sg; repeat split; reflexivity);
    destruct Hda as [Ha1 [Ha2 [Hs1 [Hs2 [Hc1 Hc2]]]]];
    try rewrite Ha1; try rewrite Ha2 in Hb;
    try rewrite Hs1; try rewrite Hs2 in Hb;
    try rewrite Hc1; try rewrite Hc2 in Hb;
    unfold Cop.sem_binarith in Hb |- *; rewrite Hcf; rewrite Hbt in Hb |- *;
    rewrite Hvf in Hb; rewrite Hpc; exact Hb.
Qed.

Lemma sem_binop_float_promote_r : forall cenv op vf v1 v2 fsz sz sg m rv,
  is_float_uac_binop op = true ->
  Cop.sem_cast v2 (to_ctype (BTint sz sg false)) (to_ctype (BTfloat fsz false)) m = Some vf ->
  Cop.sem_binary_operation cenv (to_clight_binop op) v1 (to_ctype (BTfloat fsz false)) vf (to_ctype (BTfloat fsz false)) m = Some rv ->
  Cop.sem_binary_operation cenv (to_clight_binop op) v1 (to_ctype (BTfloat fsz false)) v2 (to_ctype (BTint sz sg false)) m = Some rv.
Proof.
  intros cenv op vf v1 v2 fsz sz sg m rv Hfl Hpc Hb.
  assert (Hcf : Cop.classify_binarith (to_ctype (BTfloat fsz false)) (to_ctype (BTint sz sg false)) =
                Cop.classify_binarith (to_ctype (BTfloat fsz false)) (to_ctype (BTfloat fsz false)))
    by (destruct fsz, sz, sg; reflexivity).
  assert (Hbt : Cop.binarith_type (Cop.classify_binarith (to_ctype (BTfloat fsz false)) (to_ctype (BTfloat fsz false))) =
                to_ctype (BTfloat fsz false))
    by (destruct fsz; reflexivity).
  assert (Hvf : Cop.sem_cast vf (to_ctype (BTfloat fsz false)) (to_ctype (BTfloat fsz false)) m = Some vf)
    by (eapply sem_cast_idempotent_scalar; [destruct fsz; reflexivity | exact Hpc]).
  destruct op; simpl in Hfl; try discriminate;
    unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_cmp in Hb |- *;
    assert (Hda : Cop.classify_add (to_ctype (BTfloat fsz false)) (to_ctype (BTint sz sg false)) = Cop.add_default /\
                  Cop.classify_add (to_ctype (BTfloat fsz false)) (to_ctype (BTfloat fsz false)) = Cop.add_default /\
                  Cop.classify_sub (to_ctype (BTfloat fsz false)) (to_ctype (BTint sz sg false)) = Cop.sub_default /\
                  Cop.classify_sub (to_ctype (BTfloat fsz false)) (to_ctype (BTfloat fsz false)) = Cop.sub_default /\
                  Cop.classify_cmp (to_ctype (BTfloat fsz false)) (to_ctype (BTint sz sg false)) = Cop.cmp_default /\
                  Cop.classify_cmp (to_ctype (BTfloat fsz false)) (to_ctype (BTfloat fsz false)) = Cop.cmp_default)
      by (destruct fsz, sz, sg; repeat split; reflexivity);
    destruct Hda as [Ha1 [Ha2 [Hs1 [Hs2 [Hc1 Hc2]]]]];
    try rewrite Ha1; try rewrite Ha2 in Hb;
    try rewrite Hs1; try rewrite Hs2 in Hb;
    try rewrite Hc1; try rewrite Hc2 in Hb;
    unfold Cop.sem_binarith in Hb |- *; rewrite Hcf; rewrite Hbt in Hb |- *;
    (destruct (Cop.sem_cast v1 (to_ctype (BTfloat fsz false)) (to_ctype (BTfloat fsz false)) m); [|discriminate];
     rewrite Hvf in Hb; rewrite Hpc; exact Hb).
Qed.

Lemma norm_tierd_uac_expr_sound : forall ge e le m ex,
  (forall v, Clight.eval_expr ge e le m (to_clight_expr (norm_tierd_uac_expr_clight ex)) v ->
             Clight.eval_expr ge e le m (to_clight_expr ex) v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge e le m (to_clight_expr (norm_tierd_uac_expr_clight ex)) loc ofs bf ->
                      Clight.eval_lvalue ge e le m (to_clight_expr ex) loc ofs bf).
Proof.
  intros ge e le m ex; induction ex; simpl; try (split; intros; exact H).
  - destruct IHex as [IHe _]; split; intros;
      [inv H; eapply Clight.eval_Elvalue; [|eassumption];
       lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _ |- _ =>
         inv Hlv; apply Clight.eval_Ederef; apply IHe; eassumption end
      |inv H; apply Clight.eval_Ederef; apply IHe; eassumption].
  - destruct IHex as [_ IHl]; split; intros;
      [inv H; [apply Clight.eval_Eaddrof; apply IHl; eassumption | match goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv Hlv end]
      |inv H].
  - destruct IHex as [IHe _]; split; intros;
      [inv_eval H; eapply Clight.eval_Eunop;
        [apply IHe; eassumption
        |lazymatch goal with Hu : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ =>
           rewrite to_clight_expr_typeof, norm_tierd_uac_expr_typeof in Hu; rewrite to_clight_expr_typeof; exact Hu end]
      |inv H].
  - destruct IHex1 as [IH1 _], IHex2 as [IH2 _].
    assert (Hbase : forall v,
      Clight.eval_expr ge e le m (to_clight_expr (KEBinop op (norm_tierd_uac_expr_clight ex1) (norm_tierd_uac_expr_clight ex2) ty)) v ->
      Clight.eval_expr ge e le m (to_clight_expr (KEBinop op ex1 ex2 ty)) v).
    { intros v Hv; simpl in Hv |- *; inv_eval Hv;
      lazymatch goal with Hb : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
        eapply Clight.eval_Ebinop;
          [apply IH1; eassumption | apply IH2; eassumption
          |rewrite !to_clight_expr_typeof, !norm_tierd_uac_expr_typeof in *; exact Hb] end. }
    split; [|intros loc ofs bf Hlv; unfold norm_uac_binop_clight in Hlv;
             destruct (binop_uses_uac op); [|inv Hlv];
             destruct (is_narrow_int_nv_btype _ && is_narrow_int_nv_btype _); [inv Hlv|];
             destruct (is_float_uac_binop op); [|inv Hlv];
             destruct (clight_typeof (norm_tierd_uac_expr_clight ex1)) as [|? ? []| |[] []| | | | |];
             destruct (clight_typeof (norm_tierd_uac_expr_clight ex2)) as [|? ? []| |[] []| | | | |]; inv Hlv].
    intros v Hv; unfold norm_uac_binop_clight in Hv.
    destruct (binop_uses_uac op) eqn:Hu; [|exact (Hbase v Hv)].
    set (a := norm_tierd_uac_expr_clight ex1) in *.
    set (b := norm_tierd_uac_expr_clight ex2) in *.
    destruct (is_narrow_int_nv_btype (clight_typeof a) && is_narrow_int_nv_btype (clight_typeof b)) eqn:Hnar.
    + apply andb_true_iff in Hnar as [Hna Hnb].
      apply Hbase; simpl in Hv |- *; inv_eval Hv.
      lazymatch goal with
      | He1 : Clight.eval_expr _ _ _ _ (to_clight_expr (widen_narrow_const_clight a)) ?v1,
        He2 : Clight.eval_expr _ _ _ _ (to_clight_expr (widen_narrow_const_clight b)) ?v2,
        Hb0 : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some _ |- _ =>
        destruct (widen_narrow_const_eval_cast ge e le m a v1 Hna He1) as [Ha [Hca' [Hca Hsa]]];
        destruct (widen_narrow_const_eval_cast ge e le m b v2 Hnb He2) as [Hb [Hcb' [Hcb Hsb]]];
        eapply Clight.eval_Ebinop; [exact Ha | exact Hb|];
        rewrite !to_clight_expr_typeof in Hb0 |- *;
        eapply sem_binop_narrow_const_compat;
          [exact Hu | exact Hca' | exact Hca | exact Hcb' | exact Hcb | apply Hsa | apply Hsb | exact Hb0] end.
    + destruct (is_float_uac_binop op) eqn:Hfl; [|exact (Hbase v Hv)].
      destruct (clight_typeof a) as [|sz1 sg1 [|]| |[] [|]| | | | |] eqn:Eta;
        destruct (clight_typeof b) as [|sz2 sg2 [|]| |[] [|]| | | | |] eqn:Etb;
        try exact (Hbase v Hv).
      * destruct a as [va [|sza sga [|]| | | | | | |]| | | | | | | | | | | | |]; try exact (Hbase v Hv).
        cbn [promote_int_const_f32_clight] in Hv; destruct (z_in_int_btype va (BTint sza sga false) && Z.ltb (Z.abs va) 16777216) eqn:Hz; [|exact (Hbase v Hv)].
        apply andb_true_iff in Hz as [Hz Hab]; apply Z.ltb_lt in Hab; apply Hbase; simpl in Hv |- *; inv_eval Hv;
        lazymatch goal with He1 : Clight.eval_expr _ _ _ _ (Clight.Econst_single _ _) _, He2 : Clight.eval_expr _ _ _ _ (to_clight_expr b) ?v2, Hb0 : Cop.sem_binary_operation _ _ _ _ ?v2 _ _ = Some _ |- _ =>
          inv_eval He1; eapply Clight.eval_Ebinop; [apply Clight.eval_Econst_int | exact He2|];
          rewrite !to_clight_expr_typeof in Hb0 |- *; rewrite Etb in Hb0 |- *; cbn [clight_typeof] in Hb0 |- *;
          eapply sem_binop_float_promote_l with (fsz := BF32); [exact Hfl | exact (promote_int_const_f32_cast va sza sga m Hz Hab) | exact Hb0] end.
      * destruct a as [va [|sza sga [|]| | | | | | |]| | | | | | | | | | | | |]; try exact (Hbase v Hv).
        cbn [promote_int_const_f64_clight] in Hv; destruct (z_in_int_btype va (BTint sza sga false)) eqn:Hz; [|exact (Hbase v Hv)].
        apply Hbase; simpl in Hv |- *; inv_eval Hv;
        lazymatch goal with He1 : Clight.eval_expr _ _ _ _ (Clight.Econst_float _ _) _, He2 : Clight.eval_expr _ _ _ _ (to_clight_expr b) ?v2, Hb0 : Cop.sem_binary_operation _ _ _ _ ?v2 _ _ = Some _ |- _ =>
          inv_eval He1; eapply Clight.eval_Ebinop; [apply Clight.eval_Econst_int | exact He2|];
          rewrite !to_clight_expr_typeof in Hb0 |- *; rewrite Etb in Hb0 |- *; cbn [clight_typeof] in Hb0 |- *;
          eapply sem_binop_float_promote_l with (fsz := BF64); [exact Hfl | exact (promote_int_const_f64_cast va sza sga m Hz) | exact Hb0] end.
      * destruct b as [vb [|szb sgb [|]| | | | | | |]| | | | | | | | | | | | |]; try exact (Hbase v Hv).
        cbn [promote_int_const_f32_clight] in Hv; destruct (z_in_int_btype vb (BTint szb sgb false) && Z.ltb (Z.abs vb) 16777216) eqn:Hz; [|exact (Hbase v Hv)].
        apply andb_true_iff in Hz as [Hz Hab]; apply Z.ltb_lt in Hab; apply Hbase; simpl in Hv |- *; inv_eval Hv;
        lazymatch goal with He1 : Clight.eval_expr _ _ _ _ (to_clight_expr a) ?v1, He2 : Clight.eval_expr _ _ _ _ (Clight.Econst_single _ _) _, Hb0 : Cop.sem_binary_operation _ _ ?v1 _ _ _ _ = Some _ |- _ =>
          inv_eval He2; eapply Clight.eval_Ebinop; [exact He1 | apply Clight.eval_Econst_int|];
          rewrite !to_clight_expr_typeof in Hb0 |- *; rewrite Eta in Hb0 |- *; cbn [clight_typeof] in Hb0 |- *;
          eapply sem_binop_float_promote_r with (fsz := BF32); [exact Hfl | exact (promote_int_const_f32_cast vb szb sgb m Hz Hab) | exact Hb0] end.
      * destruct b as [vb [|szb sgb [|]| | | | | | |]| | | | | | | | | | | | |]; try exact (Hbase v Hv).
        cbn [promote_int_const_f64_clight] in Hv; destruct (z_in_int_btype vb (BTint szb sgb false)) eqn:Hz; [|exact (Hbase v Hv)].
        apply Hbase; simpl in Hv |- *; inv_eval Hv;
        lazymatch goal with He1 : Clight.eval_expr _ _ _ _ (to_clight_expr a) ?v1, He2 : Clight.eval_expr _ _ _ _ (Clight.Econst_float _ _) _, Hb0 : Cop.sem_binary_operation _ _ ?v1 _ _ _ _ = Some _ |- _ =>
          inv_eval He2; eapply Clight.eval_Ebinop; [exact He1 | apply Clight.eval_Econst_int|];
          rewrite !to_clight_expr_typeof in Hb0 |- *; rewrite Eta in Hb0 |- *; cbn [clight_typeof] in Hb0 |- *;
          eapply sem_binop_float_promote_r with (fsz := BF64); [exact Hfl | exact (promote_int_const_f64_cast vb szb sgb m Hz) | exact Hb0] end.
  - destruct IHex as [IHe _]; split; intros;
      [inv_eval H; eapply Clight.eval_Ecast;
        [apply IHe; eassumption
        |lazymatch goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
           rewrite to_clight_expr_typeof, norm_tierd_uac_expr_typeof in Hc; rewrite to_clight_expr_typeof; exact Hc end]
      |inv H].
  - destruct IHex as [IHe _]; split; intros;
      [inv H; eapply Clight.eval_Elvalue; [|eassumption];
       lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Efield _ _ _) _ _ _ |- _ =>
         inv Hlv;
         [eapply Clight.eval_Efield_struct; [apply IHe; eassumption | rewrite to_clight_expr_typeof, norm_tierd_uac_expr_typeof in *; eassumption | eassumption | eassumption]
         |eapply Clight.eval_Efield_union; [apply IHe; eassumption | rewrite to_clight_expr_typeof, norm_tierd_uac_expr_typeof in *; eassumption | eassumption | eassumption]] end
      |inv H;
        [eapply Clight.eval_Efield_struct; [apply IHe; eassumption | rewrite to_clight_expr_typeof, norm_tierd_uac_expr_typeof in *; eassumption | eassumption | eassumption]
        |eapply Clight.eval_Efield_union; [apply IHe; eassumption | rewrite to_clight_expr_typeof, norm_tierd_uac_expr_typeof in *; eassumption | eassumption | eassumption]]].
Qed.

Lemma eval_exprlist_uac_clight : forall ge e le m args tyargs vargs,
  Clight.eval_exprlist ge e le m (map to_clight_expr (map norm_tierd_uac_expr_clight args)) tyargs vargs ->
  Clight.eval_exprlist ge e le m (map to_clight_expr args) tyargs vargs.
Proof.
  intros ge e le m args; induction args as [|a atl IH]; intros tyargs vargs Hel; simpl in *;
    inv Hel; [constructor|].
  econstructor;
    [apply (proj1 (norm_tierd_uac_expr_sound ge e le m a)); eassumption
    |lazymatch goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
       rewrite to_clight_expr_typeof, norm_tierd_uac_expr_typeof in Hc; rewrite to_clight_expr_typeof; exact Hc end
    |apply IH; eassumption].
Qed.

Theorem norm_tierd_uac_const_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_uac_const_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierd_uac_const_clight] in *; try exact Hx.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sassign;
      [apply (proj2 (norm_tierd_uac_expr_sound ge e _ _ l)); eassumption
      |apply (proj1 (norm_tierd_uac_expr_sound ge e _ _ r)); eassumption
      |repeat rewrite to_clight_expr_typeof in *; rewrite !norm_tierd_uac_expr_typeof in *; eassumption
      |repeat rewrite to_clight_expr_typeof in *; rewrite !norm_tierd_uac_expr_typeof in *; eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sset;
      apply (proj1 (norm_tierd_uac_expr_sound ge e _ _ r)); eassumption.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Scall;
      [repeat rewrite to_clight_expr_typeof in *; rewrite !norm_tierd_uac_expr_typeof in *; eassumption
      |apply (proj1 (norm_tierd_uac_expr_sound ge e _ _ f)); eassumption
      |apply eval_exprlist_uac_clight; eassumption
      |eassumption | eassumption | eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [change (to_clight_expr a :: nil) with (map to_clight_expr (a :: nil));
       apply eval_exprlist_uac_clight; eassumption
      |eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [change (to_clight_expr a :: to_clight_expr r :: nil) with (map to_clight_expr (a :: r :: nil));
       apply eval_exprlist_uac_clight; eassumption
      |eassumption].
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sifthenelse;
      [apply (proj1 (norm_tierd_uac_expr_sound ge e _ _ c)); eassumption
      |repeat rewrite to_clight_expr_typeof in *; rewrite !norm_tierd_uac_expr_typeof in *; eassumption
      |destruct b; [apply IHs1 | apply IHs2]; eassumption].
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor;
      [apply (proj1 (norm_tierd_uac_expr_sound ge e _ _ c)); eassumption
      |repeat rewrite to_clight_expr_typeof in *; rewrite !norm_tierd_uac_expr_typeof in *; eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - lazymatch goal with |- ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (KSReturn ?oe)) _ _ _ _ =>
      destruct oe as [a|]; [|exact Hx]; simpl in Hx |- *; inv Hx;
      rewrite !to_clight_expr_typeof, norm_tierd_uac_expr_typeof, <- (to_clight_expr_typeof a);
      eapply ClightBigstep.exec_Sreturn_some; apply (proj1 (norm_tierd_uac_expr_sound ge e _ _ a)); eassumption end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 4. CIL volatile-load temp-copy collapsing (`freertos/tasks.c`)            *)
(* ========================================================================= *)

Fixpoint cil_expr_reads_id (id : ident) (e : cil_expr) : bool :=
  match e with
  | CETemp tid _ => Pos.eqb (pos_of_z tid) id
  | CEDeref a _ | CEAddrof a _ | CEUnop _ a _ | CECast a _
  | CEField a _ _ | CEBitfield a _ _ => cil_expr_reads_id id a
  | CEBinop _ a b _ => cil_expr_reads_id id a || cil_expr_reads_id id b
  | CECond c t f _ => cil_expr_reads_id id c || cil_expr_reads_id id t || cil_expr_reads_id id f
  | _ => false
  end.

Fixpoint cil_lval_reads_id (id : ident) (lv : cil_lval) : bool :=
  match lv with
  | CLVar _ _ => false
  | CLDeref a _ => cil_expr_reads_id id a
  | CLField b _ _ | CLBitfield b _ _ => cil_lval_reads_id id b
  end.

Fixpoint cil_stmt_reads_id (id : ident) (s : cil_stmt) : bool :=
  match s with
  | CSAssign lv r => cil_lval_reads_id id lv || cil_expr_reads_id id r
  | CSSetTemp _ r => cil_expr_reads_id id r
  | CSCall _ fn args => cil_expr_reads_id id fn || existsb (cil_expr_reads_id id) args
  | CSVolatileLoad _ a _ => cil_expr_reads_id id a
  | CSVolatileStore a r _ => cil_expr_reads_id id a || cil_expr_reads_id id r
  | CSSeq a b => cil_stmt_reads_id id a || cil_stmt_reads_id id b
  | CSIf c t f => cil_expr_reads_id id c || cil_stmt_reads_id id t || cil_stmt_reads_id id f
  | CSLoop b i => cil_stmt_reads_id id b || cil_stmt_reads_id id i
  | CSSwitch c cs =>
      cil_expr_reads_id id c ||
      (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_reads_id id b || go tl end) cs
  | CSReturn (Some e) => cil_expr_reads_id id e
  | CSLabel _ b => cil_stmt_reads_id id b
  | _ => false
  end.

Definition cil_cases_reads_id (id : ident) (cs : list (option Z * cil_stmt)) : bool :=
  (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_reads_id id b || go tl end) cs.

Definition is_ptr_vload_copy_rhs_cil (k1 : Z) (e : cil_expr) : bool :=
  match e with
  | CETemp k1' _ => Pos.eqb (pos_of_z k1) (pos_of_z k1')
  | CECast (CETemp k1' ty1) ty2 =>
      Pos.eqb (pos_of_z k1) (pos_of_z k1') && is_ptr_btype ty1 && is_ptr_btype ty2
  | _ => false
  end.

Fixpoint norm_tierd_vload_copy_cil_aux (after : ident -> bool) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq (CSVolatileLoad k1 addr ty) rest =>
      let rest' := norm_tierd_vload_copy_cil_aux after rest in
      if Z.gtb k1 0 && negb (after (pos_of_z k1)) then
        match rest' with
        | CSSetTemp k2 rhs =>
            if Z.gtb k2 0 && is_ptr_vload_copy_rhs_cil k1 rhs &&
               negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) then
              CSVolatileLoad k2 addr ty
            else CSSeq (CSVolatileLoad k1 addr ty) rest'
        | CSSeq (CSSetTemp k2 rhs) tl =>
            if Z.gtb k2 0 && is_ptr_vload_copy_rhs_cil k1 rhs &&
               negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
               negb (cil_stmt_reads_id (pos_of_z k1) tl) then
              CSSeq (CSVolatileLoad k2 addr ty) tl
            else CSSeq (CSVolatileLoad k1 addr ty) rest'
        | _ => CSSeq (CSVolatileLoad k1 addr ty) rest'
        end
      else CSSeq (CSVolatileLoad k1 addr ty) rest'
  | CSSeq a b =>
      let b' := norm_tierd_vload_copy_cil_aux after b in
      let la := fun id => cil_stmt_reads_id id b' || after id in
      CSSeq (norm_tierd_vload_copy_cil_aux la a) b'
  | CSIf c t f =>
      CSIf c (norm_tierd_vload_copy_cil_aux after t) (norm_tierd_vload_copy_cil_aux after f)
  | CSLoop b i =>
      let la := fun id => cil_stmt_reads_id id b || cil_stmt_reads_id id i || after id in
      CSLoop (norm_tierd_vload_copy_cil_aux la b) (norm_tierd_vload_copy_cil_aux la i)
  | CSSwitch c cs =>
      let la := fun id => cil_cases_reads_id id cs || after id in
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_vload_copy_cil_aux la b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierd_vload_copy_cil_aux after b)
  | other => other
  end.

Definition norm_tierd_vload_copy_cil (s : cil_stmt) : cil_stmt :=
  norm_tierd_vload_copy_cil_aux (fun _ => false) s.

Lemma sem_cast_ptr_ptr_inv : forall t1 t2 v m v2,
  is_ptr_btype t1 = true ->
  is_ptr_btype t2 = true ->
  Cop.sem_cast v (to_ctype t1) (to_ctype t2) m = Some v2 ->
  v2 = v.
Proof.
  intros [| | | |p1 v1| | | |] [| | | |p2 v2'| | | |] v m v2 Ht1 Ht2 Hc;
    simpl in Ht1, Ht2; try discriminate.
  unfold Cop.sem_cast in Hc; simpl in Hc; change Archi.ptr64 with true in Hc.
  destruct v; simpl in Hc; try discriminate; inv Hc; reflexivity.
Qed.

Lemma eval_ptr_vload_copy_rhs_inv : forall ge e le m k1 rhs vres v2,
  is_ptr_vload_copy_rhs_cil k1 rhs = true ->
  Maps.PTree.get (pos_of_z k1) le = Some vres ->
  Clight.eval_expr ge e le m (cil_to_clight_expr rhs) v2 ->
  v2 = vres.
Proof.
  intros ge e le m k1 rhs vres v2 Hr Hget Hev.
  destruct rhs as [| | | | |k1' ty1| | | | |e0 ty2| | | | | |]; simpl in Hr; try discriminate.
  - apply Pos.eqb_eq in Hr; simpl in Hev; inv_eval Hev;
      lazymatch goal with Hg : Maps.PTree.get (pos_of_z k1') le = Some v2 |- _ =>
        rewrite <- Hr, Hget in Hg; inv Hg; reflexivity end.
  - destruct e0 as [| | | | |k1' ty1| | | | | | | | | | |]; simpl in Hr; try discriminate.
    repeat rewrite andb_true_iff in Hr; destruct Hr as [[Hk Ht1] Ht2]; apply Pos.eqb_eq in Hk.
    simpl in Hev; inv_eval Hev;
      lazymatch goal with H0 : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?v0,
                          Hc : Cop.sem_cast ?v0 _ _ _ = Some v2 |- _ =>
        inv_eval H0;
        lazymatch goal with Hg : Maps.PTree.get (pos_of_z k1') le = Some v0 |- _ =>
          rewrite <- Hk, Hget in Hg; inv Hg;
          exact (sem_cast_ptr_ptr_inv _ _ _ _ _ Ht1 Ht2 Hc) end end.
Qed.

Definition cil_te_sim_fwd (fe : Clight.genv -> Clight.function -> list val -> mem -> Clight.env -> Clight.temp_env -> mem -> Prop)
  (ge : Clight.genv) (e : Clight.env) (s1 s2 : cil_stmt) (P : ident -> Prop) : Prop :=
  forall le1 le2 m tr le1' m' out,
  ClightBigstep.exec_stmt fe ge e le1 m (cil_to_clight_stmt s1) tr le1' m' out ->
  te_agree_on (fun id => cil_stmt_reads_id id s1 = true \/ P id) le1 le2 ->
  exists le2',
    ClightBigstep.exec_stmt fe ge e le2 m (cil_to_clight_stmt s2) tr le2' m' out /\
    te_agree_on P le1' le2'.

Lemma cil_eval_expr_te_agree_raw :
  forall ge e m le1 le2,
    (forall a v,
      Clight.eval_expr ge e le1 m a v ->
      forall ce, a = cil_to_clight_expr ce ->
      (forall id, cil_expr_reads_id id ce = true -> Maps.PTree.get id le1 = Maps.PTree.get id le2) ->
      Clight.eval_expr ge e le2 m a v) /\
    (forall a loc ofs bf,
      Clight.eval_lvalue ge e le1 m a loc ofs bf ->
      forall ce, a = cil_to_clight_expr ce ->
      (forall id, cil_expr_reads_id id ce = true -> Maps.PTree.get id le1 = Maps.PTree.get id le2) ->
      Clight.eval_lvalue ge e le2 m a loc ofs bf).
Proof.
  intros ge e m le1 le2; apply Clight.eval_expr_lvalue_ind; intros;
    try (constructor; assumption); try (econstructor; eassumption).
  - destruct ce; simpl in H0; try discriminate; inv H0; constructor; rewrite <- H1; [exact H | simpl; apply Pos.eqb_refl].
  - destruct ce; simpl in H1; try discriminate; inv H1; constructor; eapply H0; [reflexivity | exact H2].
  - destruct ce; simpl in H2; try discriminate; inv H2; econstructor; [eapply H0; [reflexivity | exact H3] | exact H1].
  - destruct ce; simpl in H4; try discriminate; inv H4; econstructor;
      [eapply H0; [reflexivity | intros id Hid; apply H5; simpl; rewrite Hid; reflexivity]
      |eapply H2; [reflexivity | intros id Hid; apply H5; simpl; rewrite Hid, orb_true_r; reflexivity]
      |exact H3].
  - destruct ce; simpl in H2; try discriminate; inv H2; econstructor; [eapply H0; [reflexivity | exact H3] | exact H1].
  - econstructor; [eapply H0; eassumption | exact H1].
  - destruct ce; simpl in H1; try discriminate; inv H1; constructor; eapply H0; [reflexivity | exact H2].
  - destruct ce; simpl in H4; try discriminate; inv H4;
      eapply Clight.eval_Efield_struct; [eapply H0; [reflexivity | exact H5] | exact H1 | exact H2 | exact H3].
  - destruct ce; simpl in H4; try discriminate; inv H4;
      eapply Clight.eval_Efield_union; [eapply H0; [reflexivity | exact H5] | exact H1 | exact H2 | exact H3].
Qed.

Lemma cil_eval_expr_te_agree : forall ge e m le1 le2 ex,
  (forall v, Clight.eval_expr ge e le1 m (cil_to_clight_expr ex) v ->
     (forall id, cil_expr_reads_id id ex = true -> Maps.PTree.get id le1 = Maps.PTree.get id le2) ->
     Clight.eval_expr ge e le2 m (cil_to_clight_expr ex) v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge e le1 m (cil_to_clight_expr ex) loc ofs bf ->
     (forall id, cil_expr_reads_id id ex = true -> Maps.PTree.get id le1 = Maps.PTree.get id le2) ->
     Clight.eval_lvalue ge e le2 m (cil_to_clight_expr ex) loc ofs bf).
Proof.
  intros ge e m le1 le2 ex; split; intros;
    [eapply (proj1 (cil_eval_expr_te_agree_raw ge e m le1 le2)); [eassumption | reflexivity | assumption]
    |eapply (proj2 (cil_eval_expr_te_agree_raw ge e m le1 le2)); [eassumption | reflexivity | assumption]].
Qed.

Lemma cil_lval_to_expr_reads_id : forall id lv,
  cil_expr_reads_id id (cil_lval_to_expr lv) = cil_lval_reads_id id lv.
Proof.
  intros id; induction lv; simpl; try reflexivity; exact IHlv.
Qed.

Lemma cil_eval_lval_te_agree : forall ge e m le1 le2 lv loc ofs bf,
  Clight.eval_lvalue ge e le1 m (cil_to_clight_expr (cil_lval_to_expr lv)) loc ofs bf ->
  (forall id, cil_lval_reads_id id lv = true -> Maps.PTree.get id le1 = Maps.PTree.get id le2) ->
  Clight.eval_lvalue ge e le2 m (cil_to_clight_expr (cil_lval_to_expr lv)) loc ofs bf.
Proof.
  intros ge e m le1 le2 lv loc ofs bf Hlv Hag.
  apply (proj2 (cil_eval_expr_te_agree ge e m le1 le2 (cil_lval_to_expr lv)));
    [exact Hlv | intros id Hid; apply Hag; rewrite <- cil_lval_to_expr_reads_id; exact Hid].
Qed.

Lemma cil_eval_exprlist_te_agree : forall ge e m le1 le2 args tyargs vargs,
  Clight.eval_exprlist ge e le1 m (map cil_to_clight_expr args) tyargs vargs ->
  (forall id, existsb (cil_expr_reads_id id) args = true -> Maps.PTree.get id le1 = Maps.PTree.get id le2) ->
  Clight.eval_exprlist ge e le2 m (map cil_to_clight_expr args) tyargs vargs.
Proof.
  intros ge e m le1 le2 args; induction args as [|a atl IH]; intros tyargs vargs Hel Hag;
    simpl in *; inv Hel; [constructor|].
  econstructor;
    [apply (proj1 (cil_eval_expr_te_agree ge e m le1 le2 a));
       [eassumption | intros id Hid; apply Hag; rewrite Hid; reflexivity]
    |eassumption
    |apply IH; [eassumption | intros id Hid; apply Hag; rewrite Hid, orb_true_r; reflexivity]].
Qed.

Fixpoint cil_to_labeled_statements (cs : list (option Z * cil_stmt)) : Clight.labeled_statements :=
  match cs with
  | nil => Clight.LSnil
  | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (cil_to_labeled_statements tl)
  end.

Fixpoint seq_of_cil_cases (cs : list (option Z * cil_stmt)) : cil_stmt :=
  match cs with
  | nil => CSSkip
  | (_, b) :: tl => CSSeq b (seq_of_cil_cases tl)
  end.

Lemma cil_to_clight_seq_of_cases : forall cs,
  Clight.seq_of_labeled_statement (cil_to_labeled_statements cs) =
  cil_to_clight_stmt (seq_of_cil_cases cs).
Proof.
  induction cs as [|[k b] tl IH]; simpl; [reflexivity|].
  destruct k; simpl; rewrite IH; reflexivity.
Qed.

Lemma cil_stmt_reads_id_seq_cases : forall id cs,
  cil_stmt_reads_id id (seq_of_cil_cases cs) = cil_cases_reads_id id cs.
Proof.
  intros id; induction cs as [|[k b] tl IH]; simpl; [reflexivity|].
  rewrite IH; reflexivity.
Qed.

Lemma select_switch_default_cil_cases : forall cs,
  exists cs',
    Clight.select_switch_default (cil_to_labeled_statements cs) = cil_to_labeled_statements cs' /\
    (forall id, cil_cases_reads_id id cs' = true -> cil_cases_reads_id id cs = true).
Proof.
  induction cs as [|[k b] tl IH]; simpl.
  - exists nil; split; [reflexivity | intros; discriminate].
  - destruct k; simpl.
    + destruct IH as [cs' [Heq Hsub]]; exists cs'; split;
        [exact Heq | intros id Hid; rewrite (Hsub id Hid), orb_true_r; reflexivity].
    + exists ((None, b) :: tl); split; [reflexivity | intros id Hid; exact Hid].
Qed.

Lemma select_switch_case_cil_cases : forall n cs,
  match Clight.select_switch_case n (cil_to_labeled_statements cs) with
  | None => True
  | Some sl =>
      exists cs',
        sl = cil_to_labeled_statements cs' /\
        (forall id, cil_cases_reads_id id cs' = true -> cil_cases_reads_id id cs = true)
  end.
Proof.
  intros n; induction cs as [|[k b] tl IH]; simpl; [exact I|].
  destruct k as [kv|]; simpl.
  - destruct (zeq kv n).
    + exists ((Some kv, b) :: tl); split; [reflexivity | intros id Hid; exact Hid].
    + destruct (Clight.select_switch_case n (cil_to_labeled_statements tl)); [|exact I].
      destruct IH as [cs' [Heq Hsub]]; exists cs'; split;
        [exact Heq | intros id Hid; rewrite (Hsub id Hid), orb_true_r; reflexivity].
  - destruct (Clight.select_switch_case n (cil_to_labeled_statements tl)); [|exact I].
    destruct IH as [cs' [Heq Hsub]]; exists cs'; split;
      [exact Heq | intros id Hid; rewrite (Hsub id Hid), orb_true_r; reflexivity].
Qed.

Lemma select_switch_cil_cases : forall n cs,
  exists cs',
    Clight.select_switch n (cil_to_labeled_statements cs) = cil_to_labeled_statements cs' /\
    (forall id, cil_cases_reads_id id cs' = true -> cil_cases_reads_id id cs = true).
Proof.
  intros n cs; unfold Clight.select_switch.
  pose proof (select_switch_case_cil_cases n cs) as Hc.
  destruct (Clight.select_switch_case n (cil_to_labeled_statements cs));
    [exact Hc | apply select_switch_default_cil_cases].
Qed.

Lemma cil_exec_stmt_te_agree : forall fe ge e cs le1 le_tgt m tr le1' m' out,
  ClightBigstep.exec_stmt fe ge e le1 m (cil_to_clight_stmt cs) tr le1' m' out ->
  forall P : ident -> Prop,
    (forall id, cil_stmt_reads_id id cs = true -> P id) ->
    te_agree_on P le1 le_tgt ->
    exists le_tgt',
      ClightBigstep.exec_stmt fe ge e le_tgt m (cil_to_clight_stmt cs) tr le_tgt' m' out /\
      te_agree_on P le1' le_tgt'.
Proof.
  intros fe ge e cs le1 le_tgt m tr le1' m' out Hx.
  remember (cil_to_clight_stmt cs) as s eqn:Hs.
  revert cs Hs le_tgt; induction Hx; intros cs Hs le_tgt P Hread Hag;
    destruct cs as [|clv cr|ctid cr|coret cfn cargs|cdst cva cvt|cva cvr cvt|cs1 cs2|cc ct cf|cbd cic|cc ccs| | |coe| | | |clbl cbd];
    try (destruct coe as [cre|]);
    simpl in Hs; try discriminate; inv Hs;
    try (exists le_tgt; split; [constructor | exact Hag]; fail).
  - exists le_tgt; split; [|exact Hag].
    eapply ClightBigstep.exec_Sassign;
      [eapply cil_eval_lval_te_agree; [exact H | intros id Hid; apply Hag, Hread; simpl; rewrite Hid; reflexivity]
      |eapply (proj1 (cil_eval_expr_te_agree ge e m _ le_tgt cr)); [exact H0 | intros id Hid; apply Hag, Hread; simpl; rewrite Hid, orb_true_r; reflexivity]
      |exact H1 | exact H2].
  - exists (Maps.PTree.set (pos_of_z ctid) v le_tgt); split;
      [constructor; eapply (proj1 (cil_eval_expr_te_agree ge e m _ le_tgt cr)); [exact H | intros id Hid; apply Hag, Hread; simpl; exact Hid]
      |apply te_agree_on_set_same; exact Hag].
  - exists (Clight.set_opttemp (option_map pos_of_z coret) vres le_tgt); split.
    + eapply ClightBigstep.exec_Scall;
        [exact H
        |eapply (proj1 (cil_eval_expr_te_agree ge e m _ le_tgt cfn)); [exact H0 | intros id Hid; apply Hag, Hread; simpl; rewrite Hid; reflexivity]
        |eapply cil_eval_exprlist_te_agree; [exact H1 | intros id Hid; apply Hag, Hread; simpl; rewrite Hid, orb_true_r; reflexivity]
        |exact H2 | exact H3 | exact H4].
    + destruct coret; simpl; [apply te_agree_on_set_same; exact Hag | exact Hag].
  - exists (Clight.set_opttemp (Some (pos_of_z cdst)) vres le_tgt); split.
    + eapply ClightBigstep.exec_Sbuiltin;
        [eapply cil_eval_exprlist_te_agree with (args := [cva]);
           [exact H | intros id Hid; apply Hag, Hread; simpl in *; rewrite orb_false_r in Hid; exact Hid]
        |exact H0].
    + simpl; apply te_agree_on_set_same; exact Hag.
  - exists le_tgt; split; [|exact Hag].
    change le_tgt with (Clight.set_opttemp None vres le_tgt).
    eapply ClightBigstep.exec_Sbuiltin;
      [eapply cil_eval_exprlist_te_agree with (args := [cva; cvr]);
         [exact H | intros id Hid; apply Hag, Hread; simpl in *; rewrite orb_false_r in Hid; exact Hid]
      |exact H0].
  - destruct (IHHx1 cs1 eq_refl le_tgt P (fun id Hid => Hread id (ltac:(simpl; rewrite Hid; reflexivity))) Hag)
      as [lem [H1 Hag1]].
    destruct (IHHx2 cs2 eq_refl lem P (fun id Hid => Hread id (ltac:(simpl; rewrite Hid, orb_true_r; reflexivity))) Hag1)
      as [le_tgt' [H2 Hag2]].
    exists le_tgt'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2].
  - destruct (IHHx cs1 eq_refl le_tgt P (fun id Hid => Hread id (ltac:(simpl; rewrite Hid; reflexivity))) Hag)
      as [le_tgt' [H1 Hag1]].
    exists le_tgt'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Hag1].
  - destruct b.
    + destruct (IHHx ct eq_refl le_tgt P (fun id Hid => Hread id (ltac:(simpl; rewrite Hid, orb_true_r; reflexivity))) Hag)
        as [le_tgt' [H1 Hag1]].
      exists le_tgt'; split; [|exact Hag1]; eapply ClightBigstep.exec_Sifthenelse with (b := true);
        [eapply (proj1 (cil_eval_expr_te_agree ge e m _ le_tgt cc)); [exact H | intros id Hid; apply Hag, Hread; simpl; rewrite Hid; reflexivity]
        |exact H0 | exact H1].
    + destruct (IHHx cf eq_refl le_tgt P (fun id Hid => Hread id (ltac:(simpl; rewrite Hid, orb_true_r; reflexivity))) Hag)
        as [le_tgt' [H1 Hag1]].
      exists le_tgt'; split; [|exact Hag1]; eapply ClightBigstep.exec_Sifthenelse with (b := false);
        [eapply (proj1 (cil_eval_expr_te_agree ge e m _ le_tgt cc)); [exact H | intros id Hid; apply Hag, Hread; simpl; rewrite Hid; reflexivity]
        |exact H0 | exact H1].
  - exists le_tgt; split; [|exact Hag].
    constructor; eapply (proj1 (cil_eval_expr_te_agree ge e m _ le_tgt cre));
      [exact H | intros id Hid; apply Hag, Hread; simpl; exact Hid].
  - destruct (IHHx cbd eq_refl le_tgt P (fun id Hid => Hread id (ltac:(simpl; rewrite Hid; reflexivity))) Hag)
      as [le_tgt' [H1 Hag1]].
    exists le_tgt'; split; [eapply ClightBigstep.exec_Sloop_stop1; eassumption | exact Hag1].
  - destruct (IHHx1 cbd eq_refl le_tgt P (fun id Hid => Hread id (ltac:(simpl; rewrite Hid; reflexivity))) Hag)
      as [lem [H1 Hag1]].
    destruct (IHHx2 cic eq_refl lem P (fun id Hid => Hread id (ltac:(simpl; rewrite Hid, orb_true_r; reflexivity))) Hag1)
      as [le_tgt' [H2 Hag2]].
    exists le_tgt'; split; [eapply ClightBigstep.exec_Sloop_stop2; eassumption | exact Hag2].
  - destruct (IHHx1 cbd eq_refl le_tgt P (fun id Hid => Hread id (ltac:(simpl; rewrite Hid; reflexivity))) Hag)
      as [lem [H1 Hag1]].
    destruct (IHHx2 cic eq_refl lem P (fun id Hid => Hread id (ltac:(simpl; rewrite Hid, orb_true_r; reflexivity))) Hag1)
      as [lem2 [H2 Hag2]].
    destruct (IHHx3 (CSLoop cbd cic) eq_refl lem2 P Hread Hag2) as [le_tgt' [H3 Hag3]].
    exists le_tgt'; split; [eapply ClightBigstep.exec_Sloop_loop; eassumption | exact Hag3].
  - change (fix go (l : list (option Z * cil_stmt)) : Clight.labeled_statements :=
              match l with nil => Clight.LSnil | (k, b0) :: tl => Clight.LScons k (cil_to_clight_stmt b0) (go tl) end)
      with cil_to_labeled_statements in Hx, IHHx |- *.
    destruct (select_switch_cil_cases n ccs) as [ccs' [Hsel Hsub]].
    rewrite Hsel, cil_to_clight_seq_of_cases in Hx, IHHx.
    destruct (IHHx (seq_of_cil_cases ccs') eq_refl le_tgt P
                (fun id Hid => Hread id (ltac:(simpl; rewrite cil_stmt_reads_id_seq_cases in Hid;
                                               change (fix go l := match l with nil => false | (_, b0) :: tl => cil_stmt_reads_id id b0 || go tl end) with (cil_cases_reads_id id);
                                               rewrite (Hsub id Hid), orb_true_r; reflexivity))) Hag)
      as [le_tgt' [Hs' Hag']].
    exists le_tgt'; split; [|exact Hag'].
    eapply ClightBigstep.exec_Sswitch;
      [eapply (proj1 (cil_eval_expr_te_agree ge e m _ le_tgt cc)); [exact H | intros id Hid; apply Hag, Hread; simpl; rewrite Hid; reflexivity]
      |exact H0
      |rewrite Hsel, cil_to_clight_seq_of_cases; exact Hs'].
Qed.

Lemma cil_te_sim_fwd_id : forall fe ge e s P,
  cil_te_sim_fwd fe ge e s s P.
Proof.
  intros fe ge e s P le1 le2 m tr le1' m' out Hx Hag.
  destruct (cil_exec_stmt_te_agree fe ge e s le1 le2 m tr le1' m' out Hx
              (fun id => cil_stmt_reads_id id s = true \/ P id)
              (fun id Hid => or_introl Hid) Hag) as [le2' [Hx2 Hag2]].
  exists le2'; split; [exact Hx2 | intros id Hp; apply Hag2; right; exact Hp].
Qed.

Lemma cil_te_sim_fwd_seq : forall fe ge e a1 a2 b1 b2 P,
  cil_te_sim_fwd fe ge e a1 a2 (fun id => cil_stmt_reads_id id b1 = true \/ P id) ->
  cil_te_sim_fwd fe ge e b1 b2 P ->
  cil_te_sim_fwd fe ge e (CSSeq a1 b1) (CSSeq a2 b2) P.
Proof.
  intros fe ge e a1 a2 b1 b2 P Ha Hb le1 le2 m tr le1' m' out Hx Hag.
  assert (Hag1 : te_agree_on (fun id => cil_stmt_reads_id id a1 = true \/ (cil_stmt_reads_id id b1 = true \/ P id)) le1 le2)
    by (intros id [H1|[H2|Hp]]; apply Hag; [left; simpl; rewrite H1; reflexivity | left; simpl; rewrite H2, orb_true_r; reflexivity | right; exact Hp]).
  simpl in Hx; inv Hx.
  - lazymatch goal with
    | H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt a1) _ _ _ ClightBigstep.Out_normal,
      H2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt b1) _ _ _ _ |- _ =>
      destruct (Ha _ le2 _ _ _ _ _ H1 Hag1) as [lem [Ha2 Hagm]];
      destruct (Hb _ lem _ _ _ _ _ H2 Hagm) as [le2' [Hb2 Hag2]];
      exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2] end.
  - lazymatch goal with
    | H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt a1) _ _ _ _ |- _ =>
      destruct (Ha _ le2 _ _ _ _ _ H1 Hag1) as [le2' [Ha2 Hag2]];
      exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_2; eassumption | intros id Hp; apply Hag2; right; exact Hp] end.
Qed.

Lemma cil_te_sim_fwd_if : forall fe ge e c t1 t2 f1 f2 P,
  cil_te_sim_fwd fe ge e t1 t2 P ->
  cil_te_sim_fwd fe ge e f1 f2 P ->
  cil_te_sim_fwd fe ge e (CSIf c t1 f1) (CSIf c t2 f2) P.
Proof.
  intros fe ge e c t1 t2 f1 f2 P Ht Hf le1 le2 m tr le1' m' out Hx Hag; simpl in Hx; inv Hx; destruct b.
  - lazymatch goal with
    | Hev : Clight.eval_expr _ _ _ _ (cil_to_clight_expr c) _,
      Hbv : Cop.bool_val _ _ _ = Some _,
      Hs  : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      assert (Hagt : te_agree_on (fun id => cil_stmt_reads_id id t1 = true \/ P id) le1 le2)
        by (intros id [H1|Hp]; apply Hag; [left; simpl; rewrite H1, orb_true_r; reflexivity | right; exact Hp]);
      destruct (Ht _ le2 _ _ _ _ _ Hs Hagt) as [le2' [Ht2 Hag2]];
      exists le2'; split; [|exact Hag2]; simpl; eapply ClightBigstep.exec_Sifthenelse with (b := true);
      [apply (proj1 (cil_eval_expr_te_agree ge e m le1 le2 c)); [exact Hev | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]
      |exact Hbv | exact Ht2] end.
  - lazymatch goal with
    | Hev : Clight.eval_expr _ _ _ _ (cil_to_clight_expr c) _,
      Hbv : Cop.bool_val _ _ _ = Some _,
      Hs  : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      assert (Hagf : te_agree_on (fun id => cil_stmt_reads_id id f1 = true \/ P id) le1 le2)
        by (intros id [H1|Hp]; apply Hag; [left; simpl; rewrite H1, orb_true_r; reflexivity | right; exact Hp]);
      destruct (Hf _ le2 _ _ _ _ _ Hs Hagf) as [le2' [Hf2 Hag2]];
      exists le2'; split; [|exact Hag2]; simpl; eapply ClightBigstep.exec_Sifthenelse with (b := false);
      [apply (proj1 (cil_eval_expr_te_agree ge e m le1 le2 c)); [exact Hev | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]
      |exact Hbv | exact Hf2] end.
Qed.

Lemma cil_te_sim_fwd_loop : forall fe ge e b1 b2 i1 i2 P,
  cil_te_sim_fwd fe ge e b1 b2 (fun id => cil_stmt_reads_id id b1 = true \/ cil_stmt_reads_id id i1 = true \/ P id) ->
  cil_te_sim_fwd fe ge e i1 i2 (fun id => cil_stmt_reads_id id b1 = true \/ cil_stmt_reads_id id i1 = true \/ P id) ->
  cil_te_sim_fwd fe ge e (CSLoop b1 i1) (CSLoop b2 i2) P.
Proof.
  intros fe ge e b1 b2 i1 i2 P Hb Hi le1 le_tgt m tr le1' m' out Hx.
  remember (cil_to_clight_stmt (CSLoop b1 i1)) as sl eqn:Esl.
  revert le_tgt; induction Hx; try discriminate; simpl in Esl; inv Esl; intros le_tgt Hag;
    assert (Hagb : te_agree_on (fun id => cil_stmt_reads_id id b1 = true \/ (cil_stmt_reads_id id b1 = true \/ cil_stmt_reads_id id i1 = true \/ P id)) le le_tgt)
      by (intros id [H1|[H1|[H2|Hp]]]; apply Hag; [left; simpl; rewrite H1; reflexivity | left; simpl; rewrite H1; reflexivity | left; simpl; rewrite H2, orb_true_r; reflexivity | right; exact Hp]).
  - destruct (Hb _ le_tgt _ _ _ _ _ Hx Hagb) as [le2' [Hb2 Hag2]].
    exists le2'; split; [simpl; eapply ClightBigstep.exec_Sloop_stop1; eassumption | intros id Hp; apply Hag2; right; right; exact Hp].
  - destruct (Hb _ le_tgt _ _ _ _ _ Hx1 Hagb) as [lem [Hb2 Hagm]].
    assert (Hagi : te_agree_on (fun id => cil_stmt_reads_id id i1 = true \/ (cil_stmt_reads_id id b1 = true \/ cil_stmt_reads_id id i1 = true \/ P id)) le1 lem)
      by (intros id [H2|Hr]; apply Hagm; [right; left; exact H2 | exact Hr]).
    destruct (Hi _ lem _ _ _ _ _ Hx2 Hagi) as [le2' [Hi2 Hag2]].
    exists le2'; split; [simpl; eapply ClightBigstep.exec_Sloop_stop2; eassumption | intros id Hp; apply Hag2; right; right; exact Hp].
  - destruct (Hb _ le_tgt _ _ _ _ _ Hx1 Hagb) as [lem [Hb2 Hagm]].
    assert (Hagi : te_agree_on (fun id => cil_stmt_reads_id id i1 = true \/ (cil_stmt_reads_id id b1 = true \/ cil_stmt_reads_id id i1 = true \/ P id)) le1 lem)
      by (intros id [H2|Hr]; apply Hagm; [right; left; exact H2 | exact Hr]).
    destruct (Hi _ lem _ _ _ _ _ Hx2 Hagi) as [lem2 [Hi2 Hagm2]].
    assert (Hagl : te_agree_on (fun id => cil_stmt_reads_id id (CSLoop b1 i1) = true \/ P id) le2 lem2)
      by (intros id [Hbi|Hp]; apply Hagm2; [simpl in Hbi; apply orb_true_iff in Hbi as [H1|H2]; [left; exact H1 | right; left; exact H2] | right; right; exact Hp]).
    destruct (IHHx3 Hb Hi eq_refl lem2 Hagl) as [le2' [Hl2 Hag2]].
    exists le2'; split; [simpl; eapply ClightBigstep.exec_Sloop_loop; eassumption | exact Hag2].
Qed.

Lemma cil_te_sim_fwd_cases_seq : forall fe ge e Q cs1 cs2,
  Forall2 (fun p1 p2 => fst p1 = fst p2 /\ cil_te_sim_fwd fe ge e (snd p1) (snd p2) Q) cs1 cs2 ->
  (forall id, cil_cases_reads_id id cs1 = true -> Q id) ->
  forall le1 le2 m tr le1' m' out,
  ClightBigstep.exec_stmt fe ge e le1 m (cil_to_clight_stmt (seq_of_cil_cases cs1)) tr le1' m' out ->
  te_agree_on Q le1 le2 ->
  exists le2',
    ClightBigstep.exec_stmt fe ge e le2 m (cil_to_clight_stmt (seq_of_cil_cases cs2)) tr le2' m' out /\
    te_agree_on Q le1' le2'.
Proof.
  intros fe ge e Q cs1 cs2 Hfa; induction Hfa as [|[k1 b1] [k2 b2] t1 t2 [_ Hsim] Htl IH];
    intros Hsub le1 le2 m tr le1' m' out Hx Hag.
  - simpl in Hx |- *; inv Hx; exists le2; split; [constructor | exact Hag].
  - assert (Hag_b : te_agree_on (fun id => cil_stmt_reads_id id b1 = true \/ Q id) le1 le2)
      by (intros id [Hb|Hq]; apply Hag; [apply Hsub; simpl; rewrite Hb; reflexivity | exact Hq]).
    simpl in Hx |- *; inv Hx.
    + lazymatch goal with
      | H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt b1) _ _ _ ClightBigstep.Out_normal,
        H2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt (seq_of_cil_cases t1)) _ _ _ _ |- _ =>
        destruct (Hsim _ le2 _ _ _ _ _ H1 Hag_b) as [lem [Hb2 Hagm]];
        destruct (IH (fun id Hid => Hsub id (ltac:(simpl; rewrite Hid, orb_true_r; reflexivity))) _ lem _ _ _ _ _ H2 Hagm) as [le2' [Ht2 Hag2]];
        exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2] end.
    + lazymatch goal with
      | H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt b1) _ _ _ _ |- _ =>
        destruct (Hsim _ le2 _ _ _ _ _ H1 Hag_b) as [le2' [Hb2 Hag2]];
        exists le2'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Hag2] end.
Qed.

Lemma select_switch_default_cil_forall2 : forall (R : (option Z * cil_stmt) -> (option Z * cil_stmt) -> Prop) cs1 cs2,
  (forall p1 p2, R p1 p2 -> fst p1 = fst p2) -> Forall2 R cs1 cs2 ->
  exists cs1' cs2',
    Clight.select_switch_default (cil_to_labeled_statements cs1) = cil_to_labeled_statements cs1' /\
    Clight.select_switch_default (cil_to_labeled_statements cs2) = cil_to_labeled_statements cs2' /\
    Forall2 R cs1' cs2' /\ (forall id, cil_cases_reads_id id cs1' = true -> cil_cases_reads_id id cs1 = true).
Proof.
  intros R cs1 cs2 Hfst Hfa; induction Hfa as [|[k1 b1] [k2 b2] t1 t2 Hr Htl IH].
  - exists nil, nil; repeat split; try constructor; intros; discriminate.
  - pose proof (Hfst _ _ Hr) as Hk; simpl in Hk; subst k2; destruct k1 as [kv|]; simpl;
      [destruct IH as [c1' [c2' [Hs1 [Hs2 [Hfa' Hsub]]]]]; exists c1', c2'; repeat split; try assumption;
       intros id Hid; rewrite (Hsub id Hid), orb_true_r; reflexivity
      |exists ((None, b1) :: t1), ((None, b2) :: t2); repeat split; try (constructor; assumption); intros id Hid; exact Hid].
Qed.

Lemma select_switch_case_cil_forall2 : forall (R : (option Z * cil_stmt) -> (option Z * cil_stmt) -> Prop) n cs1 cs2,
  (forall p1 p2, R p1 p2 -> fst p1 = fst p2) -> Forall2 R cs1 cs2 ->
  (Clight.select_switch_case n (cil_to_labeled_statements cs1) = None /\
   Clight.select_switch_case n (cil_to_labeled_statements cs2) = None) \/
  (exists cs1' cs2',
     Clight.select_switch_case n (cil_to_labeled_statements cs1) = Some (cil_to_labeled_statements cs1') /\
     Clight.select_switch_case n (cil_to_labeled_statements cs2) = Some (cil_to_labeled_statements cs2') /\
     Forall2 R cs1' cs2' /\ (forall id, cil_cases_reads_id id cs1' = true -> cil_cases_reads_id id cs1 = true)).
Proof.
  intros R n cs1 cs2 Hfst Hfa; induction Hfa as [|[k1 b1] [k2 b2] t1 t2 Hr Htl IH]; [left; split; reflexivity|].
  pose proof (Hfst _ _ Hr) as Hk; simpl in Hk; subst k2; destruct k1 as [kv|]; simpl.
  - destruct (zeq kv n);
      [right; exists ((Some kv, b1) :: t1), ((Some kv, b2) :: t2); repeat split; try (constructor; assumption); intros id Hid; exact Hid|].
    destruct IH as [[Hn1 Hn2] | [c1' [c2' [Hs1 [Hs2 [Hfa' Hsub]]]]]];
      [left; split; assumption
      |right; exists c1', c2'; repeat split; try assumption; intros id Hid; rewrite (Hsub id Hid), orb_true_r; reflexivity].
  - destruct IH as [[Hn1 Hn2] | [c1' [c2' [Hs1 [Hs2 [Hfa' Hsub]]]]]];
      [left; split; assumption
      |right; exists c1', c2'; repeat split; try assumption; intros id Hid; rewrite (Hsub id Hid), orb_true_r; reflexivity].
Qed.

Lemma cil_te_sim_fwd_switch : forall fe ge e c cs1 cs2 P,
  Forall2 (fun p1 p2 => fst p1 = fst p2 /\ cil_te_sim_fwd fe ge e (snd p1) (snd p2) (fun id => cil_cases_reads_id id cs1 = true \/ P id)) cs1 cs2 ->
  cil_te_sim_fwd fe ge e (CSSwitch c cs1) (CSSwitch c cs2) P.
Proof.
  intros fe ge e c cs1 cs2 P Hfa le1 le2 m tr le1' m' out Hx Hag; simpl in Hx |- *.
  change (fix go (l : list (option Z * cil_stmt)) : Clight.labeled_statements :=
            match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (go tl) end)
    with cil_to_labeled_statements in Hx |- *; inv Hx.
  lazymatch goal with
  | Hev : Clight.eval_expr _ _ _ _ (cil_to_clight_expr c) _,
    Hsg : Cop.sem_switch_arg _ _ = Some ?n,
    Hsw : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement (Clight.select_switch ?n _)) _ _ _ _ |- _ =>
    assert (Hsel : exists cs1' cs2',
      Clight.select_switch n (cil_to_labeled_statements cs1) = cil_to_labeled_statements cs1' /\
      Clight.select_switch n (cil_to_labeled_statements cs2) = cil_to_labeled_statements cs2' /\
      Forall2 (fun p1 p2 => fst p1 = fst p2 /\ cil_te_sim_fwd fe ge e (snd p1) (snd p2) (fun id => cil_cases_reads_id id cs1 = true \/ P id)) cs1' cs2' /\
      (forall id, cil_cases_reads_id id cs1' = true -> cil_cases_reads_id id cs1 = true))
      by (unfold Clight.select_switch;
          destruct (select_switch_case_cil_forall2 _ n cs1 cs2 (fun _ _ H => proj1 H) Hfa)
            as [[Hn1 Hn2] | [c1' [c2' [Hs1 [Hs2 [Hfa' Hsub]]]]]];
          [rewrite Hn1, Hn2; apply select_switch_default_cil_forall2; [intros p1 p2 Hr; exact (proj1 Hr) | exact Hfa]
          |rewrite Hs1, Hs2; exists c1', c2'; repeat split; assumption]);
    destruct Hsel as [cs1' [cs2' [Hs1 [Hs2 [Hfa' Hsub]]]]];
    rewrite Hs1, cil_to_clight_seq_of_cases in Hsw;
    assert (Hagq : te_agree_on (fun id => cil_cases_reads_id id cs1 = true \/ P id) le1 le2)
      by (intros id [Hcs|Hp]; apply Hag;
          [left; simpl; change (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_reads_id id b || go tl end) with (cil_cases_reads_id id); rewrite Hcs, orb_true_r; reflexivity
          |right; exact Hp]);
    destruct (cil_te_sim_fwd_cases_seq fe ge e (fun id => cil_cases_reads_id id cs1 = true \/ P id)
                cs1' cs2' Hfa' (fun id Hid => or_introl (Hsub id Hid)) le1 le2 m tr le1' m' _ Hsw Hagq) as [le2' [Hseq2 Hag2]];
    exists le2'; split; [|intros id Hp; apply Hag2; right; exact Hp];
    eapply ClightBigstep.exec_Sswitch;
      [apply (proj1 (cil_eval_expr_te_agree ge e m le1 le2 c)); [exact Hev | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]
      |exact Hsg | rewrite Hs2, cil_to_clight_seq_of_cases; exact Hseq2] end.
Qed.

Lemma norm_tierd_vload_copy_cil_aux_reads_sub : forall s after id,
  cil_stmt_reads_id id (norm_tierd_vload_copy_cil_aux after s) = true ->
  cil_stmt_reads_id id s = true.
Proof.
  intros s; induction s using cil_stmt_ind_full; intros after id Hrd;
    cbn [norm_tierd_vload_copy_cil_aux] in Hrd; try exact Hrd.
  - assert (Hseq : forall a b a' b',
      (cil_stmt_reads_id id a' = true -> cil_stmt_reads_id id a = true) ->
      (cil_stmt_reads_id id b' = true -> cil_stmt_reads_id id b = true) ->
      cil_stmt_reads_id id (CSSeq a' b') = true ->
      cil_stmt_reads_id id (CSSeq a b) = true)
      by (intros a b a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [Ha|Hb];
          [rewrite (H1 Ha); reflexivity | rewrite (H2 Hb), orb_true_r; reflexivity]).
    destruct s1 as [| | | |k1 addr ty| | | | | | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd).
    destruct (Z.gtb k1 0 && negb (after (pos_of_z k1)));
      [|exact (Hseq _ _ _ _ (fun H => H) (IHs2 after id) Hrd)].
    set (r' := norm_tierd_vload_copy_cil_aux after s2) in *.
    assert (IHr' : cil_stmt_reads_id id r' = true -> cil_stmt_reads_id id s2 = true) by exact (IHs2 after id).
    revert IHr' Hrd; generalize r'; intros r0 IHr' Hrd.
    destruct r0 as [| |k2 rhs| | | |t1 t2| | | | | | | | | |];
      try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    + destruct (Z.gtb k2 0 && is_ptr_vload_copy_rhs_cil k1 rhs && negb (Pos.eqb (pos_of_z k1) (pos_of_z k2))).
      * simpl in Hrd |- *; rewrite Hrd; reflexivity.
      * exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    + destruct t1 as [| |k2 rhs| | | | | | | | | | | | | |];
        try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct (Z.gtb k2 0 && is_ptr_vload_copy_rhs_cil k1 rhs &&
                negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
                negb (cil_stmt_reads_id (pos_of_z k1) t2)).
      * simpl in Hrd |- *; apply orb_true_iff in Hrd as [Ha|Ht]; [rewrite Ha; reflexivity|].
        assert (Hr : cil_stmt_reads_id id (CSSeq (CSSetTemp k2 rhs) t2) = true)
          by (simpl; rewrite Ht, orb_true_r; reflexivity).
        rewrite (IHr' Hr), orb_true_r; reflexivity.
      * exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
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

Lemma norm_tierd_vload_copy_cil_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  cil_te_sim_fwd fe ge e s (norm_tierd_vload_copy_cil_aux after s) P.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full; intros after P Hna;
    cbn [norm_tierd_vload_copy_cil_aux]; try apply cil_te_sim_fwd_id.
  - assert (Hgen :
      let b' := norm_tierd_vload_copy_cil_aux after s2 in
      let la := fun id => cil_stmt_reads_id id b' || after id in
      cil_te_sim_fwd fe ge e (CSSeq s1 s2) (CSSeq (norm_tierd_vload_copy_cil_aux la s1) b') P).
    { intros b' la.
      intros le1 le2 m tr le1' m' out Hx Hag.
      assert (Hseq : cil_te_sim_fwd fe ge e (CSSeq s1 s2) (CSSeq (norm_tierd_vload_copy_cil_aux la s1) b') P).
      { intros le1a le2a ma tra le1a' ma' outa Hxa Haga.
        assert (Haga1 : te_agree_on (fun id => cil_stmt_reads_id id s1 = true \/ (cil_stmt_reads_id id b' = true \/ P id)) le1a le2a)
          by (intros id [H0|[Hb|Hp]]; apply Haga;
              [left; simpl; rewrite H0; reflexivity
              |left; simpl; rewrite (norm_tierd_vload_copy_cil_aux_reads_sub s2 after id Hb), orb_true_r; reflexivity
              |right; exact Hp]).
        assert (Hna1 : forall id, la id = false -> ~ (cil_stmt_reads_id id b' = true \/ P id))
          by (intros id Hf [Hb|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb' Ha']; [congruence | exact (Hna id Ha' Hp)]).
        simpl in Hxa; inv Hxa.
        - lazymatch goal with
          | H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ ?le0 _ ClightBigstep.Out_normal,
            H2 : ClightBigstep.exec_stmt _ _ _ ?le0 _ (cil_to_clight_stmt s2) _ _ _ _ |- _ =>
            destruct (IHs1 la (fun id => cil_stmt_reads_id id b' = true \/ P id) Hna1 le1a le2a ma _ le0 _ ClightBigstep.Out_normal H1 Haga1) as [lem [H1' Hagm]];
            destruct (IHs2 after P Hna le0 le0 _ _ le1a' ma' outa H2 (te_agree_on_refl _ _)) as [le2b [Hb' Hagb]];
            destruct (cil_exec_stmt_te_agree fe ge e b' le0 lem _ _ le2b ma' outa Hb'
                        (fun id => cil_stmt_reads_id id b' = true \/ P id) (fun id Hid => or_introl Hid) Hagm) as [le2' [Hb'' Hag'']];
            exists le2'; split;
              [simpl; eapply ClightBigstep.exec_Sseq_1; [exact H1' | exact Hb'']
              |intros id Hp; rewrite (Hagb id Hp); apply Hag''; right; exact Hp] end.
        - lazymatch goal with
          | H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ _ _ _ |- _ =>
            destruct (IHs1 la (fun id => cil_stmt_reads_id id b' = true \/ P id) Hna1 le1a le2a ma tra le1a' ma' outa H1 Haga1) as [le2' [H1' Hag']];
            exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_2; eassumption | intros id Hp; apply Hag'; right; exact Hp] end. }
      exact (Hseq le1 le2 m tr le1' m' out Hx Hag). }
    destruct s1 as [| | | |k1 addr ty| | | | | | | | | | | |]; try exact Hgen.
    set (r' := norm_tierd_vload_copy_cil_aux after s2).
    assert (Hdef : cil_te_sim_fwd fe ge e (CSSeq (CSVolatileLoad k1 addr ty) s2) (CSSeq (CSVolatileLoad k1 addr ty) r') P)
      by (apply cil_te_sim_fwd_seq; [apply cil_te_sim_fwd_id | apply IHs2; exact Hna]).
    destruct (Z.gtb k1 0 && negb (after (pos_of_z k1))) eqn:Ek1; [|exact Hdef].
    apply andb_true_iff in Ek1 as [_ Haf]; apply negb_true_iff in Haf.
    assert (Hnp : ~ P (pos_of_z k1)) by (exact (Hna _ Haf)).
    destruct r' as [| |k2 rhs| | | |t1 t2| | | | | | | | | |] eqn:Er; try exact Hdef.
    + destruct (Z.gtb k2 0 && is_ptr_vload_copy_rhs_cil k1 rhs &&
                negb (Pos.eqb (pos_of_z k1) (pos_of_z k2))) eqn:Eg; [|exact Hdef].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[_ Hrhs] Hne].
      apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (Hdef le1 le2 m tr le1' m' out Hx Hag) as [le2a [HseqA HagA]].
      simpl in HseqA; inv HseqA;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sbuiltin _ _ _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with
      | Hvl : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sbuiltin _ _ _ _) ?tv ?lm ?m1 ClightBigstep.Out_normal,
        Hs  : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (Clight.Sset _ _) ?ts le2a m' out |- _ =>
        inv Hvl; inv Hs;
        cbn [Clight.set_opttemp] in *;
        pose proof (eval_ptr_vload_copy_rhs_inv ge e _ _ k1 rhs vres v Hrhs (Maps.PTree.gss _ _ _) ltac:(eassumption)) as ->;
        exists (Clight.set_opttemp (Some (pos_of_z k2)) vres le2); split;
        [ cbn [cil_to_clight_stmt]; rewrite E0_right; eapply ClightBigstep.exec_Sbuiltin; eassumption
        | intros id Hp; rewrite (HagA id Hp); cbn [Clight.set_opttemp];
          destruct (Pos.eq_dec id (pos_of_z k2)) as [->|Hne2];
          [rewrite !Maps.PTree.gss; reflexivity
          |rewrite Maps.PTree.gso with (i := id) (j := pos_of_z k2) by exact Hne2;
           rewrite Maps.PTree.gso with (i := id) (j := pos_of_z k2) by exact Hne2;
           rewrite Maps.PTree.gso; [reflexivity | intro Heq1; subst; exact (Hnp Hp)]] ] end.
    + destruct t1 as [| |k2 rhs| | | | | | | | | | | | | |]; try exact Hdef.
      destruct (Z.gtb k2 0 && is_ptr_vload_copy_rhs_cil k1 rhs &&
                negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
                negb (cil_stmt_reads_id (pos_of_z k1) t2)) eqn:Eg; [|exact Hdef].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[[_ Hrhs] Hne] Hnr2].
      apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne; apply negb_true_iff in Hnr2.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (Hdef le1 le2 m tr le1' m' out Hx Hag) as [le2a [HseqA HagA]].
      simpl in HseqA; inv HseqA;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sbuiltin _ _ _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with
      | Hvl : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sbuiltin _ _ _ _) ?tv ?lm ?m1 ClightBigstep.Out_normal,
        Hr  : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (Clight.Ssequence _ _) ?tr2 le2a m' out |- _ =>
        inv Hvl; inv Hr;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end];
        lazymatch goal with
        | Hs  : ClightBigstep.exec_stmt _ _ _ _ m1 (Clight.Sset _ _) _ _ _ ClightBigstep.Out_normal,
          Ht2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt t2) ?tt2 le2a m' out |- _ =>
          inv Hs; cbn [Clight.set_opttemp] in *;
          pose proof (eval_ptr_vload_copy_rhs_inv ge e _ _ k1 rhs vres v Hrhs (Maps.PTree.gss _ _ _) ltac:(eassumption)) as ->;
          set (le_s := Maps.PTree.set (pos_of_z k2) vres (Maps.PTree.set (pos_of_z k1) vres le2)) in *;
          assert (Hag_s : te_agree_on (fun id => id <> pos_of_z k1) le_s (Maps.PTree.set (pos_of_z k2) vres le2))
            by (intros id Hid; unfold le_s; destruct (Pos.eq_dec id (pos_of_z k2)) as [->|Hne2];
                [rewrite !Maps.PTree.gss; reflexivity | rewrite !Maps.PTree.gso; try assumption; reflexivity]);
          destruct (cil_exec_stmt_te_agree fe ge e t2 le_s (Maps.PTree.set (pos_of_z k2) vres le2)
                      _ tt2 le2a m' out Ht2 (fun id => id <> pos_of_z k1)
                      (fun id Hid Heq0 => ltac:(subst; congruence)) Hag_s) as [le2' [Ht2' Hag_t]];
          exists le2'; split;
          [ cbn [cil_to_clight_stmt]; rewrite E0_left; eapply ClightBigstep.exec_Sseq_1;
            [change (Maps.PTree.set (pos_of_z k2) vres le2) with (Clight.set_opttemp (Some (pos_of_z k2)) vres le2); eapply ClightBigstep.exec_Sbuiltin; eassumption | exact Ht2']
          | intros id Hp; rewrite (HagA id Hp); exact (Hag_t id (fun Heq0 => ltac:(subst; exact (Hnp Hp)))) ] end end.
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

Theorem norm_tierd_vload_copy_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le_norm,
    ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierd_vload_copy_cil s)) tr le_norm m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierd_vload_copy_cil_aux_sound fe ge e s (fun _ => false) (fun _ => False)
              (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _)) as [le2 [Hx2 _]].
  exists le2; exact Hx2.
Qed.
