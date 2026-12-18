(** * CilClightTierC6: Wave 2b round-4 unconditional Tier C normalization passes & CompCert 3.18 proofs.

    Provides three unconditionally sound normalization passes with zero Admitted
    and zero custom axioms:
    1. Clight 2D-array row decay `+ 0` elimination (`norm_tierc6_arr_add0_clight`).
    2. CIL pure `s32` constant folding & usual arithmetic constant promotion
       (`norm_tierc6_const_fold_cil`).
    3. Clight dead temp-copy propagation into assign-then-return
       (`norm_tierc6_temp_copy_clight`). *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightNormalize
  CilClightShortCircuit CilClightPreInc CilClightStmtNorm
  CilClightTierCCfgInit ValidatorTierCCfgInitSound
  CilClightTierC2 CilClightTierC3 CilClightTierC5 ValidatorSoundness.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.

(* ========================================================================= *)
(* 1. Clight 2D-array row decay `+ 0` elimination (unconditional)            *)
(* ========================================================================= *)

Definition is_lvalue_kexpr (e : clight_expr) : bool :=
  match e with
  | KEVar _ _ | KEDeref _ _ | KEField _ _ _ => true
  | _ => false
  end.

Definition strip_arr_add0_kexpr (e : clight_expr) : clight_expr :=
  match e with
  | KEBinop BAdd a (KEConstInt z (BTint BI32 BSigned false)) (BTpointer elem false) =>
      if is_lvalue_kexpr a then
        match clight_typeof a with
        | BTarray elem' _ false =>
            if Z.eqb z 0 && btype_eqb elem elem' then a else e
        | _ => e
        end
      else e
  | _ => e
  end.

Fixpoint strip_arr_add0_args (ptys : list btype) (args : list clight_expr) : list clight_expr :=
  match ptys, args with
  | BTpointer _ _ :: pt, a :: at' => strip_arr_add0_kexpr a :: strip_arr_add0_args pt at'
  | _ :: pt, a :: at' => a :: strip_arr_add0_args pt at'
  | nil, args => args
  | _, nil => nil
  end.

Fixpoint norm_tierc6_arr_add0_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv rhs =>
      match clight_typeof lv with
      | BTpointer _ _ => KSAssign lv (strip_arr_add0_kexpr rhs)
      | _ => KSAssign lv rhs
      end
  | KSCall ret fn args =>
      match clight_typeof fn with
      | BTfunction ptys _ => KSCall ret fn (strip_arr_add0_args ptys args)
      | BTpointer (BTfunction ptys _) _ => KSCall ret fn (strip_arr_add0_args ptys args)
      | _ => KSCall ret fn args
      end
  | KSSeq a b => KSSeq (norm_tierc6_arr_add0_clight a) (norm_tierc6_arr_add0_clight b)
  | KSIf c t f => KSIf c (norm_tierc6_arr_add0_clight t) (norm_tierc6_arr_add0_clight f)
  | KSLoop b i => KSLoop (norm_tierc6_arr_add0_clight b) (norm_tierc6_arr_add0_clight i)
  | KSSwitch c cs =>
      KSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc6_arr_add0_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc6_arr_add0_clight b)
  | other => other
  end.

Lemma eval_lvalue_kexpr_array_vptr : forall ge e le m a elem n v,
  is_lvalue_kexpr a = true ->
  clight_typeof a = BTarray elem n false ->
  Clight.eval_expr ge e le m (to_clight_expr a) v ->
  exists b ofs, v = Vptr b ofs.
Proof.
  intros ge e le m a elem n v Hlv Hty Hev.
  destruct a; simpl in Hlv; try discriminate; simpl in Hty; subst;
    inv Hev;
    lazymatch goal with Hdr : Clight.deref_loc _ _ _ _ _ _ |- _ =>
      inv Hdr; try (simpl in *; discriminate);
      try (lazymatch goal with Hbf : Cop.load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end);
      eexists _, _; reflexivity end.
Qed.

Lemma strip_arr_add0_kexpr_cast_sound : forall ge e le m rhs pt pv v vc,
  Clight.eval_expr ge e le m (to_clight_expr (strip_arr_add0_kexpr rhs)) v ->
  Cop.sem_cast v (Clight.typeof (to_clight_expr (strip_arr_add0_kexpr rhs)))
    (to_ctype (BTpointer pt pv)) m = Some vc ->
  exists v0,
    Clight.eval_expr ge e le m (to_clight_expr rhs) v0 /\
    Cop.sem_cast v0 (Clight.typeof (to_clight_expr rhs))
      (to_ctype (BTpointer pt pv)) m = Some vc.
Proof.
  intros ge e le m rhs pt pv v vc Hev Hca.
  unfold strip_arr_add0_kexpr in Hev, Hca.
  destruct rhs as [| | | | | | | | |op a b rty| | | |]; try (exists v; split; assumption).
  destruct op; try (exists v; split; assumption).
  destruct b as [z bty| | | | | | | | | | | | |]; try (exists v; split; assumption).
  destruct bty as [|[] [] [|]| | | | | | |]; try (exists v; split; assumption).
  destruct rty as [| | | |elem [|]| | | |]; try (exists v; split; assumption).
  destruct (is_lvalue_kexpr a) eqn:Hlv; [|exists v; split; assumption].
  destruct (clight_typeof a) as [| | | | |elem' n [|]| | |] eqn:Hta; try (exists v; split; assumption).
  destruct (Z.eqb z 0 && btype_eqb elem elem') eqn:Eg; [|exists v; split; assumption].
  apply andb_true_iff in Eg as [Hz Helem].
  apply Z.eqb_eq in Hz; subst z.
  apply btype_eqb_eq in Helem; subst elem'.
  destruct (eval_lvalue_kexpr_array_vptr ge e le m a elem n v Hlv Hta Hev) as [blk [ofs ->]].
  exists (Vptr blk ofs); split.
  - cbn [to_clight_expr to_clight_binop].
    eapply Clight.eval_Ebinop; [exact Hev | constructor |].
    rewrite to_clight_expr_typeof, Hta.
    unfold Cop.sem_binary_operation, Cop.sem_add, Cop.classify_add, Cop.sem_add_ptr_int, Cop.ptrofs_of_int, Ptrofs.of_ints; simpl.
    change (Ptrofs.repr 0) with Ptrofs.zero; rewrite Ptrofs.mul_zero, Ptrofs.add_zero; reflexivity.
  - rewrite to_clight_expr_typeof in Hca |- *; rewrite Hta in Hca.
    simpl in Hca |- *; exact Hca.
Qed.

Lemma strip_arr_add0_args_eval_sound : forall ge e le m ptys args vs,
  Clight.eval_exprlist ge e le m
    (map to_clight_expr (strip_arr_add0_args ptys args))
    (map to_ctype ptys) vs ->
  Clight.eval_exprlist ge e le m
    (map to_clight_expr args)
    (map to_ctype ptys) vs.
Proof.
  intros ge e le m ptys; induction ptys as [|pty pt IH]; intros args vs Hel.
  - destruct args; simpl in Hel |- *; exact Hel.
  - destruct args as [|a at']; [destruct pty; simpl in Hel; inv Hel|].
    destruct pty as [| | | |pt0 pv0| | | |];
      try (simpl in Hel |- *; inv Hel; econstructor; [eassumption | eassumption | apply IH; assumption]).
    simpl in Hel |- *; inv Hel.
    destruct (strip_arr_add0_kexpr_cast_sound ge e le m a pt0 pv0 _ _ ltac:(eassumption) ltac:(eassumption))
      as [v0 [Hv0 Hca0]].
    eapply Clight.eval_Econs; [exact Hv0 | exact Hca0 | apply IH; assumption].
Qed.

Lemma norm_tierc6_arr_add0_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc6_arr_add0_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc6_arr_add0_clight] in *; try exact Hx.
  - lazymatch goal with |- context [KSAssign ?lhs ?rhs] =>
      destruct (clight_typeof lhs) as [| | | |pt pv| | | |] eqn:Hlv; try exact Hx;
      simpl in Hx |- *; inv Hx;
      lazymatch goal with
      | H1 : Clight.eval_lvalue _ _ _ _ (to_clight_expr lhs) _ _ _,
        H2 : Clight.eval_expr _ _ _ _ (to_clight_expr (strip_arr_add0_kexpr rhs)) ?v,
        H3 : Cop.sem_cast ?v _ (Clight.typeof (to_clight_expr lhs)) m = Some ?vc,
        H4 : Clight.assign_loc _ _ m _ _ _ ?vc m' |- _ =>
        rewrite to_clight_expr_typeof with (e := lhs) in H3; rewrite Hlv in H3;
        destruct (strip_arr_add0_kexpr_cast_sound ge e _ m rhs pt pv v vc H2 H3) as [v0 [Hv0 Hca0]];
        eapply ClightBigstep.exec_Sassign;
          [exact H1 | exact Hv0 | rewrite to_clight_expr_typeof with (e := lhs), Hlv; exact Hca0 | exact H4]
      end end.
  - lazymatch goal with |- context [KSCall _ ?fn _] =>
      destruct (clight_typeof fn) as [| | | |pt pv| | | |ptys rty] eqn:Hfn; try exact Hx;
      [ destruct pt as [| | | | | | | |ptys rty]; try exact Hx;
        simpl in Hx |- *; inv Hx;
        lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ =>
          rewrite to_clight_expr_typeof, Hfn in Hcf; simpl in Hcf; inv Hcf end;
        eapply ClightBigstep.exec_Scall; try eassumption;
        [ rewrite to_clight_expr_typeof, Hfn; reflexivity
        | apply strip_arr_add0_args_eval_sound; eassumption ]
      | simpl in Hx |- *; inv Hx;
        lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ =>
          rewrite to_clight_expr_typeof, Hfn in Hcf; simpl in Hcf; inv Hcf end;
        eapply ClightBigstep.exec_Scall; try eassumption;
        [ rewrite to_clight_expr_typeof, Hfn; reflexivity
        | apply strip_arr_add0_args_eval_sound; eassumption ] ] end.
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; destruct b;
      eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 2. CIL pure s32 constant folding & u32/u64 binop constant promotion       *)
(* ========================================================================= *)

Definition in_s32_range (z : Z) : bool :=
  Z.leb (-2147483648) z && Z.leb z 2147483647.

Definition in_nonneg_s32_range (z : Z) : bool :=
  Z.leb 0 z && Z.leb z 2147483647.

Definition is_s32_nv (t : btype) : bool :=
  match t with
  | BTint BI32 BSigned false => true
  | _ => false
  end.

Definition is_promotable_binop (op : bbinop) : bool :=
  match op with
  | BAdd | BSub | BMul | BAnd | BOr | BXor
  | BEq | BNe | BLt | BLe | BGt | BGe => true
  | _ => false
  end.

Definition promote_s32_const_for (other_ty : btype) (e : cil_expr) : cil_expr :=
  match e with
  | CEConstInt k (BTint BI32 BSigned false) =>
      if in_nonneg_s32_range k then
        match other_ty with
        | BTint BI32 BUnsigned false => CEConstInt k (BTint BI32 BUnsigned false)
        | BTlong BUnsigned false => CEConstLong k (BTlong BUnsigned false)
        | _ => e
        end
      else e
  | _ => e
  end.

Definition fold_cil_binop_step (op : bbinop) (a b : cil_expr) (ty : btype) : cil_expr :=
  match op, a, b, ty with
  | BAdd, CEConstInt x (BTint BI32 BSigned false),
          CEConstInt y (BTint BI32 BSigned false),
          BTint BI32 BSigned false =>
      if in_s32_range x && in_s32_range y && in_s32_range (x + y) then
        CEConstInt (x + y) (BTint BI32 BSigned false)
      else CEBinop op a b ty
  | BSub, CEConstInt x (BTint BI32 BSigned false),
          CEConstInt y (BTint BI32 BSigned false),
          BTint BI32 BSigned false =>
      if in_s32_range x && in_s32_range y && in_s32_range (x - y) then
        CEConstInt (x - y) (BTint BI32 BSigned false)
      else CEBinop op a b ty
  | BMul, CEConstInt x (BTint BI32 BSigned false),
          CEConstInt y (BTint BI32 BSigned false),
          BTint BI32 BSigned false =>
      if in_s32_range x && in_s32_range y && in_s32_range (x * y) then
        CEConstInt (x * y) (BTint BI32 BSigned false)
      else CEBinop op a b ty
  | BDiv, CEConstInt x (BTint BI32 BSigned false),
          CEConstInt y (BTint BI32 BSigned false),
          BTint BI32 BSigned false =>
      if in_nonneg_s32_range x && Z.ltb 0 y && Z.leb y 2147483647 then
        CEConstInt (Z.quot x y) (BTint BI32 BSigned false)
      else CEBinop op a b ty
  | BShl, CEConstInt x (BTint BI32 BSigned false),
          CEConstInt y (BTint BI32 BSigned false),
          BTint BI32 BSigned false =>
      if in_nonneg_s32_range x && Z.leb 0 y && Z.leb y 30 && in_nonneg_s32_range (Z.shiftl x y) then
        CEConstInt (Z.shiftl x y) (BTint BI32 BSigned false)
      else CEBinop op a b ty
  | _, _, _, _ =>
      if is_promotable_binop op then
        let b' := promote_s32_const_for (cil_typeof a) b in
        let a' := promote_s32_const_for (cil_typeof b') a in
        CEBinop op a' b' ty
      else CEBinop op a b ty
  end.

Fixpoint norm_tierc6_const_fold_cil_expr (e : cil_expr) : cil_expr :=
  match e with
  | CEDeref a t => CEDeref (norm_tierc6_const_fold_cil_expr a) t
  | CEAddrof a t => CEAddrof (norm_tierc6_const_fold_cil_expr a) t
  | CEUnop op a t => CEUnop op (norm_tierc6_const_fold_cil_expr a) t
  | CEBinop op a b t =>
      fold_cil_binop_step op
        (norm_tierc6_const_fold_cil_expr a)
        (norm_tierc6_const_fold_cil_expr b) t
  | CECast a t => CECast (norm_tierc6_const_fold_cil_expr a) t
  | CEField a f t => CEField (norm_tierc6_const_fold_cil_expr a) f t
  | other => other
  end.

Fixpoint norm_tierc6_const_fold_cil_lval (lv : cil_lval) : cil_lval :=
  match lv with
  | CLVar x t => CLVar x t
  | CLDeref a t => CLDeref (norm_tierc6_const_fold_cil_expr a) t
  | CLField base f t => CLField (norm_tierc6_const_fold_cil_lval base) f t
  | CLBitfield base f t => CLBitfield base f t
  end.

Fixpoint norm_tierc6_const_fold_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv rhs =>
      CSAssign (norm_tierc6_const_fold_cil_lval lv) (norm_tierc6_const_fold_cil_expr rhs)
  | CSSetTemp t rhs => CSSetTemp t (norm_tierc6_const_fold_cil_expr rhs)
  | CSCall ret fn args =>
      CSCall ret (norm_tierc6_const_fold_cil_expr fn)
        (map norm_tierc6_const_fold_cil_expr args)
  | CSVolatileLoad ret a t =>
      CSVolatileLoad ret (norm_tierc6_const_fold_cil_expr a) t
  | CSVolatileStore a v t =>
      CSVolatileStore (norm_tierc6_const_fold_cil_expr a) (norm_tierc6_const_fold_cil_expr v) t
  | CSSeq a b => CSSeq (norm_tierc6_const_fold_cil a) (norm_tierc6_const_fold_cil b)
  | CSIf c t f =>
      CSIf (norm_tierc6_const_fold_cil_expr c)
        (norm_tierc6_const_fold_cil t) (norm_tierc6_const_fold_cil f)
  | CSLoop b i => CSLoop (norm_tierc6_const_fold_cil b) (norm_tierc6_const_fold_cil i)
  | CSSwitch c cs =>
      CSSwitch (norm_tierc6_const_fold_cil_expr c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc6_const_fold_cil b) :: go tl end) cs)
  | CSReturn oe => CSReturn (option_map norm_tierc6_const_fold_cil_expr oe)
  | CSLabel l b => CSLabel l (norm_tierc6_const_fold_cil b)
  | other => other
  end.

Lemma fold_cil_binop_step_typeof : forall op a b ty,
  cil_typeof (fold_cil_binop_step op a b ty) = ty.
Proof.
  intros op a b ty; unfold fold_cil_binop_step.
  destruct op; try (destruct (is_promotable_binop _); reflexivity);
    destruct a as [x [|[] [] [|]| | | | | | |]| | | | | | | | | | | | | | | |];
    try (destruct (is_promotable_binop _); reflexivity);
    destruct b as [y [|[] [] [|]| | | | | | |]| | | | | | | | | | | | | | | |];
    try (destruct (is_promotable_binop _); reflexivity);
    destruct ty as [|[] [] [|]| | | | | | |];
    try (destruct (is_promotable_binop _); reflexivity);
    try (destruct (in_s32_range x && in_s32_range y && _); reflexivity);
    destruct (_ && _); reflexivity.
Qed.

Lemma norm_tierc6_const_fold_cil_typeof : forall e,
  cil_typeof (norm_tierc6_const_fold_cil_expr e) = cil_typeof e.
Proof.
  induction e; simpl; try reflexivity.
  apply fold_cil_binop_step_typeof.
Qed.

Lemma norm_tierc6_const_fold_cil_lval_to_expr : forall lv,
  cil_lval_to_expr (norm_tierc6_const_fold_cil_lval lv) =
  norm_tierc6_const_fold_cil_expr (cil_lval_to_expr lv).
Proof.
  induction lv; simpl; try reflexivity.
  rewrite IHlv; reflexivity.
Qed.

Lemma sem_cast_s32_to_u32_eq : forall k m,
  0 <= k <= 2147483647 ->
  Cop.sem_cast (Vint (Int.repr k)) (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr)
    (Ctypes.Tint Ctypes.I32 Ctypes.Unsigned Ctypes.noattr) m =
  Cop.sem_cast (Vint (Int.repr k)) (Ctypes.Tint Ctypes.I32 Ctypes.Unsigned Ctypes.noattr)
    (Ctypes.Tint Ctypes.I32 Ctypes.Unsigned Ctypes.noattr) m.
Proof. intros k m Hk; reflexivity. Qed.

Lemma sem_cast_s32_to_u64_eq : forall k m,
  0 <= k <= 2147483647 ->
  Cop.sem_cast (Vint (Int.repr k)) (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr)
    (Ctypes.Tlong Ctypes.Unsigned Ctypes.noattr) m =
  Cop.sem_cast (Vlong (Int64.repr k)) (Ctypes.Tlong Ctypes.Unsigned Ctypes.noattr)
    (Ctypes.Tlong Ctypes.Unsigned Ctypes.noattr) m.
Proof.
  intros k m Hk; unfold Cop.sem_cast; simpl; unfold Cop.cast_int_long.
  rewrite Int.signed_repr; [reflexivity | change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia].
Qed.

Lemma promote_s32_const_binop_r_sound : forall ge e le m op a b ty va vb v,
  is_promotable_binop op = true ->
  Clight.eval_expr ge e le m (cil_to_clight_expr a) va ->
  Clight.eval_expr ge e le m (cil_to_clight_expr b) vb ->
  Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op)
    va (Clight.typeof (cil_to_clight_expr a))
    vb (Clight.typeof (cil_to_clight_expr b)) m = Some v ->
  Clight.eval_expr ge e le m
    (cil_to_clight_expr (CEBinop op a (promote_s32_const_for (cil_typeof a) b) ty)) v.
Proof.
  intros ge e le m op a b ty va vb v Hop Ha Hb Hsem.
  unfold promote_s32_const_for.
  destruct b as [k [|[] [] [|]| | | | | | |]| | | | | | | | | | | | | | | |];
    try (eapply Clight.eval_Ebinop; [exact Ha | exact Hb | exact Hsem]).
  destruct (in_nonneg_s32_range k) eqn:Hk;
    [|eapply Clight.eval_Ebinop; [exact Ha | exact Hb | exact Hsem]].
  unfold in_nonneg_s32_range in Hk; apply andb_true_iff in Hk as [Hk0 Hk1];
    apply Z.leb_le in Hk0; apply Z.leb_le in Hk1.
  inv Hb; [|lazymatch goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  rewrite cil_to_clight_expr_typeof in Hsem.
  destruct (cil_typeof a) as [|[] [] [|]|[] [|]| | | | | |] eqn:Hta;
    try (eapply Clight.eval_Ebinop; [exact Ha | constructor | rewrite cil_to_clight_expr_typeof, Hta; exact Hsem]).
  - (* a : u64, b : k : s32 -> k : u64 *)
    eapply Clight.eval_Ebinop; [exact Ha | constructor |].
    rewrite cil_to_clight_expr_typeof, Hta.
    destruct op; simpl in Hop; try discriminate;
      unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
             Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_cmp,
             Cop.sem_binarith, Cop.sem_cast, Cop.cast_int_long in Hsem |- *;
      simpl in Hsem |- *;
      rewrite Int.signed_repr in Hsem by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
      exact Hsem.
Qed.

Lemma promote_s32_const_binop_l_sound : forall ge e le m op a b ty va vb v,
  is_promotable_binop op = true ->
  Clight.eval_expr ge e le m (cil_to_clight_expr a) va ->
  Clight.eval_expr ge e le m (cil_to_clight_expr b) vb ->
  Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op)
    va (Clight.typeof (cil_to_clight_expr a))
    vb (Clight.typeof (cil_to_clight_expr b)) m = Some v ->
  Clight.eval_expr ge e le m
    (cil_to_clight_expr (CEBinop op (promote_s32_const_for (cil_typeof b) a) b ty)) v.
Proof.
  intros ge e le m op a b ty va vb v Hop Ha Hb Hsem.
  unfold promote_s32_const_for.
  destruct a as [k [|[] [] [|]| | | | | | |]| | | | | | | | | | | | | | | |];
    try (eapply Clight.eval_Ebinop; [exact Ha | exact Hb | exact Hsem]).
  destruct (in_nonneg_s32_range k) eqn:Hk;
    [|eapply Clight.eval_Ebinop; [exact Ha | exact Hb | exact Hsem]].
  unfold in_nonneg_s32_range in Hk; apply andb_true_iff in Hk as [Hk0 Hk1];
    apply Z.leb_le in Hk0; apply Z.leb_le in Hk1.
  inv Ha; [|lazymatch goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  rewrite !cil_to_clight_expr_typeof in Hsem.
  destruct (cil_typeof b) as [|[] [] [|]|[] [|]| | | | | |] eqn:Htb;
    try (eapply Clight.eval_Ebinop; [constructor | exact Hb | rewrite cil_to_clight_expr_typeof, Htb; exact Hsem]).
  - eapply Clight.eval_Ebinop; [constructor | exact Hb |].
    rewrite cil_to_clight_expr_typeof, Htb.
    destruct op; simpl in Hop; try discriminate;
      unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
             Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_cmp,
             Cop.sem_binarith, Cop.sem_cast in Hsem |- *;
      simpl in Hsem |- *; exact Hsem.
  - eapply Clight.eval_Ebinop; [constructor | exact Hb |].
    rewrite cil_to_clight_expr_typeof, Htb.
    destruct op; simpl in Hop; try discriminate;
      unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
             Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_cmp,
             Cop.sem_binarith, Cop.sem_cast, Cop.cast_int_long in Hsem |- *;
      simpl in Hsem |- *;
      rewrite Int.signed_repr in Hsem by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
      exact Hsem.
Qed.

Lemma fold_cil_binop_step_sound : forall ge e le m op a b ty va vb v,
  Clight.eval_expr ge e le m (cil_to_clight_expr a) va ->
  Clight.eval_expr ge e le m (cil_to_clight_expr b) vb ->
  Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op)
    va (Clight.typeof (cil_to_clight_expr a))
    vb (Clight.typeof (cil_to_clight_expr b)) m = Some v ->
  Clight.eval_expr ge e le m (cil_to_clight_expr (fold_cil_binop_step op a b ty)) v.
Proof.
  intros ge e le m op a b ty va vb v Ha Hb Hsem.
  assert (Hprom :
    Clight.eval_expr ge e le m
      (cil_to_clight_expr
        (if is_promotable_binop op then
           let b' := promote_s32_const_for (cil_typeof a) b in
           let a' := promote_s32_const_for (cil_typeof b') a in
           CEBinop op a' b' ty
         else CEBinop op a b ty)) v).
  { destruct (is_promotable_binop op) eqn:Hop;
      [|eapply Clight.eval_Ebinop; [exact Ha | exact Hb | exact Hsem]].
    pose proof (promote_s32_const_binop_r_sound ge e le m op a b ty va vb v Hop Ha Hb Hsem) as Hr.
    inv Hr; [|lazymatch goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    eapply promote_s32_const_binop_l_sound; eassumption. }
  unfold fold_cil_binop_step.
  destruct op; try exact Hprom;
    destruct a as [x [|[] [] [|]| | | | | | |]| | | | | | | | | | | | | | | |]; try exact Hprom;
    destruct b as [y [|[] [] [|]| | | | | | |]| | | | | | | | | | | | | | | |]; try exact Hprom;
    destruct ty as [|[] [] [|]| | | | | | |]; try exact Hprom.
  - (* BAdd *)
    destruct (in_s32_range x && in_s32_range y && in_s32_range (x + y)) eqn:Hr;
      [|eapply Clight.eval_Ebinop; [exact Ha | exact Hb | exact Hsem]].
    repeat rewrite andb_true_iff in Hr; destruct Hr as [[Hx Hy] _];
      unfold in_s32_range in Hx, Hy; apply andb_true_iff in Hx as [Hx0 Hx1]; apply andb_true_iff in Hy as [Hy0 Hy1];
      apply Z.leb_le in Hx0; apply Z.leb_le in Hx1; apply Z.leb_le in Hy0; apply Z.leb_le in Hy1.
    inv Ha; [|lazymatch goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    inv Hb; [|lazymatch goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    assert (Hval : v = Vint (Int.add (Int.repr x) (Int.repr y)))
      by (change (Some (Vint (Int.add (Int.repr x) (Int.repr y))) = Some v) in Hsem; inv Hsem; reflexivity).
    subst v; rewrite Int.add_signed, !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); apply Clight.eval_Econst_int.
  - (* BSub *)
    destruct (in_s32_range x && in_s32_range y && in_s32_range (x - y)) eqn:Hr;
      [|eapply Clight.eval_Ebinop; [exact Ha | exact Hb | exact Hsem]].
    repeat rewrite andb_true_iff in Hr; destruct Hr as [[Hx Hy] _];
      unfold in_s32_range in Hx, Hy; apply andb_true_iff in Hx as [Hx0 Hx1]; apply andb_true_iff in Hy as [Hy0 Hy1];
      apply Z.leb_le in Hx0; apply Z.leb_le in Hx1; apply Z.leb_le in Hy0; apply Z.leb_le in Hy1.
    inv Ha; [|lazymatch goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    inv Hb; [|lazymatch goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    assert (Hval : v = Vint (Int.sub (Int.repr x) (Int.repr y)))
      by (change (Some (Vint (Int.sub (Int.repr x) (Int.repr y))) = Some v) in Hsem; inv Hsem; reflexivity).
    subst v; rewrite Int.sub_signed, !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); apply Clight.eval_Econst_int.
  - (* BMul *)
    destruct (in_s32_range x && in_s32_range y && in_s32_range (x * y)) eqn:Hr;
      [|eapply Clight.eval_Ebinop; [exact Ha | exact Hb | exact Hsem]].
    repeat rewrite andb_true_iff in Hr; destruct Hr as [[Hx Hy] _];
      unfold in_s32_range in Hx, Hy; apply andb_true_iff in Hx as [Hx0 Hx1]; apply andb_true_iff in Hy as [Hy0 Hy1];
      apply Z.leb_le in Hx0; apply Z.leb_le in Hx1; apply Z.leb_le in Hy0; apply Z.leb_le in Hy1.
    inv Ha; [|lazymatch goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    inv Hb; [|lazymatch goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    assert (Hval : v = Vint (Int.mul (Int.repr x) (Int.repr y)))
      by (change (Some (Vint (Int.mul (Int.repr x) (Int.repr y))) = Some v) in Hsem; inv Hsem; reflexivity).
    subst v; rewrite Int.mul_signed, !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); apply Clight.eval_Econst_int.
  - (* BDiv *)
    destruct (in_nonneg_s32_range x && Z.ltb 0 y && Z.leb y 2147483647) eqn:Hr;
      [|eapply Clight.eval_Ebinop; [exact Ha | exact Hb | exact Hsem]].
    repeat rewrite andb_true_iff in Hr; destruct Hr as [[Hx Hy0] Hy1].
    unfold in_nonneg_s32_range in Hx; apply andb_true_iff in Hx as [Hx0 Hx1].
    apply Z.leb_le in Hx0; apply Z.leb_le in Hx1; apply Z.ltb_lt in Hy0; apply Z.leb_le in Hy1.
    inv Ha; [|lazymatch goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    inv Hb; [|lazymatch goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    change ((if Int.eq (Int.repr y) Int.zero || Int.eq (Int.repr x) (Int.repr Int.min_signed) && Int.eq (Int.repr y) Int.mone
             then None else Some (Vint (Int.divs (Int.repr x) (Int.repr y)))) = Some v) in Hsem.
    destruct (Int.eq (Int.repr y) Int.zero || Int.eq (Int.repr x) (Int.repr Int.min_signed) && Int.eq (Int.repr y) Int.mone);
      [discriminate | inv Hsem].
    unfold Int.divs; rewrite !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    apply Clight.eval_Econst_int.
  - (* BShl *)
    destruct (in_nonneg_s32_range x && Z.leb 0 y && Z.leb y 30 && in_nonneg_s32_range (Z.shiftl x y)) eqn:Hr;
      [|eapply Clight.eval_Ebinop; [exact Ha | exact Hb | exact Hsem]].
    repeat rewrite andb_true_iff in Hr; destruct Hr as [[[Hx Hy0] Hy1] _].
    unfold in_nonneg_s32_range in Hx; apply andb_true_iff in Hx as [Hx0 Hx1].
    apply Z.leb_le in Hx0; apply Z.leb_le in Hx1; apply Z.leb_le in Hy0; apply Z.leb_le in Hy1.
    inv Ha; [|lazymatch goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    inv Hb; [|lazymatch goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    change ((if Int.ltu (Int.repr y) Int.iwordsize then Some (Vint (Int.shl (Int.repr x) (Int.repr y))) else None) = Some v) in Hsem.
    destruct (Int.ltu (Int.repr y) Int.iwordsize); [inv Hsem | discriminate].
    unfold Int.shl; rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
    apply Clight.eval_Econst_int.
Qed.

Lemma norm_tierc6_const_fold_cil_expr_eval :
  forall ge e le m,
    (forall a v,
       Clight.eval_expr ge e le m a v ->
       forall ce, a = cil_to_clight_expr ce ->
       Clight.eval_expr ge e le m (cil_to_clight_expr (norm_tierc6_const_fold_cil_expr ce)) v) /\
    (forall a loc ofs bf,
       Clight.eval_lvalue ge e le m a loc ofs bf ->
       forall ce, a = cil_to_clight_expr ce ->
       Clight.eval_lvalue ge e le m (cil_to_clight_expr (norm_tierc6_const_fold_cil_expr ce)) loc ofs bf).
Proof.
  intros ge e le m.
  apply Clight.eval_expr_lvalue_ind; intros.
  - destruct ce; simpl in H; try discriminate; inv H; constructor.
  - destruct ce; simpl in H; try discriminate; inv H; constructor.
  - destruct ce; simpl in H; try discriminate; inv H; constructor.
  - destruct ce; simpl in H; try discriminate; inv H; constructor.
  - destruct ce; simpl in H0; try discriminate; inv H0; constructor; exact H.
  - destruct ce; simpl in H1; try discriminate; inv H1; constructor; apply H0; reflexivity.
  - destruct ce; simpl in H2; try discriminate; inv H2.
    econstructor; [apply H0; reflexivity | rewrite !cil_to_clight_expr_typeof, norm_tierc6_const_fold_cil_typeof in *; exact H1].
  - destruct ce; simpl in H4; try discriminate; inv H4.
    eapply fold_cil_binop_step_sound; [apply H0; reflexivity | apply H2; reflexivity |].
    rewrite !cil_to_clight_expr_typeof, !norm_tierc6_const_fold_cil_typeof in *; exact H3.
  - destruct ce; simpl in H2; try discriminate; inv H2.
    econstructor; [apply H0; reflexivity | rewrite !cil_to_clight_expr_typeof, norm_tierc6_const_fold_cil_typeof in *; exact H1].
  - destruct ce; simpl in H; try discriminate; inv H; constructor.
  - destruct ce; simpl in H; try discriminate; inv H; constructor.
  - econstructor; [apply H0; exact H2 |].
    rewrite H2, !cil_to_clight_expr_typeof, norm_tierc6_const_fold_cil_typeof in *; exact H1.
  - destruct ce; simpl in H0; try discriminate; inv H0; constructor; exact H.
  - destruct ce; simpl in H1; try discriminate; inv H1; eapply Clight.eval_Evar_global; eassumption.
  - destruct ce; simpl in H1; try discriminate; inv H1; constructor; apply H0; reflexivity.
  - destruct ce; simpl in H4; try discriminate; inv H4.
    eapply Clight.eval_Efield_struct;
      [apply H0; reflexivity | rewrite !cil_to_clight_expr_typeof, norm_tierc6_const_fold_cil_typeof in *; exact H1 | exact H2 | exact H3].
  - destruct ce; simpl in H4; try discriminate; inv H4.
    eapply Clight.eval_Efield_union;
      [apply H0; reflexivity | rewrite !cil_to_clight_expr_typeof, norm_tierc6_const_fold_cil_typeof in *; exact H1 | exact H2 | exact H3].
Qed.

Lemma norm_tierc6_const_fold_cil_exprlist_sound : forall ge e le m args tys vs,
  Clight.eval_exprlist ge e le m (map cil_to_clight_expr args) tys vs ->
  Clight.eval_exprlist ge e le m (map cil_to_clight_expr (map norm_tierc6_const_fold_cil_expr args)) tys vs.
Proof.
  intros ge e le m args; induction args as [|a tl IH]; intros tys vs Hel; simpl in *.
  - inv Hel; constructor.
  - inv Hel; econstructor.
    + eapply (proj1 (norm_tierc6_const_fold_cil_expr_eval ge e _ _)); [eassumption | reflexivity].
    + rewrite !cil_to_clight_expr_typeof, norm_tierc6_const_fold_cil_typeof in *; eassumption.
    + apply IH; eassumption.
Qed.

Lemma norm_tierc6_const_fold_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc6_const_fold_cil s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc6_const_fold_cil] in *; try exact Hx.
  - simpl in Hx |- *; inv Hx.
    eapply ClightBigstep.exec_Sassign.
    + rewrite norm_tierc6_const_fold_cil_lval_to_expr; eapply (proj2 (norm_tierc6_const_fold_cil_expr_eval ge e _ _)); [eassumption | reflexivity].
    + eapply (proj1 (norm_tierc6_const_fold_cil_expr_eval ge e _ _)); [eassumption | reflexivity].
    + rewrite norm_tierc6_const_fold_cil_lval_to_expr, !cil_to_clight_expr_typeof, !norm_tierc6_const_fold_cil_typeof in *; eassumption.
    + rewrite norm_tierc6_const_fold_cil_lval_to_expr, !cil_to_clight_expr_typeof, !norm_tierc6_const_fold_cil_typeof in *; eassumption.
  - simpl in Hx |- *; inv Hx.
    eapply ClightBigstep.exec_Sset.
    eapply (proj1 (norm_tierc6_const_fold_cil_expr_eval ge e _ _)); [eassumption | reflexivity].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Scall;
      [ rewrite !cil_to_clight_expr_typeof, norm_tierc6_const_fold_cil_typeof in *; eassumption
      | eapply (proj1 (norm_tierc6_const_fold_cil_expr_eval ge e _ _)); [eassumption | reflexivity]
      | apply norm_tierc6_const_fold_cil_exprlist_sound; eassumption
      | eassumption | eassumption | eassumption ].
  - simpl in Hx |- *; inv Hx.
    eapply ClightBigstep.exec_Sbuiltin; [|eassumption].
    lazymatch goal with Hel : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ =>
      inv Hel; lazymatch goal with Hel0 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel0 end;
      eapply Clight.eval_Econs;
        [ eapply (proj1 (norm_tierc6_const_fold_cil_expr_eval ge e _ _)); [eassumption | reflexivity]
        | rewrite !cil_to_clight_expr_typeof, norm_tierc6_const_fold_cil_typeof in *; eassumption
        | apply Clight.eval_Enil ] end.
  - simpl in Hx |- *; inv Hx.
    eapply ClightBigstep.exec_Sbuiltin; [|eassumption].
    lazymatch goal with Hel : Clight.eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ =>
      inv Hel; lazymatch goal with Hel2 : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ =>
        inv Hel2; lazymatch goal with Hel0 : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel0 end;
        lazymatch goal with
        | Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr ?a0) ?va,
          Hca : Cop.sem_cast ?va (Clight.typeof (cil_to_clight_expr ?a0)) _ _ = Some _,
          Hr : Clight.eval_expr _ _ _ _ (cil_to_clight_expr ?r0) ?vr,
          Hcr : Cop.sem_cast ?vr (Clight.typeof (cil_to_clight_expr ?r0)) _ _ = Some _ |- _ =>
          eapply Clight.eval_Econs;
            [ eapply (proj1 (norm_tierc6_const_fold_cil_expr_eval ge e _ _)); [exact Ha | reflexivity]
            | rewrite !cil_to_clight_expr_typeof, norm_tierc6_const_fold_cil_typeof in *; exact Hca
            | eapply Clight.eval_Econs;
              [ eapply (proj1 (norm_tierc6_const_fold_cil_expr_eval ge e _ _)); [exact Hr | reflexivity]
              | rewrite !cil_to_clight_expr_typeof, norm_tierc6_const_fold_cil_typeof in *; exact Hcr
              | apply Clight.eval_Enil ] ] end end end.
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; destruct b;
      eapply ClightBigstep.exec_Sifthenelse;
      [ eapply (proj1 (norm_tierc6_const_fold_cil_expr_eval ge e _ _)); [eassumption | reflexivity]
      | rewrite !cil_to_clight_expr_typeof, norm_tierc6_const_fold_cil_typeof in *; eassumption
      | apply IHs1; eassumption
      | eapply (proj1 (norm_tierc6_const_fold_cil_expr_eval ge e _ _)); [eassumption | reflexivity]
      | rewrite !cil_to_clight_expr_typeof, norm_tierc6_const_fold_cil_typeof in *; eassumption
      | apply IHs2; eassumption ].
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx.
    econstructor;
      [ eapply (proj1 (norm_tierc6_const_fold_cil_expr_eval ge e _ _)); [eassumption | reflexivity]
      | rewrite !cil_to_clight_expr_typeof, norm_tierc6_const_fold_cil_typeof in *; eassumption |].
    eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - destruct oe as [ex|]; simpl in Hx |- *; inv Hx; [|constructor].
    rewrite cil_to_clight_expr_typeof, <- norm_tierc6_const_fold_cil_typeof, <- cil_to_clight_expr_typeof.
    apply ClightBigstep.exec_Sreturn_some.
    eapply (proj1 (norm_tierc6_const_fold_cil_expr_eval ge e _ _)); [eassumption | reflexivity].
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 3. Clight dead temp-copy into assign-then-return (unconditional)          *)
(*    SET(t2 = t1); ASGN(lv = t2); RET(t2) -> ASGN(lv = t1); RET(t1)        *)
(* ========================================================================= *)

Fixpoint norm_tierc6_temp_copy_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSSet t2 (KETemp t1 ty1))
          (KSSeq (KSAssign lv (KETemp t2' ty2'))
                 (KSReturn (Some (KETemp t2'' ty2'')))) =>
      if Z.gtb t2 0 && Z.gtb t1 0 &&
         Pos.eqb (pos_of_z t2) (pos_of_z t2') &&
         Pos.eqb (pos_of_z t2) (pos_of_z t2'') &&
         negb (Pos.eqb (pos_of_z t1) (pos_of_z t2)) &&
         btype_eqb ty1 ty2' && btype_eqb ty1 ty2'' &&
         negb (sc_expr_reads_id (pos_of_z t2) lv) then
        KSSeq (KSAssign lv (KETemp t1 ty1)) (KSReturn (Some (KETemp t1 ty1)))
      else s
  | KSSeq a b => KSSeq (norm_tierc6_temp_copy_clight a) (norm_tierc6_temp_copy_clight b)
  | KSIf c t f => KSIf c (norm_tierc6_temp_copy_clight t) (norm_tierc6_temp_copy_clight f)
  | KSLoop b i => KSLoop (norm_tierc6_temp_copy_clight b) (norm_tierc6_temp_copy_clight i)
  | KSSwitch c cs =>
      KSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc6_temp_copy_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc6_temp_copy_clight b)
  | other => other
  end.

Definition is_non_return_outcome (out : ClightBigstep.outcome) : Prop :=
  match out with
  | ClightBigstep.Out_return _ => False
  | _ => True
  end.

Lemma norm_tierc6_temp_copy_clight_loop : forall fe ge e b b' i i',
  (forall le m tr le' m' out,
     ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt b') tr le' m' out ->
     exists le0,
       ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt b) tr le0 m' out /\
       (is_non_return_outcome out -> le0 = le')) ->
  (forall le m tr le' m' out,
     ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt i') tr le' m' out ->
     exists le0,
       ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt i) tr le0 m' out /\
       (is_non_return_outcome out -> le0 = le')) ->
  forall le m tr le' m' out,
    ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop (to_clight_stmt b') (to_clight_stmt i')) tr le' m' out ->
    exists le0,
      ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop (to_clight_stmt b) (to_clight_stmt i)) tr le0 m' out /\
      (is_non_return_outcome out -> le0 = le').
Proof.
  intros fe ge e b b' i i' IHb IHi le m tr le' m' out Hx.
  remember (Clight.Sloop (to_clight_stmt b') (to_clight_stmt i')) as sl eqn:Esl.
  induction Hx; try discriminate; inv Esl.
  - destruct (IHb _ _ _ _ _ _ Hx) as [l1 [Hb1 Heq1]].
    exists l1; split; [eapply ClightBigstep.exec_Sloop_stop1; eassumption|].
    intro Hnr; apply Heq1;
      lazymatch goal with H : ClightBigstep.out_break_or_return _ _ |- _ => inv H end;
      simpl in *; [exact I | contradiction].
  - destruct (IHb _ _ _ _ _ _ Hx1) as [l1 [Hb1 Heq1]].
    assert (Hl1 : l1 = le1)
      by (apply Heq1; lazymatch goal with H : ClightBigstep.out_normal_or_continue _ |- _ => inv H end; exact I).
    subst l1.
    destruct (IHi _ _ _ _ _ _ Hx2) as [l2 [Hi2 Heq2]].
    exists l2; split; [eapply ClightBigstep.exec_Sloop_stop2; eassumption|].
    intro Hnr; apply Heq2;
      lazymatch goal with H : ClightBigstep.out_break_or_return _ _ |- _ => inv H end;
      simpl in *; [exact I | contradiction].
  - destruct (IHb _ _ _ _ _ _ Hx1) as [l1 [Hb1 Heq1]].
    assert (Hl1 : l1 = le1)
      by (apply Heq1; lazymatch goal with H : ClightBigstep.out_normal_or_continue _ |- _ => inv H end; exact I).
    subst l1.
    destruct (IHi _ _ _ _ _ _ Hx2) as [l2 [Hi2 Heq2]].
    assert (Hl2 : l2 = le2) by (apply Heq2; exact I).
    subst l2.
    destruct (IHHx3 IHb IHi eq_refl) as [l3 [Hl3 Heq3]].
    exists l3; split; [eapply ClightBigstep.exec_Sloop_loop; eassumption | exact Heq3].
Qed.

Lemma norm_tierc6_temp_copy_seq_ls : forall fe ge e ls' ls,
  ls_rel (fun s' s =>
    forall le m tr le' m' out,
      ClightBigstep.exec_stmt fe ge e le m s' tr le' m' out ->
      exists le0,
        ClightBigstep.exec_stmt fe ge e le m s tr le0 m' out /\
        (is_non_return_outcome out -> le0 = le')) ls' ls ->
  forall le m tr le' m' out,
    ClightBigstep.exec_stmt fe ge e le m (Clight.seq_of_labeled_statement ls') tr le' m' out ->
    exists le0,
      ClightBigstep.exec_stmt fe ge e le m (Clight.seq_of_labeled_statement ls) tr le0 m' out /\
      (is_non_return_outcome out -> le0 = le').
Proof.
  intros fe ge e ls'; induction ls' as [|k' s' tl' IH]; intros ls Hrel le m tr le' m' out Hx;
    destruct ls as [|k s tl]; simpl in *; try contradiction.
  - exists le'; split; [exact Hx | intro; reflexivity].
  - destruct Hrel as [-> [Hs Htl]].
    inv Hx.
    + destruct (Hs _ _ _ _ _ _ ltac:(eassumption)) as [l1 [Hs1 Heq1]].
      specialize (Heq1 I); subst l1.
      destruct (IH _ Htl _ _ _ _ _ _ ltac:(eassumption)) as [l2 [Htl2 Heq2]].
      exists l2; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Heq2].
    + destruct (Hs _ _ _ _ _ _ ltac:(eassumption)) as [l1 [Hs1 Heq1]].
      exists l1; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Heq1].
Qed.

Lemma norm_tierc6_temp_copy_clight_exec : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc6_temp_copy_clight s)) tr le' m' out ->
  exists le0,
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le0 m' out /\
    (is_non_return_outcome out -> le0 = le').
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc6_temp_copy_clight] in *;
    try (exists le'; split; [exact Hx | intro; reflexivity]).
  - assert (Hgen :
      ClightBigstep.exec_stmt fe ge e le m
        (to_clight_stmt (KSSeq (norm_tierc6_temp_copy_clight s1) (norm_tierc6_temp_copy_clight s2))) tr le' m' out ->
      exists le0,
        ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq s1 s2)) tr le0 m' out /\
        (is_non_return_outcome out -> le0 = le')).
    { intros H0; simpl in H0 |- *; inv H0.
      - destruct (IHs1 _ _ _ _ _ _ ltac:(eassumption)) as [l1 [H1 Heq1]].
        specialize (Heq1 I); subst l1.
        destruct (IHs2 _ _ _ _ _ _ ltac:(eassumption)) as [l2 [H2 Heq2]].
        exists l2; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Heq2].
      - destruct (IHs1 _ _ _ _ _ _ ltac:(eassumption)) as [l1 [H1 Heq1]].
        exists l1; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Heq1]. }
    destruct s1 as [| |t2 e2| | | | | | | | | | | | |]; try (apply Hgen; exact Hx).
    destruct e2 as [| | | | |t1 ty1| | | | | | | |]; try (apply Hgen; exact Hx).
    destruct s2 as [| | | | | |s2a s2b| | | | | | | | |]; try (apply Hgen; exact Hx).
    destruct s2a as [|lv r2| | | | | | | | | | | | | |]; try (apply Hgen; exact Hx).
    destruct r2 as [| | | | |t2' ty2'| | | | | | | |]; try (apply Hgen; exact Hx).
    destruct s2b as [| | | | | | | | | | | |oe| | |]; try (apply Hgen; exact Hx).
    destruct oe as [re|]; try (apply Hgen; exact Hx).
    destruct re as [| | | | |t2'' ty2''| | | | | | | |]; try (apply Hgen; exact Hx).
    cbn [norm_tierc6_temp_copy_clight] in Hx.
    destruct (Z.gtb t2 0 && Z.gtb t1 0 &&
              Pos.eqb (pos_of_z t2) (pos_of_z t2') &&
              Pos.eqb (pos_of_z t2) (pos_of_z t2'') &&
              negb (Pos.eqb (pos_of_z t1) (pos_of_z t2)) &&
              btype_eqb ty1 ty2' && btype_eqb ty1 ty2'' &&
              negb (sc_expr_reads_id (pos_of_z t2) lv)) eqn:Eg;
      [|exists le'; split; [exact Hx | intro; reflexivity]].
    repeat rewrite andb_true_iff in Eg.
    destruct Eg as [[[[[[[_ _] Ht2'] Ht2''] Hne] Hty'] Hty''] Hnlv].
    apply Pos.eqb_eq in Ht2'; apply Pos.eqb_eq in Ht2''.
    apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne.
    apply btype_eqb_eq in Hty'; apply btype_eqb_eq in Hty''; subst ty2' ty2''.
    apply negb_true_iff in Hnlv.
    simpl in Hx; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with
    | Ha : ClightBigstep.exec_stmt _ _ _ _ m (Clight.Sassign _ _) ?ta ?le1 ?m1 ClightBigstep.Out_normal,
      Hr : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Sreturn _) ?trr le' m' out |- _ =>
      inv Ha; inv Hr;
      lazymatch goal with
      | Hlv : Clight.eval_lvalue _ _ ?le0 m (to_clight_expr lv) ?loc ?ofs ?bf,
        Ht1a : Clight.eval_expr _ _ ?le0 m (Clight.Etempvar (pos_of_z t1) _) ?v1,
        Hca : Cop.sem_cast ?v1 _ _ m = Some ?vc,
        Has : Clight.assign_loc _ _ m ?loc ?ofs ?bf ?vc ?m1',
        Ht1r : Clight.eval_expr _ _ ?le0 ?m1' (Clight.Etempvar (pos_of_z t1) _) ?v2 |- _ =>
        inv Ht1a; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        inv Ht1r; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        set (le_s := Maps.PTree.set (pos_of_z t2) v1 le0);
        assert (Hlv_s : Clight.eval_lvalue ge e le_s m (to_clight_expr lv) loc ofs bf)
          by (eapply (proj2 (eval_expr_te_agree ge e m le0 le_s));
              [exact Hlv | reflexivity | intros id Hid; unfold le_s; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; congruence]]);
        assert (Hv2 : v2 = v1) by congruence; subst v2;
        exists le_s; split; [|simpl; contradiction];
        cbn [to_clight_stmt]; rewrite !E0_left; rewrite <- (E0_left E0);
        eapply ClightBigstep.exec_Sseq_1;
        [ eapply ClightBigstep.exec_Sset; eapply Clight.eval_Etempvar; eassumption
        | rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
          [ eapply ClightBigstep.exec_Sassign;
            [ exact Hlv_s
            | eapply Clight.eval_Etempvar; unfold le_s; rewrite <- Ht2', Maps.PTree.gss; reflexivity
            | exact Hca | exact Has ]
          | change (Clight.typeof (Clight.Etempvar (pos_of_z t1) (to_ctype ty1)))
              with (Clight.typeof (to_clight_expr (KETemp t2'' ty1)));
            eapply ClightBigstep.exec_Sreturn_some;
            eapply Clight.eval_Etempvar; unfold le_s; rewrite <- Ht2'', Maps.PTree.gss; reflexivity ] ] end end.
  - simpl in Hx |- *; inv Hx; destruct b.
    + destruct (IHs1 _ _ _ _ _ _ ltac:(eassumption)) as [l0 [H0 Heq0]].
      exists l0; split; [eapply ClightBigstep.exec_Sifthenelse; eassumption | exact Heq0].
    + destruct (IHs2 _ _ _ _ _ _ ltac:(eassumption)) as [l0 [H0 Heq0]].
      exists l0; split; [eapply ClightBigstep.exec_Sifthenelse; eassumption | exact Heq0].
  - eapply norm_tierc6_temp_copy_clight_loop; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx.
    lazymatch goal with Hsw : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement (Clight.select_switch _ ?ls')) _ _ _ _ |- _ =>
      lazymatch goal with |- context [Clight.Sswitch _ ?ls] =>
        let Hrel := fresh "Hrel" in
        assert (Hrel : ls_rel (fun s' s =>
          forall le m tr le' m' out,
            ClightBigstep.exec_stmt fe ge e le m s' tr le' m' out ->
            exists le0,
              ClightBigstep.exec_stmt fe ge e le m s tr le0 m' out /\
              (is_non_return_outcome out -> le0 = le')) ls' ls) by
          (match goal with Hca : clight_cases_all _ ?cs |- _ =>
            clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
            destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end);
        destruct (norm_tierc6_temp_copy_seq_ls fe ge e _ _ (select_switch_rel _ _ _ _ Hrel) _ _ _ _ _ _ Hsw)
          as [l0 [Hl0 Heq0]];
        exists l0; split;
          [ econstructor; [eassumption | eassumption | exact Hl0]
          | intro Hnr; apply Heq0; destruct out0; simpl in *; try exact I; try contradiction ] end end.
  - inv Hx.
Qed.

Lemma norm_tierc6_temp_copy_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc6_temp_copy_clight s)) tr le' m' out ->
  exists le0,
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le0 m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierc6_temp_copy_clight_exec fe ge e s le m tr le' m' out Hx) as [l0 [H0 _]].
  exists l0; exact H0.
Qed.

(* ========================================================================= *)
(* 4. Clight pure s32 constant folding & u32/u64 binop constant promotion    *)
(* ========================================================================= *)

Definition promote_s32_const_clight_for (other_ty : btype) (e : clight_expr) : clight_expr :=
  match e with
  | KEConstInt k (BTint BI32 BSigned false) =>
      if in_nonneg_s32_range k then
        match other_ty with
        | BTint BI32 BUnsigned false => KEConstInt k (BTint BI32 BUnsigned false)
        | BTlong BUnsigned false => KEConstLong k (BTlong BUnsigned false)
        | _ => e
        end
      else e
  | _ => e
  end.

Definition fold_clight_binop_step (op : bbinop) (a b : clight_expr) (ty : btype) : clight_expr :=
  match op, a, b, ty with
  | BAdd, KEConstInt x (BTint BI32 BSigned false),
          KEConstInt y (BTint BI32 BSigned false),
          BTint BI32 BSigned false =>
      if in_s32_range x && in_s32_range y && in_s32_range (x + y) then
        KEConstInt (x + y) (BTint BI32 BSigned false)
      else KEBinop op a b ty
  | BSub, KEConstInt x (BTint BI32 BSigned false),
          KEConstInt y (BTint BI32 BSigned false),
          BTint BI32 BSigned false =>
      if in_s32_range x && in_s32_range y && in_s32_range (x - y) then
        KEConstInt (x - y) (BTint BI32 BSigned false)
      else KEBinop op a b ty
  | BMul, KEConstInt x (BTint BI32 BSigned false),
          KEConstInt y (BTint BI32 BSigned false),
          BTint BI32 BSigned false =>
      if in_s32_range x && in_s32_range y && in_s32_range (x * y) then
        KEConstInt (x * y) (BTint BI32 BSigned false)
      else KEBinop op a b ty
  | BDiv, KEConstInt x (BTint BI32 BSigned false),
          KEConstInt y (BTint BI32 BSigned false),
          BTint BI32 BSigned false =>
      if in_nonneg_s32_range x && Z.ltb 0 y && Z.leb y 2147483647 then
        KEConstInt (Z.quot x y) (BTint BI32 BSigned false)
      else KEBinop op a b ty
  | BShl, KEConstInt x (BTint BI32 BSigned false),
          KEConstInt y (BTint BI32 BSigned false),
          BTint BI32 BSigned false =>
      if in_nonneg_s32_range x && Z.leb 0 y && Z.leb y 30 && in_nonneg_s32_range (Z.shiftl x y) then
        KEConstInt (Z.shiftl x y) (BTint BI32 BSigned false)
      else KEBinop op a b ty
  | _, _, _, _ =>
      if is_promotable_binop op then
        let b' := promote_s32_const_clight_for (clight_typeof a) b in
        let a' := promote_s32_const_clight_for (clight_typeof b') a in
        KEBinop op a' b' ty
      else KEBinop op a b ty
  end.

Fixpoint norm_tierc6_const_fold_clight_expr (e : clight_expr) : clight_expr :=
  match e with
  | KEDeref a t => KEDeref (norm_tierc6_const_fold_clight_expr a) t
  | KEAddrof a t => KEAddrof (norm_tierc6_const_fold_clight_expr a) t
  | KEUnop op a t => KEUnop op (norm_tierc6_const_fold_clight_expr a) t
  | KEBinop op a b t =>
      fold_clight_binop_step op
        (norm_tierc6_const_fold_clight_expr a)
        (norm_tierc6_const_fold_clight_expr b) t
  | KECast a t => KECast (norm_tierc6_const_fold_clight_expr a) t
  | KEField a f t => KEField (norm_tierc6_const_fold_clight_expr a) f t
  | other => other
  end.

Fixpoint norm_tierc6_const_fold_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv rhs =>
      KSAssign (norm_tierc6_const_fold_clight_expr lv) (norm_tierc6_const_fold_clight_expr rhs)
  | KSSet t rhs => KSSet t (norm_tierc6_const_fold_clight_expr rhs)
  | KSCall ret fn args =>
      KSCall ret (norm_tierc6_const_fold_clight_expr fn)
        (map norm_tierc6_const_fold_clight_expr args)
  | KSVolatileLoad r addr ty =>
      KSVolatileLoad r (norm_tierc6_const_fold_clight_expr addr) ty
  | KSVolatileStore addr rhs ty =>
      KSVolatileStore (norm_tierc6_const_fold_clight_expr addr) (norm_tierc6_const_fold_clight_expr rhs) ty
  | KSSeq a b => KSSeq (norm_tierc6_const_fold_clight a) (norm_tierc6_const_fold_clight b)
  | KSIf c t f =>
      KSIf (norm_tierc6_const_fold_clight_expr c)
        (norm_tierc6_const_fold_clight t) (norm_tierc6_const_fold_clight f)
  | KSLoop b i => KSLoop (norm_tierc6_const_fold_clight b) (norm_tierc6_const_fold_clight i)
  | KSSwitch c cs =>
      KSSwitch (norm_tierc6_const_fold_clight_expr c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc6_const_fold_clight b) :: go tl end) cs)
  | KSReturn oe => KSReturn (option_map norm_tierc6_const_fold_clight_expr oe)
  | KSLabel l b => KSLabel l (norm_tierc6_const_fold_clight b)
  | other => other
  end.

Lemma fold_clight_binop_step_typeof : forall op a b ty,
  clight_typeof (fold_clight_binop_step op a b ty) = ty.
Proof.
  intros op a b ty; unfold fold_clight_binop_step.
  destruct op; try (destruct (is_promotable_binop _); reflexivity);
    destruct a as [x ta| | | | | | | | | | | | |];
    try (destruct (is_promotable_binop _); reflexivity);
    destruct ta as [|[] [] [|]| | | | | | |];
    try (destruct (is_promotable_binop _); reflexivity);
    destruct b as [y tb| | | | | | | | | | | | |];
    try (destruct (is_promotable_binop _); reflexivity);
    destruct tb as [|[] [] [|]| | | | | | |];
    try (destruct (is_promotable_binop _); reflexivity);
    destruct ty as [|[] [] [|]| | | | | | |];
    try (destruct (is_promotable_binop _); reflexivity);
    destruct (_ && _); reflexivity.
Qed.

Lemma norm_tierc6_const_fold_clight_typeof : forall e,
  clight_typeof (norm_tierc6_const_fold_clight_expr e) = clight_typeof e.
Proof.
  induction e; simpl; try reflexivity; apply fold_clight_binop_step_typeof.
Qed.

Lemma promote_s32_const_clight_r_sound : forall ge e le m op a b ty va vb v,
  is_promotable_binop op = true ->
  Clight.eval_expr ge e le m (to_clight_expr a) va ->
  Clight.eval_expr ge e le m (to_clight_expr (promote_s32_const_clight_for (clight_typeof a) b)) vb ->
  Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op)
    va (to_ctype (clight_typeof a))
    vb (to_ctype (clight_typeof (promote_s32_const_clight_for (clight_typeof a) b))) m = Some v ->
  Clight.eval_expr ge e le m
    (Clight.Ebinop (to_clight_binop op) (to_clight_expr a) (to_clight_expr b) (to_ctype ty)) v.
Proof.
  intros ge e le m op a b ty va vb v Hop Ha Hb Hsem.
  unfold promote_s32_const_clight_for in Hb, Hsem.
  destruct b as [k tb| | | | | | | | | | | | |];
    try (eapply Clight.eval_Ebinop; [exact Ha | exact Hb | rewrite !to_clight_expr_typeof; exact Hsem]).
  destruct tb as [|[] [] [|]| | | | | | |];
    try (eapply Clight.eval_Ebinop; [exact Ha | exact Hb | rewrite !to_clight_expr_typeof; exact Hsem]).
  destruct (in_nonneg_s32_range k) eqn:Hr;
    try (eapply Clight.eval_Ebinop; [exact Ha | exact Hb | rewrite !to_clight_expr_typeof; exact Hsem]).
  unfold in_nonneg_s32_range in Hr; apply andb_true_iff in Hr as [Hlo Hhi];
    apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
  destruct (clight_typeof a) as [|[] [] [|]|[] [|]| | | | | |] eqn:Hta;
    try (eapply Clight.eval_Ebinop; [exact Ha | exact Hb | rewrite !to_clight_expr_typeof, Hta; exact Hsem]).
  - simpl in Hb, Hsem; inv Hb; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    eapply Clight.eval_Ebinop; [exact Ha | apply Clight.eval_Econst_int|].
    rewrite !to_clight_expr_typeof, Hta; cbn [clight_typeof to_ctype].
    destruct op; simpl in Hop; try discriminate;
      unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
             Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_cmp,
             Cop.sem_binarith, Cop.sem_cast in Hsem |- *;
      simpl in Hsem |- *; exact Hsem.
  - simpl in Hb, Hsem; inv Hb; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    eapply Clight.eval_Ebinop; [exact Ha | apply Clight.eval_Econst_int|].
    rewrite !to_clight_expr_typeof, Hta; cbn [clight_typeof to_ctype].
    destruct op; simpl in Hop; try discriminate;
      unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
             Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_cmp,
             Cop.sem_binarith, Cop.sem_cast, Cop.cast_int_long in Hsem |- *;
      simpl in Hsem |- *; rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
      exact Hsem.
Qed.

Lemma promote_s32_const_clight_l_sound : forall ge e le m op a b ty va vb v,
  is_promotable_binop op = true ->
  Clight.eval_expr ge e le m (to_clight_expr (promote_s32_const_clight_for (clight_typeof b) a)) va ->
  Clight.eval_expr ge e le m (to_clight_expr b) vb ->
  Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op)
    va (to_ctype (clight_typeof (promote_s32_const_clight_for (clight_typeof b) a)))
    vb (to_ctype (clight_typeof b)) m = Some v ->
  Clight.eval_expr ge e le m
    (Clight.Ebinop (to_clight_binop op) (to_clight_expr a) (to_clight_expr b) (to_ctype ty)) v.
Proof.
  intros ge e le m op a b ty va vb v Hop Ha Hb Hsem.
  unfold promote_s32_const_clight_for in Ha, Hsem.
  destruct a as [k ta| | | | | | | | | | | | |];
    try (eapply Clight.eval_Ebinop; [exact Ha | exact Hb | rewrite !to_clight_expr_typeof; exact Hsem]).
  destruct ta as [|[] [] [|]| | | | | | |];
    try (eapply Clight.eval_Ebinop; [exact Ha | exact Hb | rewrite !to_clight_expr_typeof; exact Hsem]).
  destruct (in_nonneg_s32_range k) eqn:Hr;
    try (eapply Clight.eval_Ebinop; [exact Ha | exact Hb | rewrite !to_clight_expr_typeof; exact Hsem]).
  unfold in_nonneg_s32_range in Hr; apply andb_true_iff in Hr as [Hlo Hhi];
    apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
  destruct (clight_typeof b) as [|[] [] [|]|[] [|]| | | | | |] eqn:Htb;
    try (eapply Clight.eval_Ebinop; [exact Ha | exact Hb | rewrite !to_clight_expr_typeof, Htb; exact Hsem]).
  - simpl in Ha, Hsem; inv Ha; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    eapply Clight.eval_Ebinop; [apply Clight.eval_Econst_int | exact Hb|].
    rewrite !to_clight_expr_typeof, Htb; cbn [clight_typeof to_ctype].
    destruct op; simpl in Hop; try discriminate;
      unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
             Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_cmp,
             Cop.sem_binarith, Cop.sem_cast in Hsem |- *;
      simpl in Hsem |- *; exact Hsem.
  - simpl in Ha, Hsem; inv Ha; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    eapply Clight.eval_Ebinop; [apply Clight.eval_Econst_int | exact Hb|].
    rewrite !to_clight_expr_typeof, Htb; cbn [clight_typeof to_ctype].
    destruct op; simpl in Hop; try discriminate;
      unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
             Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_cmp,
             Cop.sem_binarith, Cop.sem_cast, Cop.cast_int_long in Hsem |- *;
      simpl in Hsem |- *; rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
      exact Hsem.
Qed.

Lemma promote_clight_both_sound : forall ge e le m op a b ty v,
  is_promotable_binop op = true ->
  Clight.eval_expr ge e le m
    (to_clight_expr
      (let b' := promote_s32_const_clight_for (clight_typeof a) b in
       let a' := promote_s32_const_clight_for (clight_typeof b') a in
       KEBinop op a' b' ty)) v ->
  Clight.eval_expr ge e le m
    (Clight.Ebinop (to_clight_binop op) (to_clight_expr a) (to_clight_expr b) (to_ctype ty)) v.
Proof.
  intros ge e le m op a b ty v Hop Hev.
  cbv zeta in Hev.
  set (b' := promote_s32_const_clight_for (clight_typeof a) b) in *.
  set (a' := promote_s32_const_clight_for (clight_typeof b') a) in *.
  cbn [to_clight_expr] in Hev; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  lazymatch goal with
  | Ha' : Clight.eval_expr _ _ _ _ (to_clight_expr a') ?va,
    Hb' : Clight.eval_expr _ _ _ _ (to_clight_expr b') ?vb,
    Hs : Cop.sem_binary_operation _ _ ?va _ ?vb _ m = Some v |- _ =>
    rewrite !to_clight_expr_typeof in Hs;
    pose proof (promote_s32_const_clight_l_sound ge e le m op a b' ty va vb v Hop Ha' Hb' Hs) as Hl;
    inv Hl; [|match goal with Hl0 : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
    lazymatch goal with
    | Ha0 : Clight.eval_expr _ _ _ _ (to_clight_expr a) ?va0,
      Hb0 : Clight.eval_expr _ _ _ _ (to_clight_expr b') ?vb0,
      Hs0 : Cop.sem_binary_operation _ _ ?va0 _ ?vb0 _ m = Some v |- _ =>
      rewrite !to_clight_expr_typeof in Hs0;
      exact (promote_s32_const_clight_r_sound ge e le m op a b ty va0 vb0 v Hop Ha0 Hb0 Hs0) end end.
Qed.

Lemma fold_clight_binop_step_sound : forall ge e le m op a b ty v,
  Clight.eval_expr ge e le m (to_clight_expr (fold_clight_binop_step op a b ty)) v ->
  Clight.eval_expr ge e le m
    (Clight.Ebinop (to_clight_binop op) (to_clight_expr a) (to_clight_expr b) (to_ctype ty)) v.
Proof.
  intros ge e le m op a b ty v Hev.
  assert (Hfb :
    Clight.eval_expr ge e le m
      (to_clight_expr (if is_promotable_binop op then
         let b' := promote_s32_const_clight_for (clight_typeof a) b in
         let a' := promote_s32_const_clight_for (clight_typeof b') a in
         KEBinop op a' b' ty
       else KEBinop op a b ty)) v ->
    Clight.eval_expr ge e le m
      (Clight.Ebinop (to_clight_binop op) (to_clight_expr a) (to_clight_expr b) (to_ctype ty)) v).
  { destruct (is_promotable_binop op) eqn:Hp; intro H0; [exact (promote_clight_both_sound ge e le m op a b ty v Hp H0) | exact H0]. }
  unfold fold_clight_binop_step in Hev.
  destruct op; try (apply Hfb; exact Hev);
    destruct a as [x ta| | | | | | | | | | | | |]; try (apply Hfb; exact Hev);
    destruct ta as [|[] [] [|]| | | | | | |]; try (apply Hfb; exact Hev);
    destruct b as [y tb| | | | | | | | | | | | |]; try (apply Hfb; exact Hev);
    destruct tb as [|[] [] [|]| | | | | | |]; try (apply Hfb; exact Hev);
    destruct ty as [|[] [] [|]| | | | | | |]; try (apply Hfb; exact Hev).
  - destruct (in_s32_range x && in_s32_range y && in_s32_range (x + y)) eqn:Eg; [|exact Hev].
    simpl in Hev; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    repeat rewrite andb_true_iff in Eg; unfold in_s32_range in Eg; repeat rewrite andb_true_iff in Eg;
      destruct Eg as [[[Hx1 Hx2] [Hy1 Hy2]] [Hz1 Hz2]]; repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
    eapply Clight.eval_Ebinop; [apply Clight.eval_Econst_int | apply Clight.eval_Econst_int|].
    change (Some (Vint (Int.add (Int.repr x) (Int.repr y))) = Some (Vint (Int.repr (x + y)))).
    rewrite Int.add_signed, !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); reflexivity.
  - destruct (in_s32_range x && in_s32_range y && in_s32_range (x - y)) eqn:Eg; [|exact Hev].
    simpl in Hev; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    repeat rewrite andb_true_iff in Eg; unfold in_s32_range in Eg; repeat rewrite andb_true_iff in Eg;
      destruct Eg as [[[Hx1 Hx2] [Hy1 Hy2]] [Hz1 Hz2]]; repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
    eapply Clight.eval_Ebinop; [apply Clight.eval_Econst_int | apply Clight.eval_Econst_int|].
    change (Some (Vint (Int.sub (Int.repr x) (Int.repr y))) = Some (Vint (Int.repr (x - y)))).
    rewrite Int.sub_signed, !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); reflexivity.
  - destruct (in_s32_range x && in_s32_range y && in_s32_range (x * y)) eqn:Eg; [|exact Hev].
    simpl in Hev; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    repeat rewrite andb_true_iff in Eg; unfold in_s32_range in Eg; repeat rewrite andb_true_iff in Eg;
      destruct Eg as [[[Hx1 Hx2] [Hy1 Hy2]] [Hz1 Hz2]]; repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
    eapply Clight.eval_Ebinop; [apply Clight.eval_Econst_int | apply Clight.eval_Econst_int|].
    change (Some (Vint (Int.mul (Int.repr x) (Int.repr y))) = Some (Vint (Int.repr (x * y)))).
    rewrite Int.mul_signed, !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); reflexivity.
  - destruct (in_nonneg_s32_range x && Z.ltb 0 y && Z.leb y 2147483647) eqn:Eg; [|exact Hev].
    simpl in Hev; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    repeat rewrite andb_true_iff in Eg; unfold in_nonneg_s32_range in Eg; repeat rewrite andb_true_iff in Eg;
      destruct Eg as [[[Hx1 Hx2] Hy1] Hy2]; apply Z.ltb_lt in Hy1;
      repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
    eapply Clight.eval_Ebinop; [apply Clight.eval_Econst_int | apply Clight.eval_Econst_int|].
    change ((if Int.eq (Int.repr y) Int.zero || Int.eq (Int.repr x) (Int.repr Int.min_signed) && Int.eq (Int.repr y) Int.mone
             then None else Some (Vint (Int.divs (Int.repr x) (Int.repr y)))) = Some (Vint (Int.repr (Z.quot x y)))).
    destruct (Int.eq (Int.repr y) Int.zero) eqn:Ez.
    + apply Int.same_if_eq in Ez; apply (f_equal Int.signed) in Ez;
      rewrite Int.signed_zero, Int.signed_repr in Ez by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); lia.
    + destruct (Int.eq (Int.repr x) (Int.repr Int.min_signed) && Int.eq (Int.repr y) Int.mone) eqn:Eov.
      * apply andb_true_iff in Eov as [_ Em]; apply Int.same_if_eq in Em; apply (f_equal Int.signed) in Em;
        rewrite Int.signed_mone, Int.signed_repr in Em by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); lia.
      * simpl; unfold Int.divs; rewrite !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); reflexivity.
  - destruct (in_nonneg_s32_range x && Z.leb 0 y && Z.leb y 30 && in_nonneg_s32_range (Z.shiftl x y)) eqn:Eg; [|exact Hev].
    simpl in Hev; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    repeat rewrite andb_true_iff in Eg; unfold in_nonneg_s32_range in Eg; repeat rewrite andb_true_iff in Eg;
      destruct Eg as [[[[Hx1 Hx2] Hy1] Hy2] _]; repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
    eapply Clight.eval_Ebinop; [apply Clight.eval_Econst_int | apply Clight.eval_Econst_int|].
    change ((if Int.ltu (Int.repr y) Int.iwordsize then Some (Vint (Int.shl (Int.repr x) (Int.repr y))) else None) = Some (Vint (Int.repr (Z.shiftl x y)))).
    unfold Int.ltu; rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
    destruct (zlt y (Int.unsigned Int.iwordsize)); [|change (Int.unsigned Int.iwordsize) with 32 in *; lia].
    unfold Int.shl; rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); reflexivity.
Qed.

Lemma norm_tierc6_const_fold_clight_expr_eval :
  forall ge e le m a,
    (forall v, Clight.eval_expr ge e le m (to_clight_expr (norm_tierc6_const_fold_clight_expr a)) v ->
               Clight.eval_expr ge e le m (to_clight_expr a) v) /\
    (forall loc ofs bf, Clight.eval_lvalue ge e le m (to_clight_expr (norm_tierc6_const_fold_clight_expr a)) loc ofs bf ->
                        Clight.eval_lvalue ge e le m (to_clight_expr a) loc ofs bf).
Proof.
  intros ge e le m a; induction a; split; intros; try exact H.
  - simpl in H |- *; inv H; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _ |- _ =>
      inv Hl; eapply Clight.eval_Elvalue; [constructor; apply (proj1 IHa); eassumption | eassumption] end.
  - simpl in H |- *; inv H; constructor; apply (proj1 IHa); eassumption.
  - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      constructor; apply (proj2 IHa); eassumption.
  - simpl in H; inv H.
  - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      econstructor; [apply (proj1 IHa); eassumption | rewrite !to_clight_expr_typeof, norm_tierc6_const_fold_clight_typeof in *; eassumption].
  - simpl in H; inv H.
  - simpl in H |- *; apply fold_clight_binop_step_sound in H; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      econstructor; [apply (proj1 IHa1); eassumption | apply (proj1 IHa2); eassumption
      | rewrite !to_clight_expr_typeof, !norm_tierc6_const_fold_clight_typeof in *; eassumption].
  - exfalso;
      assert (Hsh : match fold_clight_binop_step op (norm_tierc6_const_fold_clight_expr a1) (norm_tierc6_const_fold_clight_expr a2) ty with
                    | KEConstInt _ _ | KEBinop _ _ _ _ => True | _ => False end).
      { generalize (norm_tierc6_const_fold_clight_expr a1) (norm_tierc6_const_fold_clight_expr a2); intros x1 x2.
        unfold fold_clight_binop_step.
        destruct op; try (destruct (is_promotable_binop _); exact I);
          destruct x1 as [vx ta| | | | | | | | | | | | |]; try (destruct (is_promotable_binop _); exact I);
          destruct ta as [|[] [] [|]| | | | | | |]; try (destruct (is_promotable_binop _); exact I);
          destruct x2 as [vy tb| | | | | | | | | | | | |]; try (destruct (is_promotable_binop _); exact I);
          destruct tb as [|[] [] [|]| | | | | | |]; try (destruct (is_promotable_binop _); exact I);
          destruct ty as [|[] [] [|]| | | | | | |]; try (destruct (is_promotable_binop _); exact I);
          destruct (_ && _); exact I. }
      simpl in H; destruct (fold_clight_binop_step op (norm_tierc6_const_fold_clight_expr a1) (norm_tierc6_const_fold_clight_expr a2) ty);
      try contradiction; simpl in H; inv H.
  - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      econstructor; [apply (proj1 IHa); eassumption | rewrite !to_clight_expr_typeof, norm_tierc6_const_fold_clight_typeof in *; eassumption].
  - simpl in H; inv H.
  - simpl in H |- *; inv H; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Efield _ _ _) _ _ _ |- _ =>
      inv Hl;
      [ eapply Clight.eval_Elvalue;
        [ eapply Clight.eval_Efield_struct;
          [apply (proj1 IHa); eassumption | rewrite !to_clight_expr_typeof, norm_tierc6_const_fold_clight_typeof in *; eassumption | eassumption | eassumption]
        | eassumption]
      | eapply Clight.eval_Elvalue;
        [ eapply Clight.eval_Efield_union;
          [apply (proj1 IHa); eassumption | rewrite !to_clight_expr_typeof, norm_tierc6_const_fold_clight_typeof in *; eassumption | eassumption | eassumption]
        | eassumption]] end.
  - simpl in H |- *; inv H;
      [ eapply Clight.eval_Efield_struct;
        [apply (proj1 IHa); eassumption | rewrite !to_clight_expr_typeof, norm_tierc6_const_fold_clight_typeof in *; eassumption | eassumption | eassumption]
      | eapply Clight.eval_Efield_union;
        [apply (proj1 IHa); eassumption | rewrite !to_clight_expr_typeof, norm_tierc6_const_fold_clight_typeof in *; eassumption | eassumption | eassumption] ].
Qed.

Lemma norm_tierc6_const_fold_clight_exprlist_sound : forall ge e le m args tys vs,
  Clight.eval_exprlist ge e le m (map to_clight_expr (map norm_tierc6_const_fold_clight_expr args)) tys vs ->
  Clight.eval_exprlist ge e le m (map to_clight_expr args) tys vs.
Proof.
  intros ge e le m args; induction args as [|a tl IH]; intros tys vs H; simpl in H |- *; inv H; [constructor|].
  econstructor;
    [ apply (proj1 (norm_tierc6_const_fold_clight_expr_eval ge e le m a)); eassumption
    | rewrite !to_clight_expr_typeof, norm_tierc6_const_fold_clight_typeof in *; eassumption
    | apply IH; eassumption ].
Qed.

Lemma norm_tierc6_const_fold_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc6_const_fold_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc6_const_fold_clight] in Hx; try exact Hx.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sassign;
      [ apply (proj2 (norm_tierc6_const_fold_clight_expr_eval ge e _ _ _)); eassumption
      | apply (proj1 (norm_tierc6_const_fold_clight_expr_eval ge e _ _ _)); eassumption
      | rewrite !to_clight_expr_typeof, !norm_tierc6_const_fold_clight_typeof in *; eassumption
      | rewrite !to_clight_expr_typeof, norm_tierc6_const_fold_clight_typeof in *; eassumption ].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sset;
      apply (proj1 (norm_tierc6_const_fold_clight_expr_eval ge e _ _ _)); eassumption.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Scall;
      [ rewrite !to_clight_expr_typeof, norm_tierc6_const_fold_clight_typeof in *; eassumption
      | apply (proj1 (norm_tierc6_const_fold_clight_expr_eval ge e _ _ _)); eassumption
      | apply norm_tierc6_const_fold_clight_exprlist_sound; eassumption
      | eassumption | eassumption | eassumption ].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [apply (norm_tierc6_const_fold_clight_exprlist_sound ge e _ _ [_]); eassumption | eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [apply (norm_tierc6_const_fold_clight_exprlist_sound ge e _ _ [_; _]); eassumption | eassumption].
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse;
      [ apply (proj1 (norm_tierc6_const_fold_clight_expr_eval ge e _ _ _)); eassumption
      | rewrite !to_clight_expr_typeof, norm_tierc6_const_fold_clight_typeof in *; eassumption
      | apply IHs1; eassumption
      | apply (proj1 (norm_tierc6_const_fold_clight_expr_eval ge e _ _ _)); eassumption
      | rewrite !to_clight_expr_typeof, norm_tierc6_const_fold_clight_typeof in *; eassumption
      | apply IHs2; eassumption ].
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor;
      [ apply (proj1 (norm_tierc6_const_fold_clight_expr_eval ge e _ _ _)); eassumption
      | rewrite !to_clight_expr_typeof, norm_tierc6_const_fold_clight_typeof in *; eassumption|].
    eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - destruct oe as [ex|]; simpl in Hx |- *; inv Hx; [|constructor].
    rewrite to_clight_expr_typeof, norm_tierc6_const_fold_clight_typeof, <- to_clight_expr_typeof.
    apply ClightBigstep.exec_Sreturn_some;
      apply (proj1 (norm_tierc6_const_fold_clight_expr_eval ge e _ _ ex)); eassumption.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 5. CIL post-increment complex lvalue alignment (unconditional)            *)
(*    SET(t = lv); ASGN(lv = lv op c) -> SET(t = lv); ASGN(lv = t op c)      *)
(* ========================================================================= *)

Fixpoint cil_expr_reads_temp_id (tid : ident) (e : cil_expr) : bool :=
  match e with
  | CETemp id _ => Pos.eqb (pos_of_z id) tid
  | CEDeref a _ | CEAddrof a _ | CEUnop _ a _ | CECast a _ | CEField a _ _ | CEBitfield a _ _ =>
      cil_expr_reads_temp_id tid a
  | CEBinop _ a b _ => cil_expr_reads_temp_id tid a || cil_expr_reads_temp_id tid b
  | CECond c a b _ => cil_expr_reads_temp_id tid c || cil_expr_reads_temp_id tid a || cil_expr_reads_temp_id tid b
  | _ => false
  end.

Definition is_nonvar_cil_expr (e : cil_expr) : bool :=
  match e with
  | CEVar _ _
  | CEDeref (CEVar _ _) _
  | CEField (CEVar _ _) _ _
  | CEField (CEDeref (CEVar _ _) _) _ _ => false
  | _ => true
  end.

Definition rewrite_postinc_lval_cil (s1 s2 : cil_stmt) : cil_stmt :=
  match s1 with
  | CSSetTemp t e0 =>
      match s2 with
      | CSAssign lv (CEBinop op e1 c ty) =>
          if Z.gtb t 0 && is_nonvar_cil_expr e0 &&
             cil_expr_eqb e0 (cil_lval_to_expr lv) &&
             cil_expr_eqb e0 e1 &&
             negb (cil_expr_reads_temp_id (pos_of_z t) e0) then
            CSSeq s1 (CSAssign lv (CEBinop op (CETemp t (cil_typeof e0)) c ty))
          else CSSeq s1 s2
      | CSSeq (CSAssign lv (CEBinop op e1 c ty)) rest =>
          if Z.gtb t 0 && is_nonvar_cil_expr e0 &&
             cil_expr_eqb e0 (cil_lval_to_expr lv) &&
             cil_expr_eqb e0 e1 &&
             negb (cil_expr_reads_temp_id (pos_of_z t) e0) then
            CSSeq s1 (CSSeq (CSAssign lv (CEBinop op (CETemp t (cil_typeof e0)) c ty)) rest)
          else CSSeq s1 s2
      | _ => CSSeq s1 s2
      end
  | _ => CSSeq s1 s2
  end.

Fixpoint norm_tierc6_postinc_lval_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq a b => rewrite_postinc_lval_cil (norm_tierc6_postinc_lval_cil a) (norm_tierc6_postinc_lval_cil b)
  | CSIf c t f => CSIf c (norm_tierc6_postinc_lval_cil t) (norm_tierc6_postinc_lval_cil f)
  | CSLoop b i => CSLoop (norm_tierc6_postinc_lval_cil b) (norm_tierc6_postinc_lval_cil i)
  | CSSwitch c cs =>
      CSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc6_postinc_lval_cil b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc6_postinc_lval_cil b)
  | other => other
  end.

Lemma cil_expr_te_agree_set : forall ge e le m tid vt a,
  cil_expr_reads_temp_id tid a = false ->
  (forall v,
     Clight.eval_expr ge e (Maps.PTree.set tid vt le) m (cil_to_clight_expr a) v ->
     Clight.eval_expr ge e le m (cil_to_clight_expr a) v) /\
  (forall loc ofs bf,
     Clight.eval_lvalue ge e (Maps.PTree.set tid vt le) m (cil_to_clight_expr a) loc ofs bf ->
     Clight.eval_lvalue ge e le m (cil_to_clight_expr a) loc ofs bf).
Proof.
  intros ge e le m tid vt a; induction a; intros Hnr; split; intros;
    try solve [simpl in H |- *; inv H; try constructor; match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  - simpl in H |- *; inv H; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Evar _ _) _ _ _ |- _ =>
      inv Hl;
      [ eapply Clight.eval_Elvalue; [eapply Clight.eval_Evar_local; eassumption | eassumption]
      | eapply Clight.eval_Elvalue; [eapply Clight.eval_Evar_global; eassumption | eassumption] ] end.
  - simpl in H |- *; inv H; [eapply Clight.eval_Evar_local | eapply Clight.eval_Evar_global]; eassumption.
  - simpl in H, Hnr |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    apply Clight.eval_Etempvar;
      lazymatch goal with Hg : Maps.PTree.get _ (Maps.PTree.set _ _ _) = Some _ |- _ =>
        rewrite Maps.PTree.gso in Hg by (intro Heq; subst; rewrite Pos.eqb_refl in Hnr; discriminate); exact Hg end.
  - simpl in H, Hnr |- *; inv H; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _ |- _ =>
      inv Hl; eapply Clight.eval_Elvalue; [constructor; apply (proj1 (IHa Hnr)); eassumption | eassumption] end.
  - simpl in H, Hnr |- *; inv H; constructor; apply (proj1 (IHa Hnr)); eassumption.
  - simpl in H, Hnr |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      constructor; apply (proj2 (IHa Hnr)); eassumption.
  - simpl in H, Hnr |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      econstructor; [apply (proj1 (IHa Hnr)); eassumption | eassumption].
  - simpl in H, Hnr |- *; apply orb_false_iff in Hnr as [Hnr1 Hnr2];
      inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      econstructor; [apply (proj1 (IHa1 Hnr1)); eassumption | apply (proj1 (IHa2 Hnr2)); eassumption | eassumption].
  - simpl in H, Hnr |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      econstructor; [apply (proj1 (IHa Hnr)); eassumption | eassumption].
  - simpl in H, Hnr |- *; inv H; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Efield _ _ _) _ _ _ |- _ =>
      inv Hl;
      [eapply Clight.eval_Elvalue; [eapply Clight.eval_Efield_struct; [apply (proj1 (IHa Hnr)); eassumption | eassumption | eassumption | eassumption] | eassumption]
      |eapply Clight.eval_Elvalue; [eapply Clight.eval_Efield_union; [apply (proj1 (IHa Hnr)); eassumption | eassumption | eassumption | eassumption] | eassumption]] end.
  - simpl in H, Hnr |- *; inv H;
      [eapply Clight.eval_Efield_struct; [apply (proj1 (IHa Hnr)); eassumption | eassumption | eassumption | eassumption]
      |eapply Clight.eval_Efield_union; [apply (proj1 (IHa Hnr)); eassumption | eassumption | eassumption | eassumption]].
Qed.

Lemma postinc_lval_cil_step : forall fe ge e le m t e0 lv op c ty tr le' m' out,
  cil_expr_reads_temp_id (pos_of_z t) e0 = false ->
  ClightBigstep.exec_stmt fe ge e le m
    (cil_to_clight_stmt (CSSeq (CSSetTemp t e0) (CSAssign lv (CEBinop op e0 c ty)))) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m
    (cil_to_clight_stmt (CSSeq (CSSetTemp t e0) (CSAssign lv (CEBinop op (CETemp t (cil_typeof e0)) c ty)))) tr le' m' out.
Proof.
  intros fe ge e le m t e0 lv op c ty tr le' m' out Hnr Hx.
  simpl in Hx |- *; inv Hx;
    [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
  lazymatch goal with
  | Hs : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sset _ _) ?ts ?le1 ?m1 ClightBigstep.Out_normal,
    Ha : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Sassign _ _) ?ta le' m' out |- _ =>
    inv Hs; inv Ha end.
  lazymatch goal with
  | He0 : Clight.eval_expr _ _ le ?m0 (cil_to_clight_expr e0) ?v1,
    Hlv : Clight.eval_lvalue _ _ _ ?m0 _ ?loc ?ofs ?bf,
    Hbin : Clight.eval_expr _ _ _ ?m0 (Clight.Ebinop _ (cil_to_clight_expr e0) _ _) ?vr,
    Hca : Cop.sem_cast ?vr _ _ ?m0 = Some ?vc,
    Has : Clight.assign_loc _ _ ?m0 ?loc ?ofs ?bf ?vc m' |- _ =>
    inv Hbin; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with
    | He1 : Clight.eval_expr _ _ (Maps.PTree.set _ _ le) ?m0 (cil_to_clight_expr e0) ?v2,
      Hec : Clight.eval_expr _ _ (Maps.PTree.set _ _ le) ?m0 (cil_to_clight_expr c) ?v3,
      Hsem : Cop.sem_binary_operation _ _ ?v2 _ ?v3 _ ?m0 = Some vr |- _ =>
      pose proof (proj1 (cil_expr_te_agree_set ge e le m0 (pos_of_z t) v1 e0 Hnr) v2 He1) as He1_le;
      pose proof (eval_expr_deterministic ge e le m0 (cil_to_clight_expr e0) v1 v2 He0 He1_le) as <-;
      eapply ClightBigstep.exec_Sseq_1;
        [ eapply ClightBigstep.exec_Sset; exact He0
        | eapply ClightBigstep.exec_Sassign;
          [ exact Hlv
          | eapply Clight.eval_Ebinop;
            [ apply Clight.eval_Etempvar; apply Maps.PTree.gss
            | exact Hec
            | rewrite cil_to_clight_expr_typeof in Hsem; exact Hsem ]
          | exact Hca | exact Has ] ] end end.
Qed.

Lemma rewrite_postinc_lval_cil_sound : forall fe ge e s1 s2 le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSSeq s1 s2)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (rewrite_postinc_lval_cil s1 s2)) tr le' m' out.
Proof.
  intros fe ge e s1 s2 le m tr le' m' out Hx; unfold rewrite_postinc_lval_cil.
  destruct s1 as [| |t e0| | | | | | | | | | | | | |]; try exact Hx.
  destruct s2 as [|lv rhs| | | | |s2a rest| | | | | | | | | |]; try exact Hx.
  - destruct rhs as [| | | | | | | | |op e1 c ty| | | | | | |]; try exact Hx.
    destruct (Z.gtb t 0 && is_nonvar_cil_expr e0 && cil_expr_eqb e0 (cil_lval_to_expr lv) &&
              cil_expr_eqb e0 e1 && negb (cil_expr_reads_temp_id (pos_of_z t) e0)) eqn:Eg; [|exact Hx].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[_ _] _] Heq] Hnr].
    apply cil_expr_eqb_eq in Heq; subst e1; apply negb_true_iff in Hnr.
    exact (postinc_lval_cil_step fe ge e le m t e0 lv op c ty tr le' m' out Hnr Hx).
  - destruct s2a as [|lv rhs| | | | | | | | | | | | | | |]; try exact Hx.
    destruct rhs as [| | | | | | | | |op e1 c ty| | | | | | |]; try exact Hx.
    destruct (Z.gtb t 0 && is_nonvar_cil_expr e0 && cil_expr_eqb e0 (cil_lval_to_expr lv) &&
              cil_expr_eqb e0 e1 && negb (cil_expr_reads_temp_id (pos_of_z t) e0)) eqn:Eg; [|exact Hx].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[_ _] _] Heq] Hnr].
    apply cil_expr_eqb_eq in Heq; subst e1; apply negb_true_iff in Hnr.
    simpl in Hx |- *; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with
    | Hs : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sset _ _) ?ts ?le1 ?m1 ClightBigstep.Out_normal,
      Hsq : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Ssequence _ _) _ le' m' out |- _ =>
      assert (Hts : ts = E0) by (inv Hs; reflexivity); subst ts;
      inv Hsq;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end];
      lazymatch goal with
      | Ha : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Sassign _ _) ?ta ?le2 ?m2 ClightBigstep.Out_normal,
        Hr : ClightBigstep.exec_stmt _ _ _ ?le2 ?m2 (cil_to_clight_stmt rest) ?trr le' m' out |- _ =>
        assert (Hta : ta = E0) by (inv Ha; reflexivity); subst ta;
        assert (Hpair : ClightBigstep.exec_stmt fe ge e le m
          (cil_to_clight_stmt (CSSeq (CSSetTemp t e0) (CSAssign lv (CEBinop op e0 c ty))))
          (E0 ** E0) le2 m2 ClightBigstep.Out_normal)
          by (cbn [cil_to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1; [exact Hs | exact Ha]);
        pose proof (postinc_lval_cil_step fe ge e le m t e0 lv op c ty (E0 ** E0) le2 m2 ClightBigstep.Out_normal Hnr Hpair) as Hstep;
        simpl in Hstep; inv Hstep;
        [ lazymatch goal with Hs' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) ?ts' _ _ _,
                              Ha' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) ?ta' _ _ _ |- _ =>
            assert (Hts' : ts' = E0) by (inv Hs'; reflexivity); subst ts';
            assert (Hta' : ta' = E0) by (inv Ha'; reflexivity); subst ta';
            rewrite !E0_left; rewrite <- (E0_left trr);
            eapply ClightBigstep.exec_Sseq_1; [exact Hs' | rewrite <- (E0_left trr); eapply ClightBigstep.exec_Sseq_1; [exact Ha' | exact Hr]] end
        | lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end ] end end.
Qed.

Lemma norm_tierc6_postinc_lval_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc6_postinc_lval_cil s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc6_postinc_lval_cil] in *; try exact Hx.
  - apply rewrite_postinc_lval_cil_sound; simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx; inv Hx; econstructor; [eassumption | eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

