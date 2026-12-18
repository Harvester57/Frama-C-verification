(** * CilClightTierBNorm: Machine-checked CompCert 3.18 Tier B expression,
      short-circuit, void*-call, pre-increment, and void-return normalizers.

    Directly imports upstream coq-compcert.3.18 (Integers, Values, Memory,
    Globalenvs, Ctypes, Cop, Clight, ClightBigstep) with zero manual mirrors,
    zero Admitted, and zero custom axioms. Pure and extractable to OCaml 5.5. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Floats Maps Coqlib.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit
  CilClightPostInc CilClightNormalize MultiTuIdExtern CilClightExprNorm CilClightStmtNorm.

Import ListNotations.
Open Scope Z_scope.
Ltac inv H := inversion H; clear H; subst.
Ltac inv_eval H := inv H; try match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end.

(* ========================================================================= *)
(* 1. Pass T1: Pointer-arithmetic narrow-int cast, bare 0 NULL, fn decay     *)
(* ========================================================================= *)

Definition is_narrow_int_nonvol (t : btype) : bool :=
  match t with
  | BTint BI8 _ false | BTint BI16 _ false | BTint BIBool _ false => true
  | _ => false
  end.

Definition is_ptr_or_arr_btype (t : btype) : bool :=
  match t with
  | BTpointer _ _ | BTarray _ _ _ => true
  | _ => false
  end.

Definition is_i32s_nv (t : btype) : bool :=
  match t with
  | BTint BI32 BSigned false => true
  | _ => false
  end.

Definition ret_ty_of_fn_btype (t : btype) : option btype :=
  match t with
  | BTfunction _ r | BTpointer (BTfunction _ r) _ => Some r
  | _ => None
  end.

Definition is_voidptr_compat (t_fn t_dst : btype) : bool :=
  match t_fn, t_dst with
  | BTpointer BTvoid false, BTpointer pt false => negb (btype_volatile pt)
  | BTpointer pt false, BTpointer BTvoid false => negb (btype_volatile pt)
  | _, _ => false
  end.

Definition is_null_zero_or_ptr_cil (e : cil_expr) : bool :=
  is_null_zero_cil e ||
  match e with
  | CECast z (BTpointer pt false) => negb (btype_volatile pt) && is_null_zero_cil z
  | _ => false
  end.

Definition is_null_zero_or_ptr_clight (e : clight_expr) : bool :=
  is_null_zero_clight e ||
  match e with
  | KECast z (BTpointer pt false) => negb (btype_volatile pt) && is_null_zero_clight z
  | _ => false
  end.

Definition retarget_bare_null_cil (dst_ty : btype) (e : cil_expr) : cil_expr :=
  match dst_ty with
  | BTpointer pt false =>
      if negb (btype_volatile pt) && is_null_zero_or_ptr_cil e then
        CECast (CEConstInt 0 (BTint BI32 BSigned false)) (BTpointer pt false)
      else e
  | _ => e
  end.

Definition retarget_bare_null_clight (dst_ty : btype) (e : clight_expr) : clight_expr :=
  match dst_ty with
  | BTpointer pt false =>
      if negb (btype_volatile pt) && is_null_zero_or_ptr_clight e then
        KECast (KEConstInt 0 (BTint BI32 BSigned false)) (BTpointer pt false)
      else e
  | _ => e
  end.

Definition strip_fn_addrof_cil (e : cil_expr) : cil_expr :=
  match e with
  | CEAddrof (CEVar f (BTfunction pts ret)) (BTpointer (BTfunction pts' ret') false) =>
      if btype_eqb (BTfunction pts ret) (BTfunction pts' ret') then
        CEVar f (BTfunction pts ret)
      else e
  | _ => e
  end.

Definition strip_fn_addrof_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEAddrof (KEVar f (BTfunction pts ret)) (BTpointer (BTfunction pts' ret') false) =>
      if btype_eqb (BTfunction pts ret) (BTfunction pts' ret') then
        KEVar f (BTfunction pts ret)
      else e
  | _ => e
  end.

Definition strip_fn_deref_cil (e : cil_expr) : cil_expr :=
  let e1 := strip_fn_addrof_cil e in
  match e1 with
  | CEDeref inner (BTfunction pts ret) =>
      if btype_eqb (cil_typeof inner) (BTpointer (BTfunction pts ret) false) then inner else e1
  | _ => e1
  end.

Definition strip_fn_deref_clight (e : clight_expr) : clight_expr :=
  let e1 := strip_fn_addrof_clight e in
  match e1 with
  | KEDeref inner (BTfunction pts ret) =>
      if btype_eqb (clight_typeof inner) (BTpointer (BTfunction pts ret) false) then inner else e1
  | _ => e1
  end.

Definition strip_ptr_arith_idx_cil (e : cil_expr) : cil_expr :=
  match e with
  | CECast inner tc =>
      if is_i32s_nv tc && is_narrow_int_nonvol (cil_typeof inner) then inner else e
  | _ => e
  end.

Definition strip_ptr_arith_idx_clight (e : clight_expr) : clight_expr :=
  match e with
  | KECast inner tc =>
      if is_i32s_nv tc && is_narrow_int_nonvol (clight_typeof inner) then inner else e
  | _ => e
  end.

Definition norm_binop_tierb_cil (op : bbinop) (a b : cil_expr) (ty : btype) : cil_expr :=
  match op with
  | BAdd =>
      let b1 := if is_ptr_or_arr_btype (cil_typeof a) then strip_ptr_arith_idx_cil b else b in
      let a1 := if is_ptr_or_arr_btype (cil_typeof b1) then strip_ptr_arith_idx_cil a else a in
      CEBinop BAdd a1 b1 ty
  | BSub =>
      let b1 := if is_ptr_or_arr_btype (cil_typeof a) then strip_ptr_arith_idx_cil b else b in
      CEBinop BSub a b1 ty
  | BEq | BNe =>
      let a1 := strip_fn_addrof_cil a in
      let b1 := strip_fn_addrof_cil b in
      let a2 := match ptr_target_of_btype (cil_typeof b1) with Some pt => retarget_bare_null_cil pt a1 | None => a1 end in
      let b2 := match ptr_target_of_btype (cil_typeof a2) with Some pt => retarget_bare_null_cil pt b1 | None => b1 end in
      CEBinop op a2 b2 ty
  | _ => CEBinop op a b ty
  end.

Definition norm_binop_tierb_clight (op : bbinop) (a b : clight_expr) (ty : btype) : clight_expr :=
  match op with
  | BAdd =>
      let b1 := if is_ptr_or_arr_btype (clight_typeof a) then strip_ptr_arith_idx_clight b else b in
      let a1 := if is_ptr_or_arr_btype (clight_typeof b1) then strip_ptr_arith_idx_clight a else a in
      KEBinop BAdd a1 b1 ty
  | BSub =>
      let b1 := if is_ptr_or_arr_btype (clight_typeof a) then strip_ptr_arith_idx_clight b else b in
      KEBinop BSub a b1 ty
  | BEq | BNe =>
      let a1 := strip_fn_addrof_clight a in
      let b1 := strip_fn_addrof_clight b in
      let a2 := match ptr_target_of_btype (clight_typeof b1) with Some pt => retarget_bare_null_clight pt a1 | None => a1 end in
      let b2 := match ptr_target_of_btype (clight_typeof a2) with Some pt => retarget_bare_null_clight pt b1 | None => b1 end in
      KEBinop op a2 b2 ty
  | _ => KEBinop op a b ty
  end.

Fixpoint norm_expr_tierb_cil (e : cil_expr) : cil_expr :=
  match e with
  | CEDeref a ty => CEDeref (norm_expr_tierb_cil a) ty
  | CEAddrof a ty => CEAddrof (norm_expr_tierb_cil a) ty
  | CEUnop op a ty => CEUnop op (norm_expr_tierb_cil a) ty
  | CEBinop op a b ty => norm_binop_tierb_cil op (norm_expr_tierb_cil a) (norm_expr_tierb_cil b) ty
  | CECast a ty =>
      let a' := norm_expr_tierb_cil a in
      match ty with
      | BTpointer pt false =>
          if negb (btype_volatile pt) && is_null_zero_or_ptr_cil a' then
            CECast (CEConstInt 0 (BTint BI32 BSigned false)) (BTpointer pt false)
          else CECast a' ty
      | _ => CECast a' ty
      end
  | CEField a fid ty => CEField (norm_expr_tierb_cil a) fid ty
  | CECond c a b ty => CECond (norm_expr_tierb_cil c) (norm_expr_tierb_cil a) (norm_expr_tierb_cil b) ty
  | CEBitfield a fid ty => CEBitfield (norm_expr_tierb_cil a) fid ty
  | other => other
  end.

Fixpoint norm_lval_tierb_cil (lv : cil_lval) : cil_lval :=
  match lv with
  | CLVar id ty => CLVar id ty
  | CLDeref a ty => CLDeref (norm_expr_tierb_cil a) ty
  | CLField base fid ty => CLField (norm_lval_tierb_cil base) fid ty
  | CLBitfield base fid ty => CLBitfield (norm_lval_tierb_cil base) fid ty
  end.

Fixpoint norm_call_args_tierb_cil (pts : list btype) (args : list cil_expr) : list cil_expr :=
  match pts, args with
  | pty :: pt_tl, arg :: arg_tl =>
      retarget_bare_null_cil pty (strip_fn_addrof_cil (norm_expr_tierb_cil arg)) ::
      norm_call_args_tierb_cil pt_tl arg_tl
  | _, _ => map norm_expr_tierb_cil args
  end.

Fixpoint norm_stmt_tierb_expr_cil (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv rhs =>
      let lv' := norm_lval_tierb_cil lv in
      CSAssign lv' (retarget_bare_null_cil (cil_lval_typeof lv') (strip_fn_addrof_cil (norm_expr_tierb_cil rhs)))
  | CSSetTemp tid rhs => CSSetTemp tid (norm_expr_tierb_cil rhs)
  | CSCall ret fn args =>
      let fn' := strip_fn_deref_cil (norm_expr_tierb_cil fn) in
      CSCall ret fn'
        (match param_tys_of_fn_btype (cil_typeof fn') with
         | Some pts =>
             if Nat.eqb (length pts) (length args) then norm_call_args_tierb_cil pts args
             else map norm_expr_tierb_cil args
         | None => map norm_expr_tierb_cil args
         end)
  | CSVolatileLoad r addr ty => CSVolatileLoad r (norm_expr_tierb_cil addr) ty
  | CSVolatileStore addr rhs ty => CSVolatileStore (norm_expr_tierb_cil addr) (norm_expr_tierb_cil rhs) ty
  | CSSeq s1 s2 => CSSeq (norm_stmt_tierb_expr_cil ret_ty s1) (norm_stmt_tierb_expr_cil ret_ty s2)
  | CSIf c t f => CSIf (norm_expr_tierb_cil c) (norm_stmt_tierb_expr_cil ret_ty t) (norm_stmt_tierb_expr_cil ret_ty f)
  | CSLoop b i => CSLoop (norm_stmt_tierb_expr_cil ret_ty b) (norm_stmt_tierb_expr_cil ret_ty i)
  | CSSwitch c cs =>
      CSSwitch (norm_expr_tierb_cil c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_stmt_tierb_expr_cil ret_ty b) :: go tl end) cs)
  | CSReturn (Some e) =>
      CSReturn (Some (retarget_bare_null_cil ret_ty (strip_fn_addrof_cil (norm_expr_tierb_cil e))))
  | CSLabel l b => CSLabel l (norm_stmt_tierb_expr_cil ret_ty b)
  | other => other
  end.

Fixpoint norm_expr_tierb_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEDeref a ty => KEDeref (norm_expr_tierb_clight a) ty
  | KEAddrof a ty => KEAddrof (norm_expr_tierb_clight a) ty
  | KEUnop op a ty => KEUnop op (norm_expr_tierb_clight a) ty
  | KEBinop op a b ty => norm_binop_tierb_clight op (norm_expr_tierb_clight a) (norm_expr_tierb_clight b) ty
  | KECast a ty =>
      let a' := norm_expr_tierb_clight a in
      match ty with
      | BTpointer pt false =>
          if negb (btype_volatile pt) && is_null_zero_or_ptr_clight a' then
            KECast (KEConstInt 0 (BTint BI32 BSigned false)) (BTpointer pt false)
          else KECast a' ty
      | _ => KECast a' ty
      end
  | KEField a fid ty => KEField (norm_expr_tierb_clight a) fid ty
  | other => other
  end.

Fixpoint norm_call_args_tierb_clight (pts : list btype) (args : list clight_expr) : list clight_expr :=
  match pts, args with
  | pty :: pt_tl, arg :: arg_tl =>
      retarget_bare_null_clight pty (strip_fn_addrof_clight (norm_expr_tierb_clight arg)) ::
      norm_call_args_tierb_clight pt_tl arg_tl
  | _, _ => map norm_expr_tierb_clight args
  end.

Fixpoint norm_stmt_tierb_expr_clight (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lhs rhs =>
      let lhs' := norm_expr_tierb_clight lhs in
      KSAssign lhs' (retarget_bare_null_clight (clight_typeof lhs') (strip_fn_addrof_clight (norm_expr_tierb_clight rhs)))
  | KSSet tid rhs => KSSet tid (norm_expr_tierb_clight rhs)
  | KSCall ret fn args =>
      let fn' := strip_fn_deref_clight (norm_expr_tierb_clight fn) in
      KSCall ret fn'
        (match param_tys_of_fn_btype (clight_typeof fn') with
         | Some pts =>
             if Nat.eqb (length pts) (length args) then norm_call_args_tierb_clight pts args
             else map norm_expr_tierb_clight args
         | None => map norm_expr_tierb_clight args
         end)
  | KSVolatileLoad r addr ty => KSVolatileLoad r (norm_expr_tierb_clight addr) ty
  | KSVolatileStore addr rhs ty => KSVolatileStore (norm_expr_tierb_clight addr) (norm_expr_tierb_clight rhs) ty
  | KSSeq s1 s2 => KSSeq (norm_stmt_tierb_expr_clight ret_ty s1) (norm_stmt_tierb_expr_clight ret_ty s2)
  | KSIf c t f => KSIf (norm_expr_tierb_clight c) (norm_stmt_tierb_expr_clight ret_ty t) (norm_stmt_tierb_expr_clight ret_ty f)
  | KSLoop b i => KSLoop (norm_stmt_tierb_expr_clight ret_ty b) (norm_stmt_tierb_expr_clight ret_ty i)
  | KSSwitch c cs =>
      KSSwitch (norm_expr_tierb_clight c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_stmt_tierb_expr_clight ret_ty b) :: go tl end) cs)
  | KSReturn (Some e) =>
      KSReturn (Some (retarget_bare_null_clight ret_ty (strip_fn_addrof_clight (norm_expr_tierb_clight e))))
  | KSLabel l b => KSLabel l (norm_stmt_tierb_expr_clight ret_ty b)
  | other => other
  end.

(* ========================================================================= *)
(* 2. Pass T2: void* call-return implicit temp retyping on CIL               *)
(* ========================================================================= *)

Definition retype_call_use_cil (ret_ty : btype) (tid : Z) (fn_ret : btype) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv (CETemp t2 ty2) =>
      if Z.eqb t2 tid && btype_eqb (cil_lval_typeof lv) ty2 && is_voidptr_compat fn_ret ty2 then
        CSAssign lv (CETemp t2 fn_ret)
      else s
  | CSReturn (Some (CETemp t2 ty2)) =>
      if Z.eqb t2 tid && btype_eqb ret_ty ty2 && is_voidptr_compat fn_ret ty2 then
        CSReturn (Some (CETemp t2 fn_ret))
      else s
  | _ => s
  end.

Fixpoint norm_voidptr_call_cil (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq (CSCall (Some tid) fn args) rest =>
      let rest' := norm_voidptr_call_cil ret_ty rest in
      match ret_ty_of_fn_btype (cil_typeof fn) with
      | Some fn_ret =>
          CSSeq (CSCall (Some tid) fn args)
            (match rest' with
             | CSSeq h tl => CSSeq (retype_call_use_cil ret_ty tid fn_ret h) tl
             | _ => retype_call_use_cil ret_ty tid fn_ret rest'
             end)
      | None => CSSeq (CSCall (Some tid) fn args) rest'
      end
  | CSSeq a b => CSSeq (norm_voidptr_call_cil ret_ty a) (norm_voidptr_call_cil ret_ty b)
  | CSIf c t f => CSIf c (norm_voidptr_call_cil ret_ty t) (norm_voidptr_call_cil ret_ty f)
  | CSLoop b i => CSLoop (norm_voidptr_call_cil ret_ty b) (norm_voidptr_call_cil ret_ty i)
  | CSSwitch c cs =>
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_voidptr_call_cil ret_ty b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_voidptr_call_cil ret_ty b)
  | other => other
  end.


(* ========================================================================= *)
(* 6. Soundness proofs for Pass T1 (ptr-arith narrow cast, bare 0, fn decay) *)
(* ========================================================================= *)

Lemma ptr_arith_narrow_cast_sem_add : forall cenv tp ti v1 v2 m,
  is_ptr_or_arr_btype tp = true ->
  is_narrow_int_nonvol ti = true ->
  Cop.sem_add cenv v1 (to_ctype tp) v2 (to_ctype ti) m =
  match Cop.sem_cast v2 (to_ctype ti) (Tint I32 Signed noattr) m with
  | Some v2' => Cop.sem_add cenv v1 (to_ctype tp) v2' (Tint I32 Signed noattr) m
  | None => None
  end.
Proof.
  intros cenv tp ti v1 v2 m Htp Hti.
  destruct tp as [| | | |pt pv|el ln av| | |]; simpl in Htp; try discriminate;
  destruct ti as [|sz sg []| | | | | | |]; try destruct sz; simpl in Hti; try discriminate;
  unfold Cop.sem_add, Cop.classify_add, Cop.sem_cast, Cop.classify_cast;
  simpl; change Archi.ptr64 with true; simpl;
  destruct v2; simpl; try reflexivity; destruct v1; reflexivity.
Qed.

Lemma ptr_arith_narrow_cast_sem_add_l : forall cenv tp ti v1 v2 m,
  is_ptr_or_arr_btype tp = true ->
  is_narrow_int_nonvol ti = true ->
  Cop.sem_add cenv v1 (to_ctype ti) v2 (to_ctype tp) m =
  match Cop.sem_cast v1 (to_ctype ti) (Tint I32 Signed noattr) m with
  | Some v1' => Cop.sem_add cenv v1' (Tint I32 Signed noattr) v2 (to_ctype tp) m
  | None => None
  end.
Proof.
  intros cenv tp ti v1 v2 m Htp Hti.
  destruct tp as [| | | |pt pv|el ln av| | |]; simpl in Htp; try discriminate;
  destruct ti as [|sz sg []| | | | | | |]; try destruct sz; simpl in Hti; try discriminate;
  unfold Cop.sem_add, Cop.classify_add, Cop.sem_cast, Cop.classify_cast;
  simpl; change Archi.ptr64 with true; simpl;
  destruct v1; simpl; try reflexivity; destruct v2; reflexivity.
Qed.

Lemma ptr_arith_narrow_cast_sem_sub : forall cenv tp ti v1 v2 m,
  is_ptr_or_arr_btype tp = true ->
  is_narrow_int_nonvol ti = true ->
  Cop.sem_sub cenv v1 (to_ctype tp) v2 (to_ctype ti) m =
  match Cop.sem_cast v2 (to_ctype ti) (Tint I32 Signed noattr) m with
  | Some v2' => Cop.sem_sub cenv v1 (to_ctype tp) v2' (Tint I32 Signed noattr) m
  | None => None
  end.
Proof.
  intros cenv tp ti v1 v2 m Htp Hti.
  destruct tp as [| | | |pt pv|el ln av| | |]; simpl in Htp; try discriminate;
  destruct ti as [|sz sg []| | | | | | |]; try destruct sz; simpl in Hti; try discriminate;
  unfold Cop.sem_sub, Cop.classify_sub, Cop.sem_cast, Cop.classify_cast;
  simpl; change Archi.ptr64 with true; simpl;
  destruct v2; simpl; try reflexivity; destruct v1; reflexivity.
Qed.

Lemma eval_null_zero_or_ptr_eval : forall ge eenv le m e,
  ((exists sz sg, e = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
   (exists sg, e = Clight.Econst_long Int64.zero (Tlong sg noattr)) \/
   (exists z pt, e = Clight.Ecast z (Tpointer pt noattr) /\
      ((exists sz sg, z = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
       (exists sg, z = Clight.Econst_long Int64.zero (Tlong sg noattr))))) ->
  forall pt2 v,
    (exists v1, Clight.eval_expr ge eenv le m e v1 /\
                Cop.sem_cast v1 (Clight.typeof e) (Tpointer pt2 noattr) m = Some v) <->
    (exists v1, Clight.eval_expr ge eenv le m
                  (Clight.Ecast (Clight.Econst_int Int.zero (Tint I32 Signed noattr)) (Tpointer pt2 noattr)) v1 /\
                Cop.sem_cast v1 (Tpointer pt2 noattr) (Tpointer pt2 noattr) m = Some v).
Proof.
  intros ge eenv le m e Hshape pt2 v.
  assert (Hrhs :
    (exists v1, Clight.eval_expr ge eenv le m
       (Clight.Ecast (Clight.Econst_int Int.zero (Tint I32 Signed noattr)) (Tpointer pt2 noattr)) v1 /\
       Cop.sem_cast v1 (Tpointer pt2 noattr) (Tpointer pt2 noattr) m = Some v) <->
    v = Vlong Int64.zero).
  { split.
    - intros [v1 [Hev Hc]]; inv_eval Hev.
      match goal with H0 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _, H1 : Cop.sem_cast _ _ _ _ = Some v1 |- _ =>
        inv_eval H0; unfold Cop.sem_cast in H1, Hc; simpl in H1, Hc; change Archi.ptr64 with true in *;
        simpl in H1, Hc; inv H1; inv Hc; reflexivity end.
    - intros ->; exists (Vlong Int64.zero); split;
      [ eapply Clight.eval_Ecast; [apply Clight.eval_Econst_int | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity]
      | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity ]. }
  rewrite Hrhs.
  destruct Hshape as [[sz [sg ->]] | [[sg ->] | [z [pt [-> [[sz [sg ->]] | [sg ->]]]]]]];
    try destruct sg; split;
    try (intros [v1 [Hev Hc]];
      repeat match goal with
      | H' : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) _ |- _ => inv_eval H'
      | H' : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _ |- _ => inv_eval H'
      | H' : Clight.eval_expr _ _ _ _ (Clight.Econst_long _ _) _ |- _ => inv_eval H'
      | H' : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
          unfold Cop.sem_cast in H'; simpl in H'; change Archi.ptr64 with true in H'; simpl in H'; inv H'
      end; reflexivity);
    intros ->.
  - exists (Vint Int.zero); split; [apply Clight.eval_Econst_int | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity].
  - exists (Vint Int.zero); split; [apply Clight.eval_Econst_int | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity].
  - exists (Vlong Int64.zero); split; [apply Clight.eval_Econst_long | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity].
  - exists (Vlong Int64.zero); split; [apply Clight.eval_Econst_long | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity].
  - exists (Vlong Int64.zero); split;
    [ eapply Clight.eval_Ecast; [apply Clight.eval_Econst_int | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity]
    | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity ].
  - exists (Vlong Int64.zero); split;
    [ eapply Clight.eval_Ecast; [apply Clight.eval_Econst_int | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity]
    | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity ].
  - exists (Vlong Int64.zero); split;
    [ eapply Clight.eval_Ecast; [apply Clight.eval_Econst_long | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity]
    | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity ].
  - exists (Vlong Int64.zero); split;
    [ eapply Clight.eval_Ecast; [apply Clight.eval_Econst_long | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity]
    | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity ].
Qed.

Lemma is_null_zero_or_ptr_clight_shape : forall e,
  is_null_zero_or_ptr_clight e = true ->
  (exists sz sg, to_clight_expr e = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
  (exists sg, to_clight_expr e = Clight.Econst_long Int64.zero (Tlong sg noattr)) \/
  (exists z pt, to_clight_expr e = Clight.Ecast z (Tpointer pt noattr) /\
     ((exists sz sg, z = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
      (exists sg, z = Clight.Econst_long Int64.zero (Tlong sg noattr)))).
Proof.
  intros e H; unfold is_null_zero_or_ptr_clight in H; apply orb_true_iff in H as [Hz | Hc].
  - destruct e; simpl in Hz; try discriminate;
      [ destruct ty as [|sz sg []| | | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; left; exists (to_intsize sz), (to_signedness sg); reflexivity
      | destruct ty as [| |sg []| | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; right; left; exists (to_signedness sg); reflexivity ].
  - destruct e; try discriminate; destruct ty as [| | | |pt []| | | |]; try discriminate.
    apply andb_true_iff in Hc as [_ Hz]; right; right; exists (to_clight_expr e), (to_ctype pt); split; [reflexivity|].
    destruct e; simpl in Hz; try discriminate;
      [ destruct ty as [|sz sg []| | | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; left; exists (to_intsize sz), (to_signedness sg); reflexivity
      | destruct ty as [| |sg []| | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; right; exists (to_signedness sg); reflexivity ].
Qed.

Lemma is_null_zero_or_ptr_cil_shape : forall e,
  is_null_zero_or_ptr_cil e = true ->
  (exists sz sg, cil_to_clight_expr e = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
  (exists sg, cil_to_clight_expr e = Clight.Econst_long Int64.zero (Tlong sg noattr)) \/
  (exists z pt, cil_to_clight_expr e = Clight.Ecast z (Tpointer pt noattr) /\
     ((exists sz sg, z = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
      (exists sg, z = Clight.Econst_long Int64.zero (Tlong sg noattr)))).
Proof.
  intros e H; unfold is_null_zero_or_ptr_cil in H; apply orb_true_iff in H as [Hz | Hc].
  - destruct e; simpl in Hz; try discriminate;
      [ destruct ty as [|sz sg []| | | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; left; exists (to_intsize sz), (to_signedness sg); reflexivity
      | destruct ty as [| |sg []| | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; right; left; exists (to_signedness sg); reflexivity ].
  - destruct e; try discriminate; destruct ty as [| | | |pt []| | | |]; try discriminate.
    apply andb_true_iff in Hc as [_ Hz]; right; right; exists (cil_to_clight_expr e), (to_ctype pt); split; [reflexivity|].
    destruct e; simpl in Hz; try discriminate;
      [ destruct ty as [|sz sg []| | | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; left; exists (to_intsize sz), (to_signedness sg); reflexivity
      | destruct ty as [| |sg []| | | | | |]; try discriminate; apply Z.eqb_eq in Hz; subst v; right; exists (to_signedness sg); reflexivity ].
Qed.

Lemma eval_fn_addrof_equiv : forall ge eenv le m f pts ret v,
  Clight.eval_expr ge eenv le m
    (Clight.Eaddrof (Clight.Evar f (to_ctype (BTfunction pts ret)))
       (Tpointer (to_ctype (BTfunction pts ret)) noattr)) v <->
  Clight.eval_expr ge eenv le m (Clight.Evar f (to_ctype (BTfunction pts ret))) v.
Proof.
  intros ge eenv le m f pts ret v; split; intro H.
  - inv H.
    + eapply Clight.eval_Elvalue; [eassumption | simpl; apply Clight.deref_loc_reference; reflexivity].
    + lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv Hl end.
  - inv H; lazymatch goal with
    | Hl : Clight.eval_lvalue _ _ _ _ (Clight.Evar _ _) _ _ _,
      Hd : Clight.deref_loc _ _ _ _ _ _ |- _ =>
        simpl in Hd; inv Hd; [try discriminate | apply Clight.eval_Eaddrof; exact Hl | try discriminate | inv Hl]
    end.
Qed.

Lemma sem_cast_fn_decay_eq : forall v pts ret dst m,
  Cop.sem_cast v (Tpointer (to_ctype (BTfunction pts ret)) noattr) dst m =
  Cop.sem_cast v (to_ctype (BTfunction pts ret)) dst m.
Proof.
  intros v pts ret dst m; destruct dst; reflexivity.
Qed.

Lemma sem_cmp_fn_decay_l : forall c v1 pts ret v2 t2 m,
  Cop.sem_cmp c v1 (Tpointer (to_ctype (BTfunction pts ret)) noattr) v2 t2 m =
  Cop.sem_cmp c v1 (to_ctype (BTfunction pts ret)) v2 t2 m.
Proof. intros; unfold Cop.sem_cmp, Cop.classify_cmp; destruct t2; reflexivity. Qed.

Lemma sem_cmp_fn_decay_r : forall c v1 t1 v2 pts ret m,
  Cop.sem_cmp c v1 t1 v2 (Tpointer (to_ctype (BTfunction pts ret)) noattr) m =
  Cop.sem_cmp c v1 t1 v2 (to_ctype (BTfunction pts ret)) m.
Proof. intros; unfold Cop.sem_cmp, Cop.classify_cmp; destruct t1; reflexivity. Qed.

Lemma eval_fn_deref_call_equiv : forall (ge : Clight.genv) eenv le m fn pts ret vf fd,
  Clight.typeof fn = Tpointer (to_ctype (BTfunction pts ret)) noattr ->
  Genv.find_funct ge vf = Some fd ->
  Clight.eval_expr ge eenv le m (Clight.Ederef fn (to_ctype (BTfunction pts ret))) vf <->
  Clight.eval_expr ge eenv le m fn vf.
Proof.
  intros ge eenv le m fn pts ret vf fd Hty Hff; split; intro H.
  - inv H; lazymatch goal with
    | Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _,
      Hd : Clight.deref_loc _ _ _ _ _ _ |- _ =>
        inv Hl; simpl in Hd; inv Hd; [discriminate | assumption | discriminate]
    end.
  - destruct vf; simpl in Hff; try discriminate.
    eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; exact H | simpl; apply Clight.deref_loc_reference; reflexivity].
Qed.

Lemma eval_cmp_null_zero_eq : forall ge eenv le m op a b a_n pt_a v,
  (op = BEq \/ op = BNe) ->
  Clight.typeof a = to_ctype pt_a ->
  ptr_target_of_btype pt_a <> None ->
  ((exists sz sg, b = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
   (exists sg, b = Clight.Econst_long Int64.zero (Tlong sg noattr)) \/
   (exists z pt, b = Clight.Ecast z (Tpointer pt noattr) /\
      ((exists sz sg, z = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
       (exists sg, z = Clight.Econst_long Int64.zero (Tlong sg noattr))))) ->
  forall pt2 ty,
    a_n = Clight.Ecast (Clight.Econst_int Int.zero (Tint I32 Signed noattr)) (Tpointer pt2 noattr) ->
    (Clight.eval_expr ge eenv le m (Clight.Ebinop (to_clight_binop op) a b ty) v <->
     Clight.eval_expr ge eenv le m (Clight.Ebinop (to_clight_binop op) a a_n ty) v) /\
    (Clight.eval_expr ge eenv le m (Clight.Ebinop (to_clight_binop op) b a ty) v <->
     Clight.eval_expr ge eenv le m (Clight.Ebinop (to_clight_binop op) a_n a ty) v).
Proof.
  intros ge eenv le m op a b a_n pt_a v Hop Hta Hptr Hb pt2 ty ->.
  assert (Htc : exists pt0, Ctypes.typeconv (to_ctype pt_a) = Tpointer pt0 noattr).
  { destruct pt_a as [| | | |p []|e n []| | |]; simpl in Hptr; try congruence;
    [exists (to_ctype p) | exists (to_ctype e)]; reflexivity. }
  destruct Htc as [pt0 Htc].
  assert (Han : forall v2,
    Clight.eval_expr ge eenv le m
      (Clight.Ecast (Clight.Econst_int Int.zero (Tint I32 Signed noattr)) (Tpointer pt2 noattr)) v2 <->
    v2 = Vlong Int64.zero).
  { intro v2; split; [intro H; inv_eval H; match goal with H0 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _, H1 : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
      inv_eval H0; unfold Cop.sem_cast in H1; simpl in H1; change Archi.ptr64 with true in H1; inv H1; reflexivity end
    | intros ->; eapply Clight.eval_Ecast; [apply Clight.eval_Econst_int | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity]]. }
  assert (Hsem_r : forall v1,
    exists v_b, (forall v2, Clight.eval_expr ge eenv le m b v2 <-> v2 = v_b) /\
      Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op) v1 (to_ctype pt_a) v_b (Clight.typeof b) m =
      Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op) v1 (to_ctype pt_a) (Vlong Int64.zero) (Tpointer pt2 noattr) m /\
      Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op) v_b (Clight.typeof b) v1 (to_ctype pt_a) m =
      Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op) (Vlong Int64.zero) (Tpointer pt2 noattr) v1 (to_ctype pt_a) m).
  { intro v1; destruct Hb as [[sz [sg ->]] | [[sg ->] | [z [pt [-> [[sz [sg ->]] | [sg ->]]]]]]].
    - exists (Vint Int.zero); repeat split;
      [ intro H; inv_eval H; reflexivity | intros ->; apply Clight.eval_Econst_int
      | destruct Hop as [-> | ->]; simpl; unfold Cop.sem_cmp, Cop.classify_cmp; rewrite Htc;
        destruct sz, sg; simpl; change Archi.ptr64 with true; reflexivity
      | destruct Hop as [-> | ->]; simpl; unfold Cop.sem_cmp, Cop.classify_cmp; rewrite Htc;
        destruct sz, sg; simpl; change Archi.ptr64 with true; reflexivity ].
    - exists (Vlong Int64.zero); repeat split;
      [ intro H; inv_eval H; reflexivity | intros ->; apply Clight.eval_Econst_long
      | destruct Hop as [-> | ->]; simpl; unfold Cop.sem_cmp, Cop.classify_cmp; rewrite Htc;
        destruct sg; simpl; change Archi.ptr64 with true; reflexivity
      | destruct Hop as [-> | ->]; simpl; unfold Cop.sem_cmp, Cop.classify_cmp; rewrite Htc;
        destruct sg; simpl; change Archi.ptr64 with true; reflexivity ].
    - exists (Vlong Int64.zero); repeat split;
      [ intro H; inv_eval H; match goal with H0 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _, H1 : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
          inv_eval H0; unfold Cop.sem_cast in H1; destruct sg; simpl in H1; change Archi.ptr64 with true in H1; inv H1; reflexivity end
      | intros ->; eapply Clight.eval_Ecast; [apply Clight.eval_Econst_int | unfold Cop.sem_cast; destruct sg; simpl; change Archi.ptr64 with true; reflexivity]
      | destruct Hop as [-> | ->]; simpl; unfold Cop.sem_cmp, Cop.classify_cmp; rewrite Htc; reflexivity
      | destruct Hop as [-> | ->]; simpl; unfold Cop.sem_cmp, Cop.classify_cmp; rewrite Htc; reflexivity ].
    - exists (Vlong Int64.zero); repeat split;
      [ intro H; inv_eval H; match goal with H0 : Clight.eval_expr _ _ _ _ (Clight.Econst_long _ _) _, H1 : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
          inv_eval H0; unfold Cop.sem_cast in H1; simpl in H1; change Archi.ptr64 with true in H1; inv H1; reflexivity end
      | intros ->; eapply Clight.eval_Ecast; [apply Clight.eval_Econst_long | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity]
      | destruct Hop as [-> | ->]; simpl; unfold Cop.sem_cmp, Cop.classify_cmp; rewrite Htc; reflexivity
      | destruct Hop as [-> | ->]; simpl; unfold Cop.sem_cmp, Cop.classify_cmp; rewrite Htc; reflexivity ]. }
  split; (split; intro H; inv_eval H).
  - match goal with Ha : Clight.eval_expr _ _ _ _ a ?v1, Hb0 : Clight.eval_expr _ _ _ _ b ?v2, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      destruct (Hsem_r v1) as [vb [Hvb [Hsr _]]]; apply Hvb in Hb0; subst v2;
      rewrite Hta, Hsr in Hs; eapply Clight.eval_Ebinop; [exact Ha | apply Han; reflexivity | rewrite Hta; exact Hs] end.
  - match goal with Ha : Clight.eval_expr _ _ _ _ a ?v1, Hb0 : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v2, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      destruct (Hsem_r v1) as [vb [Hvb [Hsr _]]]; apply Han in Hb0; subst v2;
      rewrite Hta in Hs; simpl in Hs; rewrite <- Hsr in Hs; eapply Clight.eval_Ebinop; [exact Ha | apply Hvb; reflexivity | rewrite Hta; exact Hs] end.
  - match goal with Ha : Clight.eval_expr _ _ _ _ a ?v1, Hb0 : Clight.eval_expr _ _ _ _ b ?v2, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      destruct (Hsem_r v1) as [vb [Hvb [_ Hsl]]]; apply Hvb in Hb0; subst v2;
      rewrite Hta, Hsl in Hs; eapply Clight.eval_Ebinop; [apply Han; reflexivity | exact Ha | rewrite Hta; exact Hs] end.
  - match goal with Ha : Clight.eval_expr _ _ _ _ a ?v1, Hb0 : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v2, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      destruct (Hsem_r v1) as [vb [Hvb [_ Hsl]]]; apply Han in Hb0; subst v2;
      rewrite Hta in Hs; simpl in Hs; rewrite <- Hsl in Hs; eapply Clight.eval_Ebinop; [apply Hvb; reflexivity | exact Ha | rewrite Hta; exact Hs] end.
Qed.

Lemma norm_expr_tierb_clight_typeof : forall e,
  clight_typeof (norm_expr_tierb_clight e) = clight_typeof e.
Proof.
  induction e; simpl; try reflexivity;
    unfold norm_binop_tierb_clight;
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.

Lemma norm_expr_tierb_cil_typeof : forall e,
  cil_typeof (norm_expr_tierb_cil e) = cil_typeof e.
Proof.
  induction e; simpl; try reflexivity;
    unfold norm_binop_tierb_cil;
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.

Lemma norm_lval_tierb_cil_to_expr : forall lv,
  cil_lval_to_expr (norm_lval_tierb_cil lv) = norm_expr_tierb_cil (cil_lval_to_expr lv).
Proof.
  induction lv; simpl; try reflexivity; f_equal; exact IHlv.
Qed.

Lemma strip_fn_addrof_clight_eval : forall ge eenv le m e v,
  Clight.eval_expr ge eenv le m (to_clight_expr e) v <->
  Clight.eval_expr ge eenv le m (to_clight_expr (strip_fn_addrof_clight e)) v.
Proof.
  intros ge eenv le m e v; unfold strip_fn_addrof_clight.
  destruct e; try tauto; destruct e; try tauto; destruct ty0; try tauto;
    destruct ty as [| | | |pt []| | | |]; try tauto; destruct pt; try tauto.
  destruct (btype_eqb _ _) eqn:Heq; [|tauto].
  apply btype_eqb_eq in Heq; inv Heq; simpl; apply eval_fn_addrof_equiv.
Qed.

Lemma strip_fn_addrof_cil_eval : forall ge eenv le m e v,
  Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v <->
  Clight.eval_expr ge eenv le m (cil_to_clight_expr (strip_fn_addrof_cil e)) v.
Proof.
  intros ge eenv le m e v; unfold strip_fn_addrof_cil.
  destruct e; try tauto; destruct e; try tauto; destruct ty0; try tauto;
    destruct ty as [| | | |pt []| | | |]; try tauto; destruct pt; try tauto.
  destruct (btype_eqb _ _) eqn:Heq; [|tauto].
  apply btype_eqb_eq in Heq; inv Heq; simpl; apply eval_fn_addrof_equiv.
Qed.

Lemma strip_fn_addrof_clight_typeconv : forall e,
  Ctypes.typeconv (to_ctype (clight_typeof e)) =
  Ctypes.typeconv (to_ctype (clight_typeof (strip_fn_addrof_clight e))).
Proof.
  intro e; unfold strip_fn_addrof_clight.
  destruct e; try reflexivity; destruct e; try reflexivity; destruct ty0; try reflexivity;
    destruct ty as [| | | |pt []| | | |]; try reflexivity; destruct pt; try reflexivity.
  destruct (btype_eqb _ _) eqn:Heq; [|reflexivity].
  apply btype_eqb_eq in Heq; inv Heq; reflexivity.
Qed.

Lemma strip_fn_addrof_cil_typeconv : forall e,
  Ctypes.typeconv (to_ctype (cil_typeof e)) =
  Ctypes.typeconv (to_ctype (cil_typeof (strip_fn_addrof_cil e))).
Proof.
  intro e; unfold strip_fn_addrof_cil.
  destruct e; try reflexivity; destruct e; try reflexivity; destruct ty0; try reflexivity;
    destruct ty as [| | | |pt []| | | |]; try reflexivity; destruct pt; try reflexivity.
  destruct (btype_eqb _ _) eqn:Heq; [|reflexivity].
  apply btype_eqb_eq in Heq; inv Heq; reflexivity.
Qed.

Lemma strip_fn_addrof_clight_cast : forall v e dst m,
  Cop.sem_cast v (to_ctype (clight_typeof e)) dst m =
  Cop.sem_cast v (to_ctype (clight_typeof (strip_fn_addrof_clight e))) dst m.
Proof.
  intros v e dst m; unfold strip_fn_addrof_clight.
  destruct e; try reflexivity; destruct e; try reflexivity; destruct ty0; try reflexivity;
    destruct ty as [| | | |pt []| | | |]; try reflexivity; destruct pt; try reflexivity.
  destruct (btype_eqb _ _) eqn:Heq; [|reflexivity].
  apply btype_eqb_eq in Heq; inv Heq; apply sem_cast_fn_decay_eq.
Qed.

Lemma strip_fn_addrof_cil_cast : forall v e dst m,
  Cop.sem_cast v (to_ctype (cil_typeof e)) dst m =
  Cop.sem_cast v (to_ctype (cil_typeof (strip_fn_addrof_cil e))) dst m.
Proof.
  intros v e dst m; unfold strip_fn_addrof_cil.
  destruct e; try reflexivity; destruct e; try reflexivity; destruct ty0; try reflexivity;
    destruct ty as [| | | |pt []| | | |]; try reflexivity; destruct pt; try reflexivity.
  destruct (btype_eqb _ _) eqn:Heq; [|reflexivity].
  apply btype_eqb_eq in Heq; inv Heq; apply sem_cast_fn_decay_eq.
Qed.

Lemma strip_fn_addrof_clight_cmp : forall c v1 a v2 b m,
  Cop.sem_cmp c v1 (to_ctype (clight_typeof a)) v2 (to_ctype (clight_typeof b)) m =
  Cop.sem_cmp c v1 (to_ctype (clight_typeof (strip_fn_addrof_clight a))) v2 (to_ctype (clight_typeof (strip_fn_addrof_clight b))) m.
Proof.
  intros c v1 a v2 b m.
  assert (Hl : forall t2,
    Cop.sem_cmp c v1 (to_ctype (clight_typeof a)) v2 t2 m =
    Cop.sem_cmp c v1 (to_ctype (clight_typeof (strip_fn_addrof_clight a))) v2 t2 m).
  { intro t2; unfold strip_fn_addrof_clight;
    destruct a; try reflexivity; destruct a; try reflexivity; destruct ty0; try reflexivity;
    destruct ty as [| | | |pt []| | | |]; try reflexivity; destruct pt; try reflexivity;
    destruct (btype_eqb _ _) eqn:Heq; [apply btype_eqb_eq in Heq; inv Heq; apply sem_cmp_fn_decay_l | reflexivity]. }
  rewrite Hl; unfold strip_fn_addrof_clight;
  destruct b; try reflexivity; destruct b; try reflexivity; destruct ty0; try reflexivity;
  destruct ty as [| | | |pt []| | | |]; try reflexivity; destruct pt; try reflexivity;
  destruct (btype_eqb _ _) eqn:Heq; [apply btype_eqb_eq in Heq; inv Heq; apply sem_cmp_fn_decay_r | reflexivity].
Qed.

Lemma strip_fn_addrof_cil_cmp : forall c v1 a v2 b m,
  Cop.sem_cmp c v1 (to_ctype (cil_typeof a)) v2 (to_ctype (cil_typeof b)) m =
  Cop.sem_cmp c v1 (to_ctype (cil_typeof (strip_fn_addrof_cil a))) v2 (to_ctype (cil_typeof (strip_fn_addrof_cil b))) m.
Proof.
  intros c v1 a v2 b m.
  assert (Hl : forall t2,
    Cop.sem_cmp c v1 (to_ctype (cil_typeof a)) v2 t2 m =
    Cop.sem_cmp c v1 (to_ctype (cil_typeof (strip_fn_addrof_cil a))) v2 t2 m).
  { intro t2; unfold strip_fn_addrof_cil;
    destruct a; try reflexivity; destruct a; try reflexivity; destruct ty0; try reflexivity;
    destruct ty as [| | | |pt []| | | |]; try reflexivity; destruct pt; try reflexivity;
    destruct (btype_eqb _ _) eqn:Heq; [apply btype_eqb_eq in Heq; inv Heq; apply sem_cmp_fn_decay_l | reflexivity]. }
  rewrite Hl; unfold strip_fn_addrof_cil;
  destruct b; try reflexivity; destruct b; try reflexivity; destruct ty0; try reflexivity;
  destruct ty as [| | | |pt []| | | |]; try reflexivity; destruct pt; try reflexivity;
  destruct (btype_eqb _ _) eqn:Heq; [apply btype_eqb_eq in Heq; inv Heq; apply sem_cmp_fn_decay_r | reflexivity].
Qed.

Lemma eval_binop_tierb_clight_step : forall ge eenv le m op a b ty v,
  Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op a b ty)) v <->
  Clight.eval_expr ge eenv le m (to_clight_expr (norm_binop_tierb_clight op a b ty)) v.
Proof.
  intros ge eenv le m op a b ty v; unfold norm_binop_tierb_clight; destruct op; try tauto.
  - (* BAdd *)
    assert (Hrhs : forall a0 b0,
      is_ptr_or_arr_btype (clight_typeof a0) = true ->
      Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BAdd a0 b0 ty)) v <->
      Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BAdd a0 (strip_ptr_arith_idx_clight b0) ty)) v).
    { intros a0 b0 Hptr; unfold strip_ptr_arith_idx_clight; destruct b0; try tauto.
      destruct (is_i32s_nv ty0 && is_narrow_int_nonvol (clight_typeof b0)) eqn:Hg; [|tauto].
      apply andb_true_iff in Hg as [H32 Hnar]; destruct ty0 as [|[] [] []| | | | | | |]; simpl in H32; try discriminate.
      split; intro H; inv_eval H.
      - lazymatch goal with Ha : Clight.eval_expr _ _ _ _ (to_clight_expr a0) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v2,
          Hs : Cop.sem_binary_operation _ Cop.Oadd ?v1 _ ?v2 _ _ = Some v |- _ =>
          inv_eval Hb; lazymatch goal with Hin : Clight.eval_expr _ _ _ _ (to_clight_expr b0) ?v0, Hc : Cop.sem_cast ?v0 _ _ _ = Some ?v2 |- _ =>
            rewrite !to_clight_expr_typeof in *; unfold Cop.sem_binary_operation in Hs;
            simpl (Clight.typeof _) in Hs; change (to_attr false) with noattr in Hc, Hs;
            eapply Clight.eval_Ebinop; [exact Ha | exact Hin |];
            rewrite !to_clight_expr_typeof; unfold Cop.sem_binary_operation; rewrite (ptr_arith_narrow_cast_sem_add _ _ _ v1 v0 m Hptr Hnar), Hc; exact Hs end end.
      - lazymatch goal with Ha : Clight.eval_expr _ _ _ _ (to_clight_expr a0) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (to_clight_expr b0) ?v0,
          Hs : Cop.sem_binary_operation _ Cop.Oadd ?v1 _ ?v0 _ _ = Some v |- _ =>
          rewrite !to_clight_expr_typeof in Hs; unfold Cop.sem_binary_operation in Hs;
          rewrite (ptr_arith_narrow_cast_sem_add _ _ _ v1 v0 m Hptr Hnar) in Hs;
          destruct (Cop.sem_cast v0 (to_ctype (clight_typeof b0)) (Tint I32 Signed noattr) m) as [v2'|] eqn:Hc; [|discriminate];
          eapply Clight.eval_Ebinop; [exact Ha | eapply Clight.eval_Ecast; [exact Hb | rewrite to_clight_expr_typeof; exact Hc] | rewrite to_clight_expr_typeof; exact Hs] end. }
    assert (Hlhs : forall a0 b0,
      is_ptr_or_arr_btype (clight_typeof b0) = true ->
      Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BAdd a0 b0 ty)) v <->
      Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BAdd (strip_ptr_arith_idx_clight a0) b0 ty)) v).
    { intros a0 b0 Hptr; unfold strip_ptr_arith_idx_clight; destruct a0; try tauto.
      destruct (is_i32s_nv ty0 && is_narrow_int_nonvol (clight_typeof a0)) eqn:Hg; [|tauto].
      apply andb_true_iff in Hg as [H32 Hnar]; destruct ty0 as [|[] [] []| | | | | | |]; simpl in H32; try discriminate.
      split; intro H; inv_eval H.
      - match goal with Ha : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (to_clight_expr b0) ?v2,
          Hs : Cop.sem_binary_operation _ Cop.Oadd ?v1 _ ?v2 _ _ = Some v |- _ =>
          inv_eval Ha; match goal with Hin : Clight.eval_expr _ _ _ _ (to_clight_expr a0) ?v0, Hc : Cop.sem_cast ?v0 _ _ _ = Some ?v1 |- _ =>
            rewrite !to_clight_expr_typeof in *; unfold Cop.sem_binary_operation in Hs;
            simpl (Clight.typeof _) in Hs; change (to_attr false) with noattr in Hc, Hs;
            eapply Clight.eval_Ebinop; [exact Hin | exact Hb |];
            rewrite !to_clight_expr_typeof; unfold Cop.sem_binary_operation; rewrite (ptr_arith_narrow_cast_sem_add_l _ _ _ v0 v2 m Hptr Hnar), Hc; exact Hs end end.
      - match goal with Ha : Clight.eval_expr _ _ _ _ (to_clight_expr a0) ?v0,
          Hb : Clight.eval_expr _ _ _ _ (to_clight_expr b0) ?v2,
          Hs : Cop.sem_binary_operation _ Cop.Oadd ?v0 _ ?v2 _ _ = Some v |- _ =>
          rewrite !to_clight_expr_typeof in Hs; unfold Cop.sem_binary_operation in Hs;
          rewrite (ptr_arith_narrow_cast_sem_add_l _ _ _ v0 v2 m Hptr Hnar) in Hs;
          destruct (Cop.sem_cast v0 (to_ctype (clight_typeof a0)) (Tint I32 Signed noattr) m) as [v1'|] eqn:Hc; [|discriminate];
          eapply Clight.eval_Ebinop; [eapply Clight.eval_Ecast; [exact Ha | rewrite to_clight_expr_typeof; exact Hc] | exact Hb | rewrite to_clight_expr_typeof; exact Hs] end. }
    set (b1 := if is_ptr_or_arr_btype (clight_typeof a) then strip_ptr_arith_idx_clight b else b).
    assert (H1 : Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BAdd a b ty)) v <->
                 Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BAdd a b1 ty)) v).
    { unfold b1; destruct (is_ptr_or_arr_btype (clight_typeof a)) eqn:Hp; [apply Hrhs; exact Hp | tauto]. }
    rewrite H1; destruct (is_ptr_or_arr_btype (clight_typeof b1)) eqn:Hp2; [apply Hlhs; exact Hp2 | tauto].
  - (* BSub *)
    destruct (is_ptr_or_arr_btype (clight_typeof a)) eqn:Hptr; [|tauto].
    unfold strip_ptr_arith_idx_clight; destruct b; try tauto.
    destruct (is_i32s_nv ty0 && is_narrow_int_nonvol (clight_typeof b)) eqn:Hg; [|tauto].
    apply andb_true_iff in Hg as [H32 Hnar]; destruct ty0 as [|[] [] []| | | | | | |]; simpl in H32; try discriminate.
    split; intro H; inv_eval H.
    + match goal with Ha : Clight.eval_expr _ _ _ _ (to_clight_expr a) ?v1,
        Hb : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v2,
        Hs : Cop.sem_binary_operation _ Cop.Osub ?v1 _ ?v2 _ _ = Some v |- _ =>
        inv_eval Hb; match goal with Hin : Clight.eval_expr _ _ _ _ (to_clight_expr b) ?v0, Hc : Cop.sem_cast ?v0 _ _ _ = Some ?v2 |- _ =>
          rewrite !to_clight_expr_typeof in *; unfold Cop.sem_binary_operation in Hs;
          simpl (Clight.typeof _) in Hs; change (to_attr false) with noattr in Hc, Hs;
          eapply Clight.eval_Ebinop; [exact Ha | exact Hin |];
          rewrite !to_clight_expr_typeof; unfold Cop.sem_binary_operation; rewrite (ptr_arith_narrow_cast_sem_sub _ _ _ v1 v0 m Hptr Hnar), Hc; exact Hs end end.
    + match goal with Ha : Clight.eval_expr _ _ _ _ (to_clight_expr a) ?v1,
        Hb : Clight.eval_expr _ _ _ _ (to_clight_expr b) ?v0,
        Hs : Cop.sem_binary_operation _ Cop.Osub ?v1 _ ?v0 _ _ = Some v |- _ =>
        rewrite !to_clight_expr_typeof in Hs; unfold Cop.sem_binary_operation in Hs;
        rewrite (ptr_arith_narrow_cast_sem_sub _ _ _ v1 v0 m Hptr Hnar) in Hs;
        destruct (Cop.sem_cast v0 (to_ctype (clight_typeof b)) (Tint I32 Signed noattr) m) as [v2'|] eqn:Hc; [|discriminate];
        eapply Clight.eval_Ebinop; [exact Ha | eapply Clight.eval_Ecast; [exact Hb | rewrite to_clight_expr_typeof; exact Hc] | rewrite to_clight_expr_typeof; exact Hs] end.
  - (* BEq *)
    assert (Hfn : Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BEq a b ty)) v <->
                  Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BEq (strip_fn_addrof_clight a) (strip_fn_addrof_clight b) ty)) v).
    { split; intro H; inv_eval H;
        lazymatch goal with
        | Hs : Cop.sem_binary_operation _ Cop.Oeq ?v1 _ ?v2 _ _ = Some _,
          Ha : Clight.eval_expr _ _ _ _ (to_clight_expr a) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (to_clight_expr b) ?v2 |- _ =>
            eapply Clight.eval_Ebinop; [apply (proj1 (strip_fn_addrof_clight_eval _ _ _ _ _ _)); exact Ha | apply (proj1 (strip_fn_addrof_clight_eval _ _ _ _ _ _)); exact Hb |];
            rewrite !to_clight_expr_typeof in *; cbn [to_clight_binop Cop.sem_binary_operation] in *; rewrite <- strip_fn_addrof_clight_cmp; exact Hs
        | Hs : Cop.sem_binary_operation _ Cop.Oeq ?v1 _ ?v2 _ _ = Some _,
          Ha : Clight.eval_expr _ _ _ _ (to_clight_expr (strip_fn_addrof_clight a)) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (to_clight_expr (strip_fn_addrof_clight b)) ?v2 |- _ =>
            eapply Clight.eval_Ebinop; [apply (proj2 (strip_fn_addrof_clight_eval _ _ _ _ _ _)); exact Ha | apply (proj2 (strip_fn_addrof_clight_eval _ _ _ _ _ _)); exact Hb |];
            rewrite !to_clight_expr_typeof in *; cbn [to_clight_binop Cop.sem_binary_operation] in *; rewrite strip_fn_addrof_clight_cmp; exact Hs
        end. }
    rewrite Hfn; set (a1 := strip_fn_addrof_clight a); set (b1 := strip_fn_addrof_clight b).
    set (a2 := match ptr_target_of_btype (clight_typeof b1) with Some pt => retarget_bare_null_clight pt a1 | None => a1 end).
    assert (H1 : Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BEq a1 b1 ty)) v <->
                 Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BEq a2 b1 ty)) v).
    { unfold a2; destruct (ptr_target_of_btype (clight_typeof b1)) as [pt|] eqn:Hp; [|tauto].
      unfold retarget_bare_null_clight; destruct pt as [| | | |pt0 []| | | |]; try tauto.
      destruct (negb (btype_volatile pt0) && is_null_zero_or_ptr_clight a1) eqn:Hz; [|tauto].
      apply andb_true_iff in Hz as [_ Hz].
      eapply (proj2 (eval_cmp_null_zero_eq ge eenv le m BEq (to_clight_expr b1) (to_clight_expr a1) _ (clight_typeof b1) v (or_introl eq_refl) (to_clight_expr_typeof b1) ltac:(rewrite Hp; discriminate) (is_null_zero_or_ptr_clight_shape _ Hz) (to_ctype pt0) (to_ctype ty) eq_refl)). }
    rewrite H1; destruct (ptr_target_of_btype (clight_typeof a2)) as [pt|] eqn:Hp2; [|tauto].
    unfold retarget_bare_null_clight; destruct pt as [| | | |pt0 []| | | |]; try tauto.
    destruct (negb (btype_volatile pt0) && is_null_zero_or_ptr_clight b1) eqn:Hz; [|tauto].
    apply andb_true_iff in Hz as [_ Hz].
    eapply (proj1 (eval_cmp_null_zero_eq ge eenv le m BEq (to_clight_expr a2) (to_clight_expr b1) _ (clight_typeof a2) v (or_introl eq_refl) (to_clight_expr_typeof a2) ltac:(rewrite Hp2; discriminate) (is_null_zero_or_ptr_clight_shape _ Hz) (to_ctype pt0) (to_ctype ty) eq_refl)).
  - (* BNe *)
    assert (Hfn : Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BNe a b ty)) v <->
                  Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BNe (strip_fn_addrof_clight a) (strip_fn_addrof_clight b) ty)) v).
    { split; intro H; inv_eval H;
        lazymatch goal with
        | Hs : Cop.sem_binary_operation _ Cop.One ?v1 _ ?v2 _ _ = Some _,
          Ha : Clight.eval_expr _ _ _ _ (to_clight_expr a) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (to_clight_expr b) ?v2 |- _ =>
            eapply Clight.eval_Ebinop; [apply (proj1 (strip_fn_addrof_clight_eval _ _ _ _ _ _)); exact Ha | apply (proj1 (strip_fn_addrof_clight_eval _ _ _ _ _ _)); exact Hb |];
            rewrite !to_clight_expr_typeof in *; cbn [to_clight_binop Cop.sem_binary_operation] in *; rewrite <- strip_fn_addrof_clight_cmp; exact Hs
        | Hs : Cop.sem_binary_operation _ Cop.One ?v1 _ ?v2 _ _ = Some _,
          Ha : Clight.eval_expr _ _ _ _ (to_clight_expr (strip_fn_addrof_clight a)) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (to_clight_expr (strip_fn_addrof_clight b)) ?v2 |- _ =>
            eapply Clight.eval_Ebinop; [apply (proj2 (strip_fn_addrof_clight_eval _ _ _ _ _ _)); exact Ha | apply (proj2 (strip_fn_addrof_clight_eval _ _ _ _ _ _)); exact Hb |];
            rewrite !to_clight_expr_typeof in *; cbn [to_clight_binop Cop.sem_binary_operation] in *; rewrite strip_fn_addrof_clight_cmp; exact Hs
        end. }
    rewrite Hfn; set (a1 := strip_fn_addrof_clight a); set (b1 := strip_fn_addrof_clight b).
    set (a2 := match ptr_target_of_btype (clight_typeof b1) with Some pt => retarget_bare_null_clight pt a1 | None => a1 end).
    assert (H1 : Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BNe a1 b1 ty)) v <->
                 Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop BNe a2 b1 ty)) v).
    { unfold a2; destruct (ptr_target_of_btype (clight_typeof b1)) as [pt|] eqn:Hp; [|tauto].
      unfold retarget_bare_null_clight; destruct pt as [| | | |pt0 []| | | |]; try tauto.
      destruct (negb (btype_volatile pt0) && is_null_zero_or_ptr_clight a1) eqn:Hz; [|tauto].
      apply andb_true_iff in Hz as [_ Hz].
      eapply (proj2 (eval_cmp_null_zero_eq ge eenv le m BNe (to_clight_expr b1) (to_clight_expr a1) _ (clight_typeof b1) v (or_intror eq_refl) (to_clight_expr_typeof b1) ltac:(rewrite Hp; discriminate) (is_null_zero_or_ptr_clight_shape _ Hz) (to_ctype pt0) (to_ctype ty) eq_refl)). }
    rewrite H1; destruct (ptr_target_of_btype (clight_typeof a2)) as [pt|] eqn:Hp2; [|tauto].
    unfold retarget_bare_null_clight; destruct pt as [| | | |pt0 []| | | |]; try tauto.
    destruct (negb (btype_volatile pt0) && is_null_zero_or_ptr_clight b1) eqn:Hz; [|tauto].
    apply andb_true_iff in Hz as [_ Hz].
    eapply (proj1 (eval_cmp_null_zero_eq ge eenv le m BNe (to_clight_expr a2) (to_clight_expr b1) _ (clight_typeof a2) v (or_intror eq_refl) (to_clight_expr_typeof a2) ltac:(rewrite Hp2; discriminate) (is_null_zero_or_ptr_clight_shape _ Hz) (to_ctype pt0) (to_ctype ty) eq_refl)).
Qed.

Lemma eval_binop_tierb_cil_step : forall ge eenv le m op a b ty v,
  Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op a b ty)) v <->
  Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_binop_tierb_cil op a b ty)) v.
Proof.
  intros ge eenv le m op a b ty v; unfold norm_binop_tierb_cil; destruct op; try tauto.
  - (* BAdd *)
    assert (Hrhs : forall a0 b0,
      is_ptr_or_arr_btype (cil_typeof a0) = true ->
      Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BAdd a0 b0 ty)) v <->
      Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BAdd a0 (strip_ptr_arith_idx_cil b0) ty)) v).
    { intros a0 b0 Hptr; unfold strip_ptr_arith_idx_cil; destruct b0; try tauto.
      destruct (is_i32s_nv ty0 && is_narrow_int_nonvol (cil_typeof b0)) eqn:Hg; [|tauto].
      apply andb_true_iff in Hg as [H32 Hnar]; destruct ty0 as [|[] [] []| | | | | | |]; simpl in H32; try discriminate.
      split; intro H; inv_eval H.
      - match goal with Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a0) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v2,
          Hs : Cop.sem_binary_operation _ Cop.Oadd ?v1 _ ?v2 _ _ = Some v |- _ =>
          inv_eval Hb; match goal with Hin : Clight.eval_expr _ _ _ _ (cil_to_clight_expr b0) ?v0, Hc : Cop.sem_cast ?v0 _ _ _ = Some ?v2 |- _ =>
            rewrite !cil_to_clight_expr_typeof in *; unfold Cop.sem_binary_operation in Hs;
            simpl (Clight.typeof _) in Hs; change (to_attr false) with noattr in Hc, Hs;
            eapply Clight.eval_Ebinop; [exact Ha | exact Hin |];
            rewrite !cil_to_clight_expr_typeof; unfold Cop.sem_binary_operation; rewrite (ptr_arith_narrow_cast_sem_add _ _ _ v1 v0 m Hptr Hnar), Hc; exact Hs end end.
      - match goal with Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a0) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (cil_to_clight_expr b0) ?v0,
          Hs : Cop.sem_binary_operation _ Cop.Oadd ?v1 _ ?v0 _ _ = Some v |- _ =>
          rewrite !cil_to_clight_expr_typeof in Hs; unfold Cop.sem_binary_operation in Hs;
          rewrite (ptr_arith_narrow_cast_sem_add _ _ _ v1 v0 m Hptr Hnar) in Hs;
          destruct (Cop.sem_cast v0 (to_ctype (cil_typeof b0)) (Tint I32 Signed noattr) m) as [v2'|] eqn:Hc; [|discriminate];
          eapply Clight.eval_Ebinop; [exact Ha | eapply Clight.eval_Ecast; [exact Hb | rewrite cil_to_clight_expr_typeof; exact Hc] | rewrite cil_to_clight_expr_typeof; exact Hs] end. }
    assert (Hlhs : forall a0 b0,
      is_ptr_or_arr_btype (cil_typeof b0) = true ->
      Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BAdd a0 b0 ty)) v <->
      Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BAdd (strip_ptr_arith_idx_cil a0) b0 ty)) v).
    { intros a0 b0 Hptr; unfold strip_ptr_arith_idx_cil; destruct a0; try tauto.
      destruct (is_i32s_nv ty0 && is_narrow_int_nonvol (cil_typeof a0)) eqn:Hg; [|tauto].
      apply andb_true_iff in Hg as [H32 Hnar]; destruct ty0 as [|[] [] []| | | | | | |]; simpl in H32; try discriminate.
      split; intro H; inv_eval H.
      - match goal with Ha : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (cil_to_clight_expr b0) ?v2,
          Hs : Cop.sem_binary_operation _ Cop.Oadd ?v1 _ ?v2 _ _ = Some v |- _ =>
          inv_eval Ha; match goal with Hin : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a0) ?v0, Hc : Cop.sem_cast ?v0 _ _ _ = Some ?v1 |- _ =>
            rewrite !cil_to_clight_expr_typeof in *; unfold Cop.sem_binary_operation in Hs;
            simpl (Clight.typeof _) in Hs; change (to_attr false) with noattr in Hc, Hs;
            eapply Clight.eval_Ebinop; [exact Hin | exact Hb |];
            rewrite !cil_to_clight_expr_typeof; unfold Cop.sem_binary_operation; rewrite (ptr_arith_narrow_cast_sem_add_l _ _ _ v0 v2 m Hptr Hnar), Hc; exact Hs end end.
      - match goal with Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a0) ?v0,
          Hb : Clight.eval_expr _ _ _ _ (cil_to_clight_expr b0) ?v2,
          Hs : Cop.sem_binary_operation _ Cop.Oadd ?v0 _ ?v2 _ _ = Some v |- _ =>
          rewrite !cil_to_clight_expr_typeof in Hs; unfold Cop.sem_binary_operation in Hs;
          rewrite (ptr_arith_narrow_cast_sem_add_l _ _ _ v0 v2 m Hptr Hnar) in Hs;
          destruct (Cop.sem_cast v0 (to_ctype (cil_typeof a0)) (Tint I32 Signed noattr) m) as [v1'|] eqn:Hc; [|discriminate];
          eapply Clight.eval_Ebinop; [eapply Clight.eval_Ecast; [exact Ha | rewrite cil_to_clight_expr_typeof; exact Hc] | exact Hb | rewrite cil_to_clight_expr_typeof; exact Hs] end. }
    set (b1 := if is_ptr_or_arr_btype (cil_typeof a) then strip_ptr_arith_idx_cil b else b).
    assert (H1 : Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BAdd a b ty)) v <->
                 Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BAdd a b1 ty)) v).
    { unfold b1; destruct (is_ptr_or_arr_btype (cil_typeof a)) eqn:Hp; [apply Hrhs; exact Hp | tauto]. }
    rewrite H1; destruct (is_ptr_or_arr_btype (cil_typeof b1)) eqn:Hp2; [apply Hlhs; exact Hp2 | tauto].
  - (* BSub *)
    destruct (is_ptr_or_arr_btype (cil_typeof a)) eqn:Hptr; [|tauto].
    unfold strip_ptr_arith_idx_cil; destruct b; try tauto.
    destruct (is_i32s_nv ty0 && is_narrow_int_nonvol (cil_typeof b)) eqn:Hg; [|tauto].
    apply andb_true_iff in Hg as [H32 Hnar]; destruct ty0 as [|[] [] []| | | | | | |]; simpl in H32; try discriminate.
    split; intro H; inv_eval H.
    + match goal with Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a) ?v1,
        Hb : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v2,
        Hs : Cop.sem_binary_operation _ Cop.Osub ?v1 _ ?v2 _ _ = Some v |- _ =>
        inv_eval Hb; match goal with Hin : Clight.eval_expr _ _ _ _ (cil_to_clight_expr b) ?v0, Hc : Cop.sem_cast ?v0 _ _ _ = Some ?v2 |- _ =>
          rewrite !cil_to_clight_expr_typeof in *; unfold Cop.sem_binary_operation in Hs;
          simpl (Clight.typeof _) in Hs; change (to_attr false) with noattr in Hc, Hs;
          eapply Clight.eval_Ebinop; [exact Ha | exact Hin |];
          rewrite !cil_to_clight_expr_typeof; unfold Cop.sem_binary_operation; rewrite (ptr_arith_narrow_cast_sem_sub _ _ _ v1 v0 m Hptr Hnar), Hc; exact Hs end end.
    + match goal with Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a) ?v1,
        Hb : Clight.eval_expr _ _ _ _ (cil_to_clight_expr b) ?v0,
        Hs : Cop.sem_binary_operation _ Cop.Osub ?v1 _ ?v0 _ _ = Some v |- _ =>
        rewrite !cil_to_clight_expr_typeof in Hs; unfold Cop.sem_binary_operation in Hs;
        rewrite (ptr_arith_narrow_cast_sem_sub _ _ _ v1 v0 m Hptr Hnar) in Hs;
        destruct (Cop.sem_cast v0 (to_ctype (cil_typeof b)) (Tint I32 Signed noattr) m) as [v2'|] eqn:Hc; [|discriminate];
        eapply Clight.eval_Ebinop; [exact Ha | eapply Clight.eval_Ecast; [exact Hb | rewrite cil_to_clight_expr_typeof; exact Hc] | rewrite cil_to_clight_expr_typeof; exact Hs] end.
  - (* BEq *)
    assert (Hfn : Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BEq a b ty)) v <->
                  Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BEq (strip_fn_addrof_cil a) (strip_fn_addrof_cil b) ty)) v).
    { split; intro H; inv_eval H;
        lazymatch goal with
        | Hs : Cop.sem_binary_operation _ Cop.Oeq ?v1 _ ?v2 _ _ = Some _,
          Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (cil_to_clight_expr b) ?v2 |- _ =>
            eapply Clight.eval_Ebinop; [apply (proj1 (strip_fn_addrof_cil_eval _ _ _ _ _ _)); exact Ha | apply (proj1 (strip_fn_addrof_cil_eval _ _ _ _ _ _)); exact Hb |];
            rewrite !cil_to_clight_expr_typeof in *; cbn [to_clight_binop Cop.sem_binary_operation] in *; rewrite <- strip_fn_addrof_cil_cmp; exact Hs
        | Hs : Cop.sem_binary_operation _ Cop.Oeq ?v1 _ ?v2 _ _ = Some _,
          Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr (strip_fn_addrof_cil a)) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (cil_to_clight_expr (strip_fn_addrof_cil b)) ?v2 |- _ =>
            eapply Clight.eval_Ebinop; [apply (proj2 (strip_fn_addrof_cil_eval _ _ _ _ _ _)); exact Ha | apply (proj2 (strip_fn_addrof_cil_eval _ _ _ _ _ _)); exact Hb |];
            rewrite !cil_to_clight_expr_typeof in *; cbn [to_clight_binop Cop.sem_binary_operation] in *; rewrite strip_fn_addrof_cil_cmp; exact Hs
        end. }
    rewrite Hfn; set (a1 := strip_fn_addrof_cil a); set (b1 := strip_fn_addrof_cil b).
    set (a2 := match ptr_target_of_btype (cil_typeof b1) with Some pt => retarget_bare_null_cil pt a1 | None => a1 end).
    assert (H1 : Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BEq a1 b1 ty)) v <->
                 Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BEq a2 b1 ty)) v).
    { unfold a2; destruct (ptr_target_of_btype (cil_typeof b1)) as [pt|] eqn:Hp; [|tauto].
      unfold retarget_bare_null_cil; destruct pt as [| | | |pt0 []| | | |]; try tauto.
      destruct (negb (btype_volatile pt0) && is_null_zero_or_ptr_cil a1) eqn:Hz; [|tauto].
      apply andb_true_iff in Hz as [_ Hz].
      eapply (proj2 (eval_cmp_null_zero_eq ge eenv le m BEq (cil_to_clight_expr b1) (cil_to_clight_expr a1) _ (cil_typeof b1) v (or_introl eq_refl) (cil_to_clight_expr_typeof b1) ltac:(rewrite Hp; discriminate) (is_null_zero_or_ptr_cil_shape _ Hz) (to_ctype pt0) (to_ctype ty) eq_refl)). }
    rewrite H1; destruct (ptr_target_of_btype (cil_typeof a2)) as [pt|] eqn:Hp2; [|tauto].
    unfold retarget_bare_null_cil; destruct pt as [| | | |pt0 []| | | |]; try tauto.
    destruct (negb (btype_volatile pt0) && is_null_zero_or_ptr_cil b1) eqn:Hz; [|tauto].
    apply andb_true_iff in Hz as [_ Hz].
    eapply (proj1 (eval_cmp_null_zero_eq ge eenv le m BEq (cil_to_clight_expr a2) (cil_to_clight_expr b1) _ (cil_typeof a2) v (or_introl eq_refl) (cil_to_clight_expr_typeof a2) ltac:(rewrite Hp2; discriminate) (is_null_zero_or_ptr_cil_shape _ Hz) (to_ctype pt0) (to_ctype ty) eq_refl)).
  - (* BNe *)
    assert (Hfn : Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BNe a b ty)) v <->
                  Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BNe (strip_fn_addrof_cil a) (strip_fn_addrof_cil b) ty)) v).
    { split; intro H; inv_eval H;
        lazymatch goal with
        | Hs : Cop.sem_binary_operation _ Cop.One ?v1 _ ?v2 _ _ = Some _,
          Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (cil_to_clight_expr b) ?v2 |- _ =>
            eapply Clight.eval_Ebinop; [apply (proj1 (strip_fn_addrof_cil_eval _ _ _ _ _ _)); exact Ha | apply (proj1 (strip_fn_addrof_cil_eval _ _ _ _ _ _)); exact Hb |];
            rewrite !cil_to_clight_expr_typeof in *; cbn [to_clight_binop Cop.sem_binary_operation] in *; rewrite <- strip_fn_addrof_cil_cmp; exact Hs
        | Hs : Cop.sem_binary_operation _ Cop.One ?v1 _ ?v2 _ _ = Some _,
          Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr (strip_fn_addrof_cil a)) ?v1,
          Hb : Clight.eval_expr _ _ _ _ (cil_to_clight_expr (strip_fn_addrof_cil b)) ?v2 |- _ =>
            eapply Clight.eval_Ebinop; [apply (proj2 (strip_fn_addrof_cil_eval _ _ _ _ _ _)); exact Ha | apply (proj2 (strip_fn_addrof_cil_eval _ _ _ _ _ _)); exact Hb |];
            rewrite !cil_to_clight_expr_typeof in *; cbn [to_clight_binop Cop.sem_binary_operation] in *; rewrite strip_fn_addrof_cil_cmp; exact Hs
        end. }
    rewrite Hfn; set (a1 := strip_fn_addrof_cil a); set (b1 := strip_fn_addrof_cil b).
    set (a2 := match ptr_target_of_btype (cil_typeof b1) with Some pt => retarget_bare_null_cil pt a1 | None => a1 end).
    assert (H1 : Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BNe a1 b1 ty)) v <->
                 Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop BNe a2 b1 ty)) v).
    { unfold a2; destruct (ptr_target_of_btype (cil_typeof b1)) as [pt|] eqn:Hp; [|tauto].
      unfold retarget_bare_null_cil; destruct pt as [| | | |pt0 []| | | |]; try tauto.
      destruct (negb (btype_volatile pt0) && is_null_zero_or_ptr_cil a1) eqn:Hz; [|tauto].
      apply andb_true_iff in Hz as [_ Hz].
      eapply (proj2 (eval_cmp_null_zero_eq ge eenv le m BNe (cil_to_clight_expr b1) (cil_to_clight_expr a1) _ (cil_typeof b1) v (or_intror eq_refl) (cil_to_clight_expr_typeof b1) ltac:(rewrite Hp; discriminate) (is_null_zero_or_ptr_cil_shape _ Hz) (to_ctype pt0) (to_ctype ty) eq_refl)). }
    rewrite H1; destruct (ptr_target_of_btype (cil_typeof a2)) as [pt|] eqn:Hp2; [|tauto].
    unfold retarget_bare_null_cil; destruct pt as [| | | |pt0 []| | | |]; try tauto.
    destruct (negb (btype_volatile pt0) && is_null_zero_or_ptr_cil b1) eqn:Hz; [|tauto].
    apply andb_true_iff in Hz as [_ Hz].
    eapply (proj1 (eval_cmp_null_zero_eq ge eenv le m BNe (cil_to_clight_expr a2) (cil_to_clight_expr b1) _ (cil_typeof a2) v (or_intror eq_refl) (cil_to_clight_expr_typeof a2) ltac:(rewrite Hp2; discriminate) (is_null_zero_or_ptr_cil_shape _ Hz) (to_ctype pt0) (to_ctype ty) eq_refl)).
Qed.

Theorem norm_expr_tierb_clight_sound : forall ge eenv le m e,
  expr_eval_equiv ge eenv le m (to_clight_expr e) (to_clight_expr (norm_expr_tierb_clight e)).
Proof.
  intros ge eenv le m e; induction e; simpl;
    try (split; [intro; tauto | intros; tauto]).
  - apply eval_cong_deref; apply IHe.
  - apply eval_cong_addrof; apply IHe.
  - split; [intro v; apply eval_cong_unop; [rewrite !to_clight_expr_typeof, norm_expr_tierb_clight_typeof; reflexivity | apply IHe]
           | intros; split; intro H; inv H].
  - split; [intro v; transitivity (Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op (norm_expr_tierb_clight e1) (norm_expr_tierb_clight e2) ty)) v);
      [ split; intro H; inv_eval H;
        lazymatch goal with Hs : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some _,
          Ha : Clight.eval_expr _ _ _ _ _ ?v1, Hb : Clight.eval_expr _ _ _ _ _ ?v2 |- _ =>
          eapply Clight.eval_Ebinop; [apply IHe1; exact Ha | apply IHe2; exact Hb | rewrite !to_clight_expr_typeof, !norm_expr_tierb_clight_typeof in *; exact Hs] end
      | apply eval_binop_tierb_clight_step ]
    | intros; unfold norm_binop_tierb_clight; destruct op; split; intro H; inv H].
  - split; [intro v; transitivity (Clight.eval_expr ge eenv le m (to_clight_expr (KECast (norm_expr_tierb_clight e) ty)) v);
      [ split; intro H; inv_eval H;
        lazymatch goal with Ha : Clight.eval_expr _ _ _ _ _ _, Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
          eapply Clight.eval_Ecast; [apply IHe; exact Ha | rewrite !to_clight_expr_typeof, !norm_expr_tierb_clight_typeof in *; exact Hc] end
      | destruct ty as [| | | |pt []| | | |]; try tauto;
        destruct (negb (btype_volatile pt) && is_null_zero_or_ptr_clight (norm_expr_tierb_clight e)) eqn:Hz; [|tauto];
        apply andb_true_iff in Hz as [_ Hz];
        pose proof (eval_null_zero_or_ptr_eval ge eenv le m (to_clight_expr (norm_expr_tierb_clight e)) (is_null_zero_or_ptr_clight_shape _ Hz) (to_ctype pt) v) as Heq;
        split; intro H;
        [ inv_eval H; assert (Hx : exists v1, Clight.eval_expr ge eenv le m (Clight.Ecast (Clight.Econst_int Int.zero (Tint I32 Signed noattr)) (Tpointer (to_ctype pt) noattr)) v1 /\ Cop.sem_cast v1 (Tpointer (to_ctype pt) noattr) (Tpointer (to_ctype pt) noattr) m = Some v) by (apply Heq; eexists; split; eassumption);
          destruct Hx as [v1' [Hv1 Hc1]]; inv_eval Hv1; unfold Cop.sem_cast in Hc1; simpl in Hc1; change Archi.ptr64 with true in Hc1;
          match goal with H0 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _, H1 : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
            inv_eval H0; unfold Cop.sem_cast in H1; simpl in H1; change Archi.ptr64 with true in H1; inv H1; inv Hc1;
            eapply Clight.eval_Ecast; [apply Clight.eval_Econst_int | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity] end
        | assert (Hx : exists v1, Clight.eval_expr ge eenv le m (to_clight_expr (norm_expr_tierb_clight e)) v1 /\ Cop.sem_cast v1 (Clight.typeof (to_clight_expr (norm_expr_tierb_clight e))) (Tpointer (to_ctype pt) noattr) m = Some v)
            by (apply Heq; exists v; split; [exact H|]; inv_eval H; match goal with H0 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _, H1 : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
              inv_eval H0; unfold Cop.sem_cast in H1; simpl in H1; change Archi.ptr64 with true in H1; inv H1; unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity end);
          destruct Hx as [v1' [Hv1 Hc1]]; eapply Clight.eval_Ecast; [exact Hv1 | exact Hc1] ] ]
    | intros; split; intro H; [inv H | destruct ty as [| | | |pt []| | | |];
      try (destruct (negb (btype_volatile pt) && is_null_zero_or_ptr_clight (norm_expr_tierb_clight e))); simpl in H; inv H]].
  - assert (Hlv : forall loc ofs bf, Clight.eval_lvalue ge eenv le m (Clight.Efield (to_clight_expr e) (pos_of_z fid) (to_ctype ty)) loc ofs bf <->
                                     Clight.eval_lvalue ge eenv le m (Clight.Efield (to_clight_expr (norm_expr_tierb_clight e)) (pos_of_z fid) (to_ctype ty)) loc ofs bf).
    { intros; split; intro H; inv H;
        [ eapply Clight.eval_Efield_struct; [apply IHe; eassumption | rewrite !to_clight_expr_typeof, norm_expr_tierb_clight_typeof in *; eassumption | eassumption | eassumption]
        | eapply Clight.eval_Efield_union; [apply IHe; eassumption | rewrite !to_clight_expr_typeof, norm_expr_tierb_clight_typeof in *; eassumption | eassumption | eassumption]
        | eapply Clight.eval_Efield_struct; [apply IHe; eassumption | rewrite !to_clight_expr_typeof, norm_expr_tierb_clight_typeof in *; eassumption | eassumption | eassumption]
        | eapply Clight.eval_Efield_union; [apply IHe; eassumption | rewrite !to_clight_expr_typeof, norm_expr_tierb_clight_typeof in *; eassumption | eassumption | eassumption] ]. }
    split; [intro v; split; intro H; inv H; (eapply Clight.eval_Elvalue; [apply Hlv; eassumption | eassumption]) | exact Hlv].
Qed.

Theorem norm_expr_tierb_cil_sound : forall ge eenv le m e,
  expr_eval_equiv ge eenv le m (cil_to_clight_expr e) (cil_to_clight_expr (norm_expr_tierb_cil e)).
Proof.
  intros ge eenv le m e; induction e; simpl;
    try (split; [intro; tauto | intros; tauto]).
  - apply eval_cong_deref; apply IHe.
  - apply eval_cong_addrof; apply IHe.
  - split; [intro v; apply eval_cong_unop; [rewrite !cil_to_clight_expr_typeof, norm_expr_tierb_cil_typeof; reflexivity | apply IHe]
           | intros; split; intro H; inv H].
  - split; [intro v; transitivity (Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op (norm_expr_tierb_cil e1) (norm_expr_tierb_cil e2) ty)) v);
      [ split; intro H; inv_eval H;
        lazymatch goal with Hs : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some _,
          Ha : Clight.eval_expr _ _ _ _ _ ?v1, Hb : Clight.eval_expr _ _ _ _ _ ?v2 |- _ =>
          eapply Clight.eval_Ebinop; [apply IHe1; exact Ha | apply IHe2; exact Hb | rewrite !cil_to_clight_expr_typeof, !norm_expr_tierb_cil_typeof in *; exact Hs] end
      | apply eval_binop_tierb_cil_step ]
    | intros; unfold norm_binop_tierb_cil; destruct op; split; intro H; inv H].
  - split; [intro v; transitivity (Clight.eval_expr ge eenv le m (cil_to_clight_expr (CECast (norm_expr_tierb_cil e) ty)) v);
      [ split; intro H; inv_eval H;
        lazymatch goal with Ha : Clight.eval_expr _ _ _ _ _ _, Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
          eapply Clight.eval_Ecast; [apply IHe; exact Ha | rewrite !cil_to_clight_expr_typeof, !norm_expr_tierb_cil_typeof in *; exact Hc] end
      | destruct ty as [| | | |pt []| | | |]; try tauto;
        destruct (negb (btype_volatile pt) && is_null_zero_or_ptr_cil (norm_expr_tierb_cil e)) eqn:Hz; [|tauto];
        apply andb_true_iff in Hz as [_ Hz];
        pose proof (eval_null_zero_or_ptr_eval ge eenv le m (cil_to_clight_expr (norm_expr_tierb_cil e)) (is_null_zero_or_ptr_cil_shape _ Hz) (to_ctype pt) v) as Heq;
        split; intro H;
        [ inv_eval H; assert (Hx : exists v1, Clight.eval_expr ge eenv le m (Clight.Ecast (Clight.Econst_int Int.zero (Tint I32 Signed noattr)) (Tpointer (to_ctype pt) noattr)) v1 /\ Cop.sem_cast v1 (Tpointer (to_ctype pt) noattr) (Tpointer (to_ctype pt) noattr) m = Some v) by (apply Heq; eexists; split; eassumption);
          destruct Hx as [v1' [Hv1 Hc1]]; inv_eval Hv1; unfold Cop.sem_cast in Hc1; simpl in Hc1; change Archi.ptr64 with true in Hc1;
          match goal with H0 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _, H1 : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
            inv_eval H0; unfold Cop.sem_cast in H1; simpl in H1; change Archi.ptr64 with true in H1; inv H1; inv Hc1;
            eapply Clight.eval_Ecast; [apply Clight.eval_Econst_int | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity] end
        | assert (Hx : exists v1, Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_expr_tierb_cil e)) v1 /\ Cop.sem_cast v1 (Clight.typeof (cil_to_clight_expr (norm_expr_tierb_cil e))) (Tpointer (to_ctype pt) noattr) m = Some v)
            by (apply Heq; exists v; split; [exact H|]; inv_eval H; match goal with H0 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _, H1 : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
              inv_eval H0; unfold Cop.sem_cast in H1; simpl in H1; change Archi.ptr64 with true in H1; inv H1; unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity end);
          destruct Hx as [v1' [Hv1 Hc1]]; eapply Clight.eval_Ecast; [exact Hv1 | exact Hc1] ] ]
    | intros; split; intro H; [inv H | destruct ty as [| | | |pt []| | | |];
      try (destruct (negb (btype_volatile pt) && is_null_zero_or_ptr_cil (norm_expr_tierb_cil e))); simpl in H; inv H]].
  - assert (Hlv : forall loc ofs bf, Clight.eval_lvalue ge eenv le m (Clight.Efield (cil_to_clight_expr e) (pos_of_z fid) (to_ctype ty)) loc ofs bf <->
                                     Clight.eval_lvalue ge eenv le m (Clight.Efield (cil_to_clight_expr (norm_expr_tierb_cil e)) (pos_of_z fid) (to_ctype ty)) loc ofs bf).
    { intros; split; intro H; inv H;
        [ eapply Clight.eval_Efield_struct; [apply IHe; eassumption | rewrite !cil_to_clight_expr_typeof, norm_expr_tierb_cil_typeof in *; eassumption | eassumption | eassumption]
        | eapply Clight.eval_Efield_union; [apply IHe; eassumption | rewrite !cil_to_clight_expr_typeof, norm_expr_tierb_cil_typeof in *; eassumption | eassumption | eassumption]
        | eapply Clight.eval_Efield_struct; [apply IHe; eassumption | rewrite !cil_to_clight_expr_typeof, norm_expr_tierb_cil_typeof in *; eassumption | eassumption | eassumption]
        | eapply Clight.eval_Efield_union; [apply IHe; eassumption | rewrite !cil_to_clight_expr_typeof, norm_expr_tierb_cil_typeof in *; eassumption | eassumption | eassumption] ]. }
    split; [intro v; split; intro H; inv H; (eapply Clight.eval_Elvalue; [apply Hlv; eassumption | eassumption]) | exact Hlv].
Qed.

Lemma retarget_bare_null_fn_clight_cast_equiv : forall ge eenv le m dst_ty e v,
  (exists v1, Clight.eval_expr ge eenv le m (to_clight_expr e) v1 /\
              Cop.sem_cast v1 (to_ctype (clight_typeof e)) (to_ctype dst_ty) m = Some v) <->
  (exists v1, Clight.eval_expr ge eenv le m (to_clight_expr (retarget_bare_null_clight dst_ty (strip_fn_addrof_clight e))) v1 /\
              Cop.sem_cast v1 (to_ctype (clight_typeof (retarget_bare_null_clight dst_ty (strip_fn_addrof_clight e)))) (to_ctype dst_ty) m = Some v).
Proof.
  intros ge eenv le m dst_ty e v.
  assert (H1 : (exists v1, Clight.eval_expr ge eenv le m (to_clight_expr e) v1 /\ Cop.sem_cast v1 (to_ctype (clight_typeof e)) (to_ctype dst_ty) m = Some v) <->
               (exists v1, Clight.eval_expr ge eenv le m (to_clight_expr (strip_fn_addrof_clight e)) v1 /\ Cop.sem_cast v1 (to_ctype (clight_typeof (strip_fn_addrof_clight e))) (to_ctype dst_ty) m = Some v)).
  { split; intros [v1 [Hev Hc]]; exists v1; split;
      [ apply (proj1 (strip_fn_addrof_clight_eval _ _ _ _ _ _)); exact Hev | rewrite <- strip_fn_addrof_clight_cast; exact Hc
      | apply (proj2 (strip_fn_addrof_clight_eval _ _ _ _ _ _)); exact Hev | rewrite strip_fn_addrof_clight_cast; exact Hc ]. }
  rewrite H1; unfold retarget_bare_null_clight; destruct dst_ty as [| | | |pt []| | | |]; try tauto.
  destruct (negb (btype_volatile pt) && is_null_zero_or_ptr_clight (strip_fn_addrof_clight e)) eqn:Hz; [|tauto].
  apply andb_true_iff in Hz as [_ Hz].
  rewrite <- to_clight_expr_typeof; exact (eval_null_zero_or_ptr_eval ge eenv le m _ (is_null_zero_or_ptr_clight_shape _ Hz) (to_ctype pt) v).
Qed.

Lemma retarget_bare_null_fn_cil_cast_equiv : forall ge eenv le m dst_ty e v,
  (exists v1, Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v1 /\
              Cop.sem_cast v1 (to_ctype (cil_typeof e)) (to_ctype dst_ty) m = Some v) <->
  (exists v1, Clight.eval_expr ge eenv le m (cil_to_clight_expr (retarget_bare_null_cil dst_ty (strip_fn_addrof_cil e))) v1 /\
              Cop.sem_cast v1 (to_ctype (cil_typeof (retarget_bare_null_cil dst_ty (strip_fn_addrof_cil e)))) (to_ctype dst_ty) m = Some v).
Proof.
  intros ge eenv le m dst_ty e v.
  assert (H1 : (exists v1, Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v1 /\ Cop.sem_cast v1 (to_ctype (cil_typeof e)) (to_ctype dst_ty) m = Some v) <->
               (exists v1, Clight.eval_expr ge eenv le m (cil_to_clight_expr (strip_fn_addrof_cil e)) v1 /\ Cop.sem_cast v1 (to_ctype (cil_typeof (strip_fn_addrof_cil e))) (to_ctype dst_ty) m = Some v)).
  { split; intros [v1 [Hev Hc]]; exists v1; split;
      [ apply (proj1 (strip_fn_addrof_cil_eval _ _ _ _ _ _)); exact Hev | rewrite <- strip_fn_addrof_cil_cast; exact Hc
      | apply (proj2 (strip_fn_addrof_cil_eval _ _ _ _ _ _)); exact Hev | rewrite strip_fn_addrof_cil_cast; exact Hc ]. }
  rewrite H1; unfold retarget_bare_null_cil; destruct dst_ty as [| | | |pt []| | | |]; try tauto.
  destruct (negb (btype_volatile pt) && is_null_zero_or_ptr_cil (strip_fn_addrof_cil e)) eqn:Hz; [|tauto].
  apply andb_true_iff in Hz as [_ Hz].
  rewrite <- cil_to_clight_expr_typeof; exact (eval_null_zero_or_ptr_eval ge eenv le m _ (is_null_zero_or_ptr_cil_shape _ Hz) (to_ctype pt) v).
Qed.

Lemma strip_fn_deref_clight_classify_fun : forall e,
  Cop.classify_fun (to_ctype (clight_typeof e)) =
  Cop.classify_fun (to_ctype (clight_typeof (strip_fn_deref_clight e))).
Proof.
  intro e; unfold strip_fn_deref_clight.
  assert (Ha : Cop.classify_fun (to_ctype (clight_typeof e)) =
               Cop.classify_fun (to_ctype (clight_typeof (strip_fn_addrof_clight e)))).
  { unfold strip_fn_addrof_clight; destruct e; try reflexivity; destruct e; try reflexivity;
    destruct ty0; try reflexivity; destruct ty as [| | | |pt []| | | |]; try reflexivity;
    destruct pt; try reflexivity; destruct (btype_eqb _ _) eqn:Eq;
    [apply btype_eqb_eq in Eq; inv Eq; reflexivity | reflexivity]. }
  rewrite Ha; set (e1 := strip_fn_addrof_clight e).
  destruct e1; try reflexivity; destruct ty as [| | | | | | | |params ret]; try reflexivity.
  destruct (btype_eqb (clight_typeof e1) (BTpointer (BTfunction params ret) false)) eqn:Eq; [|reflexivity].
  apply btype_eqb_eq in Eq; rewrite Eq; reflexivity.
Qed.

Lemma strip_fn_deref_cil_classify_fun : forall e,
  Cop.classify_fun (to_ctype (cil_typeof e)) =
  Cop.classify_fun (to_ctype (cil_typeof (strip_fn_deref_cil e))).
Proof.
  intro e; unfold strip_fn_deref_cil.
  assert (Ha : Cop.classify_fun (to_ctype (cil_typeof e)) =
               Cop.classify_fun (to_ctype (cil_typeof (strip_fn_addrof_cil e)))).
  { unfold strip_fn_addrof_cil; destruct e; try reflexivity; destruct e; try reflexivity;
    destruct ty0; try reflexivity; destruct ty as [| | | |pt []| | | |]; try reflexivity;
    destruct pt; try reflexivity; destruct (btype_eqb _ _) eqn:Eq;
    [apply btype_eqb_eq in Eq; inv Eq; reflexivity | reflexivity]. }
  rewrite Ha; set (e1 := strip_fn_addrof_cil e).
  destruct e1; try reflexivity; destruct ty as [| | | | | | | |params ret]; try reflexivity.
  destruct (btype_eqb (cil_typeof e1) (BTpointer (BTfunction params ret) false)) eqn:Eq; [|reflexivity].
  apply btype_eqb_eq in Eq; rewrite Eq; reflexivity.
Qed.

Lemma strip_fn_deref_clight_call_eval : forall (ge : Clight.genv) eenv le m e vf fd,
  Genv.find_funct ge vf = Some fd ->
  Clight.eval_expr ge eenv le m (to_clight_expr e) vf <->
  Clight.eval_expr ge eenv le m (to_clight_expr (strip_fn_deref_clight e)) vf.
Proof.
  intros ge eenv le m e vf fd Hff; unfold strip_fn_deref_clight.
  rewrite (strip_fn_addrof_clight_eval ge eenv le m e vf).
  set (e1 := strip_fn_addrof_clight e).
  destruct e1; try tauto; destruct ty as [| | | | | | | |params ret]; try tauto.
  destruct (btype_eqb (clight_typeof e1) (BTpointer (BTfunction params ret) false)) eqn:Eq; [|tauto].
  apply btype_eqb_eq in Eq.
  eapply eval_fn_deref_call_equiv; [rewrite to_clight_expr_typeof, Eq; reflexivity | exact Hff].
Qed.

Lemma strip_fn_deref_cil_call_eval : forall (ge : Clight.genv) eenv le m e vf fd,
  Genv.find_funct ge vf = Some fd ->
  Clight.eval_expr ge eenv le m (cil_to_clight_expr e) vf <->
  Clight.eval_expr ge eenv le m (cil_to_clight_expr (strip_fn_deref_cil e)) vf.
Proof.
  intros ge eenv le m e vf fd Hff; unfold strip_fn_deref_cil.
  rewrite (strip_fn_addrof_cil_eval ge eenv le m e vf).
  set (e1 := strip_fn_addrof_cil e).
  destruct e1; try tauto; destruct ty as [| | | | | | | |params ret]; try tauto.
  destruct (btype_eqb (cil_typeof e1) (BTpointer (BTfunction params ret) false)) eqn:Eq; [|tauto].
  apply btype_eqb_eq in Eq.
  eapply eval_fn_deref_call_equiv; [rewrite cil_to_clight_expr_typeof, Eq; reflexivity | exact Hff].
Qed.

Lemma eval_exprlist_tierb_clight_norm : forall ge eenv le m pts args vargs,
  length pts = length args ->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr args) (map to_ctype pts) vargs <->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr (norm_call_args_tierb_clight pts args)) (map to_ctype pts) vargs.
Proof.
  intros ge eenv le m pts; induction pts as [|pt ptl IH]; intros [|a atl] vargs Hlen; simpl in *; try discriminate.
  - split; intro H; inv H; constructor.
  - split; intro H; inv H.
    + lazymatch goal with
      | Hev : Clight.eval_expr _ _ _ _ _ ?v1, Hc : Cop.sem_cast ?v1 _ _ _ = Some ?v2, Htl : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
          destruct (proj1 (retarget_bare_null_fn_clight_cast_equiv ge eenv le m pt (norm_expr_tierb_clight a) v2)) as [v1' [Hev' Hc']];
          [ exists v1; split; [apply (proj1 (proj1 (norm_expr_tierb_clight_sound ge eenv le m a) v1)); exact Hev
                              | rewrite to_clight_expr_typeof in Hc; rewrite norm_expr_tierb_clight_typeof; exact Hc]
          | econstructor; [exact Hev' | rewrite to_clight_expr_typeof; exact Hc' | apply (proj1 (IH atl _ ltac:(lia))); exact Htl] ]
      end.
    + lazymatch goal with
      | Hev : Clight.eval_expr _ _ _ _ _ ?v1, Hc : Cop.sem_cast ?v1 _ _ _ = Some ?v2, Htl : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
          destruct (proj2 (retarget_bare_null_fn_clight_cast_equiv ge eenv le m pt (norm_expr_tierb_clight a) v2)) as [v1' [Hev' Hc']];
          [ exists v1; split; [exact Hev | rewrite to_clight_expr_typeof in Hc; exact Hc]
          | econstructor; [apply (proj2 (proj1 (norm_expr_tierb_clight_sound ge eenv le m a) v1')); exact Hev'
                          | rewrite to_clight_expr_typeof, <- norm_expr_tierb_clight_typeof; exact Hc'
                          | apply (proj2 (IH atl _ ltac:(lia))); exact Htl] ]
      end.
Qed.

Lemma eval_exprlist_tierb_cil_norm : forall ge eenv le m pts args vargs,
  length pts = length args ->
  Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr args) (map to_ctype pts) vargs <->
  Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr (norm_call_args_tierb_cil pts args)) (map to_ctype pts) vargs.
Proof.
  intros ge eenv le m pts; induction pts as [|pt ptl IH]; intros [|a atl] vargs Hlen; simpl in *; try discriminate.
  - split; intro H; inv H; constructor.
  - split; intro H; inv H.
    + lazymatch goal with
      | Hev : Clight.eval_expr _ _ _ _ _ ?v1, Hc : Cop.sem_cast ?v1 _ _ _ = Some ?v2, Htl : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
          destruct (proj1 (retarget_bare_null_fn_cil_cast_equiv ge eenv le m pt (norm_expr_tierb_cil a) v2)) as [v1' [Hev' Hc']];
          [ exists v1; split; [apply (proj1 (proj1 (norm_expr_tierb_cil_sound ge eenv le m a) v1)); exact Hev
                              | rewrite cil_to_clight_expr_typeof in Hc; rewrite norm_expr_tierb_cil_typeof; exact Hc]
          | econstructor; [exact Hev' | rewrite cil_to_clight_expr_typeof; exact Hc' | apply (proj1 (IH atl _ ltac:(lia))); exact Htl] ]
      end.
    + lazymatch goal with
      | Hev : Clight.eval_expr _ _ _ _ _ ?v1, Hc : Cop.sem_cast ?v1 _ _ _ = Some ?v2, Htl : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
          destruct (proj2 (retarget_bare_null_fn_cil_cast_equiv ge eenv le m pt (norm_expr_tierb_cil a) v2)) as [v1' [Hev' Hc']];
          [ exists v1; split; [exact Hev | rewrite cil_to_clight_expr_typeof in Hc; exact Hc]
          | econstructor; [apply (proj2 (proj1 (norm_expr_tierb_cil_sound ge eenv le m a) v1')); exact Hev'
                          | rewrite cil_to_clight_expr_typeof, <- norm_expr_tierb_cil_typeof; exact Hc'
                          | apply (proj2 (IH atl _ ltac:(lia))); exact Htl] ]
      end.
Qed.

Lemma eval_exprlist_tierb_clight_map : forall ge eenv le m args tys vargs,
  Clight.eval_exprlist ge eenv le m (map to_clight_expr args) tys vargs <->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr (map norm_expr_tierb_clight args)) tys vargs.
Proof.
  intros; apply eval_exprlist_map_equiv; intro x; split;
    [rewrite !to_clight_expr_typeof, norm_expr_tierb_clight_typeof; reflexivity | apply (proj1 (norm_expr_tierb_clight_sound ge eenv le m x))].
Qed.

Lemma eval_exprlist_tierb_cil_map : forall ge eenv le m args tys vargs,
  Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr args) tys vargs <->
  Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr (map norm_expr_tierb_cil args)) tys vargs.
Proof.
  intros; apply eval_exprlist_map_equiv; intro x; split;
    [rewrite !cil_to_clight_expr_typeof, norm_expr_tierb_cil_typeof; reflexivity | apply (proj1 (norm_expr_tierb_cil_sound ge eenv le m x))].
Qed.

Theorem norm_stmt_tierb_expr_clight_sound : forall fe ge e ret_ty s,
  stmt_ret_equiv fe ge e ret_ty (to_clight_stmt s) (to_clight_stmt (norm_stmt_tierb_expr_clight ret_ty s)).
Proof.
  intros fe ge e ret_ty s; induction s using clight_stmt_ind_full; simpl; try apply stmt_ret_equiv_refl.
  - split; apply stmt_ret_refines_Sassign;
      try (rewrite !to_clight_expr_typeof, norm_expr_tierb_clight_typeof; reflexivity);
      try (intros le m loc ofs bf; apply (proj2 (norm_expr_tierb_clight_sound ge e le m l)));
      intros le m v [v1 [Hev Hc]].
    + rewrite !to_clight_expr_typeof; apply (proj1 (retarget_bare_null_fn_clight_cast_equiv ge e le m (clight_typeof (norm_expr_tierb_clight l)) (norm_expr_tierb_clight r) v));
      exists v1; split; [apply (proj1 (proj1 (norm_expr_tierb_clight_sound ge e le m r) v1)); exact Hev | rewrite !to_clight_expr_typeof, !norm_expr_tierb_clight_typeof in *; exact Hc].
    + rewrite !to_clight_expr_typeof in Hc; destruct (proj2 (retarget_bare_null_fn_clight_cast_equiv ge e le m (clight_typeof (norm_expr_tierb_clight l)) (norm_expr_tierb_clight r) v) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']];
      exists v1'; split; [apply (proj2 (proj1 (norm_expr_tierb_clight_sound ge e le m r) v1')); exact Hev' | rewrite !to_clight_expr_typeof, !norm_expr_tierb_clight_typeof in *; exact Hc'].
  - split; apply stmt_ret_refines_Sset; intros le m v; apply (proj1 (norm_expr_tierb_clight_sound ge e le m r)).
  - split; intros le m tr le' m' out Hexec _; inv Hexec; exists Out_normal; split; try exact I;
      lazymatch goal with Hcf : Cop.classify_fun _ = _, Hvf : Clight.eval_expr _ _ _ _ _ ?vf, Hel : Clight.eval_exprlist _ _ _ _ _ _ _, Hff : Genv.find_funct _ ?vf = Some ?fd |- _ =>
        rewrite !to_clight_expr_typeof in Hcf;
        assert (Hcf' : Cop.classify_fun (to_ctype (clight_typeof (strip_fn_deref_clight (norm_expr_tierb_clight f)))) = Cop.classify_fun (to_ctype (clight_typeof f)))
          by (rewrite <- strip_fn_deref_clight_classify_fun, norm_expr_tierb_clight_typeof; reflexivity);
        eapply ClightBigstep.exec_Scall;
          [ rewrite to_clight_expr_typeof; first [rewrite Hcf'; exact Hcf | rewrite <- Hcf'; exact Hcf]
          | first [ apply (proj1 (strip_fn_deref_clight_call_eval ge e le m _ vf fd Hff)), (proj1 (proj1 (norm_expr_tierb_clight_sound ge e le m f) vf)); exact Hvf
                  | apply (proj2 (proj1 (norm_expr_tierb_clight_sound ge e le m f) vf)), (proj2 (strip_fn_deref_clight_call_eval ge e le m _ vf fd Hff)); exact Hvf ]
          | first
              [ assert (Hcf2 : Cop.classify_fun (to_ctype (clight_typeof (strip_fn_deref_clight (norm_expr_tierb_clight f)))) = Cop.fun_case_f tyargs tyres cconv) by (rewrite Hcf'; exact Hcf);
                destruct (classify_fun_param_tys _ _ _ _ Hcf2) as [pts [Hpts Htyargs]];
                assert (Hlen : length pts = length args) by (pose proof (eval_exprlist_length _ _ _ _ _ _ _ Hel) as Hl; rewrite Htyargs, !length_map in Hl; exact Hl);
                rewrite Hpts, (proj2 (Nat.eqb_eq _ _) Hlen), Htyargs; apply (proj1 (eval_exprlist_tierb_clight_norm _ _ _ _ _ _ _ Hlen)); rewrite <- Htyargs; exact Hel
              | destruct (classify_fun_param_tys _ _ _ _ Hcf) as [pts [Hpts Htyargs]];
                rewrite Hpts in Hel; destruct (Nat.eqb (length pts) (length args)) eqn:Elen;
                [ apply Nat.eqb_eq in Elen; rewrite Htyargs in *; apply (proj2 (eval_exprlist_tierb_clight_norm _ _ _ _ _ _ _ Elen)); exact Hel
                | apply (proj2 (eval_exprlist_tierb_clight_map _ _ _ _ _ _ _)); exact Hel ] ]
          | exact Hff | eassumption | eassumption ] end.
  - split; apply stmt_ret_refines_Sbuiltin; intros le m vargs;
      change (to_clight_expr (norm_expr_tierb_clight a) :: nil) with (map to_clight_expr (map norm_expr_tierb_clight (a :: nil)));
      change (to_clight_expr a :: nil) with (map to_clight_expr (a :: nil));
      [apply (proj1 (eval_exprlist_tierb_clight_map _ _ _ _ _ _ _)) | apply (proj2 (eval_exprlist_tierb_clight_map _ _ _ _ _ _ _))].
  - split; apply stmt_ret_refines_Sbuiltin; intros le m vargs;
      change (to_clight_expr (norm_expr_tierb_clight a) :: to_clight_expr (norm_expr_tierb_clight r) :: nil) with (map to_clight_expr (map norm_expr_tierb_clight (a :: r :: nil)));
      change (to_clight_expr a :: to_clight_expr r :: nil) with (map to_clight_expr (a :: r :: nil));
      [apply (proj1 (eval_exprlist_tierb_clight_map _ _ _ _ _ _ _)) | apply (proj2 (eval_exprlist_tierb_clight_map _ _ _ _ _ _ _))].
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sseq; assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sif; try (rewrite !to_clight_expr_typeof, norm_expr_tierb_clight_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_tierb_clight_sound ge e le m c))); assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sloop; assumption end.
  - match goal with Hca : clight_cases_all _ cases |- _ => split; apply stmt_ret_refines_Sswitch; try (rewrite !to_clight_expr_typeof, norm_expr_tierb_clight_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_tierb_clight_sound ge e le m c)));
      induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hf | apply IHc; exact Htl] | exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - destruct oe as [a|]; [|apply stmt_ret_equiv_refl]; split; apply stmt_ret_refines_Sreturn; intros le m v [v1 [Hev Hc]].
    + rewrite !to_clight_expr_typeof; apply (proj1 (retarget_bare_null_fn_clight_cast_equiv ge e le m ret_ty (norm_expr_tierb_clight a) v));
      exists v1; split; [apply (proj1 (proj1 (norm_expr_tierb_clight_sound ge e le m a) v1)); exact Hev | rewrite !to_clight_expr_typeof, norm_expr_tierb_clight_typeof in *; exact Hc].
    + rewrite !to_clight_expr_typeof in Hc; destruct (proj2 (retarget_bare_null_fn_clight_cast_equiv ge e le m ret_ty (norm_expr_tierb_clight a) v) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']];
      exists v1'; split; [apply (proj2 (proj1 (norm_expr_tierb_clight_sound ge e le m a) v1')); exact Hev' | rewrite !to_clight_expr_typeof, norm_expr_tierb_clight_typeof in *; exact Hc'].
  - split; intros le m tr le' m' out Hx _; inv Hx.
Qed.

Theorem norm_stmt_tierb_expr_cil_sound : forall fe ge e ret_ty s,
  stmt_ret_equiv fe ge e ret_ty (cil_to_clight_stmt s) (cil_to_clight_stmt (norm_stmt_tierb_expr_cil ret_ty s)).
Proof.
  intros fe ge e ret_ty s; induction s using cil_stmt_ind_full; simpl; try apply stmt_ret_equiv_refl.
  - assert (Hlv_ty : cil_typeof (cil_lval_to_expr lv) = cil_lval_typeof lv) by (destruct lv; reflexivity).
    assert (Hlv_ty' : cil_typeof (cil_lval_to_expr (norm_lval_tierb_cil lv)) = cil_lval_typeof (norm_lval_tierb_cil lv)) by (destruct lv; reflexivity).
    assert (Hlv_eq : cil_lval_typeof (norm_lval_tierb_cil lv) = cil_lval_typeof lv) by (destruct lv; reflexivity).
    split; apply stmt_ret_refines_Sassign;
      try (rewrite !cil_to_clight_expr_typeof, Hlv_ty, Hlv_ty', Hlv_eq; reflexivity);
      try (intros le m loc ofs bf; rewrite norm_lval_tierb_cil_to_expr; apply (proj2 (norm_expr_tierb_cil_sound ge e le m (cil_lval_to_expr lv))));
      intros le m v [v1 [Hev Hc]].
    + rewrite !cil_to_clight_expr_typeof, Hlv_ty'; apply (proj1 (retarget_bare_null_fn_cil_cast_equiv ge e le m (cil_lval_typeof (norm_lval_tierb_cil lv)) (norm_expr_tierb_cil r) v));
      exists v1; split; [apply (proj1 (proj1 (norm_expr_tierb_cil_sound ge e le m r) v1)); exact Hev | rewrite !cil_to_clight_expr_typeof, norm_expr_tierb_cil_typeof, Hlv_ty, Hlv_eq in *; exact Hc].
    + rewrite !cil_to_clight_expr_typeof, Hlv_ty' in Hc; destruct (proj2 (retarget_bare_null_fn_cil_cast_equiv ge e le m (cil_lval_typeof (norm_lval_tierb_cil lv)) (norm_expr_tierb_cil r) v) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']];
      exists v1'; split; [apply (proj2 (proj1 (norm_expr_tierb_cil_sound ge e le m r) v1')); exact Hev' | rewrite !cil_to_clight_expr_typeof, norm_expr_tierb_cil_typeof, Hlv_ty, Hlv_eq in *; exact Hc'].
  - split; apply stmt_ret_refines_Sset; intros le m v; apply (proj1 (norm_expr_tierb_cil_sound ge e le m r)).
  - split; intros le m tr le' m' out Hexec _; inv Hexec; exists Out_normal; split; try exact I;
      lazymatch goal with Hcf : Cop.classify_fun _ = _, Hvf : Clight.eval_expr _ _ _ _ _ ?vf, Hel : Clight.eval_exprlist _ _ _ _ _ _ _, Hff : Genv.find_funct _ ?vf = Some ?fd |- _ =>
        rewrite !cil_to_clight_expr_typeof in Hcf;
        assert (Hcf' : Cop.classify_fun (to_ctype (cil_typeof (strip_fn_deref_cil (norm_expr_tierb_cil f)))) = Cop.classify_fun (to_ctype (cil_typeof f)))
          by (rewrite <- strip_fn_deref_cil_classify_fun, norm_expr_tierb_cil_typeof; reflexivity);
        eapply ClightBigstep.exec_Scall;
          [ rewrite cil_to_clight_expr_typeof; first [rewrite Hcf'; exact Hcf | rewrite <- Hcf'; exact Hcf]
          | first [ apply (proj1 (strip_fn_deref_cil_call_eval ge e le m _ vf fd Hff)), (proj1 (proj1 (norm_expr_tierb_cil_sound ge e le m f) vf)); exact Hvf
                  | apply (proj2 (proj1 (norm_expr_tierb_cil_sound ge e le m f) vf)), (proj2 (strip_fn_deref_cil_call_eval ge e le m _ vf fd Hff)); exact Hvf ]
          | first
              [ assert (Hcf2 : Cop.classify_fun (to_ctype (cil_typeof (strip_fn_deref_cil (norm_expr_tierb_cil f)))) = Cop.fun_case_f tyargs tyres cconv) by (rewrite Hcf'; exact Hcf);
                destruct (classify_fun_param_tys _ _ _ _ Hcf2) as [pts [Hpts Htyargs]];
                assert (Hlen : length pts = length args) by (pose proof (eval_exprlist_length _ _ _ _ _ _ _ Hel) as Hl; rewrite Htyargs, !length_map in Hl; exact Hl);
                rewrite Hpts, (proj2 (Nat.eqb_eq _ _) Hlen), Htyargs; apply (proj1 (eval_exprlist_tierb_cil_norm _ _ _ _ _ _ _ Hlen)); rewrite <- Htyargs; exact Hel
              | destruct (classify_fun_param_tys _ _ _ _ Hcf) as [pts [Hpts Htyargs]];
                rewrite Hpts in Hel; destruct (Nat.eqb (length pts) (length args)) eqn:Elen;
                [ apply Nat.eqb_eq in Elen; rewrite Htyargs in *; apply (proj2 (eval_exprlist_tierb_cil_norm _ _ _ _ _ _ _ Elen)); exact Hel
                | apply (proj2 (eval_exprlist_tierb_cil_map _ _ _ _ _ _ _)); exact Hel ] ]
          | exact Hff | eassumption | eassumption ] end.
  - split; apply stmt_ret_refines_Sbuiltin; intros le m vargs;
      change (cil_to_clight_expr (norm_expr_tierb_cil a) :: nil) with (map cil_to_clight_expr (map norm_expr_tierb_cil (a :: nil)));
      change (cil_to_clight_expr a :: nil) with (map cil_to_clight_expr (a :: nil));
      [apply (proj1 (eval_exprlist_tierb_cil_map _ _ _ _ _ _ _)) | apply (proj2 (eval_exprlist_tierb_cil_map _ _ _ _ _ _ _))].
  - split; apply stmt_ret_refines_Sbuiltin; intros le m vargs;
      change (cil_to_clight_expr (norm_expr_tierb_cil a) :: cil_to_clight_expr (norm_expr_tierb_cil r) :: nil) with (map cil_to_clight_expr (map norm_expr_tierb_cil (a :: r :: nil)));
      change (cil_to_clight_expr a :: cil_to_clight_expr r :: nil) with (map cil_to_clight_expr (a :: r :: nil));
      [apply (proj1 (eval_exprlist_tierb_cil_map _ _ _ _ _ _ _)) | apply (proj2 (eval_exprlist_tierb_cil_map _ _ _ _ _ _ _))].
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sseq; assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sif; try (rewrite !cil_to_clight_expr_typeof, norm_expr_tierb_cil_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_tierb_cil_sound ge e le m c))); assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sloop; assumption end.
  - match goal with Hca : cil_cases_all _ cases |- _ => split; apply stmt_ret_refines_Sswitch; try (rewrite !cil_to_clight_expr_typeof, norm_expr_tierb_cil_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_tierb_cil_sound ge e le m c)));
      induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hf | apply IHc; exact Htl] | exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - destruct oe as [a|]; [|apply stmt_ret_equiv_refl]; split; apply stmt_ret_refines_Sreturn; intros le m v [v1 [Hev Hc]].
    + rewrite !cil_to_clight_expr_typeof; apply (proj1 (retarget_bare_null_fn_cil_cast_equiv ge e le m ret_ty (norm_expr_tierb_cil a) v));
      exists v1; split; [apply (proj1 (proj1 (norm_expr_tierb_cil_sound ge e le m a) v1)); exact Hev | rewrite !cil_to_clight_expr_typeof, norm_expr_tierb_cil_typeof in *; exact Hc].
    + rewrite !cil_to_clight_expr_typeof in Hc; destruct (proj2 (retarget_bare_null_fn_cil_cast_equiv ge e le m ret_ty (norm_expr_tierb_cil a) v) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']];
      exists v1'; split; [apply (proj2 (proj1 (norm_expr_tierb_cil_sound ge e le m a) v1')); exact Hev' | rewrite !cil_to_clight_expr_typeof, norm_expr_tierb_cil_typeof in *; exact Hc'].
  - split; intros le m tr le' m' out Hx _; inv Hx.
Qed.

(* ========================================================================= *)
(* 7. Soundness proofs for Pass T2 (void* call-return retyping)              *)
(* ========================================================================= *)

Lemma sem_cast_voidptr_compat : forall v t1 t2 dst m,
  is_voidptr_compat t1 t2 = true ->
  Cop.sem_cast v (to_ctype t1) dst m = Cop.sem_cast v (to_ctype t2) dst m.
Proof.
  intros v t1 t2 dst m H; destruct t1 as [| | | |p1 []| | | |]; destruct t2 as [| | | |p2 []| | | |];
    simpl in H; try destruct p1; try destruct p2; try discriminate; destruct dst; reflexivity.
Qed.

Lemma retype_call_use_cil_sound : forall fe ge e ret_ty tid fn_ret s,
  stmt_ret_equiv fe ge e ret_ty (cil_to_clight_stmt s) (cil_to_clight_stmt (retype_call_use_cil ret_ty tid fn_ret s)).
Proof.
  intros fe ge e ret_ty tid fn_ret s; unfold retype_call_use_cil.
  destruct s as [|lv rhs| | | | | | | | | | |oe| | | |]; try apply stmt_ret_equiv_refl.
  - destruct rhs; try apply stmt_ret_equiv_refl.
    destruct (Z.eqb tid0 tid && btype_eqb (cil_lval_typeof lv) ty && is_voidptr_compat fn_ret ty) eqn:Hg; [|apply stmt_ret_equiv_refl].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[_ _] Hvc].
    split; apply stmt_ret_refines_Sassign; try reflexivity; try (intros; tauto); intros le m v [v1 [Hev Hc]];
      inv_eval Hev; exists v1; split; try (constructor; assumption);
      simpl in *; [rewrite (sem_cast_voidptr_compat _ _ _ _ _ Hvc) | rewrite <- (sem_cast_voidptr_compat _ _ _ _ _ Hvc)]; exact Hc.
  - destruct oe as [e1|]; try apply stmt_ret_equiv_refl; destruct e1; try apply stmt_ret_equiv_refl.
    destruct (Z.eqb tid0 tid && btype_eqb ret_ty ty && is_voidptr_compat fn_ret ty) eqn:Hg; [|apply stmt_ret_equiv_refl].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[_ _] Hvc].
    split; apply stmt_ret_refines_Sreturn; intros le m v [v1 [Hev Hc]];
      inv_eval Hev; exists v1; split; try (constructor; assumption);
      simpl in *; [rewrite (sem_cast_voidptr_compat _ _ _ _ _ Hvc) | rewrite <- (sem_cast_voidptr_compat _ _ _ _ _ Hvc)]; exact Hc.
Qed.

Lemma outcome_ret_equiv_trans : forall ret_ty m o1 o2 o3,
  outcome_ret_equiv ret_ty m o1 o2 ->
  outcome_ret_equiv ret_ty m o2 o3 ->
  outcome_ret_equiv ret_ty m o1 o3.
Proof.
  intros ret_ty m [| | |[[? ?]|]] [| | |[[? ?]|]] [| | |[[? ?]|]] H1 H2; simpl in *; try congruence; try exact I; try contradiction; intro vres; rewrite H1, H2; tauto.
Qed.

Theorem norm_voidptr_call_cil_sound : forall fe ge e ret_ty s,
  stmt_ret_equiv fe ge e ret_ty (cil_to_clight_stmt s) (cil_to_clight_stmt (norm_voidptr_call_cil ret_ty s)).
Proof.
  intros fe ge e ret_ty s; induction s using cil_stmt_ind_full; simpl; try apply stmt_ret_equiv_refl.
  - destruct s1 as [| | |ret fn args| | | | | | | | | | | | |];
      try (destruct IHs1, IHs2; split; apply stmt_ret_refines_Sseq; assumption).
    destruct ret as [tid|];
      try (destruct IHs1, IHs2; split; apply stmt_ret_refines_Sseq; assumption).
    destruct (ret_ty_of_fn_btype (cil_typeof fn)) as [fn_ret|];
      try (destruct IHs1, IHs2; split; apply stmt_ret_refines_Sseq; assumption).
    assert (Hret_rest : stmt_ret_equiv fe ge e ret_ty
      (cil_to_clight_stmt (norm_voidptr_call_cil ret_ty s2))
      (cil_to_clight_stmt (match norm_voidptr_call_cil ret_ty s2 with
         | CSSeq h tl => CSSeq (retype_call_use_cil ret_ty tid fn_ret h) tl
         | _ => retype_call_use_cil ret_ty tid fn_ret (norm_voidptr_call_cil ret_ty s2) end))).
    { destruct (norm_voidptr_call_cil ret_ty s2) as [| | | | | |h tl| | | | | | | | | |]; try apply retype_call_use_cil_sound.
      pose proof (retype_call_use_cil_sound fe ge e ret_ty tid fn_ret h) as [Hf Hb].
      split; apply stmt_ret_refines_Sseq; try exact Hf; try exact Hb; apply stmt_ret_equiv_refl. }
    destruct IHs2 as [H2f H2b], Hret_rest as [Hrf Hrb].
    split; apply stmt_ret_refines_Sseq; try apply stmt_ret_equiv_refl;
      intros le m tr le' m' out Hx Hok.
    + destruct (H2f _ _ _ _ _ _ Hx Hok) as [out1 [He1 Ho1]].
      assert (Hok1 : outcome_cast_ok ret_ty m' out1).
      { destruct out, out1; simpl in *; try exact I; try contradiction;
        destruct o as [[? ?]|], o0 as [[? ?]|]; simpl in *; try exact I; try contradiction;
        destruct Hok as [vres Hvres]; exists vres; apply (proj1 (Ho1 vres)); exact Hvres. }
      destruct (Hrf _ _ _ _ _ _ He1 Hok1) as [out2 [He2 Ho2]].
      exists out2; split; [exact He2 | eapply outcome_ret_equiv_trans; eassumption].
    + destruct (Hrb _ _ _ _ _ _ Hx Hok) as [out1 [He1 Ho1]].
      assert (Hok1 : outcome_cast_ok ret_ty m' out1).
      { destruct out, out1; simpl in *; try exact I; try contradiction;
        destruct o as [[? ?]|], o0 as [[? ?]|]; simpl in *; try exact I; try contradiction;
        destruct Hok as [vres Hvres]; exists vres; apply (proj1 (Ho1 vres)); exact Hvres. }
      destruct (H2b _ _ _ _ _ _ He1 Hok1) as [out2 [He2 Ho2]].
      exists out2; split; [exact He2 | eapply outcome_ret_equiv_trans; eassumption].
  - destruct IHs1, IHs2; split; apply stmt_ret_refines_Sif; try reflexivity; try (intros; tauto); assumption.
  - destruct IHs1, IHs2; split; apply stmt_ret_refines_Sloop; assumption.
  - match goal with Hca : cil_cases_all _ cases |- _ => split; apply stmt_ret_refines_Sswitch; try reflexivity; try (intros; tauto);
      induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hf | apply IHc; exact Htl] | exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - split; intros le m tr le' m' out Hx _; inv Hx.
Qed.
(* ========================================================================= *)
(* 8. Soundness proof for Pass T5 (trailing void KSReturn None stripping)    *)
(* ========================================================================= *)

Lemma drop_trailing_void_ret_clight_bwd : forall fe ge e s le m t le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (drop_trailing_void_ret_clight s)) t le' m' out ->
  exists out',
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) t le' m' out' /\
    void_outcome_rel out' out.
Proof.
  intros fe ge e s; induction s as [| | | | | | sa IHa sb IHb | | | | | | oe | | |];
    intros le m t le' m' out Hexec;
    try (exists out; split; [exact Hexec | left; reflexivity]).
  - simpl in Hexec; destruct (drop_trailing_void_ret_clight sb) eqn:Edb;
      [ destruct (IHb le' m' E0 le' m' Out_normal (ClightBigstep.exec_Sskip _ _ _ _ _)) as [out' [Hb' Hrel]];
        destruct out as [| | |o];
          try (eexists; split; [apply ClightBigstep.exec_Sseq_2; [exact Hexec | discriminate] | left; reflexivity]);
          exists out'; split; [rewrite <- (E0_right t); eapply ClightBigstep.exec_Sseq_1; [exact Hexec | exact Hb'] | exact Hrel]
      | .. ];
      (inv Hexec;
        [ lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt sa) _ _ _ Out_normal,
            H2 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ out |- _ =>
            destruct (IHb _ _ _ _ _ _ H2) as [out' [Hb' Hrel]];
            exists out'; split; [eapply ClightBigstep.exec_Sseq_1; [exact H1 | exact Hb'] | exact Hrel] end
        | exists out; split; [apply ClightBigstep.exec_Sseq_2; assumption | left; reflexivity] ]).
  - destruct oe as [re|]; [exists out; split; [exact Hexec | left; reflexivity]|].
    simpl in Hexec; inv Hexec; exists (Out_return None); split; [constructor | right; split; reflexivity].
Qed.

Theorem norm_strip_trailing_void_return_clight_sound : forall fe ge e ret_ty s le m t le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_strip_trailing_void_return_clight ret_ty s)) t le' m' out ->
  exists out',
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) t le' m' out' /\
    (forall vres m0,
       ClightBigstep.outcome_result_value out (to_ctype ret_ty) vres m0 <->
       ClightBigstep.outcome_result_value out' (to_ctype ret_ty) vres m0).
Proof.
  intros fe ge e ret_ty s le m t le' m' out Hexec.
  destruct ret_ty; simpl in Hexec; try (exists out; split; [exact Hexec | intros; tauto]).
  destruct (drop_trailing_void_ret_clight_bwd fe ge e s le m t le' m' out Hexec) as [out' [Hx Hrel]].
  exists out'; split; [exact Hx | intros vres m0; symmetry; apply void_outcome_rel_result_value; exact Hrel].
Qed.
