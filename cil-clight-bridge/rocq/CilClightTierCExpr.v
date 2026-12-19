(** * CilClightTierCExpr: Extractable Tier C expression and type normalizers
      for Frama-C CIL and CompCert 3.18 Clight (Clusters C1 & C5).

    Implements five pure, total, extractable normalizer families:
      1. Symmetric CIL `arr + 0` / `(T* )arr + 0` strip (`norm_tierc_arr_add0_cil`);
      2. SSA temp-register outer volatile strip, vol-ptr NULL retargeting,
         and single-use pure cast-temp inlining into `KSVolatileStore`
         (`norm_tierc_vol_temp_cil`, `norm_tierc_vol_temp_clight`,
          `norm_tierc_vstore_inline_clight`);
      3. Narrow-int unary negation alignment (`norm_tierc_narrow_neg_cil`,
         `norm_tierc_narrow_neg_clight`);
      4. `_Bool` assignment `!= 0` strip, narrow `u8`/`u16` post-inc/dec,
         and short-circuit `Cast(bool -> s32)` strip
         (`norm_tierc_bool_assign_cil`, `norm_tierc_postdec_clight`,
          `norm_tierc_bool_cast_clight`);
      5. Bit-exact IEEE-754 negated zero float fold (`norm_tierc_neg_zero_clight`).

    All definitions are strictly computational (zero Prop leakage, zero Flocq/R,
    zero Obj.magic / assert false / mutable refs) and proved sound in
    `ValidatorTierCExprSound.v`. *)

From Stdlib Require Import ZArith Bool List.
From compcert.common Require Import AST.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep CilClightShortCircuit CilClightPostInc
  CilClightNormalize CilClightExprNorm CilClightTierBNorm
  CilClightNestedSc CilClightTierBPolish CilClightTierBPolish2.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 0. Shared pure predicates and generic dead-temp-pair rewriter             *)
(* ========================================================================= *)

Definition tierc_strip_outer_vol (t : btype) : btype :=
  CilBridgeTypes.btype_strip_volatile t.

Definition tierc_is_nonvol_scalar (t : btype) : bool :=
  match t with
  | BTint _ _ false | BTlong _ false | BTfloat _ false | BTpointer _ false => true
  | _ => false
  end.

Definition tierc_is_int_or_long_nv (t : btype) : bool :=
  match t with
  | BTint _ _ false | BTlong _ false => true
  | _ => false
  end.

Definition tierc_is_narrow_signed_nv (t : btype) : bool :=
  match t with
  | BTint BI8 BSigned false | BTint BI16 BSigned false => true
  | _ => false
  end.

Definition tierc_is_zero_int_cil (e : cil_expr) : bool :=
  match e with
  | CEConstInt v (BTint _ _ false) | CEConstLong v (BTlong _ false) => Z.eqb v 0
  | _ => false
  end.

Definition tierc_is_zero_int_clight (e : clight_expr) : bool :=
  match e with
  | KEConstInt v (BTint _ _ false) | KEConstLong v (BTlong _ false) => Z.eqb v 0
  | _ => false
  end.

Definition tierc_is_null_zero_or_ptr_cil (e : cil_expr) : bool :=
  tierc_is_zero_int_cil e ||
  match e with
  | CECast z (BTpointer _ false) => tierc_is_zero_int_cil z
  | _ => false
  end.

Definition tierc_is_null_zero_or_ptr_clight (e : clight_expr) : bool :=
  tierc_is_zero_int_clight e ||
  match e with
  | KECast z (BTpointer _ false) => tierc_is_zero_int_clight z
  | _ => false
  end.

(* Allows NULL retargeting against BTpointer pt _ (including volatile pointer
   registers) while keeping the pointee type pt and its volatility untouched. *)
Definition tierc_ptr_target_of_btype (t : btype) : option btype :=
  match t with
  | BTpointer pt _ | BTarray pt _ _ => Some (BTpointer pt false)
  | _ => None
  end.

Definition tierc_retarget_null_cil (dst_ty : btype) (e : cil_expr) : cil_expr :=
  match dst_ty with
  | BTpointer pt _ =>
      if tierc_is_null_zero_or_ptr_cil e then
        CECast (CEConstInt 0 (BTint BI32 BSigned false)) (BTpointer pt false)
      else e
  | _ => e
  end.

Definition tierc_retarget_null_clight (dst_ty : btype) (e : clight_expr) : clight_expr :=
  match dst_ty with
  | BTpointer pt _ =>
      if tierc_is_null_zero_or_ptr_clight e then
        KECast (KEConstInt 0 (BTint BI32 BSigned false)) (BTpointer pt false)
      else e
  | _ => e
  end.

Definition tierc_strip_implicit_cast_cil (dst_ty : btype) (e : cil_expr) : cil_expr :=
  let e1 := tierc_retarget_null_cil dst_ty e in
  let dst_nv := tierc_strip_outer_vol dst_ty in
  if tierc_is_nonvol_scalar dst_nv then
    match e1 with
    | CECast inner t_cast =>
        if btype_eqb (tierc_strip_outer_vol t_cast) dst_nv &&
           negb (is_int_const_cil inner) then
          inner
        else e1
    | _ => e1
    end
  else e1.

Definition tierc_strip_implicit_cast_clight (dst_ty : btype) (e : clight_expr) : clight_expr :=
  let e1 := tierc_retarget_null_clight dst_ty e in
  let dst_nv := tierc_strip_outer_vol dst_ty in
  if tierc_is_nonvol_scalar dst_nv then
    match e1 with
    | KECast inner t_cast =>
        if btype_eqb (tierc_strip_outer_vol t_cast) dst_nv &&
           negb (is_int_const_clight inner) then
          inner
        else e1
    | _ => e1
    end
  else e1.

Definition tierc_is_ksseq (s : clight_stmt) : option (clight_stmt * clight_stmt) :=
  match s with
  | KSSeq a b => Some (a, b)
  | _ => None
  end.

Definition tierc_dead_pair_seq_direct
  (rw : clight_stmt -> clight_stmt -> option (ident * clight_stmt))
  (a b : clight_stmt) : option (clight_stmt * list ident) :=
  match tierc_is_ksseq b with
  | Some (b1, b2) =>
      match rw a b1 with
      | Some (tid, merged) =>
          if negb (sc_stmt_reads_id tid b2) then Some (KSSeq merged b2, [tid])
          else None
      | None => None
      end
  | None =>
      match rw a b with
      | Some (tid, merged) => Some (merged, [tid])
      | None => None
      end
  end.

Fixpoint tierc_dead_pair_aux
  (rw : clight_stmt -> clight_stmt -> option (ident * clight_stmt))
  (s : clight_stmt) : clight_stmt * list ident :=
  match s with
  | KSSeq a b =>
      let '(a1, ea) := tierc_dead_pair_aux rw a in
      let '(b1, eb) := tierc_dead_pair_aux rw b in
      let direct :=
        match ea, eb with
        | nil, nil => tierc_dead_pair_seq_direct rw a b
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
      let '(t1, et) := tierc_dead_pair_aux rw t in
      let '(f1, ef) := tierc_dead_pair_aux rw f in
      if ids_disjoint_expr et c && ids_disjoint_stmt et f1 &&
         ids_disjoint_expr ef c && ids_disjoint_stmt ef t1 then (KSIf c t1 f1, et ++ ef)
      else if ids_disjoint_expr et c && ids_disjoint_stmt et f then (KSIf c t1 f, et)
      else if ids_disjoint_expr ef c && ids_disjoint_stmt ef t then (KSIf c t f1, ef)
      else (KSIf c t f, nil)
  | KSLoop b inc =>
      let '(b1, eb) := tierc_dead_pair_aux rw b in
      let '(inc1, einc) := tierc_dead_pair_aux rw inc in
      if ids_disjoint_stmt eb inc1 && ids_disjoint_stmt einc b1 then (KSLoop b1 inc1, eb ++ einc)
      else if ids_disjoint_stmt eb inc then (KSLoop b1 inc, eb)
      else if ids_disjoint_stmt einc b then (KSLoop b inc1, einc)
      else (KSLoop b inc, nil)
  | KSLabel l s1 =>
      let '(s1', e1) := tierc_dead_pair_aux rw s1 in (KSLabel l s1', e1)
  | KSSwitch e cs =>
      let '(cs1, ecs) := norm_cases_with (tierc_dead_pair_aux rw) e cs in
      (KSSwitch e cs1, ecs)
  | other => (other, nil)
  end.

(* ========================================================================= *)
(* 1. Symmetric CIL `arr + 0` / `(T* )arr + 0` strip (Cluster C5.1)          *)
(* ========================================================================= *)

Definition extract_arr_base_cil (elem' : btype) (a : cil_expr) : option cil_expr :=
  match a with
  | CECast inner tc =>
      match tc with
      | BTpointer pt false =>
          match cil_typeof inner with
          | BTarray elem _ false =>
              if btype_eqb elem pt && btype_eqb elem elem' && is_nonfn_nonvol elem then
                Some inner
              else None
          | _ => None
          end
      | _ => None
      end
  | _ =>
      match cil_typeof a with
      | BTarray elem _ false =>
          if btype_eqb elem elem' && is_nonfn_nonvol elem then
            Some a
          else None
      | _ => None
      end
  end.

Definition strip_arr_add0_cil_one (e : cil_expr) : cil_expr :=
  match e with
  | CEBinop BAdd a b (BTpointer elem' false) =>
      if tierc_is_zero_int_cil b then
        match extract_arr_base_cil elem' a with
        | Some arr => arr
        | None => e
        end
      else if tierc_is_zero_int_cil a then
        match extract_arr_base_cil elem' b with
        | Some arr => arr
        | None => e
        end
      else e
  | _ => e
  end.

Fixpoint norm_tierc_arr_add0_cil (e : cil_expr) : cil_expr :=
  match e with
  | CEDeref (CEBinop BAdd a b ty0) ty =>
      CEDeref (CEBinop BAdd (norm_tierc_arr_add0_cil a) (norm_tierc_arr_add0_cil b) ty0) ty
  | CEDeref a ty => CEDeref (norm_tierc_arr_add0_cil a) ty
  | CEAddrof a ty => CEAddrof (norm_tierc_arr_add0_cil a) ty
  | CEField a fid ty => CEField (norm_tierc_arr_add0_cil a) fid ty
  | CEUnop op a ty => CEUnop op (norm_tierc_arr_add0_cil a) ty
  | CEBinop BAdd a b ty =>
      strip_arr_add0_cil_one
        (CEBinop BAdd (norm_tierc_arr_add0_cil a) (norm_tierc_arr_add0_cil b) ty)
  | CEBinop op a b ty => CEBinop op (norm_tierc_arr_add0_cil a) (norm_tierc_arr_add0_cil b) ty
  | CECast a ty => CECast (norm_tierc_arr_add0_cil a) ty
  | CECond c a b ty =>
      CECond (norm_tierc_arr_add0_cil c) (norm_tierc_arr_add0_cil a) (norm_tierc_arr_add0_cil b) ty
  | CEBitfield a fid ty => CEBitfield (norm_tierc_arr_add0_cil a) fid ty
  | other => other
  end.

Fixpoint norm_tierc_arr_add0_lval_cil (lv : cil_lval) : cil_lval :=
  match lv with
  | CLVar id ty => CLVar id ty
  | CLDeref (CEBinop BAdd a b ty0) ty =>
      CLDeref (CEBinop BAdd (norm_tierc_arr_add0_cil a) (norm_tierc_arr_add0_cil b) ty0) ty
  | CLDeref a ty => CLDeref (norm_tierc_arr_add0_cil a) ty
  | CLField base fid ty => CLField (norm_tierc_arr_add0_lval_cil base) fid ty
  | CLBitfield base fid ty => CLBitfield (norm_tierc_arr_add0_lval_cil base) fid ty
  end.

Fixpoint norm_tierc_arr_add0_stmt_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv rhs =>
      CSAssign (norm_tierc_arr_add0_lval_cil lv) (norm_tierc_arr_add0_cil rhs)
  | CSSetTemp tid rhs => CSSetTemp tid (norm_tierc_arr_add0_cil rhs)
  | CSCall ret fn args =>
      CSCall ret (norm_tierc_arr_add0_cil fn) (map norm_tierc_arr_add0_cil args)
  | CSVolatileLoad r addr ty => CSVolatileLoad r (norm_tierc_arr_add0_cil addr) ty
  | CSVolatileStore addr rhs ty =>
      CSVolatileStore (norm_tierc_arr_add0_cil addr) (norm_tierc_arr_add0_cil rhs) ty
  | CSSeq s1 s2 => CSSeq (norm_tierc_arr_add0_stmt_cil s1) (norm_tierc_arr_add0_stmt_cil s2)
  | CSIf c t f =>
      CSIf (norm_tierc_arr_add0_cil c)
           (norm_tierc_arr_add0_stmt_cil t) (norm_tierc_arr_add0_stmt_cil f)
  | CSLoop b i => CSLoop (norm_tierc_arr_add0_stmt_cil b) (norm_tierc_arr_add0_stmt_cil i)
  | CSSwitch c cs =>
      CSSwitch (norm_tierc_arr_add0_cil c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_arr_add0_stmt_cil b) :: go tl end) cs)
  | CSReturn (Some e) => CSReturn (Some (norm_tierc_arr_add0_cil e))
  | CSLabel l b => CSLabel l (norm_tierc_arr_add0_stmt_cil b)
  | other => other
  end.

(* ========================================================================= *)
(* 2. SSA temp-register volatile strip, vol-ptr NULL, & vstore temp inline   *)
(* ========================================================================= *)

(* Strip outer volatile ONLY on SSA register temporaries CETemp/KETemp,
   preserving pointee volatility and NEVER touching CEVar/CEDeref/CEField/
   KEVar/KEDeref/KEField/CSVolatileLoad/CSVolatileStore/KSVolatileLoad/Store. *)

Definition norm_binop_vol_temp_cil (op : bbinop) (a b : cil_expr) (ty : btype) : cil_expr :=
  match op with
  | BEq | BNe =>
      let a1 := match tierc_ptr_target_of_btype (cil_typeof b) with
                | Some pt => tierc_retarget_null_cil pt a
                | None => a
                end in
      let b1 := match tierc_ptr_target_of_btype (cil_typeof a1) with
                | Some pt => tierc_retarget_null_cil pt b
                | None => b
                end in
      CEBinop op a1 b1 ty
  | _ => CEBinop op a b ty
  end.

Fixpoint norm_tierc_vol_temp_cil (e : cil_expr) : cil_expr :=
  match e with
  | CETemp tid ty => CETemp tid (tierc_strip_outer_vol ty)
  | CEDeref a ty => CEDeref (norm_tierc_vol_temp_cil a) ty
  | CEAddrof a ty => CEAddrof (norm_tierc_vol_temp_cil a) ty
  | CEUnop op a ty => CEUnop op (norm_tierc_vol_temp_cil a) ty
  | CEBinop op a b ty =>
      norm_binop_vol_temp_cil op (norm_tierc_vol_temp_cil a) (norm_tierc_vol_temp_cil b) ty
  | CECast a ty =>
      let a' := norm_tierc_vol_temp_cil a in
      match ty with
      | BTpointer pt false =>
          if tierc_is_null_zero_or_ptr_cil a' then
            CECast (CEConstInt 0 (BTint BI32 BSigned false)) (BTpointer pt false)
          else CECast a' ty
      | _ => CECast a' ty
      end
  | CEField a fid ty => CEField (norm_tierc_vol_temp_cil a) fid ty
  | CECond c a b ty =>
      CECond (norm_tierc_vol_temp_cil c) (norm_tierc_vol_temp_cil a) (norm_tierc_vol_temp_cil b) ty
  | CEBitfield a fid ty => CEBitfield (norm_tierc_vol_temp_cil a) fid ty
  | other => other
  end.

Fixpoint norm_tierc_vol_temp_lval_cil (lv : cil_lval) : cil_lval :=
  match lv with
  | CLVar id ty => CLVar id ty
  | CLDeref a ty => CLDeref (norm_tierc_vol_temp_cil a) ty
  | CLField base fid ty => CLField (norm_tierc_vol_temp_lval_cil base) fid ty
  | CLBitfield base fid ty => CLBitfield (norm_tierc_vol_temp_lval_cil base) fid ty
  end.

Fixpoint norm_tierc_vol_temp_call_args_cil (pts : list btype) (args : list cil_expr) : list cil_expr :=
  match pts, args with
  | pty :: pt_tl, arg :: arg_tl =>
      tierc_retarget_null_cil pty (norm_tierc_vol_temp_cil arg) ::
      norm_tierc_vol_temp_call_args_cil pt_tl arg_tl
  | _, _ => map norm_tierc_vol_temp_cil args
  end.

Fixpoint norm_tierc_vol_temp_stmt_cil (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv rhs =>
      let lv' := norm_tierc_vol_temp_lval_cil lv in
      CSAssign lv' (tierc_strip_implicit_cast_cil (cil_lval_typeof lv') (norm_tierc_vol_temp_cil rhs))
  | CSSetTemp tid rhs => CSSetTemp tid (norm_tierc_vol_temp_cil rhs)
  | CSCall ret fn args =>
      let fn' := norm_tierc_vol_temp_cil fn in
      CSCall ret fn'
        (match param_tys_of_fn_btype (cil_typeof fn') with
         | Some pts =>
             if Nat.eqb (length pts) (length args) then
               norm_tierc_vol_temp_call_args_cil pts args
             else map norm_tierc_vol_temp_cil args
         | None => map norm_tierc_vol_temp_cil args
         end)
  | CSVolatileLoad r addr ty => CSVolatileLoad r (norm_tierc_vol_temp_cil addr) ty
  | CSVolatileStore addr rhs ty =>
      CSVolatileStore (norm_tierc_vol_temp_cil addr)
        (tierc_strip_implicit_cast_cil ty (norm_tierc_vol_temp_cil rhs)) ty
  | CSSeq s1 s2 =>
      CSSeq (norm_tierc_vol_temp_stmt_cil ret_ty s1) (norm_tierc_vol_temp_stmt_cil ret_ty s2)
  | CSIf c t f =>
      CSIf (norm_tierc_vol_temp_cil c)
           (norm_tierc_vol_temp_stmt_cil ret_ty t) (norm_tierc_vol_temp_stmt_cil ret_ty f)
  | CSLoop b i =>
      CSLoop (norm_tierc_vol_temp_stmt_cil ret_ty b) (norm_tierc_vol_temp_stmt_cil ret_ty i)
  | CSSwitch c cs =>
      CSSwitch (norm_tierc_vol_temp_cil c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_vol_temp_stmt_cil ret_ty b) :: go tl end) cs)
  | CSReturn (Some e) =>
      CSReturn (Some (tierc_strip_implicit_cast_cil ret_ty (norm_tierc_vol_temp_cil e)))
  | CSLabel l b => CSLabel l (norm_tierc_vol_temp_stmt_cil ret_ty b)
  | other => other
  end.

Definition norm_binop_vol_temp_clight (op : bbinop) (a b : clight_expr) (ty : btype) : clight_expr :=
  match op with
  | BEq | BNe =>
      let a1 := match tierc_ptr_target_of_btype (clight_typeof b) with
                | Some pt => tierc_retarget_null_clight pt a
                | None => a
                end in
      let b1 := match tierc_ptr_target_of_btype (clight_typeof a1) with
                | Some pt => tierc_retarget_null_clight pt b
                | None => b
                end in
      KEBinop op a1 b1 ty
  | _ => KEBinop op a b ty
  end.

Fixpoint norm_tierc_vol_temp_clight (e : clight_expr) : clight_expr :=
  match e with
  | KETemp tid ty => KETemp tid (tierc_strip_outer_vol ty)
  | KEDeref a ty => KEDeref (norm_tierc_vol_temp_clight a) ty
  | KEAddrof a ty => KEAddrof (norm_tierc_vol_temp_clight a) ty
  | KEUnop op a ty => KEUnop op (norm_tierc_vol_temp_clight a) ty
  | KEBinop op a b ty =>
      norm_binop_vol_temp_clight op (norm_tierc_vol_temp_clight a) (norm_tierc_vol_temp_clight b) ty
  | KECast a ty =>
      let a' := norm_tierc_vol_temp_clight a in
      match ty with
      | BTpointer pt false =>
          if tierc_is_null_zero_or_ptr_clight a' then
            KECast (KEConstInt 0 (BTint BI32 BSigned false)) (BTpointer pt false)
          else KECast a' ty
      | _ => KECast a' ty
      end
  | KEField a fid ty => KEField (norm_tierc_vol_temp_clight a) fid ty
  | other => other
  end.

Fixpoint norm_tierc_vol_temp_call_args_clight (pts : list btype) (args : list clight_expr) : list clight_expr :=
  match pts, args with
  | pty :: pt_tl, arg :: arg_tl =>
      tierc_retarget_null_clight pty (norm_tierc_vol_temp_clight arg) ::
      norm_tierc_vol_temp_call_args_clight pt_tl arg_tl
  | _, _ => map norm_tierc_vol_temp_clight args
  end.

Fixpoint norm_tierc_vol_temp_stmt_clight (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lhs rhs =>
      let lhs' := norm_tierc_vol_temp_clight lhs in
      KSAssign lhs' (tierc_strip_implicit_cast_clight (clight_typeof lhs') (norm_tierc_vol_temp_clight rhs))
  | KSSet tid rhs => KSSet tid (norm_tierc_vol_temp_clight rhs)
  | KSCall ret fn args =>
      let fn' := norm_tierc_vol_temp_clight fn in
      KSCall ret fn'
        (match param_tys_of_fn_btype (clight_typeof fn') with
         | Some pts =>
             if Nat.eqb (length pts) (length args) then
               norm_tierc_vol_temp_call_args_clight pts args
             else map norm_tierc_vol_temp_clight args
         | None => map norm_tierc_vol_temp_clight args
         end)
  | KSVolatileLoad r addr ty => KSVolatileLoad r (norm_tierc_vol_temp_clight addr) ty
  | KSVolatileStore addr rhs ty =>
      KSVolatileStore (norm_tierc_vol_temp_clight addr)
        (tierc_strip_implicit_cast_clight ty (norm_tierc_vol_temp_clight rhs)) ty
  | KSSeq s1 s2 =>
      KSSeq (norm_tierc_vol_temp_stmt_clight ret_ty s1) (norm_tierc_vol_temp_stmt_clight ret_ty s2)
  | KSIf c t f =>
      KSIf (norm_tierc_vol_temp_clight c)
           (norm_tierc_vol_temp_stmt_clight ret_ty t) (norm_tierc_vol_temp_stmt_clight ret_ty f)
  | KSLoop b i =>
      KSLoop (norm_tierc_vol_temp_stmt_clight ret_ty b) (norm_tierc_vol_temp_stmt_clight ret_ty i)
  | KSSwitch c cs =>
      KSSwitch (norm_tierc_vol_temp_clight c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_vol_temp_stmt_clight ret_ty b) :: go tl end) cs)
  | KSReturn (Some e) =>
      KSReturn (Some (tierc_strip_implicit_cast_clight ret_ty (norm_tierc_vol_temp_clight e)))
  | KSLabel l b => KSLabel l (norm_tierc_vol_temp_stmt_clight ret_ty b)
  | other => other
  end.

(* Inline a single-use pure cast temporary into KSVolatileStore:
   KSSeq (KSSet t (KECast e ty)) (KSVolatileStore ptr (KETemp t ty') vty)
   -> KSVolatileStore ptr (KECast e ty) vty
   when t is dead in continuation (or at tail), ptr and e do not read t,
   and strip_outer_vol ty = strip_outer_vol ty'. *)
Definition rewrite_tierc_vstore_pair (s1 s2 : clight_stmt) : option (ident * clight_stmt) :=
  match s1, s2 with
  | KSSet t (KECast e tc), KSVolatileStore addr (KETemp t' ty_t) vty =>
      let tid := pos_of_z t in
      if Z.gtb t 0 && Z.eqb t t' &&
         btype_eqb (tierc_strip_outer_vol tc) (tierc_strip_outer_vol ty_t) &&
         negb (sc_expr_reads_id tid addr) &&
         negb (sc_expr_reads_id tid e) then
        Some (tid, KSVolatileStore addr (KECast e tc) vty)
      else None
  | _, _ => None
  end.

Definition norm_tierc_vstore_inline_clight (s : clight_stmt) : clight_stmt :=
  norm_reassoc_clight (fst (tierc_dead_pair_aux rewrite_tierc_vstore_pair (norm_reassoc_clight s))).

(* ========================================================================= *)
(* 3. Narrow-int unary negation alignment (Cluster C5.4)                     *)
(* ========================================================================= *)

Definition norm_narrow_neg_one_cil (op : bunop) (a : cil_expr) (ty : btype) : cil_expr :=
  match op, a, ty with
  | BNeg, CECast inner (BTint BI32 BSigned false), BTint BI32 BSigned false =>
      if is_narrow_int_nonvol (cil_typeof inner) then
        CEUnop BNeg inner (BTint BI32 BSigned false)
      else CEUnop op a ty
  | _, _, _ => CEUnop op a ty
  end.

Fixpoint norm_tierc_narrow_neg_cil (e : cil_expr) : cil_expr :=
  match e with
  | CEDeref a ty => CEDeref (norm_tierc_narrow_neg_cil a) ty
  | CEAddrof a ty => CEAddrof (norm_tierc_narrow_neg_cil a) ty
  | CEUnop op a ty => norm_narrow_neg_one_cil op (norm_tierc_narrow_neg_cil a) ty
  | CEBinop op a b ty =>
      CEBinop op (norm_tierc_narrow_neg_cil a) (norm_tierc_narrow_neg_cil b) ty
  | CECast a ty => CECast (norm_tierc_narrow_neg_cil a) ty
  | CEField a fid ty => CEField (norm_tierc_narrow_neg_cil a) fid ty
  | CECond c a b ty =>
      CECond (norm_tierc_narrow_neg_cil c)
             (norm_tierc_narrow_neg_cil a) (norm_tierc_narrow_neg_cil b) ty
  | CEBitfield a fid ty => CEBitfield (norm_tierc_narrow_neg_cil a) fid ty
  | other => other
  end.

Fixpoint norm_tierc_narrow_neg_lval_cil (lv : cil_lval) : cil_lval :=
  match lv with
  | CLVar id ty => CLVar id ty
  | CLDeref a ty => CLDeref (norm_tierc_narrow_neg_cil a) ty
  | CLField base fid ty => CLField (norm_tierc_narrow_neg_lval_cil base) fid ty
  | CLBitfield base fid ty => CLBitfield (norm_tierc_narrow_neg_lval_cil base) fid ty
  end.

Fixpoint norm_tierc_narrow_neg_stmt_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv rhs =>
      CSAssign (norm_tierc_narrow_neg_lval_cil lv) (norm_tierc_narrow_neg_cil rhs)
  | CSSetTemp tid rhs => CSSetTemp tid (norm_tierc_narrow_neg_cil rhs)
  | CSCall ret fn args =>
      CSCall ret (norm_tierc_narrow_neg_cil fn) (map norm_tierc_narrow_neg_cil args)
  | CSVolatileLoad r addr ty => CSVolatileLoad r (norm_tierc_narrow_neg_cil addr) ty
  | CSVolatileStore addr rhs ty =>
      CSVolatileStore (norm_tierc_narrow_neg_cil addr) (norm_tierc_narrow_neg_cil rhs) ty
  | CSSeq s1 s2 => CSSeq (norm_tierc_narrow_neg_stmt_cil s1) (norm_tierc_narrow_neg_stmt_cil s2)
  | CSIf c t f =>
      CSIf (norm_tierc_narrow_neg_cil c)
           (norm_tierc_narrow_neg_stmt_cil t) (norm_tierc_narrow_neg_stmt_cil f)
  | CSLoop b i => CSLoop (norm_tierc_narrow_neg_stmt_cil b) (norm_tierc_narrow_neg_stmt_cil i)
  | CSSwitch c cs =>
      CSSwitch (norm_tierc_narrow_neg_cil c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_narrow_neg_stmt_cil b) :: go tl end) cs)
  | CSReturn (Some e) => CSReturn (Some (norm_tierc_narrow_neg_cil e))
  | CSLabel l b => CSLabel l (norm_tierc_narrow_neg_stmt_cil b)
  | other => other
  end.

(* On Clight:
   (a) Strip inner promotion cast KEUnop BNeg (KECast inner s32) s32 -> KEUnop BNeg inner s32
       when inner has narrow int non-volatile type;
   (b) Promote outer narrow SIGNED result type KEUnop BNeg inner (s8|s16) -> KEUnop BNeg inner s32
       when inner has narrow int non-volatile type.
   Unsigned outer result types (u8|u16) are NEVER promoted because cast_case_i2l/i2f/i2s
   depends on source signedness. *)
Definition norm_narrow_neg_one_clight (op : bunop) (a : clight_expr) (ty : btype) : clight_expr :=
  match op, a, ty with
  | BNeg, KECast inner (BTint BI32 BSigned false), BTint BI32 BSigned false =>
      if is_narrow_int_nonvol (clight_typeof inner) then
        KEUnop BNeg inner (BTint BI32 BSigned false)
      else KEUnop op a ty
  | BNeg, _, _ =>
      if tierc_is_narrow_signed_nv ty && is_narrow_int_nonvol (clight_typeof a) then
        KEUnop BNeg a (BTint BI32 BSigned false)
      else KEUnop op a ty
  | _, _, _ => KEUnop op a ty
  end.

Fixpoint norm_tierc_narrow_neg_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEDeref a ty => KEDeref (norm_tierc_narrow_neg_clight a) ty
  | KEAddrof a ty => KEAddrof (norm_tierc_narrow_neg_clight a) ty
  | KEUnop op a ty => norm_narrow_neg_one_clight op (norm_tierc_narrow_neg_clight a) ty
  | KEBinop op a b ty =>
      KEBinop op (norm_tierc_narrow_neg_clight a) (norm_tierc_narrow_neg_clight b) ty
  | KECast a ty => KECast (norm_tierc_narrow_neg_clight a) ty
  | KEField a fid ty => KEField (norm_tierc_narrow_neg_clight a) fid ty
  | other => other
  end.

Fixpoint norm_tierc_narrow_neg_stmt_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lhs rhs =>
      KSAssign (norm_tierc_narrow_neg_clight lhs) (norm_tierc_narrow_neg_clight rhs)
  | KSSet tid rhs => KSSet tid (norm_tierc_narrow_neg_clight rhs)
  | KSCall ret fn args =>
      KSCall ret (norm_tierc_narrow_neg_clight fn) (map norm_tierc_narrow_neg_clight args)
  | KSVolatileLoad r addr ty => KSVolatileLoad r (norm_tierc_narrow_neg_clight addr) ty
  | KSVolatileStore addr rhs ty =>
      KSVolatileStore (norm_tierc_narrow_neg_clight addr) (norm_tierc_narrow_neg_clight rhs) ty
  | KSSeq s1 s2 =>
      KSSeq (norm_tierc_narrow_neg_stmt_clight s1) (norm_tierc_narrow_neg_stmt_clight s2)
  | KSIf c t f =>
      KSIf (norm_tierc_narrow_neg_clight c)
           (norm_tierc_narrow_neg_stmt_clight t) (norm_tierc_narrow_neg_stmt_clight f)
  | KSLoop b i =>
      KSLoop (norm_tierc_narrow_neg_stmt_clight b) (norm_tierc_narrow_neg_stmt_clight i)
  | KSSwitch c cs =>
      KSSwitch (norm_tierc_narrow_neg_clight c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_narrow_neg_stmt_clight b) :: go tl end) cs)
  | KSReturn (Some e) => KSReturn (Some (norm_tierc_narrow_neg_clight e))
  | KSLabel l b => KSLabel l (norm_tierc_narrow_neg_stmt_clight b)
  | other => other
  end.

(* ========================================================================= *)
(* 4. _Bool assign `!= 0` strip, u8/u16 post-dec, and Cast(bool->s32) strip  *)
(* ========================================================================= *)

(* 4a. Strip `!= 0` on RHS of CSAssign ONLY when destination lvalue is _Bool. *)
Definition strip_bool_assign_ne0_cil (dst_ty : btype) (rhs : cil_expr) : cil_expr :=
  match dst_ty with
  | BTint BIBool BUnsigned false =>
      match rhs with
      | CEBinop BNe a b (BTint BI32 BSigned false) =>
          if tierc_is_zero_int_cil b && tierc_is_int_or_long_nv (cil_typeof a) then a
          else if tierc_is_zero_int_cil a && tierc_is_int_or_long_nv (cil_typeof b) then b
          else rhs
      | _ => rhs
      end
  | _ => rhs
  end.

Fixpoint norm_tierc_bool_assign_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv rhs => CSAssign lv (strip_bool_assign_ne0_cil (cil_lval_typeof lv) rhs)
  | CSSeq s1 s2 => CSSeq (norm_tierc_bool_assign_cil s1) (norm_tierc_bool_assign_cil s2)
  | CSIf c t f => CSIf c (norm_tierc_bool_assign_cil t) (norm_tierc_bool_assign_cil f)
  | CSLoop b i => CSLoop (norm_tierc_bool_assign_cil b) (norm_tierc_bool_assign_cil i)
  | CSSwitch c cs =>
      CSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_bool_assign_cil b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc_bool_assign_cil b)
  | other => other
  end.

(* 4b. Clight post-inc/dec extended to BAdd/BSub on narrow BI8/BI16 (with or
   without UAC promotion cast on the temporary operand). *)
Definition tierc_is_postdec_op (op : bbinop) : bool :=
  match op with
  | BAdd | BSub => true
  | _ => false
  end.

Definition tierc_rewrite_postdec_lhs (t1 : Z) (lv1 : clight_expr) (e : clight_expr)
  : option clight_expr :=
  match e with
  | KETemp t2 tt2 =>
      if Z.eqb t1 t2 && btype_eqb (clight_typeof lv1) tt2 then Some lv1 else None
  | KECast (KETemp t2 tt2) tc =>
      if Z.eqb t1 t2 && btype_eqb (clight_typeof lv1) tt2 &&
         btype_eqb tc (BTint BI32 BSigned false) &&
         is_narrow_int_nonvol tt2 then
        Some (KECast lv1 tc)
      else None
  | _ => None
  end.

Definition rewrite_tierc_postdec_pair (s1 s2 : clight_stmt) : option clight_stmt :=
  match s1, s2 with
  | KSSet t1 lv1, KSAssign lv2 (KEBinop op lhs rhs rty) =>
      if Z.gtb t1 0 && tierc_is_postdec_op op && is_pure_postinc_lval lv1 &&
         kexpr_eqb lv1 lv2 then
        match tierc_rewrite_postdec_lhs t1 lv1 lhs with
        | Some lhs' => Some (KSAssign lv2 (KEBinop op lhs' rhs rty))
        | None => None
        end
      else None
  | KSSet t1 lv1, KSAssign lv2 (KECast (KEBinop op lhs rhs rty) tc) =>
      if Z.gtb t1 0 && tierc_is_postdec_op op && is_pure_postinc_lval lv1 &&
         kexpr_eqb lv1 lv2 then
        match tierc_rewrite_postdec_lhs t1 lv1 lhs with
        | Some lhs' => Some (KSAssign lv2 (KECast (KEBinop op lhs' rhs rty) tc))
        | None => None
        end
      else None
  | _, _ => None
  end.

Fixpoint norm_tierc_postdec_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq s1 s2 =>
      match s2 with
      | KSSeq s2a rest =>
          match rewrite_tierc_postdec_pair s1 s2a with
          | Some s2a' => KSSeq s1 (KSSeq s2a' (norm_tierc_postdec_clight rest))
          | None => KSSeq (norm_tierc_postdec_clight s1) (norm_tierc_postdec_clight s2)
          end
      | _ =>
          match rewrite_tierc_postdec_pair s1 s2 with
          | Some s2' => KSSeq s1 s2'
          | None => KSSeq (norm_tierc_postdec_clight s1) (norm_tierc_postdec_clight s2)
          end
      end
  | KSIf c t f => KSIf c (norm_tierc_postdec_clight t) (norm_tierc_postdec_clight f)
  | KSLoop b inc => KSLoop (norm_tierc_postdec_clight b) (norm_tierc_postdec_clight inc)
  | KSSwitch c cs =>
      KSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_postdec_clight b) :: go tl end) cs)
  | KSLabel l s1 => KSLabel l (norm_tierc_postdec_clight s1)
  | other => other
  end.

(* 4c. Strip redundant Cast(bool_e -> s32) on boolean-producing expressions
   and collapse short-circuit KSIf branches assigning Cast(bool_e -> s32). *)
Definition is_cmp_binop (op : bbinop) : bool :=
  match op with
  | BEq | BNe | BLt | BGt | BLe | BGe => true
  | _ => false
  end.

Definition is_bool_producing_i32s_clight (e : clight_expr) : bool :=
  match e with
  | KEUnop BNotbool _ (BTint BI32 BSigned false) => true
  | KEBinop op _ _ (BTint BI32 BSigned false) => is_cmp_binop op
  | _ => false
  end.

Fixpoint norm_tierc_bool_cast_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEDeref a ty => KEDeref (norm_tierc_bool_cast_clight a) ty
  | KEAddrof a ty => KEAddrof (norm_tierc_bool_cast_clight a) ty
  | KEUnop op a ty => KEUnop op (norm_tierc_bool_cast_clight a) ty
  | KEBinop op a b ty =>
      KEBinop op (norm_tierc_bool_cast_clight a) (norm_tierc_bool_cast_clight b) ty
  | KECast a (BTint BI32 BSigned false) =>
      let a' := norm_tierc_bool_cast_clight a in
      if is_bool_producing_i32s_clight a' then a'
      else KECast a' (BTint BI32 BSigned false)
  | KECast a ty => KECast (norm_tierc_bool_cast_clight a) ty
  | KEField a fid ty => KEField (norm_tierc_bool_cast_clight a) fid ty
  | other => other
  end.

(* Extract underlying condition b from short-circuit branch RHS:
   - KECast b (BTint BIBool BUnsigned false) -> Some b
   - KECast b (BTint BI32 BSigned false) when clight_typeof b is non-vol int -> Some b
   - b when clight_typeof b = BTint BIBool BUnsigned false or is_bool_producing_i32s_clight b -> Some b *)
Definition extract_sc_bool_rhs (e : clight_expr) : option clight_expr :=
  match e with
  | KECast b (BTint BIBool BUnsigned false) => Some b
  | KECast b (BTint BI32 BSigned false) =>
      match clight_typeof b with
      | BTint _ _ false => Some b
      | _ => None
      end
  | _ =>
      if is_bool_btype (clight_typeof e) || is_bool_producing_i32s_clight e then
        Some e
      else None
  end.

Definition extract_sc_const01 (e : clight_expr) : option bool :=
  match e with
  | KEConstInt v (BTint BI32 BSigned false) =>
      if Z.eqb v 0 then Some false
      else if Z.eqb v 1 then Some true
      else None
  | _ => None
  end.

Definition extract_if_temp_cond (c : clight_expr) : option (Z * bool) :=
  match c with
  | KETemp t (BTint BI32 BSigned false) => Some (t, false)
  | KEUnop BNotbool (KETemp t (BTint BI32 BSigned false)) (BTint BI32 BSigned false) =>
      Some (t, true)
  | _ => None
  end.

Definition rewrite_tierc_bool_sc_pair (s1 s2 : clight_stmt) : option (ident * clight_stmt) :=
  match s1, s2 with
  | KSIf a (KSSet t1 e1) (KSSet t2 e2), KSIf cond br_t br_f =>
      match extract_if_temp_cond cond with
      | Some (t3, negated) =>
          let tid := pos_of_z t1 in
          let st := if negated then br_f else br_t in
          let sf := if negated then br_t else br_f in
          if Z.gtb t1 0 && Z.eqb t1 t2 && Z.eqb t1 t3 &&
             negb (sc_expr_reads_id tid a) &&
             negb (sc_stmt_reads_id tid st) && negb (sc_stmt_reads_id tid sf) then
            match extract_sc_const01 e1, extract_sc_bool_rhs e2 with
            | Some false, Some b =>
                if negb (sc_expr_reads_id tid b) then Some (tid, KSIf a sf (KSIf b st sf))
                else None
            | Some true, Some b =>
                if negb (sc_expr_reads_id tid b) then Some (tid, KSIf a st (KSIf b st sf))
                else None
            | _, _ =>
                match extract_sc_bool_rhs e1, extract_sc_const01 e2 with
                | Some b, Some false =>
                    if negb (sc_expr_reads_id tid b) then Some (tid, KSIf a (KSIf b st sf) sf)
                    else None
                | Some b, Some true =>
                    if negb (sc_expr_reads_id tid b) then Some (tid, KSIf a (KSIf b st sf) st)
                    else None
                | _, _ => None
                end
            end
          else None
      | None => None
      end
  | _, _ => None
  end.

Definition strip_if_bool_cast_clight (c : clight_expr) : clight_expr :=
  let c' := norm_tierc_bool_cast_clight c in
  match c' with
  | KECast inner (BTint BI32 BSigned false) =>
      if is_bool_btype (clight_typeof inner) then inner else c'
  | _ => c'
  end.

Fixpoint norm_tierc_bool_cast_expr_stmt_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lhs rhs =>
      KSAssign (norm_tierc_bool_cast_clight lhs) (norm_tierc_bool_cast_clight rhs)
  | KSSet tid rhs => KSSet tid (norm_tierc_bool_cast_clight rhs)
  | KSCall ret fn args =>
      KSCall ret (norm_tierc_bool_cast_clight fn) (map norm_tierc_bool_cast_clight args)
  | KSVolatileLoad r addr ty => KSVolatileLoad r (norm_tierc_bool_cast_clight addr) ty
  | KSVolatileStore addr rhs ty =>
      KSVolatileStore (norm_tierc_bool_cast_clight addr) (norm_tierc_bool_cast_clight rhs) ty
  | KSSeq s1 s2 =>
      KSSeq (norm_tierc_bool_cast_expr_stmt_clight s1) (norm_tierc_bool_cast_expr_stmt_clight s2)
  | KSIf c t f =>
      KSIf (strip_if_bool_cast_clight c)
           (norm_tierc_bool_cast_expr_stmt_clight t) (norm_tierc_bool_cast_expr_stmt_clight f)
  | KSLoop b i =>
      KSLoop (norm_tierc_bool_cast_expr_stmt_clight b) (norm_tierc_bool_cast_expr_stmt_clight i)
  | KSSwitch c cs =>
      KSSwitch (norm_tierc_bool_cast_clight c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_bool_cast_expr_stmt_clight b) :: go tl end) cs)
  | KSReturn (Some e) => KSReturn (Some (norm_tierc_bool_cast_clight e))
  | KSLabel l b => KSLabel l (norm_tierc_bool_cast_expr_stmt_clight b)
  | other => other
  end.

Definition norm_tierc_bool_sc_clight (s : clight_stmt) : clight_stmt :=
  let step x := norm_reassoc_clight (fst (tierc_dead_pair_aux rewrite_tierc_bool_sc_pair x)) in
  step (step (norm_reassoc_clight s)).

Definition norm_tierc_bool_cast_stmt_clight (s : clight_stmt) : clight_stmt :=
  norm_tierc_bool_cast_expr_stmt_clight (norm_tierc_bool_sc_clight s).

(* ========================================================================= *)
(* 5. Bit-exact IEEE-754 negated zero float fold (Cluster C1 / rint.c)       *)
(* ========================================================================= *)

Definition f64_neg_zero_bits : Z := 9223372036854775808. (* 0x8000000000000000 *)
Definition f32_neg_zero_bits : Z := 2147483648.          (* 0x80000000 *)

Definition norm_neg_zero_one_clight (op : bunop) (a : clight_expr) (ty : btype) : clight_expr :=
  match op, a, ty with
  | BNeg, KEConstFloat64 b (BTfloat BF64 _), BTfloat BF64 v' =>
      if Z.eqb b 0 then KEConstFloat64 f64_neg_zero_bits (BTfloat BF64 v')
      else KEUnop op a ty
  | BNeg, KEConstFloat32 b (BTfloat BF32 _), BTfloat BF32 v' =>
      if Z.eqb b 0 then KEConstFloat32 f32_neg_zero_bits (BTfloat BF32 v')
      else KEUnop op a ty
  | _, _, _ => KEUnop op a ty
  end.

Fixpoint norm_tierc_neg_zero_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEDeref a ty => KEDeref (norm_tierc_neg_zero_clight a) ty
  | KEAddrof a ty => KEAddrof (norm_tierc_neg_zero_clight a) ty
  | KEUnop op a ty => norm_neg_zero_one_clight op (norm_tierc_neg_zero_clight a) ty
  | KEBinop op a b ty =>
      KEBinop op (norm_tierc_neg_zero_clight a) (norm_tierc_neg_zero_clight b) ty
  | KECast a ty => KECast (norm_tierc_neg_zero_clight a) ty
  | KEField a fid ty => KEField (norm_tierc_neg_zero_clight a) fid ty
  | other => other
  end.

Fixpoint norm_tierc_neg_zero_stmt_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lhs rhs =>
      KSAssign (norm_tierc_neg_zero_clight lhs) (norm_tierc_neg_zero_clight rhs)
  | KSSet tid rhs => KSSet tid (norm_tierc_neg_zero_clight rhs)
  | KSCall ret fn args =>
      KSCall ret (norm_tierc_neg_zero_clight fn) (map norm_tierc_neg_zero_clight args)
  | KSVolatileLoad r addr ty => KSVolatileLoad r (norm_tierc_neg_zero_clight addr) ty
  | KSVolatileStore addr rhs ty =>
      KSVolatileStore (norm_tierc_neg_zero_clight addr) (norm_tierc_neg_zero_clight rhs) ty
  | KSSeq s1 s2 =>
      KSSeq (norm_tierc_neg_zero_stmt_clight s1) (norm_tierc_neg_zero_stmt_clight s2)
  | KSIf c t f =>
      KSIf (norm_tierc_neg_zero_clight c)
           (norm_tierc_neg_zero_stmt_clight t) (norm_tierc_neg_zero_stmt_clight f)
  | KSLoop b i =>
      KSLoop (norm_tierc_neg_zero_stmt_clight b) (norm_tierc_neg_zero_stmt_clight i)
  | KSSwitch c cs =>
      KSSwitch (norm_tierc_neg_zero_clight c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_neg_zero_stmt_clight b) :: go tl end) cs)
  | KSReturn (Some e) => KSReturn (Some (norm_tierc_neg_zero_clight e))
  | KSLabel l b => KSLabel l (norm_tierc_neg_zero_stmt_clight b)
  | other => other
  end.

(* ========================================================================= *)
(* 6. Top-level composable Tier C expression/statement entrypoints           *)
(* ========================================================================= *)

Definition norm_tierc_expr_cil (e : cil_expr) : cil_expr :=
  norm_tierc_arr_add0_cil (norm_tierc_narrow_neg_cil (norm_tierc_vol_temp_cil e)).

Definition norm_tierc_expr_clight (e : clight_expr) : clight_expr :=
  norm_tierc_bool_cast_clight
    (norm_tierc_narrow_neg_clight
      (norm_tierc_vol_temp_clight (norm_tierc_neg_zero_clight e))).

Definition norm_tierc_stmt_expr_cil (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  norm_reassoc_cil
    (norm_tierc_bool_assign_cil
      (norm_tierc_arr_add0_stmt_cil
        (norm_tierc_narrow_neg_stmt_cil
          (norm_tierc_vol_temp_stmt_cil ret_ty s)))).

Definition norm_tierc_stmt_expr_clight (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  norm_reassoc_clight
    (norm_tierb_const_if_clight
      (norm_tierc_postdec_clight
        (norm_tierc_bool_cast_stmt_clight
          (norm_tierc_narrow_neg_stmt_clight
            (norm_tierc_vol_temp_stmt_clight ret_ty
              (norm_tierc_vstore_inline_clight
                (norm_tierc_neg_zero_stmt_clight s))))))).
