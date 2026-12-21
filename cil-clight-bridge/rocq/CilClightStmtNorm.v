(** * CilClightStmtNorm: Verified Wave 2.6 statement, identity-cast,
      volatile-store, chained-assignment, and dead-temp normalizers for Frama-C CIL and CompCert 3.18 Clight. Proves semantic soundness directly against upstream CompCert 3.18
    `Clight.eval_expr`, `Clight.eval_lvalue`, `Cop.sem_cast`, `Cop.sem_unary_operation`, `Cop.sem_binary_operation`, `Memory.Mem.load_store_same`, and `ClightBigstep.exec_stmt`:
      1. Self-normalized identity-cast stripping, UAC constant promotion, implicit assign/return/call constant promotion, and volatile-store cast stripping (`btype_strip_volatile ty`);
      2. Dead trailing statement elimination after exhaustive-exit statements; 3. Forced identity-cast stripping on Clight `Sset` / ternary `Sif`; 4. Canonical chained-assignment temp-copy & const-temp propagation
         on both Clight and CIL; 5. CIL store-to-load constant forwarding (`d[0] = 1LL; a[0] = d[0];`); 6. Dead pure non-volatile CIL temp elimination (`CSSetTemp -> CSSkip`).
    Pure, total, extractable OCaml 5.5 (zero Rdefinitions/Classical/Obj.magic). *)
From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Floats Maps Coqlib.
From compcert.common Require Import Values Memory Events AST.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit CilClightNormalize MultiTuIdExtern CilClightExprNorm.
Import ListNotations.
Open Scope Z_scope.
Ltac inv H := inversion H; clear H; subst.

(* ========================================================================= *)
(* 1. Pure, extractable Wave 2.6 normalizers                                 *)
(* ========================================================================= *)
Definition btype_strip_volatile (t : btype) : btype := match t with | BTint sz sg _ => BTint sz sg false | BTlong sg _ => BTlong sg false | BTfloat sz _ => BTfloat sz false | BTpointer elem _ => BTpointer elem false
  | other => other
  end.
Definition is_val_id_cast_btype (t : btype) : bool := match t with | BTint BI32 _ false | BTlong _ false | BTfloat _ false | BTpointer _ false => true | _ => false
  end.
Definition promote_const_cil (dst_ty : btype) (e : cil_expr) : cil_expr := match e with | CEConstInt v (BTint _ _ false as src_ty) => if z_in_int_btype v src_ty then match dst_ty with
        | BTint _ _ false => if z_in_int_btype v dst_ty then CEConstInt v dst_ty else e | BTlong _ false => if z_in_int_btype v dst_ty then CEConstLong v dst_ty else e
        | BTfloat BF64 false => CEConstFloat64 (z_to_f64_bits v) dst_ty | BTfloat BF32 false => if Z.ltb (Z.abs v) 16777216 then CEConstFloat32 (z_to_f32_bits v) dst_ty else e | _ => e end else e
  | CEConstLong v (BTlong _ false as src_ty) => if z_in_int_btype v src_ty then match dst_ty with | BTint _ _ false => if z_in_int_btype v dst_ty then CEConstInt v dst_ty else e
        | BTlong _ false => if z_in_int_btype v dst_ty then CEConstLong v dst_ty else e | _ => e end else e | _ => e
  end.
Definition promote_const_clight (dst_ty : btype) (e : clight_expr) : clight_expr := match e with | KEConstInt v (BTint _ _ false as src_ty) => if z_in_int_btype v src_ty then match dst_ty with
        | BTint _ _ false => if z_in_int_btype v dst_ty then KEConstInt v dst_ty else e | BTlong _ false => if z_in_int_btype v dst_ty then KEConstLong v dst_ty else e
        | BTfloat BF64 false => KEConstFloat64 (z_to_f64_bits v) dst_ty | BTfloat BF32 false => if Z.ltb (Z.abs v) 16777216 then KEConstFloat32 (z_to_f32_bits v) dst_ty else e | _ => e end else e
  | KEConstLong v (BTlong _ false as src_ty) => if z_in_int_btype v src_ty then match dst_ty with | BTint _ _ false => if z_in_int_btype v dst_ty then KEConstInt v dst_ty else e
        | BTlong _ false => if z_in_int_btype v dst_ty then KEConstLong v dst_ty else e | _ => e end else e | _ => e
  end.
Definition unop_self_norm_ok (op : bunop) (ta t : btype) : bool := match op with | BNotbool => match t with BTint BI32 _ false => true | _ => false end
  | BNeg => btype_eqb ta t && match t with BTint BI32 _ false | BTlong _ false | BTfloat _ false => true | _ => false end
  | BNotint => btype_eqb ta t && match t with BTint BI32 _ false | BTlong _ false => true | _ => false end | BAbsfloat => match t with BTfloat BF64 false => true | _ => false end
  end.
Definition is_self_norm_clight (e : clight_expr) (ty : btype) : bool := btype_eqb (clight_typeof e) ty && match e with | KEConstInt v (BTint sz sg false) => z_in_int_btype v (BTint sz sg false)
  | KEConstLong _ (BTlong _ false) | KEConstFloat32 _ (BTfloat BF32 false) | KEConstFloat64 _ (BTfloat BF64 false) | KEAddrof _ (BTpointer _ false)
  | KESizeof _ (BTlong BUnsigned false) | KEAlignof _ (BTlong BUnsigned false) => true | KEUnop op a t => unop_self_norm_ok op (clight_typeof a) t | KECast _ t => is_nonvol_scalar_btype t | _ => false
  end.
Definition is_self_norm_cil (e : cil_expr) (ty : btype) : bool := btype_eqb (cil_typeof e) ty && match e with | CEConstInt v (BTint sz sg false) => z_in_int_btype v (BTint sz sg false)
  | CEConstLong _ (BTlong _ false) | CEConstFloat32 _ (BTfloat BF32 false) | CEConstFloat64 _ (BTfloat BF64 false) | CEAddrof _ (BTpointer _ false)
  | CESizeof _ (BTlong BUnsigned false) | CEAlignof _ (BTlong BUnsigned false) => true | CEUnop op a t => unop_self_norm_ok op (cil_typeof a) t | CECast _ t => is_nonvol_scalar_btype t | _ => false
  end.
Fixpoint norm_expr_w26_cil (e : cil_expr) : cil_expr := match e with | CEDeref a ty => CEDeref (norm_expr_w26_cil a) ty | CEAddrof a ty => CEAddrof (norm_expr_w26_cil a) ty
  | CEUnop op a ty => CEUnop op (norm_expr_w26_cil a) ty | CEBinop op a b ty => let a' := norm_expr_w26_cil a in let b' := norm_expr_w26_cil b in if binop_uses_uac op then
        match uac_btype (cil_typeof a') (cil_typeof b') with | Some t_uac => CEBinop op (promote_const_cil t_uac a') (promote_const_cil t_uac b') ty | None => CEBinop op a' b' ty end else CEBinop op a' b' ty
  | CECast a ty => let a' := norm_expr_w26_cil a in if is_self_norm_cil a' ty then a' else CECast a' ty | CEField a fid ty => CEField (norm_expr_w26_cil a) fid ty
  | CECond c a b ty => CECond (norm_expr_w26_cil c) (norm_expr_w26_cil a) (norm_expr_w26_cil b) ty | CEBitfield a fid ty => CEBitfield (norm_expr_w26_cil a) fid ty | other => other
  end.
Fixpoint norm_lval_w26_cil (lv : cil_lval) : cil_lval := match lv with | CLVar id ty => CLVar id ty | CLDeref a ty => CLDeref (norm_expr_w26_cil a) ty | CLField base fid ty => CLField (norm_lval_w26_cil base) fid ty
  | CLBitfield base fid ty => CLBitfield (norm_lval_w26_cil base) fid ty
  end.
Fixpoint norm_call_args_w26_cil (pts : list btype) (args : list cil_expr) : list cil_expr := match pts, args with
  | pty :: pt_tl, arg :: arg_tl => promote_const_cil pty (norm_expr_w26_cil arg) :: norm_call_args_w26_cil pt_tl arg_tl | _, _ => map norm_expr_w26_cil args
  end.
Fixpoint norm_stmt_expr_w26_cil (ret_ty : btype) (s : cil_stmt) : cil_stmt := match s with
  | CSAssign lv rhs => let lv' := norm_lval_w26_cil lv in CSAssign lv' (promote_const_cil (cil_lval_typeof lv') (norm_expr_w26_cil rhs)) | CSSetTemp tid rhs => CSSetTemp tid (norm_expr_w26_cil rhs)
  | CSCall ret fn args => let fn' := norm_expr_w26_cil fn in CSCall ret fn' (match param_tys_of_fn_btype (cil_typeof fn') with
                      | Some pts => if Nat.eqb (length pts) (length args) then norm_call_args_w26_cil pts args else map norm_expr_w26_cil args | None => map norm_expr_w26_cil args end)
  | CSVolatileLoad r addr ty => CSVolatileLoad r (norm_expr_w26_cil addr) ty | CSVolatileStore addr rhs ty => let dst := btype_strip_volatile ty in
      CSVolatileStore (norm_expr_w26_cil addr) (promote_const_cil dst (strip_implicit_cast_cil dst (norm_expr_w26_cil rhs))) ty | CSSeq s1 s2 => CSSeq (norm_stmt_expr_w26_cil ret_ty s1) (norm_stmt_expr_w26_cil ret_ty s2)
  | CSIf c t f => CSIf (norm_expr_w26_cil c) (norm_stmt_expr_w26_cil ret_ty t) (norm_stmt_expr_w26_cil ret_ty f) | CSLoop b i => CSLoop (norm_stmt_expr_w26_cil ret_ty b) (norm_stmt_expr_w26_cil ret_ty i)
  | CSSwitch c cs => CSSwitch (norm_expr_w26_cil c) ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_stmt_expr_w26_cil ret_ty b) :: go tl end) cs)
  | CSReturn (Some e) => CSReturn (Some (promote_const_cil ret_ty (norm_expr_w26_cil e))) | CSLabel l b => CSLabel l (norm_stmt_expr_w26_cil ret_ty b) | other => other
  end.
Fixpoint norm_expr_w26_clight (e : clight_expr) : clight_expr := match e with | KEDeref a ty => KEDeref (norm_expr_w26_clight a) ty | KEAddrof a ty => KEAddrof (norm_expr_w26_clight a) ty
  | KEUnop op a ty => KEUnop op (norm_expr_w26_clight a) ty | KEBinop op a b ty => let a' := norm_expr_w26_clight a in let b' := norm_expr_w26_clight b in if binop_uses_uac op then
        match uac_btype (clight_typeof a') (clight_typeof b') with | Some t_uac => KEBinop op (promote_const_clight t_uac a') (promote_const_clight t_uac b') ty | None => KEBinop op a' b' ty end else KEBinop op a' b' ty
  | KECast a ty => let a' := norm_expr_w26_clight a in if is_self_norm_clight a' ty then a' else KECast a' ty | KEField a fid ty => KEField (norm_expr_w26_clight a) fid ty | other => other
  end.
Fixpoint norm_call_args_w26_clight (pts : list btype) (args : list clight_expr) : list clight_expr := match pts, args with
  | pty :: pt_tl, arg :: arg_tl => promote_const_clight pty (norm_expr_w26_clight arg) :: norm_call_args_w26_clight pt_tl arg_tl | _, _ => map norm_expr_w26_clight args
  end.
Fixpoint norm_stmt_expr_w26_clight (ret_ty : btype) (s : clight_stmt) : clight_stmt := match s with
  | KSAssign lhs rhs => let lhs' := norm_expr_w26_clight lhs in KSAssign lhs' (promote_const_clight (clight_typeof lhs') (norm_expr_w26_clight rhs)) | KSSet tid rhs => KSSet tid (norm_expr_w26_clight rhs)
  | KSCall ret fn args => let fn' := norm_expr_w26_clight fn in KSCall ret fn' (match param_tys_of_fn_btype (clight_typeof fn') with
                      | Some pts => if Nat.eqb (length pts) (length args) then norm_call_args_w26_clight pts args else map norm_expr_w26_clight args | None => map norm_expr_w26_clight args end)
  | KSVolatileLoad r addr ty => KSVolatileLoad r (norm_expr_w26_clight addr) ty | KSVolatileStore addr rhs ty => let dst := btype_strip_volatile ty in
      KSVolatileStore (norm_expr_w26_clight addr) (promote_const_clight dst (strip_implicit_cast_clight dst (norm_expr_w26_clight rhs))) ty
  | KSSeq s1 s2 => KSSeq (norm_stmt_expr_w26_clight ret_ty s1) (norm_stmt_expr_w26_clight ret_ty s2) | KSIf c t f => KSIf (norm_expr_w26_clight c) (norm_stmt_expr_w26_clight ret_ty t) (norm_stmt_expr_w26_clight ret_ty f)
  | KSLoop b i => KSLoop (norm_stmt_expr_w26_clight ret_ty b) (norm_stmt_expr_w26_clight ret_ty i)
  | KSSwitch c cs => KSSwitch (norm_expr_w26_clight c) ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_stmt_expr_w26_clight ret_ty b) :: go tl end) cs)
  | KSReturn (Some e) => KSReturn (Some (promote_const_clight ret_ty (norm_expr_w26_clight e))) | KSLabel l b => KSLabel l (norm_stmt_expr_w26_clight ret_ty b) | other => other
  end.
Fixpoint cil_stmt_has_label (s : cil_stmt) : bool := match s with | CSLabel _ _ => true | CSSeq a b | CSIf _ a b | CSLoop a b => cil_stmt_has_label a || cil_stmt_has_label b
  | CSSwitch _ cs => (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_has_label b || go tl end) cs | _ => false end.
Fixpoint clight_stmt_has_label (s : clight_stmt) : bool := match s with | KSLabel _ _ => true | KSSeq a b | KSIf _ a b | KSLoop a b => clight_stmt_has_label a || clight_stmt_has_label b
  | KSSwitch _ cs => (fix go l := match l with nil => false | (_, b) :: tl => clight_stmt_has_label b || go tl end) cs | _ => false end.
Fixpoint cil_stmt_has_break (s : cil_stmt) : bool := match s with | CSBreak => true | CSSeq a b => cil_stmt_has_break a || cil_stmt_has_break b
  | CSIf _ t f => cil_stmt_has_break t || cil_stmt_has_break f | CSLabel _ b => cil_stmt_has_break b | _ => false end.
Fixpoint clight_stmt_has_break (s : clight_stmt) : bool := match s with | KSBreak => true | KSSeq a b => clight_stmt_has_break a || clight_stmt_has_break b
  | KSIf _ t f => clight_stmt_has_break t || clight_stmt_has_break f | KSLabel _ b => clight_stmt_has_break b | _ => false end.
Definition has_default_case {A : Type} (cs : list (option Z * A)) : bool := existsb (fun p => match fst p with None => true | Some _ => false end) cs.
Fixpoint cil_stmt_always_exits (s : cil_stmt) : bool := match s with | CSReturn _ | CSBreak | CSContinue => true | CSSeq a b => cil_stmt_always_exits a || cil_stmt_always_exits b
  | CSIf _ t f => cil_stmt_always_exits t && cil_stmt_always_exits f | CSLoop b inc => negb (cil_stmt_has_break b) && negb (cil_stmt_has_break inc)
  | CSSwitch _ cs => has_default_case cs && (fix go l := match l with nil => false | (_, b) :: nil => cil_stmt_always_exits b && negb (cil_stmt_has_break b) | (_, b) :: tl => negb (cil_stmt_has_break b) && go tl end) cs | _ => false end.
Fixpoint norm_dead_after_exit_cil (s : cil_stmt) : cil_stmt := match s with
  | CSSeq a b => let a' := norm_dead_after_exit_cil a in if cil_stmt_always_exits a' && negb (cil_stmt_has_label b) then a' else CSSeq a' (norm_dead_after_exit_cil b)
  | CSIf c t f => CSIf c (norm_dead_after_exit_cil t) (norm_dead_after_exit_cil f) | CSLoop b i => CSLoop (norm_dead_after_exit_cil b) (norm_dead_after_exit_cil i)
  | CSSwitch c cs => CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_dead_after_exit_cil b) :: go tl end) cs) | CSLabel l b => CSLabel l (norm_dead_after_exit_cil b) | other => other end.
Fixpoint clight_stmt_always_exits (s : clight_stmt) : bool := match s with | KSReturn _ | KSBreak | KSContinue => true | KSSeq a b => clight_stmt_always_exits a || clight_stmt_always_exits b
  | KSIf _ t f => clight_stmt_always_exits t && clight_stmt_always_exits f
  | KSSwitch _ cs => has_default_case cs && (fix go l := match l with nil => false | (_, b) :: nil => clight_stmt_always_exits b && negb (clight_stmt_has_break b) | (_, b) :: tl => negb (clight_stmt_has_break b) && go tl end) cs | _ => false end.
Fixpoint norm_dead_after_exit_clight (s : clight_stmt) : clight_stmt := match s with
  | KSSeq a b => let a' := norm_dead_after_exit_clight a in if clight_stmt_always_exits a' && negb (clight_stmt_has_label b) then a' else KSSeq a' (norm_dead_after_exit_clight b)
  | KSIf c t f => KSIf c (norm_dead_after_exit_clight t) (norm_dead_after_exit_clight f) | KSLoop b i => KSLoop (norm_dead_after_exit_clight b) (norm_dead_after_exit_clight i)
  | KSSwitch c cs => KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_dead_after_exit_clight b) :: go tl end) cs) | KSLabel l b => KSLabel l (norm_dead_after_exit_clight b) | other => other end.
Definition is_temp_of (tid : ident) (ty : btype) (e : clight_expr) : bool := match e with KETemp t ta => Pos.eqb (pos_of_z t) tid && btype_eqb ta ty | _ => false end.
Definition is_binop_forced_btype (t : btype) : bool := match t with BTint BI32 _ false | BTfloat _ false | BTpointer _ false => true | _ => false end.
Fixpoint expr_forces_temp (tid : ident) (ty : btype) (e : clight_expr) : bool := match e with | KEUnop _ a _ => is_temp_of tid ty a || expr_forces_temp tid ty a
  | KECast a dst => (is_nonvol_scalar_btype dst && is_temp_of tid ty a) || expr_forces_temp tid ty a | KEBinop _ a b _ => (is_binop_forced_btype ty && (is_temp_of tid ty a || is_temp_of tid ty b)) ||
      expr_forces_temp tid ty a || expr_forces_temp tid ty b | KEDeref a _ | KEAddrof a _ | KEField a _ _ => expr_forces_temp tid ty a | _ => false
  end.
Fixpoint stmt_first_forces_temp (ret_ty : btype) (tid : ident) (ty : btype) (s : clight_stmt) : bool := match s with
  | KSAssign lhs rhs => expr_forces_temp tid ty lhs || expr_forces_temp tid ty rhs || (is_temp_of tid ty rhs && btype_eqb (clight_typeof lhs) ty)
  | KSSet _ rhs => expr_forces_temp tid ty rhs
  | KSIf c _ _ => expr_forces_temp tid ty c
  | KSReturn (Some e) => expr_forces_temp tid ty e || (is_temp_of tid ty e && btype_eqb ret_ty ty)
  | KSSeq a _ => stmt_first_forces_temp ret_ty tid ty a
  | _ => false
  end.
Definition strip_forced_set_clight (t : Z) (ty : btype) (s : clight_stmt) : clight_stmt := let strip1 b := match b with
    | KSSet t1 (KECast e tc) => if Z.eqb t1 t && btype_eqb tc ty && btype_eqb (clight_typeof e) ty then KSSet t1 e else b | _ => b end in match s with | KSSet _ _ => strip1 s
  | KSIf c b1 b2 => KSIf c (strip1 b1) (strip1 b2) | other => other
  end.
Definition forced_cast_candidate (s : clight_stmt) : option (Z * btype) := match s with | KSSet t (KECast e ty) => if is_val_id_cast_btype ty && btype_eqb (clight_typeof e) ty then Some (t, ty) else None
  | KSIf _ (KSSet t (KECast e ty)) _ => if is_val_id_cast_btype ty && btype_eqb (clight_typeof e) ty then Some (t, ty) else None
  | KSIf _ _ (KSSet t (KECast e ty)) => if is_val_id_cast_btype ty && btype_eqb (clight_typeof e) ty then Some (t, ty) else None | _ => None
  end.
Fixpoint norm_forced_id_cast_clight (ret_ty : btype) (s : clight_stmt) : clight_stmt := match s with | KSSeq a b => let a' := norm_forced_id_cast_clight ret_ty a in let b' := norm_forced_id_cast_clight ret_ty b in match forced_cast_candidate a' with
      | Some (t, ty) => if stmt_first_forces_temp ret_ty (pos_of_z t) ty b' then KSSeq (strip_forced_set_clight t ty a') b' else KSSeq a' b' | None => KSSeq a' b' end
  | KSIf c t f => KSIf c (norm_forced_id_cast_clight ret_ty t) (norm_forced_id_cast_clight ret_ty f) | KSLoop b i => KSLoop (norm_forced_id_cast_clight ret_ty b) (norm_forced_id_cast_clight ret_ty i)
  | KSSwitch c cs => KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_forced_id_cast_clight ret_ty b) :: go tl end) cs) | KSLabel l b => KSLabel l (norm_forced_id_cast_clight ret_ty b) | other => other
  end.
Definition is_scalar_const_clight (e : clight_expr) : bool := match e with | KEConstInt _ (BTint _ _ false) | KEConstLong _ (BTlong _ false)
  | KEConstFloat32 _ (BTfloat BF32 false) | KEConstFloat64 _ (BTfloat BF64 false) => true | _ => false
  end.
Fixpoint propagate_temp_prefix_clight (t : Z) (ty : btype) (rep : clight_expr) (s : clight_stmt) : option clight_stmt := let tid := pos_of_z t in match s with | KSAssign lhs (KETemp t' ty') =>
      if Pos.eqb (pos_of_z t') tid && btype_eqb ty' ty && negb (sc_expr_reads_id tid lhs) then Some (KSAssign lhs rep) else None | KSSeq (KSAssign lhs (KETemp t' ty')) rest =>
      if Pos.eqb (pos_of_z t') tid && btype_eqb ty' ty && negb (sc_expr_reads_id tid lhs) then match propagate_temp_prefix_clight t ty rep rest with | Some rest' => Some (KSSeq (KSAssign lhs rep) rest')
        | None => if negb (sc_stmt_reads_id tid rest) then Some (KSSeq (KSAssign lhs rep) rest) else None end else None | _ => None
  end.
Fixpoint sc_stmt_live_in (id : ident) (s : clight_stmt) : bool := match s with
  | KSSeq (KSSet t rhs) rest => if Pos.eqb (pos_of_z t) id then sc_expr_reads_id id rhs else sc_expr_reads_id id rhs || sc_stmt_live_in id rest
  | KSSeq a b => sc_stmt_live_in id a || sc_stmt_live_in id b | KSIf c t f => sc_expr_reads_id id c || sc_stmt_live_in id t || sc_stmt_live_in id f
  | KSLoop b i => sc_stmt_live_in id b || sc_stmt_live_in id i
  | KSSwitch c cs => sc_expr_reads_id id c || (fix go l := match l with nil => false | (_, b) :: tl => sc_stmt_live_in id b || go tl end) cs
  | KSLabel _ b => sc_stmt_live_in id b
  | other => sc_stmt_reads_id id other
  end.
Fixpoint sc_cases_live_in (id : ident) (cs : list (option Z * clight_stmt)) : bool := match cs with nil => false | (_, b) :: tl => sc_stmt_live_in id b || sc_cases_live_in id tl end.
Fixpoint norm_chained_assign_clight_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt := match s with | KSSeq (KSSet t rhs) rest => let rest' := norm_chained_assign_clight_aux after rest in
      let can_prop := negb (after (pos_of_z t)) && match rhs with KETemp t1 _ => negb (Pos.eqb (pos_of_z t) (pos_of_z t1)) | _ => is_scalar_const_clight rhs end in
      if can_prop then match propagate_temp_prefix_clight t (clight_typeof rhs) rhs rest' with Some col => col | None => KSSeq (KSSet t rhs) rest' end else KSSeq (KSSet t rhs) rest' | KSSeq a b =>
      let b' := norm_chained_assign_clight_aux after b in KSSeq (norm_chained_assign_clight_aux (fun id => sc_stmt_live_in id b' || after id) a) b'
  | KSIf c t f => KSIf c (norm_chained_assign_clight_aux after t) (norm_chained_assign_clight_aux after f) | KSLoop b i => let la := fun id => sc_stmt_live_in id b || sc_stmt_live_in id i || after id in
      KSLoop (norm_chained_assign_clight_aux la b) (norm_chained_assign_clight_aux la i) | KSSwitch c cs => let la := fun id => sc_cases_live_in id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_chained_assign_clight_aux la b) :: go tl end) cs) | KSLabel l b => KSLabel l (norm_chained_assign_clight_aux after b) | other => other
  end.
Definition norm_chained_assign_clight (s : clight_stmt) : clight_stmt := norm_chained_assign_clight_aux (fun _ => false) s.
Fixpoint cil_expr_reads_id (id : ident) (e : cil_expr) : bool := match e with | CETemp tid _ => Pos.eqb (pos_of_z tid) id
  | CEDeref a _ | CEAddrof a _ | CEUnop _ a _ | CECast a _ | CEField a _ _ | CEBitfield a _ _ => cil_expr_reads_id id a | CEBinop _ a b _ => cil_expr_reads_id id a || cil_expr_reads_id id b
  | CECond c a b _ => cil_expr_reads_id id c || cil_expr_reads_id id a || cil_expr_reads_id id b | _ => false
  end.
Fixpoint cil_lval_reads_id (id : ident) (lv : cil_lval) : bool := match lv with CLVar _ _ => false | CLDeref a _ => cil_expr_reads_id id a | CLField b _ _ | CLBitfield b _ _ => cil_lval_reads_id id b end.
Fixpoint cil_expr_list_reads_id (id : ident) (es : list cil_expr) : bool := match es with nil => false | e :: tl => cil_expr_reads_id id e || cil_expr_list_reads_id id tl end.
Fixpoint cil_stmt_reads_id (id : ident) (s : cil_stmt) : bool := match s with | CSAssign lv r => cil_lval_reads_id id lv || cil_expr_reads_id id r | CSSetTemp _ r => cil_expr_reads_id id r
  | CSCall _ fn args => cil_expr_reads_id id fn || cil_expr_list_reads_id id args | CSVolatileLoad _ a _ => cil_expr_reads_id id a | CSVolatileStore a r _ => cil_expr_reads_id id a || cil_expr_reads_id id r
  | CSSeq a b => cil_stmt_reads_id id a || cil_stmt_reads_id id b | CSIf c t f => cil_expr_reads_id id c || cil_stmt_reads_id id t || cil_stmt_reads_id id f
  | CSLoop b i => cil_stmt_reads_id id b || cil_stmt_reads_id id i | CSSwitch c cs => cil_expr_reads_id id c || (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_reads_id id b || go tl end) cs
  | CSReturn (Some e) => cil_expr_reads_id id e | CSLabel _ b => cil_stmt_reads_id id b | _ => false
  end.
Fixpoint cil_cases_reads_id (id : ident) (cs : list (option Z * cil_stmt)) : bool := match cs with nil => false | (_, b) :: tl => cil_stmt_reads_id id b || cil_cases_reads_id id tl end.
Definition is_scalar_const_cil (e : cil_expr) : bool := match e with | CEConstInt _ (BTint _ _ false) | CEConstLong _ (BTlong _ false)
  | CEConstFloat32 _ (BTfloat BF32 false) | CEConstFloat64 _ (BTfloat BF64 false) => true | _ => false
  end.
Fixpoint propagate_temp_prefix_cil (t : Z) (ty : btype) (rep : cil_expr) (s : cil_stmt) : option cil_stmt := let tid := pos_of_z t in match s with | CSAssign lv (CETemp t' ty') =>
      if Pos.eqb (pos_of_z t') tid && btype_eqb ty' ty && negb (cil_lval_reads_id tid lv) then Some (CSAssign lv rep) else None | CSSeq (CSAssign lv (CETemp t' ty')) rest =>
      if Pos.eqb (pos_of_z t') tid && btype_eqb ty' ty && negb (cil_lval_reads_id tid lv) then match propagate_temp_prefix_cil t ty rep rest with | Some rest' => Some (CSSeq (CSAssign lv rep) rest')
        | None => if negb (cil_stmt_reads_id tid rest) then Some (CSSeq (CSAssign lv rep) rest) else None end else None | _ => None
  end.
Fixpoint cil_stmt_live_in (id : ident) (s : cil_stmt) : bool := match s with
  | CSSeq (CSSetTemp t rhs) rest => if Pos.eqb (pos_of_z t) id then cil_expr_reads_id id rhs else cil_expr_reads_id id rhs || cil_stmt_live_in id rest
  | CSSeq a b => cil_stmt_live_in id a || cil_stmt_live_in id b | CSIf c t f => cil_expr_reads_id id c || cil_stmt_live_in id t || cil_stmt_live_in id f
  | CSLoop b i => cil_stmt_live_in id b || cil_stmt_live_in id i
  | CSSwitch c cs => cil_expr_reads_id id c || (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_live_in id b || go tl end) cs
  | CSLabel _ b => cil_stmt_live_in id b
  | other => cil_stmt_reads_id id other
  end.
Fixpoint cil_cases_live_in (id : ident) (cs : list (option Z * cil_stmt)) : bool := match cs with nil => false | (_, b) :: tl => cil_stmt_live_in id b || cil_cases_live_in id tl end.
Fixpoint norm_chained_assign_cil_aux (after : ident -> bool) (s : cil_stmt) : cil_stmt := match s with | CSSeq (CSSetTemp t rhs) rest => let rest' := norm_chained_assign_cil_aux after rest in
      let can_prop := negb (after (pos_of_z t)) && match rhs with CETemp t1 _ => negb (Pos.eqb (pos_of_z t) (pos_of_z t1)) | _ => is_scalar_const_cil rhs end in
      if can_prop then match propagate_temp_prefix_cil t (cil_typeof rhs) rhs rest' with Some col => col | None => CSSeq (CSSetTemp t rhs) rest' end else CSSeq (CSSetTemp t rhs) rest' | CSSeq a b =>
      let b' := norm_chained_assign_cil_aux after b in CSSeq (norm_chained_assign_cil_aux (fun id => cil_stmt_live_in id b || after id) a) b'
  | CSIf c t f => CSIf c (norm_chained_assign_cil_aux after t) (norm_chained_assign_cil_aux after f) | CSLoop b i => let la := fun id => cil_stmt_live_in id b || cil_stmt_live_in id i || after id in
      CSLoop (norm_chained_assign_cil_aux la b) (norm_chained_assign_cil_aux la i) | CSSwitch c cs => let la := fun id => cil_cases_live_in id cs || after id in
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_chained_assign_cil_aux la b) :: go tl end) cs) | CSLabel l b => CSLabel l (norm_chained_assign_cil_aux after b) | other => other
  end.
Definition norm_chained_assign_cil (s : cil_stmt) : cil_stmt := norm_chained_assign_cil_aux (fun _ => false) s.
Definition is_norm_scalar_const_cil (c : cil_expr) (ty : btype) : bool := match c with | CEConstInt v (BTint sz sg false) => btype_eqb (BTint sz sg false) ty && z_in_int_btype v ty
  | CEConstLong _ (BTlong sg false) => btype_eqb (BTlong sg false) ty | CEConstFloat32 _ (BTfloat BF32 false) => btype_eqb (BTfloat BF32 false) ty
  | CEConstFloat64 _ (BTfloat BF64 false) => btype_eqb (BTfloat BF64 false) ty | _ => false
  end.
Definition pure_lval_matches_expr (lv : cil_lval) (rhs : cil_expr) : bool := match lv, rhs with | CLVar x t1, CEVar x' t2 => is_nonvol_scalar_btype t1 && Z.eqb x x' && btype_eqb t1 t2
  | CLDeref (CEBinop BAdd (CEVar arr (BTarray elem len false)) (CEConstInt k (BTint BI32 sg false)) (BTpointer elem2 false)) ty,
    CEDeref (CEBinop BAdd (CEVar arr' (BTarray elem' len' false)) (CEConstInt k' (BTint BI32 sg' false)) (BTpointer elem2' false)) ty' => is_nonvol_scalar_btype ty && Z.eqb arr arr' && Z.eqb len len' && Z.eqb k k' &&
      bsignedness_eqb sg sg' && btype_eqb elem ty && btype_eqb elem2 ty && btype_eqb elem' ty && btype_eqb elem2' ty && btype_eqb ty' ty | _, _ => false
  end.
Definition rewrite_head_load_const (lv : cil_lval) (c : cil_expr) (s : cil_stmt) : cil_stmt := if is_norm_scalar_const_cil c (cil_lval_typeof lv) then match s with
    | CSAssign lv2 rhs => if pure_lval_matches_expr lv rhs then CSAssign lv2 c else s | CSSeq (CSAssign lv2 rhs) tail => if pure_lval_matches_expr lv rhs then CSSeq (CSAssign lv2 c) tail else s | _ => s end else s.
Fixpoint norm_store_load_const_cil (s : cil_stmt) : cil_stmt := match s with | CSSeq (CSAssign lv c) b => CSSeq (CSAssign lv c) (rewrite_head_load_const lv c (norm_store_load_const_cil b))
  | CSSeq a b => CSSeq (norm_store_load_const_cil a) (norm_store_load_const_cil b) | CSIf c t f => CSIf c (norm_store_load_const_cil t) (norm_store_load_const_cil f)
  | CSLoop b i => CSLoop (norm_store_load_const_cil b) (norm_store_load_const_cil i)
  | CSSwitch c cs => CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_store_load_const_cil b) :: go tl end) cs) | CSLabel l b => CSLabel l (norm_store_load_const_cil b) | other => other
  end.
Fixpoint is_pure_nonvol_cil_expr (e : cil_expr) : bool := match e with | CEVar _ ty | CETemp _ ty | CEConstInt _ ty | CEConstLong _ ty | CEConstFloat32 _ ty | CEConstFloat64 _ ty => negb (btype_volatile ty)
  | CECast a ty => negb (btype_volatile ty) && is_pure_nonvol_cil_expr a | _ => false
  end.
Fixpoint norm_dead_temp_cil (after : ident -> bool) (s : cil_stmt) : cil_stmt := match s with | CSSetTemp tid e => if negb (after (pos_of_z tid)) && is_pure_nonvol_cil_expr e then CSSkip else CSSetTemp tid e
  | CSSeq a b => let b' := norm_dead_temp_cil after b in let a' := norm_dead_temp_cil (fun id => cil_stmt_reads_id id b || after id) a in match a' with CSSkip => b' | _ => CSSeq a' b' end
  | CSIf c t f => CSIf c (norm_dead_temp_cil after t) (norm_dead_temp_cil after f) | CSLoop b inc => let la := fun id => cil_stmt_reads_id id b || cil_stmt_reads_id id inc || after id in
      CSLoop (norm_dead_temp_cil la b) (norm_dead_temp_cil la inc) | CSSwitch c cs => let la := fun id => cil_cases_reads_id id cs || after id in
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_dead_temp_cil la b) :: go tl end) cs) | CSLabel l b => CSLabel l (norm_dead_temp_cil after b) | other => other
  end.
Definition norm_dead_unused_temp_cil (s : cil_stmt) : cil_stmt := norm_dead_temp_cil (fun _ => false) s.
Definition norm_cil_stmt_w26 (ret_ty : btype) (s : cil_stmt) : cil_stmt := norm_reassoc_cil (norm_dead_unused_temp_cil (norm_store_load_const_cil (norm_chained_assign_cil (norm_dead_after_exit_cil
            (norm_stmt_expr_w26_cil ret_ty (norm_expr_cil_stmt ret_ty s)))))).
Definition norm_clight_stmt_w26 (ret_ty : btype) (s : clight_stmt) : clight_stmt := norm_reassoc_clight (norm_chained_assign_clight (norm_forced_id_cast_clight ret_ty (norm_dead_after_exit_clight
          (norm_stmt_expr_w26_clight ret_ty (norm_expr_clight_stmt ret_ty s))))).
Definition norm_cil_expr_full (e : cil_expr) : cil_expr := norm_expr_w26_cil (norm_expr_cil e).
Definition norm_clight_expr_full (e : clight_expr) : clight_expr := norm_expr_w26_clight (norm_expr_clight e).
Definition norm_cil_function_stmt (cf : cil_function) : cil_function := mk_cil_function (cf_id cf) (cf_return cf) (cf_params cf) (cf_vars cf)
    (norm_cil_stmt_w26 (cf_return cf) (norm_cil_body (cf_return cf) (cf_body cf))).
Definition norm_clight_function_stmt (kf : clight_function) : clight_function := mk_clight_function (kf_id kf) (kf_return kf) (kf_params kf) (kf_vars kf) (kf_temps kf)
    (norm_clight_stmt_w26 (kf_return kf) (norm_clight_body (kf_body kf))).
Definition norm_cil_program_stmt (cp : cil_program) : cil_program := mk_cil_program (cp_machdep cp) (cp_composites cp) (cp_globals cp) (map norm_cil_function_stmt (cp_functions cp)) (cp_main cp).
Definition norm_clight_program_stmt (kp : clight_program) : clight_program := mk_clight_program (kp_target kp) (kp_composites kp) (kp_globals kp) (map norm_clight_function_stmt (kp_functions kp)) (kp_main kp).
Definition norm_tu_unit_stmt (u : tu_unit) : tu_unit := mk_tu_unit (tu_id u) (norm_cil_program_stmt (tu_cil u)) (norm_clight_program_stmt (tu_clight u)) (tu_exports u) (tu_imports u).

(* ========================================================================= *)
(* 2. Shared helpers (te_agree + generic labeled-statement simulation)       *)
(* ========================================================================= *)
Definition val_id_cast (ty : btype) (v : val) : Prop := forall m, Cop.sem_cast v (to_ctype ty) (to_ctype ty) m = Some v.
Lemma te_agree_on_mono : forall (P Q : ident -> Prop) le1 le2, (forall id, Q id -> P id) -> te_agree_on P le1 le2 -> te_agree_on Q le1 le2.
Proof. intros P Q le1 le2 Hsub H id Hid; apply H, Hsub, Hid. Qed.
Lemma te_agree_on_trans : forall P le1 le2 le3, te_agree_on P le1 le2 -> te_agree_on P le2 le3 -> te_agree_on P le1 le3.
Proof. intros P le1 le2 le3 H1 H2 id Hid; rewrite (H1 id Hid); apply H2, Hid. Qed.
Lemma orb_l : forall a b, a = true -> a || b = true.
Proof. intros [] b H; [reflexivity | discriminate]. Qed.
Lemma orb_r : forall a b, b = true -> a || b = true.
Proof. intros a [] H; [apply orb_true_r | discriminate]. Qed.
Fixpoint ls_rel (R : Clight.statement -> Clight.statement -> Prop) (l1 l2 : Clight.labeled_statements) : Prop := match l1, l2 with | Clight.LSnil, Clight.LSnil => True
  | Clight.LScons k1 b1 t1, Clight.LScons k2 b2 t2 => k1 = k2 /\ R b1 b2 /\ ls_rel R t1 t2 | _, _ => False
  end.
Lemma select_switch_rel : forall R l1 l2 n, ls_rel R l1 l2 -> ls_rel R (Clight.select_switch n l1) (Clight.select_switch n l2).
Proof. intros R l1 l2 n Hr; unfold Clight.select_switch. assert (Hdef : forall a b, ls_rel R a b -> ls_rel R (Clight.select_switch_default a) (Clight.select_switch_default b))
    by (induction a as [|o s1 a IHa]; destruct b as [|o2 s2 b]; simpl; intro H; try contradiction; [exact I | destruct H as [-> [Hb Ht]]; destruct o2; [apply IHa; exact Ht | repeat split; assumption]]).
  assert (Hsc : forall a b, ls_rel R a b -> match Clight.select_switch_case n a, Clight.select_switch_case n b with | None, None => True | Some r1, Some r2 => ls_rel R r1 r2 | _, _ => False end)
    by (induction a as [|o s1 a IHa]; destruct b as [|o2 s2 b]; simpl; intro H; try contradiction; [exact I | destruct H as [-> [Hb Ht]]; destruct o2 as [z|]; [destruct (zeq z n); [repeat split; assumption | apply IHa; exact Ht] | apply IHa; exact Ht]]).
  pose proof (Hsc l1 l2 Hr) as H; destruct (Clight.select_switch_case n l1), (Clight.select_switch_case n l2); try contradiction; [exact H | apply Hdef; exact Hr]. Qed.
Lemma seq_of_ls_te_sim : forall fe ge e (P : ident -> Prop) l1 l2, ls_rel (fun b1 b2 => forall le1 le2 m tr le1' m' out, ClightBigstep.exec_stmt fe ge e le1 m b1 tr le1' m' out -> te_agree_on P le1 le2 ->
    exists le2', ClightBigstep.exec_stmt fe ge e le2 m b2 tr le2' m' out /\ te_agree_on P le1' le2') l1 l2 -> forall le1 le2 m tr le1' m' out,
    ClightBigstep.exec_stmt fe ge e le1 m (Clight.seq_of_labeled_statement l1) tr le1' m' out -> te_agree_on P le1 le2 ->
    exists le2', ClightBigstep.exec_stmt fe ge e le2 m (Clight.seq_of_labeled_statement l2) tr le2' m' out /\ te_agree_on P le1' le2'.
Proof. intros fe ge e P l1; induction l1 as [|o s1 l1 IHl1]; destruct l2 as [|o2 s2 l2]; simpl; intros Hr le1 le2 m tr le1' m' out Hs Hag; try contradiction.
  - inv Hs; exists le2; split; [constructor | exact Hag].
  - destruct Hr as [-> [Hb Ht]]; destruct o2; simpl in *; inv Hs;
      [ match goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ s1 _ _ _ _, Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement l1) _ _ _ _ |- _ =>
          destruct (Hb _ _ _ _ _ _ _ Hs1 Hag) as [le2m [H1 Hag1]]; destruct (IHl1 _ Ht _ _ _ _ _ _ _ Hs2 Hag1) as [le2' [H2' Hag2]]; exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2] end
      | match goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
          destruct (Hb _ _ _ _ _ _ _ Hs1 Hag) as [le2' [H1 Hag1]]; exists le2'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Hag1] end
      | match goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ s1 _ _ _ _, Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement l1) _ _ _ _ |- _ =>
          destruct (Hb _ _ _ _ _ _ _ Hs1 Hag) as [le2m [H1 Hag1]]; destruct (IHl1 _ Ht _ _ _ _ _ _ _ Hs2 Hag1) as [le2' [H2' Hag2]]; exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2] end
      | match goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
          destruct (Hb _ _ _ _ _ _ _ Hs1 Hag) as [le2' [H1 Hag1]]; exists le2'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Hag1] end ]. Qed.
Lemma seq_of_ls_exact_sim : forall fe ge e l1 l2, ls_rel (fun b1 b2 => forall le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m b1 tr le' m' out -> ClightBigstep.exec_stmt fe ge e le m b2 tr le' m' out) l1 l2 ->
  forall le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m (Clight.seq_of_labeled_statement l1) tr le' m' out -> ClightBigstep.exec_stmt fe ge e le m (Clight.seq_of_labeled_statement l2) tr le' m' out.
Proof. intros fe ge e l1; induction l1 as [|o s1 l1 IHl1]; destruct l2 as [|o2 s2 l2]; simpl; intros Hr le m tr le' m' out Hs; try contradiction; [exact Hs | ].
  destruct Hr as [-> [Hb Ht]]; destruct o2; simpl in *; inv Hs; try (eapply ClightBigstep.exec_Sseq_1; [apply Hb | apply IHl1]; eassumption); try (eapply ClightBigstep.exec_Sseq_2; [apply Hb; eassumption | assumption]). Qed.
Lemma exec_Sloop_exact_sim : forall fe ge e b1 b2 i1 i2, (forall le m t le' m' out, ClightBigstep.exec_stmt fe ge e le m b1 t le' m' out -> ClightBigstep.exec_stmt fe ge e le m b2 t le' m' out) ->
  (forall le m t le' m' out, ClightBigstep.exec_stmt fe ge e le m i1 t le' m' out -> ClightBigstep.exec_stmt fe ge e le m i2 t le' m' out) ->
  forall le m t le' m' out, ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop b1 i1) t le' m' out -> ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop b2 i2) t le' m' out.
Proof. intros fe ge e b1 b2 i1 i2 Hb Hi le m t le' m' out Hexec; remember (Clight.Sloop b1 i1) as sl eqn:Esl; revert b1 i1 Esl Hb Hi.
  induction Hexec using ClightBigstep.exec_stmt_ind2 with (P0 := fun _ _ _ _ _ _ => True); try exact I; intros b1 i1 Esl Hb Hi; try discriminate; injection Esl as Eb Ei; subst;
    [ eapply ClightBigstep.exec_Sloop_stop1; [apply Hb; exact Hexec | exact H] | eapply ClightBigstep.exec_Sloop_stop2; [apply Hb; exact Hexec1 | exact H | apply Hi; exact Hexec2 | exact H0]
    | eapply ClightBigstep.exec_Sloop_loop; [apply Hb; exact Hexec1 | exact H | apply Hi; exact Hexec2 | eapply IHHexec3; [reflexivity | exact Hb | exact Hi]] ]. Qed.
Lemma exec_Sloop_te_sim : forall fe ge e (P : ident -> Prop) b1 b2 i1 i2,
  (forall le1 le2 m t le1' m' out, ClightBigstep.exec_stmt fe ge e le1 m b1 t le1' m' out -> te_agree_on P le1 le2 -> exists le2', ClightBigstep.exec_stmt fe ge e le2 m b2 t le2' m' out /\ te_agree_on P le1' le2') ->
  (forall le1 le2 m t le1' m' out, ClightBigstep.exec_stmt fe ge e le1 m i1 t le1' m' out -> te_agree_on P le1 le2 -> exists le2', ClightBigstep.exec_stmt fe ge e le2 m i2 t le2' m' out /\ te_agree_on P le1' le2') ->
  forall le1 le2 m t le1' m' out, ClightBigstep.exec_stmt fe ge e le1 m (Clight.Sloop b1 i1) t le1' m' out -> te_agree_on P le1 le2 ->
  exists le2', ClightBigstep.exec_stmt fe ge e le2 m (Clight.Sloop b2 i2) t le2' m' out /\ te_agree_on P le1' le2'.
Proof. intros fe ge e P b1 b2 i1 i2 Hb Hi le1 le2 m t le1' m' out Hexec; remember (Clight.Sloop b1 i1) as sl eqn:Esl; revert b1 i1 Esl Hb Hi le2.
  induction Hexec using ClightBigstep.exec_stmt_ind2 with (P0 := fun _ _ _ _ _ _ => True); try exact I; intros b1 i1 Esl Hb Hi leB Hag; try discriminate; injection Esl as Eb Ei; subst.
  - destruct (Hb _ _ _ _ _ _ _ Hexec Hag) as [leB' [H1 Hag1]]; exists leB'; split; [eapply ClightBigstep.exec_Sloop_stop1; eassumption | exact Hag1].
  - destruct (Hb _ _ _ _ _ _ _ Hexec1 Hag) as [leB1 [H1 Hag1]]; destruct (Hi _ _ _ _ _ _ _ Hexec2 Hag1) as [leB2 [H2 Hag2]]; exists leB2; split; [eapply ClightBigstep.exec_Sloop_stop2; eassumption | exact Hag2].
  - destruct (Hb _ _ _ _ _ _ _ Hexec1 Hag) as [leB1 [H1 Hag1]]; destruct (Hi _ _ _ _ _ _ _ Hexec2 Hag1) as [leB2 [H2 Hag2]]; destruct (IHHexec3 _ _ eq_refl Hb Hi leB2 Hag2) as [leB3 [H3 Hag3]]; exists leB3; split; [eapply ClightBigstep.exec_Sloop_loop; eassumption | exact Hag3].
Qed.

(* ========================================================================= *)
(* 3. Soundness of Pass A: identity cast, UAC const promotion, vstore cast   *)
(* ========================================================================= *)
Lemma sem_cast_strip_volatile_dst : forall v t1 ty m, Cop.sem_cast v t1 (to_ctype ty) m = Cop.sem_cast v t1 (to_ctype (btype_strip_volatile ty)) m.
Proof. intros v t1 ty m; destruct ty; reflexivity. Qed.
Lemma sem_cast_val_id_self : forall v ty m v', is_val_id_cast_btype ty = true -> Cop.sem_cast v (to_ctype ty) (to_ctype ty) m = Some v' -> v' = v /\ val_id_cast ty v.
Proof. intros v ty m v' Hty Hc; destruct ty as [|sz sg vol|sg vol|fsz vol|el vol| | | |]; simpl in Hty; try discriminate; try destruct sz; try destruct fsz; try destruct sg; try destruct vol; try discriminate;
    simpl in Hc; destruct v; simpl in Hc; try discriminate; inv Hc; (split; [reflexivity | intro m2; reflexivity]). Qed.
Lemma eval_unop_val_id_cast : forall ge eenv le m op a ta ty v, Clight.eval_expr ge eenv le m (Clight.Eunop (to_clight_unop op) a (to_ctype ty)) v -> Clight.typeof a = to_ctype ta -> unop_self_norm_ok op ta ty = true ->
  val_id_cast ty v.
Proof. intros ge eenv le m op a ta ty v Hev Hta Hok. inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]. destruct op; simpl in *.
  - destruct ty as [|sz sg vol| | | | | | |]; try destruct sz; try destruct vol; try discriminate.
    unfold Cop.sem_notbool in H4; destruct (Cop.bool_val v1 (Clight.typeof a) m) as [b|]; try discriminate; inv H4; intro m2; destruct b, sg; reflexivity.
  - apply andb_true_iff in Hok; destruct Hok as [Heq Ht]; apply btype_eqb_eq in Heq; subst ta; rewrite Hta in H4. destruct ty as [|sz sg vol|sg vol| | | | | |]; try destruct sz; try destruct vol; try discriminate;
      unfold Cop.sem_notint in H4; destruct sg; simpl in H4; destruct v1; try discriminate; inv H4; intro m2; reflexivity.
  - apply andb_true_iff in Hok; destruct Hok as [Heq Ht]; apply btype_eqb_eq in Heq; subst ta; rewrite Hta in H4.
    destruct ty as [|sz sg vol|sg vol|fsz vol| | | | |]; try destruct sz; try destruct fsz; try destruct vol; try discriminate;
      unfold Cop.sem_neg in H4; try destruct sg; simpl in H4; destruct v1; try discriminate; inv H4; intro m2; reflexivity.
  - destruct ty as [| | |fsz vol| | | | |]; try destruct fsz; try destruct vol; try discriminate.
    unfold Cop.sem_absfloat in H4; destruct (Cop.classify_neg (Clight.typeof a)); destruct v1; try discriminate; inv H4; intro m2; reflexivity. Qed.
Lemma sem_cast_int_int_ok : forall z sz1 sg1 sz2 sg2 m, z_in_int_btype z (BTint sz1 sg1 false) = true -> z_in_int_btype z (BTint sz2 sg2 false) = true ->
  Cop.sem_cast (Vint (Int.repr z)) (to_ctype (BTint sz1 sg1 false)) (to_ctype (BTint sz2 sg2 false)) m = Some (Vint (Int.repr z)).
Proof. intros z sz1 sg1 sz2 sg2 m H1 H2; destruct sz1, sg1, sz2, sg2; simpl; unfold Cop.sem_cast; simpl; try reflexivity; try (f_equal; f_equal; apply (z_in_int_btype_int_cast z _ _ _ _ H1 H2));
    try (simpl in H2; discriminate); simpl in H2; apply orb_true_iff in H2; destruct H2 as [E|E]; apply Z.eqb_eq in E; subst z; reflexivity. Qed.
Lemma sem_cast_int_long_ok : forall z sz1 sg1 sg2 m, z_in_int_btype z (BTint sz1 sg1 false) = true ->
  Cop.sem_cast (Vint (Int.repr z)) (to_ctype (BTint sz1 sg1 false)) (to_ctype (BTlong sg2 false)) m = Some (Vlong (Int64.repr z)).
Proof. intros z sz1 sg1 sg2 m H1; destruct sz1, sg1, sg2; simpl; unfold Cop.sem_cast; simpl; try (simpl in H1; discriminate); f_equal; f_equal; apply (z_in_int_btype_to_long z _ _ H1). Qed.
Lemma sem_cast_long_int_ok : forall z sg1 sz2 sg2 m, z_in_int_btype z (BTlong sg1 false) = true -> z_in_int_btype z (BTint sz2 sg2 false) = true ->
  Cop.sem_cast (Vlong (Int64.repr z)) (to_ctype (BTlong sg1 false)) (to_ctype (BTint sz2 sg2 false)) m = Some (Vint (Int.repr z)).
Proof. intros z sg1 sz2 sg2 m H1 H2; destruct sz2; [| | | destruct sg2; [simpl in H2; discriminate | destruct sg1; simpl in H2; apply orb_true_iff in H2; destruct H2 as [E|E]; apply Z.eqb_eq in E; subst z; reflexivity]];
    unfold Cop.sem_cast; simpl; destruct (Ctypes.intsize_eq _ Ctypes.IBool); try discriminate; f_equal; f_equal; [ exact (z_in_int_btype_long_to_int z sg1 BI8 sg2 H1 H2)
    | exact (z_in_int_btype_long_to_int z sg1 BI16 sg2 H1 H2) | exact (z_in_int_btype_long_to_int z sg1 BI32 sg2 H1 H2) ]. Qed.
Lemma sem_cast_int_float_ok : forall z sz1 sg1 m, z_in_int_btype z (BTint sz1 sg1 false) = true ->
  Cop.sem_cast (Vint (Int.repr z)) (to_ctype (BTint sz1 sg1 false)) (to_ctype (BTfloat BF64 false)) m = Some (Vfloat (Float.of_bits (Int64.repr (z_to_f64_bits z)))).
Proof. intros z sz1 sg1 m H1; destruct sz1, sg1; simpl; unfold Cop.sem_cast; simpl; try (simpl in H1; discriminate); f_equal; f_equal; apply (z_in_int_btype_cast_int_float z _ _ H1). Qed.
Lemma sem_cast_int_single_ok : forall z sz1 sg1 m, z_in_int_btype z (BTint sz1 sg1 false) = true -> Z.abs z < 16777216 ->
  Cop.sem_cast (Vint (Int.repr z)) (to_ctype (BTint sz1 sg1 false)) (to_ctype (BTfloat BF32 false)) m = Some (Vsingle (Float32.of_bits (Int.repr (z_to_f32_bits z)))).
Proof. intros z sz1 sg1 m H1 Hs; destruct sz1, sg1; simpl; unfold Cop.sem_cast; simpl; try (simpl in H1; discriminate); f_equal; f_equal; apply (z_in_int_btype_cast_int_single z _ _ H1 Hs). Qed.
Lemma is_self_norm_clight_sound : forall ge eenv le m e ty v, is_self_norm_clight e ty = true -> Clight.eval_expr ge eenv le m (to_clight_expr e) v -> Cop.sem_cast v (to_ctype ty) (to_ctype ty) m = Some v.
Proof. intros ge eenv le m e ty v Hsn Hev; unfold is_self_norm_clight in Hsn; apply andb_true_iff in Hsn; destruct Hsn as [Ht Hb]; apply btype_eqb_eq in Ht; subst ty. destruct e; try discriminate.
  - destruct ty as [|sz sg vol| | | | | | |]; try destruct vol; try discriminate. inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]. apply (sem_cast_int_int_ok _ sz sg sz sg m Hb Hb).
  - destruct ty as [| |sg vol| | | | | |]; try destruct vol; try discriminate; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; destruct sg; reflexivity.
  - destruct ty as [| | |fsz vol| | | | |]; try destruct fsz; try destruct vol; try discriminate; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; reflexivity.
  - destruct ty as [| | |fsz vol| | | | |]; try destruct fsz; try destruct vol; try discriminate; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; reflexivity.
  - destruct ty as [| | | |el vol| | | |]; try destruct vol; try discriminate; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; reflexivity.
  - apply (eval_unop_val_id_cast ge eenv le m op (to_clight_expr e) (clight_typeof e) ty v Hev (to_clight_expr_typeof e) Hb m).
  - inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; eapply sem_cast_idempotent_scalar; [exact Hb | eassumption].
  - destruct ty as [| |sg vol| | | | | |]; try destruct sg; try destruct vol; try discriminate; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; reflexivity.
  - destruct ty as [| |sg vol| | | | | |]; try destruct sg; try destruct vol; try discriminate; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; reflexivity. Qed.
Lemma cil_to_clight_bridge_typeof : forall e, clight_typeof (cil_to_clight_bridge_expr e) = cil_typeof e.
Proof. destruct e; reflexivity. Qed.
Lemma is_self_norm_cil_bridge : forall e ty, is_self_norm_cil e ty = true -> is_self_norm_clight (cil_to_clight_bridge_expr e) ty = true.
Proof. intros e ty H; unfold is_self_norm_cil, is_self_norm_clight in *; rewrite cil_to_clight_bridge_typeof.
  destruct e; simpl in *; try rewrite cil_to_clight_bridge_typeof; try (rewrite andb_false_r in H; discriminate); exact H. Qed.
Lemma promote_const_clight_eval : forall ge eenv le m dst_ty a v1, Clight.eval_expr ge eenv le m (to_clight_expr a) v1 -> exists v1', Clight.eval_expr ge eenv le m (to_clight_expr (promote_const_clight dst_ty a)) v1' /\
    (promote_const_clight dst_ty a = a /\ v1' = v1 \/ clight_typeof (promote_const_clight dst_ty a) = dst_ty /\ is_nonvol_scalar_btype dst_ty = true /\
     Cop.sem_cast v1 (Clight.typeof (to_clight_expr a)) (to_ctype dst_ty) m = Some v1').
Proof. intros ge eenv le m dst_ty a v1 Hev. destruct a as [z t|z t| | | | | | | | | | | |]; simpl; try (exists v1; split; [exact Hev | left; auto]).
  - destruct t as [|sz1 sg1 vol1| | | | | | |]; try destruct vol1; try (exists v1; split; [exact Hev | left; auto]).
    destruct (z_in_int_btype z (BTint sz1 sg1 false)) eqn:Hin1; [|exists v1; split; [exact Hev | left; auto]]. inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    destruct dst_ty as [|sz2 sg2 vol2|sg2 vol2|fsz2 vol2| | | | |]; try destruct fsz2; try destruct vol2; try (exists (Vint (Int.repr z)); split; [constructor | left; auto]).
    + destruct (z_in_int_btype z (BTint sz2 sg2 false)) eqn:Hin2; [|exists (Vint (Int.repr z)); split; [constructor | left; auto]].
      exists (Vint (Int.repr z)); split; [constructor | right; repeat split; try reflexivity; apply (sem_cast_int_int_ok z sz1 sg1 sz2 sg2 m Hin1 Hin2)].
    + destruct (z_in_int_btype z (BTlong sg2 false)) eqn:Hin2; [|exists (Vint (Int.repr z)); split; [constructor | left; auto]].
      exists (Vlong (Int64.repr z)); split; [constructor | right; repeat split; try reflexivity; apply (sem_cast_int_long_ok z sz1 sg1 sg2 m Hin1)].
    + destruct (Z.ltb (Z.abs z) 16777216) eqn:Hlt; [exists (Vsingle (Float32.of_bits (Int.repr (z_to_f32_bits z)))); split; [constructor | right; repeat split; try reflexivity; apply (sem_cast_int_single_ok z sz1 sg1 m Hin1 (proj1 (Z.ltb_lt _ _) Hlt))] | exists (Vint (Int.repr z)); split; [constructor | left; auto]].
    + exists (Vfloat (Float.of_bits (Int64.repr (z_to_f64_bits z)))); split; [constructor | right; repeat split; try reflexivity; apply (sem_cast_int_float_ok z sz1 sg1 m Hin1)].
  - destruct t as [| |sg1 vol1| | | | | |]; try destruct vol1; try (exists v1; split; [exact Hev | left; auto]). destruct (z_in_int_btype z (BTlong sg1 false)) eqn:Hin1; [|exists v1; split; [exact Hev | left; auto]].
    inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]. destruct dst_ty as [|sz2 sg2 vol2|sg2 vol2| | | | | |]; try destruct vol2;
      try (exists (Vlong (Int64.repr z)); split; [constructor | left; auto]).
    + destruct (z_in_int_btype z (BTint sz2 sg2 false)) eqn:Hin2; [|exists (Vlong (Int64.repr z)); split; [constructor | left; auto]].
      exists (Vint (Int.repr z)); split; [constructor | right; repeat split; try reflexivity; apply (sem_cast_long_int_ok z sg1 sz2 sg2 m Hin1 Hin2)].
    + destruct (z_in_int_btype z (BTlong sg2 false)) eqn:Hin2; [|exists (Vlong (Int64.repr z)); split; [constructor | left; auto]].
      exists (Vlong (Int64.repr z)); split; [constructor | right; repeat split; try reflexivity; destruct sg1, sg2; reflexivity]. Qed.
Lemma promote_const_clight_eval_rev : forall ge eenv le m dst_ty a v1', Clight.eval_expr ge eenv le m (to_clight_expr (promote_const_clight dst_ty a)) v1' -> exists v1,
    Clight.eval_expr ge eenv le m (to_clight_expr a) v1 /\ (promote_const_clight dst_ty a = a /\ v1' = v1 \/ clight_typeof (promote_const_clight dst_ty a) = dst_ty /\ is_nonvol_scalar_btype dst_ty = true /\
     Cop.sem_cast v1 (Clight.typeof (to_clight_expr a)) (to_ctype dst_ty) m = Some v1').
Proof. intros ge eenv le m dst_ty a v1' Hev. destruct a as [z t|z t| | | | | | | | | | | |]; simpl in *; try (exists v1'; split; [exact Hev | left; auto]).
  - destruct t as [|sz1 sg1 vol1| | | | | | |]; try destruct vol1; try (exists v1'; split; [exact Hev | left; auto]).
    destruct (z_in_int_btype z (BTint sz1 sg1 false)) eqn:Hin1; [|exists v1'; split; [exact Hev | left; auto]].
    destruct dst_ty as [|sz2 sg2 vol2|sg2 vol2|fsz2 vol2| | | | |]; try destruct fsz2; try destruct vol2; try (exists v1'; split; [exact Hev | left; auto]).
    + destruct (z_in_int_btype z (BTint sz2 sg2 false)) eqn:Hin2; [|exists v1'; split; [exact Hev | left; auto]]. inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      exists (Vint (Int.repr z)); split; [constructor | right; repeat split; try reflexivity; apply (sem_cast_int_int_ok z sz1 sg1 sz2 sg2 m Hin1 Hin2)].
    + destruct (z_in_int_btype z (BTlong sg2 false)) eqn:Hin2; [|exists v1'; split; [exact Hev | left; auto]]. inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      exists (Vint (Int.repr z)); split; [constructor | right; repeat split; try reflexivity; apply (sem_cast_int_long_ok z sz1 sg1 sg2 m Hin1)].
    + destruct (Z.ltb (Z.abs z) 16777216) eqn:Hlt; [inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; exists (Vint (Int.repr z)); split; [constructor | right; repeat split; try reflexivity; apply (sem_cast_int_single_ok z sz1 sg1 m Hin1 (proj1 (Z.ltb_lt _ _) Hlt))] | exists v1'; split; [exact Hev | left; auto]].
    + inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; exists (Vint (Int.repr z)); split; [constructor | right; repeat split; try reflexivity; apply (sem_cast_int_float_ok z sz1 sg1 m Hin1)].
  - destruct t as [| |sg1 vol1| | | | | |]; try destruct vol1; try (exists v1'; split; [exact Hev | left; auto]). destruct (z_in_int_btype z (BTlong sg1 false)) eqn:Hin1; [|exists v1'; split; [exact Hev | left; auto]].
    destruct dst_ty as [|sz2 sg2 vol2|sg2 vol2| | | | | |]; try destruct vol2; try (exists v1'; split; [exact Hev | left; auto]).
    + destruct (z_in_int_btype z (BTint sz2 sg2 false)) eqn:Hin2; [|exists v1'; split; [exact Hev | left; auto]]. inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      exists (Vlong (Int64.repr z)); split; [constructor | right; repeat split; try reflexivity; apply (sem_cast_long_int_ok z sg1 sz2 sg2 m Hin1 Hin2)].
    + destruct (z_in_int_btype z (BTlong sg2 false)) eqn:Hin2; [|exists v1'; split; [exact Hev | left; auto]]. inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      exists (Vlong (Int64.repr z)); split; [constructor | right; repeat split; try reflexivity; destruct sg1, sg2; reflexivity]. Qed.
Lemma promote_const_clight_cast_equiv : forall ge eenv le m dst_ty a v2, (exists v1, Clight.eval_expr ge eenv le m (to_clight_expr a) v1 /\
              Cop.sem_cast v1 (Clight.typeof (to_clight_expr a)) (to_ctype dst_ty) m = Some v2) <-> (exists v1', Clight.eval_expr ge eenv le m (to_clight_expr (promote_const_clight dst_ty a)) v1' /\
               Cop.sem_cast v1' (Clight.typeof (to_clight_expr (promote_const_clight dst_ty a))) (to_ctype dst_ty) m = Some v2).
Proof. intros ge eenv le m dst_ty a v2; split; intros [v1 [Hev Hc]].
  - destruct (promote_const_clight_eval ge eenv le m dst_ty a v1 Hev) as [v1' [Hev' [[Heq ->]|[Hty [Hnv Hca]]]]];
      [exists v1; rewrite Heq; split; assumption | rewrite Hca in Hc; inv Hc; exists v2; split; [exact Hev' | rewrite to_clight_expr_typeof, Hty; eapply sem_cast_idempotent_scalar; eassumption]].
  - destruct (promote_const_clight_eval_rev ge eenv le m dst_ty a v1 Hev) as [v0 [He0 [[Heq ->]|[Hty [Hnv Hca]]]]];
      [exists v0; rewrite Heq in Hc; split; assumption | exists v0; split; [exact He0 | rewrite to_clight_expr_typeof, Hty in Hc; pose proof (sem_cast_idempotent_scalar _ _ _ _ m Hnv Hca) as Hid; rewrite Hid in Hc; inv Hc; exact Hca]]. Qed.
Lemma promote_const_cil_cast_equiv : forall ge eenv le m dst_ty a v2, (exists v1, Clight.eval_expr ge eenv le m (cil_to_clight_expr a) v1 /\
              Cop.sem_cast v1 (Clight.typeof (cil_to_clight_expr a)) (to_ctype dst_ty) m = Some v2) <-> (exists v1', Clight.eval_expr ge eenv le m (cil_to_clight_expr (promote_const_cil dst_ty a)) v1' /\
               Cop.sem_cast v1' (Clight.typeof (cil_to_clight_expr (promote_const_cil dst_ty a))) (to_ctype dst_ty) m = Some v2).
Proof. intros ge eenv le m dst_ty a v2; destruct a; try (simpl; tauto); [ assert (Hb : cil_to_clight_expr (promote_const_cil dst_ty (CEConstInt v ty)) = to_clight_expr (promote_const_clight dst_ty (KEConstInt v ty)))
        by (simpl; destruct ty as [|sz sg vol| | | | | | |]; try destruct vol; try reflexivity; destruct (z_in_int_btype _ _); [|reflexivity];
            destruct dst_ty as [|sz2 sg2 vol2|sg2 vol2|fsz2 vol2| | | | |]; try destruct fsz2; try destruct vol2; try reflexivity; try destruct (z_in_int_btype _ _); try destruct (Z.ltb _ _); reflexivity);
      rewrite Hb; apply (promote_const_clight_cast_equiv ge eenv le m dst_ty (KEConstInt v ty) v2)
    | assert (Hb : cil_to_clight_expr (promote_const_cil dst_ty (CEConstLong v ty)) = to_clight_expr (promote_const_clight dst_ty (KEConstLong v ty)))
        by (simpl; destruct ty as [| |sg vol| | | | | |]; try destruct vol; try reflexivity; destruct (z_in_int_btype _ _); [|reflexivity];
            destruct dst_ty as [|sz2 sg2 vol2|sg2 vol2| | | | | |]; try destruct vol2; try reflexivity; destruct (z_in_int_btype _ _); reflexivity);
      rewrite Hb; apply (promote_const_clight_cast_equiv ge eenv le m dst_ty (KEConstLong v ty) v2) ]. Qed.
Lemma promote_const_cil_eval_both : forall ge eenv le m dst_ty a, (forall x, Clight.eval_expr ge eenv le m (cil_to_clight_expr a) x ->
    exists x', Clight.eval_expr ge eenv le m (cil_to_clight_expr (promote_const_cil dst_ty a)) x' /\
      (promote_const_cil dst_ty a = a /\ x' = x \/ cil_typeof (promote_const_cil dst_ty a) = dst_ty /\ Cop.sem_cast x (Clight.typeof (cil_to_clight_expr a)) (to_ctype dst_ty) m = Some x')) /\
  (forall x', Clight.eval_expr ge eenv le m (cil_to_clight_expr (promote_const_cil dst_ty a)) x' -> exists x, Clight.eval_expr ge eenv le m (cil_to_clight_expr a) x /\
      (promote_const_cil dst_ty a = a /\ x' = x \/ cil_typeof (promote_const_cil dst_ty a) = dst_ty /\ Cop.sem_cast x (Clight.typeof (cil_to_clight_expr a)) (to_ctype dst_ty) m = Some x')).
Proof. intros ge eenv le m dst_ty a; assert (Heq_int : forall z t, cil_to_clight_expr (promote_const_cil dst_ty (CEConstInt z t)) = to_clight_expr (promote_const_clight dst_ty (KEConstInt z t)) /\
      cil_typeof (promote_const_cil dst_ty (CEConstInt z t)) = clight_typeof (promote_const_clight dst_ty (KEConstInt z t)) /\
      (promote_const_clight dst_ty (KEConstInt z t) = KEConstInt z t -> promote_const_cil dst_ty (CEConstInt z t) = CEConstInt z t))
      by (intros z t; destruct t as [|sz sg vol| | | | | | |]; try (repeat split; auto; fail); destruct vol; [repeat split; auto | ]; unfold promote_const_cil, promote_const_clight;
          destruct (z_in_int_btype z (BTint sz sg false)); [|repeat split; auto]; destruct dst_ty as [|sz2 sg2 vol2|sg2 vol2|fsz2 vol2| | | | |]; try destruct fsz2; try destruct vol2;
          try destruct (z_in_int_btype z (BTint sz2 sg2 false)); try destruct (z_in_int_btype z (BTlong sg2 false)); try destruct (Z.ltb (Z.abs z) 16777216); repeat split; try reflexivity; intro H; inv H; reflexivity);
    assert (Heq_long : forall z t, cil_to_clight_expr (promote_const_cil dst_ty (CEConstLong z t)) = to_clight_expr (promote_const_clight dst_ty (KEConstLong z t)) /\
      cil_typeof (promote_const_cil dst_ty (CEConstLong z t)) = clight_typeof (promote_const_clight dst_ty (KEConstLong z t)) /\
      (promote_const_clight dst_ty (KEConstLong z t) = KEConstLong z t -> promote_const_cil dst_ty (CEConstLong z t) = CEConstLong z t))
      by (intros z t; destruct t as [| |sg vol| | | | | |]; try (repeat split; auto; fail); destruct vol; [repeat split; auto | ]; unfold promote_const_cil, promote_const_clight;
          destruct (z_in_int_btype z (BTlong sg false)); [|repeat split; auto]; destruct dst_ty as [|sz2 sg2 vol2|sg2 vol2| | | | | |]; try destruct vol2;
          try destruct (z_in_int_btype z (BTint sz2 sg2 false)); try destruct (z_in_int_btype z (BTlong sg2 false)); repeat split; try reflexivity; intro H; inv H; reflexivity);
    destruct a; try (split; intros x Hx; exists x; (split; [exact Hx | left; auto]); fail); [ destruct (Heq_int v ty) as [H1 [H2 H3]]; split; intros x Hx;
      [ rewrite H1; destruct (promote_const_clight_eval ge eenv le m dst_ty (KEConstInt v ty) x Hx) as [x' [Hx' Hc]]; exists x'; split; [exact Hx' | rewrite H2; destruct Hc as [[E ->]|[Ht [_ Hca]]]; [left; auto | right; auto]]
      | rewrite H1 in Hx; destruct (promote_const_clight_eval_rev ge eenv le m dst_ty (KEConstInt v ty) x Hx) as [x0 [Hx0 Hc]]; exists x0; split; [exact Hx0 | rewrite H2; destruct Hc as [[E ->]|[Ht [_ Hca]]]; [left; auto | right; auto]] ]
    | destruct (Heq_long v ty) as [H1 [H2 H3]]; split; intros x Hx;
      [ rewrite H1; destruct (promote_const_clight_eval ge eenv le m dst_ty (KEConstLong v ty) x Hx) as [x' [Hx' Hc]]; exists x'; split; [exact Hx' | rewrite H2; destruct Hc as [[E ->]|[Ht [_ Hca]]]; [left; auto | right; auto]]
      | rewrite H1 in Hx; destruct (promote_const_clight_eval_rev ge eenv le m dst_ty (KEConstLong v ty) x Hx) as [x0 [Hx0 Hc]]; exists x0; split; [exact Hx0 | rewrite H2; destruct Hc as [[E ->]|[Ht [_ Hca]]]; [left; auto | right; auto]] ] ].
Qed.
Lemma uac_btype_idem_left : forall t1 t2 t_uac, uac_btype t1 t2 = Some t_uac -> uac_btype t_uac t2 = Some t_uac.
Proof. intros t1 t2 t_uac H; destruct t1 as [|sz1 sg1 v1|sg1 v1|f1 v1| | | | |]; destruct t2 as [|sz2 sg2 v2|sg2 v2|f2 v2| | | | |];
    try destruct sz1; try destruct sg1; try destruct v1; try destruct f1; try destruct sz2; try destruct sg2; try destruct v2; try destruct f2; simpl in *; try discriminate; inv H; reflexivity. Qed.
Lemma eval_binop_promote_uac_cil : forall ge eenv le m op a b t_uac ty v, binop_uses_uac op = true -> uac_btype (cil_typeof a) (cil_typeof b) = Some t_uac ->
  Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op a b ty)) v <-> Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op (promote_const_cil t_uac a) (promote_const_cil t_uac b) ty)) v.
Proof. intros ge eenv le m op a b t_uac ty v Hbu Huac. destruct (promote_const_cil_eval_both ge eenv le m t_uac a) as [Hpa Hpa_rev]. destruct (promote_const_cil_eval_both ge eenv le m t_uac b) as [Hpb Hpb_rev].
  split; intro Hev; inv Hev; try (match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end).
  - match goal with Ha : Clight.eval_expr _ _ _ _ (cil_to_clight_expr a) ?va, Hb : Clight.eval_expr _ _ _ _ (cil_to_clight_expr b) ?vb, Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      destruct (Hpa va Ha) as [va' [Ha' Hca]]; destruct (Hpb vb Hb) as [vb' [Hb' Hcb]]; econstructor; [exact Ha' | exact Hb' | ]; rewrite !cil_to_clight_expr_typeof in *;
      destruct Hca as [[Heqa ->]|[Htya Hcasta]]; [rewrite Heqa | ]; destruct Hcb as [[Heqb ->]|[Htyb Hcastb]]; [try rewrite Heqb; exact Hsem | | | ];
      [ rewrite Htyb; rewrite (sem_binop_uac_cast_rhs _ _ va vb vb' _ _ t_uac m Hbu Huac Hcastb); exact Hsem | rewrite Htya, Heqb; rewrite (sem_binop_uac_cast_lhs _ _ va va' vb _ _ t_uac m Hbu Huac Hcasta); exact Hsem
      | rewrite Htya, Htyb; rewrite (sem_binop_uac_cast_rhs _ _ va' vb vb' t_uac _ t_uac m Hbu (uac_btype_idem_left _ _ _ Huac) Hcastb);
        rewrite (sem_binop_uac_cast_lhs _ _ va va' vb _ _ t_uac m Hbu Huac Hcasta); exact Hsem ] end.
  - match goal with Ha' : Clight.eval_expr _ _ _ _ (cil_to_clight_expr (promote_const_cil t_uac a)) ?va', Hb' : Clight.eval_expr _ _ _ _ (cil_to_clight_expr (promote_const_cil t_uac b)) ?vb', Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      destruct (Hpa_rev va' Ha') as [va [Ha Hca]]; destruct (Hpb_rev vb' Hb') as [vb [Hb Hcb]]; econstructor; [exact Ha | exact Hb | ]; rewrite !cil_to_clight_expr_typeof in *;
      destruct Hca as [[Heqa ->]|[Htya Hcasta]]; [rewrite Heqa in Hsem | ]; destruct Hcb as [[Heqb ->]|[Htyb Hcastb]]; [try rewrite Heqb in Hsem; exact Hsem | | | ];
      [ rewrite Htyb in Hsem; rewrite (sem_binop_uac_cast_rhs _ _ va vb vb' _ _ t_uac m Hbu Huac Hcastb) in Hsem; exact Hsem
      | rewrite Htya, Heqb in Hsem; rewrite (sem_binop_uac_cast_lhs _ _ va va' vb _ _ t_uac m Hbu Huac Hcasta) in Hsem; exact Hsem
      | rewrite Htya, Htyb in Hsem; rewrite (sem_binop_uac_cast_rhs _ _ va' vb vb' t_uac _ t_uac m Hbu (uac_btype_idem_left _ _ _ Huac) Hcastb) in Hsem;
        rewrite (sem_binop_uac_cast_lhs _ _ va va' vb _ _ t_uac m Hbu Huac Hcasta) in Hsem; exact Hsem ] end. Qed.
Lemma norm_expr_w26_clight_typeof : forall e, clight_typeof (norm_expr_w26_clight e) = clight_typeof e.
Proof. induction e; simpl; try reflexivity; [ destruct (binop_uses_uac op); [destruct (uac_btype _ _); reflexivity | reflexivity]
    | destruct (is_self_norm_clight _ ty) eqn:H; [unfold is_self_norm_clight in H; apply andb_true_iff in H; apply btype_eqb_eq; exact (proj1 H) | reflexivity] ]. Qed.
Lemma norm_expr_w26_cil_typeof : forall e, cil_typeof (norm_expr_w26_cil e) = cil_typeof e.
Proof. induction e; simpl; try reflexivity; [ destruct (binop_uses_uac op); [destruct (uac_btype _ _); reflexivity | reflexivity]
    | destruct (is_self_norm_cil _ ty) eqn:H; [unfold is_self_norm_cil in H; apply andb_true_iff in H; apply btype_eqb_eq; exact (proj1 H) | reflexivity] ]. Qed.
Lemma norm_lval_w26_cil_to_expr : forall lv, cil_lval_to_expr (norm_lval_w26_cil lv) = norm_expr_w26_cil (cil_lval_to_expr lv).
Proof. induction lv; simpl; [reflexivity | reflexivity | rewrite IHlv; reflexivity | rewrite IHlv; reflexivity]. Qed.
Lemma eval_binop_promote_uac_clight : forall ge eenv le m op a b t_uac ty v, binop_uses_uac op = true -> uac_btype (clight_typeof a) (clight_typeof b) = Some t_uac ->
  Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op a b ty)) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op (promote_const_clight t_uac a) (promote_const_clight t_uac b) ty)) v.
Proof. intros ge eenv le m op a b t_uac ty v Hbu Huac; split; intro Hev; inv Hev; try (match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end).
  - match goal with Ha : Clight.eval_expr _ _ _ _ (to_clight_expr a) ?va, Hb : Clight.eval_expr _ _ _ _ (to_clight_expr b) ?vb, Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      destruct (promote_const_clight_eval ge eenv le m t_uac a va Ha) as [va' [Ha' Hca]]; destruct (promote_const_clight_eval ge eenv le m t_uac b vb Hb) as [vb' [Hb' Hcb]];
      econstructor; [exact Ha' | exact Hb' | ]; rewrite !to_clight_expr_typeof in *; destruct Hca as [[Heqa ->]|[Htya [_ Hcasta]]]; [rewrite Heqa | ];
      destruct Hcb as [[Heqb ->]|[Htyb [_ Hcastb]]]; [try rewrite Heqb; exact Hsem | | | ]; [ rewrite Htyb; rewrite (sem_binop_uac_cast_rhs _ _ va vb vb' _ _ t_uac m Hbu Huac Hcastb); exact Hsem
      | rewrite Htya, Heqb; rewrite (sem_binop_uac_cast_lhs _ _ va va' vb _ _ t_uac m Hbu Huac Hcasta); exact Hsem
      | rewrite Htya, Htyb; rewrite (sem_binop_uac_cast_rhs _ _ va' vb vb' t_uac _ t_uac m Hbu (uac_btype_idem_left _ _ _ Huac) Hcastb);
        rewrite (sem_binop_uac_cast_lhs _ _ va va' vb _ _ t_uac m Hbu Huac Hcasta); exact Hsem ] end.
  - match goal with Ha' : Clight.eval_expr _ _ _ _ (to_clight_expr (promote_const_clight t_uac a)) ?va', Hb' : Clight.eval_expr _ _ _ _ (to_clight_expr (promote_const_clight t_uac b)) ?vb', Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      destruct (promote_const_clight_eval_rev ge eenv le m t_uac a va' Ha') as [va [Ha Hca]]; destruct (promote_const_clight_eval_rev ge eenv le m t_uac b vb' Hb') as [vb [Hb Hcb]];
      econstructor; [exact Ha | exact Hb | ]; rewrite !to_clight_expr_typeof in *; destruct Hca as [[Heqa ->]|[Htya [_ Hcasta]]]; [rewrite Heqa in Hsem | ];
      destruct Hcb as [[Heqb ->]|[Htyb [_ Hcastb]]]; [try rewrite Heqb in Hsem; exact Hsem | | | ]; [ rewrite Htyb in Hsem; rewrite (sem_binop_uac_cast_rhs _ _ va vb vb' _ _ t_uac m Hbu Huac Hcastb) in Hsem; exact Hsem
      | rewrite Htya, Heqb in Hsem; rewrite (sem_binop_uac_cast_lhs _ _ va va' vb _ _ t_uac m Hbu Huac Hcasta) in Hsem; exact Hsem
      | rewrite Htya, Htyb in Hsem; rewrite (sem_binop_uac_cast_rhs _ _ va' vb vb' t_uac _ t_uac m Hbu (uac_btype_idem_left _ _ _ Huac) Hcastb) in Hsem;
        rewrite (sem_binop_uac_cast_lhs _ _ va va' vb _ _ t_uac m Hbu Huac Hcasta) in Hsem; exact Hsem ] end. Qed.
Theorem norm_expr_w26_clight_sound : forall ge eenv le m e, expr_eval_equiv ge eenv le m (to_clight_expr e) (to_clight_expr (norm_expr_w26_clight e)).
Proof. intros ge eenv le m; induction e; simpl; try (split; [intro v0; tauto | intros loc ofs bf; tauto]).
  - apply eval_cong_deref; exact (proj1 IHe).
  - split; [apply eval_cong_addrof; exact (proj2 IHe) | intros loc ofs bf; split; intro Hl; inv Hl].
  - split; [intro v; apply eval_cong_unop; [rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof; reflexivity | exact (proj1 IHe)] | intros loc ofs bf; split; intro Hl; inv Hl].
  - assert (Hcong : forall v, Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op e1 e2 ty)) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op (norm_expr_w26_clight e1) (norm_expr_w26_clight e2) ty)) v)
      by (intro v; apply eval_cong_binop; try (rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof; reflexivity); [exact (proj1 IHe1) | exact (proj1 IHe2)]).
    split; [intro v; destruct (binop_uses_uac op) eqn:Hbu; [destruct (uac_btype _ _) as [t_uac|] eqn:Huac; [etransitivity; [apply Hcong | apply eval_binop_promote_uac_clight; assumption] | apply Hcong] | apply Hcong]
           | intros loc ofs bf; destruct (binop_uses_uac op); [destruct (uac_btype _ _); split; intro Hl; inv Hl | split; intro Hl; inv Hl]].
  - assert (Hcong : forall v, Clight.eval_expr ge eenv le m (to_clight_expr (KECast e ty)) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (KECast (norm_expr_w26_clight e) ty)) v)
      by (intro v; apply eval_cong_cast; [rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof; reflexivity | exact (proj1 IHe)]).
    destruct (is_self_norm_clight (norm_expr_w26_clight e) ty) eqn:Hsn; [|split; [exact Hcong | intros loc ofs bf; split; intro Hl; inv Hl]].
    split; [intro v; etransitivity; [apply Hcong | split; intro Hev] | intros loc ofs bf; split; intro Hl; [inv Hl | unfold is_self_norm_clight in Hsn; destruct (norm_expr_w26_clight e); simpl in Hsn; try (rewrite andb_false_r in Hsn; discriminate); inv Hl]].
    + inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]. match goal with Ha : Clight.eval_expr _ _ _ _ _ ?v1, Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
        pose proof (is_self_norm_clight_sound ge eenv le m _ _ _ Hsn Ha) as Hid; unfold is_self_norm_clight in Hsn; apply andb_true_iff in Hsn; destruct Hsn as [Hty _]; apply btype_eqb_eq in Hty;
        rewrite to_clight_expr_typeof, Hty in Hc; rewrite Hid in Hc; inv Hc; exact Ha end.
    + pose proof (is_self_norm_clight_sound ge eenv le m _ _ _ Hsn Hev) as Hid; unfold is_self_norm_clight in Hsn; apply andb_true_iff in Hsn; destruct Hsn as [Hty _]; apply btype_eqb_eq in Hty;
      econstructor; [exact Hev | rewrite to_clight_expr_typeof, Hty; exact Hid].
  - apply eval_cong_field; [rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof; reflexivity | exact (proj1 IHe)]. Qed.
Theorem norm_expr_w26_cil_sound : forall ge eenv le m e, expr_eval_equiv ge eenv le m (cil_to_clight_expr e) (cil_to_clight_expr (norm_expr_w26_cil e)).
Proof. intros ge eenv le m; induction e; simpl; try (split; [intro v0; tauto | intros loc ofs bf; tauto]).
  - apply eval_cong_deref; exact (proj1 IHe).
  - split; [apply eval_cong_addrof; exact (proj2 IHe) | intros loc ofs bf; split; intro Hl; inv Hl].
  - split; [intro v; apply eval_cong_unop; [rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof; reflexivity | exact (proj1 IHe)] | intros loc ofs bf; split; intro Hl; inv Hl].
  - assert (Hcong : forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op e1 e2 ty)) v <-> Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op (norm_expr_w26_cil e1) (norm_expr_w26_cil e2) ty)) v)
      by (intro v; apply eval_cong_binop; try (rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof; reflexivity); [exact (proj1 IHe1) | exact (proj1 IHe2)]).
    split; [|intros loc ofs bf; destruct (binop_uses_uac op); [destruct (uac_btype _ _); split; intro Hl; inv Hl | split; intro Hl; inv Hl]].
    intro v; destruct (binop_uses_uac op) eqn:Hbu; [|apply Hcong]; destruct (uac_btype (cil_typeof (norm_expr_w26_cil e1)) (cil_typeof (norm_expr_w26_cil e2))) as [t_uac|] eqn:Huac; [|apply Hcong].
    etransitivity; [apply Hcong | apply eval_binop_promote_uac_cil; assumption].
  - assert (Hcong : forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr (CECast e ty)) v <-> Clight.eval_expr ge eenv le m (cil_to_clight_expr (CECast (norm_expr_w26_cil e) ty)) v)
      by (intro v; apply eval_cong_cast; [rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof; reflexivity | exact (proj1 IHe)]).
    destruct (is_self_norm_cil (norm_expr_w26_cil e) ty) eqn:Hsn; [|split; [exact Hcong | intros loc ofs bf; split; intro Hl; inv Hl]].
    split; [intro v; etransitivity; [apply Hcong | split; intro Hev] | intros loc ofs bf; split; intro Hl; [inv Hl | unfold is_self_norm_cil in Hsn; destruct (norm_expr_w26_cil e); simpl in Hsn; try (rewrite andb_false_r in Hsn; discriminate); inv Hl]].
    + inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]. match goal with Ha : Clight.eval_expr _ _ _ _ _ ?v1, Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
        rewrite <- cil_to_clight_bridge_embed in Ha; pose proof (is_self_norm_clight_sound ge eenv le m _ _ _ (is_self_norm_cil_bridge _ _ Hsn) Ha) as Hid;
        unfold is_self_norm_cil in Hsn; apply andb_true_iff in Hsn; destruct Hsn as [Hty _]; apply btype_eqb_eq in Hty;
        rewrite cil_to_clight_expr_typeof, Hty in Hc; rewrite Hid in Hc; inv Hc; rewrite cil_to_clight_bridge_embed in Ha; exact Ha end.
    + rewrite <- cil_to_clight_bridge_embed in Hev; pose proof (is_self_norm_clight_sound ge eenv le m _ _ _ (is_self_norm_cil_bridge _ _ Hsn) Hev) as Hid; rewrite cil_to_clight_bridge_embed in Hev;
      unfold is_self_norm_cil in Hsn; apply andb_true_iff in Hsn; destruct Hsn as [Hty _]; apply btype_eqb_eq in Hty; econstructor; [exact Hev | rewrite cil_to_clight_expr_typeof, Hty; exact Hid].
  - apply eval_cong_field; [rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof; reflexivity | exact (proj1 IHe)]. Qed.
Lemma eval_exprlist_w26_clight_norm : forall ge eenv le m pts args vargs, length pts = length args -> Clight.eval_exprlist ge eenv le m (map to_clight_expr args) (map to_ctype pts) vargs <->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr (norm_call_args_w26_clight pts args)) (map to_ctype pts) vargs.
Proof. intros ge eenv le m pts; induction pts as [|pty ptl IH]; intros [|arg atl] vargs Hlen; simpl in *; try discriminate; [tauto|]. inversion Hlen as [Hlen']; split; intro H; inv H.
  - match goal with He : Clight.eval_expr _ _ _ _ _ _, Hc : Cop.sem_cast _ _ _ _ = Some _, Htl : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
      destruct (proj1 (promote_const_clight_cast_equiv ge eenv le m pty (norm_expr_w26_clight arg) _) (ex_intro _ _ (conj (proj1 (proj1 (norm_expr_w26_clight_sound ge eenv le m arg) _) He)
                                      (eq_ind_r (fun t => Cop.sem_cast _ t _ _ = Some _) Hc (eq_trans (to_clight_expr_typeof _) (eq_trans (f_equal to_ctype (norm_expr_w26_clight_typeof arg)) (eq_sym (to_clight_expr_typeof _)))))))) as [v1' [He' Hc']];
      econstructor; [exact He' | exact Hc' | apply (proj1 (IH _ _ Hlen')); exact Htl] end.
  - match goal with He : Clight.eval_expr _ _ _ _ _ _, Hc : Cop.sem_cast _ _ _ _ = Some _, Htl : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
      destruct (proj2 (promote_const_clight_cast_equiv ge eenv le m pty (norm_expr_w26_clight arg) _) (ex_intro _ _ (conj He Hc))) as [v1' [He' Hc']];
      econstructor; [apply (proj2 (proj1 (norm_expr_w26_clight_sound ge eenv le m arg) _)); exact He' | rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof in Hc'; rewrite to_clight_expr_typeof; exact Hc' | apply (proj2 (IH _ _ Hlen')); exact Htl] end.
Qed.
Lemma eval_exprlist_w26_cil_norm : forall ge eenv le m pts args vargs, length pts = length args -> Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr args) (map to_ctype pts) vargs <->
  Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr (norm_call_args_w26_cil pts args)) (map to_ctype pts) vargs.
Proof. intros ge eenv le m pts; induction pts as [|pty ptl IH]; intros [|arg atl] vargs Hlen; simpl in *; try discriminate; [tauto|]. inversion Hlen as [Hlen']; split; intro H; inv H.
  - match goal with He : Clight.eval_expr _ _ _ _ _ _, Hc : Cop.sem_cast _ _ _ _ = Some _, Htl : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
      destruct (proj1 (promote_const_cil_cast_equiv ge eenv le m pty (norm_expr_w26_cil arg) _) (ex_intro _ _ (conj (proj1 (proj1 (norm_expr_w26_cil_sound ge eenv le m arg) _) He)
                                      (eq_ind_r (fun t => Cop.sem_cast _ t _ _ = Some _) Hc (eq_trans (cil_to_clight_expr_typeof _) (eq_trans (f_equal to_ctype (norm_expr_w26_cil_typeof arg)) (eq_sym (cil_to_clight_expr_typeof _)))))))) as [v1' [He' Hc']];
      econstructor; [exact He' | exact Hc' | apply (proj1 (IH _ _ Hlen')); exact Htl] end.
  - match goal with He : Clight.eval_expr _ _ _ _ _ _, Hc : Cop.sem_cast _ _ _ _ = Some _, Htl : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
      destruct (proj2 (promote_const_cil_cast_equiv ge eenv le m pty (norm_expr_w26_cil arg) _) (ex_intro _ _ (conj He Hc))) as [v1' [He' Hc']];
      econstructor; [apply (proj2 (proj1 (norm_expr_w26_cil_sound ge eenv le m arg) _)); exact He' | rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof in Hc'; rewrite cil_to_clight_expr_typeof; exact Hc' | apply (proj2 (IH _ _ Hlen')); exact Htl] end.
Qed.
Lemma eval_exprlist_w26_clight_map : forall ge eenv le m args tys vargs, Clight.eval_exprlist ge eenv le m (map to_clight_expr args) tys vargs <->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr (map norm_expr_w26_clight args)) tys vargs.
Proof. intros; apply eval_exprlist_map_equiv; intro x; split; [rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof; reflexivity | apply (proj1 (norm_expr_w26_clight_sound ge eenv le m x))]. Qed.
Lemma eval_exprlist_w26_cil_map : forall ge eenv le m args tys vargs, Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr args) tys vargs <->
  Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr (map norm_expr_w26_cil args)) tys vargs.
Proof. intros; apply eval_exprlist_map_equiv; intro x; split; [rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof; reflexivity | apply (proj1 (norm_expr_w26_cil_sound ge eenv le m x))]. Qed.
Theorem norm_stmt_expr_w26_clight_sound : forall fe ge e ret_ty s, stmt_ret_equiv fe ge e ret_ty (to_clight_stmt s) (to_clight_stmt (norm_stmt_expr_w26_clight ret_ty s)).
Proof. intros fe ge e ret_ty s; induction s using clight_stmt_ind_full; simpl; try apply stmt_ret_equiv_refl.
  - split; apply stmt_ret_refines_Sassign; try (rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof; reflexivity);
      try (intros le m loc ofs bf; apply (proj2 (norm_expr_w26_clight_sound ge e le m l))); intros le m v [v1 [Hev Hc]];
      [ rewrite (to_clight_expr_typeof (norm_expr_w26_clight l)); apply (proj1 (promote_const_clight_cast_equiv ge e le m (clight_typeof (norm_expr_w26_clight l)) (norm_expr_w26_clight r) v)); exists v1; split; [apply (proj1 (norm_expr_w26_clight_sound ge e le m r)); exact Hev | rewrite !to_clight_expr_typeof, !norm_expr_w26_clight_typeof in *; exact Hc]
      | rewrite (to_clight_expr_typeof (norm_expr_w26_clight l)) in Hc; destruct (proj2 (promote_const_clight_cast_equiv ge e le m (clight_typeof (norm_expr_w26_clight l)) (norm_expr_w26_clight r) v) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']];
        exists v1'; split; [apply (proj1 (norm_expr_w26_clight_sound ge e le m r)); exact Hev' | rewrite !to_clight_expr_typeof, !norm_expr_w26_clight_typeof in *; exact Hc'] ].
  - split; apply stmt_ret_refines_Sset; intros le m v; apply (proj1 (norm_expr_w26_clight_sound ge e le m r)).
  - split; apply stmt_ret_refines_Scall; try (rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_w26_clight_sound ge e le m f)));
      intros le m tyargs tyres cconv vargs Hcf Hel; rewrite to_clight_expr_typeof in Hcf; try rewrite norm_expr_w26_clight_typeof in Hcf; destruct (classify_fun_param_tys _ _ _ _ Hcf) as [pts [Hpts Htyargs]];
      [ assert (Hlen : length pts = length args) by (pose proof (eval_exprlist_length _ _ _ _ _ _ _ Hel) as Hl; rewrite Htyargs, !length_map in Hl; exact Hl);
        rewrite norm_expr_w26_clight_typeof, Hpts, (proj2 (Nat.eqb_eq _ _) Hlen), Htyargs; apply (proj1 (eval_exprlist_w26_clight_norm _ _ _ _ _ _ _ Hlen)); rewrite <- Htyargs; exact Hel
      | rewrite norm_expr_w26_clight_typeof, Hpts in Hel; destruct (Nat.eqb (length pts) (length args)) eqn:Elen;
        [apply Nat.eqb_eq in Elen; rewrite Htyargs in *; apply (proj2 (eval_exprlist_w26_clight_norm _ _ _ _ _ _ _ Elen)); exact Hel | apply (proj2 (eval_exprlist_w26_clight_map _ _ _ _ _ _ _)); exact Hel] ].
  - split; apply stmt_ret_refines_Sbuiltin; intros le m vargs; change (to_clight_expr (norm_expr_w26_clight a) :: nil) with (map to_clight_expr (map norm_expr_w26_clight (a :: nil)));
      change (to_clight_expr a :: nil) with (map to_clight_expr (a :: nil)); [apply (proj1 (eval_exprlist_w26_clight_map _ _ _ _ _ _ _)) | apply (proj2 (eval_exprlist_w26_clight_map _ _ _ _ _ _ _))].
  - split; apply stmt_ret_refines_Sbuiltin; intros le m vargs Hel; inv Hel; match goal with Ha : Clight.eval_expr _ _ _ _ _ ?va, Hca : Cop.sem_cast _ _ _ _ = Some ?va', Htl : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
        inv Htl; match goal with Hr : Clight.eval_expr _ _ _ _ _ ?vr, Hcr : Cop.sem_cast _ _ _ _ = Some ?vr', Hnil : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hnil; first
          [ econstructor; [apply (proj1 (norm_expr_w26_clight_sound ge e le m a)); exact Ha | rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof in *; exact Hca | ]; rewrite sem_cast_strip_volatile_dst in Hcr;
            destruct (proj1 (strip_implicit_cast_clight_sound ge e le m (btype_strip_volatile ty) (norm_expr_w26_clight r) vr')
                        (ex_intro _ vr (conj (proj1 (proj1 (norm_expr_w26_clight_sound ge e le m r) vr) Hr) (eq_ind_r (fun t => Cop.sem_cast _ t _ _ = Some _) Hcr (eq_trans (to_clight_expr_typeof _) (eq_trans (f_equal to_ctype (norm_expr_w26_clight_typeof r)) (eq_sym (to_clight_expr_typeof _)))))))) as [vs [Hvs Hcs]];
            destruct (proj1 (promote_const_clight_cast_equiv ge e le m (btype_strip_volatile ty) _ vr') (ex_intro _ vs (conj Hvs Hcs))) as [vp [Hvp Hcp]];
            econstructor; [exact Hvp | rewrite sem_cast_strip_volatile_dst; exact Hcp | constructor]
          | econstructor; [apply (proj2 (proj1 (norm_expr_w26_clight_sound ge e le m a) va)); exact Ha | rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof in *; exact Hca | ];
            rewrite sem_cast_strip_volatile_dst in Hcr; destruct (proj2 (promote_const_clight_cast_equiv ge e le m (btype_strip_volatile ty) _ vr') (ex_intro _ vr (conj Hr Hcr))) as [vs [Hvs Hcs]];
            destruct (proj2 (strip_implicit_cast_clight_sound ge e le m (btype_strip_volatile ty) (norm_expr_w26_clight r) vr') (ex_intro _ vs (conj Hvs Hcs))) as [vn [Hvn Hcn]];
            econstructor; [apply (proj2 (proj1 (norm_expr_w26_clight_sound ge e le m r) vn)); exact Hvn | rewrite sem_cast_strip_volatile_dst; rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof in Hcn; rewrite to_clight_expr_typeof; exact Hcn | constructor] ] end end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sseq; assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sif; try (rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_w26_clight_sound ge e le m c))); assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sloop; assumption end.
  - match goal with Hca : clight_cases_all _ cases |- _ => split; apply stmt_ret_refines_Sswitch; try (rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_w26_clight_sound ge e le m c)));
      induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hf | apply IHc; exact Htl] | exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - destruct oe as [a|]; [|apply stmt_ret_equiv_refl]; split; apply stmt_ret_refines_Sreturn; intros le m v [v1 [Hev Hc]];
      [ apply (proj1 (promote_const_clight_cast_equiv ge e le m ret_ty (norm_expr_w26_clight a) v)); exists v1; split; [apply (proj1 (norm_expr_w26_clight_sound ge e le m a)); exact Hev | rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof in *; exact Hc]
      | destruct (proj2 (promote_const_clight_cast_equiv ge e le m ret_ty (norm_expr_w26_clight a) v) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']];
        exists v1'; split; [apply (proj1 (norm_expr_w26_clight_sound ge e le m a)); exact Hev' | rewrite !to_clight_expr_typeof, norm_expr_w26_clight_typeof in *; exact Hc'] ].
  - split; intros le m tr le' m' out Hx _; inv Hx. Qed.
Theorem norm_stmt_expr_w26_cil_sound : forall fe ge e ret_ty s, stmt_ret_equiv fe ge e ret_ty (cil_to_clight_stmt s) (cil_to_clight_stmt (norm_stmt_expr_w26_cil ret_ty s)).
Proof. intros fe ge e ret_ty s; induction s using cil_stmt_ind_full; simpl; try apply stmt_ret_equiv_refl.
  - assert (Hlv_ty : cil_typeof (cil_lval_to_expr lv) = cil_lval_typeof lv) by (destruct lv; reflexivity).
    assert (Hlv_ty' : cil_typeof (cil_lval_to_expr (norm_lval_w26_cil lv)) = cil_lval_typeof (norm_lval_w26_cil lv)) by (destruct lv; reflexivity).
    assert (Hlv_eq : cil_lval_typeof (norm_lval_w26_cil lv) = cil_lval_typeof lv) by (destruct lv; reflexivity).
    split; apply stmt_ret_refines_Sassign; try (rewrite !cil_to_clight_expr_typeof, Hlv_ty, Hlv_ty', Hlv_eq; reflexivity);
      try (intros le m loc ofs bf; rewrite norm_lval_w26_cil_to_expr; apply (proj2 (norm_expr_w26_cil_sound ge e le m (cil_lval_to_expr lv)))); intros le m v [v1 [Hev Hc]];
      [ rewrite (cil_to_clight_expr_typeof (cil_lval_to_expr (norm_lval_w26_cil lv))), Hlv_ty'; apply (proj1 (promote_const_cil_cast_equiv ge e le m (cil_lval_typeof (norm_lval_w26_cil lv)) (norm_expr_w26_cil r) v)); exists v1; split; [apply (proj1 (norm_expr_w26_cil_sound ge e le m r)); exact Hev | rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof, Hlv_ty, Hlv_eq in *; exact Hc]
      | rewrite (cil_to_clight_expr_typeof (cil_lval_to_expr (norm_lval_w26_cil lv))), Hlv_ty' in Hc; destruct (proj2 (promote_const_cil_cast_equiv ge e le m (cil_lval_typeof (norm_lval_w26_cil lv)) (norm_expr_w26_cil r) v) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']];
        exists v1'; split; [apply (proj1 (norm_expr_w26_cil_sound ge e le m r)); exact Hev' | rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof, Hlv_ty, Hlv_eq in *; exact Hc'] ].
  - split; apply stmt_ret_refines_Sset; intros le m v; apply (proj1 (norm_expr_w26_cil_sound ge e le m r)).
  - split; apply stmt_ret_refines_Scall; try (rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_w26_cil_sound ge e le m f)));
      intros le m tyargs tyres cconv vargs Hcf Hel; rewrite cil_to_clight_expr_typeof in Hcf; try rewrite norm_expr_w26_cil_typeof in Hcf; destruct (classify_fun_param_tys _ _ _ _ Hcf) as [pts [Hpts Htyargs]];
      [ assert (Hlen : length pts = length args) by (pose proof (eval_exprlist_length _ _ _ _ _ _ _ Hel) as Hl; rewrite Htyargs, !length_map in Hl; exact Hl);
        rewrite norm_expr_w26_cil_typeof, Hpts, (proj2 (Nat.eqb_eq _ _) Hlen), Htyargs; apply (proj1 (eval_exprlist_w26_cil_norm _ _ _ _ _ _ _ Hlen)); rewrite <- Htyargs; exact Hel
      | rewrite norm_expr_w26_cil_typeof, Hpts in Hel; destruct (Nat.eqb (length pts) (length args)) eqn:Elen;
        [apply Nat.eqb_eq in Elen; rewrite Htyargs in *; apply (proj2 (eval_exprlist_w26_cil_norm _ _ _ _ _ _ _ Elen)); exact Hel | apply (proj2 (eval_exprlist_w26_cil_map _ _ _ _ _ _ _)); exact Hel] ].
  - split; apply stmt_ret_refines_Sbuiltin; intros le m vargs; change (cil_to_clight_expr (norm_expr_w26_cil a) :: nil) with (map cil_to_clight_expr (map norm_expr_w26_cil (a :: nil)));
      change (cil_to_clight_expr a :: nil) with (map cil_to_clight_expr (a :: nil)); [apply (proj1 (eval_exprlist_w26_cil_map _ _ _ _ _ _ _)) | apply (proj2 (eval_exprlist_w26_cil_map _ _ _ _ _ _ _))].
  - split; apply stmt_ret_refines_Sbuiltin; intros le m vargs Hel; inv Hel; match goal with Ha : Clight.eval_expr _ _ _ _ _ ?va, Hca : Cop.sem_cast _ _ _ _ = Some ?va', Htl : Clight.eval_exprlist _ _ _ _ _ _ _ |- _ =>
        inv Htl; match goal with Hr : Clight.eval_expr _ _ _ _ _ ?vr, Hcr : Cop.sem_cast _ _ _ _ = Some ?vr', Hnil : Clight.eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hnil; first
          [ econstructor; [apply (proj1 (norm_expr_w26_cil_sound ge e le m a)); exact Ha | rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof in *; exact Hca | ]; rewrite sem_cast_strip_volatile_dst in Hcr;
            destruct (proj1 (strip_implicit_cast_cil_sound ge e le m (btype_strip_volatile ty) (norm_expr_w26_cil r) vr')
                        (ex_intro _ vr (conj (proj1 (proj1 (norm_expr_w26_cil_sound ge e le m r) vr) Hr) (eq_ind_r (fun t => Cop.sem_cast _ t _ _ = Some _) Hcr (eq_trans (cil_to_clight_expr_typeof _) (eq_trans (f_equal to_ctype (norm_expr_w26_cil_typeof r)) (eq_sym (cil_to_clight_expr_typeof _)))))))) as [vs [Hvs Hcs]];
            destruct (proj1 (promote_const_cil_cast_equiv ge e le m (btype_strip_volatile ty) _ vr') (ex_intro _ vs (conj Hvs Hcs))) as [vp [Hvp Hcp]];
            econstructor; [exact Hvp | rewrite sem_cast_strip_volatile_dst; exact Hcp | constructor]
          | econstructor; [apply (proj2 (proj1 (norm_expr_w26_cil_sound ge e le m a) va)); exact Ha | rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof in *; exact Hca | ];
            rewrite sem_cast_strip_volatile_dst in Hcr; destruct (proj2 (promote_const_cil_cast_equiv ge e le m (btype_strip_volatile ty) _ vr') (ex_intro _ vr (conj Hr Hcr))) as [vs [Hvs Hcs]];
            destruct (proj2 (strip_implicit_cast_cil_sound ge e le m (btype_strip_volatile ty) (norm_expr_w26_cil r) vr') (ex_intro _ vs (conj Hvs Hcs))) as [vn [Hvn Hcn]];
            econstructor; [apply (proj2 (proj1 (norm_expr_w26_cil_sound ge e le m r) vn)); exact Hvn | rewrite sem_cast_strip_volatile_dst; rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof in Hcn; rewrite cil_to_clight_expr_typeof; exact Hcn | constructor] ] end end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sseq; assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sif; try (rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_w26_cil_sound ge e le m c))); assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sloop; assumption end.
  - match goal with Hca : cil_cases_all _ cases |- _ => split; apply stmt_ret_refines_Sswitch; try (rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_w26_cil_sound ge e le m c)));
      induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hf | apply IHc; exact Htl] | exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - destruct oe as [a|]; [|apply stmt_ret_equiv_refl]; split; apply stmt_ret_refines_Sreturn; intros le m v [v1 [Hev Hc]];
      [ apply (proj1 (promote_const_cil_cast_equiv ge e le m ret_ty (norm_expr_w26_cil a) v)); exists v1; split; [apply (proj1 (norm_expr_w26_cil_sound ge e le m a)); exact Hev | rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof in *; exact Hc]
      | destruct (proj2 (promote_const_cil_cast_equiv ge e le m ret_ty (norm_expr_w26_cil a) v) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']];
        exists v1'; split; [apply (proj1 (norm_expr_w26_cil_sound ge e le m a)); exact Hev' | rewrite !cil_to_clight_expr_typeof, norm_expr_w26_cil_typeof in *; exact Hc'] ].
  - split; intros le m tr le' m' out Hx _; inv Hx. Qed.

(* ========================================================================= *)
(* 4. Soundness of Pass B (dead after exit) and Pass C (forced id-cast)      *)
(* ========================================================================= *)
Lemma cil_stmt_no_break_sound : forall fe ge e s le m tr le' m' out,
  cil_stmt_has_break s = false ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  out <> ClightBigstep.Out_break.
Proof.
  intros fe ge e s; induction s; intros le m tr le' m' out Hnb Hexec; simpl in *; try discriminate;
    try (inv Hexec; discriminate).
  - apply orb_false_iff in Hnb as [Ha Hb]; inv Hexec; [eapply IHs2; [exact Hb | eassumption] | eapply IHs1; [exact Ha | eassumption]].
  - apply orb_false_iff in Hnb as [Ht Hf]; inv Hexec; destruct b; [eapply IHs1; [exact Ht | eassumption] | eapply IHs2; [exact Hf | eassumption]].
  - remember (Clight.Sloop (cil_to_clight_stmt s1) (cil_to_clight_stmt s2)) as lp eqn:Elp.
    clear - Hexec Elp; induction Hexec; try discriminate; inv Elp;
      try (match goal with H : ClightBigstep.out_break_or_return _ _ |- _ => inv H; discriminate end);
      exact (IHHexec3 eq_refl).
  - inv Hexec; destruct out0; simpl; discriminate.
Qed.
Lemma clight_stmt_no_break_sound : forall fe ge e s le m tr le' m' out, clight_stmt_has_break s = false -> ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out -> out <> ClightBigstep.Out_break.
Proof. intros fe ge e s; induction s; intros le m tr le' m' out Hnb Hexec; simpl in *; try discriminate; try (inv Hexec; discriminate).
  - apply orb_false_iff in Hnb as [Ha Hb]; inv Hexec; [eapply IHs2; [exact Hb | eassumption] | eapply IHs1; [exact Ha | eassumption]].
  - apply orb_false_iff in Hnb as [Ht Hf]; inv Hexec; destruct b; [eapply IHs1; [exact Ht | eassumption] | eapply IHs2; [exact Hf | eassumption]].
  - remember (Clight.Sloop (to_clight_stmt s1) (to_clight_stmt s2)) as lp eqn:Elp; clear - Hexec Elp; induction Hexec; try discriminate; inv Elp;
      try (match goal with H : ClightBigstep.out_break_or_return _ _ |- _ => inv H; discriminate end); exact (IHHexec3 eq_refl).
  - inv Hexec; destruct out0; simpl; discriminate. Qed.
Lemma switch_tail_exits_no_break_gen : forall fe ge e (A : Type) (emb : A -> Clight.statement) (exits has_brk : A -> bool) (cs : list (option Z * A)),
  (forall b, In b (map snd cs) -> exits b = true -> forall le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m (emb b) tr le' m' out -> out <> ClightBigstep.Out_normal) ->
  (forall b, In b (map snd cs) -> has_brk b = false -> forall le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m (emb b) tr le' m' out -> out <> ClightBigstep.Out_break) ->
  (fix go (l : list (option Z * A)) := match l with nil => false | (_, b) :: nil => exits b && negb (has_brk b) | (_, b) :: tl => negb (has_brk b) && go tl end) cs = true ->
  forall le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m (Clight.seq_of_labeled_statement (fold_right (fun p acc => Clight.LScons (fst p) (emb (snd p)) acc) Clight.LSnil cs)) tr le' m' out ->
    out <> ClightBigstep.Out_normal /\ out <> ClightBigstep.Out_break.
Proof. intros fe ge e A emb exits has_brk cs; induction cs as [|[k b] tl IH]; intros Hex Hnb Hgo le m tr le' m' out Hx; simpl in *; [discriminate|].
  destruct tl as [|p2 tl2]; [apply andb_true_iff in Hgo as [Heb Hnbb]; apply negb_true_iff in Hnbb; inv Hx;
    [exfalso; eapply Hex; [left; reflexivity | exact Heb | eassumption | reflexivity] | split; [assumption | eapply Hnb; [left; reflexivity | exact Hnbb | eassumption]]]
  |apply andb_true_iff in Hgo as [Hnbb Htl]; apply negb_true_iff in Hnbb; inv Hx;
    [eapply IH; [intros b0 Hin; apply Hex; right; exact Hin | intros b0 Hin; apply Hnb; right; exact Hin | exact Htl | eassumption] | split; [assumption | eapply Hnb; [left; reflexivity | exact Hnbb | eassumption]]]]. Qed.
Lemma switch_select_exits_no_break_gen : forall fe ge e (A : Type) (emb : A -> Clight.statement) (exits has_brk : A -> bool) (cs : list (option Z * A)) n,
  (forall b, In b (map snd cs) -> exits b = true -> forall le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m (emb b) tr le' m' out -> out <> ClightBigstep.Out_normal) ->
  (forall b, In b (map snd cs) -> has_brk b = false -> forall le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m (emb b) tr le' m' out -> out <> ClightBigstep.Out_break) ->
  has_default_case cs = true ->
  (fix go (l : list (option Z * A)) := match l with nil => false | (_, b) :: nil => exits b && negb (has_brk b) | (_, b) :: tl => negb (has_brk b) && go tl end) cs = true ->
  forall le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m (Clight.seq_of_labeled_statement (Clight.select_switch n (fold_right (fun p acc => Clight.LScons (fst p) (emb (snd p)) acc) Clight.LSnil cs))) tr le' m' out ->
    out <> ClightBigstep.Out_normal /\ out <> ClightBigstep.Out_break.
Proof. intros fe ge e A emb exits has_brk cs n Hex Hnb Hdef Hgo le m tr le' m' out Hx; set (ls_of := fun l => fold_right (fun p acc => Clight.LScons (fst p) (emb (snd p)) acc) Clight.LSnil l).
  assert (Hsc : forall l, (forall b, In b (map snd l) -> exits b = true -> forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 (emb b) t0 l0' m0' o0 -> o0 <> ClightBigstep.Out_normal) ->
    (forall b, In b (map snd l) -> has_brk b = false -> forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 (emb b) t0 l0' m0' o0 -> o0 <> ClightBigstep.Out_break) ->
    (fix go (l0 : list (option Z * A)) := match l0 with nil => false | (_, b) :: nil => exits b && negb (has_brk b) | (_, b) :: tl => negb (has_brk b) && go tl end) l = true ->
    forall ls, Clight.select_switch_case n (ls_of l) = Some ls -> forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 (Clight.seq_of_labeled_statement ls) t0 l0' m0' o0 -> o0 <> ClightBigstep.Out_normal /\ o0 <> ClightBigstep.Out_break).
  { induction l as [|[k b] tl IH]; intros He Hn Hg ls Hs l0 m0 t0 l0' m0' o0 Hxe; [discriminate|].
    cbn [ls_of fold_right fst snd Clight.select_switch_case] in Hs.
    destruct k as [z|]; [destruct (zeq z n) as [->|Hne]; [inv Hs; exact (switch_tail_exits_no_break_gen fe ge e A emb exits has_brk ((Some n, b) :: tl) He Hn Hg _ _ _ _ _ _ Hxe)|]|];
      (destruct tl as [|p2 tl2]; [cbn [fold_right Clight.select_switch_case] in Hs; discriminate|];
       cbn in Hg; apply andb_true_iff in Hg as [_ Hgt];
       eapply IH; [intros b0 Hin; apply He; right; exact Hin | intros b0 Hin; apply Hn; right; exact Hin | exact Hgt | exact Hs | exact Hxe]). }
  assert (Hsd : forall l, (forall b, In b (map snd l) -> exits b = true -> forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 (emb b) t0 l0' m0' o0 -> o0 <> ClightBigstep.Out_normal) ->
    (forall b, In b (map snd l) -> has_brk b = false -> forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 (emb b) t0 l0' m0' o0 -> o0 <> ClightBigstep.Out_break) ->
    has_default_case l = true -> (fix go (l0 : list (option Z * A)) := match l0 with nil => false | (_, b) :: nil => exits b && negb (has_brk b) | (_, b) :: tl => negb (has_brk b) && go tl end) l = true ->
    forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 (Clight.seq_of_labeled_statement (Clight.select_switch_default (ls_of l))) t0 l0' m0' o0 -> o0 <> ClightBigstep.Out_normal /\ o0 <> ClightBigstep.Out_break).
  { induction l as [|[k b] tl IH]; intros He Hn Hd Hg l0 m0 t0 l0' m0' o0 Hxe; [discriminate|].
    cbn [ls_of fold_right fst snd Clight.select_switch_default has_default_case existsb] in Hd, Hxe.
    destruct k as [z|]; [|exact (switch_tail_exits_no_break_gen fe ge e A emb exits has_brk ((None, b) :: tl) He Hn Hg _ _ _ _ _ _ Hxe)].
    destruct tl as [|p2 tl2]; [discriminate|]; cbn in Hg; apply andb_true_iff in Hg as [_ Hgt].
    eapply IH; [intros b0 Hin; apply He; right; exact Hin | intros b0 Hin; apply Hn; right; exact Hin | exact Hd | exact Hgt | exact Hxe]. }
  unfold Clight.select_switch in Hx; change (fold_right _ Clight.LSnil cs) with (ls_of cs) in Hx; destruct (Clight.select_switch_case n (ls_of cs)) as [ls|] eqn:Esc; [eapply Hsc; eassumption | eapply Hsd; eassumption]. Qed.
Lemma cil_stmt_always_exits_sound : forall fe ge e s le m tr le' m' out, cil_stmt_always_exits s = true -> ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out -> out <> ClightBigstep.Out_normal.
Proof. intros fe ge e s; induction s using cil_stmt_ind_full; intros le m tr le' m' out Hex Hexec; simpl in *; try discriminate.
  - apply orb_true_iff in Hex; inv Hexec; [destruct Hex as [Ha|Hb]; [exfalso; eapply IHs1; [exact Ha | eassumption | reflexivity] | eapply IHs2; [exact Hb | eassumption]] | assumption].
  - apply andb_true_iff in Hex; destruct Hex as [Ht Hf]; inv Hexec; destruct b; [eapply IHs1; [exact Ht | eassumption] | eapply IHs2; [exact Hf | eassumption]].
  - apply andb_true_iff in Hex as [Hb Hinc]; apply negb_true_iff in Hb; apply negb_true_iff in Hinc;
    remember (Clight.Sloop (cil_to_clight_stmt s1) (cil_to_clight_stmt s2)) as lp eqn:Elp;
    clear - Hb Hinc Hexec Elp; induction Hexec; try discriminate; inv Elp;
    [ pose proof (cil_stmt_no_break_sound _ _ _ _ _ _ _ _ _ _ Hb Hexec) as Hnb; match goal with H : ClightBigstep.out_break_or_return _ _ |- _ => inv H; [contradiction | discriminate] end
    | pose proof (cil_stmt_no_break_sound _ _ _ _ _ _ _ _ _ _ Hinc Hexec2) as Hnb; match goal with H : ClightBigstep.out_break_or_return _ _ |- _ => inv H; [contradiction | discriminate] end
    | exact (IHHexec3 eq_refl) ].
  - apply andb_true_iff in Hex as [Hdef Hgo]; inv Hexec;
    lazymatch goal with Hca : cil_cases_all _ ?cs, Hsw : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement (Clight.select_switch ?n ?ls)) _ _ _ ?o0 |- _ =>
      assert (Hls : ls = fold_right (fun p acc => Clight.LScons (fst p) (cil_to_clight_stmt (snd p)) acc) Clight.LSnil cs) by (clear; induction cs as [|[k b] tl IHc]; [reflexivity | simpl; rewrite IHc; reflexivity]);
      rewrite Hls in Hsw;
      assert (Hih : forall b, In b (map snd cs) -> cil_stmt_always_exits b = true -> forall l0 m0 t0 l0' m0' o1, ClightBigstep.exec_stmt fe ge e l0 m0 (cil_to_clight_stmt b) t0 l0' m0' o1 -> o1 <> ClightBigstep.Out_normal)
        by (clear - Hca; induction cs as [|[k b0] tl IHc]; intros b Hin; simpl in Hin; [inversion Hin | destruct Hca as [Hb0 Htl]; destruct Hin as [->|Htl']; [intros Hex0 l0 m0 t0 l0' m0' o1; exact (Hb0 l0 m0 t0 l0' m0' o1 Hex0) | exact (IHc Htl b Htl')]]);
      destruct (switch_select_exits_no_break_gen fe ge e cil_stmt cil_to_clight_stmt cil_stmt_always_exits cil_stmt_has_break cs n Hih (fun b _ Hnb l0 m0 t0 l0' m0' o1 => cil_stmt_no_break_sound fe ge e b l0 m0 t0 l0' m0' o1 Hnb) Hdef Hgo _ _ _ _ _ _ Hsw) as [Hn1 Hn2];
      destruct o0; simpl; try contradiction; discriminate end.
  - inv Hexec; discriminate.
  - inv Hexec; discriminate.
  - inv Hexec; discriminate.
Qed.
Lemma clight_stmt_always_exits_sound : forall fe ge e s le m tr le' m' out, clight_stmt_always_exits s = true -> ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out -> out <> ClightBigstep.Out_normal.
Proof. intros fe ge e s; induction s using clight_stmt_ind_full; intros le m tr le' m' out Hex Hexec; simpl in *; try discriminate;
    [ apply orb_true_iff in Hex; inv Hexec; [destruct Hex as [Ha|Hb]; [exfalso; eapply IHs1; [exact Ha | eassumption | reflexivity] | eapply IHs2; [exact Hb | eassumption]] | assumption]
    | apply andb_true_iff in Hex; destruct Hex as [Ht Hf]; inv Hexec; destruct b; [eapply IHs1; [exact Ht | eassumption] | eapply IHs2; [exact Hf | eassumption]]
    | apply andb_true_iff in Hex as [Hdef Hgo]; inv Hexec;
      lazymatch goal with Hca : clight_cases_all _ ?cs, Hsw : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement (Clight.select_switch ?n ?ls)) _ _ _ ?o0 |- _ =>
        assert (Hls : ls = fold_right (fun p acc => Clight.LScons (fst p) (to_clight_stmt (snd p)) acc) Clight.LSnil cs)
          by (clear; induction cs as [|[k b] tl IHc]; [reflexivity | simpl; rewrite IHc; reflexivity]);
        rewrite Hls in Hsw;
        assert (Hih : forall b, In b (map snd cs) -> clight_stmt_always_exits b = true ->
                  forall l0 m0 t0 l0' m0' o1, ClightBigstep.exec_stmt fe ge e l0 m0 (to_clight_stmt b) t0 l0' m0' o1 -> o1 <> ClightBigstep.Out_normal)
          by (clear - Hca; induction cs as [|[k b0] tl IHc]; intros b Hin; simpl in Hin; [inversion Hin | destruct Hca as [Hb0 Htl]; destruct Hin as [->|Htl']; [intros Hex0 l0 m0 t0 l0' m0' o1; exact (Hb0 l0 m0 t0 l0' m0' o1 Hex0) | exact (IHc Htl b Htl')]]);
        destruct (switch_select_exits_no_break_gen fe ge e clight_stmt to_clight_stmt clight_stmt_always_exits clight_stmt_has_break cs n
                    Hih (fun b _ Hnb l0 m0 t0 l0' m0' o1 => clight_stmt_no_break_sound fe ge e b l0 m0 t0 l0' m0' o1 Hnb) Hdef Hgo _ _ _ _ _ _ Hsw) as [Hn1 Hn2];
        destruct o0; simpl; try contradiction; discriminate end
    | inv Hexec; discriminate | inv Hexec; discriminate | inv Hexec; discriminate ]. Qed.
Theorem norm_dead_after_exit_cil_sound : forall fe ge e ret_ty s, stmt_ret_equiv fe ge e ret_ty (cil_to_clight_stmt s) (cil_to_clight_stmt (norm_dead_after_exit_cil s)).
Proof. intros fe ge e ret_ty s; induction s using cil_stmt_ind_full; simpl; try apply stmt_ret_equiv_refl.
  - destruct (cil_stmt_always_exits (norm_dead_after_exit_cil s1)) eqn:Hex; destruct (negb (cil_stmt_has_label s2)); simpl;
      [ match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1 as [H1f H1b], H2 as [H2f H2b]; split; intros le m tr le' m' out H Hok end;
        [ inv H; [match goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ClightBigstep.Out_normal |- _ => destruct (H1f _ _ _ _ _ _ Hs1 I) as [out1 [He1 Ho1]]; destruct out1; simpl in Ho1; try contradiction; exfalso; eapply cil_stmt_always_exits_sound; [exact Hex | exact He1 | reflexivity] end
                 | match goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => destruct (H1f _ _ _ _ _ _ Hs1 Hok) as [out1 [He1 Ho1]]; exists out1; split; assumption end]
        | pose proof (cil_stmt_always_exits_sound fe ge e _ _ _ _ _ _ _ Hex H) as Hne; destruct (H1b _ _ _ _ _ _ H Hok) as [out1 [He1 Ho1]];
          assert (Hne1 : out1 <> ClightBigstep.Out_normal) by (destruct out as [| | |o], out1 as [| | |o1]; try destruct o as [[? ?]|]; try destruct o1 as [[? ?]|]; simpl in Ho1; try contradiction; try (intro Hq; discriminate Hq); exact Hne);
          exists out1; split; [apply ClightBigstep.exec_Sseq_2; assumption | exact Ho1] ]
      | match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sseq; assumption end
      | match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sseq; assumption end
      | match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sseq; assumption end ].
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sif; try reflexivity; try (intros; tauto); assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sloop; assumption end.
  - match goal with Hca : cil_cases_all _ cases |- _ => split; apply stmt_ret_refines_Sswitch; try reflexivity; try (intros; tauto);
      induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hf | apply IHc; exact Htl] | exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - split; intros le m tr le' m' out Hx _; inv Hx.
Qed.
Theorem norm_dead_after_exit_clight_sound : forall fe ge e ret_ty s, stmt_ret_equiv fe ge e ret_ty (to_clight_stmt s) (to_clight_stmt (norm_dead_after_exit_clight s)).
Proof. intros fe ge e ret_ty s; induction s using clight_stmt_ind_full; simpl; try apply stmt_ret_equiv_refl.
  - destruct (clight_stmt_always_exits (norm_dead_after_exit_clight s1)) eqn:Hex; destruct (negb (clight_stmt_has_label s2)); simpl;
      [ match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1 as [H1f H1b], H2 as [H2f H2b]; split; intros le m tr le' m' out H Hok end;
        [ inv H; [match goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ClightBigstep.Out_normal |- _ => destruct (H1f _ _ _ _ _ _ Hs1 I) as [out1 [He1 Ho1]]; destruct out1; simpl in Ho1; try contradiction; exfalso; eapply clight_stmt_always_exits_sound; [exact Hex | exact He1 | reflexivity] end
                 | match goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => destruct (H1f _ _ _ _ _ _ Hs1 Hok) as [out1 [He1 Ho1]]; exists out1; split; assumption end]
        | pose proof (clight_stmt_always_exits_sound fe ge e _ _ _ _ _ _ _ Hex H) as Hne; destruct (H1b _ _ _ _ _ _ H Hok) as [out1 [He1 Ho1]];
          assert (Hne1 : out1 <> ClightBigstep.Out_normal) by (destruct out as [| | |o], out1 as [| | |o1]; try destruct o as [[? ?]|]; try destruct o1 as [[? ?]|]; simpl in Ho1; try contradiction; try (intro Hq; discriminate Hq); exact Hne);
          exists out1; split; [apply ClightBigstep.exec_Sseq_2; assumption | exact Ho1] ]
      | match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sseq; assumption end
      | match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sseq; assumption end
      | match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sseq; assumption end ].
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sif; try reflexivity; try (intros; tauto); assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sloop; assumption end.
  - match goal with Hca : clight_cases_all _ cases |- _ => split; apply stmt_ret_refines_Sswitch; try reflexivity; try (intros; tauto);
      induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hf | apply IHc; exact Htl] | exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - split; intros le m tr le' m' out Hx _; inv Hx.
Qed.
Lemma sem_unop_forces_val_id_cast : forall op v1 ty m v, is_val_id_cast_btype ty = true -> Cop.sem_unary_operation op v1 (to_ctype ty) m = Some v -> val_id_cast ty v1.
Proof. intros op v1 ty m v Hty Hsem; destruct ty as [|sz sg vol|sg vol|fsz vol|el vol| | | |]; simpl in Hty; try discriminate; try destruct sz; try destruct vol; try discriminate; destruct op; simpl in Hsem;
    unfold Cop.sem_notbool, Cop.sem_notint, Cop.sem_neg, Cop.sem_absfloat, Cop.bool_val in Hsem; try destruct sg; try destruct fsz; simpl in Hsem; destruct v1; simpl in Hsem; try discriminate; intro m2; reflexivity. Qed.
Lemma sem_cast_forces_ctype : forall v1 ty dst m v, is_val_id_cast_btype ty = true -> dst <> Ctypes.Tvoid -> Cop.sem_cast v1 (to_ctype ty) dst m = Some v -> val_id_cast ty v1.
Proof. intros v1 ty dst m v Hty Hnv Hc; destruct ty as [|sz sg vol|sg vol|fsz vol|el vol| | | |]; simpl in Hty; try discriminate; try destruct sz; try destruct fsz; try destruct sg; try destruct vol; try discriminate;
    destruct v1; try (intro m2; reflexivity); destruct dst as [|i0 s0 a0|s0 a0|f0 a0| | | | |]; try (exfalso; exact (Hnv eq_refl));
    try destruct i0; try destruct s0; try destruct f0; unfold Cop.sem_cast in Hc; simpl in Hc; change Archi.ptr64 with true in Hc; simpl in Hc;
    repeat match goal with H : context [Ctypes.intsize_eq ?a ?b] |- _ => destruct (Ctypes.intsize_eq a b); simpl in H end; discriminate. Qed.
Lemma sem_cast_forces_val_id_cast : forall v1 ty dst m v, is_val_id_cast_btype ty = true -> is_nonvol_scalar_btype dst = true -> Cop.sem_cast v1 (to_ctype ty) (to_ctype dst) m = Some v -> val_id_cast ty v1.
Proof. intros v1 ty dst m v Hty Hdst Hc; eapply (sem_cast_forces_ctype v1 ty (to_ctype dst) m v Hty); [destruct dst; simpl in Hdst; try discriminate; intro E; discriminate E | exact Hc]. Qed.
Lemma sem_binarith_forces_l : forall fi fl ff fs v1 ty v2 t2 m v, is_val_id_cast_btype ty = true -> Cop.sem_binarith fi fl ff fs v1 (to_ctype ty) v2 t2 m = Some v -> val_id_cast ty v1.
Proof. intros fi fl ff fs v1 ty v2 t2 m v Hty Hsem; unfold Cop.sem_binarith in Hsem. destruct (Cop.classify_binarith (to_ctype ty) t2) eqn:Ecl; simpl in Hsem; try discriminate;
    match goal with H : context [Cop.sem_cast v1 (to_ctype ty) ?dt m] |- _ => destruct (Cop.sem_cast v1 (to_ctype ty) dt m) as [v1'|] eqn:Hc; [|discriminate];
      eapply (sem_cast_forces_ctype v1 ty dt m v1' Hty); [intro E; discriminate E | exact Hc] end. Qed.
Lemma sem_binarith_forces_r : forall fi fl ff fs v1 t1 v2 ty m v, is_val_id_cast_btype ty = true -> Cop.sem_binarith fi fl ff fs v1 t1 v2 (to_ctype ty) m = Some v -> val_id_cast ty v2.
Proof. intros fi fl ff fs v1 t1 v2 ty m v Hty Hsem; unfold Cop.sem_binarith in Hsem. destruct (Cop.classify_binarith t1 (to_ctype ty)) eqn:Ecl; simpl in Hsem; try discriminate;
    match goal with H : context [Cop.sem_cast v1 t1 ?dt m] |- _ => destruct (Cop.sem_cast v1 t1 dt m); [|discriminate]; destruct (Cop.sem_cast v2 (to_ctype ty) dt m) as [v2'|] eqn:Hc; [|discriminate];
      eapply (sem_cast_forces_ctype v2 ty dt m v2' Hty); [intro E; discriminate E | exact Hc] end. Qed.
Lemma binop_forced_is_val_id : forall ty, is_binop_forced_btype ty = true -> is_val_id_cast_btype ty = true.
Proof. destruct ty as [|[] ? []|? []|? []|? []| | | |]; simpl; auto. Qed.
Lemma sem_binop_forces_val_id_cast_l : forall cenv op v1 v2 ty t2 m v, is_binop_forced_btype ty = true -> Cop.sem_binary_operation cenv op v1 (to_ctype ty) v2 t2 m = Some v -> val_id_cast ty v1.
Proof. intros cenv op v1 v2 ty t2 m v Hbf Hsem; pose proof (binop_forced_is_val_id _ Hbf) as Hty. destruct op; simpl in Hsem; try (eapply sem_binarith_forces_l; [exact Hty | exact Hsem]);
    [ unfold Cop.sem_add in Hsem; destruct (Cop.classify_add (to_ctype ty) t2) eqn:E; try (eapply sem_binarith_forces_l; [exact Hty | exact Hsem]);
      destruct ty as [|sz sg vol| |fsz vol|el vol| | | |]; simpl in Hbf; try discriminate; try destruct sz; try destruct fsz; try destruct sg; try destruct vol; try discriminate;
      destruct t2 as [|i0 s0 a0| | | | | | |]; try destruct i0; try destruct s0; unfold Cop.classify_add, Ctypes.typeconv in E; simpl in E; try discriminate; unfold Cop.sem_add_ptr_int, Cop.sem_add_ptr_long in Hsem; destruct v1; try (intro m2; reflexivity); destruct v2; simpl in Hsem; change Archi.ptr64 with true in Hsem; simpl in Hsem; discriminate
    | unfold Cop.sem_sub in Hsem; destruct (Cop.classify_sub (to_ctype ty) t2) eqn:E; try (eapply sem_binarith_forces_l; [exact Hty | exact Hsem]);
      destruct ty as [|sz sg vol| |fsz vol|el vol| | | |]; simpl in Hbf; try discriminate; try destruct sz; try destruct fsz; try destruct sg; try destruct vol; try discriminate;
      destruct t2 as [|i0 s0 a0| | | | | | |]; try destruct i0; try destruct s0; unfold Cop.classify_sub, Ctypes.typeconv in E; simpl in E; try discriminate; destruct v1; try (intro m2; reflexivity); destruct v2; simpl in Hsem; change Archi.ptr64 with true in Hsem; simpl in Hsem; discriminate
    | unfold Cop.sem_shl, Cop.sem_shift in Hsem; destruct (Cop.classify_shift (to_ctype ty) t2) eqn:E; try discriminate;
      destruct ty as [|sz sg vol| |fsz vol|el vol| | | |]; simpl in Hbf; try discriminate; try destruct sz; try destruct fsz; try destruct sg; try destruct vol; try discriminate;
      destruct t2 as [|i0 s0 a0| | | | | | |]; try destruct i0; try destruct s0; unfold Cop.classify_shift, Ctypes.typeconv in E; simpl in E; try discriminate; destruct v1; try (intro m2; reflexivity); destruct v2; simpl in Hsem; discriminate
    | unfold Cop.sem_shr, Cop.sem_shift in Hsem; destruct (Cop.classify_shift (to_ctype ty) t2) eqn:E; try discriminate;
      destruct ty as [|sz sg vol| |fsz vol|el vol| | | |]; simpl in Hbf; try discriminate; try destruct sz; try destruct fsz; try destruct sg; try destruct vol; try discriminate;
      destruct t2 as [|i0 s0 a0| | | | | | |]; try destruct i0; try destruct s0; unfold Cop.classify_shift, Ctypes.typeconv in E; simpl in E; try discriminate; destruct v1; try (intro m2; reflexivity); destruct v2; simpl in Hsem; discriminate
    | .. ]; unfold Cop.sem_cmp in Hsem; destruct (Cop.classify_cmp (to_ctype ty) t2) eqn:E; try (eapply sem_binarith_forces_l; [exact Hty | exact Hsem]);
    destruct ty as [|sz sg vol| |fsz vol|el vol| | | |]; simpl in Hbf; try discriminate; try destruct sz; try destruct fsz; try destruct sg; try destruct vol; try discriminate;
    destruct t2 as [|i0 s0 a0| | | | | | |]; try destruct i0; try destruct s0; unfold Cop.classify_cmp, Ctypes.typeconv in E; simpl in E; try discriminate; unfold Cop.cmp_ptr in Hsem; destruct v1; try (intro m2; reflexivity); destruct v2; simpl in Hsem; change Archi.ptr64 with true in Hsem; simpl in Hsem; discriminate.
Qed.
Lemma sem_binop_forces_val_id_cast_r : forall cenv op v1 v2 t1 ty m v, is_binop_forced_btype ty = true -> Cop.sem_binary_operation cenv op v1 t1 v2 (to_ctype ty) m = Some v -> val_id_cast ty v2.
Proof. intros cenv op v1 v2 t1 ty m v Hbf Hsem; pose proof (binop_forced_is_val_id _ Hbf) as Hty. destruct op; simpl in Hsem; try (eapply sem_binarith_forces_r; [exact Hty | exact Hsem]);
    [ unfold Cop.sem_add in Hsem; destruct (Cop.classify_add t1 (to_ctype ty)) eqn:E; try (eapply sem_binarith_forces_r; [exact Hty | exact Hsem]);
      destruct ty as [|sz sg vol| |fsz vol|el vol| | | |]; simpl in Hbf; try discriminate; try destruct sz; try destruct fsz; try destruct sg; try destruct vol; try discriminate;
      destruct t1 as [|i0 s0 a0| | | | | | |]; try destruct i0; try destruct s0; unfold Cop.classify_add, Ctypes.typeconv in E; simpl in E; try discriminate; unfold Cop.sem_add_ptr_int, Cop.sem_add_ptr_long in Hsem; destruct v2; try (intro m2; reflexivity); destruct v1; simpl in Hsem; change Archi.ptr64 with true in Hsem; simpl in Hsem; discriminate
    | unfold Cop.sem_sub in Hsem; destruct (Cop.classify_sub t1 (to_ctype ty)) eqn:E; try (eapply sem_binarith_forces_r; [exact Hty | exact Hsem]);
      destruct ty as [|sz sg vol| |fsz vol|el vol| | | |]; simpl in Hbf; try discriminate; try destruct sz; try destruct fsz; try destruct sg; try destruct vol; try discriminate;
      destruct t1 as [|i0 s0 a0| | | | | | |]; try destruct i0; try destruct s0; unfold Cop.classify_sub, Ctypes.typeconv in E; simpl in E; try discriminate; destruct v2; try (intro m2; reflexivity); destruct v1; simpl in Hsem; change Archi.ptr64 with true in Hsem; simpl in Hsem; discriminate
    | unfold Cop.sem_shl, Cop.sem_shift in Hsem; destruct (Cop.classify_shift t1 (to_ctype ty)) eqn:E; try discriminate;
      destruct ty as [|sz sg vol| |fsz vol|el vol| | | |]; simpl in Hbf; try discriminate; try destruct sz; try destruct fsz; try destruct sg; try destruct vol; try discriminate;
      destruct t1 as [|i0 s0 a0| | | | | | |]; try destruct i0; try destruct s0; unfold Cop.classify_shift, Ctypes.typeconv in E; simpl in E; try discriminate; destruct v2; try (intro m2; reflexivity); destruct v1; simpl in Hsem; discriminate
    | unfold Cop.sem_shr, Cop.sem_shift in Hsem; destruct (Cop.classify_shift t1 (to_ctype ty)) eqn:E; try discriminate;
      destruct ty as [|sz sg vol| |fsz vol|el vol| | | |]; simpl in Hbf; try discriminate; try destruct sz; try destruct fsz; try destruct sg; try destruct vol; try discriminate;
      destruct t1 as [|i0 s0 a0| | | | | | |]; try destruct i0; try destruct s0; unfold Cop.classify_shift, Ctypes.typeconv in E; simpl in E; try discriminate; destruct v2; try (intro m2; reflexivity); destruct v1; simpl in Hsem; discriminate
    | .. ]; unfold Cop.sem_cmp in Hsem; destruct (Cop.classify_cmp t1 (to_ctype ty)) eqn:E; try (eapply sem_binarith_forces_r; [exact Hty | exact Hsem]);
    destruct ty as [|sz sg vol| |fsz vol|el vol| | | |]; simpl in Hbf; try discriminate; try destruct sz; try destruct fsz; try destruct sg; try destruct vol; try discriminate;
    destruct t1 as [|i0 s0 a0| | | | | | |]; try destruct i0; try destruct s0; unfold Cop.classify_cmp, Ctypes.typeconv in E; simpl in E; try discriminate; unfold Cop.cmp_ptr in Hsem; destruct v2; try (intro m2; reflexivity); destruct v1; simpl in Hsem; change Archi.ptr64 with true in Hsem; simpl in Hsem; discriminate.
Qed.
Lemma eval_temp_of_forces : forall ge eenv le m tid ty e v, is_temp_of tid ty e = true -> Clight.eval_expr ge eenv le m (to_clight_expr e) v ->
  Maps.PTree.get tid le = Some v /\ Clight.typeof (to_clight_expr e) = to_ctype ty.
Proof. intros ge eenv le m tid ty e v Htmp Hev; destruct e; simpl in Htmp; try discriminate; apply andb_true_iff in Htmp; destruct Htmp as [Hid Hty]; apply Pos.eqb_eq in Hid; apply btype_eqb_eq in Hty; subst;
    inv Hev; [split; [assumption | reflexivity] | match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]. Qed.
Lemma expr_forces_temp_sound : forall ge eenv le m tid ty, is_val_id_cast_btype ty = true ->
  (forall a v, Clight.eval_expr ge eenv le m a v -> forall e, a = to_clight_expr e -> expr_forces_temp tid ty e = true -> exists tv, Maps.PTree.get tid le = Some tv /\ val_id_cast ty tv) /\
  (forall a loc ofs bf, Clight.eval_lvalue ge eenv le m a loc ofs bf -> forall e, a = to_clight_expr e -> expr_forces_temp tid ty e = true -> exists tv, Maps.PTree.get tid le = Some tv /\ val_id_cast ty tv).
Proof. intros ge eenv le m tid ty Hty; apply Clight.eval_expr_lvalue_ind; intros; try (match goal with | IH : forall e0, ?a = to_clight_expr e0 -> expr_forces_temp tid ty e0 = true -> _,
           Heq : ?a = to_clight_expr ?e, Hft : expr_forces_temp tid ty ?e = true |- _ => exact (IH e Heq Hft) end); destruct e; simpl in *; try discriminate; match goal with Heq : @eq Clight.expr _ _ |- _ => inv Heq end;
    try (match goal with IH : forall e0, _ = to_clight_expr e0 -> _ |- _ => eapply IH; [reflexivity | assumption] end).
  - match goal with | Hev : Clight.eval_expr _ _ _ _ (to_clight_expr ?e0) ?v1, IH : forall e', to_clight_expr ?e0 = to_clight_expr e' -> _, Hsem : Cop.sem_unary_operation _ ?v1 _ _ = Some _, Hft : (_ || _) = true |- _ =>
        apply orb_true_iff in Hft; destruct Hft as [Ht|Hr];
        [ destruct (eval_temp_of_forces _ _ _ _ _ _ _ _ Ht Hev) as [Hg Hta]; rewrite Hta in Hsem; exists v1; split; [exact Hg | eapply sem_unop_forces_val_id_cast; eassumption] | eapply IH; [reflexivity | exact Hr] ]
    end.
  - match goal with | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr ?e1) ?v1, IH1 : forall e', to_clight_expr ?e1 = to_clight_expr e' -> _, Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr ?e2) ?v2,
      IH2 : forall e', to_clight_expr ?e2 = to_clight_expr e' -> _, Hsem : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some _, Hft : (_ || _) = true |- _ => apply orb_true_iff in Hft; destruct Hft as [H123|Hr2];
        [ apply orb_true_iff in H123; destruct H123 as [H12|Hr1]; [ apply andb_true_iff in H12; destruct H12 as [Hbf H12]; apply orb_true_iff in H12; destruct H12 as [Ht1|Ht2];
            [ destruct (eval_temp_of_forces _ _ _ _ _ _ _ _ Ht1 Hev1) as [Hg Hta]; rewrite Hta in Hsem; exists v1; split; [exact Hg | eapply sem_binop_forces_val_id_cast_l; eassumption]
            | destruct (eval_temp_of_forces _ _ _ _ _ _ _ _ Ht2 Hev2) as [Hg Htb]; rewrite Htb in Hsem; exists v2; split; [exact Hg | eapply sem_binop_forces_val_id_cast_r; eassumption] ]
          | eapply IH1; [reflexivity | exact Hr1] ] | eapply IH2; [reflexivity | exact Hr2] ]
    end.
  - match goal with | Hev : Clight.eval_expr _ _ _ _ (to_clight_expr ?e0) ?v1, IH : forall e', to_clight_expr ?e0 = to_clight_expr e' -> _, Hsem : Cop.sem_cast ?v1 _ _ _ = Some _, Hft : (_ || _) = true |- _ =>
        apply orb_true_iff in Hft; destruct Hft as [Ht|Hr];
        [ apply andb_true_iff in Ht; destruct Ht as [Hdst Ht]; destruct (eval_temp_of_forces _ _ _ _ _ _ _ _ Ht Hev) as [Hg Hta]; rewrite Hta in Hsem; exists v1; split; [exact Hg | eapply sem_cast_forces_val_id_cast; eassumption]
        | eapply IH; [reflexivity | exact Hr] ]
    end. Qed.
Lemma stmt_first_forces_temp_sound : forall fe ge e ret_ty s tid ty le m tr le' m' out, is_val_id_cast_btype ty = true -> stmt_first_forces_temp ret_ty tid ty s = true ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out -> outcome_cast_ok ret_ty m' out -> exists tv, Maps.PTree.get tid le = Some tv /\ val_id_cast ty tv.
Proof. intros fe ge e ret_ty s; induction s; intros tid0 ty0 le m tr le' m' out Hty Hft Hexec Hok; simpl in *; try discriminate.
  - inv Hexec; apply orb_true_iff in Hft; destruct Hft as [Hlr|Hr];
      [ apply orb_true_iff in Hlr; destruct Hlr as [Hl|Hr2]; [eapply (proj2 (expr_forces_temp_sound ge e _ m tid0 ty0 Hty)); [eassumption | reflexivity | exact Hl] | eapply (proj1 (expr_forces_temp_sound ge e _ m tid0 ty0 Hty)); [eassumption | reflexivity | exact Hr2]]
      | apply andb_true_iff in Hr; destruct Hr as [Htmp Hlt]; apply btype_eqb_eq in Hlt; match goal with Hev : Clight.eval_expr _ _ _ _ _ ?v2, Hc : Cop.sem_cast ?v2 _ _ _ = Some _ |- _ =>
          destruct (eval_temp_of_forces _ _ _ _ _ _ _ _ Htmp Hev) as [Hg Hrt]; rewrite Hrt, to_clight_expr_typeof, Hlt in Hc; destruct (sem_cast_val_id_self _ _ _ _ Hty Hc) as [_ Hid]; exists v2; split; assumption end ].
  - inv Hexec; eapply (proj1 (expr_forces_temp_sound ge e _ _ tid0 ty0 Hty)); [eassumption | reflexivity | exact Hft].
  - inv Hexec; [eapply IHs1; [exact Hty | exact Hft | eassumption | exact I] | eapply IHs1; [exact Hty | exact Hft | eassumption | exact Hok]].
  - inv Hexec; eapply (proj1 (expr_forces_temp_sound ge e _ _ tid0 ty0 Hty)); [eassumption | reflexivity | exact Hft].
  - match type of Hft with (match ?oe with Some _ => _ | None => _ end) = true => destruct oe as [re|] end; [|discriminate]; inv Hexec; apply orb_true_iff in Hft as [Hf|Ht].
    + eapply (proj1 (expr_forces_temp_sound ge e _ _ tid0 ty0 Hty)); [eassumption | reflexivity | exact Hf].
    + apply andb_true_iff in Ht as [Htmp Hrt]; apply btype_eqb_eq in Hrt; subst ret_ty; simpl in Hok; destruct Hok as [vr Hc].
      match goal with Hev : Clight.eval_expr _ _ _ _ (to_clight_expr re) ?v2 |- _ =>
        destruct (eval_temp_of_forces _ _ _ _ _ _ _ _ Htmp Hev) as [Hg Htye]; rewrite Htye in Hc;
        destruct (sem_cast_val_id_self _ _ _ _ Hty Hc) as [_ Hid]; exists v2; split; assumption end. Qed.
Lemma strip_forced_set_back : forall fe ge e t ty a le m tr le' m' out, is_val_id_cast_btype ty = true -> ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (strip_forced_set_clight t ty a)) tr le' m' out ->
  (out = ClightBigstep.Out_normal -> exists tv, Maps.PTree.get (pos_of_z t) le' = Some tv /\ val_id_cast ty tv) -> ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt a) tr le' m' out.
Proof. intros fe ge e t ty a le m tr le' m' out Hty Hexec Htv. assert (H1 : forall b le0 m0 tr0 le0' m0' out0,
    ClightBigstep.exec_stmt fe ge e le0 m0 (to_clight_stmt (match b with KSSet t1 (KECast e0 tc) => if Z.eqb t1 t && btype_eqb tc ty && btype_eqb (clight_typeof e0) ty then KSSet t1 e0 else b | _ => b end)) tr0 le0' m0' out0 ->
    (out0 = ClightBigstep.Out_normal -> exists tv, Maps.PTree.get (pos_of_z t) le0' = Some tv /\ val_id_cast ty tv) -> ClightBigstep.exec_stmt fe ge e le0 m0 (to_clight_stmt b) tr0 le0' m0' out0).
  { intros b le0 m0 tr0 le0' m0' out0 Hs Hq; destruct b as [| |t1 r1| | | | | | | | | | | | |]; simpl in *; try exact Hs; destruct r1; simpl in *; try exact Hs.
    destruct (Z.eqb t1 t && btype_eqb ty0 ty && btype_eqb (clight_typeof r1) ty) eqn:Hc; [|exact Hs]. apply andb_true_iff in Hc; destruct Hc as [Hc1 Htr]; apply andb_true_iff in Hc1; destruct Hc1 as [Ht1 Htc].
    apply Z.eqb_eq in Ht1; apply btype_eqb_eq in Htc; apply btype_eqb_eq in Htr; subst; inv Hs.
    destruct (Hq eq_refl) as [tv [Hg Hid]]; rewrite Maps.PTree.gss in Hg; inv Hg; eapply ClightBigstep.exec_Sset; econstructor; [eassumption | rewrite to_clight_expr_typeof; apply Hid]. }
  destruct a as [| |t1 r1| | | | |c b1 b2| | | | | | | |]; try exact Hexec;
    [exact (H1 (KSSet t1 r1) _ _ _ _ _ _ Hexec Htv) | simpl in *; inv Hexec; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; apply H1; assumption]. Qed.
Lemma forced_cast_candidate_ty : forall a t ty, forced_cast_candidate a = Some (t, ty) -> is_val_id_cast_btype ty = true.
Proof.
  assert (H1 : forall b t ty, (match b with KSSet t0 (KECast e0 tc) => if is_val_id_cast_btype tc && btype_eqb (clight_typeof e0) tc then Some (t0, tc) else None | _ => None end) = Some (t, ty) -> is_val_id_cast_btype ty = true).
  { intros b t ty H; destruct b as [| |t0 r0| | | | | | | | | | | | |]; try discriminate; destruct r0; try discriminate; destruct (is_val_id_cast_btype ty0) eqn:Hv; simpl in H; try discriminate; destruct (btype_eqb _ _); inv H; exact Hv. }
  intros a t ty H; destruct a as [| |t0 r0| | | | |c b1 b2| | | | | | | |]; simpl in H; try discriminate; [ exact (H1 (KSSet t0 r0) t ty H)
    | destruct b1 as [| |t1 r1| | | | | | | | | | | | |]; try exact (H1 b2 t ty H); destruct r1; try exact (H1 b2 t ty H); destruct (is_val_id_cast_btype ty0) eqn:Hv; simpl in H; try discriminate; destruct (btype_eqb _ _); [inv H; exact Hv | discriminate] ].
Qed.
Lemma outcome_cast_ok_switch : forall ret_ty m out,
  outcome_cast_ok ret_ty m (ClightBigstep.outcome_switch out) -> outcome_cast_ok ret_ty m out.
Proof. intros ret_ty m [| | |[|]] H; simpl in *; try exact I; exact H. Qed.
Theorem norm_forced_id_cast_clight_sound : forall fe ge e ret_ty s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_forced_id_cast_clight ret_ty s)) tr le' m' out ->
  outcome_cast_ok ret_ty m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof. intros fe ge e ret_ty s; induction s using clight_stmt_ind_full; simpl; intros le m tr le' m' out Hexec Hok; try exact Hexec.
  - destruct (forced_cast_candidate (norm_forced_id_cast_clight ret_ty s1)) as [[t ty]|] eqn:Hcand; [destruct (stmt_first_forces_temp ret_ty (pos_of_z t) ty (norm_forced_id_cast_clight ret_ty s2)) eqn:Hft | ]; inv Hexec;
      try (eapply ClightBigstep.exec_Sseq_1; [apply IHs1; [eassumption | exact I] | apply IHs2; [eassumption | exact Hok]]);
      try (eapply ClightBigstep.exec_Sseq_2; [apply IHs1; [eassumption | exact Hok] | assumption]).
    + eapply ClightBigstep.exec_Sseq_1; [apply IHs1; [eapply strip_forced_set_back; [eapply forced_cast_candidate_ty; exact Hcand | eassumption | intros _; eapply stmt_first_forces_temp_sound; [eapply forced_cast_candidate_ty; exact Hcand | exact Hft | eassumption | exact Hok]] | exact I] | apply IHs2; [eassumption | exact Hok]].
    + eapply ClightBigstep.exec_Sseq_2; [apply IHs1; [eapply strip_forced_set_back; [eapply forced_cast_candidate_ty; exact Hcand | eassumption | intro Hn; contradiction] | exact Hok] | assumption].
  - inv Hexec; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; assumption.
  - assert (Hl : forall s0 le0 m0 tr0 le0' m0' out0, ClightBigstep.exec_stmt fe ge e le0 m0 s0 tr0 le0' m0' out0 ->
      s0 = Clight.Sloop (to_clight_stmt (norm_forced_id_cast_clight ret_ty s1)) (to_clight_stmt (norm_forced_id_cast_clight ret_ty s2)) ->
      outcome_cast_ok ret_ty m0' out0 -> ClightBigstep.exec_stmt fe ge e le0 m0 (Clight.Sloop (to_clight_stmt s1) (to_clight_stmt s2)) tr0 le0' m0' out0).
    { clear - IHs1 IHs2; intros s0 le0 m0 tr0 le0' m0' out0 Hx; induction Hx; intros Heq Ho; try discriminate; inv Heq.
      - eapply ClightBigstep.exec_Sloop_stop1; [apply IHs1; [exact Hx | inv H; [exact I | exact Ho]] | exact H].
      - eapply ClightBigstep.exec_Sloop_stop2; [apply IHs1; [exact Hx1 | inv H; exact I] | exact H | apply IHs2; [exact Hx2 | inv H0; [exact I | exact Ho]] | exact H0].
      - eapply ClightBigstep.exec_Sloop_loop; [apply IHs1; [exact Hx1 | inv H; exact I] | exact H | apply IHs2; [exact Hx2 | exact I] | apply IHHx3; eauto]. }
    exact (Hl _ _ _ _ _ _ _ Hexec eq_refl Hok).
  - inv Hexec; econstructor; [eassumption | eassumption | ];
    assert (Hok0 : outcome_cast_ok ret_ty m' out0) by (apply outcome_cast_ok_switch; exact Hok).
    assert (Hls : forall sl1 sl2,
      ls_rel (fun b1 b2 => forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 b1 t0 l0' m0' o0 -> outcome_cast_ok ret_ty m0' o0 -> ClightBigstep.exec_stmt fe ge e l0 m0 b2 t0 l0' m0' o0) sl1 sl2 ->
      forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 (Clight.seq_of_labeled_statement sl1) t0 l0' m0' o0 ->
        outcome_cast_ok ret_ty m0' o0 -> ClightBigstep.exec_stmt fe ge e l0 m0 (Clight.seq_of_labeled_statement sl2) t0 l0' m0' o0).
    { induction sl1 as [|k1 b1 t1 IH1]; destruct sl2 as [|k2 b2 t2]; simpl; intros Hr l0 m0 t0 l0' m0' o0 Hx Ho; try contradiction; [exact Hx|].
      destruct Hr as [_ [Hb Ht]]; inv Hx; [eapply ClightBigstep.exec_Sseq_1; [apply Hb; [eassumption | exact I] | apply IH1; [exact Ht | eassumption | exact Ho]] | eapply ClightBigstep.exec_Sseq_2; [apply Hb; [eassumption | exact Ho] | assumption]]. }
    eapply Hls; [apply select_switch_rel | eassumption | exact Hok0].
    match goal with Hca : clight_cases_all _ ?cs |- _ => clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hexec. Qed.

(* ========================================================================= *)
(* 5. Soundness of Pass D (Clight): chained-assignment propagation           *)
(* ========================================================================= *)
Lemma propagate_temp_prefix_clight_sound : forall fe ge e t ty rep rest collapsed le m tr le' m' out, propagate_temp_prefix_clight t ty rep rest = Some collapsed ->
    (match rep with KETemp t1 _ => Pos.eqb (pos_of_z t) (pos_of_z t1) = false | _ => is_scalar_const_clight rep = true end) -> clight_typeof rep = ty ->
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt collapsed) tr le' m' out -> exists le_orig',
      ClightBigstep.exec_stmt fe ge e le m (Clight.Ssequence (Clight.Sset (pos_of_z t) (to_clight_expr rep)) (to_clight_stmt rest)) tr le_orig' m' out /\ te_agree_on (fun id => id <> pos_of_z t) le' le_orig'.
Proof. intros fe ge e t ty rep rest; induction rest as [|l r| | | | |rest1 IHrest1 rest2 IHrest2| | | | | | | | |]; intros collapsed le m tr le' m' out Hpr Hrep Hty Hexec; simpl in Hpr; try discriminate.
  - destruct r; try discriminate; destruct (Pos.eqb (pos_of_z tid) (pos_of_z t) && btype_eqb ty0 ty && negb (sc_expr_reads_id (pos_of_z t) l)) eqn:Hchk; [|discriminate].
    inv Hpr; apply andb_true_iff in Hchk; destruct Hchk as [H1 Hnl]; apply andb_true_iff in H1; destruct H1 as [Htid Hty0]; apply Pos.eqb_eq in Htid; apply btype_eqb_eq in Hty0; apply negb_true_iff in Hnl; inv Hexec.
    match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hrv : Clight.eval_expr _ _ _ _ _ _, Hc : Cop.sem_cast _ _ _ _ = Some _, Has : Clight.assign_loc _ _ _ _ _ _ _ _ |- _ =>
      rename Hlv into Hlv0; rename Hrv into Hrv0; rename Hc into Hc0; rename Has into Has0 end.
    exists (Maps.PTree.set (pos_of_z t) v2 le'); split; [rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hrv0 | eapply ClightBigstep.exec_Sassign; [eapply (proj2 (eval_expr_te_agree ge e m le' _)); [exact Hlv0 | reflexivity | intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; rewrite Hid in Hnl; discriminate]] | apply Clight.eval_Etempvar; rewrite Htid, Maps.PTree.gss; reflexivity | rewrite to_clight_expr_typeof in Hc0; exact Hc0 | exact Has0]] | intros id Hid; rewrite Maps.PTree.gso by exact Hid; reflexivity].
  - destruct rest1 as [|l r| | | | | | | | | | | | | |]; try discriminate; destruct r; try discriminate; destruct (Pos.eqb (pos_of_z tid) (pos_of_z t) && btype_eqb ty0 ty && negb (sc_expr_reads_id (pos_of_z t) l)) eqn:Hchk; [|discriminate].
    apply andb_true_iff in Hchk; destruct Hchk as [H1 Hnl]; apply andb_true_iff in H1; destruct H1 as [Htid Hty0]; apply Pos.eqb_eq in Htid; apply btype_eqb_eq in Hty0; apply negb_true_iff in Hnl.
    destruct (propagate_temp_prefix_clight t ty rep rest2) as [rest2'|] eqn:Hsub.
    + inv Hpr; inv Hexec; [|match goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
      match goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _, Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt rest2') _ _ _ _ |- _ => rename Hs1 into Hs1_; rename Hs2 into Hs2_ end.
      inv Hs1_; match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hrv : Clight.eval_expr _ _ _ _ _ _, Hc : Cop.sem_cast _ _ _ _ = Some _, Has : Clight.assign_loc _ _ _ _ _ _ _ _ |- _ =>
        rename Hlv into Hlv_; rename Hrv into Hrv_; rename Hc into Hc_; rename Has into Has_ end. destruct (IHrest2 rest2' _ _ _ le' m' out eq_refl Hrep eq_refl Hs2_) as [le_orig' [Hseq2 Hag2]].
      inv Hseq2; [|match goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
      match goal with Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hrest2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt rest2) _ _ _ _ |- _ =>
        rename Hset into Hset_; rename Hrest2 into Hrest2_ end.
      inv Hset_; match goal with Hrv2 : Clight.eval_expr _ _ _ _ (to_clight_expr rep) ?v0 |- _ => match Hrv2 with Hrv_ => fail | _ => rename Hrv2 into Hrv2_; rename v0 into v0_ end end.
      assert (Hv_eq : v2 = v0_) by (destruct rep; simpl in Hrep; try discriminate; (inv Hrv_; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]); (inv Hrv2_; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]); congruence); subst v0_.
      exists le_orig'; split; [rewrite !E0_left; rewrite <- (E0_left _); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hrv_ | rewrite <- (E0_left _); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sassign; [eapply (proj2 (eval_expr_te_agree ge e m _ _)); [exact Hlv_ | reflexivity | intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; rewrite Hid in Hnl; discriminate]] | apply Clight.eval_Etempvar; rewrite Htid, Maps.PTree.gss; reflexivity | rewrite to_clight_expr_typeof in Hc_; exact Hc_ | exact Has_] | exact Hrest2_]] | exact Hag2].
    + destruct (negb (sc_stmt_reads_id (pos_of_z t) rest2)) eqn:Hnr; [|discriminate]; apply negb_true_iff in Hnr; inv Hpr; inv Hexec; [|match goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
      match goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _, Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt rest2) _ _ _ _ |- _ => rename Hs1 into Hs1_; rename Hs2 into Hs2_ end.
      inv Hs1_; match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hrv : Clight.eval_expr _ _ _ _ _ _, Hc : Cop.sem_cast _ _ _ _ = Some _, Has : Clight.assign_loc _ _ _ _ _ _ _ _ |- _ =>
        rename Hlv into Hlv_; rename Hrv into Hrv_; rename Hc into Hc_; rename Has into Has_ end.
      destruct (exec_stmt_te_agree fe ge e rest2 _ (Maps.PTree.set (pos_of_z t) v2 _) _ _ le' m' out Hs2_ (fun id => id <> pos_of_z t) (fun id Hid Heq => match eq_ind id (fun x => sc_stmt_reads_id x rest2 = true) Hid (pos_of_z t) Heq with Hx => eq_ind true (fun b => if b then True else False) I false (eq_trans (eq_sym Hx) Hnr) end) (fun id Hid => eq_sym (Maps.PTree.gso _ _ Hid))) as [le_orig' [Hrest2_ Hag2]].
      exists le_orig'; split; [rewrite !E0_left; rewrite <- (E0_left _); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hrv_ | rewrite <- (E0_left _); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sassign; [eapply (proj2 (eval_expr_te_agree ge e m _ _)); [exact Hlv_ | reflexivity | intros id Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; rewrite Hid in Hnl; discriminate]] | apply Clight.eval_Etempvar; rewrite Htid, Maps.PTree.gss; reflexivity | rewrite to_clight_expr_typeof in Hc_; exact Hc_ | exact Has_] | exact Hrest2_]] | exact Hag2].
Qed.
Lemma sc_stmt_live_in_reads : forall id s, sc_stmt_live_in id s = true -> sc_stmt_reads_id id s = true.
Proof. intros id s; induction s using clight_stmt_ind_full; intros Hli; try (cbn [sc_stmt_live_in sc_stmt_reads_id] in *; exact Hli).
  - destruct s1 as [| |t rhs| | | | | | | | | | | | |];
      try (match type of Hli with sc_stmt_live_in id (KSSeq ?a ?b) = true => change (sc_stmt_live_in id a || sc_stmt_live_in id b = true) in Hli; change (sc_stmt_reads_id id a || sc_stmt_reads_id id b = true); apply orb_true_iff in Hli; destruct Hli as [H1|H2]; [rewrite (IHs1 H1); reflexivity | rewrite (IHs2 H2), orb_true_r; reflexivity] end).
    cbn [sc_stmt_live_in sc_stmt_reads_id] in *; destruct (Pos.eqb (pos_of_z t) id); [rewrite Hli; reflexivity | apply orb_true_iff in Hli; destruct Hli as [H1|H2]; [rewrite H1; reflexivity | rewrite (IHs2 H2), orb_true_r; reflexivity]].
  - cbn [sc_stmt_live_in sc_stmt_reads_id] in *; apply orb_true_iff in Hli; destruct Hli as [Hct|Hf]; [apply orb_true_iff in Hct; destruct Hct as [Hc|Ht]; [rewrite Hc; reflexivity | rewrite (IHs1 Ht), orb_true_r; reflexivity] | rewrite (IHs2 Hf), orb_true_r; reflexivity].
  - cbn [sc_stmt_live_in sc_stmt_reads_id] in *; apply orb_true_iff in Hli; destruct Hli as [Hb|Hi]; [rewrite (IHs1 Hb); reflexivity | rewrite (IHs2 Hi), orb_true_r; reflexivity].
  - cbn [sc_stmt_live_in sc_stmt_reads_id] in *; apply orb_true_iff in Hli; destruct Hli as [Hc|Hcs]; [rewrite Hc; reflexivity | apply orb_true_iff; right; match goal with Hca : clight_cases_all _ ?cs |- _ => clear - Hca Hcs; induction cs as [|[k b] tl IHc]; simpl in *; [discriminate | destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs; destruct Hcs as [Hb'|Htl']; [rewrite (Hb Hb'); reflexivity | rewrite (IHc Htl Htl'), orb_true_r; reflexivity]] end].
  - cbn [sc_stmt_live_in sc_stmt_reads_id] in *; apply IHs; exact Hli. Qed.
Lemma propagate_temp_prefix_clight_not_set : forall t ty rep rest col t0 r0, propagate_temp_prefix_clight t ty rep rest = Some col -> col <> KSSet t0 r0.
Proof. intros t ty rep rest col t0 r0 H; destruct rest; simpl in H; try discriminate;
    [destruct rhs; try discriminate; destruct (Pos.eqb _ _ && btype_eqb _ _ && negb _); inv H; discriminate
    | destruct rest1; try discriminate; destruct rhs; try discriminate; destruct (Pos.eqb _ _ && btype_eqb _ _ && negb _); try discriminate; destruct (propagate_temp_prefix_clight _ _ _ _); [inv H; discriminate | destruct (negb _); inv H; discriminate]]. Qed.
Lemma norm_chained_assign_clight_not_set : forall after s t0 r0, (match s with KSSet _ _ => False | _ => True end) -> norm_chained_assign_clight_aux after s <> KSSet t0 r0.
Proof. intros after s t0 r0 Hns; destruct s; simpl; try discriminate; [contradiction |].
  destruct s1; try discriminate; destruct (negb _ && _); try discriminate; destruct (propagate_temp_prefix_clight _ _ _ _) eqn:Hpr; [eapply propagate_temp_prefix_clight_not_set; exact Hpr | discriminate]. Qed.
Lemma propagate_temp_prefix_clight_live_in : forall t ty rep rest collapsed id, propagate_temp_prefix_clight t ty rep rest = Some collapsed ->
  (sc_stmt_live_in id rest = true -> sc_stmt_live_in id collapsed = true \/ id = pos_of_z t) /\ (sc_expr_reads_id id rep = true -> sc_stmt_live_in id collapsed = true) /\
  (sc_stmt_live_in id collapsed = true -> sc_expr_reads_id id rep = true \/ (id <> pos_of_z t /\ sc_stmt_live_in id rest = true)).
Proof. intros t ty rep rest; induction rest as [|l r| | | | |rest1 IHrest1 rest2 IHrest2| | | | | | | | |]; intros collapsed id Hpr; simpl in Hpr; try discriminate.
  - destruct r; try discriminate; destruct (Pos.eqb (pos_of_z tid) (pos_of_z t) && btype_eqb ty0 ty && negb (sc_expr_reads_id (pos_of_z t) l)) eqn:Hc; [|discriminate]; inv Hpr.
    apply andb_true_iff in Hc; destruct Hc as [Hc1 Hnl]; apply andb_true_iff in Hc1; destruct Hc1 as [Htid _]; apply Pos.eqb_eq in Htid; apply negb_true_iff in Hnl; simpl. repeat split; intro H;
      [ apply orb_true_iff in H; destruct H as [Hl|Hr]; [left; rewrite Hl; reflexivity | right; apply Pos.eqb_eq in Hr; congruence] | rewrite H, orb_true_r; reflexivity
      | apply orb_true_iff in H; destruct H as [Hl|Hr]; [right; split; [intro Heq; subst; rewrite Hl in Hnl; discriminate | rewrite Hl; reflexivity] | left; exact Hr] ].
  - destruct rest1 as [|l r| | | | | | | | | | | | | |]; try discriminate; destruct r; try discriminate; destruct (Pos.eqb (pos_of_z tid) (pos_of_z t) && btype_eqb ty0 ty && negb (sc_expr_reads_id (pos_of_z t) l)) eqn:Hc; [|discriminate].
    apply andb_true_iff in Hc; destruct Hc as [Hc1 Hnl]; apply andb_true_iff in Hc1; destruct Hc1 as [Htid _]; apply Pos.eqb_eq in Htid; apply negb_true_iff in Hnl. destruct (propagate_temp_prefix_clight t ty rep rest2) as [rest2'|] eqn:Hsub;
      [ inv Hpr; destruct (IHrest2 rest2' id eq_refl) as [H1 [H2 H3]]; simpl; repeat split; intro H;
        [ apply orb_true_iff in H; destruct H as [Ha|Hb]; [apply orb_true_iff in Ha; destruct Ha as [Hl|Hr]; [left; rewrite Hl; reflexivity | right; apply Pos.eqb_eq in Hr; congruence] | destruct (H1 Hb) as [Hr2|Heq]; [left; rewrite Hr2, orb_true_r; reflexivity | right; exact Heq]]
        | rewrite H, orb_true_r; reflexivity
        | apply orb_true_iff in H; destruct H as [Ha|Hb]; [apply orb_true_iff in Ha; destruct Ha as [Hl|Hr]; [right; split; [intro Heq; subst; rewrite Hl in Hnl; discriminate | rewrite Hl; reflexivity] | left; exact Hr] | destruct (H3 Hb) as [Hr|[Hne Hr2]]; [left; exact Hr | right; split; [exact Hne | rewrite Hr2, orb_true_r; reflexivity]]] ]
      | destruct (negb (sc_stmt_reads_id (pos_of_z t) rest2)) eqn:Hnr; [|discriminate]; apply negb_true_iff in Hnr; inv Hpr; simpl; repeat split; intro H;
        [ apply orb_true_iff in H; destruct H as [Ha|Hb]; [apply orb_true_iff in Ha; destruct Ha as [Hl|Hr]; [left; rewrite Hl; reflexivity | right; apply Pos.eqb_eq in Hr; congruence] | left; rewrite Hb, orb_true_r; reflexivity]
        | rewrite H, orb_true_r; reflexivity
        | apply orb_true_iff in H; destruct H as [Ha|Hb]; [apply orb_true_iff in Ha; destruct Ha as [Hl|Hr]; [right; split; [intro Heq; subst; rewrite Hl in Hnl; discriminate | rewrite Hl; reflexivity] | left; exact Hr] | right; split; [intro Heq; subst; pose proof (sc_stmt_live_in_reads _ _ Hb); congruence | rewrite Hb, orb_true_r; reflexivity]] ] ]. Qed.
Lemma norm_chained_assign_clight_live_in_sub : forall s after id, sc_stmt_live_in id (norm_chained_assign_clight_aux after s) = true -> sc_stmt_live_in id s = true.
Proof. intros s; induction s using clight_stmt_ind_full; intros after id Hrd; simpl in *; try exact Hrd.
  - assert (Hns_seq : (match s1 with KSSet _ _ => False | _ => True end) ->
      sc_stmt_live_in id (KSSeq (norm_chained_assign_clight_aux (fun id0 => sc_stmt_live_in id0 (norm_chained_assign_clight_aux after s2) || after id0) s1) (norm_chained_assign_clight_aux after s2)) = true ->
      sc_stmt_live_in id s1 || sc_stmt_live_in id s2 = true).
    { intros Hns Hs; pose proof (norm_chained_assign_clight_not_set (fun id0 => sc_stmt_live_in id0 (norm_chained_assign_clight_aux after s2) || after id0) s1) as Hn;
      destruct (norm_chained_assign_clight_aux (fun id0 => sc_stmt_live_in id0 (norm_chained_assign_clight_aux after s2) || after id0) s1) eqn:Es1;
      try (match type of Hs with sc_stmt_live_in id (KSSeq ?a ?b) = true => change (sc_stmt_live_in id a || sc_stmt_live_in id b = true) in Hs; apply orb_true_iff in Hs; destruct Hs as [Ha|Hb]; [rewrite <- Es1 in Ha; rewrite (IHs1 _ id Ha); reflexivity | rewrite (IHs2 _ id Hb), orb_true_r; reflexivity] end).
      exfalso; exact (Hn _ _ Hns eq_refl). }
    destruct s1 as [| |t rhs| | | | | | | | | | | | |]; try (exact (Hns_seq I Hrd)).
    destruct (negb (after (pos_of_z t)) && match rhs with KETemp t1 _ => negb (Pos.eqb (pos_of_z t) (pos_of_z t1)) | _ => is_scalar_const_clight rhs end);
      [destruct (propagate_temp_prefix_clight t (clight_typeof rhs) rhs (norm_chained_assign_clight_aux after s2)) as [col|] eqn:Hpr | ];
      [ destruct (proj2 (proj2 (propagate_temp_prefix_clight_live_in t _ rhs _ col id Hpr)) Hrd) as [Hr|[Hne H2]];
        [destruct (Pos.eqb (pos_of_z t) id); [exact Hr | rewrite Hr; reflexivity]
        | destruct (Pos.eqb (pos_of_z t) id) eqn:Eq; [apply Pos.eqb_eq in Eq; exfalso; exact (Hne (eq_sym Eq)) | rewrite (IHs2 after id H2), orb_true_r; reflexivity]]
      | simpl in Hrd; destruct (Pos.eqb (pos_of_z t) id); [exact Hrd | apply orb_true_iff in Hrd; destruct Hrd as [Hr|H2]; [rewrite Hr; reflexivity | rewrite (IHs2 after id H2), orb_true_r; reflexivity]]
      | simpl in Hrd; destruct (Pos.eqb (pos_of_z t) id); [exact Hrd | apply orb_true_iff in Hrd; destruct Hrd as [Hr|H2]; [rewrite Hr; reflexivity | rewrite (IHs2 after id H2), orb_true_r; reflexivity]] ].
  - apply orb_true_iff in Hrd; destruct Hrd as [Hct|Hf]; [apply orb_true_iff in Hct; destruct Hct as [Hc|Ht]; [rewrite Hc; reflexivity | rewrite (IHs1 _ id Ht), orb_true_r; reflexivity] | rewrite (IHs2 _ id Hf), orb_true_r; reflexivity].
  - apply orb_true_iff in Hrd; destruct Hrd as [Hb|Hi]; [rewrite (IHs1 _ id Hb); reflexivity | rewrite (IHs2 _ id Hi), orb_true_r; reflexivity].
  - apply orb_true_iff in Hrd; destruct Hrd as [Hc|Hcs]; [rewrite Hc; reflexivity | apply orb_true_iff; right; match goal with Hca : clight_cases_all _ ?cs |- _ => set (la := fun id0 : ident => sc_cases_live_in id0 cs || after id0) in Hcs; clearbody la; clear - Hca Hcs; induction cs as [|[k b] tl IHc]; simpl in *; [discriminate | destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs; destruct Hcs as [Hb'|Htl']; [rewrite (Hb _ id Hb'); reflexivity | rewrite (IHc Htl Htl'), orb_true_r; reflexivity]] end].
  - apply (IHs after id Hrd).
Qed.
Lemma norm_chained_assign_clight_aux_sound : forall fe ge e s after le1 le2 m tr le1' m' out (P : ident -> Prop),
  ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (norm_chained_assign_clight_aux after s)) tr le1' m' out -> (forall id, after id = false -> ~ P id) ->
  te_agree_on (fun id => sc_stmt_live_in id (norm_chained_assign_clight_aux after s) = true \/ P id) le1 le2 ->
  exists le2', ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt s) tr le2' m' out /\ te_agree_on P le1' le2'.
Proof. intros fe ge e s; induction s using clight_stmt_ind_full; intros after le1 le2 m tr le1' m' out P Hexec Hna Hag; cbn [norm_chained_assign_clight_aux] in *;
    try (match type of Hexec with ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt ?ks0) _ _ _ _ => destruct (exec_stmt_te_agree fe ge e ks0 le1 le2 m tr le1' m' out Hexec (fun id => sc_stmt_reads_id id ks0 = true \/ P id) (fun id Hid => or_introl Hid) Hag) as [le2' [H2 Hag2]]; exists le2'; split; [exact H2 | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp] end).
  - assert (Hseq_ok : (match s1 with KSSet _ _ => False | _ => True end) -> let la := fun id => sc_stmt_live_in id (norm_chained_assign_clight_aux after s2) || after id in
      ClightBigstep.exec_stmt fe ge e le1 m (Clight.Ssequence (to_clight_stmt (norm_chained_assign_clight_aux la s1)) (to_clight_stmt (norm_chained_assign_clight_aux after s2))) tr le1' m' out ->
      te_agree_on (fun id => sc_stmt_live_in id (KSSeq (norm_chained_assign_clight_aux la s1) (norm_chained_assign_clight_aux after s2)) = true \/ P id) le1 le2 ->
      exists le2', ClightBigstep.exec_stmt fe ge e le2 m (Clight.Ssequence (to_clight_stmt s1) (to_clight_stmt s2)) tr le2' m' out /\ te_agree_on P le1' le2').
    { intros Hns la Hseq HagS; set (Pmid := fun id => sc_stmt_live_in id (norm_chained_assign_clight_aux after s2) = true \/ P id).
      assert (Hna1 : forall id, la id = false -> ~ Pmid id) by (intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf; destruct Hf as [Hr0 Ha0]; [congruence | exact (Hna id Ha0 Hp)]).
      assert (Hli_eq : forall id, sc_stmt_live_in id (KSSeq (norm_chained_assign_clight_aux la s1) (norm_chained_assign_clight_aux after s2)) = sc_stmt_live_in id (norm_chained_assign_clight_aux la s1) || sc_stmt_live_in id (norm_chained_assign_clight_aux after s2))
        by (intro id; pose proof (norm_chained_assign_clight_not_set la s1) as Hn; destruct (norm_chained_assign_clight_aux la s1); [..]; try reflexivity; exfalso; exact (Hn _ _ Hns eq_refl)).
      assert (Hag1_in : te_agree_on (fun id => sc_stmt_live_in id (norm_chained_assign_clight_aux la s1) = true \/ Pmid id) le1 le2)
        by (eapply te_agree_on_mono; [|exact HagS]; intros id [Ha|[Hb|Hp]]; [left; rewrite Hli_eq, Ha; reflexivity | left; rewrite Hli_eq, Hb, orb_true_r; reflexivity | right; exact Hp]).
      inv Hseq; [ match goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (norm_chained_assign_clight_aux la s1)) _ _ _ _, H2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (norm_chained_assign_clight_aux after s2)) _ _ _ _ |- _ =>
                    destruct (IHs1 la le1 le2 m _ _ _ _ Pmid H1 Hna1 Hag1_in) as [le2m [Hs1 Hag1]]; destruct (IHs2 after _ le2m _ _ le1' m' out P H2 Hna Hag1) as [le2' [Hs2 Hag2]]; exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2] end
                | match goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (norm_chained_assign_clight_aux la s1)) _ _ _ _ |- _ =>
                    destruct (IHs1 la le1 le2 m tr le1' m' out Pmid H1 Hna1 Hag1_in) as [le2' [Hs1 Hag1]]; exists le2'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | eapply te_agree_on_mono; [|exact Hag1]; intros id Hp; right; exact Hp] end ]. }
    destruct s1 as [| |t rhs| | | | | | | | | | | | |]; try (exact (Hseq_ok I Hexec Hag)).
    assert (Hkeep : ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (KSSeq (KSSet t rhs) (norm_chained_assign_clight_aux after s2))) tr le1' m' out ->
      te_agree_on (fun id => sc_stmt_live_in id (KSSeq (KSSet t rhs) (norm_chained_assign_clight_aux after s2)) = true \/ P id) le1 le2 ->
      exists le2', ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSSeq (KSSet t rhs) s2)) tr le2' m' out /\ te_agree_on P le1' le2').
    { intros Hk HagK; inv Hk; [|match goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
      match goal with Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hrest : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (norm_chained_assign_clight_aux after s2)) _ _ _ _ |- _ =>
        rename Hset into Hset_; rename Hrest into Hrest_ end. inv Hset_; match goal with Hrv : Clight.eval_expr _ _ _ _ (to_clight_expr rhs) _ |- _ => rename Hrv into Hrv_ end.
      assert (Hrhs2 : Clight.eval_expr ge e le2 _ (to_clight_expr rhs) v) by (eapply (proj1 (eval_expr_te_agree ge e _ le1 le2)); [exact Hrv_ | reflexivity | intros id Hid; apply HagK; left; simpl; destruct (Pos.eqb (pos_of_z t) id); [exact Hid | rewrite Hid; reflexivity]]).
      destruct (IHs2 after (Maps.PTree.set (pos_of_z t) v le1) (Maps.PTree.set (pos_of_z t) v le2) _ _ le1' m' out P Hrest_ Hna) as [le2' [Hs2 Hag2]];
        [ intros id [Hrd|Hp]; destruct (Pos.eq_dec id (pos_of_z t)) as [->|Hne]; try (rewrite !Maps.PTree.gss; reflexivity); rewrite !Maps.PTree.gso by exact Hne; apply HagK;
          [left; simpl; destruct (Pos.eqb (pos_of_z t) id) eqn:Eq; [apply Pos.eqb_eq in Eq; exfalso; exact (Hne (eq_sym Eq)) | rewrite Hrd, orb_true_r; reflexivity] | right; exact Hp]
        | exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hrhs2 | exact Hs2] | exact Hag2] ]. }
    destruct (negb (after (pos_of_z t)) && match rhs with KETemp t1 _ => negb (Pos.eqb (pos_of_z t) (pos_of_z t1)) | _ => is_scalar_const_clight rhs end) eqn:Hcan;
      [destruct (propagate_temp_prefix_clight t (clight_typeof rhs) rhs (norm_chained_assign_clight_aux after s2)) as [col|] eqn:Hpr | ]; try (exact (Hkeep Hexec Hag)).
    apply andb_true_iff in Hcan; destruct Hcan as [Hna_t Hrep]; apply negb_true_iff in Hna_t.
    assert (Hrep' : match rhs with KETemp t1 _ => Pos.eqb (pos_of_z t) (pos_of_z t1) = false | _ => is_scalar_const_clight rhs = true end) by (destruct rhs; try apply negb_true_iff in Hrep; exact Hrep).
    destruct (propagate_temp_prefix_clight_sound fe ge e t (clight_typeof rhs) rhs (norm_chained_assign_clight_aux after s2) col le1 m tr le1' m' out Hpr Hrep' eq_refl Hexec) as [le_mid [Hseq_mid Hag_mid]].
    inv Hseq_mid; [|match goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
    match goal with Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hrest : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (norm_chained_assign_clight_aux after s2)) _ _ _ _ |- _ =>
      rename Hset into Hset_; rename Hrest into Hrest_ end. inv Hset_; match goal with Hrv : Clight.eval_expr _ _ _ _ (to_clight_expr rhs) _ |- _ => rename Hrv into Hrv_ end.
    assert (Hrhs2 : Clight.eval_expr ge e le2 _ (to_clight_expr rhs) v) by (eapply (proj1 (eval_expr_te_agree ge e _ le1 le2)); [exact Hrv_ | reflexivity | intros id Hid; apply Hag; left; exact (proj1 (proj2 (propagate_temp_prefix_clight_live_in t _ rhs _ col id Hpr)) Hid)]).
    destruct (IHs2 after (Maps.PTree.set (pos_of_z t) v le1) (Maps.PTree.set (pos_of_z t) v le2) _ _ le_mid m' out P Hrest_ Hna) as [le2' [Hs2 Hag2]];
      [ intros id [Hrd|Hp]; destruct (Pos.eq_dec id (pos_of_z t)) as [->|Hne]; try (rewrite !Maps.PTree.gss; reflexivity); rewrite !Maps.PTree.gso by exact Hne; apply Hag; [left; destruct (proj1 (propagate_temp_prefix_clight_live_in t _ rhs _ col id Hpr) Hrd) as [Hc|Heq]; [exact Hc | contradiction] | right; exact Hp]
      | exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hrhs2 | exact Hs2] | eapply te_agree_on_trans; [eapply te_agree_on_mono; [|exact Hag_mid]; intros id Hp Heq; subst; exact (Hna _ Hna_t Hp) | exact Hag2]] ].
  - simpl in *; inv Hexec; match goal with Hc : Clight.eval_expr _ _ _ _ _ _, Hb : Cop.bool_val _ _ _ = Some _, Hs : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
        rename Hc into Hc_; rename Hb into Hb_; rename Hs into Hs_ end; destruct b;
      [ destruct (IHs1 after le1 le2 m tr le1' m' out P Hs_ Hna (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_l _ _ (orb_r _ _ Hr)) | or_intror Hp => or_intror Hp end) Hag)) as [le2' [H1 Hag1]];
        exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [eapply (proj1 (eval_expr_te_agree ge e m le1 le2)); [exact Hc_ | reflexivity | intros id Hid; apply Hag; left; rewrite Hid; reflexivity] | exact Hb_ | exact H1] | exact Hag1]
      | destruct (IHs2 after le1 le2 m tr le1' m' out P Hs_ Hna (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_r _ _ Hr) | or_intror Hp => or_intror Hp end) Hag)) as [le2' [H2 Hag2]];
        exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [eapply (proj1 (eval_expr_te_agree ge e m le1 le2)); [exact Hc_ | reflexivity | intros id Hid; apply Hag; left; rewrite Hid; reflexivity] | exact Hb_ | exact H2] | exact Hag2] ].
  - simpl in *; set (la := fun id : ident => sc_stmt_live_in id s1 || sc_stmt_live_in id s2 || after id). set (b1 := norm_chained_assign_clight_aux la s1); set (b2 := norm_chained_assign_clight_aux la s2).
    set (Ploop := fun id : ident => sc_stmt_live_in id b1 = true \/ sc_stmt_live_in id b2 = true \/ P id). assert (Hna_la : forall id, la id = false -> ~ Ploop id).
    { intros id Hf [H1|[H2|Hp]]; unfold la in Hf; apply orb_false_iff in Hf; destruct Hf as [H12 Ha]; apply orb_false_iff in H12; destruct H12 as [Hs1 Hs2];
        [pose proof (norm_chained_assign_clight_live_in_sub s1 la id H1); congruence | pose proof (norm_chained_assign_clight_live_in_sub s2 la id H2); congruence | exact (Hna id Ha Hp)]. }
    assert (Hag0 : te_agree_on Ploop le1 le2)
      by (eapply te_agree_on_mono; [|exact Hag]; intros id [H1|[H2|Hp]]; [left; unfold b1, la in H1; rewrite H1; reflexivity | left; unfold b2, la in H2; rewrite H2, orb_true_r; reflexivity | right; exact Hp]).
    destruct (exec_Sloop_te_sim fe ge e Ploop (to_clight_stmt b1) (to_clight_stmt s1) (to_clight_stmt b2) (to_clight_stmt s2)
      (fun leA leB m0 t0 leA' m0' out0 Hs HagL => IHs1 la leA leB m0 t0 leA' m0' out0 Ploop Hs Hna_la (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl Hr | or_intror Hp => Hp end) HagL))
      (fun leA leB m0 t0 leA' m0' out0 Hs HagL => IHs2 la leA leB m0 t0 leA' m0' out0 Ploop Hs Hna_la (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_intror (or_introl Hr) | or_intror Hp => Hp end) HagL))
      le1 le2 m tr le1' m' out Hexec Hag0) as [le2' [Hlp Hag2]]. exists le2'; split; [exact Hlp | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; right; exact Hp].
  - simpl in *; set (la := fun id : ident => sc_cases_live_in id cases || after id).
    set (cs' := (fix go (l : list (option Z * clight_stmt)) := match l with nil => nil | (k, b) :: tl => (k, norm_chained_assign_clight_aux la b) :: go tl end) cases).
    set (Psw := fun id : ident => sc_cases_live_in id cs' = true \/ P id). assert (Hna_la : forall id, la id = false -> ~ Psw id).
    { intros id Hf [Hrd|Hp]; unfold la in Hf; apply orb_false_iff in Hf; destruct Hf as [Hcs Ha]; [|exact (Hna id Ha Hp)]. assert (Hsub : sc_cases_live_in id cs' = true -> sc_cases_live_in id cases = true)
        by (unfold cs'; clearbody la; clear - id la; induction cases as [|[k b] tl IHc]; simpl; [discriminate | intro H; apply orb_true_iff in H; destruct H as [Hb|Htl]; [rewrite (norm_chained_assign_clight_live_in_sub b la id Hb); reflexivity | rewrite (IHc Htl), orb_true_r; reflexivity]]).
      pose proof (Hsub Hrd); congruence. } inv Hexec; match goal with Hc : Clight.eval_expr _ _ _ _ _ _, Hsa : Cop.sem_switch_arg _ _ = Some _, Hsw : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      rename Hc into Hc_; rename Hsa into Hsa_; rename Hsw into Hsw_ end. assert (Hc2 : Clight.eval_expr ge e le2 m (to_clight_expr c) v)
      by (eapply (proj1 (eval_expr_te_agree ge e m le1 le2)); [exact Hc_ | reflexivity | intros id Hid; apply Hag; left; rewrite Hid; reflexivity]). assert (HagP : te_agree_on Psw le1 le2).
    { eapply te_agree_on_mono; [|exact Hag]; intros id [Hr|Hp]; [left | right; exact Hp].
      assert (Hcs_eq : forall l, (fix any_cs l0 := match l0 with nil => false | (_, b) :: tl => sc_stmt_live_in id b || any_cs tl end) l = sc_cases_live_in id l)
        by (induction l as [|[k b] tl IH]; [reflexivity | simpl; rewrite IH; reflexivity]). unfold cs', la in Hr; rewrite Hcs_eq, Hr, orb_true_r; reflexivity. }
    match type of Hsw_ with ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ?out0 =>
      assert (Hsim : exists le2', ClightBigstep.exec_stmt fe ge e le2 m (Clight.seq_of_labeled_statement (Clight.select_switch n ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end) cases))) tr le2' m' out0 /\ te_agree_on Psw le1' le2') end.
    { eapply seq_of_ls_te_sim; [apply select_switch_rel | exact Hsw_ | exact HagP]. assert (Hgen : forall l, clight_cases_all (fun b => forall a0 leA leB m0 tr0 leA' m0' out0 (Q : ident -> Prop),
          ClightBigstep.exec_stmt fe ge e leA m0 (to_clight_stmt (norm_chained_assign_clight_aux a0 b)) tr0 leA' m0' out0 -> (forall id, a0 id = false -> ~ Q id) ->
          te_agree_on (fun id => sc_stmt_live_in id (norm_chained_assign_clight_aux a0 b) = true \/ Q id) leA leB ->
          exists leB', ClightBigstep.exec_stmt fe ge e leB m0 (to_clight_stmt b) tr0 leB' m0' out0 /\ te_agree_on Q leA' leB') l ->
        (forall id, sc_cases_live_in id ((fix go l0 := match l0 with nil => nil | (k, b) :: tl => (k, norm_chained_assign_clight_aux la b) :: go tl end) l) = true -> Psw id) ->
        ls_rel (fun b1 b2 => forall leA leB m0 tr0 leA' m0' out0, ClightBigstep.exec_stmt fe ge e leA m0 b1 tr0 leA' m0' out0 -> te_agree_on Psw leA leB -> exists leB', ClightBigstep.exec_stmt fe ge e leB m0 b2 tr0 leB' m0' out0 /\ te_agree_on Psw leA' leB')
          ((fix to_ls l0 := match l0 with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end) ((fix go l0 := match l0 with nil => nil | (k, b) :: tl => (k, norm_chained_assign_clight_aux la b) :: go tl end) l))
          ((fix to_ls l0 := match l0 with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end) l)).
      { clear - Hna_la; induction l as [|[k b] tl IHl]; intros Hall Hsub; simpl in *; [exact I | destruct Hall as [Hb Htl]; repeat split;
          [ intros leA leB m0 tr0 leA' m0' out0 Hs HagA; apply (Hb la leA leB m0 tr0 leA' m0' out0 Psw Hs Hna_la);
            eapply te_agree_on_mono; [|exact HagA]; intros id [Hr|Hp]; [apply Hsub; rewrite Hr; reflexivity | exact Hp] | apply IHl; [exact Htl | intros id Hid; apply Hsub; rewrite Hid, orb_true_r; reflexivity] ]]. }
      match goal with Hca : clight_cases_all _ cases |- _ => apply Hgen; [exact Hca | intros id Hid; left; exact Hid] end. }
    destruct Hsim as [le2' [Hsw2 Hag2]]; exists le2'; split; [econstructor; [exact Hc2 | exact Hsa_ | exact Hsw2] | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp].
  - inv Hexec. Qed.
Theorem norm_chained_assign_clight_sound : forall fe ge e s le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_chained_assign_clight s)) tr le' m' out ->
  exists le_orig', ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig' m' out.
Proof. intros fe ge e s le m tr le' m' out Hexec;
    destruct (norm_chained_assign_clight_aux_sound fe ge e s (fun _ => false) le le m tr le' m' out (fun _ => False) Hexec (fun _ _ H => H) (te_agree_on_refl _ _)) as [le2' [H _]]; exists le2'; exact H. Qed.

(* ========================================================================= *)
(* 6. CIL te_agree & Soundness of Pass D (CIL), Pass E, and Pass F           *)
(* ========================================================================= *)
Lemma cil_lval_reads_id_to_expr : forall id lv, cil_expr_reads_id id (cil_lval_to_expr lv) = cil_lval_reads_id id lv.
Proof. intros id; induction lv; simpl; try reflexivity; exact IHlv. Qed.
Lemma cil_eval_expr_te_agree : forall ge e m le1 le2, (forall a v, Clight.eval_expr ge e le1 m a v -> forall ce, a = cil_to_clight_expr ce ->
      (forall id, cil_expr_reads_id id ce = true -> Maps.PTree.get id le1 = Maps.PTree.get id le2) -> Clight.eval_expr ge e le2 m a v) /\
    (forall a loc ofs bf, Clight.eval_lvalue ge e le1 m a loc ofs bf -> forall ce, a = cil_to_clight_expr ce ->
      (forall id, cil_expr_reads_id id ce = true -> Maps.PTree.get id le1 = Maps.PTree.get id le2) -> Clight.eval_lvalue ge e le2 m a loc ofs bf).
Proof. intros ge e m le1 le2; apply Clight.eval_expr_lvalue_ind; intros; try solve [constructor | constructor; assumption | eapply Clight.eval_Evar_global; eassumption].
  - destruct ce; simpl in H0; try discriminate; inv H0; constructor; rewrite <- H1; [exact H | simpl; apply Pos.eqb_refl].
  - destruct ce; simpl in H1; try discriminate; inv H1; constructor; eapply H0; [reflexivity | exact H2].
  - destruct ce; simpl in H2; try discriminate; inv H2; econstructor; [eapply H0; [reflexivity | exact H3] | exact H1].
  - destruct ce; simpl in H4; try discriminate; inv H4; econstructor; [eapply H0; [reflexivity | intros id Hid; apply H5; simpl; rewrite Hid; reflexivity] | eapply H2; [reflexivity | intros id Hid; apply H5; simpl; rewrite Hid, orb_true_r; reflexivity] | exact H3].
  - destruct ce; simpl in H2; try discriminate; inv H2; econstructor; [eapply H0; [reflexivity | exact H3] | exact H1].
  - econstructor; [eapply H0; eassumption | exact H1].
  - destruct ce; simpl in H1; try discriminate; inv H1; constructor; eapply H0; [reflexivity | exact H2].
  - destruct ce; simpl in H4; try discriminate; inv H4; eapply Clight.eval_Efield_struct; [eapply H0; [reflexivity | exact H5] | exact H1 | exact H2 | exact H3].
  - destruct ce; simpl in H4; try discriminate; inv H4; eapply Clight.eval_Efield_union; [eapply H0; [reflexivity | exact H5] | exact H1 | exact H2 | exact H3]. Qed.
Lemma cil_eval_exprlist_te_agree : forall ge e m le1 le2 es tys vs, Clight.eval_exprlist ge e le1 m (map cil_to_clight_expr es) tys vs ->
  (forall id, cil_expr_list_reads_id id es = true -> Maps.PTree.get id le1 = Maps.PTree.get id le2) -> Clight.eval_exprlist ge e le2 m (map cil_to_clight_expr es) tys vs.
Proof. intros ge e m le1 le2 es; induction es as [|eh et IH]; intros tys vs Hev Hag; simpl in *;
    [inv Hev; constructor | inv Hev; econstructor; [eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [eassumption | reflexivity | intros id Hid; apply Hag; rewrite Hid; reflexivity] | eassumption | apply IH; [eassumption | intros id Hid; apply Hag; rewrite Hid, orb_true_r; reflexivity]]].
Qed.
Lemma cil_exec_stmt_te_agree : forall fe ge e cs le1 le2 m tr le1' m' out, ClightBigstep.exec_stmt fe ge e le1 m (cil_to_clight_stmt cs) tr le1' m' out -> forall P : ident -> Prop,
    (forall id, cil_stmt_reads_id id cs = true -> P id) -> te_agree_on P le1 le2 -> exists le2', ClightBigstep.exec_stmt fe ge e le2 m (cil_to_clight_stmt cs) tr le2' m' out /\ te_agree_on P le1' le2'.
Proof. intros fe ge e cs; induction cs using cil_stmt_ind_full; intros le1 le2 m tr le1' m' out Hexec P Hread Hag; simpl in *; try solve [inv Hexec; exists le2; split; [constructor | exact Hag]].
  - inv Hexec; exists le2; split; [eapply ClightBigstep.exec_Sassign; [eapply (proj2 (cil_eval_expr_te_agree ge e m _ le2)); [eassumption | reflexivity | intros id Hid; apply Hag, Hread; rewrite cil_lval_reads_id_to_expr in Hid; rewrite Hid; reflexivity] | eapply (proj1 (cil_eval_expr_te_agree ge e m _ le2)); [eassumption | reflexivity | intros id Hid; apply Hag, Hread; rewrite Hid, orb_true_r; reflexivity] | eassumption | eassumption] | exact Hag].
  - inv Hexec; exists (Maps.PTree.set (pos_of_z t) v le2); split; [eapply ClightBigstep.exec_Sset; eapply (proj1 (cil_eval_expr_te_agree ge e _ _ le2)); [eassumption | reflexivity | intros id Hid; apply Hag, Hread; exact Hid] | apply te_agree_on_set_same; exact Hag].
  - inv Hexec; exists (Clight.set_opttemp (option_map pos_of_z ret) vres le2); split; [eapply ClightBigstep.exec_Scall; [eassumption | eapply (proj1 (cil_eval_expr_te_agree ge e m _ le2)); [eassumption | reflexivity | intros id Hid; apply Hag, Hread; rewrite Hid; reflexivity] | eapply cil_eval_exprlist_te_agree; [eassumption | intros id Hid; apply Hag, Hread; rewrite Hid, orb_true_r; reflexivity] | eassumption | eassumption | eassumption] | destruct ret; simpl; [apply te_agree_on_set_same; exact Hag | exact Hag]].
  - inv Hexec; exists (Clight.set_opttemp (Some (pos_of_z r)) vres le2); split; [eapply ClightBigstep.exec_Sbuiltin; [eapply cil_eval_exprlist_te_agree with (es := [a]); [eassumption | intros id Hid; apply Hag, Hread; simpl in *; rewrite orb_false_r in Hid; exact Hid] | eassumption] | simpl; apply te_agree_on_set_same; exact Hag].
  - inv Hexec; exists le2; split; [change le2 with (Clight.set_opttemp None vres le2); eapply ClightBigstep.exec_Sbuiltin; [eapply cil_eval_exprlist_te_agree with (es := [a; r]); [eassumption | intros id Hid; apply Hag, Hread; simpl in *; rewrite orb_false_r in Hid; exact Hid] | eassumption] | exact Hag].
  - inv Hexec; [ match goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt cs1) _ _ _ _, H2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt cs2) _ _ _ _ |- _ =>
                   destruct (IHcs1 _ _ _ _ _ _ _ H1 P (fun id Hid => Hread id (orb_l _ _ Hid)) Hag) as [le2m [Hs1 Hag1]];
                   destruct (IHcs2 _ _ _ _ _ _ _ H2 P (fun id Hid => Hread id (orb_r _ _ Hid)) Hag1) as [le2' [Hs2 Hag2]]; exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2] end
               | match goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt cs1) _ _ _ _ |- _ => destruct (IHcs1 _ _ _ _ _ _ _ H1 P (fun id Hid => Hread id (orb_l _ _ Hid)) Hag) as [le2' [Hs1 Hag1]];
                   exists le2'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Hag1] end ].
  - inv Hexec; match goal with Hc : Clight.eval_expr _ _ _ _ _ _, Hb : Cop.bool_val _ _ _ = Some _, Hs : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      rename Hc into Hc_; rename Hb into Hb_; rename Hs into Hs_ end; destruct b; [ destruct (IHcs1 _ _ _ _ _ _ _ Hs_ P (fun id Hid => Hread id (orb_l _ _ (orb_r _ _ Hid))) Hag) as [le2' [H1 Hag1]];
        exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [exact Hc_ | reflexivity | intros id Hid; apply Hag, Hread; rewrite Hid; reflexivity] | exact Hb_ | exact H1] | exact Hag1]
      | destruct (IHcs2 _ _ _ _ _ _ _ Hs_ P (fun id Hid => Hread id (orb_r _ _ Hid)) Hag) as [le2' [H2 Hag2]];
        exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [exact Hc_ | reflexivity | intros id Hid; apply Hag, Hread; rewrite Hid; reflexivity] | exact Hb_ | exact H2] | exact Hag2] ].
  - eapply exec_Sloop_te_sim; [| | exact Hexec | exact Hag]; [ intros leA leB m0 t0 leA' m0' out0 Hs HagL; exact (IHcs1 _ _ _ _ _ _ _ Hs P (fun id Hid => Hread id (orb_l _ _ Hid)) HagL)
      | intros leA leB m0 t0 leA' m0' out0 Hs HagL; exact (IHcs2 _ _ _ _ _ _ _ Hs P (fun id Hid => Hread id (orb_r _ _ Hid)) HagL) ].
  - inv Hexec; match goal with Hc : Clight.eval_expr _ _ _ _ _ _, Hsa : Cop.sem_switch_arg _ _ = Some _, Hsw : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      rename Hc into Hc_; rename Hsa into Hsa_; rename Hsw into Hsw_ end.
    assert (Hc2 : Clight.eval_expr ge e le2 m (cil_to_clight_expr c) v) by (eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [exact Hc_ | reflexivity | intros id Hid; apply Hag, Hread; rewrite Hid; reflexivity]).
    match type of Hsw_ with ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ?out0 =>
      assert (Hsim : exists le2', ClightBigstep.exec_stmt fe ge e le2 m (Clight.seq_of_labeled_statement (Clight.select_switch n ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) cases))) tr le2' m' out0 /\ te_agree_on P le1' le2') end.
    { eapply seq_of_ls_te_sim; [apply select_switch_rel | exact Hsw_ | exact Hag]. match goal with Hca : cil_cases_all _ cases |- _ =>
        assert (Hsub_cs : forall id, (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_reads_id id b || go tl end) cases = true -> P id)
          by (intros id Hid; apply Hread; rewrite Hid, orb_true_r; reflexivity); clear - Hca Hsub_cs; induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split;
          [ intros leA leB m0 tr0 leA' m0' out0 Hs HagA; apply (Hb _ _ _ _ _ _ _ Hs P (fun id Hid => Hsub_cs id (orb_l _ _ Hid)) HagA)
          | apply IHc; [exact Htl | intros id Hid; apply Hsub_cs; rewrite Hid, orb_true_r; reflexivity] ]] end. }
    destruct Hsim as [le2' [Hsw2 Hag2]]; exists le2'; split; [eapply ClightBigstep.exec_Sswitch; [exact Hc2 | exact Hsa_ | exact Hsw2] | exact Hag2].
  - destruct oe; [inv Hexec; exists le2; split; [eapply ClightBigstep.exec_Sreturn_some; eapply (proj1 (cil_eval_expr_te_agree ge e _ _ le2)); [eassumption | reflexivity | intros id Hid; apply Hag, Hread; exact Hid] | exact Hag] | inv Hexec; exists le2; split; [constructor | exact Hag]].
  - inv Hexec.
  - inv Hexec. Qed.
Lemma propagate_temp_prefix_cil_sound : forall fe ge e t ty rep rest collapsed le m v tr le' m' out, propagate_temp_prefix_cil t ty rep rest = Some collapsed ->
    (match rep with CETemp t1 _ => Pos.eqb (pos_of_z t) (pos_of_z t1) = false | _ => is_scalar_const_cil rep = true end) -> cil_typeof rep = ty -> Clight.eval_expr ge e le m (cil_to_clight_expr rep) v ->
    ClightBigstep.exec_stmt fe ge e (Maps.PTree.set (pos_of_z t) v le) m (cil_to_clight_stmt rest) tr le' m' out ->
    exists le2', ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt collapsed) tr le2' m' out /\ te_agree_on (fun id => id <> pos_of_z t) le' le2'.
Proof. intros fe ge e t ty rep rest; induction rest as [|lv r| | | | |rest1 IHrest1 rest2 IHrest2| | | | | | | | | |]; intros collapsed le m v tr le' m' out Hpr Hrep Hty Hrev Hexec; simpl in Hpr; try discriminate.
  - destruct r; try discriminate; destruct (Pos.eqb (pos_of_z tid) (pos_of_z t) && btype_eqb ty0 ty && negb (cil_lval_reads_id (pos_of_z t) lv)) eqn:Hc; [|discriminate].
    inv Hpr; apply andb_true_iff in Hc; destruct Hc as [H1 Hnl]; apply andb_true_iff in H1; destruct H1 as [Htid Hty0]; apply Pos.eqb_eq in Htid; apply btype_eqb_eq in Hty0; apply negb_true_iff in Hnl; inv Hexec.
    match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hrv : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) _, Hc : Cop.sem_cast _ _ _ _ = Some _, Has : Clight.assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Hrv; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; match goal with Hg : Maps.PTree.get _ _ = Some _ |- _ => rewrite Htid, Maps.PTree.gss in Hg; inv Hg end;
      exists le; split; [eapply ClightBigstep.exec_Sassign; [eapply (proj2 (cil_eval_expr_te_agree ge e m _ le)); [exact Hlv | reflexivity | intros id Hid; rewrite cil_lval_reads_id_to_expr in Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; rewrite Hid in Hnl; discriminate]] | exact Hrev | rewrite cil_to_clight_expr_typeof; exact Hc | exact Has] | intros id Hid; rewrite Maps.PTree.gso by exact Hid; reflexivity] end.
  - destruct rest1 as [|lv r| | | | | | | | | | | | | | |]; try discriminate; destruct r; try discriminate; destruct (Pos.eqb (pos_of_z tid) (pos_of_z t) && btype_eqb ty0 ty && negb (cil_lval_reads_id (pos_of_z t) lv)) eqn:Hc; [|discriminate].
    apply andb_true_iff in Hc; destruct Hc as [H1 Hnl]; apply andb_true_iff in H1; destruct H1 as [Htid Hty0]; apply Pos.eqb_eq in Htid; apply btype_eqb_eq in Hty0; apply negb_true_iff in Hnl.
    assert (Hrev_m : forall m1, Clight.eval_expr ge e le m1 (cil_to_clight_expr rep) v) by (intro m1; destruct rep; simpl in Hrep; try discriminate; (inv Hrev; [constructor; try assumption | match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end])).
    destruct (propagate_temp_prefix_cil t ty rep rest2) as [rest2'|] eqn:Hsub.
    + inv Hpr; inv Hexec; [|match goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
      match goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _, Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt rest2) _ _ _ _ |- _ =>
        rename Hs1 into Hs1_; rename Hs2 into Hs2_ end.
      inv Hs1_; match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hrv : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) _, Hc : Cop.sem_cast _ _ _ _ = Some _, Has : Clight.assign_loc _ _ _ _ _ _ _ _ |- _ =>
        rename Hlv into Hlv_; rename Hrv into Hrv_; rename Hc into Hc_; rename Has into Has_ end. inv Hrv_; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      match goal with Hg : Maps.PTree.get _ _ = Some _ |- _ => rewrite Htid, Maps.PTree.gss in Hg; inv Hg end. destruct (IHrest2 rest2' le _ _ _ le' m' out eq_refl Hrep eq_refl (Hrev_m _) Hs2_) as [le2' [Hrest2 Hag2]].
      exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sassign; [eapply (proj2 (cil_eval_expr_te_agree ge e m _ le)); [exact Hlv_ | reflexivity | intros id Hid; rewrite cil_lval_reads_id_to_expr in Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; rewrite Hid in Hnl; discriminate]] | exact Hrev | rewrite cil_to_clight_expr_typeof; exact Hc_ | exact Has_] | exact Hrest2] | exact Hag2].
    + destruct (negb (cil_stmt_reads_id (pos_of_z t) rest2)) eqn:Hnr; [|discriminate]; apply negb_true_iff in Hnr; inv Hpr; inv Hexec; [|match goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
      match goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _, Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt rest2) _ _ _ _ |- _ =>
        rename Hs1 into Hs1_; rename Hs2 into Hs2_ end.
      inv Hs1_; match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hrv : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) _, Hc : Cop.sem_cast _ _ _ _ = Some _, Has : Clight.assign_loc _ _ _ _ _ _ _ _ |- _ =>
        rename Hlv into Hlv_; rename Hrv into Hrv_; rename Hc into Hc_; rename Has into Has_ end. inv Hrv_; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      match goal with Hg : Maps.PTree.get _ _ = Some _ |- _ => rewrite Htid, Maps.PTree.gss in Hg; inv Hg end.
      destruct (cil_exec_stmt_te_agree fe ge e rest2 (Maps.PTree.set (pos_of_z t) _ le) le _ _ le' m' out Hs2_ (fun id => id <> pos_of_z t) (fun id Hid Heq => match eq_ind id (fun x => cil_stmt_reads_id x rest2 = true) Hid (pos_of_z t) Heq with Hx => eq_ind true (fun b => if b then True else False) I false (eq_trans (eq_sym Hx) Hnr) end) (fun id Hid => Maps.PTree.gso _ _ Hid)) as [le2' [Hrest2 Hag2]].
      exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sassign; [eapply (proj2 (cil_eval_expr_te_agree ge e m _ le)); [exact Hlv_ | reflexivity | intros id Hid; rewrite cil_lval_reads_id_to_expr in Hid; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; rewrite Hid in Hnl; discriminate]] | exact Hrev | rewrite cil_to_clight_expr_typeof; exact Hc_ | exact Has_] | exact Hrest2] | exact Hag2].
Qed.
Lemma norm_chained_assign_cil_aux_sound : forall fe ge e s after le1 le2 m tr le1' m' out (P : ident -> Prop), ClightBigstep.exec_stmt fe ge e le1 m (cil_to_clight_stmt s) tr le1' m' out ->
  (forall id, after id = false -> ~ P id) -> te_agree_on (fun id => cil_stmt_live_in id s = true \/ P id) le1 le2 ->
  exists le2', ClightBigstep.exec_stmt fe ge e le2 m (cil_to_clight_stmt (norm_chained_assign_cil_aux after s)) tr le2' m' out /\ te_agree_on P le1' le2'.
Proof. intros fe ge e s; induction s using cil_stmt_ind_full; intros after le1 le2 m tr le1' m' out P Hexec Hna Hag; cbn [norm_chained_assign_cil_aux] in *;
    try (match type of Hexec with ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt ?cs0) _ _ _ _ => destruct (cil_exec_stmt_te_agree fe ge e cs0 le1 le2 m tr le1' m' out Hexec (fun id => cil_stmt_reads_id id cs0 = true \/ P id) (fun id Hid => or_introl Hid) Hag) as [le2' [H2 Hag2]]; exists le2'; split; [exact H2 | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp] end).
  - assert (Hseq_ok : (match s1 with CSSetTemp _ _ => False | _ => True end) -> let la := fun id => cil_stmt_live_in id s2 || after id in
      exists le2', ClightBigstep.exec_stmt fe ge e le2 m (Clight.Ssequence (cil_to_clight_stmt (norm_chained_assign_cil_aux la s1)) (cil_to_clight_stmt (norm_chained_assign_cil_aux after s2))) tr le2' m' out /\ te_agree_on P le1' le2').
    { intros Hns la; set (Pmid := fun id => cil_stmt_live_in id s2 = true \/ P id).
      assert (Hna1 : forall id, la id = false -> ~ Pmid id) by (intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf; destruct Hf as [Hr0 Ha0]; [congruence | exact (Hna id Ha0 Hp)]).
      assert (Hli_eq : forall id, cil_stmt_live_in id (CSSeq s1 s2) = cil_stmt_live_in id s1 || cil_stmt_live_in id s2) by (intro id; destruct s1; [..]; try reflexivity; contradiction).
      assert (Hag1_in : te_agree_on (fun id => cil_stmt_live_in id s1 = true \/ Pmid id) le1 le2)
        by (eapply te_agree_on_mono; [|exact Hag]; intros id [Ha|[Hb|Hp]]; [left; rewrite Hli_eq, Ha; reflexivity | left; rewrite Hli_eq, Hb, orb_true_r; reflexivity | right; exact Hp]).
      inv Hexec; [ match goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ _ _ _, H2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s2) _ _ _ _ |- _ =>
                     destruct (IHs1 la le1 le2 m _ _ _ _ Pmid H1 Hna1 Hag1_in) as [le2m [Hs1 Hag1]]; destruct (IHs2 after _ le2m _ _ le1' m' out P H2 Hna Hag1) as [le2' [Hs2 Hag2]]; exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2] end
                 | match goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ _ _ _ |- _ =>
                     destruct (IHs1 la le1 le2 m tr le1' m' out Pmid H1 Hna1 Hag1_in) as [le2' [Hs1 Hag1]]; exists le2'; split; [eapply ClightBigstep.exec_Sseq_2; eassumption | eapply te_agree_on_mono; [|exact Hag1]; intros id Hp; right; exact Hp] end ]. }
    destruct s1 as [| |t rhs| | | | | | | | | | | | | |]; try (exact (Hseq_ok I)).
    inv Hexec; [|match goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
    match goal with Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hrest : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s2) _ _ _ _ |- _ =>
      rename Hset into Hset_; rename Hrest into Hrest_ end. inv Hset_; match goal with Hrv : Clight.eval_expr _ _ _ _ (cil_to_clight_expr rhs) _ |- _ => rename Hrv into Hrv_ end.
    assert (Hrhs2 : Clight.eval_expr ge e le2 _ (cil_to_clight_expr rhs) v) by (eapply (proj1 (cil_eval_expr_te_agree ge e _ le1 le2)); [exact Hrv_ | reflexivity | intros id Hid; apply Hag; left; simpl; destruct (Pos.eqb (pos_of_z t) id); [exact Hid | rewrite Hid; reflexivity]]).
    destruct (IHs2 after (Maps.PTree.set (pos_of_z t) v le1) (Maps.PTree.set (pos_of_z t) v le2) _ _ le1' m' out P Hrest_ Hna) as [le2m [Hs2 Hag2]];
      [ intros id [Hrd|Hp]; destruct (Pos.eq_dec id (pos_of_z t)) as [->|Hne]; try (rewrite !Maps.PTree.gss; reflexivity); rewrite !Maps.PTree.gso by exact Hne; apply Hag;
        [left; simpl; destruct (Pos.eqb (pos_of_z t) id) eqn:Eq; [apply Pos.eqb_eq in Eq; exfalso; exact (Hne (eq_sym Eq)) | rewrite Hrd, orb_true_r; reflexivity] | right; exact Hp] | ].
    destruct (negb (after (pos_of_z t)) && match rhs with CETemp t1 _ => negb (Pos.eqb (pos_of_z t) (pos_of_z t1)) | _ => is_scalar_const_cil rhs end) eqn:Hcan;
      [destruct (propagate_temp_prefix_cil t (cil_typeof rhs) rhs (norm_chained_assign_cil_aux after s2)) as [col|] eqn:Hpr | ];
      try (exists le2m; split; [eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hrhs2 | exact Hs2] | exact Hag2]).
    apply andb_true_iff in Hcan; destruct Hcan as [Hna_t Hrep]; apply negb_true_iff in Hna_t.
    assert (Hrep' : match rhs with CETemp t1 _ => Pos.eqb (pos_of_z t) (pos_of_z t1) = false | _ => is_scalar_const_cil rhs = true end) by (destruct rhs; try apply negb_true_iff in Hrep; exact Hrep).
    rewrite E0_left; destruct (propagate_temp_prefix_cil_sound fe ge e t (cil_typeof rhs) rhs (norm_chained_assign_cil_aux after s2) col le2 _ v _ le2m m' out Hpr Hrep' eq_refl Hrhs2 Hs2) as [le2' [Hcol Hag_col]].
    exists le2'; split; [exact Hcol | eapply te_agree_on_trans; [exact Hag2 | eapply te_agree_on_mono; [|exact Hag_col]; intros id Hp Heq; subst; exact (Hna _ Hna_t Hp)]].
  - simpl in *; inv Hexec; match goal with Hc : Clight.eval_expr _ _ _ _ _ _, Hb : Cop.bool_val _ _ _ = Some _, Hs : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
        rename Hc into Hc_; rename Hb into Hb_; rename Hs into Hs_ end; destruct b;
      [ destruct (IHs1 after le1 le2 m tr le1' m' out P Hs_ Hna (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_l _ _ (orb_r _ _ Hr)) | or_intror Hp => or_intror Hp end) Hag)) as [le2' [H1 Hag1]];
        exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [exact Hc_ | reflexivity | intros id Hid; apply Hag; left; rewrite Hid; reflexivity] | exact Hb_ | exact H1] | exact Hag1]
      | destruct (IHs2 after le1 le2 m tr le1' m' out P Hs_ Hna (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_r _ _ Hr) | or_intror Hp => or_intror Hp end) Hag)) as [le2' [H2 Hag2]];
        exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [exact Hc_ | reflexivity | intros id Hid; apply Hag; left; rewrite Hid; reflexivity] | exact Hb_ | exact H2] | exact Hag2] ].
  - simpl in *; set (la := fun id : ident => cil_stmt_live_in id s1 || cil_stmt_live_in id s2 || after id). set (Ploop := fun id : ident => cil_stmt_live_in id s1 = true \/ cil_stmt_live_in id s2 = true \/ P id).
    assert (Hna_la : forall id, la id = false -> ~ Ploop id) by (intros id Hf [H1|[H2|Hp]]; unfold la in Hf; apply orb_false_iff in Hf; destruct Hf as [H12 Ha]; apply orb_false_iff in H12; destruct H12 as [Hs1 Hs2]; [congruence | congruence | exact (Hna id Ha Hp)]).
    assert (Hag0 : te_agree_on Ploop le1 le2) by (eapply te_agree_on_mono; [|exact Hag]; intros id [H1|[H2|Hp]]; [left; rewrite H1; reflexivity | left; rewrite H2, orb_true_r; reflexivity | right; exact Hp]).
    destruct (exec_Sloop_te_sim fe ge e Ploop (cil_to_clight_stmt s1) _ (cil_to_clight_stmt s2) _
      (fun leA leB m0 t0 leA' m0' out0 Hs HagL => IHs1 la leA leB m0 t0 leA' m0' out0 Ploop Hs Hna_la (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl Hr | or_intror Hp => Hp end) HagL))
      (fun leA leB m0 t0 leA' m0' out0 Hs HagL => IHs2 la leA leB m0 t0 leA' m0' out0 Ploop Hs Hna_la (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_intror (or_introl Hr) | or_intror Hp => Hp end) HagL))
      le1 le2 m tr le1' m' out Hexec Hag0) as [le2' [Hlp Hag2]]. exists le2'; split; [exact Hlp | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; right; exact Hp].
  - simpl in *; set (la := fun id : ident => cil_cases_live_in id cases || after id); set (Psw := fun id : ident => cil_cases_live_in id cases = true \/ P id).
    assert (Hna_la : forall id, la id = false -> ~ Psw id) by (intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf; destruct Hf as [Hc Ha]; [congruence | exact (Hna id Ha Hp)]).
    inv Hexec; match goal with Hc : Clight.eval_expr _ _ _ _ _ _, Hsa : Cop.sem_switch_arg _ _ = Some _, Hsw : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      rename Hc into Hc_; rename Hsa into Hsa_; rename Hsw into Hsw_ end.
    assert (Hc2 : Clight.eval_expr ge e le2 m (cil_to_clight_expr c) v) by (eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [exact Hc_ | reflexivity | intros id Hid; apply Hag; left; rewrite Hid; reflexivity]).
    assert (HagP : te_agree_on Psw le1 le2). { eapply te_agree_on_mono; [|exact Hag]; intros id [Hr|Hp]; [left | right; exact Hp].
      assert (Hcs_eq : (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_live_in id b || go tl end) cases = cil_cases_live_in id cases) by (clear; induction cases as [|[k b] tl IH]; [reflexivity | simpl; rewrite IH; reflexivity]).
      rewrite Hcs_eq, Hr, orb_true_r; reflexivity. } match type of Hsw_ with ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ?out0 =>
      assert (Hsim : exists le2', ClightBigstep.exec_stmt fe ge e le2 m (Clight.seq_of_labeled_statement (Clight.select_switch n ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_chained_assign_cil_aux la b) :: go tl end) cases)))) tr le2' m' out0 /\ te_agree_on Psw le1' le2') end.
    { eapply seq_of_ls_te_sim; [apply select_switch_rel | exact Hsw_ | exact HagP]. match goal with Hca : cil_cases_all _ cases |- _ =>
        assert (Hsub0 : forall id, cil_cases_live_in id cases = true -> Psw id) by (intros id Hid; left; exact Hid);
        clearbody la Psw; clear - Hca Hsub0 Hna_la; induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split;
          [ intros leA leB m0 tr0 leA' m0' out0 Hs HagA; apply (Hb la leA leB m0 tr0 leA' m0' out0 Psw Hs Hna_la); eapply te_agree_on_mono; [|exact HagA]; intros id [Hr|Hp]; [apply Hsub0; rewrite Hr; reflexivity | exact Hp]
          | apply IHc; [exact Htl | intros id Hid; apply Hsub0; rewrite Hid, orb_true_r; reflexivity] ]] end. }
    destruct Hsim as [le2' [Hsw2 Hag2]]; exists le2'; split; [eapply ClightBigstep.exec_Sswitch; [exact Hc2 | exact Hsa_ | exact Hsw2] | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp].
  - inv Hexec. Qed.
Theorem norm_chained_assign_cil_sound : forall fe ge e s le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le2', ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_chained_assign_cil s)) tr le2' m' out.
Proof. intros fe ge e s le m tr le' m' out Hexec;
    destruct (norm_chained_assign_cil_aux_sound fe ge e s (fun _ => false) le le m tr le' m' out (fun _ => False) Hexec (fun _ _ H => H) (te_agree_on_refl _ _)) as [le2' [H _]]; exists le2'; exact H. Qed.
(* Pass E: CIL store-to-load constant forwarding *)
Lemma load_result_of_norm_const : forall ge e le m c ty vc chunk, is_norm_scalar_const_cil c ty = true -> Clight.eval_expr ge e le m (cil_to_clight_expr c) vc ->
  Ctypes.access_mode (to_ctype ty) = Ctypes.By_value chunk -> Val.load_result chunk vc = vc.
Proof. intros ge e le m c ty vc chunk Hnc Hev Hacc; destruct c as [z ty0|z ty0|b ty0|b ty0| | | | | | | | | | | | |]; cbn [is_norm_scalar_const_cil] in Hnc; try discriminate;
    destruct ty0 as [|sz sg vol|sg vol|fsz vol| | | | |]; try destruct fsz; try destruct vol; try discriminate;
    try (apply btype_eqb_eq in Hnc; subst ty; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; simpl in Hacc; inv Hacc; reflexivity).
  apply andb_true_iff in Hnc; destruct Hnc as [Ht Hin]; apply btype_eqb_eq in Ht; subst ty; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; destruct sz; simpl in *;
    [ destruct sg; inv Hacc; simpl; apply andb_true_iff in Hin; destruct Hin as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2; f_equal; [apply (int_sign_ext_repr_id 8 z) | apply (int_zero_ext_repr_id 8 z)]; lia
    | destruct sg; inv Hacc; simpl; apply andb_true_iff in Hin; destruct Hin as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2; f_equal; [apply (int_sign_ext_repr_id 16 z) | apply (int_zero_ext_repr_id 16 z)]; lia
    | inv Hacc; reflexivity | destruct sg; inv Hacc; simpl; try discriminate; destruct (Z.eqb z 0) eqn:Ez; [apply Z.eqb_eq in Ez; subst; reflexivity | simpl in Hin; apply Z.eqb_eq in Hin; subst; reflexivity] ]. Qed.
Lemma is_norm_scalar_const_cil_typeof : forall c ty, is_norm_scalar_const_cil c ty = true -> cil_typeof c = ty.
Proof. intros c ty Hnc; destruct c as [z ty0|z ty0|b ty0|b ty0| | | | | | | | | | | | |]; cbn [is_norm_scalar_const_cil] in Hnc; try discriminate;
    destruct ty0 as [|sz sg vol|sg vol|fsz vol| | | | |]; try destruct fsz; try destruct vol; try discriminate; simpl;
    [apply andb_true_iff in Hnc; apply btype_eqb_eq; exact (proj1 Hnc) | apply btype_eqb_eq; exact Hnc | apply btype_eqb_eq; exact Hnc | apply btype_eqb_eq; exact Hnc]. Qed.
Lemma pure_lval_store_load_const : forall ge e le m m1 lv c rhs b ofs vc v', is_norm_scalar_const_cil c (cil_lval_typeof lv) = true -> pure_lval_matches_expr lv rhs = true ->
  Clight.eval_lvalue ge e le m (cil_to_clight_expr (cil_lval_to_expr lv)) b ofs Full -> Clight.eval_expr ge e le m (cil_to_clight_expr c) vc ->
  Clight.assign_loc (Clight.genv_cenv ge) (to_ctype (cil_lval_typeof lv)) m b ofs Full vc m1 -> Clight.eval_expr ge e le m1 (cil_to_clight_expr rhs) v' ->
  v' = vc /\ Clight.typeof (cil_to_clight_expr rhs) = Clight.typeof (cil_to_clight_expr c).
Proof. intros ge e le m m1 lv c rhs b ofs vc v' Hnc Hpm Hlv Hce Hass Hrhs. pose proof (is_norm_scalar_const_cil_typeof c _ Hnc) as Hty_c.
  assert (Hchunk : forall t, is_nonvol_scalar_btype t = true -> exists ch, Ctypes.access_mode (to_ctype t) = Ctypes.By_value ch)
    by (intros t Hnv; destruct t as [|sz sg vol|sg vol|fsz vol|el vol| | | |]; simpl in Hnv; try discriminate; try destruct sz; try destruct sg; try destruct fsz; try destruct vol; try discriminate; eexists; reflexivity).
  destruct lv as [x t1|a ty| |]; [destruct rhs as [| | | |y t2| | | | | | | | | | | |]; cbn [pure_lval_matches_expr] in Hpm; try discriminate | | cbn [pure_lval_matches_expr] in Hpm; discriminate | cbn [pure_lval_matches_expr] in Hpm; discriminate].
  - apply andb_true_iff in Hpm; destruct Hpm as [H1 Ht12]; apply andb_true_iff in H1; destruct H1 as [Hnv Hxx]; apply Z.eqb_eq in Hxx; apply btype_eqb_eq in Ht12; subst.
    destruct (Hchunk _ Hnv) as [ch Hacc]; simpl in Hass; inv Hass; try congruence;
      match goal with Hst : Mem.storev ?ch' _ _ _ = Some _, Hacc' : Ctypes.access_mode _ = Ctypes.By_value ?ch' |- _ => rewrite Hacc in Hacc'; inv Hacc'; unfold Mem.storev in Hst; destruct (Coqlib.zle _ _); [|discriminate]; rename Hst into Hst_ end.
    inv Hrhs. match goal with Hd2 : Clight.deref_loc _ m1 ?loc ?ofs0 _ _, Hl2 : Clight.eval_lvalue _ _ _ m1 _ ?loc ?ofs0 _ |- _ =>
      rename Hd2 into Hd2_; rename Hl2 into Hl2_; rename loc into loc_; rename ofs0 into ofs0_ end.
    assert (Hloc : loc_ = b /\ ofs0_ = ofs) by (inv Hlv; inv Hl2_; try congruence; split; congruence); destruct Hloc as [-> ->]. simpl in Hd2_; inv Hd2_; try congruence; try (inv Hl2_; discriminate).
    match goal with Hld : Mem.loadv ?ch' _ _ = Some _, Hacc2 : Ctypes.access_mode _ = Ctypes.By_value ?ch' |- _ => rename Hld into Hld_; rename Hacc2 into Hacc2_ end.
    rewrite Hacc in Hacc2_; inv Hacc2_; unfold Mem.loadv in Hld_; try (destruct (Coqlib.zle _ _); [|discriminate]); erewrite Mem.load_store_same in Hld_; [inv Hld_ | exact Hst_].
    split; [eapply load_result_of_norm_const; eassumption | rewrite !cil_to_clight_expr_typeof, Hty_c; reflexivity].
  - destruct a as [| | | | | | | | |op1 a1 a2 t1| | | | | | |]; try discriminate. destruct op1; try discriminate. destruct a1 as [| | | |x1 tx1| | | | | | | | | | | |]; try discriminate.
    destruct tx1 as [| | | | |el1 len1 v1| | |]; try discriminate; destruct v1; try discriminate. destruct a2 as [k1 tk1| | | | | | | | | | | | | | | |]; try discriminate.
    destruct tk1 as [|sz1 sg1 vk1| | | | | | |]; try discriminate; destruct sz1, vk1; try discriminate. destruct t1 as [| | | |ep1 vp1| | | |]; try discriminate; destruct vp1; try discriminate.
    destruct rhs as [| | | | | |r_a r_ty| | | | | | | | | |]; try discriminate. destruct r_a as [| | | | | | | | |op2 r1 r2 t2| | | | | | |]; try discriminate. destruct op2; try discriminate.
    destruct r1 as [| | | |x2 tx2| | | | | | | | | | | |]; try discriminate. destruct tx2 as [| | | | |el2 len2 v2| | |]; try discriminate; destruct v2; try discriminate.
    destruct r2 as [k2 tk2| | | | | | | | | | | | | | | |]; try discriminate. destruct tk2 as [|sz2 sg2 vk2| | | | | | |]; try discriminate; destruct sz2, vk2; try discriminate.
    destruct t2 as [| | | |ep2 vp2| | | |]; try discriminate; destruct vp2; try discriminate. repeat (apply andb_true_iff in Hpm; destruct Hpm as [Hpm ?]);
      repeat match goal with H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H; subst | H : bsignedness_eqb _ _ = true |- _ => apply bsignedness_eqb_eq in H; subst | H : btype_eqb _ _ = true |- _ => apply btype_eqb_eq in H; subst end.
    destruct (Hchunk _ Hpm) as [ch Hacc]; simpl in Hass; inv Hass; try congruence;
      match goal with Hst : Mem.storev ?ch' _ _ _ = Some _, Hacc' : Ctypes.access_mode _ = Ctypes.By_value ?ch' |- _ => rewrite Hacc in Hacc'; inv Hacc'; unfold Mem.storev in Hst; destruct (Coqlib.zle _ _); [|discriminate]; rename Hst into Hst_ end.
    inv Hrhs. match goal with Hd2 : Clight.deref_loc _ m1 ?loc ?ofs0 _ _, Hl2 : Clight.eval_lvalue _ _ _ m1 _ ?loc ?ofs0 _ |- _ =>
      rename Hd2 into Hd2_; rename Hl2 into Hl2_; rename loc into loc_; rename ofs0 into ofs0_ end. assert (Hloc : loc_ = b /\ ofs0_ = ofs). { inv Hlv; inv Hl2_.
      match goal with Ha : Clight.eval_expr _ _ _ m (Clight.Ebinop _ _ _ _) (Vptr b ofs), Hb : Clight.eval_expr _ _ _ m1 (Clight.Ebinop _ _ _ _) (Vptr loc_ ofs0_) |- _ => rename Ha into Ha_; rename Hb into Hb_ end.
      inv Ha_; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]. inv Hb_; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      match goal with H1a : Clight.eval_expr _ _ _ m (Clight.Evar _ _) _, H2a : Clight.eval_expr _ _ _ m (Clight.Econst_int _ _) _, H1b : Clight.eval_expr _ _ _ m1 (Clight.Evar _ _) _, H2b : Clight.eval_expr _ _ _ m1 (Clight.Econst_int _ _) _ |- _ =>
        rename H1a into H1a_; rename H2a into H2a_; rename H1b into H1b_; rename H2b into H2b_ end. inv H2a_; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      inv H2b_; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]. inv H1a_; inv H1b_.
      match goal with Hla : Clight.eval_lvalue _ _ _ m (Clight.Evar _ _) _ _ _, Hda : Clight.deref_loc _ m _ _ _ _, Hlb : Clight.eval_lvalue _ _ _ m1 (Clight.Evar _ _) _ _ _, Hdb : Clight.deref_loc _ m1 _ _ _ _ |- _ =>
        inv Hda; try discriminate; try (inv Hla; discriminate); inv Hdb; try discriminate; try (inv Hlb; discriminate); inv Hla; inv Hlb; try congruence end.
      all: unfold Cop.sem_binary_operation, Cop.sem_add in *; simpl in *; split; congruence. } destruct Hloc as [-> ->]; simpl in Hd2_; inv Hd2_; try congruence; try (inv Hl2_; discriminate).
    match goal with Hld : Mem.loadv ?ch' _ _ = Some _, Hacc2 : Ctypes.access_mode _ = Ctypes.By_value ?ch' |- _ => rename Hld into Hld_; rename Hacc2 into Hacc2_ end.
    rewrite Hacc in Hacc2_; inv Hacc2_; unfold Mem.loadv in Hld_; try (destruct (Coqlib.zle _ _); [|discriminate]); erewrite Mem.load_store_same in Hld_; [inv Hld_ | exact Hst_].
    split; [eapply load_result_of_norm_const; eassumption | rewrite !cil_to_clight_expr_typeof, Hty_c; reflexivity]. Qed.
Lemma rewrite_head_load_const_sound : forall fe ge e lv c b le m m1 tr le' m' out, ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSAssign lv c)) E0 le m1 ClightBigstep.Out_normal ->
  ClightBigstep.exec_stmt fe ge e le m1 (cil_to_clight_stmt b) tr le' m' out -> ClightBigstep.exec_stmt fe ge e le m1 (cil_to_clight_stmt (rewrite_head_load_const lv c b)) tr le' m' out.
Proof. intros fe ge e lv c b le m m1 tr le' m' out Hass1 Hb; unfold rewrite_head_load_const. destruct (is_norm_scalar_const_cil c (cil_lval_typeof lv)) eqn:Hnc; [|exact Hb]. assert (Hstep : forall lv2 rhs m2,
    ClightBigstep.exec_stmt fe ge e le m1 (cil_to_clight_stmt (CSAssign lv2 rhs)) E0 le m2 ClightBigstep.Out_normal -> pure_lval_matches_expr lv rhs = true ->
    ClightBigstep.exec_stmt fe ge e le m1 (cil_to_clight_stmt (CSAssign lv2 c)) E0 le m2 ClightBigstep.Out_normal). { intros lv2 rhs m2 Hass2 Hpm; inv Hass1; inv Hass2. match goal with
    | Hlv1 : Clight.eval_lvalue _ _ _ m _ ?b1 ?ofs1 ?bf1, Hrv1 : Clight.eval_expr _ _ _ m (cil_to_clight_expr c) ?vc, Hc1 : Cop.sem_cast ?vc _ _ m = Some ?v1, Has1 : Clight.assign_loc _ _ m ?b1 ?ofs1 ?bf1 ?v1 m1,
      Hlv2 : Clight.eval_lvalue _ _ _ m1 _ ?b2 ?ofs2 ?bf2, Hrv2 : Clight.eval_expr _ _ _ m1 (cil_to_clight_expr rhs) ?vr,
      Hc2 : Cop.sem_cast ?vr _ _ m1 = Some ?v2, Has2 : Clight.assign_loc _ _ m1 ?b2 ?ofs2 ?bf2 ?v2 m2 |- _ => rename Hlv1 into Hlv1_; rename Hrv1 into Hrv1_; rename Hc1 into Hc1_; rename Has1 into Has1_;
      rename Hlv2 into Hlv2_; rename Hrv2 into Hrv2_; rename Hc2 into Hc2_; rename Has2 into Has2_;
      rename b1 into b1_; rename ofs1 into ofs1_; rename bf1 into bf1_; rename vc into vc_; rename v1 into v1_; rename vr into vr_ end. assert (Hvc_eq : v1_ = vc_).
    { pose proof (is_norm_scalar_const_cil_typeof c _ Hnc) as Hty_c. assert (Hlv_ty : cil_typeof (cil_lval_to_expr lv) = cil_lval_typeof lv) by (destruct lv; reflexivity).
      rewrite !cil_to_clight_expr_typeof, Hty_c, Hlv_ty in Hc1_. destruct c as [z ty0|z ty0|bf ty0|bf ty0| | | | | | | | | | | | |]; cbn [is_norm_scalar_const_cil] in Hnc; try discriminate;
        destruct ty0 as [|sz sg vol|sg vol|fsz vol| | | | |]; try destruct fsz; try destruct vol; try discriminate;
        try (apply andb_true_iff in Hnc; destruct Hnc as [Ht Hin]; apply btype_eqb_eq in Ht; rewrite <- Ht in Hc1_, Hin); try (apply btype_eqb_eq in Hnc; rewrite <- Hnc in Hc1_);
        (inv Hrv1_; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]); try (rewrite (sem_cast_int_int_ok z sz sg sz sg m Hin Hin) in Hc1_; inv Hc1_; reflexivity);
        try (destruct sg; simpl in Hc1_; inv Hc1_; reflexivity); try (simpl in Hc1_; inv Hc1_; reflexivity). } subst v1_.
    assert (Hbf : bf1_ = Full) by (destruct lv; cbn [pure_lval_matches_expr] in Hpm; try discriminate; inv Hlv1_; reflexivity); subst bf1_.
    assert (Hlv_ty : cil_typeof (cil_lval_to_expr lv) = cil_lval_typeof lv) by (destruct lv; reflexivity). rewrite cil_to_clight_expr_typeof, Hlv_ty in Has1_.
    destruct (pure_lval_store_load_const ge e le m m1 lv c rhs b1_ ofs1_ vc_ vr_ Hnc Hpm Hlv1_ Hrv1_ Has1_ Hrv2_) as [-> Hty_eq].
    eapply ClightBigstep.exec_Sassign; [exact Hlv2_ | | rewrite <- Hty_eq; exact Hc2_ | exact Has2_].
    destruct c as [z ty0|z ty0|bf ty0|bf ty0| | | | | | | | | | | | |]; cbn [is_norm_scalar_const_cil] in Hnc; try discriminate;
      (inv Hrv1_; [constructor | match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]). } destruct b as [|lv2 r2| | | | |b1 b2| | | | | | | | | |]; try exact Hb;
    [ destruct (pure_lval_matches_expr lv r2) eqn:Hpm; [inv Hb; apply (Hstep lv2 r2); [eapply ClightBigstep.exec_Sassign; eassumption | exact Hpm] | exact Hb]
    | destruct b1 as [|lv2 r2| | | | | | | | | | | | | | |]; try exact Hb; destruct (pure_lval_matches_expr lv r2) eqn:Hpm; [|exact Hb];
      inv Hb; [|match goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
      match goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _, H2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt b2) _ _ _ _ |- _ =>
        inv H1; eapply ClightBigstep.exec_Sseq_1; [apply (Hstep lv2 r2); [eapply ClightBigstep.exec_Sassign; eassumption | exact Hpm] | exact H2] end ]. Qed.
Theorem norm_store_load_const_cil_sound : forall fe ge e s le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_store_load_const_cil s)) tr le' m' out.
Proof. intros fe ge e s; induction s using cil_stmt_ind_full; simpl; intros le m tr le' m' out Hexec; try exact Hexec.
  - destruct s1 as [|lv c| | | | | | | | | | | | | | |];
      try (inv Hexec; [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption | eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]]).
    inv Hexec; [|match goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
    match goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _, H2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s2) _ _ _ _ |- _ =>
      inv H1; eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sassign; eassumption | eapply rewrite_head_load_const_sound; [eapply ClightBigstep.exec_Sassign; eassumption | apply IHs2; exact H2]] end.
  - inv Hexec; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hexec].
  - inv Hexec; eapply ClightBigstep.exec_Sswitch; [eassumption | eassumption | ]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ ?cs |- _ => clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hexec. Qed.
(* Pass F: Dead pure non-volatile CIL temp elimination *)
Lemma norm_dead_temp_cil_sound : forall fe ge e s after le1 le2 m tr le1' m' out (P : ident -> Prop), ClightBigstep.exec_stmt fe ge e le1 m (cil_to_clight_stmt s) tr le1' m' out ->
  (forall id, after id = false -> ~ P id) -> te_agree_on (fun id => cil_stmt_reads_id id s = true \/ P id) le1 le2 ->
  exists le2', ClightBigstep.exec_stmt fe ge e le2 m (cil_to_clight_stmt (norm_dead_temp_cil after s)) tr le2' m' out /\ te_agree_on P le1' le2'.
Proof. intros fe ge e s; induction s using cil_stmt_ind_full; intros after le1 le2 m tr le1' m' out P Hexec Hna Hag; cbn [norm_dead_temp_cil] in *;
    try (match type of Hexec with ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt ?cs0) _ _ _ _ => destruct (cil_exec_stmt_te_agree fe ge e cs0 le1 le2 m tr le1' m' out Hexec (fun id => cil_stmt_reads_id id cs0 = true \/ P id) (fun id Hid => or_introl Hid) Hag) as [le2' [H2 Hag2]]; exists le2'; split; [exact H2 | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp] end); simpl in *.
  - destruct (negb (after (pos_of_z t)) && is_pure_nonvol_cil_expr r) eqn:Hdrop;
      [|destruct (cil_exec_stmt_te_agree fe ge e (CSSetTemp t r) le1 le2 m tr le1' m' out Hexec (fun id => cil_stmt_reads_id id (CSSetTemp t r) = true \/ P id) (fun id Hid => or_introl Hid) Hag) as [le2' [H2 Hag2]]; exists le2'; split; [exact H2 | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp]].
    apply andb_true_iff in Hdrop; destruct Hdrop as [Hna_t _]; apply negb_true_iff in Hna_t; inv Hexec.
    exists le2; split; [constructor | intros id Hp; rewrite Maps.PTree.gso; [apply Hag; right; exact Hp | intro Heq; subst; exact (Hna _ Hna_t Hp)]].
  - set (la := fun id : ident => cil_stmt_reads_id id s2 || after id); set (Pmid := fun id : ident => cil_stmt_reads_id id s2 = true \/ P id).
    assert (Hna_la : forall id, la id = false -> ~ Pmid id) by (intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf; destruct Hf as [Hs2 Ha]; [congruence | exact (Hna id Ha Hp)]).
    assert (Hag1_in : te_agree_on (fun id => cil_stmt_reads_id id s1 = true \/ Pmid id) le1 le2) by (eapply te_agree_on_mono; [|exact Hag]; intros id [Ha|[Hb|Hp]]; [left; rewrite Ha; reflexivity | left; rewrite Hb, orb_true_r; reflexivity | right; exact Hp]).
    inv Hexec.
    + match goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ _ _ _, H2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s2) _ _ _ _ |- _ =>
        destruct (IHs1 la le1 le2 m _ _ _ _ Pmid H1 Hna_la Hag1_in) as [le2m [Hs1 Hag1]]; destruct (IHs2 after _ le2m _ _ le1' m' out P H2 Hna Hag1) as [le2' [Hs2 Hag2]];
        exists le2'; split; [destruct (norm_dead_temp_cil la s1); simpl in *; [inv Hs1; rewrite E0_left; exact Hs2 | ..]; eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2] end.
    + match goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ _ _ _ |- _ => destruct (IHs1 la le1 le2 m tr le1' m' out Pmid H1 Hna_la Hag1_in) as [le2' [Hs1 Hag1]];
        exists le2'; split; [destruct (norm_dead_temp_cil la s1); simpl in *; [inv Hs1; contradiction | ..]; eapply ClightBigstep.exec_Sseq_2; eassumption | eapply te_agree_on_mono; [|exact Hag1]; intros id Hp; right; exact Hp] end.
  - inv Hexec; match goal with Hc : Clight.eval_expr _ _ _ _ _ _, Hb : Cop.bool_val _ _ _ = Some _, Hs : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      rename Hc into Hc_; rename Hb into Hb_; rename Hs into Hs_ end; destruct b;
      [ destruct (IHs1 after le1 le2 m tr le1' m' out P Hs_ Hna (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_l _ _ (orb_r _ _ Hr)) | or_intror Hp => or_intror Hp end) Hag)) as [le2' [H1 Hag1]];
        exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); [eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [exact Hc_ | reflexivity | intros id Hid; apply Hag; left; rewrite Hid; reflexivity] | exact Hb_ | exact H1] | exact Hag1]
      | destruct (IHs2 after le1 le2 m tr le1' m' out P Hs_ Hna (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_r _ _ Hr) | or_intror Hp => or_intror Hp end) Hag)) as [le2' [H2 Hag2]];
        exists le2'; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); [eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [exact Hc_ | reflexivity | intros id Hid; apply Hag; left; rewrite Hid; reflexivity] | exact Hb_ | exact H2] | exact Hag2] ].
  - set (la := fun id : ident => cil_stmt_reads_id id s1 || cil_stmt_reads_id id s2 || after id). set (Ploop := fun id : ident => cil_stmt_reads_id id s1 = true \/ cil_stmt_reads_id id s2 = true \/ P id).
    assert (Hna_la : forall id, la id = false -> ~ Ploop id) by (intros id Hf [H1|[H2|Hp]]; unfold la in Hf; apply orb_false_iff in Hf; destruct Hf as [H12 Ha]; apply orb_false_iff in H12; destruct H12 as [Hs1 Hs2]; [congruence | congruence | exact (Hna id Ha Hp)]).
    assert (Hag0 : te_agree_on Ploop le1 le2) by (eapply te_agree_on_mono; [|exact Hag]; intros id [H1|[H2|Hp]]; [left; rewrite H1; reflexivity | left; rewrite H2, orb_true_r; reflexivity | right; exact Hp]).
    destruct (exec_Sloop_te_sim fe ge e Ploop (cil_to_clight_stmt s1) _ (cil_to_clight_stmt s2) _
      (fun leA leB m0 t0 leA' m0' out0 Hs HagL => IHs1 la leA leB m0 t0 leA' m0' out0 Ploop Hs Hna_la (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl Hr | or_intror Hp => Hp end) HagL))
      (fun leA leB m0 t0 leA' m0' out0 Hs HagL => IHs2 la leA leB m0 t0 leA' m0' out0 Ploop Hs Hna_la (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_intror (or_introl Hr) | or_intror Hp => Hp end) HagL))
      le1 le2 m tr le1' m' out Hexec Hag0) as [le2' [Hlp Hag2]]. exists le2'; split; [exact Hlp | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; right; exact Hp].
  - set (la := fun id : ident => cil_cases_reads_id id cases || after id); set (Psw := fun id : ident => cil_cases_reads_id id cases = true \/ P id).
    assert (Hna_la : forall id, la id = false -> ~ Psw id) by (intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf; destruct Hf as [Hc Ha]; [congruence | exact (Hna id Ha Hp)]).
    inv Hexec; match goal with Hc : Clight.eval_expr _ _ _ _ _ _, Hsa : Cop.sem_switch_arg _ _ = Some _, Hsw : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      rename Hc into Hc_; rename Hsa into Hsa_; rename Hsw into Hsw_ end.
    assert (Hc2 : Clight.eval_expr ge e le2 m (cil_to_clight_expr c) v) by (eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [exact Hc_ | reflexivity | intros id Hid; apply Hag; left; rewrite Hid; reflexivity]).
    assert (HagP : te_agree_on Psw le1 le2). { eapply te_agree_on_mono; [|exact Hag]; intros id [Hr|Hp]; [left | right; exact Hp].
      assert (Hcs_eq : (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_reads_id id b || go tl end) cases = cil_cases_reads_id id cases) by (clear; induction cases as [|[k b] tl IH]; [reflexivity | simpl; rewrite IH; reflexivity]).
      rewrite Hcs_eq, Hr, orb_true_r; reflexivity. } match type of Hsw_ with ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ?out0 =>
      assert (Hsim : exists le2', ClightBigstep.exec_stmt fe ge e le2 m (Clight.seq_of_labeled_statement (Clight.select_switch n ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_dead_temp_cil la b) :: go tl end) cases)))) tr le2' m' out0 /\ te_agree_on Psw le1' le2') end.
    { eapply seq_of_ls_te_sim; [apply select_switch_rel | exact Hsw_ | exact HagP]. match goal with Hca : cil_cases_all _ cases |- _ =>
        assert (Hsub0 : forall id, cil_cases_reads_id id cases = true -> Psw id) by (intros id Hid; left; exact Hid);
        clearbody la Psw; clear - Hca Hsub0 Hna_la; induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split;
          [ intros leA leB m0 tr0 leA' m0' out0 Hs HagA; apply (Hb la leA leB m0 tr0 leA' m0' out0 Psw Hs Hna_la); eapply te_agree_on_mono; [|exact HagA]; intros id [Hr|Hp]; [apply Hsub0; rewrite Hr; reflexivity | exact Hp]
          | apply IHc; [exact Htl | intros id Hid; apply Hsub0; rewrite Hid, orb_true_r; reflexivity] ]] end. }
    destruct Hsim as [le2' [Hsw2 Hag2]]; exists le2'; split; [eapply ClightBigstep.exec_Sswitch; [exact Hc2 | exact Hsa_ | exact Hsw2] | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp].
  - inv Hexec. Qed.
Theorem norm_dead_unused_temp_cil_sound : forall fe ge e s le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le2', ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_dead_unused_temp_cil s)) tr le2' m' out.
Proof. intros fe ge e s le m tr le' m' out Hexec;
    destruct (norm_dead_temp_cil_sound fe ge e s (fun _ => false) le le m tr le' m' out (fun _ => False) Hexec (fun _ _ H => H) (te_agree_on_refl _ _)) as [le2' [H _]]; exists le2'; exact H. Qed.

(* ========================================================================= *)
(* 7. Top-level function soundness & bridge_17 regression theorem            *)
(* ========================================================================= *)
Theorem norm_cil_function_stmt_sound : forall fe ge e cf le m t le' m' out vres, ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (cf_body cf)) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (cf_return cf)) vres m' -> exists le'' out'', ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (cf_body (norm_cil_function_stmt cf))) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (cf_return cf)) vres m'.
Proof. intros fe ge e cf le m t le' m' out vres Hexec Hres. destruct (norm_cil_function_expr_sound fe ge e cf le m t le' m' out vres Hexec Hres) as [le1 [out1 [H1 Hres1]]]. simpl in H1.
  destruct (proj1 (norm_stmt_expr_w26_cil_sound fe ge e (cf_return cf) _) le m t le1 m' out1 H1 (outcome_result_value_cast_ok _ _ _ _ Hres1)) as [out2 [H2 Heq2]].
  assert (Hres2 : ClightBigstep.outcome_result_value out2 (to_ctype (cf_return cf)) vres m') by (apply (proj1 (outcome_ret_equiv_result_value _ _ _ _ _ Heq2)); exact Hres1).
  destruct (proj1 (norm_dead_after_exit_cil_sound fe ge e (cf_return cf) _) le m t le1 m' out2 H2 (outcome_result_value_cast_ok _ _ _ _ Hres2)) as [out3 [H3 Heq3]].
  assert (Hres3 : ClightBigstep.outcome_result_value out3 (to_ctype (cf_return cf)) vres m') by (apply (proj1 (outcome_ret_equiv_result_value _ _ _ _ _ Heq3)); exact Hres2).
  destruct (norm_chained_assign_cil_sound fe ge e _ le m t le1 m' out3 H3) as [le4 H4]. pose proof (norm_store_load_const_cil_sound fe ge e _ le m t le4 m' out3 H4) as H5.
  destruct (norm_dead_unused_temp_cil_sound fe ge e _ le m t le4 m' out3 H5) as [le6 H6]. pose proof (proj1 (norm_reassoc_cil_sound fe ge e _ le m t le6 m' out3) H6) as H7.
  exists le6, out3; split; [exact H7 | exact Hres3]. Qed.
Theorem norm_clight_function_stmt_sound : forall fe ge e kf le m t le' m' out vres, ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (kf_body (norm_clight_function_stmt kf))) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (kf_return kf)) vres m' -> exists le'' out'', ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (kf_body kf)) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (kf_return kf)) vres m'.
Proof. intros fe ge e kf le m t le' m' out vres Hexec Hres; simpl in Hexec. pose proof (proj2 (norm_reassoc_clight_sound fe ge e _ le m t le' m' out) Hexec) as H1.
  destruct (norm_chained_assign_clight_sound fe ge e _ le m t le' m' out H1) as [le2 H2]. pose proof (norm_forced_id_cast_clight_sound fe ge e (kf_return kf) _ le m t le2 m' out H2 (outcome_result_value_cast_ok _ _ _ _ Hres)) as H3.
  destruct (proj2 (norm_dead_after_exit_clight_sound fe ge e (kf_return kf) _) le m t le2 m' out H3 (outcome_result_value_cast_ok _ _ _ _ Hres)) as [out4 [H4 Heq4]].
  assert (Hres4 : ClightBigstep.outcome_result_value out4 (to_ctype (kf_return kf)) vres m') by (apply (proj1 (outcome_ret_equiv_result_value _ _ _ _ _ Heq4)); exact Hres).
  destruct (proj2 (norm_stmt_expr_w26_clight_sound fe ge e (kf_return kf) _) le m t le2 m' out4 H4 (outcome_result_value_cast_ok _ _ _ _ Hres4)) as [out5 [H5 Heq5]].
  assert (Hres5 : ClightBigstep.outcome_result_value out5 (to_ctype (kf_return kf)) vres m') by (apply (proj1 (outcome_ret_equiv_result_value _ _ _ _ _ Heq5)); exact Hres4).
  exact (norm_clight_function_expr_sound fe ge e kf le m t le2 m' out5 vres H5 Hres5). Qed.
Theorem bridge_17_const_cast_preserved_w26 : let u8 := BTint BI8 BUnsigned false in let i32s := BTint BI32 BSigned false in let e := KECast (KEConstInt 300 i32s) u8 in let s := KSAssign (KEVar 1 u8) e in
  norm_clight_expr_full e = e /\ norm_clight_stmt_w26 i32s s = s.
Proof. split; reflexivity. Qed.
