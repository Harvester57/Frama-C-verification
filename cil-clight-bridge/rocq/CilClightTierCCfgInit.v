(** * CilClightTierCCfgInit: Extractable Tier C CFG, temp-inlining,
      array-decay, infinite-loop dead-code, FreeRTOS configASSERT, and
      unreferenced-static helper normalizers/checkers for the CIL <->
      CompCert 3.18 Clight translation validator.

    Purely constructive, zero custom axioms, zero Obj.magic / assert false /
    mutable refs. Includes fail-closed negative-witness theorems and CompCert
    3.18 soundness proofs for array-decay & dead-after-infinite-loop passes;
    remaining soundness & composed theorems are in ValidatorTierCCfgInitSound.v. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit
  CilClightNormalize CilClightStmtNorm CilClightTierBPolish2.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.
Ltac inv_eval H :=
  inv H; try match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end.

(* ========================================================================= *)
(* 1. Array-to-pointer decay compatibility & CIL __retres array decay pass   *)
(* ========================================================================= *)

Definition btype_compat_arr_decay (t_temp t_val : btype) : bool :=
  btype_eqb t_temp t_val ||
  match t_temp, t_val with
  | BTpointer et1 false, BTarray et2 _ false => btype_eqb et1 et2 && is_nonfn_nonvol et1
  | _, _ => false
  end.

Fixpoint norm_tierc_cil_arr_retres (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq (CSSetTemp r1 e) (CSReturn (Some (CETemp r2 ty))) =>
      if Z.gtb r1 0 && Z.eqb r1 r2 && btype_compat_arr_decay ty (cil_typeof e) && negb (btype_volatile ty)
      then CSReturn (Some e) else s
  | CSSeq (CSSetTemp r1 e) (CSSeq (CSReturn (Some (CETemp r2 ty))) rest) =>
      if Z.gtb r1 0 && Z.eqb r1 r2 && btype_compat_arr_decay ty (cil_typeof e) && negb (btype_volatile ty)
      then CSSeq (CSReturn (Some e)) (norm_tierc_cil_arr_retres rest)
      else CSSeq (CSSetTemp r1 e) (CSSeq (CSReturn (Some (CETemp r2 ty))) (norm_tierc_cil_arr_retres rest))
  | CSSeq a b => CSSeq (norm_tierc_cil_arr_retres a) (norm_tierc_cil_arr_retres b)
  | CSIf c t f => CSIf c (norm_tierc_cil_arr_retres t) (norm_tierc_cil_arr_retres f)
  | CSLoop b i => CSLoop (norm_tierc_cil_arr_retres b) (norm_tierc_cil_arr_retres i)
  | CSSwitch c cs => CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_cil_arr_retres b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc_cil_arr_retres b)
  | other => other
  end.

(* ========================================================================= *)
(* 2. Single-use Clight KSSet forward-inlining across KSSeq                  *)
(* ========================================================================= *)

Definition is_nonptr_scalar_nv (t : btype) : bool :=
  match t with BTint _ _ false | BTfloat _ false => true | _ => false end.

Fixpoint is_pure_inline_sub_clight (e : clight_expr) : bool :=
  match e with
  | KEConstInt _ ty | KEConstLong _ ty | KEConstFloat32 _ ty | KEConstFloat64 _ ty
  | KETemp _ ty | KESizeof _ ty | KEAlignof _ ty => negb (btype_volatile ty)
  | KEAddrof (KEVar id vty) ty => Z.gtb id 0 && negb (btype_volatile ty) && negb (btype_volatile vty)
  | KEUnop op a ty =>
      negb (btype_volatile ty) && is_pure_inline_sub_clight a &&
      match op with BNotbool => is_nonptr_scalar_nv (clight_typeof a) | _ => true end
  | KEBinop op a b ty =>
      negb (btype_volatile ty) && is_pure_inline_sub_clight a && is_pure_inline_sub_clight b &&
      match op with
      | BAdd | BSub | BMul | BAnd | BOr | BXor => true
      | BEq | BNe | BLt | BGt | BLe | BGe => is_nonptr_scalar_nv (clight_typeof a) && is_nonptr_scalar_nv (clight_typeof b)
      | BDiv | BMod | BShl | BShr => false
      end
  | KECast a ty =>
      negb (btype_volatile ty) && is_pure_inline_sub_clight a &&
      match ty with BTint BIBool _ _ => is_nonptr_scalar_nv (clight_typeof a) | _ => true end
  | KEVar _ _ | KEDeref _ _ | KEField _ _ _ | KEAddrof _ _ => false
  end.

Fixpoint clight_expr_temps (e : clight_expr) : list ident :=
  match e with
  | KETemp t _ => [pos_of_z t]
  | KEDeref a _ | KEAddrof a _ | KEUnop _ a _ | KECast a _ | KEField a _ _ => clight_expr_temps a
  | KEBinop _ a b _ => clight_expr_temps a ++ clight_expr_temps b
  | _ => nil
  end.

Fixpoint clight_stmt_writes_id (id : ident) (s : clight_stmt) : bool :=
  match s with
  | KSSet t _ | KSCall (Some t) _ _ | KSVolatileLoad t _ _ => Pos.eqb (pos_of_z t) id
  | KSSeq a b | KSLoop a b | KSIf _ a b => clight_stmt_writes_id id a || clight_stmt_writes_id id b
  | KSSwitch _ cs => (fix go l := match l with nil => false | (_, b) :: tl => clight_stmt_writes_id id b || go tl end) cs
  | KSLabel _ b => clight_stmt_writes_id id b
  | _ => false
  end.

Definition clight_stmt_writes_any_temp_of (sub : clight_expr) (s : clight_stmt) : bool :=
  existsb (fun id => clight_stmt_writes_id id s) (clight_expr_temps sub).

Fixpoint count_ktemp_expr (kid : Z) (e : clight_expr) : nat :=
  match e with
  | KETemp t _ => if Pos.eqb (pos_of_z t) (pos_of_z kid) then 1%nat else 0%nat
  | KEDeref a _ | KEAddrof a _ | KEUnop _ a _ | KECast a _ | KEField a _ _ => count_ktemp_expr kid a
  | KEBinop _ a b _ => (count_ktemp_expr kid a + count_ktemp_expr kid b)%nat
  | _ => 0%nat
  end.

Fixpoint count_ktemp_expr_list (kid : Z) (es : list clight_expr) : nat :=
  match es with nil => 0%nat | e :: tl => (count_ktemp_expr kid e + count_ktemp_expr_list kid tl)%nat end.

Fixpoint ktemp_all_typed (kid : Z) (ty : btype) (e : clight_expr) : bool :=
  match e with
  | KETemp t t_ty => if Pos.eqb (pos_of_z t) (pos_of_z kid) then btype_eqb t_ty ty else true
  | KEDeref a _ | KEAddrof a _ | KEUnop _ a _ | KECast a _ | KEField a _ _ => ktemp_all_typed kid ty a
  | KEBinop _ a b _ => ktemp_all_typed kid ty a && ktemp_all_typed kid ty b
  | _ => true
  end.

Fixpoint ktemp_all_typed_list (kid : Z) (ty : btype) (es : list clight_expr) : bool :=
  match es with nil => true | e :: tl => ktemp_all_typed kid ty e && ktemp_all_typed_list kid ty tl end.

Definition is_ktemp_root (kid : Z) (e : clight_expr) : bool :=
  match e with KETemp t _ => Pos.eqb (pos_of_z t) (pos_of_z kid) | _ => false end.

Fixpoint subst_ktemp_expr (kid : Z) (sub : clight_expr) (e : clight_expr) : clight_expr :=
  match e with
  | KETemp t t_ty => if Pos.eqb (pos_of_z t) (pos_of_z kid) && btype_eqb t_ty (clight_typeof sub) then sub else e
  | KEDeref a ty => KEDeref (subst_ktemp_expr kid sub a) ty
  | KEAddrof a ty => KEAddrof (subst_ktemp_expr kid sub a) ty
  | KEUnop op a ty => KEUnop op (subst_ktemp_expr kid sub a) ty
  | KEBinop op a b ty => KEBinop op (subst_ktemp_expr kid sub a) (subst_ktemp_expr kid sub b) ty
  | KECast a ty => KECast (subst_ktemp_expr kid sub a) ty
  | KEField a fid ty => KEField (subst_ktemp_expr kid sub a) fid ty
  | other => other
  end.

Definition subst_ktemp_stmt (kid : Z) (sub : clight_expr) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv rhs => KSAssign (subst_ktemp_expr kid sub lv) (subst_ktemp_expr kid sub rhs)
  | KSSet t rhs => KSSet t (subst_ktemp_expr kid sub rhs)
  | KSCall ret fn args => KSCall ret (subst_ktemp_expr kid sub fn) (map (subst_ktemp_expr kid sub) args)
  | KSVolatileLoad r addr ty => KSVolatileLoad r (subst_ktemp_expr kid sub addr) ty
  | KSVolatileStore addr rhs ty => KSVolatileStore (subst_ktemp_expr kid sub addr) (subst_ktemp_expr kid sub rhs) ty
  | KSReturn (Some e) => KSReturn (Some (subst_ktemp_expr kid sub e))
  | KSIf c t f => KSIf (subst_ktemp_expr kid sub c) t f
  | KSSwitch c cs => KSSwitch (subst_ktemp_expr kid sub c) cs
  | other => other
  end.

Definition can_inline_ktemp_into_stmt (kid : Z) (sub : clight_expr) (s1 : clight_stmt) : bool :=
  let tid := pos_of_z kid in
  let sty := clight_typeof sub in
  Z.gtb kid 0 && is_pure_inline_sub_clight sub && negb (sc_expr_reads_id tid sub) &&
  negb (clight_stmt_writes_id tid s1) && negb (clight_stmt_writes_any_temp_of sub s1) &&
  match s1 with
  | KSAssign lv rhs => Nat.eqb (count_ktemp_expr kid lv + count_ktemp_expr kid rhs) 1 && ktemp_all_typed kid sty lv && ktemp_all_typed kid sty rhs && negb (is_ktemp_root kid lv)
  | KSSet _ rhs => Nat.eqb (count_ktemp_expr kid rhs) 1 && ktemp_all_typed kid sty rhs
  | KSCall _ fn args => Nat.eqb (count_ktemp_expr kid fn + count_ktemp_expr_list kid args) 1 && ktemp_all_typed kid sty fn && ktemp_all_typed_list kid sty args
  | KSVolatileLoad _ addr _ => Nat.eqb (count_ktemp_expr kid addr) 1 && ktemp_all_typed kid sty addr
  | KSVolatileStore addr rhs _ => Nat.eqb (count_ktemp_expr kid addr + count_ktemp_expr kid rhs) 1 && ktemp_all_typed kid sty addr && ktemp_all_typed kid sty rhs
  | KSReturn (Some e) => Nat.eqb (count_ktemp_expr kid e) 1 && ktemp_all_typed kid sty e
  | KSIf c t f => Nat.eqb (count_ktemp_expr kid c) 1 && ktemp_all_typed kid sty c && negb (sc_stmt_reads_id tid t) && negb (sc_stmt_reads_id tid f)
  | KSSwitch c cs => Nat.eqb (count_ktemp_expr kid c) 1 && ktemp_all_typed kid sty c && negb (sc_cases_reads_id tid cs)
  | _ => false
  end.

Fixpoint inline_ktemp_assign_prefix (kid : Z) (sub : clight_expr) (s : clight_stmt) : option clight_stmt :=
  match s with
  | KSAssign lv rhs =>
      if can_inline_ktemp_into_stmt kid sub (KSAssign lv rhs) then Some (subst_ktemp_stmt kid sub (KSAssign lv rhs)) else None
  | KSIf c t f =>
      if can_inline_ktemp_into_stmt kid sub (KSIf c t f) then Some (subst_ktemp_stmt kid sub (KSIf c t f)) else None
  | KSSeq (KSAssign lv rhs) rest =>
      if can_inline_ktemp_into_stmt kid sub (KSAssign lv rhs) then
        let s1' := subst_ktemp_stmt kid sub (KSAssign lv rhs) in
        match inline_ktemp_assign_prefix kid sub rest with
        | Some rest' => Some (KSSeq s1' rest')
        | None => if negb (sc_stmt_reads_id (pos_of_z kid) rest) then Some (KSSeq s1' rest) else None
        end
      else None
  | KSSeq (KSIf c t f) rest =>
      if can_inline_ktemp_into_stmt kid sub (KSIf c t f) && negb (sc_stmt_reads_id (pos_of_z kid) rest) then
        Some (KSSeq (subst_ktemp_stmt kid sub (KSIf c t f)) rest)
      else None
  | _ => None
  end.

Fixpoint norm_tierc_clight_set_inline_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSSet kid sub) rest =>
      let rest' := norm_tierc_clight_set_inline_aux after rest in
      if negb (after (pos_of_z kid)) then
        match inline_ktemp_assign_prefix kid sub rest' with
        | Some collapsed => collapsed
        | None =>
            match rest' with
            | KSSeq s1 tl =>
                if can_inline_ktemp_into_stmt kid sub s1 && negb (sc_stmt_reads_id (pos_of_z kid) tl)
                then KSSeq (subst_ktemp_stmt kid sub s1) tl else KSSeq (KSSet kid sub) rest'
            | _ =>
                if can_inline_ktemp_into_stmt kid sub rest' then subst_ktemp_stmt kid sub rest' else KSSeq (KSSet kid sub) rest'
            end
        end
      else KSSeq (KSSet kid sub) rest'
  | KSSeq a b =>
      let b' := norm_tierc_clight_set_inline_aux after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      KSSeq (norm_tierc_clight_set_inline_aux la a) b'
  | KSIf c t f => KSIf c (norm_tierc_clight_set_inline_aux after t) (norm_tierc_clight_set_inline_aux after f)
  | KSLoop b i =>
      let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
      KSLoop (norm_tierc_clight_set_inline_aux la b) (norm_tierc_clight_set_inline_aux la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_clight_set_inline_aux la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc_clight_set_inline_aux after b)
  | other => other
  end.

Fixpoint norm_tierc_clight_set_inline_fuel (fuel : nat) (s : clight_stmt) : clight_stmt :=
  match fuel with O => s | S n => norm_tierc_clight_set_inline_fuel n (norm_tierc_clight_set_inline_aux (fun _ => false) s) end.

Definition norm_tierc_clight_set_inline (s : clight_stmt) : clight_stmt :=
  norm_tierc_clight_set_inline_fuel 4 s.

(* ========================================================================= *)
(* 3. CIL CSLabel / CSSwitch __retres inlining                               *)
(* ========================================================================= *)

Fixpoint cil_stmt_has_label (s : cil_stmt) : bool :=
  match s with
  | CSLabel _ _ => true
  | CSSeq a b | CSIf _ a b | CSLoop a b => cil_stmt_has_label a || cil_stmt_has_label b
  | CSSwitch _ cs => (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_has_label b || go tl end) cs
  | _ => false
  end.

Fixpoint norm_tierc_cil_label_retres (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq (CSLabel l (CSSetTemp r1 e)) (CSReturn (Some (CETemp r2 ty))) =>
      if Z.gtb r1 0 && Z.eqb r1 r2 && btype_compat_arr_decay ty (cil_typeof e) && negb (btype_volatile ty)
      then CSLabel l (CSReturn (Some e)) else s
  | CSSeq (CSLabel l (CSSetTemp r1 e)) (CSSeq (CSReturn (Some (CETemp r2 ty))) rest) =>
      if Z.gtb r1 0 && Z.eqb r1 r2 && btype_compat_arr_decay ty (cil_typeof e) && negb (btype_volatile ty)
      then CSSeq (CSLabel l (CSReturn (Some e))) (norm_tierc_cil_label_retres rest)
      else CSSeq (CSLabel l (CSSetTemp r1 e)) (CSSeq (CSReturn (Some (CETemp r2 ty))) (norm_tierc_cil_label_retres rest))
  | CSSeq a b => CSSeq (norm_tierc_cil_label_retres a) (norm_tierc_cil_label_retres b)
  | CSIf c t f => CSIf c (norm_tierc_cil_label_retres t) (norm_tierc_cil_label_retres f)
  | CSLoop b i => CSLoop (norm_tierc_cil_label_retres b) (norm_tierc_cil_label_retres i)
  | CSSwitch c cs => CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_cil_label_retres b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc_cil_label_retres b)
  | other => other
  end.

Fixpoint cil_cases_has_default (cs : list (option Z * cil_stmt)) : bool :=
  match cs with nil => false | (None, _) :: _ => true | (Some _, _) :: tl => cil_cases_has_default tl end.

Fixpoint rewrite_switch_arm_retres (r : Z) (ty : btype) (b : cil_stmt) : option cil_stmt :=
  match b with
  | CSSeq (CSSetTemp r1 e) CSBreak =>
      if Z.eqb r1 r && btype_compat_arr_decay ty (cil_typeof e) && negb (btype_volatile ty) then Some (CSReturn (Some e)) else None
  | CSSeq a b2 =>
      if negb (cil_stmt_has_break a) then match rewrite_switch_arm_retres r ty b2 with Some b2' => Some (CSSeq a b2') | None => None end else None
  | CSIf c t f =>
      match rewrite_switch_arm_retres r ty t, rewrite_switch_arm_retres r ty f with Some t', Some f' => Some (CSIf c t' f') | _, _ => None end
  | CSReturn oe => Some (CSReturn oe)
  | _ => None
  end.

Fixpoint rewrite_switch_cases_retres (r : Z) (ty : btype) (cs : list (option Z * cil_stmt)) : option (list (option Z * cil_stmt)) :=
  match cs with
  | nil => Some nil
  | (k, b) :: tl =>
      match rewrite_switch_arm_retres r ty b, rewrite_switch_cases_retres r ty tl with Some b', Some tl' => Some ((k, b') :: tl') | _, _ => None end
  end.

Fixpoint norm_tierc_cil_switch_retres (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq (CSSwitch cond cs) (CSReturn (Some (CETemp r ty))) =>
      let cs' := (fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_cil_switch_retres b) :: go tl end) cs in
      if Z.gtb r 0 && negb (btype_volatile ty) && cil_cases_has_default cs' then
        match rewrite_switch_cases_retres r ty cs' with Some cs'' => CSSwitch cond cs'' | None => CSSeq (CSSwitch cond cs') (CSReturn (Some (CETemp r ty))) end
      else CSSeq (CSSwitch cond cs') (CSReturn (Some (CETemp r ty)))
  | CSSeq (CSSwitch cond cs) (CSSeq (CSReturn (Some (CETemp r ty))) rest) =>
      let cs' := (fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_cil_switch_retres b) :: go tl end) cs in
      let rest' := norm_tierc_cil_switch_retres rest in
      if Z.gtb r 0 && negb (btype_volatile ty) && cil_cases_has_default cs' && negb (cil_stmt_has_label rest') then
        match rewrite_switch_cases_retres r ty cs' with Some cs'' => CSSwitch cond cs'' | None => CSSeq (CSSwitch cond cs') (CSSeq (CSReturn (Some (CETemp r ty))) rest') end
      else CSSeq (CSSwitch cond cs') (CSSeq (CSReturn (Some (CETemp r ty))) rest')
  | CSSeq a b => CSSeq (norm_tierc_cil_switch_retres a) (norm_tierc_cil_switch_retres b)
  | CSIf c t f => CSIf c (norm_tierc_cil_switch_retres t) (norm_tierc_cil_switch_retres f)
  | CSLoop b i => CSLoop (norm_tierc_cil_switch_retres b) (norm_tierc_cil_switch_retres i)
  | CSSwitch c cs => CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_cil_switch_retres b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc_cil_switch_retres b)
  | other => other
  end.

(* ========================================================================= *)
(* 4. Dead-after-infinite-loop elimination (CIL and Clight)                  *)
(* ========================================================================= *)

Fixpoint clight_stmt_has_label (s : clight_stmt) : bool :=
  match s with
  | KSLabel _ _ => true
  | KSSeq a b | KSIf _ a b | KSLoop a b => clight_stmt_has_label a || clight_stmt_has_label b
  | KSSwitch _ cs => (fix go l := match l with nil => false | (_, b) :: tl => clight_stmt_has_label b || go tl end) cs
  | _ => false
  end.

Fixpoint clight_stmt_has_break (s : clight_stmt) : bool :=
  match s with
  | KSBreak => true
  | KSSeq a b | KSIf _ a b => clight_stmt_has_break a || clight_stmt_has_break b
  | KSLabel _ b => clight_stmt_has_break b
  | _ => false
  end.

Fixpoint norm_tierc_dead_after_inf_loop_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq a b =>
      let a' := norm_tierc_dead_after_inf_loop_cil a in
      let b' := norm_tierc_dead_after_inf_loop_cil b in
      match a' with
      | CSLoop body CSSkip => if negb (cil_stmt_has_break body) && negb (cil_stmt_has_label b') then CSLoop body CSSkip else CSSeq a' b'
      | _ => CSSeq a' b'
      end
  | CSIf c t f => CSIf c (norm_tierc_dead_after_inf_loop_cil t) (norm_tierc_dead_after_inf_loop_cil f)
  | CSLoop b i => CSLoop (norm_tierc_dead_after_inf_loop_cil b) (norm_tierc_dead_after_inf_loop_cil i)
  | CSSwitch c cs => CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_dead_after_inf_loop_cil b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc_dead_after_inf_loop_cil b)
  | other => other
  end.

Fixpoint norm_tierc_dead_after_inf_loop_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq a b =>
      let a' := norm_tierc_dead_after_inf_loop_clight a in
      let b' := norm_tierc_dead_after_inf_loop_clight b in
      match a' with
      | KSLoop body KSSkip => if negb (clight_stmt_has_break body) && negb (clight_stmt_has_label b') then KSLoop body KSSkip else KSSeq a' b'
      | _ => KSSeq a' b'
      end
  | KSIf c t f => KSIf c (norm_tierc_dead_after_inf_loop_clight t) (norm_tierc_dead_after_inf_loop_clight f)
  | KSLoop b i => KSLoop (norm_tierc_dead_after_inf_loop_clight b) (norm_tierc_dead_after_inf_loop_clight i)
  | KSSwitch c cs => KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_dead_after_inf_loop_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc_dead_after_inf_loop_clight b)
  | other => other
  end.

(* ========================================================================= *)
(* 5. FreeRTOS configASSERT dead total short-circuit KSIf & deref guard      *)
(* ========================================================================= *)

Definition is_total_int_binop (op : bbinop) : bool :=
  match op with BAdd | BSub | BMul | BAnd | BOr | BXor | BEq | BNe | BLt | BGt | BLe | BGe => true | _ => false end.

Definition is_int_cmp_binop (op : bbinop) : bool :=
  match op with BEq | BNe | BLt | BGt | BLe | BGe => true | _ => false end.

Definition binop_int_result_ok (op : bbinop) (ta tb ty : btype) : bool :=
  if is_int_cmp_binop op then is_i32s_btype ty
  else match ta, tb with
       | BTint _ _ false, BTint _ _ false => match ty with BTint BI32 _ false => true | _ => false end
       | _, _ => match ty with BTlong _ false => true | _ => false end
       end.

Definition unop_int_result_ok (op : bunop) (ta ty : btype) : bool :=
  match op with
  | BNotbool => is_i32s_btype ty
  | BNotint | BNeg =>
      match ta with
      | BTint _ _ false => match ty with BTint BI32 _ false => true | _ => false end
      | BTlong _ false => match ty with BTlong _ false => true | _ => false end
      | _ => false
      end
  | BAbsfloat => false
  end.

Fixpoint is_total_scalar_clight_expr (e : clight_expr) : bool :=
  match e with
  | KEConstInt _ (BTint _ _ false) | KEConstLong _ (BTlong _ false) => true
  | KETemp _ ty | KEVar _ ty => is_int_or_long_nv ty
  | KECast a ty => is_int_or_long_nv ty && is_int_or_long_nv (clight_typeof a) && is_total_scalar_clight_expr a
  | KEUnop op a ty => is_int_or_long_nv (clight_typeof a) && unop_int_result_ok op (clight_typeof a) ty && is_total_scalar_clight_expr a
  | KEBinop op a b ty =>
      is_total_int_binop op && is_int_or_long_nv (clight_typeof a) && is_int_or_long_nv (clight_typeof b) &&
      binop_int_result_ok op (clight_typeof a) (clight_typeof b) ty && is_total_scalar_clight_expr a && is_total_scalar_clight_expr b
  | _ => false
  end.

Fixpoint is_total_scalar_cil_expr (e : cil_expr) : bool :=
  match e with
  | CEConstInt _ (BTint _ _ false) | CEConstLong _ (BTlong _ false) => true
  | CETemp _ ty | CEVar _ ty => is_int_or_long_nv ty
  | CECast a ty => is_int_or_long_nv ty && is_int_or_long_nv (cil_typeof a) && is_total_scalar_cil_expr a
  | CEUnop op a ty => is_int_or_long_nv (cil_typeof a) && unop_int_result_ok op (cil_typeof a) ty && is_total_scalar_cil_expr a
  | CEBinop op a b ty =>
      is_total_int_binop op && is_int_or_long_nv (cil_typeof a) && is_int_or_long_nv (cil_typeof b) &&
      binop_int_result_ok op (cil_typeof a) (cil_typeof b) ty && is_total_scalar_cil_expr a && is_total_scalar_cil_expr b
  | _ => false
  end.

Definition is_dead_total_if_clight (after : ident -> bool) (s : clight_stmt) : bool :=
  match s with
  | KSIf c (KSSet t1 e1) (KSSet t2 e2) =>
      Z.gtb t1 0 && Z.eqb t1 t2 && negb (after (pos_of_z t1)) &&
      is_total_scalar_clight_expr c && is_total_scalar_clight_expr e1 && is_total_scalar_clight_expr e2
  | _ => false
  end.

Fixpoint norm_tierc_dead_total_if_clight_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSIf c (KSSet t1 e1) (KSSet t2 e2) => if is_dead_total_if_clight after s then KSSkip else s
  | KSSeq a b =>
      let b' := norm_tierc_dead_total_if_clight_aux after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      match norm_tierc_dead_total_if_clight_aux la a with KSSkip => b' | a' => KSSeq a' b' end
  | KSIf c t f => KSIf c (norm_tierc_dead_total_if_clight_aux after t) (norm_tierc_dead_total_if_clight_aux after f)
  | KSLoop b i =>
      let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
      KSLoop (norm_tierc_dead_total_if_clight_aux la b) (norm_tierc_dead_total_if_clight_aux la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_dead_total_if_clight_aux la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc_dead_total_if_clight_aux after b)
  | other => other
  end.

Definition norm_tierc_dead_total_if_clight (s : clight_stmt) : clight_stmt :=
  norm_tierc_dead_total_if_clight_aux (fun _ => false) s.

Definition rewrite_dead_sc_guard_if (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSIf a (KSSet t1 (KECast b tb)) (KSSet t2 (KEConstInt z0 tz0)) =>
      if Z.gtb t1 0 && Z.eqb t1 t2 && negb (after (pos_of_z t1)) && is_bool_btype tb && Z.eqb z0 0 && is_i32s_btype tz0
      then KSIf a (KSIf b KSSkip KSSkip) KSSkip else s
  | KSIf a (KSSet t1 (KEConstInt z1 tz1)) (KSSet t2 (KECast b tb)) =>
      if Z.gtb t1 0 && Z.eqb t1 t2 && negb (after (pos_of_z t1)) && Z.eqb z1 1 && is_i32s_btype tz1 && is_bool_btype tb
      then KSIf a KSSkip (KSIf b KSSkip KSSkip) else s
  | _ => s
  end.

Fixpoint norm_tierc_dead_sc_guard_clight_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSIf c (KSSet t1 e1) (KSSet t2 e2) => rewrite_dead_sc_guard_if after (KSIf c (KSSet t1 e1) (KSSet t2 e2))
  | KSSeq a b =>
      let b' := norm_tierc_dead_sc_guard_clight_aux after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      KSSeq (norm_tierc_dead_sc_guard_clight_aux la a) b'
  | KSIf c t f => KSIf c (norm_tierc_dead_sc_guard_clight_aux after t) (norm_tierc_dead_sc_guard_clight_aux after f)
  | KSLoop b i =>
      let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
      KSLoop (norm_tierc_dead_sc_guard_clight_aux la b) (norm_tierc_dead_sc_guard_clight_aux la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_dead_sc_guard_clight_aux la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc_dead_sc_guard_clight_aux after b)
  | other => other
  end.

Definition norm_tierc_dead_sc_guard_clight (s : clight_stmt) : clight_stmt :=
  norm_tierc_dead_sc_guard_clight_aux (fun _ => false) s.

Fixpoint cil_expr_has_deref (e : cil_expr) : bool :=
  match e with
  | CEDeref _ _ | CEField _ _ _ | CEBitfield _ _ _ => true
  | CEAddrof a _ | CEUnop _ a _ | CECast a _ => cil_expr_has_deref a
  | CEBinop _ a b _ => cil_expr_has_deref a || cil_expr_has_deref b
  | CECond c a b _ => cil_expr_has_deref c || cil_expr_has_deref a || cil_expr_has_deref b
  | _ => false
  end.

Definition mk_safe_if_notbool_cil (c : cil_expr) (t f : cil_stmt) : cil_stmt :=
  match t, f with
  | CSSkip, CSSkip =>
      if negb (cil_expr_has_deref c) then CSSkip
      else match c with CEUnop BNotbool c0 (BTint BI32 BSigned false) => CSIf c0 CSSkip CSSkip | _ => CSIf c CSSkip CSSkip end
  | _, _ =>
      match c with CEUnop BNotbool c0 (BTint BI32 BSigned false) => CSIf c0 f t | _ => CSIf c t f end
  end.

Fixpoint norm_tierc_safe_const_if_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq a b => CSSeq (norm_tierc_safe_const_if_cil a) (norm_tierc_safe_const_if_cil b)
  | CSIf c t f =>
      match const_if_cil_branch c with
      | Some true => norm_tierc_safe_const_if_cil t
      | Some false => norm_tierc_safe_const_if_cil f
      | None => mk_safe_if_notbool_cil c (norm_tierc_safe_const_if_cil t) (norm_tierc_safe_const_if_cil f)
      end
  | CSLoop b inc => CSLoop (norm_tierc_safe_const_if_cil b) (norm_tierc_safe_const_if_cil inc)
  | CSSwitch c cs => CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_safe_const_if_cil b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc_safe_const_if_cil b)
  | other => other
  end.

(* ========================================================================= *)
(* 6. Unreferenced static helper function allowance (CIL-only & Clight-only) *)
(* ========================================================================= *)

Fixpoint cil_expr_refs_sym (sym : Z) (e : cil_expr) : bool :=
  match e with
  | CEVar id _ => Pos.eqb (pos_of_z id) (pos_of_z sym)
  | CEDeref a _ | CEAddrof a _ | CEUnop _ a _ | CECast a _ | CEField a _ _ | CEBitfield a _ _ => cil_expr_refs_sym sym a
  | CEBinop _ a b _ => cil_expr_refs_sym sym a || cil_expr_refs_sym sym b
  | CECond c a b _ => cil_expr_refs_sym sym c || cil_expr_refs_sym sym a || cil_expr_refs_sym sym b
  | _ => false
  end.

Fixpoint cil_lval_refs_sym (sym : Z) (lv : cil_lval) : bool :=
  match lv with
  | CLVar id _ => Pos.eqb (pos_of_z id) (pos_of_z sym)
  | CLDeref a _ => cil_expr_refs_sym sym a
  | CLField b _ _ | CLBitfield b _ _ => cil_lval_refs_sym sym b
  end.

Fixpoint cil_expr_list_refs_sym (sym : Z) (es : list cil_expr) : bool :=
  match es with nil => false | e :: tl => cil_expr_refs_sym sym e || cil_expr_list_refs_sym sym tl end.

Fixpoint cil_stmt_refs_sym (sym : Z) (s : cil_stmt) : bool :=
  match s with
  | CSAssign lv r => cil_lval_refs_sym sym lv || cil_expr_refs_sym sym r
  | CSSetTemp _ r | CSVolatileLoad _ r _ | CSReturn (Some r) => cil_expr_refs_sym sym r
  | CSCall _ fn args => cil_expr_refs_sym sym fn || cil_expr_list_refs_sym sym args
  | CSVolatileStore a r _ => cil_expr_refs_sym sym a || cil_expr_refs_sym sym r
  | CSSeq a b | CSLoop a b => cil_stmt_refs_sym sym a || cil_stmt_refs_sym sym b
  | CSIf c t f => cil_expr_refs_sym sym c || cil_stmt_refs_sym sym t || cil_stmt_refs_sym sym f
  | CSSwitch c cs => cil_expr_refs_sym sym c || (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_refs_sym sym b || go tl end) cs
  | CSLabel _ b => cil_stmt_refs_sym sym b
  | _ => false
  end.

Fixpoint clight_expr_refs_sym (sym : Z) (e : clight_expr) : bool :=
  match e with
  | KEVar id _ => Pos.eqb (pos_of_z id) (pos_of_z sym)
  | KEDeref a _ | KEAddrof a _ | KEUnop _ a _ | KECast a _ | KEField a _ _ => clight_expr_refs_sym sym a
  | KEBinop _ a b _ => clight_expr_refs_sym sym a || clight_expr_refs_sym sym b
  | _ => false
  end.

Fixpoint clight_expr_list_refs_sym (sym : Z) (es : list clight_expr) : bool :=
  match es with nil => false | e :: tl => clight_expr_refs_sym sym e || clight_expr_list_refs_sym sym tl end.

Fixpoint clight_stmt_refs_sym (sym : Z) (s : clight_stmt) : bool :=
  match s with
  | KSAssign l r | KSVolatileStore l r _ => clight_expr_refs_sym sym l || clight_expr_refs_sym sym r
  | KSSet _ r | KSVolatileLoad _ r _ | KSReturn (Some r) => clight_expr_refs_sym sym r
  | KSCall _ fn args => clight_expr_refs_sym sym fn || clight_expr_list_refs_sym sym args
  | KSSeq a b | KSLoop a b => clight_stmt_refs_sym sym a || clight_stmt_refs_sym sym b
  | KSIf c t f => clight_expr_refs_sym sym c || clight_stmt_refs_sym sym t || clight_stmt_refs_sym sym f
  | KSSwitch c cs => clight_expr_refs_sym sym c || (fix go l := match l with nil => false | (_, b) :: tl => clight_stmt_refs_sym sym b || go tl end) cs
  | KSLabel _ b => clight_stmt_refs_sym sym b
  | _ => false
  end.

Definition init_datum_refs_sym (sym : Z) (d : init_datum) : bool :=
  match d with IDAddrof s _ => Pos.eqb (pos_of_z s) (pos_of_z sym) | _ => false end.

Fixpoint init_list_refs_sym (sym : Z) (l : list init_datum) : bool :=
  match l with nil => false | d :: tl => init_datum_refs_sym sym d || init_list_refs_sym sym tl end.

Definition globals_ref_sym (sym : Z) (gs : list global_var_desc) : bool :=
  existsb (fun g => init_list_refs_sym sym (gv_init g)) gs.

Definition validate_unreferenced_cil_only_static
  (f_id main_id : Z) (public_ids : list Z) (validated_fns : list cil_function) (globals : list global_var_desc) : bool :=
  Z.gtb f_id 0 && negb (Pos.eqb (pos_of_z f_id) (pos_of_z main_id)) &&
  negb (existsb (fun pid => Pos.eqb (pos_of_z pid) (pos_of_z f_id)) public_ids) &&
  forallb (fun cf => negb (cil_stmt_refs_sym f_id (cf_body cf))) validated_fns &&
  negb (globals_ref_sym f_id globals).

Definition validate_unreferenced_clight_only_static
  (f_id main_id : Z) (public_ids : list Z) (validated_fns : list clight_function) (globals : list global_var_desc) : bool :=
  Z.gtb f_id 0 && negb (Pos.eqb (pos_of_z f_id) (pos_of_z main_id)) &&
  negb (existsb (fun pid => Pos.eqb (pos_of_z pid) (pos_of_z f_id)) public_ids) &&
  forallb (fun kf => negb (clight_stmt_refs_sym f_id (kf_body kf))) validated_fns &&
  negb (globals_ref_sym f_id globals).

(* ========================================================================= *)
(* 7. Top-level composable Tier C CFG normalization entrypoints              *)
(* ========================================================================= *)

Definition norm_tierc_cfg_cil (s : cil_stmt) : cil_stmt :=
  norm_reassoc_cil (norm_tierc_dead_after_inf_loop_cil (norm_tierc_cil_switch_retres (norm_tierc_cil_label_retres (norm_tierc_cil_arr_retres (norm_reassoc_cil s))))).

Definition norm_tierc_cfg_clight_uncond (s : clight_stmt) : clight_stmt :=
  norm_reassoc_clight (norm_tierc_dead_sc_guard_clight (norm_tierc_dead_after_inf_loop_clight (norm_tierc_clight_set_inline (norm_reassoc_clight s)))).

Definition norm_tierc_cfg_clight (s : clight_stmt) : clight_stmt :=
  norm_reassoc_clight (norm_tierc_dead_sc_guard_clight (norm_tierc_dead_total_if_clight (norm_tierc_dead_after_inf_loop_clight (norm_tierc_clight_set_inline (norm_reassoc_clight s))))).

(* ========================================================================= *)
(* 8. Structural helper lemmas & fail-closed negative-witness theorems       *)
(* ========================================================================= *)

Lemma subst_ktemp_expr_typeof : forall kid sub e,
  clight_typeof (subst_ktemp_expr kid sub e) = clight_typeof e.
Proof.
  intros kid sub; induction e; simpl; try reflexivity.
  destruct (Pos.eqb (pos_of_z tid) (pos_of_z kid) && btype_eqb ty (clight_typeof sub)) eqn:E;
    [apply andb_true_iff in E as [_ Hty]; apply btype_eqb_eq in Hty; symmetry; exact Hty | reflexivity].
Qed.

Lemma count_ktemp_expr_zero_reads : forall kid e,
  count_ktemp_expr kid e = 0%nat <-> sc_expr_reads_id (pos_of_z kid) e = false.
Proof.
  intros kid; induction e; simpl; try (split; intro; reflexivity); try exact IHe.
  - destruct (Pos.eqb (pos_of_z tid) (pos_of_z kid)); split; intro H; try reflexivity; discriminate.
  - rewrite orb_false_iff, <- IHe1, <- IHe2; lia.
Qed.

Lemma count_ktemp_expr_zero_subst : forall kid sub e,
  count_ktemp_expr kid e = 0%nat -> subst_ktemp_expr kid sub e = e.
Proof.
  intros kid sub; induction e; simpl; intro H; try reflexivity;
    try (f_equal; apply IHe; exact H).
  - destruct (Pos.eqb (pos_of_z tid) (pos_of_z kid)); [discriminate | reflexivity].
  - f_equal; [apply IHe1 | apply IHe2]; lia.
Qed.

Lemma count_ktemp_expr_list_zero_reads : forall kid es,
  count_ktemp_expr_list kid es = 0%nat <-> sc_expr_list_reads_id (pos_of_z kid) es = false.
Proof.
  intros kid; induction es as [|e tl IH]; simpl; [split; intro; reflexivity|].
  rewrite orb_false_iff, <- count_ktemp_expr_zero_reads, <- IH; lia.
Qed.

Lemma count_ktemp_expr_list_zero_subst : forall kid sub es,
  count_ktemp_expr_list kid es = 0%nat -> map (subst_ktemp_expr kid sub) es = es.
Proof.
  intros kid sub; induction es as [|e tl IH]; simpl; intro H; [reflexivity|].
  f_equal; [apply count_ktemp_expr_zero_subst | apply IH]; lia.
Qed.

Lemma subst_ktemp_expr_reads_sub : forall kid sub e id0,
  sc_expr_reads_id id0 (subst_ktemp_expr kid sub e) = true ->
  sc_expr_reads_id id0 e = true \/ sc_expr_reads_id id0 sub = true.
Proof.
  intros kid sub; induction e; simpl; intros id0 H; try discriminate; try (apply IHe; exact H).
  - destruct (Pos.eqb (pos_of_z tid) (pos_of_z kid) && btype_eqb ty (clight_typeof sub));
      [right; exact H | left; exact H].
  - apply orb_true_iff in H as [H|H];
      [destruct (IHe1 _ H) as [H1|H1]; [left; rewrite H1; reflexivity | right; exact H1]
      |destruct (IHe2 _ H) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2]].
Qed.

Lemma subst_ktemp_expr_list_reads_sub : forall kid sub es id0,
  sc_expr_list_reads_id id0 (map (subst_ktemp_expr kid sub) es) = true ->
  sc_expr_list_reads_id id0 es = true \/ sc_expr_reads_id id0 sub = true.
Proof.
  intros kid sub; induction es as [|e tl IH]; simpl; intros id0 H; [discriminate|].
  apply orb_true_iff in H as [H|H];
    [destruct (subst_ktemp_expr_reads_sub kid sub e id0 H) as [H1|H1]; [left; rewrite H1; reflexivity | right; exact H1]
    |destruct (IH id0 H) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2]].
Qed.

Lemma subst_ktemp_stmt_reads_sub : forall kid sub s id,
  sc_stmt_reads_id id (subst_ktemp_stmt kid sub s) = true ->
  sc_stmt_reads_id id s = true \/ sc_expr_reads_id id sub = true.
Proof.
  intros kid sub s id H; destruct s; simpl in *; try (left; exact H); try discriminate.
  - apply orb_true_iff in H as [H|H];
      [destruct (subst_ktemp_expr_reads_sub _ _ _ _ H) as [H1|H1]; [left; rewrite H1; reflexivity | right; exact H1]
      |destruct (subst_ktemp_expr_reads_sub _ _ _ _ H) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2]].
  - exact (subst_ktemp_expr_reads_sub kid sub _ _ H).
  - apply orb_true_iff in H as [H|H];
      [destruct (subst_ktemp_expr_reads_sub _ _ _ _ H) as [H1|H1]; [left; rewrite H1; reflexivity | right; exact H1]
      |destruct (subst_ktemp_expr_list_reads_sub _ _ _ _ H) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2]].
  - exact (subst_ktemp_expr_reads_sub kid sub _ _ H).
  - apply orb_true_iff in H as [H|H];
      [destruct (subst_ktemp_expr_reads_sub _ _ _ _ H) as [H1|H1]; [left; rewrite H1; reflexivity | right; exact H1]
      |destruct (subst_ktemp_expr_reads_sub _ _ _ _ H) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2]].
  - apply orb_true_iff in H as [H|H]; [|left; rewrite H, orb_true_r; reflexivity].
    apply orb_true_iff in H as [H|H]; [|left; rewrite H, orb_true_r; reflexivity].
    destruct (subst_ktemp_expr_reads_sub _ _ _ _ H) as [H1|H1];
      [left; rewrite H1; reflexivity | right; exact H1].
  - apply orb_true_iff in H as [H|H]; [|left; rewrite H, orb_true_r; reflexivity].
    destruct (subst_ktemp_expr_reads_sub _ _ _ _ H) as [H1|H1];
      [left; rewrite H1; reflexivity | right; exact H1].
  - destruct e; [exact (subst_ktemp_expr_reads_sub kid sub _ _ H) | discriminate].
Qed.

Lemma inline_ktemp_assign_prefix_reads_sub : forall kid sub rest col id,
  inline_ktemp_assign_prefix kid sub rest = Some col ->
  sc_stmt_reads_id id col = true ->
  sc_stmt_reads_id id rest = true \/ sc_expr_reads_id id sub = true.
Proof.
  intros kid sub rest; induction rest as [|lv rhs| | | | |r1 _ r2 IHr2|c t _ f _| | | | | | | |];
    simpl; intros col id Hpr Hrd; try discriminate.
  - destruct (can_inline_ktemp_into_stmt kid sub (KSAssign lv rhs)); [|discriminate]; inversion Hpr; subst.
    exact (subst_ktemp_stmt_reads_sub kid sub (KSAssign lv rhs) id Hrd).
  - destruct r1 as [|lv rhs| | | | | |c t f| | | | | | | |]; try discriminate.
    + destruct (can_inline_ktemp_into_stmt kid sub (KSAssign lv rhs)); [|discriminate].
      destruct (inline_ktemp_assign_prefix kid sub r2) as [r2'|] eqn:Hsub.
      * inversion Hpr; subst; simpl in Hrd; apply orb_true_iff in Hrd as [H1|H2];
          [destruct (subst_ktemp_stmt_reads_sub kid sub (KSAssign lv rhs) id H1) as [Ha|Ha];
            [left; simpl in *; rewrite Ha; reflexivity | right; exact Ha]
          |destruct (IHr2 _ _ eq_refl H2) as [Hb|Hb];
            [left; simpl; rewrite Hb, orb_true_r; reflexivity | right; exact Hb]].
      * destruct (negb (sc_stmt_reads_id (pos_of_z kid) r2)); [|discriminate]; inversion Hpr; subst.
        simpl in Hrd; apply orb_true_iff in Hrd as [H1|H2];
          [destruct (subst_ktemp_stmt_reads_sub kid sub (KSAssign lv rhs) id H1) as [Ha|Ha];
            [left; simpl in *; rewrite Ha; reflexivity | right; exact Ha]
          |left; rewrite H2, orb_true_r; reflexivity].
    + destruct (can_inline_ktemp_into_stmt kid sub (KSIf c t f) && negb (sc_stmt_reads_id (pos_of_z kid) r2)); [|discriminate]; inversion Hpr; subst.
      simpl in Hrd; apply orb_true_iff in Hrd as [H1|H2];
        [destruct (subst_ktemp_stmt_reads_sub kid sub (KSIf c t f) id H1) as [Ha|Ha];
          [left; simpl in *; rewrite Ha; reflexivity | right; exact Ha]
        |left; rewrite H2, orb_true_r; reflexivity].
  - destruct (can_inline_ktemp_into_stmt kid sub (KSIf c t f)); [|discriminate]; inversion Hpr; subst.
    exact (subst_ktemp_stmt_reads_sub kid sub (KSIf c t f) id Hrd).
Qed.

Lemma norm_tierc_clight_set_inline_aux_reads_sub : forall s after id0,
  sc_stmt_reads_id id0 (norm_tierc_clight_set_inline_aux after s) = true ->
  sc_stmt_reads_id id0 s = true.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros after id0 Hrd;
    cbn [norm_tierc_clight_set_inline_aux] in Hrd; try exact Hrd.
  - assert (Hseq : forall a b a' b',
      (sc_stmt_reads_id id0 a' = true -> sc_stmt_reads_id id0 a = true) ->
      (sc_stmt_reads_id id0 b' = true -> sc_stmt_reads_id id0 b = true) ->
      sc_stmt_reads_id id0 (KSSeq a' b') = true ->
      sc_stmt_reads_id id0 (KSSeq a b) = true)
      by (intros a b a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [Ha|Hb];
          [rewrite (H1 Ha); reflexivity | rewrite (H2 Hb), orb_true_r; reflexivity]).
    destruct s1 as [| |kid sub| | | | | | | | | | | | |];
      try (eapply Hseq; [apply IHs1 | apply IHs2 | exact Hrd]).
    cbv zeta in Hrd; destruct (negb (after (pos_of_z kid)));
      [|exact (Hseq _ _ _ _ (fun H0 => H0) (IHs2 after id0) Hrd)].
    destruct (inline_ktemp_assign_prefix kid sub (norm_tierc_clight_set_inline_aux after s2)) as [col|] eqn:Hpr.
    + destruct (inline_ktemp_assign_prefix_reads_sub _ _ _ _ _ Hpr Hrd) as [Hr|Hs];
        simpl; [rewrite (IHs2 _ _ Hr), orb_true_r; reflexivity | rewrite Hs; reflexivity].
    + assert (Htail : forall t,
        sc_stmt_reads_id id0 (if can_inline_ktemp_into_stmt kid sub t then subst_ktemp_stmt kid sub t else KSSeq (KSSet kid sub) t) = true ->
        (sc_stmt_reads_id id0 t = true -> sc_stmt_reads_id id0 s2 = true) ->
        sc_stmt_reads_id id0 (KSSeq (KSSet kid sub) s2) = true).
      { intros t Ht Hsub; destruct (can_inline_ktemp_into_stmt kid sub t).
        - destruct (subst_ktemp_stmt_reads_sub kid sub t id0 Ht) as [Hr|Hs];
            simpl; [rewrite (Hsub Hr), orb_true_r; reflexivity | rewrite Hs; reflexivity].
        - exact (Hseq _ _ _ _ (fun H0 => H0) Hsub Ht). }
      destruct (norm_tierc_clight_set_inline_aux after s2) as [| | | | | |t1 t2| | | | | | | | |] eqn:Er;
        try (match type of Er with _ = ?t0 => apply (Htail t0 Hrd); intro Hr; rewrite <- Er in Hr; exact (IHs2 after id0 Hr) end).
      destruct (can_inline_ktemp_into_stmt kid sub t1 && negb (sc_stmt_reads_id (pos_of_z kid) t2)).
      * simpl in Hrd; apply orb_true_iff in Hrd as [H1|H2].
        -- destruct (subst_ktemp_stmt_reads_sub kid sub t1 id0 H1) as [Hr|Hs]; simpl;
             [assert (Hr' : sc_stmt_reads_id id0 (norm_tierc_clight_set_inline_aux after s2) = true) by (rewrite Er; simpl; rewrite Hr; reflexivity);
              rewrite (IHs2 _ _ Hr'), orb_true_r; reflexivity | rewrite Hs; reflexivity].
        -- simpl; assert (Hr' : sc_stmt_reads_id id0 (norm_tierc_clight_set_inline_aux after s2) = true) by (rewrite Er; simpl; rewrite H2, orb_true_r; reflexivity);
             rewrite (IHs2 _ _ Hr'), orb_true_r; reflexivity.
      * exact (Hseq _ _ _ _ (fun H0 => H0) (fun Hr => IHs2 after id0 (eq_rect_r (fun x => sc_stmt_reads_id id0 x = true) Hr Er)) Hrd).
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [H1|H2]; [|rewrite (IHs2 _ _ H2), orb_true_r; reflexivity].
    apply orb_true_iff in H1 as [Hc|Ht]; [rewrite Hc; reflexivity | rewrite (IHs1 _ _ Ht), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [H1|H2]; [rewrite (IHs1 _ _ H1); reflexivity | rewrite (IHs2 _ _ H2), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    apply orb_r; match goal with Hca : clight_cases_all _ cases |- _ =>
      set (la := fun id1 => sc_cases_reads_id id1 cases || after id1) in Hcs; clearbody la;
      clear - Hca Hcs; induction cases as [|[k b] tl IHc]; simpl in *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [Hb0|Htl0];
        [rewrite (Hb la id0 Hb0); reflexivity | rewrite (IHc Htl Htl0), orb_true_r; reflexivity] end.
  - simpl in Hrd |- *; apply (IHs _ _ Hrd).
Qed.

Lemma norm_tierc_dead_total_if_clight_aux_reads_sub : forall s after id0,
  sc_stmt_reads_id id0 (norm_tierc_dead_total_if_clight_aux after s) = true ->
  sc_stmt_reads_id id0 s = true.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros after id0 Hrd;
    cbn [norm_tierc_dead_total_if_clight_aux] in Hrd; try exact Hrd.
  - cbv zeta in Hrd; simpl;
    assert (Hseq : forall a', norm_tierc_dead_total_if_clight_aux (fun id => sc_stmt_reads_id id (norm_tierc_dead_total_if_clight_aux after s2) || after id) s1 = a' ->
      sc_stmt_reads_id id0 (KSSeq a' (norm_tierc_dead_total_if_clight_aux after s2)) = true ->
      sc_stmt_reads_id id0 s1 || sc_stmt_reads_id id0 s2 = true)
      by (intros a' Ea Hs; simpl in Hs; apply orb_true_iff in Hs as [H1|H2];
          [rewrite <- Ea in H1; rewrite (IHs1 _ _ H1); reflexivity | rewrite (IHs2 _ _ H2), orb_true_r; reflexivity]).
    destruct (norm_tierc_dead_total_if_clight_aux (fun id => sc_stmt_reads_id id (norm_tierc_dead_total_if_clight_aux after s2) || after id) s1) eqn:Ea;
      exact (Hseq _ eq_refl Hrd).
  - assert (Hif : forall a' b',
      (sc_stmt_reads_id id0 a' = true -> sc_stmt_reads_id id0 s1 = true) ->
      (sc_stmt_reads_id id0 b' = true -> sc_stmt_reads_id id0 s2 = true) ->
      sc_stmt_reads_id id0 (KSIf c a' b') = true ->
      sc_stmt_reads_id id0 (KSIf c s1 s2) = true)
      by (intros a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [H12|Hb]; [|rewrite (H2 Hb), orb_true_r; reflexivity];
          apply orb_true_iff in H12 as [Hc|Ha]; [rewrite Hc; reflexivity | rewrite (H1 Ha), orb_true_r; reflexivity]).
    destruct s1 as [| |t1 e1| | | | | | | | | | | | |], s2 as [| |t2 e2| | | | | | | | | | | | |];
      try (exact (Hif _ _ (IHs1 after id0) (IHs2 after id0) Hrd)).
    destruct (is_dead_total_if_clight after _); [discriminate | exact Hrd].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [H1|H2]; [rewrite (IHs1 _ _ H1); reflexivity | rewrite (IHs2 _ _ H2), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    apply orb_r; match goal with Hca : clight_cases_all _ cases |- _ =>
      set (la := fun id1 => sc_cases_reads_id id1 cases || after id1) in Hcs; clearbody la;
      clear - Hca Hcs; induction cases as [|[k b] tl IHc]; simpl in *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [Hb0|Htl0];
        [rewrite (Hb la id0 Hb0); reflexivity | rewrite (IHc Htl Htl0), orb_true_r; reflexivity] end.
  - simpl in Hrd |- *; apply (IHs _ _ Hrd).
Qed.

Lemma rewrite_dead_sc_guard_if_reads_sub : forall after c t1 e1 t2 e2 id0,
  sc_stmt_reads_id id0 (rewrite_dead_sc_guard_if after (KSIf c (KSSet t1 e1) (KSSet t2 e2))) = true ->
  sc_stmt_reads_id id0 (KSIf c (KSSet t1 e1) (KSSet t2 e2)) = true.
Proof.
  intros after c t1 e1 t2 e2 id0 H; unfold rewrite_dead_sc_guard_if in H.
  destruct e1, e2; try exact H;
    destruct (_ && _ && _ && _ && _ && _); try exact H;
    (simpl in H |- *; repeat rewrite orb_false_r in H; repeat rewrite orb_false_l in H;
     apply orb_true_iff in H as [Hc|Hb];
     [rewrite Hc; reflexivity | rewrite Hb, !orb_true_r; reflexivity]).
Qed.

Lemma norm_tierc_dead_sc_guard_clight_aux_reads_sub : forall s after id0,
  sc_stmt_reads_id id0 (norm_tierc_dead_sc_guard_clight_aux after s) = true ->
  sc_stmt_reads_id id0 s = true.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros after id0 Hrd;
    cbn [norm_tierc_dead_sc_guard_clight_aux] in Hrd; try exact Hrd.
  - cbv zeta in Hrd; simpl in Hrd |- *; apply orb_true_iff in Hrd as [H1|H2];
      [rewrite (IHs1 _ _ H1); reflexivity | rewrite (IHs2 _ _ H2), orb_true_r; reflexivity].
  - assert (Hif : forall a' b',
      (sc_stmt_reads_id id0 a' = true -> sc_stmt_reads_id id0 s1 = true) ->
      (sc_stmt_reads_id id0 b' = true -> sc_stmt_reads_id id0 s2 = true) ->
      sc_stmt_reads_id id0 (KSIf c a' b') = true ->
      sc_stmt_reads_id id0 (KSIf c s1 s2) = true)
      by (intros a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [H12|Hb]; [|rewrite (H2 Hb), orb_true_r; reflexivity];
          apply orb_true_iff in H12 as [Hc|Ha]; [rewrite Hc; reflexivity | rewrite (H1 Ha), orb_true_r; reflexivity]).
    destruct s1 as [| |t1 e1| | | | | | | | | | | | |], s2 as [| |t2 e2| | | | | | | | | | | | |];
      try (exact (Hif _ _ (IHs1 after id0) (IHs2 after id0) Hrd)).
    eapply rewrite_dead_sc_guard_if_reads_sub; exact Hrd.
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [H1|H2]; [rewrite (IHs1 _ _ H1); reflexivity | rewrite (IHs2 _ _ H2), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    apply orb_r; match goal with Hca : clight_cases_all _ cases |- _ =>
      set (la := fun id1 => sc_cases_reads_id id1 cases || after id1) in Hcs; clearbody la;
      clear - Hca Hcs; induction cases as [|[k b] tl IHc]; simpl in *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [Hb0|Htl0];
        [rewrite (Hb la id0 Hb0); reflexivity | rewrite (IHc Htl Htl0), orb_true_r; reflexivity] end.
  - simpl in Hrd |- *; apply (IHs _ _ Hrd).
Qed.

(* --- Negative witnesses: array-to-pointer decay --- *)

Theorem btype_compat_arr_decay_rejects_volatile_arr : forall et len,
  btype_compat_arr_decay (BTpointer et false) (BTarray et len true) = false.
Proof. intros et len; reflexivity. Qed.

Theorem btype_compat_arr_decay_rejects_volatile_ptr : forall et len,
  btype_compat_arr_decay (BTpointer et true) (BTarray et len false) = false.
Proof. intros et len; reflexivity. Qed.

Theorem btype_compat_arr_decay_rejects_elem_mismatch : forall et1 et2 len,
  et1 <> et2 ->
  btype_compat_arr_decay (BTpointer et1 false) (BTarray et2 len false) = false.
Proof.
  intros et1 et2 len Hneq; unfold btype_compat_arr_decay; simpl.
  destruct (btype_eqb et1 et2) eqn:E; [apply btype_eqb_eq in E; contradiction | reflexivity].
Qed.

Theorem btype_compat_arr_decay_rejects_reverse : forall et len,
  btype_compat_arr_decay (BTarray et len false) (BTpointer et false) = false.
Proof. intros et len; reflexivity. Qed.

(* --- Negative witnesses: Clight single-use KSSet inlining --- *)

Theorem norm_tierc_clight_set_inline_refuses_deref : forall kid p ty lv rest,
  can_inline_ktemp_into_stmt kid (KEDeref p ty) (KSAssign lv (KETemp kid ty)) = false /\
  norm_tierc_clight_set_inline
    (KSSeq (KSSet kid (KEDeref p ty)) (KSSeq (KSAssign lv (KETemp kid ty)) rest)) =
  KSSeq (KSSet kid (KEDeref p ty))
    (KSSeq (KSAssign lv (KETemp kid ty)) (norm_tierc_clight_set_inline rest)).
Proof.
  intros kid p ty lv rest.
  assert (Hcan : can_inline_ktemp_into_stmt kid (KEDeref p ty) (KSAssign lv (KETemp kid ty)) = false)
    by (unfold can_inline_ktemp_into_stmt; simpl; rewrite !andb_false_r; reflexivity).
  split; [exact Hcan|].
  assert (Hstep : forall r,
    norm_tierc_clight_set_inline_aux (fun _ => false)
      (KSSeq (KSSet kid (KEDeref p ty)) (KSSeq (KSAssign lv (KETemp kid ty)) r)) =
    KSSeq (KSSet kid (KEDeref p ty))
      (KSSeq (KSAssign lv (KETemp kid ty)) (norm_tierc_clight_set_inline_aux (fun _ => false) r)))
    by (intro r; simpl; rewrite Hcan; reflexivity).
  unfold norm_tierc_clight_set_inline; cbn [norm_tierc_clight_set_inline_fuel]; rewrite !Hstep; reflexivity.
Qed.

Theorem norm_tierc_clight_set_inline_refuses_aliased_var : forall kid x ty s1,
  can_inline_ktemp_into_stmt kid (KEVar x ty) s1 = false.
Proof.
  intros kid x ty s1; unfold can_inline_ktemp_into_stmt; simpl; rewrite !andb_false_r; reflexivity.
Qed.

Theorem norm_tierc_clight_set_inline_refuses_written_temp : forall kid k1 ty,
  can_inline_ktemp_into_stmt kid (KETemp k1 ty) (KSSet k1 (KETemp kid ty)) = false.
Proof.
  intros kid k1 ty; unfold can_inline_ktemp_into_stmt, clight_stmt_writes_any_temp_of; simpl.
  rewrite !Pos.eqb_refl; simpl; rewrite !andb_false_r; reflexivity.
Qed.

Theorem norm_tierc_clight_set_inline_refuses_live_in_rest : forall kid sub lv ty,
  kid > 0 ->
  norm_tierc_clight_set_inline
    (KSSeq (KSSet kid sub)
      (KSSeq (KSAssign lv (KETemp kid ty)) (KSReturn (Some (KETemp kid ty))))) =
  KSSeq (KSSet kid sub)
    (KSSeq (KSAssign lv (KETemp kid ty)) (KSReturn (Some (KETemp kid ty)))).
Proof.
  intros kid sub lv ty Hpos.
  assert (Hstep :
    norm_tierc_clight_set_inline_aux (fun _ => false)
      (KSSeq (KSSet kid sub)
        (KSSeq (KSAssign lv (KETemp kid ty)) (KSReturn (Some (KETemp kid ty))))) =
    KSSeq (KSSet kid sub)
      (KSSeq (KSAssign lv (KETemp kid ty)) (KSReturn (Some (KETemp kid ty))))).
  { simpl; rewrite !Pos.eqb_refl; simpl.
    destruct (can_inline_ktemp_into_stmt kid sub (KSAssign lv (KETemp kid ty))); simpl; reflexivity. }
  unfold norm_tierc_clight_set_inline; cbn [norm_tierc_clight_set_inline_fuel]; rewrite !Hstep; reflexivity.
Qed.

(* --- Negative witnesses: CSSwitch __retres inlining --- *)

Theorem norm_tierc_cil_switch_retres_refuses_no_default : forall cond k r e ty,
  norm_tierc_cil_switch_retres
    (CSSeq (CSSwitch cond [(Some k, CSSeq (CSSetTemp r e) CSBreak)])
           (CSReturn (Some (CETemp r ty)))) =
  CSSeq (CSSwitch cond [(Some k, CSSeq (CSSetTemp r e) CSBreak)])
        (CSReturn (Some (CETemp r ty))).
Proof. intros cond k r e ty; simpl; rewrite !andb_false_r; reflexivity. Qed.

Theorem norm_tierc_cil_switch_retres_refuses_fallthrough : forall cond k r e ty,
  norm_tierc_cil_switch_retres
    (CSSeq (CSSwitch cond [(Some k, CSSkip); (None, CSSeq (CSSetTemp r e) CSBreak)])
           (CSReturn (Some (CETemp r ty)))) =
  CSSeq (CSSwitch cond [(Some k, CSSkip); (None, CSSeq (CSSetTemp r e) CSBreak)])
        (CSReturn (Some (CETemp r ty))).
Proof. intros cond k r e ty; simpl; destruct (Z.gtb r 0 && negb (btype_volatile ty)); reflexivity. Qed.

Theorem norm_tierc_cil_switch_retres_refuses_extra_break : forall cond r e ty,
  norm_tierc_cil_switch_retres
    (CSSeq (CSSwitch cond [(None, CSSeq CSBreak (CSSeq (CSSetTemp r e) CSBreak))])
           (CSReturn (Some (CETemp r ty)))) =
  CSSeq (CSSwitch cond [(None, CSSeq CSBreak (CSSeq (CSSetTemp r e) CSBreak))])
        (CSReturn (Some (CETemp r ty))).
Proof. intros cond r e ty; simpl; destruct (Z.gtb r 0 && negb (btype_volatile ty)); reflexivity. Qed.

(* --- Negative witnesses: dead-after-infinite-loop --- *)

Theorem norm_tierc_dead_after_inf_loop_cil_keeps_break_loop : forall s_dead,
  norm_tierc_dead_after_inf_loop_cil (CSSeq (CSLoop CSBreak CSSkip) s_dead) =
  CSSeq (CSLoop CSBreak CSSkip) (norm_tierc_dead_after_inf_loop_cil s_dead).
Proof. intro s_dead; reflexivity. Qed.

Theorem norm_tierc_dead_after_inf_loop_clight_keeps_break_loop : forall s_dead,
  norm_tierc_dead_after_inf_loop_clight (KSSeq (KSLoop KSBreak KSSkip) s_dead) =
  KSSeq (KSLoop KSBreak KSSkip) (norm_tierc_dead_after_inf_loop_clight s_dead).
Proof. intro s_dead; reflexivity. Qed.

Theorem norm_tierc_dead_after_inf_loop_clight_keeps_labeled_dead : forall body l s1,
  norm_tierc_dead_after_inf_loop_clight (KSSeq (KSLoop body KSSkip) (KSLabel l s1)) =
  KSSeq (KSLoop (norm_tierc_dead_after_inf_loop_clight body) KSSkip)
        (KSLabel l (norm_tierc_dead_after_inf_loop_clight s1)).
Proof. intros body l s1; simpl; rewrite andb_false_r; reflexivity. Qed.

(* --- Negative witnesses: FreeRTOS dead total KSIf & deref guard --- *)

Theorem norm_tierc_dead_total_if_refuses_deref : forall p ty t e1 e2,
  norm_tierc_dead_total_if_clight (KSIf (KEDeref p ty) (KSSet t e1) (KSSet t e2)) =
  KSIf (KEDeref p ty) (KSSet t e1) (KSSet t e2).
Proof.
  intros p ty t e1 e2; unfold norm_tierc_dead_total_if_clight; simpl.
  unfold is_dead_total_if_clight; simpl; rewrite !andb_false_r; reflexivity.
Qed.

Theorem norm_tierc_dead_total_if_refuses_field : forall a fid ty t e1 e2,
  norm_tierc_dead_total_if_clight (KSIf (KEField a fid ty) (KSSet t e1) (KSSet t e2)) =
  KSIf (KEField a fid ty) (KSSet t e1) (KSSet t e2).
Proof.
  intros a fid ty t e1 e2; unfold norm_tierc_dead_total_if_clight; simpl.
  unfold is_dead_total_if_clight; simpl; rewrite !andb_false_r; reflexivity.
Qed.

Theorem norm_tierc_dead_total_if_refuses_div_mod_shift : forall op a b ty t e1 e2,
  (op = BDiv \/ op = BMod \/ op = BShl \/ op = BShr) ->
  norm_tierc_dead_total_if_clight (KSIf (KEBinop op a b ty) (KSSet t e1) (KSSet t e2)) =
  KSIf (KEBinop op a b ty) (KSSet t e1) (KSSet t e2).
Proof.
  intros op a b ty t e1 e2 [->|[->|[->| ->]]];
    unfold norm_tierc_dead_total_if_clight; simpl;
    unfold is_dead_total_if_clight; simpl; rewrite !andb_false_r; reflexivity.
Qed.

Theorem norm_tierc_dead_total_if_refuses_call : forall c r fn args t e2,
  norm_tierc_dead_total_if_clight (KSIf c (KSCall r fn args) (KSSet t e2)) =
  KSIf c (KSCall r fn args) (KSSet t e2).
Proof. intros c r fn args t e2; reflexivity. Qed.

Theorem norm_tierc_safe_const_if_cil_keeps_deref : forall p ty,
  norm_tierc_safe_const_if_cil (CSIf (CEDeref p ty) CSSkip CSSkip) =
  CSIf (CEDeref p ty) CSSkip CSSkip.
Proof. intros p ty; reflexivity. Qed.

(* --- Negative witnesses: unreferenced static helper allowance --- *)

Theorem validate_unreferenced_cil_only_static_rejects_main : forall f_id pubs fns gs,
  validate_unreferenced_cil_only_static f_id f_id pubs fns gs = false.
Proof.
  intros f_id pubs fns gs; unfold validate_unreferenced_cil_only_static.
  rewrite Pos.eqb_refl; simpl; rewrite !andb_false_r; reflexivity.
Qed.

Theorem validate_unreferenced_cil_only_static_rejects_public : forall f_id main_id pubs fns gs,
  In f_id pubs ->
  validate_unreferenced_cil_only_static f_id main_id pubs fns gs = false.
Proof.
  intros f_id main_id pubs fns gs Hin; unfold validate_unreferenced_cil_only_static.
  assert (Hex : existsb (fun pid => Pos.eqb (pos_of_z pid) (pos_of_z f_id)) pubs = true)
    by (apply existsb_exists; exists f_id; split; [exact Hin | apply Pos.eqb_refl]).
  rewrite Hex; simpl; rewrite !andb_false_r; reflexivity.
Qed.

Theorem validate_unreferenced_cil_only_static_rejects_called : forall f_id main_id pubs cf fns gs ret ty args,
  In cf fns ->
  cf_body cf = CSCall ret (CEVar f_id ty) args ->
  validate_unreferenced_cil_only_static f_id main_id pubs fns gs = false.
Proof.
  intros f_id main_id pubs cf fns gs ret ty args Hin Hbd; unfold validate_unreferenced_cil_only_static.
  assert (Hf : forallb (fun f => negb (cil_stmt_refs_sym f_id (cf_body f))) fns = false).
  { destruct (forallb (fun f => negb (cil_stmt_refs_sym f_id (cf_body f))) fns) eqn:E; [|reflexivity].
    rewrite forallb_forall in E; pose proof (E cf Hin) as Hc; rewrite Hbd in Hc; simpl in Hc; rewrite Pos.eqb_refl in Hc; discriminate. }
  rewrite Hf, !andb_false_r; reflexivity.
Qed.

Theorem validate_unreferenced_cil_only_static_rejects_addrof : forall f_id main_id pubs cf fns gs r ty1 ty2,
  In cf fns ->
  cf_body cf = CSSetTemp r (CEAddrof (CEVar f_id ty1) ty2) ->
  validate_unreferenced_cil_only_static f_id main_id pubs fns gs = false.
Proof.
  intros f_id main_id pubs cf fns gs r ty1 ty2 Hin Hbd; unfold validate_unreferenced_cil_only_static.
  assert (Hf : forallb (fun f => negb (cil_stmt_refs_sym f_id (cf_body f))) fns = false).
  { destruct (forallb (fun f => negb (cil_stmt_refs_sym f_id (cf_body f))) fns) eqn:E; [|reflexivity].
    rewrite forallb_forall in E; pose proof (E cf Hin) as Hc; rewrite Hbd in Hc; simpl in Hc; rewrite Pos.eqb_refl in Hc; discriminate. }
  rewrite Hf, !andb_false_r; reflexivity.
Qed.

Theorem validate_unreferenced_cil_only_static_rejects_global_init_addrof : forall f_id main_id pubs fns g gs ofs,
  In g gs ->
  In (IDAddrof f_id ofs) (gv_init g) ->
  validate_unreferenced_cil_only_static f_id main_id pubs fns gs = false.
Proof.
  intros f_id main_id pubs fns g gs ofs Hing Hini; unfold validate_unreferenced_cil_only_static, globals_ref_sym.
  assert (Hl : forall l, In (IDAddrof f_id ofs) l -> init_list_refs_sym f_id l = true)
    by (induction l as [|d tl IH]; intros H; [contradiction|]; destruct H as [->|H]; simpl; [rewrite Pos.eqb_refl; reflexivity | rewrite (IH H), orb_true_r; reflexivity]).
  assert (Hg : existsb (fun g0 => init_list_refs_sym f_id (gv_init g0)) gs = true)
    by (apply existsb_exists; exists g; split; [exact Hing | apply Hl; exact Hini]).
  rewrite Hg; simpl; rewrite andb_false_r; reflexivity.
Qed.

Theorem validate_unreferenced_clight_only_static_rejects_main : forall f_id pubs fns gs,
  validate_unreferenced_clight_only_static f_id f_id pubs fns gs = false.
Proof.
  intros f_id pubs fns gs; unfold validate_unreferenced_clight_only_static.
  rewrite Pos.eqb_refl; simpl; rewrite !andb_false_r; reflexivity.
Qed.

Theorem validate_unreferenced_clight_only_static_rejects_public : forall f_id main_id pubs fns gs,
  In f_id pubs ->
  validate_unreferenced_clight_only_static f_id main_id pubs fns gs = false.
Proof.
  intros f_id main_id pubs fns gs Hin; unfold validate_unreferenced_clight_only_static.
  assert (Hex : existsb (fun pid => Pos.eqb (pos_of_z pid) (pos_of_z f_id)) pubs = true)
    by (apply existsb_exists; exists f_id; split; [exact Hin | apply Pos.eqb_refl]).
  rewrite Hex; simpl; rewrite !andb_false_r; reflexivity.
Qed.

Theorem validate_unreferenced_clight_only_static_rejects_called : forall f_id main_id pubs kf fns gs ret ty args,
  In kf fns ->
  kf_body kf = KSCall ret (KEVar f_id ty) args ->
  validate_unreferenced_clight_only_static f_id main_id pubs fns gs = false.
Proof.
  intros f_id main_id pubs kf fns gs ret ty args Hin Hbd; unfold validate_unreferenced_clight_only_static.
  assert (Hf : forallb (fun f => negb (clight_stmt_refs_sym f_id (kf_body f))) fns = false).
  { destruct (forallb (fun f => negb (clight_stmt_refs_sym f_id (kf_body f))) fns) eqn:E; [|reflexivity].
    rewrite forallb_forall in E; pose proof (E kf Hin) as Hc; rewrite Hbd in Hc; simpl in Hc; rewrite Pos.eqb_refl in Hc; discriminate. }
  rewrite Hf, !andb_false_r; reflexivity.
Qed.

(* ========================================================================= *)
(* 9. Soundness: array-to-pointer decay & norm_tierc_cil_arr_retres          *)
(* ========================================================================= *)

Definition outcome_arr_equiv (out1 out2 : ClightBigstep.outcome) : Prop :=
  out1 = out2 \/
  exists v t1 t2,
    out1 = ClightBigstep.Out_return (Some (v, t1)) /\
    out2 = ClightBigstep.Out_return (Some (v, t2)) /\
    arr_ptr_ty_compat t1 t2.

Lemma outcome_arr_equiv_refl : forall out, outcome_arr_equiv out out.
Proof. left; reflexivity. Qed.

Lemma outcome_arr_equiv_trans : forall o1 o2 o3,
  outcome_arr_equiv o1 o2 -> outcome_arr_equiv o2 o3 -> outcome_arr_equiv o1 o3.
Proof.
  intros o1 o2 o3 [->|[v1 [t1 [t2 [-> [-> H12]]]]]] H23; [exact H23|].
  destruct H23 as [<-|[v2 [t2' [t3 [Heq [-> H23]]]]]]; [right; exists v1, t1, t2; repeat split; assumption|].
  inv Heq; right; exists v2, t1, t3; repeat split.
  destruct H12 as [->|[el1 [len1 [Hnf1 [-> ->]]]]]; [exact H23|].
  destruct H23 as [<-|[el2 [len2 [_ [Habs _]]]]]; [|discriminate].
  right; exists el1, len1; repeat split; assumption.
Qed.

Lemma outcome_arr_equiv_result_value : forall o1 o2 ty vres m,
  outcome_arr_equiv o1 o2 ->
  (ClightBigstep.outcome_result_value o1 ty vres m <->
   ClightBigstep.outcome_result_value o2 ty vres m).
Proof.
  intros o1 o2 ty vres m [->|[v [t1 [t2 [-> [-> Hc]]]]]]; [tauto|].
  split; intro H; inv H;
    [econstructor; [assumption | rewrite <- (arr_ptr_ty_compat_sem_cast v t1 t2 ty m Hc); eassumption]
    |econstructor; [assumption | rewrite (arr_ptr_ty_compat_sem_cast v t1 t2 ty m Hc); eassumption]].
Qed.

Lemma outcome_arr_equiv_not_normal : forall o1 o2,
  outcome_arr_equiv o1 o2 -> o1 <> ClightBigstep.Out_normal -> o2 <> ClightBigstep.Out_normal.
Proof. intros o1 o2 [->|[v [t1 [t2 [_ [-> _]]]]]] Hn; [exact Hn | discriminate]. Qed.

Lemma outcome_arr_equiv_normal_l : forall o2,
  outcome_arr_equiv ClightBigstep.Out_normal o2 -> o2 = ClightBigstep.Out_normal.
Proof. intros o2 [->|[v [t1 [t2 [H _]]]]]; [reflexivity | discriminate]. Qed.

Lemma outcome_arr_equiv_out_normal_or_continue : forall o1 o2,
  outcome_arr_equiv o1 o2 -> ClightBigstep.out_normal_or_continue o1 -> ClightBigstep.out_normal_or_continue o2.
Proof. intros o1 o2 [->|[v [t1 [t2 [-> _]]]]] H; [exact H | inv H]. Qed.

Lemma outcome_arr_equiv_out_break_or_return : forall o1 o2 o1',
  outcome_arr_equiv o1 o2 -> ClightBigstep.out_break_or_return o1 o1' ->
  exists o2', ClightBigstep.out_break_or_return o2 o2' /\ outcome_arr_equiv o1' o2'.
Proof.
  intros o1 o2 o1' [->|[v [t1 [t2 [-> [-> Hc]]]]]] H; [exists o1'; split; [exact H | left; reflexivity]|].
  inv H; exists (ClightBigstep.Out_return (Some (v, t2))); split; [constructor | right; exists v, t1, t2; repeat split; exact Hc].
Qed.

Lemma outcome_arr_equiv_switch : forall o1 o2,
  outcome_arr_equiv o1 o2 -> outcome_arr_equiv (ClightBigstep.outcome_switch o1) (ClightBigstep.outcome_switch o2).
Proof. intros o1 o2 [->|[v [t1 [t2 [-> [-> Hc]]]]]]; [left; reflexivity | right; exists v, t1, t2; repeat split; exact Hc]. Qed.

Lemma btype_compat_arr_decay_compat : forall t_temp t_val,
  btype_compat_arr_decay t_temp t_val = true -> arr_ptr_ty_compat (to_ctype t_temp) (to_ctype t_val).
Proof.
  intros t_temp t_val H; unfold btype_compat_arr_decay in H; apply orb_true_iff in H as [Heq | Harr].
  - apply btype_eqb_eq in Heq; subst; left; reflexivity.
  - destruct t_temp as [| | | |et1 []| | | |]; try discriminate; destruct t_val as [| | | | |et2 len []| | |]; try discriminate.
    apply andb_true_iff in Harr as [He Hnf]; apply btype_eqb_eq in He; subst et2.
    right; exists (to_ctype et1), len; repeat split; destruct et1; simpl in Hnf; try discriminate; exact I.
Qed.

Lemma btype_compat_arr_decay_sem_cast : forall t_temp t_val v dst m,
  btype_compat_arr_decay t_temp t_val = true ->
  Cop.sem_cast v (to_ctype t_temp) dst m = Cop.sem_cast v (to_ctype t_val) dst m.
Proof. intros t_temp t_val v dst m H; apply arr_ptr_ty_compat_sem_cast, btype_compat_arr_decay_compat; exact H. Qed.

Lemma btype_compat_arr_decay_outcome_result : forall t_temp t_val v dst vres m,
  btype_compat_arr_decay t_temp t_val = true ->
  (ClightBigstep.outcome_result_value (ClightBigstep.Out_return (Some (v, to_ctype t_temp))) dst vres m <->
   ClightBigstep.outcome_result_value (ClightBigstep.Out_return (Some (v, to_ctype t_val))) dst vres m).
Proof.
  intros t_temp t_val v dst vres m H; apply outcome_arr_equiv_result_value.
  right; exists v, (to_ctype t_temp), (to_ctype t_val); repeat split; apply btype_compat_arr_decay_compat; exact H.
Qed.

Definition arr_sim_post (le' le'' : Clight.temp_env) (out out'' : ClightBigstep.outcome) : Prop :=
  (out = ClightBigstep.Out_normal -> le'' = le') /\
  (out = ClightBigstep.Out_break -> le'' = le') /\
  (out = ClightBigstep.Out_continue -> le'' = le') /\
  outcome_arr_equiv out out''.

Lemma arr_sim_post_refl : forall le' out, arr_sim_post le' le' out out.
Proof. intros; repeat split; left; reflexivity. Qed.

Lemma arr_sim_post_trans : forall l1 l2 l3 o1 o2 o3,
  arr_sim_post l1 l2 o1 o2 -> arr_sim_post l2 l3 o2 o3 -> arr_sim_post l1 l3 o1 o3.
Proof.
  intros l1 l2 l3 o1 o2 o3 [Hn1 [Hb1 [Hc1 Ho1]]] [Hn2 [Hb2 [Hc2 Ho2]]]; repeat split.
  - intro H; subst; rewrite (Hn2 (outcome_arr_equiv_normal_l _ Ho1)), (Hn1 eq_refl); reflexivity.
  - intro H; subst; destruct Ho1 as [<-|[? [? [? [Habs _]]]]]; [rewrite (Hb2 eq_refl), (Hb1 eq_refl); reflexivity | discriminate].
  - intro H; subst; destruct Ho1 as [<-|[? [? [? [Habs _]]]]]; [rewrite (Hc2 eq_refl), (Hc1 eq_refl); reflexivity | discriminate].
  - eapply outcome_arr_equiv_trans; eassumption.
Qed.

Lemma exec_Sloop_no_break_continue : forall fe ge e b i le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop b i) tr le' m' out ->
  out <> ClightBigstep.Out_break /\ out <> ClightBigstep.Out_continue.
Proof.
  intros fe ge e b i le m tr le' m' out Hx; remember (Clight.Sloop b i) as sl eqn:Esl; clear - Hx Esl.
  induction Hx; try discriminate; inv Esl;
    try (match goal with H : ClightBigstep.out_break_or_return _ _ |- _ => inv H; split; discriminate end);
    exact (IHHx3 eq_refl).
Qed.

Lemma exec_Sloop_arr_sim : forall fe ge e b1 b2 i1 i2,
  (forall le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m b1 tr le' m' out ->
     exists le'' out'', ClightBigstep.exec_stmt fe ge e le m b2 tr le'' m' out'' /\ arr_sim_post le' le'' out out'') ->
  (forall le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m i1 tr le' m' out ->
     exists le'' out'', ClightBigstep.exec_stmt fe ge e le m i2 tr le'' m' out'' /\ arr_sim_post le' le'' out out'') ->
  forall le m tr le' m' out, ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop b1 i1) tr le' m' out ->
    exists le'' out'', ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop b2 i2) tr le'' m' out'' /\ arr_sim_post le' le'' out out''.
Proof.
  intros fe ge e b1 b2 i1 i2 Hb Hi le m tr le' m' out Hx.
  pose proof (exec_Sloop_no_break_continue _ _ _ _ _ _ _ _ _ _ _ Hx) as [Hnb_top Hnc_top].
  assert (Hcore : exists le'' out'', ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop b2 i2) tr le'' m' out'' /\
    (out = ClightBigstep.Out_normal -> le'' = le') /\ outcome_arr_equiv out out'').
  { remember (Clight.Sloop b1 i1) as sl eqn:Esl; revert b1 i1 Esl Hb Hi; clear Hnb_top Hnc_top.
    induction Hx using ClightBigstep.exec_stmt_ind2 with (P0 := fun _ _ _ _ _ _ => True);
      try exact I; intros b1 i1 Esl Hb Hi; try discriminate; inv Esl.
    - destruct (Hb _ _ _ _ _ _ Hx) as [leB [o2 [Hb2 [_ [Hbr_eq [_ Ho2]]]]]].
      destruct (outcome_arr_equiv_out_break_or_return _ _ _ Ho2 H) as [o2' [Hbr2 Ho2']].
      exists leB, o2'; repeat split; [eapply ClightBigstep.exec_Sloop_stop1; eassumption | intro Hn; subst; inv H; apply Hbr_eq; reflexivity | exact Ho2'].
    - destruct (Hb _ _ _ _ _ _ Hx1) as [leB [o2 [Hb2 [Hn2 [_ [Hc2 Ho2]]]]]].
      assert (leB = le1) by (inv H; [apply Hn2 | apply Hc2]; reflexivity); subst leB.
      assert (ClightBigstep.out_normal_or_continue o2) by (eapply outcome_arr_equiv_out_normal_or_continue; eassumption).
      destruct (Hi _ _ _ _ _ _ Hx2) as [leC [o3 [Hi2 [_ [Hbr_eq [_ Ho3]]]]]].
      destruct (outcome_arr_equiv_out_break_or_return _ _ _ Ho3 H0) as [o3' [Hbr3 Ho3']].
      exists leC, o3'; repeat split; [eapply ClightBigstep.exec_Sloop_stop2; eassumption | intro Hn; subst; inv H0; apply Hbr_eq; reflexivity | exact Ho3'].
    - destruct (Hb _ _ _ _ _ _ Hx1) as [leB [o2 [Hb2 [Hn2 [_ [Hc2 Ho2]]]]]].
      assert (leB = le1) by (inv H; [apply Hn2 | apply Hc2]; reflexivity); subst leB.
      assert (ClightBigstep.out_normal_or_continue o2) by (eapply outcome_arr_equiv_out_normal_or_continue; eassumption).
      destruct (Hi _ _ _ _ _ _ Hx2) as [leC [o3 [Hi2 [Hni3 [_ [_ Ho3]]]]]].
      pose proof (Hni3 eq_refl) as ->; pose proof (outcome_arr_equiv_normal_l _ Ho3) as ->.
      destruct (IHHx3 _ _ eq_refl Hb Hi) as [leD [o4 [Hl4 [Hnl4 Ho4]]]].
      exists leD, o4; repeat split; [eapply ClightBigstep.exec_Sloop_loop; eassumption | exact Hnl4 | exact Ho4]. }
  destruct Hcore as [le'' [out'' [Hl [Hn Ho]]]]; exists le'', out''; repeat split; try assumption; intro; contradiction.
Qed.

Lemma seq_of_ls_arr_sim : forall fe ge e l1 l2,
  ls_rel (fun b1 b2 => forall le m tr le' m' out,
    ClightBigstep.exec_stmt fe ge e le m b1 tr le' m' out ->
    exists le'' out'', ClightBigstep.exec_stmt fe ge e le m b2 tr le'' m' out'' /\ arr_sim_post le' le'' out out'') l1 l2 ->
  forall le m tr le' m' out,
    ClightBigstep.exec_stmt fe ge e le m (Clight.seq_of_labeled_statement l1) tr le' m' out ->
    exists le'' out'', ClightBigstep.exec_stmt fe ge e le m (Clight.seq_of_labeled_statement l2) tr le'' m' out'' /\ arr_sim_post le' le'' out out''.
Proof.
  intros fe ge e l1; induction l1 as [|k1 s1 tl1 IH]; destruct l2 as [|k2 s2 tl2];
    simpl; intros Hr le m tr le' m' out Hs; try contradiction.
  - exists le', out; split; [exact Hs | apply arr_sim_post_refl].
  - destruct Hr as [-> [Hb Htl]]; inv Hs.
    + lazymatch goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ s1 _ _ _ ClightBigstep.Out_normal, Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement tl1) _ _ _ _ |- _ =>
        destruct (Hb _ _ _ _ _ _ Hs1) as [le2 [o2 [Hs2' [Hn2 [_ [_ Ho2]]]]]];
        pose proof (Hn2 eq_refl) as ->; pose proof (outcome_arr_equiv_normal_l _ Ho2) as ->;
        destruct (IH _ Htl _ _ _ _ _ _ Hs2) as [le3 [o3 [Ht3 Hp3]]]; exists le3, o3; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hp3] end.
    + lazymatch goal with Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
        destruct (Hb _ _ _ _ _ _ Hs1) as [le2 [o2 [Hs2' [Hn2 [Hb2 [Hc2 Ho2]]]]]];
        exists le2, o2; repeat split; try assumption; eapply ClightBigstep.exec_Sseq_2; [exact Hs2' | eapply outcome_arr_equiv_not_normal; eassumption] end.
Qed.

Lemma exec_Sswitch_arr_sim : forall fe ge e (f : cil_stmt -> cil_stmt) c cs le m tr le' m' out,
  cil_cases_all (fun b => forall l0 m0 t0 l0' m0' o0,
    ClightBigstep.exec_stmt fe ge e l0 m0 (cil_to_clight_stmt b) t0 l0' m0' o0 ->
    exists l2' o2', ClightBigstep.exec_stmt fe ge e l0 m0 (cil_to_clight_stmt (f b)) t0 l2' m0' o2' /\ arr_sim_post l0' l2' o0 o2') cs ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSSwitch c cs)) tr le' m' out ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, f b) :: go tl end) cs))) tr le'' m' out'' /\
    arr_sim_post le' le'' out out''.
Proof.
  intros fe ge e f c cs le m tr le' m' out Hca Hx; simpl in Hx |- *; inv Hx.
  assert (Hrel : ls_rel (fun b1 b2 => forall l0 m0 t0 l0' m0' o0,
    ClightBigstep.exec_stmt fe ge e l0 m0 b1 t0 l0' m0' o0 ->
    exists l2' o2', ClightBigstep.exec_stmt fe ge e l0 m0 b2 t0 l2' m0' o2' /\ arr_sim_post l0' l2' o0 o2')
    ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) cs)
    ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end)
      ((fix go l := match l with nil => nil | (k, b) :: tl => (k, f b) :: go tl end) cs)))
    by (clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]]).
  lazymatch goal with Hsw0 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement (Clight.select_switch ?n _)) _ _ _ ?out0 |- _ =>
    destruct (seq_of_ls_arr_sim fe ge e _ _ (select_switch_rel _ _ _ n Hrel) _ _ _ _ _ _ Hsw0) as [le2 [o2 [Hsw [Hn [Hb [Hc Ho]]]]]];
    exists le2, (ClightBigstep.outcome_switch o2); repeat split;
    [eapply ClightBigstep.exec_Sswitch; eassumption
    |intro H0; destruct out0; simpl in H0; try discriminate; [apply Hb; reflexivity | apply Hn; reflexivity]
    |intro H0; destruct out0; simpl in H0; discriminate
    |intro H0; destruct out0; simpl in H0; try discriminate; apply Hc; reflexivity
    |apply outcome_arr_equiv_switch; exact Ho] end.
Qed.

Lemma exec_Sseq_arr_sim : forall fe ge e s1 s1' s2 s2' le m tr le' m' out,
  (forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 s1 t0 l0' m0' o0 ->
     exists l2 o2, ClightBigstep.exec_stmt fe ge e l0 m0 s1' t0 l2 m0' o2 /\ arr_sim_post l0' l2 o0 o2) ->
  (forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 s2 t0 l0' m0' o0 ->
     exists l2 o2, ClightBigstep.exec_stmt fe ge e l0 m0 s2' t0 l2 m0' o2 /\ arr_sim_post l0' l2 o0 o2) ->
  ClightBigstep.exec_stmt fe ge e le m (Clight.Ssequence s1 s2) tr le' m' out ->
  exists le'' out'', ClightBigstep.exec_stmt fe ge e le m (Clight.Ssequence s1' s2') tr le'' m' out'' /\ arr_sim_post le' le'' out out''.
Proof.
  intros fe ge e s1 s1' s2 s2' le m tr le' m' out H1 H2 H0; inv H0.
  - lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ s1 _ _ _ ClightBigstep.Out_normal, Hb : ClightBigstep.exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ =>
      destruct (H1 _ _ _ _ _ _ Ha) as [leA [o2 [Hs1 [Hn1 [_ [_ Ho1]]]]]];
      pose proof (Hn1 eq_refl) as ->; pose proof (outcome_arr_equiv_normal_l _ Ho1) as ->;
      destruct (H2 _ _ _ _ _ _ Hb) as [leB [o3 [Hs2 Hp2]]]; exists leB, o3; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hp2] end.
  - lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
      destruct (H1 _ _ _ _ _ _ Ha) as [leA [o2 [Hs1 [Hn1 [Hb1 [Hc1 Ho1]]]]]];
      exists leA, o2; repeat split; try assumption; eapply ClightBigstep.exec_Sseq_2; [exact Hs1 | eapply outcome_arr_equiv_not_normal; eassumption] end.
Qed.

Lemma norm_tierc_cil_arr_retres_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc_cil_arr_retres s)) tr le'' m' out'' /\
    arr_sim_post le' le'' out out''.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc_cil_arr_retres] in *;
    try (exists le', out; split; [exact Hx | apply arr_sim_post_refl]).
  - assert (Hstep : forall r1 e1 ty, btype_compat_arr_decay ty (cil_typeof e1) = true ->
      ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSSeq (CSSetTemp r1 e1) (CSReturn (Some (CETemp r1 ty))))) tr le' m' out ->
      exists le'' out'', ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSReturn (Some e1))) tr le'' m' out'' /\ arr_sim_post le' le'' out out'').
    { intros r1 e1 ty Hdec H0; simpl in H0; inv H0;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, Hret : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn _) _ _ _ _ |- _ => inv Hset; inv Hret end.
      lazymatch goal with He1 : Clight.eval_expr _ _ le _ (cil_to_clight_expr e1) ?v1, He2 : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?v2 |- _ =>
        inv_eval He2; rewrite Maps.PTree.gss in *; lazymatch goal with Hq : Some v1 = Some v2 |- _ => injection Hq as <- end;
        exists le, (ClightBigstep.Out_return (Some (v1, to_ctype (cil_typeof e1)))); repeat split; try discriminate;
        [rewrite E0_left; simpl; rewrite <- cil_to_clight_expr_typeof; eapply ClightBigstep.exec_Sreturn_some; exact He1
        |right; exists v1, (to_ctype ty), (to_ctype (cil_typeof e1)); repeat split; apply btype_compat_arr_decay_compat; exact Hdec] end. }
    destruct s1 as [| |r1 e1| | | | | | | | | | | | | |]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
    destruct s2 as [| | | | | |s2a s2b| | | | | |oe| | | |]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
    + destruct s2a as [| | | | | | | | | | | |oe| | | |]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
      destruct oe as [re|]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
      destruct re as [| | | | |r2 ty| | | | | | | | | | |]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
      destruct (Z.gtb r1 0 && Z.eqb r1 r2 && btype_compat_arr_decay ty (cil_typeof e1) && negb (btype_volatile ty)) eqn:Hg.
      * repeat rewrite andb_true_iff in Hg; destruct Hg as [[[_ Hr] Hdec] _]; apply Z.eqb_eq in Hr; subst r2.
        assert (Hsr : ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSSeq (CSSetTemp r1 e1) (CSReturn (Some (CETemp r1 ty))))) tr le' m' out)
          by (simpl in Hx |- *; inv Hx; [lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, H2 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence _ _) _ _ _ _ |- _ =>
                inv H2; [lazymatch goal with Hr : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn _) _ _ _ _ |- _ => inv Hr end | eapply ClightBigstep.exec_Sseq_1; [exact H1 | eassumption]] end
              |eapply ClightBigstep.exec_Sseq_2; eassumption]).
        destruct (Hstep r1 e1 ty Hdec Hsr) as [le'' [out'' [Hret Hp]]]; exists le'', out''; split; [|exact Hp].
        simpl; eapply ClightBigstep.exec_Sseq_2; [exact Hret | inv Hret; discriminate].
      * simpl in Hx |- *; inv Hx; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
        lazymatch goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _, H2 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence _ _) _ _ _ _ |- _ =>
          inv H2; [lazymatch goal with Hr : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn _) _ _ _ _ |- _ => inv Hr end
                  |exists le', out; split; [eapply ClightBigstep.exec_Sseq_1; [exact H1 | eapply ClightBigstep.exec_Sseq_2; eassumption] | apply arr_sim_post_refl]] end.
    + destruct oe as [re|]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
      destruct re as [| | | | |r2 ty| | | | | | | | | | |]; try (eapply exec_Sseq_arr_sim; [exact IHs1 | exact IHs2 | exact Hx]).
      destruct (Z.gtb r1 0 && Z.eqb r1 r2 && btype_compat_arr_decay ty (cil_typeof e1) && negb (btype_volatile ty)) eqn:Hg;
        [|exists le', out; split; [exact Hx | apply arr_sim_post_refl]].
      repeat rewrite andb_true_iff in Hg; destruct Hg as [[[_ Hr] Hdec] _]; apply Z.eqb_eq in Hr; subst r2; exact (Hstep r1 e1 ty Hdec Hx).
  - simpl in Hx; inv Hx; destruct b;
      [lazymatch goal with Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ _ _ _ |- _ =>
         destruct (IHs1 _ _ _ _ _ _ Hbr) as [le2 [o2 [H1 Hp]]]; exists le2, o2; split; [eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption | exact Hp] end
      |lazymatch goal with Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s2) _ _ _ _ |- _ =>
         destruct (IHs2 _ _ _ _ _ _ Hbr) as [le2 [o2 [H2 Hp]]]; exists le2, o2; split; [eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption | exact Hp] end].
  - eapply exec_Sloop_arr_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - eapply exec_Sswitch_arr_sim; [eassumption | exact Hx].
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 10. Soundness: dead-after-infinite-loop elimination                       *)
(* ========================================================================= *)

Lemma clight_stmt_no_break_sound : forall fe ge e s le m tr le' m' out,
  clight_stmt_has_break s = false ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out ->
  out <> ClightBigstep.Out_break.
Proof.
  intros fe ge e s; induction s; intros le m tr le' m' out Hnb Hx; simpl in *; try discriminate; try (inv Hx; discriminate).
  - apply orb_false_iff in Hnb as [Ha Hb]; inv Hx; [eapply IHs2; [exact Hb | eassumption] | eapply IHs1; [exact Ha | eassumption]].
  - apply orb_false_iff in Hnb as [Ht Hf]; inv Hx; destruct b; [eapply IHs1; [exact Ht | eassumption] | eapply IHs2; [exact Hf | eassumption]].
  - remember (Clight.Sloop (to_clight_stmt s1) (to_clight_stmt s2)) as lp eqn:Elp.
    clear - Hx Elp; induction Hx; try discriminate; inv Elp;
      try (match goal with H : ClightBigstep.out_break_or_return _ _ |- _ => inv H; discriminate end); exact (IHHx3 eq_refl).
  - inv Hx; destruct out0; simpl; discriminate.
Qed.

Lemma cil_inf_loop_no_normal : forall fe ge e body le m tr le' m' out,
  cil_stmt_has_break body = false ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSLoop body CSSkip)) tr le' m' out ->
  out <> ClightBigstep.Out_normal.
Proof.
  intros fe ge e body le m tr le' m' out Hnb Hx; simpl in Hx; remember (Clight.Sloop (cil_to_clight_stmt body) Clight.Sskip) as lp eqn:Elp.
  clear - Hnb Hx Elp; revert Elp; induction Hx using ClightBigstep.exec_stmt_ind2 with (P0 := fun _ _ _ _ _ _ => True);
    try exact I; intro Elp; try discriminate; inv Elp.
  - lazymatch goal with Hb : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt body) _ _ _ _, Ho : ClightBigstep.out_break_or_return _ _ |- _ =>
      pose proof (cil_stmt_no_break_sound _ _ _ _ _ _ _ _ _ _ Hnb Hb); inv Ho; [contradiction | discriminate] end.
  - lazymatch goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sskip _ _ _ _, Ho : ClightBigstep.out_break_or_return _ _ |- _ => inv Hs; inv Ho end.
  - exact (IHHx3 eq_refl).
Qed.

Lemma clight_inf_loop_no_normal : forall fe ge e body le m tr le' m' out,
  clight_stmt_has_break body = false ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSLoop body KSSkip)) tr le' m' out ->
  out <> ClightBigstep.Out_normal.
Proof.
  intros fe ge e body le m tr le' m' out Hnb Hx; simpl in Hx; remember (Clight.Sloop (to_clight_stmt body) Clight.Sskip) as lp eqn:Elp.
  clear - Hnb Hx Elp; revert Elp; induction Hx using ClightBigstep.exec_stmt_ind2 with (P0 := fun _ _ _ _ _ _ => True);
    try exact I; intro Elp; try discriminate; inv Elp.
  - lazymatch goal with Hb : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt body) _ _ _ _, Ho : ClightBigstep.out_break_or_return _ _ |- _ =>
      pose proof (clight_stmt_no_break_sound _ _ _ _ _ _ _ _ _ _ Hnb Hb); inv Ho; [contradiction | discriminate] end.
  - lazymatch goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sskip _ _ _ _, Ho : ClightBigstep.out_break_or_return _ _ |- _ => inv Hs; inv Ho end.
  - exact (IHHx3 eq_refl).
Qed.

Lemma cil_stmt_no_label_find_label : forall s,
  cil_stmt_has_label s = false -> forall lbl k, Clight.find_label lbl (cil_to_clight_stmt s) k = None.
Proof.
  intros s; induction s using cil_stmt_ind_full; simpl; intros Hnl lbl k; try reflexivity; try discriminate;
    try (apply orb_false_iff in Hnl as [H1 H2]; rewrite IHs1 by exact H1; apply IHs2; exact H2).
  match goal with Hca : cil_cases_all _ cases |- _ =>
    clear - Hca Hnl; induction cases as [|[c b] tl IH]; simpl in *; [reflexivity|];
    apply orb_false_iff in Hnl as [Hb Htl]; destruct Hca as [IHb IHtl]; rewrite IHb by exact Hb; apply IH; assumption end.
Qed.

Lemma clight_stmt_no_label_find_label : forall s,
  clight_stmt_has_label s = false -> forall lbl k, Clight.find_label lbl (to_clight_stmt s) k = None.
Proof.
  intros s; induction s using clight_stmt_ind_full; simpl; intros Hnl lbl k; try reflexivity; try discriminate;
    try (apply orb_false_iff in Hnl as [H1 H2]; rewrite IHs1 by exact H1; apply IHs2; exact H2).
  match goal with Hca : clight_cases_all _ cases |- _ =>
    clear - Hca Hnl; induction cases as [|[c b] tl IH]; simpl in *; [reflexivity|];
    apply orb_false_iff in Hnl as [Hb Htl]; destruct Hca as [IHb IHtl]; rewrite IHb by exact Hb; apply IH; assumption end.
Qed.

Lemma norm_tierc_dead_after_inf_loop_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc_dead_after_inf_loop_cil s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full; intros le m tr le' m' out Hx; cbn [norm_tierc_dead_after_inf_loop_cil] in *; try exact Hx.
  - assert (Hseq : ClightBigstep.exec_stmt fe ge e le m
      (cil_to_clight_stmt (CSSeq (norm_tierc_dead_after_inf_loop_cil s1) (norm_tierc_dead_after_inf_loop_cil s2))) tr le' m' out)
      by (simpl in Hx |- *; inv Hx; [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption | eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]]).
    destruct (norm_tierc_dead_after_inf_loop_cil s1) as [| | | | | | | |body inc| | | | | | | |]; try exact Hseq.
    destruct inc; try exact Hseq.
    destruct (negb (cil_stmt_has_break body) && negb (cil_stmt_has_label (norm_tierc_dead_after_inf_loop_cil s2))) eqn:Hg; [|exact Hseq].
    apply andb_true_iff in Hg as [Hnb _]; apply negb_true_iff in Hnb; simpl in Hseq; inv Hseq;
      [lazymatch goal with Hlp : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sloop _ _) _ _ _ ClightBigstep.Out_normal |- _ =>
         exfalso; eapply cil_inf_loop_no_normal; [exact Hnb | exact Hlp | reflexivity] end | eassumption].
  - simpl in Hx; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx; inv Hx; econstructor; [eassumption | eassumption|]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ cases |- _ =>
      clear - Hca; induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.

Lemma norm_tierc_dead_after_inf_loop_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc_dead_after_inf_loop_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros le m tr le' m' out Hx; cbn [norm_tierc_dead_after_inf_loop_clight] in *; try exact Hx.
  - assert (Hseq : ClightBigstep.exec_stmt fe ge e le m
      (to_clight_stmt (KSSeq (norm_tierc_dead_after_inf_loop_clight s1) (norm_tierc_dead_after_inf_loop_clight s2))) tr le' m' out ->
      ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq s1 s2)) tr le' m' out)
      by (intro H0; simpl in H0 |- *; inv H0; [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption | eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]]).
    cbv zeta in Hx; destruct (norm_tierc_dead_after_inf_loop_clight s1) as [| | | | | | | |body inc| | | | | | |] eqn:Es1; try (apply Hseq; exact Hx).
    destruct inc; try (apply Hseq; exact Hx).
    destruct (negb (clight_stmt_has_break body) && negb (clight_stmt_has_label (norm_tierc_dead_after_inf_loop_clight s2))) eqn:Hg; [|apply Hseq; exact Hx].
    apply andb_true_iff in Hg as [Hnb _]; apply negb_true_iff in Hnb.
    pose proof (clight_inf_loop_no_normal fe ge e body le m tr le' m' out Hnb Hx) as Hnn.
    apply Hseq; simpl; eapply ClightBigstep.exec_Sseq_2; [exact Hx | exact Hnn].
  - simpl in Hx; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx; inv Hx; econstructor; [eassumption | eassumption|]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ cases |- _ =>
      clear - Hca; induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.
