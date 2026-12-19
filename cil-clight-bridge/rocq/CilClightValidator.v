(** * CilClightValidator: Decidable translation validator comparing normalized
      Frama-C CIL against CompCert 3.18 Clight.

    Handles:
    - Exact type, width, signedness, and volatile qualifier verification
    - Bit-exact IEEE-754 float32 / float64 literal comparison (-0.0 vs +0.0)
    - Bijective alpha-renaming of compiler-generated temporaries (cabs2cil <-> SimplExpr)
    - CompCert SimplExpr temporary-binding flattening (Sseq (Sset t sub) (Sassign/Sreturn ...))
    - Right-associative / skip-normalized statement sequences
    - Actionable rejection diagnostics for all 10 divergence classes. *)

From Stdlib Require Import ZArith Lia Bool List.
From CilClightBridge Require Import CilBridgeTypes MachdepLockstep CilClightNormalize.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Temporary variable alpha-renaming map (bijective)                      *)
(* ========================================================================= *)

Definition temp_map : Type := list (Z * Z).

Fixpoint tm_eqb (tm1 tm2 : temp_map) : bool :=
  match tm1, tm2 with
  | nil, nil => true
  | (c1, k1) :: tl1, (c2, k2) :: tl2 =>
      Z.eqb c1 c2 && Z.eqb k1 k2 && tm_eqb tl1 tl2
  | _, _ => false
  end.

Lemma tm_eqb_eq : forall tm1 tm2,
  tm_eqb tm1 tm2 = true -> tm1 = tm2.
Proof.
  induction tm1 as [|[c1 k1] tl1 IH]; intros [|[c2 k2] tl2] H; simpl in H;
    try reflexivity; try discriminate.
  rewrite !andb_true_iff in H; destruct H as [[Hc Hk] Htl].
  apply Z.eqb_eq in Hc; apply Z.eqb_eq in Hk; subst.
  f_equal; apply IH; exact Htl.
Qed.

Fixpoint tm_lookup_cil (tm : temp_map) (cid : Z) : option Z :=
  match tm with
  | nil => None
  | (c, k) :: tl => if Z.eqb c cid then Some k else tm_lookup_cil tl cid
  end.

Fixpoint tm_lookup_clight (tm : temp_map) (kid : Z) : option Z :=
  match tm with
  | nil => None
  | (c, k) :: tl => if Z.eqb k kid then Some c else tm_lookup_clight tl kid
  end.

Definition tm_match (tm : temp_map) (cid kid : Z) : bool :=
  match tm_lookup_cil tm cid, tm_lookup_clight tm kid with
  | Some k', Some c' => Z.eqb k' kid && Z.eqb c' cid
  | _, _ => false
  end.

Definition tm_intersect (tm1 tm2 : temp_map) : temp_map :=
  filter (fun p => tm_match tm1 (fst p) (snd p) && tm_match tm2 (fst p) (snd p)) tm1.

Definition tm_clight_free (tm : temp_map) (kid : Z) : bool :=
  match tm_lookup_clight tm kid with
  | None => true
  | Some _ => false
  end.

Definition tm_bind (tm : temp_map) (cid kid : Z) : validation_result temp_map :=
  if negb (Z.gtb cid 0 && Z.gtb kid 0) then
    VErr (ControlFlowMismatch 1)
  else
    match tm_lookup_cil tm cid, tm_lookup_clight tm kid with
    | None, None => VOk ((cid, kid) :: tm)
    | Some k', Some c' =>
        if Z.eqb k' kid && Z.eqb c' cid then VOk tm
        else VErr (ControlFlowMismatch 2)
    | _, _ => VErr (ControlFlowMismatch 3)
    end.

Fixpoint expr_has_clight_temp (kid : Z) (e : clight_expr) : bool :=
  match e with
  | KEConstInt _ _ | KEConstLong _ _ | KEConstFloat32 _ _ | KEConstFloat64 _ _
  | KEVar _ _ | KESizeof _ _ | KEAlignof _ _ => false
  | KETemp t _ => Z.eqb t kid || Z.leb t 0
  | KEDeref a _ | KEAddrof a _ | KEUnop _ a _ | KECast a _ | KEField a _ _ =>
      expr_has_clight_temp kid a
  | KEBinop _ a b _ =>
      expr_has_clight_temp kid a || expr_has_clight_temp kid b
  end.

Fixpoint inline_clight_temp (kid : Z) (sub : clight_expr) (e : clight_expr)
  : clight_expr :=
  match e with
  | KETemp t ty =>
      if Z.eqb t kid && btype_eqb ty (clight_typeof sub) then sub else e
  | KEDeref a ty => KEDeref (inline_clight_temp kid sub a) ty
  | KEAddrof a ty => KEAddrof a ty
  | KEUnop op a ty => KEUnop op (inline_clight_temp kid sub a) ty
  | KEBinop op a b ty =>
      KEBinop op (inline_clight_temp kid sub a) (inline_clight_temp kid sub b) ty
  | KECast a ty => KECast (inline_clight_temp kid sub a) ty
  | KEField a fid ty => KEField (inline_clight_temp kid sub a) fid ty
  | _ => e
  end.

(* ========================================================================= *)
(* 2. Type, expression, and lvalue validators                                *)
(* ========================================================================= *)

Definition validate_type (t1 t2 : btype) : validation_result unit :=
  if btype_eqb t1 t2 then
    VOk tt
  else if btype_eqb (btype_strip_volatile t1) (btype_strip_volatile t2) then
    VErr (VolatileMismatch 1)
  else
    VErr (TypeOrSignednessMismatch 1).

Definition validate_cast_type (t1 t2 : btype) : validation_result unit :=
  if btype_eqb t1 t2 then
    VOk tt
  else if btype_eqb (btype_strip_volatile t1) (btype_strip_volatile t2) then
    VErr (VolatileMismatch 2)
  else
    VErr (ImplicitCastMismatch 1).

Fixpoint validate_expr (tm : temp_map) (ce : cil_expr) (ke : clight_expr)
  : validation_result unit :=
  match ce, ke with
  | CEBitfield _ fid _, _ =>
      VErr (BitfieldUnsupported fid)
  | CESideEffectHazard c _, _ =>
      VErr (EvalOrderSideEffectHazard c)
  | CECond _ _ _ _, _ =>
      VErr (ImplicitCastMismatch 3)
  | CEConstInt v1 t1, KEConstInt v2 t2 =>
      vbind (validate_type t1 t2) (fun _ =>
        if Z.eqb v1 v2 then VOk tt else VErr (TypeOrSignednessMismatch 2))
  | CEConstLong v1 t1, KEConstLong v2 t2 =>
      vbind (validate_type t1 t2) (fun _ =>
        if Z.eqb v1 v2 then VOk tt else VErr (TypeOrSignednessMismatch 3))
  | CEConstFloat32 b1 t1, KEConstFloat32 b2 t2 =>
      vbind (validate_type t1 t2) (fun _ =>
        if Z.eqb b1 b2 then VOk tt else VErr (FloatLiteralMismatch 1))
  | CEConstFloat64 b1 t1, KEConstFloat64 b2 t2 =>
      vbind (validate_type t1 t2) (fun _ =>
        if Z.eqb b1 b2 then VOk tt else VErr (FloatLiteralMismatch 2))
  | CEConstFloat32 _ _, _ | CEConstFloat64 _ _, _
  | _, KEConstFloat32 _ _ | _, KEConstFloat64 _ _ =>
      VErr (FloatLiteralMismatch 3)
  | CEVar id1 t1, KEVar id2 t2 =>
      if negb (Z.gtb id1 0 && Z.eqb id1 id2) then
        VErr (TypeOrSignednessMismatch 4)
      else
        validate_type t1 t2
  | CETemp cid t1, KETemp kid t2 =>
      if negb (tm_match tm cid kid) then
        VErr (ControlFlowMismatch 4)
      else
        validate_type t1 t2
  | CEDeref e1 t1, KEDeref e2 t2 =>
      vbind (validate_type t1 t2) (fun _ => validate_expr tm e1 e2)
  | CEAddrof e1 t1, KEAddrof e2 t2 =>
      vbind (validate_type t1 t2) (fun _ => validate_expr tm e1 e2)
  | CEUnop op1 e1 t1, KEUnop op2 e2 t2 =>
      if negb (bunop_eqb op1 op2) then
        VErr (TypeOrSignednessMismatch 5)
      else
        vbind (validate_type t1 t2) (fun _ => validate_expr tm e1 e2)
  | CEBinop op1 a1 b1 t1, KEBinop op2 a2 b2 t2 =>
      if negb (bbinop_eqb op1 op2) then
        VErr (TypeOrSignednessMismatch 6)
      else
        vbind (validate_type t1 t2) (fun _ =>
        vbind (validate_expr tm a1 a2) (fun _ =>
          validate_expr tm b1 b2))
  | CECast e1 t1, KECast e2 t2 =>
      vbind (validate_cast_type t1 t2) (fun _ => validate_expr tm e1 e2)
  | CECast _ _, _ | _, KECast _ _ =>
      VErr (ImplicitCastMismatch 2)
  | CEField e1 f1 t1, KEField e2 f2 t2 =>
      if negb (Z.gtb f1 0 && Z.eqb f1 f2) then
        VErr (TypeOrSignednessMismatch 7)
      else
        vbind (validate_type t1 t2) (fun _ => validate_expr tm e1 e2)
  | CESizeof a1 t1, KESizeof a2 t2 =>
      vbind (validate_type a1 a2) (fun _ => validate_type t1 t2)
  | CEAlignof a1 t1, KEAlignof a2 t2 =>
      vbind (validate_type a1 a2) (fun _ => validate_type t1 t2)
  | _, _ =>
      VErr (TypeOrSignednessMismatch 8)
  end.

Fixpoint validate_expr_list (tm : temp_map) (ces : list cil_expr) (kes : list clight_expr)
  : validation_result unit :=
  match ces, kes with
  | nil, nil => VOk tt
  | c :: ct, k :: kt =>
      vbind (validate_expr tm c k) (fun _ => validate_expr_list tm ct kt)
  | _, _ => VErr (TypeOrSignednessMismatch 9)
  end.

Definition validate_lval (tm : temp_map) (lv : cil_lval) (ke : clight_expr)
  : validation_result unit :=
  match lv with
  | CLBitfield _ fid _ => VErr (BitfieldUnsupported fid)
  | _ => validate_expr tm (cil_lval_to_expr lv) ke
  end.

(* ========================================================================= *)
(* 3. Statement validator (with SimplExpr flattening and volatile checks)    *)
(* ========================================================================= *)

Fixpoint validate_stmt_core (tm : temp_map) (cs : cil_stmt) (ks : clight_stmt)
  {struct cs} : validation_result temp_map :=
  match cs, ks with
  | CSAsm c, _ | _, KSAsm c =>
      VErr (UnsupportedAsmOrGnuExt c)
  | CSGnuExt c, _ =>
      VErr (UnsupportedAsmOrGnuExt c)
  | CSGoto l, _ | _, KSGoto l =>
      VErr (ControlFlowMismatch l)
  | CSSkip, KSSkip =>
      VOk tm
  | CSAssign lv rhs, KSAssign lhs' rhs' =>
      if btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs') then
        VErr (VolatileMismatch 3)
      else
        vbind (validate_lval tm lv lhs') (fun _ =>
        vbind (validate_expr tm rhs rhs') (fun _ => VOk tm))
  | CSAssign lv rhs, KSSeq (KSSet kid sub) (KSAssign lhs' rhs') =>
      (* SimplExpr temporary-binding flattening: t = sub; lhs' = rhs'[t] *)
      if btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs') then
        VErr (VolatileMismatch 3)
      else if negb (Z.gtb kid 0 && tm_clight_free tm kid &&
                    negb (expr_has_clight_temp kid sub) &&
                    negb (expr_has_clight_temp kid lhs') &&
                    expr_has_clight_temp kid rhs') then
        VErr (ControlFlowMismatch 5)
      else
        vbind (validate_lval tm lv lhs') (fun _ =>
        vbind (validate_expr tm rhs (inline_clight_temp kid sub rhs')) (fun _ =>
          VOk tm))
  | CSAssign _ _, KSVolatileStore _ _ _ | CSVolatileStore _ _ _, KSAssign _ _ =>
      VErr (VolatileMismatch 4)
  | CSSetTemp cid rhs, KSSet kid rhs' =>
      vbind (validate_expr tm rhs rhs') (fun _ => tm_bind tm cid kid)
  | CSCall ret1 fn1 args1, KSCall ret2 fn2 args2 =>
      vbind (validate_expr tm fn1 fn2) (fun _ =>
      vbind (validate_expr_list tm args1 args2) (fun _ =>
        match ret1, ret2 with
        | None, None => VOk tm
        | Some cid, Some kid => tm_bind tm cid kid
        | _, _ => VErr (ControlFlowMismatch 6)
        end))
  | CSVolatileLoad r1 a1 t1, KSVolatileLoad r2 a2 t2 =>
      if negb (btype_eqb t1 t2) then
        VErr (VolatileMismatch 5)
      else
        vbind (validate_expr tm a1 a2) (fun _ => tm_bind tm r1 r2)
  | CSVolatileStore a1 v1 t1, KSVolatileStore a2 v2 t2 =>
      if negb (btype_eqb t1 t2) then
        VErr (VolatileMismatch 6)
      else
        vbind (validate_expr tm a1 a2) (fun _ =>
        vbind (validate_expr tm v1 v2) (fun _ => VOk tm))
  | CSVolatileLoad _ _ _, _ | _, KSVolatileLoad _ _ _
  | CSVolatileStore _ _ _, _ | _, KSVolatileStore _ _ _ =>
      VErr (VolatileMismatch 7)
  | CSSeq s1 s2, KSSeq k1 k2 =>
      vbind (validate_stmt_core tm s1 k1) (fun tm1 => validate_stmt_core tm1 s2 k2)
  | CSIf c1 t1 f1, KSIf c2 t2 f2 =>
      vbind (validate_expr tm c1 c2) (fun _ =>
      vbind (validate_stmt_core tm t1 t2) (fun tm1 =>
      vbind (validate_stmt_core tm f1 f2) (fun tm2 =>
        VOk (tm_intersect tm1 tm2))))
  | CSLoop b1 i1, KSLoop b2 i2 =>
      vbind (validate_stmt_core tm b1 b2) (fun _ =>
      vbind (validate_stmt_core tm i1 i2) (fun _ => VOk tm))
  | CSSwitch c1 cases1, KSSwitch c2 cases2 =>
      vbind (validate_expr tm c1 c2) (fun _ =>
        (fix val_cases l1 l2 :=
           match l1, l2 with
           | nil, nil => VOk tm
           | (k1, b1) :: tl1, (k2, b2) :: tl2 =>
               let key_ok :=
                 match k1, k2 with
                 | None, None => true
                 | Some z1, Some z2 => Z.eqb z1 z2
                 | _, _ => false
                 end in
               if negb key_ok then VErr (ControlFlowMismatch 7)
               else vbind (validate_stmt_core tm b1 b2) (fun _ => val_cases tl1 tl2)
           | _, _ => VErr (ControlFlowMismatch 8)
           end) cases1 cases2)
  | CSBreak, KSBreak =>
      VOk tm
  | CSContinue, KSContinue =>
      VOk tm
  | CSReturn None, KSReturn None =>
      VOk tm
  | CSReturn (Some e1), KSReturn (Some e2) =>
      vbind (validate_expr tm e1 e2) (fun _ => VOk tm)
  | CSReturn (Some e1), KSSeq (KSSet kid sub) (KSReturn (Some e2)) =>
      if negb (Z.gtb kid 0 && tm_clight_free tm kid &&
               negb (expr_has_clight_temp kid sub) &&
               expr_has_clight_temp kid e2) then
        VErr (ControlFlowMismatch 9)
      else
        vbind (validate_expr tm e1 (inline_clight_temp kid sub e2)) (fun _ => VOk tm)
  | _, _ =>
      VErr (ControlFlowMismatch 10)
  end.

Definition validate_stmt (tm : temp_map) (cs : cil_stmt) (ks : clight_stmt)
  : validation_result temp_map :=
  validate_stmt_core tm (norm_reassoc_cil cs) (norm_reassoc_clight ks).

(* ========================================================================= *)
(* 4. Globals, Tier A initializers/string literals, functions, and programs  *)
(* ========================================================================= *)

Fixpoint validate_var_list (vs1 vs2 : list (Z * btype)) : validation_result unit :=
  match vs1, vs2 with
  | nil, nil => VOk tt
  | (id1, t1) :: tl1, (id2, t2) :: tl2 =>
      if negb (Z.gtb id1 0 && Z.eqb id1 id2) then
        VErr (TypeOrSignednessMismatch 10)
      else
        vbind (validate_type t1 t2) (fun _ =>
          if negb (btype_complete_object t1) then
            VErr (TypeOrSignednessMismatch 12)
          else
            validate_var_list tl1 tl2)
  | _, _ => VErr (TypeOrSignednessMismatch 11)
  end.

Definition check_init_datum_wf (ptr64 : bool) (d : init_datum) : validation_result unit :=
  match d with
  | IDAddrof sym ofs =>
      if negb (Z.gtb sym 0) then VErr (GlobalInitMismatch 11)
      else if negb (Z.leb 0 ofs) then VErr (GlobalInitMismatch 12)
      else if negb (Z.leb ofs (ptr_max_unsigned ptr64)) then VErr (GlobalInitMismatch 13)
      else VOk tt
  | IDSpace n =>
      if negb (Z.geb n 0) then VErr (GlobalInitMismatch 14) else VOk tt
  | _ =>
      if init_datum_wf ptr64 d then VOk tt else VErr (GlobalInitMismatch 15)
  end.

Definition validate_init_datum (ptr64 : bool) (d1 d2 : init_datum) : validation_result unit :=
  vbind (check_init_datum_wf ptr64 d1) (fun _ =>
  vbind (check_init_datum_wf ptr64 d2) (fun _ =>
    if init_datum_eqb d1 d2 then VOk tt
    else VErr (GlobalInitMismatch 3))).

Fixpoint validate_init_list (ptr64 : bool) (l1 l2 : list init_datum) : validation_result unit :=
  match l1, l2 with
  | nil, nil => VOk tt
  | d1 :: t1, d2 :: t2 =>
      vbind (validate_init_datum ptr64 d1 d2) (fun _ => validate_init_list ptr64 t1 t2)
  | _, _ => VErr (GlobalInitMismatch 3)
  end.

Fixpoint btype_comp_kinds_ok (ce : list comp_desc) (t : btype) : bool :=
  match t with
  | BTarray elem _ _ => btype_comp_kinds_ok ce elem
  | BTstruct cid _ =>
      match lookup_comp ce cid with
      | Some c => cd_is_struct c
      | None => false
      end
  | BTunion cid _ =>
      match lookup_comp ce cid with
      | Some c => negb (cd_is_struct c)
      | None => false
      end
  | _ => true
  end.

Fixpoint validate_fields_complete (fs : list field_desc) : validation_result unit :=
  match fs with
  | nil => VOk tt
  | f :: tl =>
      if negb (btype_complete_object (fd_type f)) then
        VErr (TypeOrSignednessMismatch 13)
      else
        validate_fields_complete tl
  end.

Definition btype_fam_ok (t : btype) : bool :=
  match t with
  | BTarray elem 0 false => btype_complete_object elem
  | _ => false
  end.

Fixpoint validate_fields_complete_fam_tail (is_struct : bool) (fs : list field_desc)
  : validation_result unit :=
  match fs with
  | nil => VOk tt
  | f :: nil =>
      if btype_complete_object (fd_type f) || (is_struct && btype_fam_ok (fd_type f)) then
        VOk tt
      else
        VErr (TypeOrSignednessMismatch 13)
  | f :: tl =>
      if negb (btype_complete_object (fd_type f)) then
        VErr (TypeOrSignednessMismatch 13)
      else
        validate_fields_complete_fam_tail is_struct tl
  end.

Definition validate_comp_fields_complete (c : comp_desc) : validation_result unit :=
  match cd_fields c with
  | nil => VOk tt
  | f :: tl =>
      if negb (btype_complete_object (fd_type f)) then
        VErr (TypeOrSignednessMismatch 13)
      else
        validate_fields_complete_fam_tail (cd_is_struct c) tl
  end.

Fixpoint validate_composites_complete (ce : list comp_desc) : validation_result unit :=
  match ce with
  | nil => VOk tt
  | c :: tl =>
      vbind (validate_comp_fields_complete c) (fun _ =>
        validate_composites_complete tl)
  end.

Definition validate_global (g1 g2 : global_var_desc) : validation_result unit :=
  if negb (Z.gtb (gv_id g1) 0 && Z.eqb (gv_id g1) (gv_id g2)) then
    VErr (GlobalInitMismatch 1)
  else if negb (Bool.eqb (gv_volatile g1) (gv_volatile g2)) then
    VErr (VolatileMismatch 8)
  else if negb (Bool.eqb (gv_readonly g1) (gv_readonly g2)) then
    VErr (GlobalInitMismatch 2)
  else
    vbind (validate_type (gv_type g1) (gv_type g2)) (fun _ =>
      match gv_init g1, gv_init g2 with
      | nil, nil =>
          if btype_complete_object (gv_type g1) || btype_is_incomplete_array (gv_type g1) then
            VOk tt
          else
            VErr (GlobalInitMismatch 30)
      | _ :: _, _ :: _ =>
          if negb (btype_complete_object (gv_type g1)) then
            VErr (GlobalInitMismatch 31)
          else
            validate_init_list true (gv_init g1) (gv_init g2)
      | _, _ =>
          VErr (GlobalInitMismatch 3)
      end).

Fixpoint validate_globals (gs1 gs2 : list global_var_desc) : validation_result unit :=
  match gs1, gs2 with
  | nil, nil => VOk tt
  | g1 :: tl1, g2 :: tl2 =>
      vbind (validate_global g1 g2) (fun _ => validate_globals tl1 tl2)
  | _, _ => VErr (GlobalInitMismatch 4)
  end.

Definition validate_global_checked (ptr64 : bool) (md : cil_machdep)
  (ce : list comp_desc) (g1 g2 : global_var_desc) : validation_result unit :=
  if negb (Z.gtb (gv_id g1) 0 && Z.eqb (gv_id g1) (gv_id g2)) then
    VErr (GlobalInitMismatch 1)
  else if negb (Bool.eqb (gv_volatile g1) (gv_volatile g2)) then
    VErr (VolatileMismatch 8)
  else if negb (Bool.eqb (gv_readonly g1) (gv_readonly g2)) then
    VErr (GlobalInitMismatch 2)
  else
    vbind (validate_type (gv_type g1) (gv_type g2)) (fun _ =>
      match gv_init g1, gv_init g2 with
      | nil, nil =>
          if btype_complete_object (gv_type g1) || btype_is_incomplete_array (gv_type g1) then
            VOk tt
          else
            VErr (GlobalInitMismatch 30)
      | _ :: _, _ :: _ =>
          if negb (btype_complete_object (gv_type g1)) then
            VErr (GlobalInitMismatch 31)
          else if negb (btype_comp_kinds_ok ce (gv_type g1)) then
            VErr (GlobalInitMismatch 32)
          else
            vbind (validate_init_list ptr64 (gv_init g1) (gv_init g2)) (fun _ =>
              let expected_sz := cil_sizeof_type md ce (gv_type g1) in
              if negb (Z.gtb expected_sz 0) then
                VErr (GlobalInitMismatch 33)
              else if negb (Z.eqb (init_list_size ptr64 (gv_init g1)) expected_sz) then
                VErr (GlobalInitMismatch 34)
              else
                VOk tt)
      | _, _ =>
          VErr (GlobalInitMismatch 3)
      end).

Fixpoint validate_globals_checked (ptr64 : bool) (md : cil_machdep)
  (ce : list comp_desc) (gs1 gs2 : list global_var_desc) : validation_result unit :=
  match gs1, gs2 with
  | nil, nil => VOk tt
  | g1 :: tl1, g2 :: tl2 =>
      vbind (validate_global_checked ptr64 md ce g1 g2)
        (fun _ => validate_globals_checked ptr64 md ce tl1 tl2)
  | _, _ => VErr (GlobalInitMismatch 4)
  end.

Definition validate_extern_array_decl (g1 g2 : global_var_desc) : validation_result unit :=
  if negb (Z.gtb (gv_id g1) 0 && Z.eqb (gv_id g1) (gv_id g2)) then
    VErr (GlobalInitMismatch 1)
  else if negb (Bool.eqb (gv_volatile g1) (gv_volatile g2)) then
    VErr (VolatileMismatch 8)
  else if negb (Bool.eqb (gv_readonly g1) (gv_readonly g2)) then
    VErr (GlobalInitMismatch 2)
  else
    vbind (validate_type (gv_type g1) (gv_type g2)) (fun _ =>
      if negb (btype_is_incomplete_array (gv_type g1)) then
        VErr (GlobalInitMismatch 30)
      else
        match gv_init g1, gv_init g2 with
        | nil, nil => VOk tt
        | _, _ => VErr (GlobalInitMismatch 31)
        end).

Definition validate_union_global (ptr64 : bool) (md : cil_machdep)
  (ce : list comp_desc) (g1 g2 : global_var_desc) : validation_result unit :=
  match gv_type g1, gv_init g1 with
  | BTunion _ _, _ :: _ =>
      validate_global_checked ptr64 md ce g1 g2
  | BTunion _ _, nil =>
      VErr (GlobalInitMismatch 35)
  | _, _ =>
      VErr (TypeOrSignednessMismatch 14)
  end.

Definition validate_strlit_global (g1 g2 : global_var_desc) : validation_result unit :=
  if negb (Z.gtb (gv_id g1) 0 && Z.eqb (gv_id g1) (gv_id g2)) then
    VErr (GlobalInitMismatch 1)
  else if gv_volatile g1 || gv_volatile g2 then
    VErr (VolatileMismatch 8)
  else if negb (gv_readonly g1 && gv_readonly g2) then
    VErr (GlobalInitMismatch 20)
  else
    vbind (validate_type (gv_type g1) (gv_type g2)) (fun _ =>
      match gv_type g1 with
      | BTarray (BTint BI8 sg false) len false =>
          if negb (Z.geb len 1) then
            VErr (GlobalInitMismatch 21)
          else
            match strlit_bytes_of_init (gv_init g1) with
            | None => VErr (GlobalInitMismatch 23)
            | Some bs1 =>
                if negb (Z.eqb (Z.of_nat (length bs1)) len) then
                  VErr (GlobalInitMismatch 21)
                else if negb (forallb (byte_in_char_range sg) bs1) then
                  VErr (GlobalInitMismatch 24)
                else if negb (last_byte_is_zero bs1) then
                  VErr (GlobalInitMismatch 22)
                else if negb (init_list_eqb (gv_init g1) (gv_init g2)) then
                  VErr (GlobalInitMismatch 23)
                else
                  VOk tt
            end
      | _ => VErr (TypeOrSignednessMismatch 20)
      end).

Definition validate_strlit (s1 s2 : strlit_desc) : validation_result unit :=
  if sl_is_wide s1 || sl_is_wide s2 then
    VErr (TypeOrSignednessMismatch 21)
  else
    validate_strlit_global (strlit_to_global s1) (strlit_to_global s2).

Fixpoint validate_strlit_list (ss1 ss2 : list strlit_desc) : validation_result unit :=
  match ss1, ss2 with
  | nil, nil => VOk tt
  | s1 :: t1, s2 :: t2 =>
      vbind (validate_strlit s1 s2) (fun _ => validate_strlit_list t1 t2)
  | _, _ => VErr (GlobalInitMismatch 25)
  end.

Definition validate_function (cf : cil_function) (kf : clight_function)
  : validation_result unit :=
  if negb (Z.gtb (cf_id cf) 0 && Z.eqb (cf_id cf) (kf_id kf)) then
    VErr (ControlFlowMismatch 11)
  else
    vbind (validate_type (cf_return cf) (kf_return kf)) (fun _ =>
      if negb (btype_return_ok (cf_return cf)) then
        VErr (TypeOrSignednessMismatch 15)
      else
        vbind (validate_var_list (cf_params cf) (kf_params kf)) (fun _ =>
        vbind (validate_var_list (cf_vars cf) (kf_vars kf)) (fun _ =>
        vbind (validate_stmt_core nil
                 (norm_cil_body (cf_return cf) (cf_body cf))
                 (norm_clight_body (kf_body kf)))
          (fun _ => VOk tt)))).

Fixpoint validate_functions (fs1 : list cil_function) (fs2 : list clight_function)
  : validation_result unit :=
  match fs1, fs2 with
  | nil, nil => VOk tt
  | f1 :: tl1, f2 :: tl2 =>
      vbind (validate_function f1 f2) (fun _ => validate_functions tl1 tl2)
  | _, _ => VErr (ControlFlowMismatch 12)
  end.

Definition validate_program (cp : cil_program) (kp : clight_program)
  : validation_result unit :=
  vbind (check_machdep (cp_machdep cp) (kp_target kp)) (fun _ =>
  vbind (check_composite_env_list (cp_composites cp) (kp_composites kp)) (fun _ =>
  vbind (validate_composites_complete (cp_composites cp)) (fun _ =>
  vbind (validate_globals_checked (cc_ptr64 (kp_target kp)) (cp_machdep cp)
           (cp_composites cp) (cp_globals cp) (kp_globals kp)) (fun _ =>
  vbind (validate_functions (cp_functions cp) (kp_functions kp)) (fun _ =>
    if Z.gtb (cp_main cp) 0 && Z.eqb (cp_main cp) (kp_main kp) then
      VOk tt
    else
      VErr (ControlFlowMismatch 13)))))).

(* ========================================================================= *)
(* 5. Structural properties of the validators                                *)
(* ========================================================================= *)

Theorem validate_type_eq : forall t1 t2,
  validate_type t1 t2 = VOk tt -> t1 = t2.
Proof.
  intros t1 t2 H. unfold validate_type in H.
  destruct (btype_eqb t1 t2) eqn:E.
  - apply btype_eqb_eq in E. exact E.
  - destruct (btype_eqb (btype_strip_volatile t1) (btype_strip_volatile t2)); discriminate.
Qed.

Theorem validate_cast_type_eq : forall t1 t2,
  validate_cast_type t1 t2 = VOk tt -> t1 = t2.
Proof.
  intros t1 t2 H. unfold validate_cast_type in H.
  destruct (btype_eqb t1 t2) eqn:E.
  - apply btype_eqb_eq in E. exact E.
  - destruct (btype_eqb (btype_strip_volatile t1) (btype_strip_volatile t2)); discriminate.
Qed.

Theorem validate_type_refl : forall t,
  validate_type t t = VOk tt.
Proof.
  intro t. unfold validate_type. rewrite btype_eqb_refl. reflexivity.
Qed.

Theorem validate_expr_typeof : forall tm ce ke,
  validate_expr tm ce ke = VOk tt ->
  cil_typeof ce = clight_typeof ke.
Proof.
  induction ce; destruct ke; simpl; intro H; try discriminate;
    try (destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate];
         apply validate_type_eq in Et; exact Et).
  - destruct (Z.gtb id 0 && Z.eqb id id0); [|discriminate].
    apply validate_type_eq in H. exact H.
  - destruct (tm_match tm tid tid0); [|discriminate].
    apply validate_type_eq in H. exact H.
  - destruct (bunop_eqb op op0); [|discriminate].
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    apply validate_type_eq in Et. exact Et.
  - destruct (bbinop_eqb op op0); [|discriminate].
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    apply validate_type_eq in Et. exact Et.
  - destruct (validate_cast_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    apply validate_cast_type_eq in Et. exact Et.
  - destruct (Z.gtb fid 0 && Z.eqb fid fid0); [|discriminate].
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    apply validate_type_eq in Et. exact Et.
  - destruct (validate_type arg_ty arg_ty0) as [[]|] eqn:Ea; [|discriminate].
    apply validate_type_eq in H. exact H.
  - destruct (validate_type arg_ty arg_ty0) as [[]|] eqn:Ea; [|discriminate].
    apply validate_type_eq in H. exact H.
Qed.

Theorem tm_match_spec : forall tm cid kid,
  tm_match tm cid kid = true ->
  tm_lookup_cil tm cid = Some kid /\ tm_lookup_clight tm kid = Some cid.
Proof.
  intros tm cid kid H. unfold tm_match in H.
  destruct (tm_lookup_cil tm cid) as [k'|] eqn:E1; [|discriminate].
  destruct (tm_lookup_clight tm kid) as [c'|] eqn:E2; [|discriminate].
  apply andb_true_iff in H. destruct H as [Hk Hc].
  apply Z.eqb_eq in Hk. apply Z.eqb_eq in Hc. subst. split; reflexivity.
Qed.

Theorem check_init_datum_wf_true : forall ptr64 d,
  check_init_datum_wf ptr64 d = VOk tt -> init_datum_wf ptr64 d = true.
Proof.
  intros ptr64 d H.
  destruct d as [v | v | v | v | b | b | n | sym ofs];
    unfold check_init_datum_wf in H; simpl in *.
  - destruct (Z.leb (-128) v && Z.leb v 255); [reflexivity | discriminate].
  - destruct (Z.leb (-32768) v && Z.leb v 65535); [reflexivity | discriminate].
  - destruct (Z.leb (-2147483648) v && Z.leb v 4294967295); [reflexivity | discriminate].
  - destruct (Z.leb (-9223372036854775808) v && Z.leb v 18446744073709551615); [reflexivity | discriminate].
  - destruct (Z.leb 0 b && Z.leb b 4294967295); [reflexivity | discriminate].
  - destruct (Z.leb 0 b && Z.leb b 18446744073709551615); [reflexivity | discriminate].
  - destruct (Z.geb n 0); [reflexivity | discriminate].
  - destruct (Z.gtb sym 0); [|discriminate].
    destruct (Z.leb 0 ofs); [|discriminate].
    destruct (Z.leb ofs (ptr_max_unsigned ptr64)); [reflexivity | discriminate].
Qed.

Theorem validate_init_datum_eq : forall ptr64 d1 d2,
  validate_init_datum ptr64 d1 d2 = VOk tt ->
  d1 = d2 /\ init_datum_wf ptr64 d1 = true.
Proof.
  intros ptr64 d1 d2 H. unfold validate_init_datum in H.
  destruct (check_init_datum_wf ptr64 d1) as [[]|] eqn:Hwf1; [|discriminate].
  destruct (check_init_datum_wf ptr64 d2) as [[]|] eqn:Hwf2; [|discriminate].
  destruct (init_datum_eqb d1 d2) eqn:Heq; [|discriminate].
  split.
  - apply init_datum_eqb_eq. exact Heq.
  - apply check_init_datum_wf_true. exact Hwf1.
Qed.

Theorem validate_init_list_eq : forall ptr64 l1 l2,
  validate_init_list ptr64 l1 l2 = VOk tt ->
  l1 = l2 /\ init_list_wf ptr64 l1 = true.
Proof.
  intros ptr64.
  induction l1 as [|d1 t1 IH]; destruct l2 as [|d2 t2]; simpl; intro H;
    try (split; reflexivity); try discriminate.
  destruct (validate_init_datum ptr64 d1 d2) as [[]|] eqn:Hd; [|discriminate].
  apply validate_init_datum_eq in Hd. destruct Hd as [Heq Hwf].
  apply IH in H. destruct H as [Ht Hwft].
  subst. split; [reflexivity|].
  unfold init_list_wf in *. simpl. rewrite Hwf, Hwft. reflexivity.
Qed.

Theorem validate_global_eq : forall g1 g2,
  validate_global g1 g2 = VOk tt -> g1 = g2.
Proof.
  intros [id1 t1 ro1 v1 in1] [id2 t2 ro2 v2 in2] H.
  unfold validate_global in H; simpl in H.
  destruct (Z.gtb id1 0 && Z.eqb id1 id2) eqn:Eid; [|discriminate].
  destruct (Bool.eqb v1 v2) eqn:Ev; [|discriminate].
  destruct (Bool.eqb ro1 ro2) eqn:Ero; [|discriminate].
  destruct (validate_type t1 t2) as [[]|] eqn:Et; [|discriminate].
  apply andb_true_iff in Eid; destruct Eid as [_ Eid]; apply Z.eqb_eq in Eid.
  apply Bool.eqb_prop in Ev. apply Bool.eqb_prop in Ero.
  apply validate_type_eq in Et.
  destruct in1 as [|d1 r1]; destruct in2 as [|d2 r2]; simpl in H; try discriminate.
  - subst. reflexivity.
  - destruct (btype_complete_object t1); [|discriminate].
    destruct (validate_init_datum true d1 d2) as [[]|] eqn:Hd; [|discriminate].
    apply validate_init_datum_eq in Hd. destruct Hd as [Heq _].
    apply validate_init_list_eq in H. destruct H as [Ht _].
    subst. reflexivity.
Qed.

Theorem validate_global_checked_eq : forall ptr64 md ce g1 g2,
  validate_global_checked ptr64 md ce g1 g2 = VOk tt -> g1 = g2.
Proof.
  intros ptr64 md ce [id1 t1 ro1 v1 in1] [id2 t2 ro2 v2 in2] H.
  unfold validate_global_checked in H; simpl in H.
  destruct (Z.gtb id1 0 && Z.eqb id1 id2) eqn:Eid; [|discriminate].
  destruct (Bool.eqb v1 v2) eqn:Ev; [|discriminate].
  destruct (Bool.eqb ro1 ro2) eqn:Ero; [|discriminate].
  destruct (validate_type t1 t2) as [[]|] eqn:Et; [|discriminate].
  apply andb_true_iff in Eid; destruct Eid as [_ Eid]; apply Z.eqb_eq in Eid.
  apply Bool.eqb_prop in Ev. apply Bool.eqb_prop in Ero.
  apply validate_type_eq in Et.
  destruct in1 as [|d1 r1]; destruct in2 as [|d2 r2]; simpl in H; try discriminate.
  - subst. reflexivity.
  - destruct (btype_complete_object t1); [|discriminate].
    destruct (btype_comp_kinds_ok ce t1); [|discriminate].
    destruct (validate_init_datum ptr64 d1 d2) as [[]|] eqn:Hd; [|discriminate].
    destruct (validate_init_list ptr64 r1 r2) as [[]|] eqn:Hr; [|discriminate].
    apply validate_init_datum_eq in Hd. destruct Hd as [Heq _].
    apply validate_init_list_eq in Hr. destruct Hr as [Ht _].
    subst. reflexivity.
Qed.

Theorem validate_extern_array_decl_eq : forall g1 g2,
  validate_extern_array_decl g1 g2 = VOk tt -> g1 = g2.
Proof.
  intros [id1 t1 ro1 v1 in1] [id2 t2 ro2 v2 in2] H.
  unfold validate_extern_array_decl in H; simpl in H.
  destruct (Z.gtb id1 0 && Z.eqb id1 id2) eqn:Eid; [|discriminate].
  destruct (Bool.eqb v1 v2) eqn:Ev; [|discriminate].
  destruct (Bool.eqb ro1 ro2) eqn:Ero; [|discriminate].
  destruct (validate_type t1 t2) as [[]|] eqn:Et; [|discriminate].
  destruct (btype_is_incomplete_array t1); [|discriminate].
  destruct in1, in2; try discriminate.
  apply andb_true_iff in Eid; destruct Eid as [_ Eid]; apply Z.eqb_eq in Eid.
  apply Bool.eqb_prop in Ev. apply Bool.eqb_prop in Ero.
  apply validate_type_eq in Et. subst. reflexivity.
Qed.

Theorem validate_union_global_eq : forall ptr64 md ce g1 g2,
  validate_union_global ptr64 md ce g1 g2 = VOk tt -> g1 = g2.
Proof.
  intros ptr64 md ce g1 g2 H.
  unfold validate_union_global in H.
  destruct (gv_type g1); try discriminate.
  destruct (gv_init g1); try discriminate.
  eapply validate_global_checked_eq; exact H.
Qed.

Theorem validate_strlit_global_eq : forall g1 g2,
  validate_strlit_global g1 g2 = VOk tt -> g1 = g2.
Proof.
  intros [id1 t1 ro1 v1 in1] [id2 t2 ro2 v2 in2] H.
  unfold validate_strlit_global in H; simpl in H.
  destruct (Z.gtb id1 0 && Z.eqb id1 id2) eqn:Eid; [|discriminate].
  destruct v1; [discriminate|]. destruct v2; [discriminate|].
  destruct ro1; [|discriminate]. destruct ro2; [|discriminate].
  destruct (validate_type t1 t2) as [[]|] eqn:Et; [|discriminate].
  destruct t1 as [| | | | | elem len vol_arr | | |]; try discriminate.
  destruct elem as [| sz sg vol_ch | | | | | | |]; try discriminate.
  destruct sz; try discriminate.
  destruct vol_ch; [discriminate|].
  destruct vol_arr; [discriminate|].
  destruct (Z.geb len 1); [|discriminate].
  destruct (strlit_bytes_of_init in1) as [bs1|]; [|discriminate].
  destruct (Z.eqb (Z.of_nat (length bs1)) len); [|discriminate].
  destruct (forallb (byte_in_char_range sg) bs1); [|discriminate].
  destruct (last_byte_is_zero bs1); [|discriminate].
  destruct (init_list_eqb in1 in2) eqn:Ein; [|discriminate].
  apply andb_true_iff in Eid; destruct Eid as [_ Eid]; apply Z.eqb_eq in Eid.
  apply validate_type_eq in Et. apply init_list_eqb_eq in Ein.
  subst. reflexivity.
Qed.

Theorem validate_strlit_eq : forall s1 s2,
  validate_strlit s1 s2 = VOk tt -> s1 = s2.
Proof.
  intros [id1 cs1 bs1 ro1 vo1 w1] [id2 cs2 bs2 ro2 vo2 w2] H.
  unfold validate_strlit in H; simpl in H.
  destruct w1; [discriminate|]. destruct w2; [discriminate|].
  apply validate_strlit_global_eq in H.
  unfold strlit_to_global, strlit_btype, strlit_init in H; simpl in H.
  inversion H as [[Hid Hsg Hlen Hvo1 Hro Hvo2 Hin]].
  assert (Hcs : cs1 = cs2).
  { destruct cs1, cs2; try reflexivity; discriminate. }
  assert (Hbs : bs1 = bs2).
  { pose proof (f_equal strlit_bytes_of_init Hin) as Hm.
    rewrite !strlit_bytes_of_init_map in Hm.
    inversion Hm; reflexivity. }
  subst. reflexivity.
Qed.

Theorem validate_var_list_eq : forall vs1 vs2,
  validate_var_list vs1 vs2 = VOk tt -> vs1 = vs2.
Proof.
  induction vs1 as [|[id1 t1] tl1 IH]; destruct vs2 as [|[id2 t2] tl2];
    simpl; intro H; try reflexivity; try discriminate.
  destruct (Z.gtb id1 0 && Z.eqb id1 id2) eqn:Eid; [|discriminate].
  destruct (validate_type t1 t2) as [[]|] eqn:Et; [|discriminate].
  destruct (btype_complete_object t1); [|discriminate].
  apply andb_true_iff in Eid; destruct Eid as [_ Eid]; apply Z.eqb_eq in Eid.
  apply validate_type_eq in Et. apply IH in H. subst. reflexivity.
Qed.

(* ========================================================================= *)
(* 6. Tier B Validators: Wide Strings, Indirect Calls, Struct By-Value/Ret,  *)
(*    and Structured Matching Labels/Gotos                                   *)
(* ========================================================================= *)

Definition validate_wstrlit_global (g1 g2 : global_var_desc) : validation_result unit :=
  if negb (Z.gtb (gv_id g1) 0 && Z.eqb (gv_id g1) (gv_id g2)) then
    VErr (GlobalInitMismatch 1)
  else if gv_volatile g1 || gv_volatile g2 then
    VErr (VolatileMismatch 8)
  else if negb (gv_readonly g1 && gv_readonly g2) then
    VErr (GlobalInitMismatch 20)
  else
    vbind (validate_type (gv_type g1) (gv_type g2)) (fun _ =>
      match gv_type g1 with
      | BTarray (BTint BI32 BSigned false) len false =>
          if negb (Z.geb len 1) then
            VErr (GlobalInitMismatch 21)
          else
            match wstrlit_words_of_init (gv_init g1) with
            | None => VErr (GlobalInitMismatch 23)
            | Some ws1 =>
                if negb (Z.eqb (Z.of_nat (length ws1)) len) then
                  VErr (GlobalInitMismatch 21)
                else if negb (forallb wchar_in_i32s_range ws1) then
                  VErr (GlobalInitMismatch 24)
                else if negb (last_byte_is_zero ws1) then
                  VErr (GlobalInitMismatch 22)
                else if negb (init_list_eqb (gv_init g1) (gv_init g2)) then
                  VErr (GlobalInitMismatch 23)
                else
                  VOk tt
            end
      | _ => VErr (TypeOrSignednessMismatch 20)
      end).

Theorem validate_wstrlit_global_eq : forall g1 g2,
  validate_wstrlit_global g1 g2 = VOk tt -> g1 = g2.
Proof.
  intros [id1 t1 ro1 v1 in1] [id2 t2 ro2 v2 in2] H.
  unfold validate_wstrlit_global in H; simpl in H.
  destruct (Z.gtb id1 0 && Z.eqb id1 id2) eqn:Eid; [|discriminate].
  destruct v1; [discriminate|]. destruct v2; [discriminate|].
  destruct ro1; [|discriminate]. destruct ro2; [|discriminate].
  destruct (validate_type t1 t2) as [[]|] eqn:Et; [|discriminate].
  destruct t1 as [| | | | | elem len vol_arr | | |]; try discriminate.
  destruct elem as [| sz sg vol_ch | | | | | | |]; try discriminate.
  destruct sz; try discriminate.
  destruct sg; try discriminate.
  destruct vol_ch; [discriminate|].
  destruct vol_arr; [discriminate|].
  destruct (Z.geb len 1); [|discriminate].
  destruct (wstrlit_words_of_init in1) as [ws1|]; [|discriminate].
  destruct (Z.eqb (Z.of_nat (length ws1)) len); [|discriminate].
  destruct (forallb wchar_in_i32s_range ws1); [|discriminate].
  destruct (last_byte_is_zero ws1); [|discriminate].
  destruct (init_list_eqb in1 in2) eqn:Ein; [|discriminate].
  apply andb_true_iff in Eid; destruct Eid as [_ Eid]; apply Z.eqb_eq in Eid.
  apply validate_type_eq in Et. apply init_list_eqb_eq in Ein.
  subst. reflexivity.
Qed.

Definition unwrap_fn_sig (t : btype) : option (list btype * btype) :=
  match t with
  | BTfunction pts ret => Some (pts, ret)
  | BTpointer (BTfunction pts ret) false => Some (pts, ret)
  | _ => None
  end.

Fixpoint validate_fn_param_types (ps1 ps2 : list btype) : validation_result unit :=
  match ps1, ps2 with
  | nil, nil => VOk tt
  | t1 :: tl1, t2 :: tl2 =>
      vbind (validate_type t1 t2) (fun _ =>
        if negb (btype_complete_object t1) then
          VErr (TypeOrSignednessMismatch 24)
        else
          validate_fn_param_types tl1 tl2)
  | _, _ => VErr (TypeOrSignednessMismatch 23)
  end.

Lemma validate_fn_param_types_eq : forall ps1 ps2,
  validate_fn_param_types ps1 ps2 = VOk tt ->
  ps1 = ps2 /\ Forall (fun t => btype_complete_object t = true) ps1.
Proof.
  induction ps1 as [|t1 tl1 IH]; destruct ps2 as [|t2 tl2]; simpl; intro H; try discriminate.
  - split; [reflexivity | constructor].
  - destruct (validate_type t1 t2) as [[]|] eqn:Et; [|discriminate].
    destruct (btype_complete_object t1) eqn:Hc; [|discriminate].
    apply validate_type_eq in Et; subst t2.
    destruct (IH tl2 H) as [Heq Hfa]; subst tl2; split; [reflexivity | constructor; assumption].
Qed.

Definition validate_indirect_call_sig (t_cil t_clight : btype) : validation_result unit :=
  match t_cil, t_clight with
  | BTpointer (BTfunction _ _) true, _ | _, BTpointer (BTfunction _ _) true =>
      VErr (VolatileMismatch 9)
  | _, _ =>
      match unwrap_fn_sig t_cil, unwrap_fn_sig t_clight with
      | Some (pts1, ret1), Some (pts2, ret2) =>
          vbind (validate_fn_param_types pts1 pts2) (fun _ =>
          vbind (validate_type ret1 ret2) (fun _ =>
            if negb (btype_return_ok ret1) then
              VErr (TypeOrSignednessMismatch 25)
            else
              VOk tt))
      | _, _ => VErr (TypeOrSignednessMismatch 22)
      end
  end.

Theorem validate_indirect_call_sig_eq : forall t1 t2,
  validate_indirect_call_sig t1 t2 = VOk tt ->
  exists pts ret,
    unwrap_fn_sig t1 = Some (pts, ret) /\
    unwrap_fn_sig t2 = Some (pts, ret) /\
    btype_return_ok ret = true /\
    Forall (fun t => btype_complete_object t = true) pts.
Proof.
  intros t1 t2 H; unfold validate_indirect_call_sig in H.
  destruct t1 as [| | | |p1 v1| | | |]; try (destruct p1, v1; try discriminate);
    destruct t2 as [| | | |p2 v2| | | |]; try (destruct p2, v2; try discriminate);
    simpl in H; try discriminate;
    match type of H with
    | vbind (validate_fn_param_types ?a1 ?a2) _ = VOk tt =>
        destruct (validate_fn_param_types a1 a2) as [[]|] eqn:Hp; [|discriminate];
        simpl in H;
        match type of H with
        | vbind (validate_type ?r1 ?r2) _ = VOk tt =>
            destruct (validate_type r1 r2) as [[]|] eqn:Hr; [|discriminate];
            simpl in H; destruct (btype_return_ok r1) eqn:Hok; [|discriminate];
            apply validate_fn_param_types_eq in Hp as [Hpeq Hpfa];
            apply validate_type_eq in Hr; subst;
            eexists _, _; repeat split; try reflexivity; assumption
        end
    end.
Qed.

Definition validate_struct_pass_param (ce_cil ce_clight : list comp_desc)
  (t_cil t_clight : btype) : validation_result unit :=
  match t_cil, t_clight with
  | BTstruct _ true, _ | _, BTstruct _ true =>
      VErr (VolatileMismatch 10)
  | _, _ =>
      vbind (validate_type t_cil t_clight) (fun _ =>
        match t_cil with
        | BTstruct cid false =>
            if negb (Z.gtb cid 0) then
              VErr (MachdepMismatch 20)
            else
              match lookup_comp ce_cil cid, lookup_comp ce_clight cid with
              | Some c1, Some c2 =>
                  if negb (cd_is_struct c1 && cd_is_struct c2) then
                    VErr (TypeOrSignednessMismatch 27)
                  else
                    vbind (check_composite_pair c1 c2) (fun _ =>
                    vbind (validate_fields_complete (cd_fields c1)) (fun _ =>
                      if negb (Z.gtb (cd_sizeof c1) 0 && Z.gtb (cd_alignof c1) 0) then
                        VErr (MachdepMismatch 22)
                      else if negb (forallb (fun f => negb (btype_volatile (fd_type f))) (cd_fields c1)) then
                        VErr (VolatileMismatch 11)
                      else
                        VOk tt))
              | _, _ => VErr (MachdepMismatch 21)
              end
        | _ => VErr (TypeOrSignednessMismatch 26)
        end)
  end.

Definition validate_struct_param_opt (ce_cil ce_clight : list comp_desc)
  (t : btype) : validation_result unit :=
  match t with
  | BTstruct _ true => VErr (VolatileMismatch 10)
  | BTstruct _ false =>
      match ce_cil, ce_clight with
      | nil, nil => VOk tt
      | _, _ => validate_struct_pass_param ce_cil ce_clight t t
      end
  | _ => VOk tt
  end.

Fixpoint validate_params_struct_byval (ce_cil ce_clight : list comp_desc)
  (ps : list (Z * btype)) : validation_result unit :=
  match ps with
  | nil => VOk tt
  | (_, t) :: tl =>
      vbind (validate_struct_param_opt ce_cil ce_clight t) (fun _ =>
        validate_params_struct_byval ce_cil ce_clight tl)
  end.

Fixpoint z_in_zlist_b (x : Z) (l : list Z) : bool :=
  match l with
  | nil => false
  | y :: tl => Z.eqb x y || z_in_zlist_b x tl
  end.

Fixpoint no_dup_z (l : list Z) : bool :=
  match l with
  | nil => true
  | x :: tl => Z.gtb x 0 && negb (z_in_zlist_b x tl) && no_dup_z tl
  end.

Fixpoint zlist_subset_b (l1 l2 : list Z) : bool :=
  match l1 with
  | nil => true
  | x :: tl => z_in_zlist_b x l2 && zlist_subset_b tl l2
  end.

Fixpoint collect_cil_labels (s : cil_stmt) : list Z :=
  match s with
  | CSSeq a b => collect_cil_labels a ++ collect_cil_labels b
  | CSIf _ t f => collect_cil_labels t ++ collect_cil_labels f
  | CSLoop b i => collect_cil_labels b ++ collect_cil_labels i
  | CSSwitch _ cs =>
      (fix go l := match l with nil => nil | (_, b) :: tl => collect_cil_labels b ++ go tl end) cs
  | CSLabel l b => l :: collect_cil_labels b
  | _ => nil
  end.

Fixpoint collect_clight_labels (s : clight_stmt) : list Z :=
  match s with
  | KSSeq a b => collect_clight_labels a ++ collect_clight_labels b
  | KSIf _ t f => collect_clight_labels t ++ collect_clight_labels f
  | KSLoop b i => collect_clight_labels b ++ collect_clight_labels i
  | KSSwitch _ cs =>
      (fix go l := match l with nil => nil | (_, b) :: tl => collect_clight_labels b ++ go tl end) cs
  | KSLabel l b => l :: collect_clight_labels b
  | _ => nil
  end.

Fixpoint collect_cil_gotos (s : cil_stmt) : list Z :=
  match s with
  | CSGoto l => [l]
  | CSSeq a b => collect_cil_gotos a ++ collect_cil_gotos b
  | CSIf _ t f => collect_cil_gotos t ++ collect_cil_gotos f
  | CSLoop b i => collect_cil_gotos b ++ collect_cil_gotos i
  | CSSwitch _ cs =>
      (fix go l := match l with nil => nil | (_, b) :: tl => collect_cil_gotos b ++ go tl end) cs
  | CSLabel _ b => collect_cil_gotos b
  | _ => nil
  end.

Fixpoint collect_clight_gotos (s : clight_stmt) : list Z :=
  match s with
  | KSGoto l => [l]
  | KSSeq a b => collect_clight_gotos a ++ collect_clight_gotos b
  | KSIf _ t f => collect_clight_gotos t ++ collect_clight_gotos f
  | KSLoop b i => collect_clight_gotos b ++ collect_clight_gotos i
  | KSSwitch _ cs =>
      (fix go l := match l with nil => nil | (_, b) :: tl => collect_clight_gotos b ++ go tl end) cs
  | KSLabel _ b => collect_clight_gotos b
  | _ => nil
  end.

Definition check_labels_ok (cs : cil_stmt) (ks : clight_stmt) : validation_result (list Z) :=
  let cl := collect_cil_labels cs in
  let kl := collect_clight_labels ks in
  let cg := collect_cil_gotos cs in
  let kg := collect_clight_gotos ks in
  if negb (no_dup_z cl && no_dup_z kl) then
    VErr (ControlFlowMismatch 20)
  else if negb (zlist_subset_b cl kl && zlist_subset_b kl cl) then
    VErr (ControlFlowMismatch 21)
  else if negb (zlist_subset_b cg cl && zlist_subset_b kg kl) then
    VErr (ControlFlowMismatch 22)
  else
    VOk cl.

Fixpoint split_sret_locals (cil_ids : list Z) (kvars : list (Z * btype))
  : list (Z * btype) * list (Z * btype) :=
  match kvars with
  | nil => (nil, nil)
  | (id, ty) :: tl =>
      let '(matched, extras) := split_sret_locals cil_ids tl in
      if z_in_zlist_b id cil_ids then ((id, ty) :: matched, extras)
      else (matched, (id, ty) :: extras)
  end.

Fixpoint lookup_sret_slot (slots : list (Z * btype)) (id : Z) : option btype :=
  match slots with
  | nil => None
  | (sid, ty) :: tl => if Z.eqb sid id then Some ty else lookup_sret_slot tl id
  end.

Fixpoint validate_sret_slots (ce_cil ce_clight : list comp_desc) (slots : list (Z * btype))
  : validation_result unit :=
  match slots with
  | nil => VOk tt
  | (sid, ty) :: tl =>
      if negb (Z.gtb sid 0) then
        VErr (ControlFlowMismatch 24)
      else
        match ty with
        | BTstruct _ false =>
            vbind (validate_struct_param_opt ce_cil ce_clight ty) (fun _ =>
              validate_sret_slots ce_cil ce_clight tl)
        | BTstruct _ true => VErr (VolatileMismatch 10)
        | _ => VErr (TypeOrSignednessMismatch 11)
        end
  end.

Definition validate_call_target (tm : temp_map) (fn1 : cil_expr) (fn2 : clight_expr)
  : validation_result unit :=
  vbind (validate_indirect_call_sig (cil_typeof fn1) (clight_typeof fn2)) (fun _ =>
    validate_expr tm fn1 fn2).

Fixpoint validate_sret_callee_expr (tm : temp_map) (fn1 : cil_expr) (fn2 : clight_expr)
  : validation_result unit :=
  match fn1, fn2 with
  | CEVar id1 _, KEVar id2 _ =>
      if Z.gtb id1 0 && Z.eqb id1 id2 then VOk tt else VErr (TypeOrSignednessMismatch 4)
  | CETemp cid _, KETemp kid _ =>
      if tm_match tm cid kid then VOk tt else VErr (ControlFlowMismatch 4)
  | CEDeref e1 _, KEDeref e2 _ => validate_sret_callee_expr tm e1 e2
  | CEAddrof e1 _, KEAddrof e2 _ => validate_sret_callee_expr tm e1 e2
  | CEField e1 f1 _, KEField e2 f2 _ =>
      if Z.gtb f1 0 && Z.eqb f1 f2 then validate_expr tm e1 e2
      else VErr (TypeOrSignednessMismatch 7)
  | _, _ => VErr (TypeOrSignednessMismatch 28)
  end.

Definition validate_sret_call_target (ce_cil ce_clight : list comp_desc) (tm : temp_map)
  (st_ty : btype) (fn1 : cil_expr) (fn2 : clight_expr) : validation_result unit :=
  match st_ty with
  | BTstruct cid false =>
      if negb (Z.gtb cid 0) then VErr (MachdepMismatch 20)
      else
        vbind (validate_struct_param_opt ce_cil ce_clight st_ty) (fun _ =>
          match cil_typeof fn1, clight_typeof fn2 with
          | BTpointer (BTfunction _ _) true, _ | _, BTpointer (BTfunction _ _) true =>
              VErr (VolatileMismatch 9)
          | _, _ =>
              match unwrap_fn_sig (cil_typeof fn1), unwrap_fn_sig (clight_typeof fn2) with
              | Some (pts1, ret1), Some (p0 :: pts2, BTvoid) =>
                  vbind (validate_type ret1 st_ty) (fun _ =>
                  vbind (validate_type p0 (BTpointer st_ty false)) (fun _ =>
                  vbind (validate_fn_param_types pts1 pts2) (fun _ =>
                    validate_sret_callee_expr tm fn1 fn2)))
              | _, _ => VErr (TypeOrSignednessMismatch 28)
              end
          end)
  | BTstruct _ true => VErr (VolatileMismatch 10)
  | _ => VErr (TypeOrSignednessMismatch 28)
  end.

Fixpoint validate_call_arg_structs (ce_cil ce_clight : list comp_desc) (args : list cil_expr)
  : validation_result unit :=
  match args with
  | nil => VOk tt
  | a :: tl =>
      vbind (validate_struct_param_opt ce_cil ce_clight (cil_typeof a)) (fun _ =>
        validate_call_arg_structs ce_cil ce_clight tl)
  end.

Definition sret_slot_matches (slots : list (Z * btype)) (slot : Z) (st_s pty_s : btype) : bool :=
  match lookup_sret_slot slots slot with
  | Some st0 => btype_eqb st0 st_s && btype_eqb pty_s (BTpointer st_s false)
  | None => false
  end.

Definition validate_sret_return_assign (sret_ctx : option (Z * btype)) (tm : temp_map)
  (e1 : cil_expr) (rid : Z) (pty st2 : btype) (e2 : clight_expr) : validation_result temp_map :=
  match sret_ctx with
  | Some (res_id, st_ty) =>
      if negb (Z.eqb rid res_id && btype_eqb pty (BTpointer st_ty false) && btype_eqb st2 st_ty) then
        VErr (ControlFlowMismatch 25)
      else
        vbind (validate_expr tm e1 e2) (fun _ => VOk tm)
  | None => VErr (ControlFlowMismatch 25)
  end.

Fixpoint validate_stmt_ctx (ce_cil ce_clight : list comp_desc) (decl_lbls : list Z)
  (sret_ctx : option (Z * btype)) (sret_slots : list (Z * btype))
  (tm : temp_map) (cs : cil_stmt) (ks : clight_stmt)
  {struct cs} : validation_result temp_map :=
  match cs, ks with
  | CSAsm c, _ | _, KSAsm c => VErr (UnsupportedAsmOrGnuExt c)
  | CSGnuExt c, _ => VErr (UnsupportedAsmOrGnuExt c)
  | CSGoto l1, KSGoto l2 =>
      if Z.gtb l1 0 && Z.eqb l1 l2 && z_in_zlist_b l1 decl_lbls then VOk tm
      else VErr (ControlFlowMismatch l1)
  | CSGoto l, _ | _, KSGoto l => VErr (ControlFlowMismatch l)
  | CSLabel l1 b1, KSLabel l2 b2 =>
      if negb (Z.gtb l1 0 && Z.eqb l1 l2 && z_in_zlist_b l1 decl_lbls) then
        VErr (ControlFlowMismatch l1)
      else
        validate_stmt_ctx ce_cil ce_clight decl_lbls sret_ctx sret_slots tm b1 b2
  | CSLabel l _, _ | _, KSLabel l _ => VErr (ControlFlowMismatch l)
  | CSSkip, KSSkip => VOk tm
  | CSAssign lv rhs, KSAssign lhs' rhs' =>
      if btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs') then
        VErr (VolatileMismatch 3)
      else
        vbind (validate_lval tm lv lhs') (fun _ =>
        vbind (validate_expr tm rhs rhs') (fun _ => VOk tm))
  | CSAssign lv rhs, KSSeq (KSSet kid sub) (KSAssign lhs' rhs') =>
      if btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs') then
        VErr (VolatileMismatch 3)
      else if negb (Z.gtb kid 0 && tm_clight_free tm kid &&
                    negb (expr_has_clight_temp kid sub) &&
                    negb (expr_has_clight_temp kid lhs') &&
                    expr_has_clight_temp kid rhs') then
        VErr (ControlFlowMismatch 5)
      else
        vbind (validate_lval tm lv lhs') (fun _ =>
        vbind (validate_expr tm rhs (inline_clight_temp kid sub rhs')) (fun _ => VOk tm))
  | CSAssign _ _, KSVolatileStore _ _ _ | CSVolatileStore _ _ _, KSAssign _ _ =>
      VErr (VolatileMismatch 4)
  | CSSetTemp cid rhs, KSSet kid rhs' =>
      vbind (validate_expr tm rhs rhs') (fun _ => tm_bind tm cid kid)
  | CSCall None fn1 args1, KSCall None fn2 (KEAddrof (KEVar slot st_s) pty_s :: args2) =>
      if sret_slot_matches sret_slots slot st_s pty_s then
        vbind (validate_sret_call_target ce_cil ce_clight tm st_s fn1 fn2) (fun _ =>
        vbind (validate_expr_list tm args1 args2) (fun _ =>
        vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ => VOk tm)))
      else
        vbind (validate_call_target tm fn1 fn2) (fun _ =>
        vbind (validate_expr_list tm args1 (KEAddrof (KEVar slot st_s) pty_s :: args2)) (fun _ =>
        vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ => VOk tm)))
  | CSCall ret1 fn1 args1, KSCall ret2 fn2 args2 =>
      vbind (validate_call_target tm fn1 fn2) (fun _ =>
      vbind (validate_expr_list tm args1 args2) (fun _ =>
      vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ =>
        match ret1, ret2 with
        | None, None => VOk tm
        | Some cid, Some kid => tm_bind tm cid kid
        | _, _ => VErr (ControlFlowMismatch 6)
        end)))
  | CSVolatileLoad r1 a1 t1, KSVolatileLoad r2 a2 t2 =>
      if negb (btype_eqb t1 t2) then VErr (VolatileMismatch 5)
      else vbind (validate_expr tm a1 a2) (fun _ => tm_bind tm r1 r2)
  | CSVolatileStore a1 v1 t1, KSVolatileStore a2 v2 t2 =>
      if negb (btype_eqb t1 t2) then VErr (VolatileMismatch 6)
      else vbind (validate_expr tm a1 a2) (fun _ => vbind (validate_expr tm v1 v2) (fun _ => VOk tm))
  | CSVolatileLoad _ _ _, _ | _, KSVolatileLoad _ _ _
  | CSVolatileStore _ _ _, _ | _, KSVolatileStore _ _ _ =>
      VErr (VolatileMismatch 7)
  | CSSeq (CSCall (Some cid) fn1 args1) (CSAssign lv (CETemp cid' st1)),
    KSSeq (KSCall None fn2 (KEAddrof (KEVar slot st_s) pty_s :: args2)) (KSAssign lhs' (KEVar slot' st_s')) =>
      if negb (Z.eqb cid cid' && Z.eqb slot slot' && btype_eqb st1 st_s && btype_eqb st_s st_s' &&
               sret_slot_matches sret_slots slot st_s pty_s) then
        VErr (ControlFlowMismatch 26)
      else if btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs') then
        VErr (VolatileMismatch 3)
      else
        vbind (validate_sret_call_target ce_cil ce_clight tm st_s fn1 fn2) (fun _ =>
        vbind (validate_expr_list tm args1 args2) (fun _ =>
        vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ =>
        vbind (validate_lval tm lv lhs') (fun _ =>
        vbind (validate_type (cil_lval_typeof lv) st_s) (fun _ => VOk tm)))))
  | CSSeq (CSCall (Some cid) fn1 args1) (CSSeq (CSAssign lv (CETemp cid' st1)) rest1),
    KSSeq (KSCall None fn2 (KEAddrof (KEVar slot st_s) pty_s :: args2))
          (KSSeq (KSAssign lhs' (KEVar slot' st_s')) rest2) =>
      if negb (Z.eqb cid cid' && Z.eqb slot slot' && btype_eqb st1 st_s && btype_eqb st_s st_s' &&
               sret_slot_matches sret_slots slot st_s pty_s) then
        VErr (ControlFlowMismatch 26)
      else if btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs') then
        VErr (VolatileMismatch 3)
      else
        vbind (validate_sret_call_target ce_cil ce_clight tm st_s fn1 fn2) (fun _ =>
        vbind (validate_expr_list tm args1 args2) (fun _ =>
        vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ =>
        vbind (validate_lval tm lv lhs') (fun _ =>
        vbind (validate_type (cil_lval_typeof lv) st_s) (fun _ =>
          validate_stmt_ctx ce_cil ce_clight decl_lbls sret_ctx sret_slots tm rest1 rest2)))))
  | CSSeq (CSCall (Some cid) fn1 args1) (CSReturn (Some (CETemp cid' st1))),
    KSSeq (KSCall None fn2 (KEAddrof (KEVar slot st_s) pty_s :: args2))
          (KSSeq (KSAssign (KEDeref (KEVar rid pty_r) st2) (KEVar slot' st_s')) (KSReturn None)) =>
      match sret_ctx with
      | Some (res_id, st_ty) =>
          if negb (Z.eqb cid cid' && Z.eqb slot slot' && Z.eqb rid res_id &&
                   btype_eqb st1 st_ty && btype_eqb st_s st_ty && btype_eqb st_s' st_ty &&
                   btype_eqb st2 st_ty && btype_eqb pty_r (BTpointer st_ty false) &&
                   sret_slot_matches sret_slots slot st_s pty_s) then
            VErr (ControlFlowMismatch 27)
          else
            vbind (validate_sret_call_target ce_cil ce_clight tm st_ty fn1 fn2) (fun _ =>
            vbind (validate_expr_list tm args1 args2) (fun _ =>
            vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ => VOk tm)))
      | None => VErr (ControlFlowMismatch 27)
      end
  | CSSeq (CSCall (Some cid) fn1 args1) (CSReturn (Some (CETemp cid' st1))),
    KSSeq (KSCall None fn2 (KEVar rid pty_r :: args2)) (KSReturn None) =>
      match sret_ctx with
      | Some (res_id, st_ty) =>
          if negb (Z.eqb cid cid' && Z.eqb rid res_id &&
                   btype_eqb st1 st_ty && btype_eqb pty_r (BTpointer st_ty false)) then
            VErr (ControlFlowMismatch 27)
          else
            vbind (validate_sret_call_target ce_cil ce_clight tm st_ty fn1 fn2) (fun _ =>
            vbind (validate_expr_list tm args1 args2) (fun _ =>
            vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ => VOk tm)))
      | None => VErr (ControlFlowMismatch 27)
      end
  | CSSeq s1 s2, KSSeq k1 k2 =>
      vbind (validate_stmt_ctx ce_cil ce_clight decl_lbls sret_ctx sret_slots tm s1 k1)
        (fun tm1 => validate_stmt_ctx ce_cil ce_clight decl_lbls sret_ctx sret_slots tm1 s2 k2)
  | CSIf c1 t1 f1, KSIf c2 t2 f2 =>
      vbind (validate_expr tm c1 c2) (fun _ =>
      vbind (validate_stmt_ctx ce_cil ce_clight decl_lbls sret_ctx sret_slots tm t1 t2) (fun tm1 =>
      vbind (validate_stmt_ctx ce_cil ce_clight decl_lbls sret_ctx sret_slots tm f1 f2) (fun tm2 =>
        VOk (tm_intersect tm1 tm2))))
  | CSLoop b1 i1, KSLoop b2 i2 =>
      vbind (validate_stmt_ctx ce_cil ce_clight decl_lbls sret_ctx sret_slots tm b1 b2) (fun _ =>
      vbind (validate_stmt_ctx ce_cil ce_clight decl_lbls sret_ctx sret_slots tm i1 i2) (fun _ => VOk tm))
  | CSSwitch c1 cases1, KSSwitch c2 cases2 =>
      vbind (validate_expr tm c1 c2) (fun _ =>
        (fix val_cases l1 l2 :=
           match l1, l2 with
           | nil, nil => VOk tm
           | (k1, b1) :: tl1, (k2, b2) :: tl2 =>
               let key_ok :=
                 match k1, k2 with
                 | None, None => true
                 | Some z1, Some z2 => Z.eqb z1 z2
                 | _, _ => false
                 end in
               if negb key_ok then VErr (ControlFlowMismatch 7)
               else vbind (validate_stmt_ctx ce_cil ce_clight decl_lbls sret_ctx sret_slots tm b1 b2)
                      (fun _ => val_cases tl1 tl2)
           | _, _ => VErr (ControlFlowMismatch 8)
           end) cases1 cases2)
  | CSBreak, KSBreak => VOk tm
  | CSContinue, KSContinue => VOk tm
  | CSReturn None, KSReturn None =>
      match sret_ctx with
      | None => VOk tm
      | Some _ => VErr (ControlFlowMismatch 25)
      end
  | CSReturn (Some e1), KSReturn (Some e2) =>
      match sret_ctx with
      | None => vbind (validate_expr tm e1 e2) (fun _ => VOk tm)
      | Some _ => VErr (ControlFlowMismatch 25)
      end
  | CSReturn (Some e1), KSSeq (KSSet kid sub) (KSReturn (Some e2)) =>
      match sret_ctx with
      | None =>
          if negb (Z.gtb kid 0 && tm_clight_free tm kid &&
                   negb (expr_has_clight_temp kid sub) &&
                   expr_has_clight_temp kid e2) then
            VErr (ControlFlowMismatch 9)
          else
            vbind (validate_expr tm e1 (inline_clight_temp kid sub e2)) (fun _ => VOk tm)
      | Some _ => VErr (ControlFlowMismatch 25)
      end
  | CSReturn (Some e1), KSSeq (KSAssign (KEDeref (KEVar rid pty) st2) e2) (KSReturn None) =>
      validate_sret_return_assign sret_ctx tm e1 rid pty st2 e2
  | CSReturn (Some e1),
    KSSeq (KSSet kid sub) (KSSeq (KSAssign (KEDeref (KEVar rid pty) st2) e2) (KSReturn None)) =>
      if negb (Z.gtb kid 0 && tm_clight_free tm kid &&
               negb (expr_has_clight_temp kid sub) &&
               expr_has_clight_temp kid e2) then
        VErr (ControlFlowMismatch 9)
      else
        validate_sret_return_assign sret_ctx tm e1 rid pty st2 (inline_clight_temp kid sub e2)
  | _, _ => VErr (ControlFlowMismatch 10)
  end.

Definition validate_sret_fn_core (require_ce : bool) (ce_cil ce_clight : list comp_desc)
  (cf : cil_function) (kf : clight_function) : validation_result unit :=
  if negb (Z.gtb (cf_id cf) 0 && Z.eqb (cf_id cf) (kf_id kf)) then VErr (ControlFlowMismatch 11)
  else match cf_return cf, kf_return kf with
  | BTstruct _ true, _ => VErr (VolatileMismatch 10)
  | BTstruct cid false, BTvoid =>
      let st_ty := BTstruct cid false in
      let chk_st := if require_ce then validate_struct_pass_param ce_cil ce_clight st_ty st_ty
                    else if Z.gtb cid 0 then validate_struct_param_opt ce_cil ce_clight st_ty
                         else VErr (MachdepMismatch 20) in
      vbind chk_st (fun _ =>
        match kf_params kf with
        | (res_id, res_pty) :: kparams_tl =>
            if negb (Z.gtb res_id 0) then VErr (ControlFlowMismatch 23)
            else if negb (btype_eqb res_pty (BTpointer st_ty false)) then
              if btype_eqb (btype_strip_volatile res_pty) (BTpointer st_ty false) then VErr (VolatileMismatch 12)
              else VErr (TypeOrSignednessMismatch 31)
            else if z_in_zlist_b res_id (map fst (cf_params cf)) || z_in_zlist_b res_id (map fst (cf_vars cf)) then
              VErr (ControlFlowMismatch 23)
            else
              vbind (validate_var_list (cf_params cf) kparams_tl) (fun _ =>
              vbind (validate_params_struct_byval ce_cil ce_clight (cf_params cf)) (fun _ =>
                let '(kvars_matched, sret_slots) := split_sret_locals (map fst (cf_vars cf)) (kf_vars kf) in
                vbind (validate_var_list (cf_vars cf) kvars_matched) (fun _ =>
                vbind (validate_sret_slots ce_cil ce_clight sret_slots) (fun _ =>
                  let cs_norm := norm_reassoc_cil (cf_body cf) in
                  let ks_norm := norm_reassoc_clight (kf_body kf) in
                  vbind (check_labels_ok cs_norm ks_norm) (fun decl_lbls =>
                  vbind (validate_stmt_ctx ce_cil ce_clight decl_lbls (Some (res_id, st_ty)) sret_slots nil cs_norm ks_norm)
                    (fun _ => VOk tt))))))
        | nil => VErr (TypeOrSignednessMismatch 31)
        end)
  | BTstruct _ false, _ => VErr (TypeOrSignednessMismatch 30)
  | _, _ => VErr (TypeOrSignednessMismatch 29)
  end.

Definition validate_struct_return_lowering (ce_cil ce_clight : list comp_desc)
  (cf : cil_function) (kf : clight_function) : validation_result unit :=
  validate_sret_fn_core true ce_cil ce_clight cf kf.

Definition validate_function_tierb (ce_cil ce_clight : list comp_desc)
  (cf : cil_function) (kf : clight_function) : validation_result unit :=
  match cf_return cf, kf_return kf with
  | BTstruct _ false, BTvoid => validate_sret_fn_core false ce_cil ce_clight cf kf
  | _, _ =>
      if negb (Z.gtb (cf_id cf) 0 && Z.eqb (cf_id cf) (kf_id kf)) then VErr (ControlFlowMismatch 11)
      else
        vbind (validate_type (cf_return cf) (kf_return kf)) (fun _ =>
          if negb (btype_return_ok (cf_return cf)) then VErr (TypeOrSignednessMismatch 15)
          else
            vbind (validate_struct_param_opt ce_cil ce_clight (cf_return cf)) (fun _ =>
            vbind (validate_var_list (cf_params cf) (kf_params kf)) (fun _ =>
            vbind (validate_params_struct_byval ce_cil ce_clight (cf_params cf)) (fun _ =>
              let '(kvars_matched, sret_slots) := split_sret_locals (map fst (cf_vars cf)) (kf_vars kf) in
              vbind (validate_var_list (cf_vars cf) kvars_matched) (fun _ =>
              vbind (validate_sret_slots ce_cil ce_clight sret_slots) (fun _ =>
                let cs_norm := norm_reassoc_cil (cf_body cf) in
                let ks_norm := norm_reassoc_clight (kf_body kf) in
                vbind (check_labels_ok cs_norm ks_norm) (fun decl_lbls =>
                vbind (validate_stmt_ctx ce_cil ce_clight decl_lbls None sret_slots nil cs_norm ks_norm)
                  (fun _ => VOk tt))))))))
  end.

Fixpoint validate_functions_tierb (ce_cil ce_clight : list comp_desc)
  (fs1 : list cil_function) (fs2 : list clight_function) : validation_result unit :=
  match fs1, fs2 with
  | nil, nil => VOk tt
  | f1 :: tl1, f2 :: tl2 =>
      vbind (validate_function_tierb ce_cil ce_clight f1 f2) (fun _ =>
        validate_functions_tierb ce_cil ce_clight tl1 tl2)
  | _, _ => VErr (ControlFlowMismatch 12)
  end.

Definition validate_program_tierb (cp : cil_program) (kp : clight_program)
  : validation_result unit :=
  vbind (check_machdep (cp_machdep cp) (kp_target kp)) (fun _ =>
  vbind (check_composite_env_list (cp_composites cp) (kp_composites kp)) (fun _ =>
  vbind (validate_composites_complete (cp_composites cp)) (fun _ =>
  vbind (validate_globals_checked (cc_ptr64 (kp_target kp)) (cp_machdep cp)
           (cp_composites cp) (cp_globals cp) (kp_globals kp)) (fun _ =>
  vbind (validate_functions_tierb (cp_composites cp) (kp_composites kp)
           (cp_functions cp) (kp_functions kp)) (fun _ =>
    if Z.gtb (cp_main cp) 0 && Z.eqb (cp_main cp) (kp_main kp) then
      VOk tt
    else
      VErr (ControlFlowMismatch 13)))))).
