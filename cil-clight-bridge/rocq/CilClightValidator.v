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
                    negb (expr_has_clight_temp kid lhs')) then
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
        if tm_eqb tm1 tm2 then VOk tm1 else VOk tm)))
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
               negb (expr_has_clight_temp kid sub)) then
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

Fixpoint validate_composites_complete (ce : list comp_desc) : validation_result unit :=
  match ce with
  | nil => VOk tt
  | c :: tl =>
      vbind (validate_fields_complete (cd_fields c)) (fun _ =>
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
