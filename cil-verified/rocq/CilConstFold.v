(** * CilConstFold: verified integer constant folding

    Model of [Cil.constFold], [Cil.constFoldBinOp] and the integer cases of
    [Cil.constFold]'s [UnOp] / [CastE] ([src/kernel/services/ast_queries/
    cil.ml:3673-3975]) on side-effect-free CIL expressions.

    - [eval]: strict C99 semantics, partial: [None] is undefined behavior
      (signed overflow 6.5p5, division or remainder by zero and
      [MIN / -1] 6.5.5p5-6, shift count negative or not below the width and
      left shift of a negative or overflowing signed value 6.5.7p3-4).
    - [const_fold]: the verified folder; [const_fold_sound] states
      [eval (const_fold e) = eval e] in every environment, so a folded
      constant is the C99 value and an expression with undefined behavior
      keeps it.
    - [const_fold_upstream]: the upstream rules: folded results go through
      [kinteger64] (truncation to the result kind), and the absorbing rules
      [0 * e], [e * 0], [0 << e], [0 >> e], [0 & e], [e & 0] drop [e]. *)

From Stdlib Require Import ZArith Bool List Lia.
From CilVerified Require Import CilTypes.
Import ListNotations.
Open Scope Z_scope.

Inductive unop : Type := ONeg | OBNot | OLNot.

Inductive binop : Type :=
  | OAdd | OSub | OMul | ODiv | OMod | OShl | OShr
  | OBAnd | OBOr | OBXor
  | OEq | ONe | OLt | OGt | OLe | OGe
  | OLAnd | OLOr.

(** [EBin op e1 e2 ko k]: operands of (promoted, converted) kind [ko],
    result of kind [k] ([ko = k] for arithmetic, [k = int] for comparisons;
    for shifts [ko] is the promoted kind of the left operand). *)
Inductive expr : Type :=
  | EConst (v : Z) (k : ikind)
  | EVar (x : nat) (k : ikind)
  | EUn (op : unop) (e : expr) (k : ikind)
  | EBin (op : binop) (e1 e2 : expr) (ko k : ikind)
  | ECast (k : ikind) (e : expr)
  | ECond (c a b : expr) (k : ikind).

Definition env := nat -> Z.

Definition bool_z (b : bool) : Z := if b then 1 else 0.

(** Result of a signed operation: undefined when out of range; unsigned
    results wrap (6.2.5p9). *)
Definition arith_result (md : machdep) (k : ikind) (r : Z) : option Z :=
  if ik_signed md k then (if in_ik md k r then Some r else None)
  else Some (conv_ik md k r).

Definition eval_unop (md : machdep) (op : unop) (k : ikind) (v : Z) : option Z :=
  match op with
  | ONeg => arith_result md k (- v)
  | OBNot => Some (conv_ik md k (Z.lnot v))
  | OLNot => Some (bool_z (v =? 0))
  end.

Definition shift_ok (md : machdep) (ko : ikind) (b : Z) : bool :=
  (0 <=? b) && (b <? ik_bits md ko).

Definition eval_binop (md : machdep) (op : binop) (ko k : ikind) (a b : Z) : option Z :=
  match op with
  | OAdd => arith_result md k (a + b)
  | OSub => arith_result md k (a - b)
  | OMul => arith_result md k (a * b)
  | ODiv => if b =? 0 then None
            else if ik_signed md k then
              (if in_ik md k (Z.quot a b) then Some (Z.quot a b) else None)
            else Some (conv_ik md k (Z.quot a b))
  | OMod => if b =? 0 then None
            else if ik_signed md k then
              (if in_ik md k (Z.quot a b) then Some (Z.rem a b) else None)
            else Some (conv_ik md k (Z.rem a b))
  | OShl => if negb (shift_ok md ko b) then None
            else if ik_signed md ko then
              (if (0 <=? a) && in_ik md ko (a * 2 ^ b) then Some (a * 2 ^ b) else None)
            else Some (conv_ik md ko (a * 2 ^ b))
  | OShr => if negb (shift_ok md ko b) then None else Some (Z.shiftr a b)
  | OBAnd => Some (conv_ik md k (Z.land a b))
  | OBOr => Some (conv_ik md k (Z.lor a b))
  | OBXor => Some (conv_ik md k (Z.lxor a b))
  | OEq => Some (bool_z (a =? b))
  | ONe => Some (bool_z (negb (a =? b)))
  | OLt => Some (bool_z (a <? b))
  | OGt => Some (bool_z (b <? a))
  | OLe => Some (bool_z (a <=? b))
  | OGe => Some (bool_z (b <=? a))
  | OLAnd => Some (bool_z (negb (a =? 0) && negb (b =? 0)))
  | OLOr => Some (bool_z (negb (a =? 0) || negb (b =? 0)))
  end.

Fixpoint eval (md : machdep) (rho : env) (e : expr) : option Z :=
  match e with
  | EConst v _ => Some v
  | EVar x k => Some (conv_ik md k (rho x))
  | EUn op e1 k =>
      match eval md rho e1 with Some v => eval_unop md op k v | None => None end
  | EBin OLAnd e1 e2 _ _ =>
      match eval md rho e1 with
      | None => None
      | Some a => if a =? 0 then Some 0
                  else match eval md rho e2 with
                       | None => None
                       | Some b => Some (bool_z (negb (b =? 0)))
                       end
      end
  | EBin OLOr e1 e2 _ _ =>
      match eval md rho e1 with
      | None => None
      | Some a => if negb (a =? 0) then Some 1
                  else match eval md rho e2 with
                       | None => None
                       | Some b => Some (bool_z (negb (b =? 0)))
                       end
      end
  | EBin op e1 e2 ko k =>
      match eval md rho e1, eval md rho e2 with
      | Some a, Some b => eval_binop md op ko k a b
      | _, _ => None
      end
  | ECast k e1 =>
      match eval md rho e1 with Some v => Some (conv_ik md k v) | None => None end
  | ECond c a b _ =>
      match eval md rho c with
      | None => None
      | Some v => if v =? 0 then eval md rho b else eval md rho a
      end
  end.

(** ------------------------------------------------------------------------- *)
(** Verified folder                                                           *)
(** ------------------------------------------------------------------------- *)

(** Expressions whose evaluation never has undefined behavior, whatever the
    environment: constants, variables and casts of those. *)
Fixpoint never_ub (e : expr) : bool :=
  match e with
  | EConst _ _ | EVar _ _ => true
  | ECast _ e1 => never_ub e1
  | _ => false
  end.

Lemma never_ub_eval : forall md rho e, never_ub e = true -> exists v, eval md rho e = Some v.
Proof.
  intros md rho e; induction e; simpl; intro H; try discriminate.
  - eexists; reflexivity.
  - eexists; reflexivity.
  - destruct (IHe H) as [v ->]. eexists; reflexivity.
Qed.

Definition is_lazy (op : binop) : bool :=
  match op with OLAnd | OLOr => true | _ => false end.

Definition is_mul (op : binop) : bool := match op with OMul => true | _ => false end.

Definition fold_strict (md : machdep) (op : binop) (e1 e2 : expr) (ko k : ikind) : expr :=
  match e1, e2 with
  | EConst a _, EConst b _ =>
      match eval_binop md op ko k a b with
      | Some r => EConst r k
      | None => EBin op e1 e2 ko k
      end
  | EConst a _, _ =>
      if is_mul op && (a =? 0) && never_ub e2 then EConst 0 k else EBin op e1 e2 ko k
  | _, EConst b _ =>
      if is_mul op && (b =? 0) && never_ub e1 then EConst 0 k else EBin op e1 e2 ko k
  | _, _ => EBin op e1 e2 ko k
  end.

Definition fold_land (e1 e2 : expr) (ko k : ikind) : expr :=
  match e1 with
  | EConst a _ =>
      if a =? 0 then EConst 0 k
      else match e2 with
           | EConst b _ => EConst (bool_z (negb (b =? 0))) k
           | _ => EBin OLAnd e1 e2 ko k
           end
  | _ => EBin OLAnd e1 e2 ko k
  end.

Definition fold_lor (e1 e2 : expr) (ko k : ikind) : expr :=
  match e1 with
  | EConst a _ =>
      if negb (a =? 0) then EConst 1 k
      else match e2 with
           | EConst b _ => EConst (bool_z (negb (b =? 0))) k
           | _ => EBin OLOr e1 e2 ko k
           end
  | _ => EBin OLOr e1 e2 ko k
  end.

Definition fold_bin (md : machdep) (op : binop) (e1 e2 : expr) (ko k : ikind) : expr :=
  match op with
  | OLAnd => fold_land e1 e2 ko k
  | OLOr => fold_lor e1 e2 ko k
  | _ => fold_strict md op e1 e2 ko k
  end.

Fixpoint const_fold (md : machdep) (e : expr) : expr :=
  match e with
  | EConst _ _ | EVar _ _ => e
  | EUn op e1 k =>
      let e1' := const_fold md e1 in
      match e1' with
      | EConst v _ =>
          match eval_unop md op k v with Some r => EConst r k | None => EUn op e1' k end
      | _ => EUn op e1' k
      end
  | EBin op e1 e2 ko k => fold_bin md op (const_fold md e1) (const_fold md e2) ko k
  | ECast k e1 =>
      match const_fold md e1 with
      | EConst v _ => EConst (conv_ik md k v) k
      | e1' => ECast k e1'
      end
  | ECond c a b k =>
      match const_fold md c with
      | EConst v _ => if v =? 0 then const_fold md b else const_fold md a
      | c' => ECond c' (const_fold md a) (const_fold md b) k
      end
  end.

Lemma eval_ebin_strict : forall md rho op e1 e2 ko k,
  is_lazy op = false ->
  eval md rho (EBin op e1 e2 ko k) =
  match eval md rho e1, eval md rho e2 with
  | Some a, Some b => eval_binop md op ko k a b
  | _, _ => None
  end.
Proof. intros md rho [] e1 e2 ko k H; try discriminate; reflexivity. Qed.

Lemma in_ik_zero : forall md k, md_wf md -> in_ik md k 0 = true.
Proof.
  intros md k Hwf. pose proof (conv_ik_in_range md k 0 Hwf) as H.
  destruct (ikind_eqb k IBool) eqn:Eb.
  - apply ikind_eqb_eq in Eb; subst. reflexivity.
  - assert (Hk : k <> IBool) by (intro E; subst; discriminate).
    destruct (conv_ik_nonbool md k 0 Hk) as [C [Mi Ma]].
    unfold in_ik. rewrite Mi, Ma. unfold bits_min, bits_max.
    pose proof (ik_bits_ge8 md k Hwf).
    assert (0 < 2 ^ (ik_bits md k - 1)) by (apply pow2_pos; lia).
    assert (0 < 2 ^ (ik_bits md k)) by (apply pow2_pos; lia).
    destruct (ik_signed md k); apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.

Lemma conv_ik_zero : forall md k, md_wf md -> conv_ik md k 0 = 0.
Proof. intros md k Hwf. apply conv_ik_id; [exact Hwf | apply in_ik_zero, Hwf]. Qed.

Lemma arith_result_zero : forall md k, md_wf md -> arith_result md k 0 = Some 0.
Proof.
  intros md k Hwf. unfold arith_result. rewrite (in_ik_zero md k Hwf), (conv_ik_zero md k Hwf).
  destruct (ik_signed md k); reflexivity.
Qed.

Lemma fold_strict_sound : forall md rho op e1 e2 ko k,
  md_wf md -> is_lazy op = false ->
  eval md rho (fold_strict md op e1 e2 ko k) =
  match eval md rho e1, eval md rho e2 with
  | Some a, Some b => eval_binop md op ko k a b
  | _, _ => None
  end.
Proof.
  intros md rho op e1 e2 ko k Hwf Hl.
  pose proof (eval_ebin_strict md rho op e1 e2 ko k Hl) as Keep.
  unfold fold_strict.
  destruct e1 as [a ka|x1 k1|u1 f1 k1|b1 f1 g1 ko1 kk1|c1 f1|c1 f1 g1 kk1];
  destruct e2 as [b kb|x2 k2|u2 f2 k2|b2 f2 g2 ko2 kk2|c2 f2|c2 f2 g2 kk2];
  cbv beta iota; try exact Keep;
  try (destruct (eval_binop md op ko k a b) eqn:E;
       [cbn [eval]; symmetry; exact E | exact Keep]);
  match goal with
  | |- eval _ _ (if ?c then _ else _) = _ =>
      destruct c eqn:C; [|exact Keep];
      apply andb_prop in C as [C Cu]; apply andb_prop in C as [Cm Cz];
      apply Z.eqb_eq in Cz; subst;
      destruct op; try discriminate Cm;
      destruct (never_ub_eval md rho _ Cu) as [w Hw]; rewrite Hw; cbn [eval eval_binop];
      first [rewrite Z.mul_0_l | rewrite Z.mul_0_r | idtac];
      rewrite arith_result_zero by exact Hwf; reflexivity
  end.
Qed.

Lemma fold_bin_sound : forall md rho op e1 e2 e1' e2' ko k,
  md_wf md ->
  eval md rho e1' = eval md rho e1 -> eval md rho e2' = eval md rho e2 ->
  eval md rho (fold_bin md op e1' e2' ko k) = eval md rho (EBin op e1 e2 ko k).
Proof.
  intros md rho op e1 e2 e1' e2' ko k Hwf H1 H2.
  destruct op;
    try (unfold fold_bin; rewrite fold_strict_sound by (reflexivity || exact Hwf);
         rewrite H1, H2; symmetry; apply eval_ebin_strict; reflexivity).
  - (* OLAnd *)
    unfold fold_bin. cbn [eval]. rewrite <- H1, <- H2.
    destruct e1' as [a ka| | | | |]; cbn [fold_land eval]; try reflexivity.
    destruct (a =? 0) eqn:Ea; cbn [eval]; [reflexivity|].
    destruct e2'; cbn [eval]; try rewrite Ea; reflexivity.
  - (* OLOr *)
    unfold fold_bin. cbn [eval]. rewrite <- H1, <- H2.
    destruct e1' as [a ka| | | | |]; cbn [fold_lor eval]; try reflexivity.
    destruct (a =? 0) eqn:Ea; cbn [eval negb]; [|reflexivity].
    destruct e2'; cbn [eval negb]; try rewrite Ea; reflexivity.
Qed.

(** Main theorem: constant folding preserves the C99 meaning of every
    expression, including its undefined behavior. *)
Theorem const_fold_sound : forall md rho e, md_wf md ->
  eval md rho (const_fold md e) = eval md rho e.
Proof.
  intros md rho e Hwf. induction e as [v k|x k|op e1 IH1 k|op e1 IH1 e2 IH2 ko k|k e1 IH1|c IHc a IHa b IHb k].
  - reflexivity.
  - reflexivity.
  - simpl. destruct (const_fold md e1) eqn:F; simpl in IH1 |- *; rewrite <- IH1; try reflexivity.
    destruct (eval_unop md op k v) eqn:E; simpl; [reflexivity | rewrite E; reflexivity].
  - simpl. apply fold_bin_sound; assumption.
  - simpl. destruct (const_fold md e1) eqn:F; simpl in IH1 |- *; rewrite <- IH1; reflexivity.
  - simpl. destruct (const_fold md c) eqn:F; simpl in IHc |- *; rewrite <- IHc;
      try (simpl; rewrite IHa, IHb; reflexivity).
    destruct (v =? 0); assumption.
Qed.

(** Corollaries: a folded constant is the C99 value; an expression with
    undefined behavior is never folded to a constant. *)
Theorem const_fold_value : forall md rho e v k, md_wf md ->
  const_fold md e = EConst v k -> eval md rho e = Some v.
Proof.
  intros md rho e v k Hwf H. rewrite <- (const_fold_sound md rho e Hwf), H. reflexivity.
Qed.

Theorem const_fold_preserves_ub : forall md rho e, md_wf md ->
  eval md rho e = None -> forall v k, const_fold md e <> EConst v k.
Proof.
  intros md rho e Hwf H v k F. rewrite <- (const_fold_sound md rho e Hwf), F in H. discriminate.
Qed.

(** Short-circuit: [0 && e] folds to [0] whatever [e] is, and [c ? t : e]
    with a constant condition evaluates only the live branch. *)
Theorem const_fold_land_zero : forall md e k ko kz,
  const_fold md (EBin OLAnd (EConst 0 kz) e ko k) = EConst 0 k.
Proof. reflexivity. Qed.

Theorem const_fold_cond_live_branch : forall md rho t e k kc v, md_wf md ->
  v <> 0 -> eval md rho (const_fold md (ECond (EConst v kc) t e k)) = eval md rho t.
Proof.
  intros md rho t e k kc v Hwf Hv. simpl.
  destruct (Z.eqb_spec v 0); [contradiction|]. apply const_fold_sound, Hwf.
Qed.

(** ------------------------------------------------------------------------- *)
(** Upstream folder (faithful to [cil.ml:3673-3950])                          *)
(** ------------------------------------------------------------------------- *)

(** [kinteger64 ~kind:k i]: truncation of [i] to [k]. *)
Definition kint (md : machdep) (k : ikind) (i : Z) : expr := EConst (conv_ik md k i) k.

Definition shift_in_bounds (md : machdep) (ko : ikind) (b : Z) : bool :=
  (0 <=? b) && (b <? ik_bits md ko).

Definition is_zero_const (e : expr) : bool :=
  match e with EConst 0 _ => true | _ => false end.

Definition fold_bin_upstream (md : machdep) (op : binop) (e1 e2 : expr) (ko k : ikind) : expr :=
  match op, e1, e2 with
  (* cil.ml:3847-3853: [PlusA] / [MinusA] / [Mult] on two constants *)
  | OAdd, EConst a _, EConst b _ => kint md k (a + b)
  | OSub, EConst a _, EConst b _ => kint md k (a - b)
  | OMul, EConst a _, EConst b _ => kint md k (a * b)
  (* cil.ml:3854-3861: absorbing [Mult] rules *)
  | OMul, EConst 0 _, _ => e1
  | OMul, _, EConst 0 _ => e2
  (* cil.ml:3862-3880: [Div] / [Mod], only [Division_by_zero] refused *)
  | ODiv, EConst a _, EConst b _ => if b =? 0 then EBin op e1 e2 ko k else kint md k (Z.quot a b)
  | OMod, EConst a _, EConst b _ => if b =? 0 then EBin op e1 e2 ko k else kint md k (Z.rem a b)
  (* cil.ml:3881-3884: absorbing [BAnd] *)
  | OBAnd, EConst a _, EConst b _ => kint md k (Z.land a b)
  | OBAnd, EConst 0 _, _ => e1
  | OBAnd, _, EConst 0 _ => e2
  | OBOr, EConst a _, EConst b _ => kint md k (Z.lor a b)
  | OBXor, EConst a _, EConst b _ => kint md k (Z.lxor a b)
  (* cil.ml:3891-3897: [Shiftlt] folded when the count is in bounds, the
     result truncated; [0 << e] is [0] *)
  | OShl, EConst a _, EConst b _ =>
      if shift_in_bounds md ko b then kint md k (a * 2 ^ b) else EBin op e1 e2 ko k
  | OShl, EConst 0 _, _ => e1
  | OShr, EConst a _, EConst b _ =>
      if shift_in_bounds md ko b then kint md k (Z.shiftr a b) else EBin op e1 e2 ko k
  | OShr, EConst 0 _, _ => e1
  | OEq, EConst a _, EConst b _ => EConst (bool_z (a =? b)) k
  | ONe, EConst a _, EConst b _ => EConst (bool_z (negb (a =? b))) k
  | OLt, EConst a _, EConst b _ => EConst (bool_z (a <? b)) k
  | OGt, EConst a _, EConst b _ => EConst (bool_z (b <? a)) k
  | OLe, EConst a _, EConst b _ => EConst (bool_z (a <=? b)) k
  | OGe, EConst a _, EConst b _ => EConst (bool_z (b <=? a)) k
  | OLAnd, EConst a _, EConst b _ => EConst (bool_z (negb (a =? 0) && negb (b =? 0))) k
  | OLAnd, EConst 0 _, _ => EConst 0 k
  | OLOr, EConst a _, EConst b _ => EConst (bool_z (negb (a =? 0) || negb (b =? 0))) k
  | OLOr, EConst a _, _ => if a =? 0 then e2 else EConst 1 k
  | _, _, _ => EBin op e1 e2 ko k
  end.

Fixpoint const_fold_upstream (md : machdep) (e : expr) : expr :=
  match e with
  | EConst _ _ | EVar _ _ => e
  | EUn op e1 k =>
      let e1' := const_fold_upstream md e1 in
      match op, e1' with
      (* cil.ml:3690-3693: [Neg] through [kinteger64] *)
      | ONeg, EConst v _ => kint md k (- v)
      | OBNot, EConst v _ => kint md k (Z.lnot v)
      | OLNot, EConst v _ => EConst (bool_z (v =? 0)) k
      | _, _ => EUn op e1' k
      end
  | EBin op e1 e2 ko k =>
      fold_bin_upstream md op (const_fold_upstream md e1) (const_fold_upstream md e2) ko k
  | ECast k e1 =>
      match const_fold_upstream md e1 with
      | EConst v _ => kint md k v
      | e1' => ECast k e1'
      end
  | ECond c a b k =>
      match const_fold_upstream md c with
      | EConst v _ => if v =? 0 then const_fold_upstream md b else const_fold_upstream md a
      | c' => ECond c' (const_fold_upstream md a) (const_fold_upstream md b) k
      end
  end.

(** On UB-free expressions without absorbing shapes the upstream folder and
    the verified one compute the same values; for instance the in-range
    arithmetic below. *)
Theorem upstream_agrees_in_range : forall rho,
  eval x86_64 rho (const_fold_upstream x86_64 (EBin OAdd (EConst 40 IInt) (EConst 2 IInt) IInt IInt)) = Some 42 /\
  eval x86_64 rho (const_fold x86_64 (EBin OAdd (EConst 40 IInt) (EConst 2 IInt) IInt IInt)) = Some 42.
Proof. intros rho; split; reflexivity. Qed.
