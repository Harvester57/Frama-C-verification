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

(** Upstream [kinteger64 ~kind:k]: truncation to the bit width of [k]
    ([truncateInteger64], cil.ml:2443); unlike [conv_ik] it does not
    normalize [_Bool] (8 bits, unsigned). *)
Definition kint_up (md : machdep) (k : ikind) (i : Z) : expr :=
  EConst (wrap_bits (ik_bits md k) (ik_signed md k) i) k.

Definition is_zero_e (e : expr) : bool := match e with EConst v _ => v =? 0 | _ => false end.
Definition is_one_e (e : expr) : bool := match e with EConst v _ => v =? 1 | _ => false end.
Definition is_const_e (e : expr) : bool := match e with EConst _ _ => true | _ => false end.

(** Both operands constant with the same kind ([when ik1 = ik2]). *)
Definition same_kind_consts (e1 e2 : expr) : option (Z * Z) :=
  match e1, e2 with
  | EConst a ka, EConst b kb => if ikind_eqb ka kb then Some (a, b) else None
  | _, _ => None
  end.

Definition both_consts (e1 e2 : expr) : option (Z * Z) :=
  match e1, e2 with EConst a _, EConst b _ => Some (a, b) | _, _ => None end.

(** Comparisons convert both constants to their usual arithmetic
    conversion first ([convertInts], cil.ml:3909-3926). *)
Definition cmp_consts (md : machdep) (e1 e2 : expr) : option (Z * Z) :=
  match e1, e2 with
  | EConst a ka, EConst b kb =>
      let kc := arith_conv_upstream md ka kb in
      Some (wrap_bits (ik_bits md kc) (ik_signed md kc) a, wrap_bits (ik_bits md kc) (ik_signed md kc) b)
  | _, _ => None
  end.

(** Shifts check the count against the width of the (folded) left operand
    ([bitsSizeOf (typeOf e1')]). *)
Definition shift_consts (e1 e2 : expr) : option (Z * ikind * Z) :=
  match e1, e2 with EConst a ka, EConst b _ => Some (a, ka, b) | _, _ => None end.

(** [Div] also folds constants of different kinds with the same size. *)
Definition div_consts (md : machdep) (e1 e2 : expr) : option (Z * Z) :=
  match e1, e2 with
  | EConst a ka, EConst b kb =>
      if ikind_eqb ka kb || (ik_size md ka =? ik_size md kb) then Some (a, b) else None
  | _, _ => None
  end.

(** Faithful model of [Cil.constFoldBinOp] (cil.ml:3836-3949) on integer
    operands, rule by rule in the upstream match order: folded results go
    through [kinteger64] (truncation); absorbing and identity rules return an
    operand unchanged; [LAnd] / [LOr] return an operand unchanged when the
    other one is a nonzero constant (cil.ml:3940-3949). *)
Definition fold_bin_upstream (md : machdep) (op : binop) (e1 e2 : expr) (ko k : ikind) : expr :=
  let keep := EBin op e1 e2 ko k in
  match op with
  | OAdd =>
      if is_zero_e e1 then e2 else if is_zero_e e2 then e1 else
      match same_kind_consts e1 e2 with Some (a, b) => kint_up md k (a + b) | None => keep end
  | OSub =>
      if is_zero_e e2 then e1 else
      match same_kind_consts e1 e2 with Some (a, b) => kint_up md k (a - b) | None => keep end
  | OMul =>
      match same_kind_consts e1 e2 with
      | Some (a, b) => kint_up md k (a * b)
      | None =>
          if is_zero_e e1 then e1 else if is_one_e e1 then e2
          else if is_zero_e e2 then e2 else if is_one_e e2 then e1 else keep
      end
  | ODiv =>
      match div_consts md e1 e2 with
      | Some (a, b) => if b =? 0 then keep else kint_up md k (Z.quot a b)
      | None => if is_one_e e2 then e1 else keep
      end
  | OMod =>
      match same_kind_consts e1 e2 with
      | Some (a, b) => if b =? 0 then keep else kint_up md k (Z.rem a b)
      | None => keep
      end
  | OBAnd =>
      match same_kind_consts e1 e2 with
      | Some (a, b) => kint_up md k (Z.land a b)
      | None => if is_zero_e e1 then e1 else if is_zero_e e2 then e2 else keep
      end
  | OBOr =>
      match same_kind_consts e1 e2 with
      | Some (a, b) => kint_up md k (Z.lor a b)
      | None => if is_zero_e e1 then e2 else if is_zero_e e2 then e1 else keep
      end
  | OBXor =>
      match same_kind_consts e1 e2 with Some (a, b) => kint_up md k (Z.lxor a b) | None => keep end
  | OShl =>
      match shift_consts e1 e2 with
      | Some (a, ka, b) =>
          if shift_in_bounds md ka b then kint_up md k (a * 2 ^ b)
          else if is_zero_e e1 then e1 else if is_zero_e e2 then e1 else keep
      | None => if is_zero_e e1 then e1 else if is_zero_e e2 then e1 else keep
      end
  | OShr =>
      match shift_consts e1 e2 with
      | Some (a, ka, b) =>
          if shift_in_bounds md ka b then kint_up md k (Z.shiftr a b)
          else if is_zero_e e1 then e1 else if is_zero_e e2 then e1 else keep
      | None => if is_zero_e e1 then e1 else if is_zero_e e2 then e1 else keep
      end
  | OEq => match cmp_consts md e1 e2 with Some (a, b) => EConst (bool_z (a =? b)) IInt | None => keep end
  | ONe => match cmp_consts md e1 e2 with Some (a, b) => EConst (bool_z (negb (a =? b))) IInt | None => keep end
  | OLt => match cmp_consts md e1 e2 with Some (a, b) => EConst (bool_z (a <? b)) IInt | None => keep end
  | OGt => match cmp_consts md e1 e2 with Some (a, b) => EConst (bool_z (b <? a)) IInt | None => keep end
  | OLe => match cmp_consts md e1 e2 with Some (a, b) => EConst (bool_z (a <=? b)) IInt | None => keep end
  | OGe => match cmp_consts md e1 e2 with Some (a, b) => EConst (bool_z (b <=? a)) IInt | None => keep end
  | OLAnd =>
      if is_zero_e e1 || is_zero_e e2 then EConst 0 IInt
      else if is_const_e e1 then e2 else if is_const_e e2 then e1 else keep
  | OLOr =>
      if is_zero_e e1 then e2 else if is_zero_e e2 then e1
      else if is_const_e e1 || is_const_e e2 then EConst 1 IInt else keep
  end.

Fixpoint const_fold_upstream (md : machdep) (e : expr) : expr :=
  match e with
  | EConst _ _ | EVar _ _ => e
  | EUn op e1 k =>
      let e1' := const_fold_upstream md e1 in
      match op, e1' with
      (* cil.ml:3690-3693: [Neg] through [kinteger64] *)
      | ONeg, EConst v _ => kint_up md k (- v)
      | OBNot, EConst v _ => kint_up md k (Z.lnot v)
      | OLNot, EConst v _ => EConst (bool_z (v =? 0)) IInt
      | _, _ => EUn op e1' k
      end
  | EBin op e1 e2 ko k =>
      fold_bin_upstream md op (const_fold_upstream md e1) (const_fold_upstream md e2) ko k
  | ECast k e1 =>
      match const_fold_upstream md e1 with
      | EConst v _ => kint_up md k v
      | e1' => ECast k e1'
      end
  | ECond c a b k =>
      match const_fold_upstream md c with
      | EConst v _ => if v =? 0 then const_fold_upstream md b else const_fold_upstream md a
      | c' => ECond c' (const_fold_upstream md a) (const_fold_upstream md b) k
      end
  end.

Lemma rem_in_ik_signed : forall md k a b,
  md_wf md -> k <> IBool -> ik_signed md k = true ->
  in_ik md k a = true -> in_ik md k b = true -> b <> 0 ->
  in_ik md k (Z.rem a b) = true.
Proof.
  intros md k a b Hwf Hk Hs Ha Hb Hb0.
  destruct (conv_ik_nonbool md k 0 Hk) as [_ [Mi Ma]].
  unfold in_ik in *. rewrite Mi, Ma in *.
  unfold bits_min, bits_max in *. rewrite Hs in *.
  apply andb_prop in Ha as [Ha1 Ha2]; apply Z.leb_le in Ha1; apply Z.leb_le in Ha2.
  apply andb_prop in Hb as [Hb1 Hb2]; apply Z.leb_le in Hb1; apply Z.leb_le in Hb2.
  pose proof (Z.rem_bound_abs a b Hb0) as Hr.
  apply andb_true_intro; split; apply Z.leb_le;
  destruct (Z.abs_spec (Z.rem a b)), (Z.abs_spec b); lia.
Qed.

Lemma shiftr_in_ik : forall md k a b,
  md_wf md -> k <> IBool -> in_ik md k a = true -> 0 <= b ->
  in_ik md k (Z.shiftr a b) = true.
Proof.
  intros md k a b Hwf Hk Ha Hb.
  destruct (conv_ik_nonbool md k 0 Hk) as [_ [Mi Ma]].
  unfold in_ik in *. rewrite Mi, Ma in *.
  apply andb_prop in Ha as [Ha1 Ha2]; apply Z.leb_le in Ha1; apply Z.leb_le in Ha2.
  rewrite Z.shiftr_div_pow2 by exact Hb.
  assert (Hp : 1 <= 2 ^ b) by (assert (2 ^ 0 <= 2 ^ b) by (apply Z.pow_le_mono_r; lia); simpl in *; lia).
  unfold bits_min, bits_max in *.
  pose proof (ik_bits_ge8 md k Hwf).
  assert (Hpw : 0 < 2 ^ (ik_bits md k - 1)) by (apply pow2_pos; lia).
  assert (Hpw2 : 0 < 2 ^ ik_bits md k) by (apply pow2_pos; lia).
  assert (Hlo : a <= 0 -> a <= a / 2 ^ b).
  { intro Hle. apply Z.div_le_lower_bound; [lia | nia]. }
  assert (Hhi : 0 <= a -> a / 2 ^ b <= a).
  { intro Hge. apply Z.div_le_upper_bound; [lia | nia]. }
  assert (Hneg : a <= 0 -> a / 2 ^ b <= 0).
  { intro Hle. apply Z.div_le_upper_bound; [lia | nia]. }
  assert (Hpos : 0 <= a -> 0 <= a / 2 ^ b).
  { intro Hge. apply Z.div_pos; lia. }
  destruct (ik_signed md k); apply andb_true_intro; split; apply Z.leb_le;
  destruct (Z.leb_spec 0 a); lia.
Qed.

Lemma kint_up_eq_conv : forall md k v, k <> IBool ->
  kint_up md k v = EConst (conv_ik md k v) k.
Proof.
  intros md k v Hk. unfold kint_up. destruct (conv_ik_nonbool md k v Hk) as [C _].
  rewrite C. reflexivity.
Qed.

Lemma arith_result_wrap : forall md k v r,
  md_wf md -> k <> IBool -> arith_result md k v = Some r ->
  wrap_bits (ik_bits md k) (ik_signed md k) v = r.
Proof.
  intros md k v r Hwf Hk H. unfold arith_result in H.
  destruct (conv_ik_nonbool md k v Hk) as [C _]. rewrite <- C.
  destruct (ik_signed md k).
  - destruct (in_ik md k v) eqn:Hv; [|discriminate]. inversion H; subst.
    apply conv_ik_id; assumption.
  - inversion H; subst. reflexivity.
Qed.

(** On any well-formed machdep and any non-[_Bool] integer kind, whenever a
    constant arithmetic, division, remainder, shift, or bitwise operation
    is defined in strict C99 (in-range operands and defined result), the
    upstream folder and the verified folder produce the exact same value. *)
Theorem upstream_agrees_in_range : forall md rho op k a b r,
  md_wf md -> k <> IBool ->
  (match op with
   | OAdd | OSub | OMul | ODiv | OMod | OShl | OShr | OBAnd | OBOr | OBXor => True
   | _ => False
   end) ->
  in_ik md k a = true -> in_ik md k b = true ->
  eval_binop md op k k a b = Some r ->
  eval md rho (const_fold_upstream md (EBin op (EConst a k) (EConst b k) k k)) = Some r /\
  eval md rho (const_fold md (EBin op (EConst a k) (EConst b k) k k)) = Some r.
Proof.
  intros md rho op k a b r Hwf Hk Hop Ha Hb Hev.
  assert (Hver : eval md rho (const_fold md (EBin op (EConst a k) (EConst b k) k k)) = Some r).
  { rewrite const_fold_sound by exact Hwf.
    destruct op; try contradiction; exact Hev. }
  split; [|exact Hver].
  destruct op; try contradiction; cbn [const_fold_upstream fold_bin_upstream];
  unfold same_kind_consts, div_consts, shift_consts, is_zero_e, is_one_e;
  try (rewrite (proj2 (ikind_eqb_eq k k) eq_refl)); simpl orb.
  - (* OAdd *)
    unfold eval_binop in Hev.
    destruct (Z.eqb_spec a 0) as [->|Ha0].
    + simpl. rewrite Z.add_0_l in Hev.
      pose proof (arith_result_wrap md k b r Hwf Hk Hev) as W.
      destruct (conv_ik_nonbool md k b Hk) as [C _]. rewrite <- C in W.
      rewrite (conv_ik_id md k b Hwf Hb) in W. subst; reflexivity.
    + destruct (Z.eqb_spec b 0) as [->|Hb0].
      * simpl. rewrite Z.add_0_r in Hev.
        pose proof (arith_result_wrap md k a r Hwf Hk Hev) as W.
        destruct (conv_ik_nonbool md k a Hk) as [C _]. rewrite <- C in W.
        rewrite (conv_ik_id md k a Hwf Ha) in W. subst; reflexivity.
      * simpl. unfold kint_up. simpl. f_equal. apply arith_result_wrap; assumption.
  - (* OSub *)
    unfold eval_binop in Hev.
    destruct (Z.eqb_spec b 0) as [->|Hb0].
    + simpl. rewrite Z.sub_0_r in Hev.
      pose proof (arith_result_wrap md k a r Hwf Hk Hev) as W.
      destruct (conv_ik_nonbool md k a Hk) as [C _]. rewrite <- C in W.
      rewrite (conv_ik_id md k a Hwf Ha) in W. subst; reflexivity.
    + simpl. unfold kint_up. simpl. f_equal. apply arith_result_wrap; assumption.
  - (* OMul *)
    unfold eval_binop in Hev.
    unfold kint_up. simpl. f_equal. apply arith_result_wrap; assumption.
  - (* ODiv *)
    unfold eval_binop in Hev. destruct (Z.eqb_spec b 0) as [->|Hb0]; [discriminate|].
    rewrite (proj2 (Z.eqb_neq b 0) Hb0).
    rewrite kint_up_eq_conv by exact Hk. simpl. f_equal.
    destruct (ik_signed md k).
    + destruct (in_ik md k (Z.quot a b)) eqn:Hq; [|discriminate]. inversion Hev; subst.
      apply conv_ik_id; assumption.
    + inversion Hev; subst. reflexivity.
  - (* OMod *)
    unfold eval_binop in Hev. destruct (Z.eqb_spec b 0) as [->|Hb0]; [discriminate|].
    rewrite kint_up_eq_conv by exact Hk. simpl. f_equal.
    destruct (ik_signed md k) eqn:Hs.
    + destruct (in_ik md k (Z.quot a b)) eqn:Hq; [|discriminate]. inversion Hev; subst.
      apply conv_ik_id; [exact Hwf | apply rem_in_ik_signed; assumption].
    + inversion Hev; subst. reflexivity.
  - (* OShl *)
    unfold eval_binop in Hev.
    destruct (shift_ok md k b) eqn:Hsh; [|discriminate].
    change (shift_in_bounds md k b) with (shift_ok md k b). rewrite Hsh.
    rewrite kint_up_eq_conv by exact Hk. simpl. f_equal.
    destruct (ik_signed md k).
    + destruct ((0 <=? a) && in_ik md k (a * 2 ^ b)) eqn:Hok; [|discriminate].
      apply andb_prop in Hok as [_ Hr]. inversion Hev; subst.
      apply conv_ik_id; assumption.
    + inversion Hev; subst. reflexivity.
  - (* OShr *)
    unfold eval_binop in Hev.
    destruct (shift_ok md k b) eqn:Hsh; [|discriminate].
    change (shift_in_bounds md k b) with (shift_ok md k b). rewrite Hsh.
    inversion Hev; subst. rewrite kint_up_eq_conv by exact Hk. simpl. f_equal.
    unfold shift_ok in Hsh. apply andb_prop in Hsh as [Hb0 _]. apply Z.leb_le in Hb0.
    apply conv_ik_id; [exact Hwf | apply shiftr_in_ik; assumption].
  - (* OBAnd *)
    inversion Hev; subst. rewrite kint_up_eq_conv by exact Hk. reflexivity.
  - (* OBOr *)
    inversion Hev; subst. rewrite kint_up_eq_conv by exact Hk. reflexivity.
  - (* OBXor *)
    inversion Hev; subst. rewrite kint_up_eq_conv by exact Hk. reflexivity.
Qed.

(* ========================================================================= *)
(* Condition expressions in constant contexts (Cabs2cil.doCondExp)            *)
(* ========================================================================= *)

(** [!], [&&], [||] over integer constants (C99 6.5.3.3p5, 6.5.13, 6.5.14). *)
Inductive cexp : Type :=
  | CLit (v : Z)
  | CNot (c : cexp)
  | CAnd (a b : cexp)
  | COr (a b : cexp).

Fixpoint cval (c : cexp) : Z :=
  match c with
  | CLit v => v
  | CNot a => bool_z (cval a =? 0)
  | CAnd a b => if cval a =? 0 then 0 else bool_z (negb (cval b =? 0))
  | COr a b => if negb (cval a =? 0) then 1 else bool_z (negb (cval b =? 0))
  end.

(** Verified elaboration: every such expression is an integer constant
    expression (C99 6.6p6) with value [cval]. *)
Definition cond_const (c : cexp) : option Z := Some (cval c).

(** Shape of the upstream [condExpRes]: a folded [Const], a pure expression
    not folded yet ([CEExp (empty, e)]), or a result compiled with a
    temporary ([CEAnd] / [CEOr] / [CENot] of those). *)
Inductive cshape : Type := SConst (v : Z) | SPure | STemp.

(** Upstream: [!e] builds [UnOp (LNot, e)] without folding it (SPure);
    [simplify_binop] only short-circuits a [Const] left operand, otherwise
    it keeps [CEAnd] / [CEOr] ([use_logical_operators] is off). *)
Fixpoint cshape_upstream (c : cexp) : cshape :=
  match c with
  | CLit v => SConst v
  | CNot a => match cshape_upstream a with STemp => STemp | _ => SPure end
  | CAnd a b =>
      match cshape_upstream a with
      | SConst v => if v =? 0 then SConst v else cshape_upstream b
      | _ => STemp
      end
  | COr a b =>
      match cshape_upstream a with
      | SConst v => if v =? 0 then cshape_upstream b else SConst v
      | _ => STemp
      end
  end.

(** A constant context rejects a result that needs a temporary. *)
Definition cond_const_upstream (c : cexp) : option Z :=
  match cshape_upstream c with STemp => None | _ => Some (cval c) end.
