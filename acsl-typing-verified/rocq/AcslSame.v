(* AcslSame.v -- Stage 40 (AcslTyping_core).

   Two logic_utils.ml utilities that the S2 audit and the live probes
   found correct, proved here on the model:

   - structural equality of terms and predicates, Logic_utils.is_same_term
     / is_same_predicate (lines 1014-1187): variables compared by name,
     binders by their list of names, real constants by literal and
     bounds (Cil_datatype compare_logic_real includes the literal).  It is
     sound: equal-by-[is_same] terms and predicates have the same meaning
     under every environment ([is_same_pred_sound], [is_same_cterm_sound]);
     it is not complete with respect to alpha-renaming
     ([is_same_not_alpha]), which only costs precision (a duplicate
     clause is kept);
   - the translation of C expressions into logic terms,
     Logic_utils.expr_to_term (lines 600-736): each C arithmetic operation
     is kept under a cast to its C type (mk_cast typ), so the logic term
     has the C value, wrap-around included ([expr_to_term_correct]); a
     translation that dropped the casts would compute the mathematical
     value instead ([expr_to_term_cast_needed]). *)

From Stdlib Require Import ZArith QArith Lia List Bool.
From AcslTypingVerified Require Import AcslTypes AcslLogicConst AcslCoerce.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* is_same_term / is_same_predicate.                                   *)
(* ------------------------------------------------------------------ *)

Definition binop_eqb (a b : binop) : bool :=
  match a, b with
  | OAdd, OAdd | OSub, OSub | OMul, OMul | ODiv, ODiv | OMod, OMod => true
  | _, _ => false
  end.

Definition rel_eqb (a b : rel) : bool :=
  match a, b with
  | REq, REq | RNe, RNe | RLt, RLt | RLe, RLe | RGt, RGt | RGe, RGe => true
  | _, _ => false
  end.

Fixpoint is_same_term (a b : term) : bool :=
  match a, b with
  | TK x, TK y => Z.eqb x y
  | TV n, TV m => Nat.eqb n m
  | TNeg x, TNeg y => is_same_term x y
  | TBin o1 x1 y1, TBin o2 x2 y2 =>
      binop_eqb o1 o2 && is_same_term x1 x2 && is_same_term y1 y2
  | _, _ => false
  end.

Fixpoint names_eqb (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Nat.eqb x y && names_eqb xs ys
  | _, _ => false
  end.

Fixpoint is_same_pred (p q : pred) : bool :=
  match p, q with
  | PT, PT | PF, PF => true
  | PRel r1 a1 b1, PRel r2 a2 b2 => rel_eqb r1 r2 && is_same_term a1 a2 && is_same_term b1 b2
  | PAnd p1 q1, PAnd p2 q2 | POr p1 q1, POr p2 q2 | PXor p1 q1, PXor p2 q2
  | PImp p1 q1, PImp p2 q2 | PIff p1 q1, PIff p2 q2 =>
      is_same_pred p1 p2 && is_same_pred q1 q2
  | PNot p1, PNot p2 => is_same_pred p1 p2
  | PIf c1 p1 q1, PIf c2 p2 q2 => is_same_pred c1 c2 && is_same_pred p1 p2 && is_same_pred q1 q2
  | PForall v1 p1, PForall v2 p2 | PExists v1 p1, PExists v2 p2 =>
      names_eqb v1 v2 && is_same_pred p1 p2
  | PLet v1 t1 p1, PLet v2 t2 p2 => Nat.eqb v1 v2 && is_same_term t1 t2 && is_same_pred p1 p2
  | _, _ => false
  end.

Lemma is_same_term_eq : forall a b, is_same_term a b = true -> a = b.
Proof.
  induction a; destruct b; simpl; intros H; try discriminate.
  - apply Z.eqb_eq in H. subst. reflexivity.
  - apply Nat.eqb_eq in H. subst. reflexivity.
  - f_equal. apply IHa. exact H.
  - apply andb_prop in H as [H H2]. apply andb_prop in H as [H0 H1].
    destruct op, op0; try discriminate; f_equal; auto.
Qed.

Lemma names_eqb_eq : forall a b, names_eqb a b = true -> a = b.
Proof.
  induction a; destruct b; simpl; intros H; try discriminate; auto.
  apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. subst. f_equal. auto.
Qed.

Lemma is_same_pred_eq : forall p q, is_same_pred p q = true -> p = q.
Proof.
  induction p; destruct q; simpl; intros H; try discriminate; auto;
    repeat match goal with
    | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
    end;
    repeat match goal with
    | H : is_same_term _ _ = true |- _ => apply is_same_term_eq in H
    | H : names_eqb _ _ = true |- _ => apply names_eqb_eq in H
    | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
    end; subst;
    try (destruct r, r0; try discriminate; reflexivity);
    f_equal; auto.
Qed.

Theorem is_same_term_sound : forall a b e,
  is_same_term a b = true -> teval e a = teval e b.
Proof. intros a b e H. rewrite (is_same_term_eq a b H). reflexivity. Qed.

Theorem is_same_pred_sound : forall p q e,
  is_same_pred p q = true -> (holds e p <-> holds e q).
Proof. intros p q e H. rewrite (is_same_pred_eq p q H). tauto. Qed.

(* Alpha-equivalent predicates with different binder names are not
   identified: sound, merely imprecise. *)
Theorem is_same_not_alpha :
  is_same_pred (PForall [0%nat] (PRel REq (TV 0) (TV 0)))
               (PForall [1%nat] (PRel REq (TV 1) (TV 1))) = false.
Proof. reflexivity. Qed.

(* Real constants and casts (compare_logic_real: literal and bounds). *)
Definition is_same_lreal (r1 r2 : lreal) : bool :=
  Qeq_bool (r_lit r1) (r_lit r2) && Bool.eqb (r_suffixed r1) (r_suffixed r2) &&
  Qeq_bool (r_lower r1) (r_lower r2) && Qeq_bool (r_nearest r1) (r_nearest r2) &&
  Qeq_bool (r_upper r1) (r_upper r2).

Definition ikind_eqb (a b : ikind) : bool := if ikind_eq_dec a b then true else false.
Definition fkind_eqb (a b : fkind) : bool := if fkind_eq_dec a b then true else false.

Fixpoint is_same_cterm (a b : cterm) : bool :=
  match a, b with
  | CTInt x, CTInt y => Z.eqb x y
  | CTReal r1, CTReal r2 => is_same_lreal r1 r2
  | CTCastI k1 x, CTCastI k2 y => ikind_eqb k1 k2 && Z.eqb x y
  | CTCastF f1 r1, CTCastF f2 r2 => fkind_eqb f1 f2 && is_same_lreal r1 r2
  | CTCoerce x, CTCoerce y => is_same_cterm x y
  | _, _ => false
  end.

Theorem is_same_cterm_sound : forall a b,
  is_same_cterm a b = true -> (denote a == denote b)%Q.
Proof.
  induction a; destruct b; simpl; intros H; try discriminate.
  - apply Z.eqb_eq in H. subst. reflexivity.
  - unfold is_same_lreal, lit_denote in *.
    repeat (apply andb_prop in H as [H ?]).
    apply Bool.eqb_prop in H3. rewrite H3.
    destruct (r_suffixed r0); apply Qeq_bool_eq; assumption.
  - apply andb_prop in H as [H1 H2]. unfold ikind_eqb in H1.
    destruct (ikind_eq_dec k k0); [subst | discriminate].
    apply Z.eqb_eq in H2. subst. reflexivity.
  - apply andb_prop in H as [_ H]. unfold is_same_lreal in H.
    repeat (apply andb_prop in H as [H ?]). apply Qeq_bool_eq. assumption.
  - apply IHa. exact H.
Qed.

(* 0.1 (exact) and 0.1f (its float) are never identified. *)
Theorem is_same_literal_suffix :
  is_same_cterm (CTReal (c_literal FDouble 1 (-1)))
                (CTReal (acsl_suffixed_literal FFloat 1 (-1))) = false.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* expr_to_term.                                                       *)
(* ------------------------------------------------------------------ *)

(* C integer expressions: every node carries its C kind. *)
Inductive cexpr : Type :=
  | CEConst (k : ikind) (z : Z)
  | CEVar (k : ikind) (n : nat)
  | CEBin (k : ikind) (op : binop) (a b : cexpr)
  | CECast (k : ikind) (a : cexpr).

(* C semantics: the operation on the converted operands, reduced into the
   kind of the node (two's complement wrap-around, as on the machdep; the
   UB cases of signed overflow are given their wrapped value). *)
Fixpoint ceval (e : env) (x : cexpr) : Z :=
  match x with
  | CEConst k z => wrap k z
  | CEVar k n => wrap k (e n)
  | CEBin k op a b => wrap k (sem_binop op (ceval e a) (ceval e b))
  | CECast k a => wrap k (ceval e a)
  end.

(* Logic terms with C casts. *)
Inductive xterm : Type :=
  | XK (z : Z)
  | XV (n : nat)
  | XBin (op : binop) (a b : xterm)
  | XCast (k : ikind) (a : xterm).

Fixpoint xeval (e : env) (t : xterm) : Z :=
  match t with
  | XK z => z
  | XV n => e n
  | XBin op a b => sem_binop op (xeval e a) (xeval e b)
  | XCast k a => wrap k (xeval e a)
  end.

(* expr_to_term: TCast (ty, TBinOp (op, t1, t2)), the C type kept. *)
Fixpoint expr_to_term (x : cexpr) : xterm :=
  match x with
  | CEConst k z => XCast k (XK z)
  | CEVar k n => XCast k (XV n)
  | CEBin k op a b => XCast k (XBin op (expr_to_term a) (expr_to_term b))
  | CECast k a => XCast k (expr_to_term a)
  end.

Theorem expr_to_term_correct : forall e x, xeval e (expr_to_term x) = ceval e x.
Proof.
  intros e x. induction x; simpl; try reflexivity.
  - rewrite IHx1, IHx2. reflexivity.
  - rewrite IHx. reflexivity.
Qed.

(* Dropping the casts gives the mathematical value, which differs from
   the C value on overflow: INT_MAX + 1. *)
Fixpoint expr_to_term_nocast (x : cexpr) : xterm :=
  match x with
  | CEConst _ z => XK z
  | CEVar _ n => XV n
  | CEBin _ op a b => XBin op (expr_to_term_nocast a) (expr_to_term_nocast b)
  | CECast _ a => expr_to_term_nocast a
  end.

Theorem expr_to_term_cast_needed :
  let x := CEBin IInt OAdd (CEConst IInt 2147483647) (CEConst IInt 1) in
  xeval (fun _ => 0) (expr_to_term_nocast x) <> ceval (fun _ => 0) x /\
  xeval (fun _ => 0) (expr_to_term x) = ceval (fun _ => 0) x.
Proof. split; [vm_compute; discriminate | apply expr_to_term_correct]. Qed.
