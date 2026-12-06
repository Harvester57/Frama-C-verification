(** * SymLocTypes: foundation of SymbolicLocs_core (Frama-C 34.0~beta Eva
    "symbolic-locations" abstract domain, [symbolic_locs.ml] + [hcexprs.ml]).

    Defines:
    - Symbolic expressions and lvalues [sym_expr] (the keys of the domain:
      [Hcexprs.HCE], constructors [LV lval] and [E exp]) with scalar types,
      bitfield widths, volatile tags, and a total decidable order
      [sym_expr_cmp] with complete order-law proofs.
    - Concrete values [CvalueVerified.CvalTypes.cval_conc] (unbounded
      integers, IEEE-754 binary32/binary64 values that separate [-0.0] from
      [+0.0] and keep NaN, pointers) and a concrete memory [cmem] with
      per-base liveness (scope exit, [free]).
    - Concrete evaluation [raw_eval] / [eval_addr], dangling results [nd].
    - Memory zones [ModelVerified.ModelTypes.zone]: syntactic dependency
      zones [expr_zone] / [indirect_zone] (Frama-C
      [Eva_ast.PreciseDepsOf.zone_of_exp] / [indirect_zone_of_lval]),
      semantic footprints, and the frame separation theorems.
    - Key maps [kmap], reverse indexes [bmap], the four-field abstract state
      [sl_state] of [Symbolic_locs.Memory], its well-formedness [wf_state]
      and concretization [gamma_state]. *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice IvalUnified.
From ModelVerified Require Import ModelTypes MemoryZone.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Scalar types, operators, and symbolic expressions              *)
(** ========================================================================= *)

Inductive scalar_ty : Type :=
| TyInt (bits : Z) (signed : bool)
| TyFloat (is_double : bool)
| TyPtr.

Inductive unop : Type :=
| UNeg
| UBitNot
| ULNot.

Inductive binop : Type :=
| BAdd | BSub | BMul | BDiv | BMod
| BBitAnd | BBitOr | BBitXor | BShl | BShr
| BEq | BNe | BLt | BLe | BGt | BGe.

Inductive sym_expr : Type :=
| EConstInt (v : Z) (bits : Z) (signed : bool)
| EConstFloat (bits64 : Z) (is_double : bool)
| ELVar (vid : Z) (ty : scalar_ty) (vol : bool)
| ELMem (ptr : sym_expr) (ty : scalar_ty) (vol : bool)
| EAddrOf (lv : sym_expr)
| EUnOp (op : unop) (e : sym_expr) (ty : scalar_ty)
| EBinOp (op : binop) (e1 e2 : sym_expr) (ty : scalar_ty)
| ECast (ty : scalar_ty) (e : sym_expr).

Definition is_lval (e : sym_expr) : bool :=
  match e with
  | ELVar _ _ _ | ELMem _ _ _ => true
  | _ => false
  end.

Definition expr_ty (e : sym_expr) : scalar_ty :=
  match e with
  | EConstInt _ bits s => TyInt bits s
  | EConstFloat _ d => TyFloat d
  | ELVar _ ty _ => ty
  | ELMem _ ty _ => ty
  | EAddrOf _ => TyPtr
  | EUnOp _ _ ty => ty
  | EBinOp _ _ _ ty => ty
  | ECast ty _ => ty
  end.

Fixpoint expr_height (e : sym_expr) : nat :=
  match e with
  | EConstInt _ _ _ | EConstFloat _ _ | ELVar _ _ _ => 0%nat
  | ELMem ptr _ _ => S (expr_height ptr)
  | EAddrOf lv => S (expr_height lv)
  | EUnOp _ e1 _ => S (expr_height e1)
  | EBinOp _ e1 e2 _ => S (Nat.max (expr_height e1) (expr_height e2))
  | ECast _ e1 => S (expr_height e1)
  end.

(** Volatile check: taking [&lv] does not read [lv] itself, only any
    pointer expression inside [ELMem ptr]. *)
Fixpoint expr_is_volatile (e : sym_expr) : bool :=
  match e with
  | EConstInt _ _ _ | EConstFloat _ _ => false
  | ELVar _ _ vol => vol
  | ELMem ptr _ vol => vol || expr_is_volatile ptr
  | EAddrOf lv =>
      match lv with
      | ELMem ptr _ _ => expr_is_volatile ptr
      | _ => false
      end
  | EUnOp _ e1 _ => expr_is_volatile e1
  | EBinOp _ e1 e2 _ => expr_is_volatile e1 || expr_is_volatile e2
  | ECast _ e1 => expr_is_volatile e1
  end.

(** ========================================================================= *)
(** Section 2: Decidable equality and strict total order on [sym_expr]        *)
(** ========================================================================= *)

Definition bool_cmp (a b : bool) : comparison :=
  match a, b with
  | false, false => Eq
  | false, true => Lt
  | true, false => Gt
  | true, true => Eq
  end.

Definition lex_cmp (c1 c2 : comparison) : comparison :=
  match c1 with
  | Eq => c2
  | _ => c1
  end.

Definition scalar_ty_cmp (t1 t2 : scalar_ty) : comparison :=
  match t1, t2 with
  | TyInt b1 s1, TyInt b2 s2 => lex_cmp (Z.compare b1 b2) (bool_cmp s1 s2)
  | TyInt _ _, _ => Lt
  | TyFloat _, TyInt _ _ => Gt
  | TyFloat d1, TyFloat d2 => bool_cmp d1 d2
  | TyFloat _, TyPtr => Lt
  | TyPtr, TyPtr => Eq
  | TyPtr, _ => Gt
  end.

Definition scalar_ty_eqb (t1 t2 : scalar_ty) : bool :=
  match scalar_ty_cmp t1 t2 with Eq => true | _ => false end.

Definition unop_tag (u : unop) : Z :=
  match u with UNeg => 0 | UBitNot => 1 | ULNot => 2 end.

Definition unop_cmp (u1 u2 : unop) : comparison :=
  Z.compare (unop_tag u1) (unop_tag u2).

Definition binop_tag (b : binop) : Z :=
  match b with
  | BAdd => 0 | BSub => 1 | BMul => 2 | BDiv => 3 | BMod => 4
  | BBitAnd => 5 | BBitOr => 6 | BBitXor => 7 | BShl => 8 | BShr => 9
  | BEq => 10 | BNe => 11 | BLt => 12 | BLe => 13 | BGt => 14 | BGe => 15
  end.

Definition binop_cmp (b1 b2 : binop) : comparison :=
  Z.compare (binop_tag b1) (binop_tag b2).

Definition expr_ctor_tag (e : sym_expr) : Z :=
  match e with
  | EConstInt _ _ _ => 0
  | EConstFloat _ _ => 1
  | ELVar _ _ _ => 2
  | ELMem _ _ _ => 3
  | EAddrOf _ => 4
  | EUnOp _ _ _ => 5
  | EBinOp _ _ _ _ => 6
  | ECast _ _ => 7
  end.

Fixpoint sym_expr_cmp (e1 e2 : sym_expr) : comparison :=
  match e1, e2 with
  | EConstInt v1 b1 s1, EConstInt v2 b2 s2 =>
      lex_cmp (Z.compare v1 v2) (lex_cmp (Z.compare b1 b2) (bool_cmp s1 s2))
  | EConstFloat v1 d1, EConstFloat v2 d2 =>
      lex_cmp (Z.compare v1 v2) (bool_cmp d1 d2)
  | ELVar id1 t1 v1, ELVar id2 t2 v2 =>
      lex_cmp (Z.compare id1 id2) (lex_cmp (scalar_ty_cmp t1 t2) (bool_cmp v1 v2))
  | ELMem p1 t1 v1, ELMem p2 t2 v2 =>
      lex_cmp (sym_expr_cmp p1 p2) (lex_cmp (scalar_ty_cmp t1 t2) (bool_cmp v1 v2))
  | EAddrOf l1, EAddrOf l2 =>
      sym_expr_cmp l1 l2
  | EUnOp o1 a1 t1, EUnOp o2 a2 t2 =>
      lex_cmp (unop_cmp o1 o2) (lex_cmp (sym_expr_cmp a1 a2) (scalar_ty_cmp t1 t2))
  | EBinOp o1 a1 b1 t1, EBinOp o2 a2 b2 t2 =>
      lex_cmp (binop_cmp o1 o2)
        (lex_cmp (sym_expr_cmp a1 a2) (lex_cmp (sym_expr_cmp b1 b2) (scalar_ty_cmp t1 t2)))
  | ECast t1 a1, ECast t2 a2 =>
      lex_cmp (scalar_ty_cmp t1 t2) (sym_expr_cmp a1 a2)
  | _, _ => Z.compare (expr_ctor_tag e1) (expr_ctor_tag e2)
  end.

Definition sym_expr_eqb (e1 e2 : sym_expr) : bool :=
  match sym_expr_cmp e1 e2 with Eq => true | _ => false end.

Definition sym_expr_lt (e1 e2 : sym_expr) : Prop :=
  sym_expr_cmp e1 e2 = Lt.

Lemma bool_cmp_refl : forall b, bool_cmp b b = Eq.
Proof. destruct b; reflexivity. Qed.

Lemma bool_cmp_eq : forall a b, bool_cmp a b = Eq <-> a = b.
Proof. destruct a, b; split; intro H; try reflexivity; try discriminate. Qed.

Lemma bool_cmp_antisym : forall a b, bool_cmp a b = CompOpp (bool_cmp b a).
Proof. destruct a, b; reflexivity. Qed.

Lemma bool_cmp_trans : forall a b c,
  bool_cmp a b = Lt -> bool_cmp b c = Lt -> bool_cmp a c = Lt.
Proof. destruct a, b, c; simpl; intros; try discriminate; reflexivity. Qed.

Lemma lex_cmp_eq : forall c1 c2, lex_cmp c1 c2 = Eq <-> c1 = Eq /\ c2 = Eq.
Proof. destruct c1, c2; simpl; intuition discriminate. Qed.

Lemma lex_cmp_antisym : forall c1 c2 d1 d2,
  c1 = CompOpp d1 -> c2 = CompOpp d2 -> lex_cmp c1 c2 = CompOpp (lex_cmp d1 d2).
Proof. destruct c1, d1, c2, d2; simpl; intros; try discriminate; reflexivity. Qed.

Lemma scalar_ty_cmp_refl : forall t, scalar_ty_cmp t t = Eq.
Proof.
  destruct t; simpl; try reflexivity.
  - rewrite Z.compare_refl, bool_cmp_refl. reflexivity.
  - apply bool_cmp_refl.
Qed.

Lemma scalar_ty_cmp_eq : forall t1 t2, scalar_ty_cmp t1 t2 = Eq <-> t1 = t2.
Proof.
  destruct t1, t2; simpl; split; intro H; try discriminate; try reflexivity.
  - apply lex_cmp_eq in H. destruct H as [Hb Hs].
    apply Z.compare_eq in Hb. apply bool_cmp_eq in Hs. subst. reflexivity.
  - inversion H; subst. rewrite Z.compare_refl, bool_cmp_refl. reflexivity.
  - apply bool_cmp_eq in H. subst. reflexivity.
  - inversion H; subst. apply bool_cmp_refl.
Qed.

Lemma scalar_ty_cmp_antisym : forall t1 t2,
  scalar_ty_cmp t1 t2 = CompOpp (scalar_ty_cmp t2 t1).
Proof.
  destruct t1, t2; simpl; try reflexivity.
  - apply lex_cmp_antisym; [apply Z.compare_antisym | apply bool_cmp_antisym].
  - apply bool_cmp_antisym.
Qed.

Lemma scalar_ty_cmp_trans : forall t1 t2 t3,
  scalar_ty_cmp t1 t2 = Lt -> scalar_ty_cmp t2 t3 = Lt -> scalar_ty_cmp t1 t3 = Lt.
Proof.
  destruct t1, t2, t3; simpl; intros H1 H2; try discriminate; try reflexivity.
  - unfold lex_cmp in *.
    destruct (Z.compare bits bits0) eqn:E1;
    destruct (Z.compare bits0 bits1) eqn:E2; try discriminate.
    + apply Z.compare_eq in E1. apply Z.compare_eq in E2. subst.
      rewrite Z.compare_refl. eapply bool_cmp_trans; eassumption.
    + apply Z.compare_eq in E1. subst. rewrite E2. reflexivity.
    + apply Z.compare_eq in E2. subst. rewrite E1. reflexivity.
    + apply Z.compare_lt_iff in E1. apply Z.compare_lt_iff in E2.
      assert (Hlt : (bits < bits1)%Z) by (eapply Z.lt_trans; eassumption).
      apply Z.compare_lt_iff in Hlt. rewrite Hlt. reflexivity.
  - eapply bool_cmp_trans; eassumption.
Qed.

Lemma unop_cmp_eq : forall u1 u2, unop_cmp u1 u2 = Eq <-> u1 = u2.
Proof. destruct u1, u2; simpl; split; intro H; try reflexivity; discriminate. Qed.

Lemma unop_cmp_antisym : forall u1 u2, unop_cmp u1 u2 = CompOpp (unop_cmp u2 u1).
Proof. destruct u1, u2; reflexivity. Qed.

Lemma binop_cmp_eq : forall b1 b2, binop_cmp b1 b2 = Eq <-> b1 = b2.
Proof. destruct b1, b2; simpl; split; intro H; try reflexivity; discriminate. Qed.

Lemma binop_cmp_antisym : forall b1 b2, binop_cmp b1 b2 = CompOpp (binop_cmp b2 b1).
Proof. destruct b1, b2; reflexivity. Qed.

Theorem sym_expr_cmp_refl : forall e, sym_expr_cmp e e = Eq.
Proof.
  induction e; simpl;
    repeat rewrite Z.compare_refl;
    repeat rewrite bool_cmp_refl;
    repeat rewrite scalar_ty_cmp_refl;
    try rewrite IHe; try rewrite IHe1; try rewrite IHe2;
    try (destruct op; reflexivity);
    reflexivity.
Qed.

Theorem sym_expr_cmp_eq : forall e1 e2, sym_expr_cmp e1 e2 = Eq <-> e1 = e2.
Proof.
  intros e1 e2. split; [| intro H; subst; apply sym_expr_cmp_refl].
  revert e2. induction e1; destruct e2; simpl; intro H; try discriminate.
  - apply lex_cmp_eq in H as [Hv H]. apply lex_cmp_eq in H as [Hb Hs].
    apply Z.compare_eq in Hv. apply Z.compare_eq in Hb. apply bool_cmp_eq in Hs.
    congruence.
  - apply lex_cmp_eq in H as [Hv Hd].
    apply Z.compare_eq in Hv. apply bool_cmp_eq in Hd. congruence.
  - apply lex_cmp_eq in H as [Hi H]. apply lex_cmp_eq in H as [Ht Hv].
    apply Z.compare_eq in Hi. apply scalar_ty_cmp_eq in Ht. apply bool_cmp_eq in Hv.
    congruence.
  - apply lex_cmp_eq in H as [Hp H]. apply lex_cmp_eq in H as [Ht Hv].
    apply IHe1 in Hp. apply scalar_ty_cmp_eq in Ht. apply bool_cmp_eq in Hv.
    congruence.
  - apply IHe1 in H. congruence.
  - apply lex_cmp_eq in H as [Ho H]. apply lex_cmp_eq in H as [He Ht].
    apply unop_cmp_eq in Ho. apply IHe1 in He. apply scalar_ty_cmp_eq in Ht.
    congruence.
  - apply lex_cmp_eq in H as [Ho H]. apply lex_cmp_eq in H as [H1 H].
    apply lex_cmp_eq in H as [H2 Ht].
    apply binop_cmp_eq in Ho. apply IHe1_1 in H1. apply IHe1_2 in H2.
    apply scalar_ty_cmp_eq in Ht. congruence.
  - apply lex_cmp_eq in H as [Ht He].
    apply scalar_ty_cmp_eq in Ht. apply IHe1 in He. congruence.
Qed.

Theorem sym_expr_eqb_eq : forall e1 e2, sym_expr_eqb e1 e2 = true <-> e1 = e2.
Proof.
  intros e1 e2. unfold sym_expr_eqb.
  destruct (sym_expr_cmp e1 e2) eqn:E.
  - rewrite sym_expr_cmp_eq in E. split; intro; [exact E | reflexivity].
  - split; [discriminate | intro Heq; subst; rewrite sym_expr_cmp_refl in E; discriminate].
  - split; [discriminate | intro Heq; subst; rewrite sym_expr_cmp_refl in E; discriminate].
Qed.

Theorem sym_expr_eq_dec : forall e1 e2 : sym_expr, {e1 = e2} + {e1 <> e2}.
Proof.
  intros e1 e2. destruct (sym_expr_eqb e1 e2) eqn:E.
  - left. apply sym_expr_eqb_eq. exact E.
  - right. intro H. apply sym_expr_eqb_eq in H. congruence.
Qed.

Theorem sym_expr_cmp_antisym : forall e1 e2,
  sym_expr_cmp e1 e2 = CompOpp (sym_expr_cmp e2 e1).
Proof.
  induction e1; destruct e2; simpl; try reflexivity.
  - apply lex_cmp_antisym; [apply Z.compare_antisym |].
    apply lex_cmp_antisym; [apply Z.compare_antisym | apply bool_cmp_antisym].
  - apply lex_cmp_antisym; [apply Z.compare_antisym | apply bool_cmp_antisym].
  - apply lex_cmp_antisym; [apply Z.compare_antisym |].
    apply lex_cmp_antisym; [apply scalar_ty_cmp_antisym | apply bool_cmp_antisym].
  - apply lex_cmp_antisym; [apply IHe1 |].
    apply lex_cmp_antisym; [apply scalar_ty_cmp_antisym | apply bool_cmp_antisym].
  - apply IHe1.
  - apply lex_cmp_antisym; [apply unop_cmp_antisym |].
    apply lex_cmp_antisym; [apply IHe1 | apply scalar_ty_cmp_antisym].
  - apply lex_cmp_antisym; [apply binop_cmp_antisym |].
    apply lex_cmp_antisym; [apply IHe1_1 |].
    apply lex_cmp_antisym; [apply IHe1_2 | apply scalar_ty_cmp_antisym].
  - apply lex_cmp_antisym; [apply scalar_ty_cmp_antisym | apply IHe1].
Qed.

Lemma lex_cmp_trans_gen : forall c1 c2 c3 d1 d2 d3,
  lex_cmp c1 d1 = Lt ->
  lex_cmp c2 d2 = Lt ->
  (c1 = Eq -> c2 = Eq -> c3 = Eq) ->
  (c1 = Eq -> c2 = Lt -> c3 = Lt) ->
  (c1 = Lt -> c2 = Eq -> c3 = Lt) ->
  (c1 = Lt -> c2 = Lt -> c3 = Lt) ->
  (c1 = Eq -> c2 = Eq -> d1 = Lt -> d2 = Lt -> d3 = Lt) ->
  lex_cmp c3 d3 = Lt.
Proof.
  intros c1 c2 c3 d1 d2 d3 H1 H2 Hee Hel Hle Hll Hd.
  unfold lex_cmp in *.
  destruct c1, c2; try discriminate.
  - rewrite (Hee eq_refl eq_refl). apply (Hd eq_refl eq_refl H1 H2).
  - rewrite (Hel eq_refl eq_refl). reflexivity.
  - rewrite (Hle eq_refl eq_refl). reflexivity.
  - rewrite (Hll eq_refl eq_refl). reflexivity.
Qed.

Lemma Z_compare_trans_lt : forall x y z,
  Z.compare x y = Lt -> Z.compare y z = Lt -> Z.compare x z = Lt.
Proof.
  intros x y z H1 H2. apply Z.compare_lt_iff in H1. apply Z.compare_lt_iff in H2.
  apply Z.compare_lt_iff. eapply Z.lt_trans; eassumption.
Qed.

Theorem sym_expr_cmp_trans : forall e1 e2 e3,
  sym_expr_cmp e1 e2 = Lt -> sym_expr_cmp e2 e3 = Lt -> sym_expr_cmp e1 e3 = Lt.
Proof.
  Ltac step_lex H1 H2 Ha Hb :=
    eapply (lex_cmp_trans_gen _ _ _ _ _ _ H1 H2);
    [ intros ? ?; repeat match goal with
        | H : Z.compare _ _ = Eq |- _ => apply Z.compare_eq in H; subst
        | H : scalar_ty_cmp _ _ = Eq |- _ => apply scalar_ty_cmp_eq in H; subst
        | H : sym_expr_cmp _ _ = Eq |- _ => apply sym_expr_cmp_eq in H; subst
        | H : unop_cmp _ _ = Eq |- _ => apply unop_cmp_eq in H; subst
        | H : binop_cmp _ _ = Eq |- _ => apply binop_cmp_eq in H; subst
        end;
      try rewrite Z.compare_refl; try rewrite scalar_ty_cmp_refl;
      try rewrite sym_expr_cmp_refl;
      try (unfold unop_cmp; rewrite Z.compare_refl);
      try (unfold binop_cmp; rewrite Z.compare_refl);
      reflexivity
    | intros ? ?; repeat match goal with
        | H : Z.compare _ _ = Eq |- _ => apply Z.compare_eq in H; subst
        | H : scalar_ty_cmp _ _ = Eq |- _ => apply scalar_ty_cmp_eq in H; subst
        | H : sym_expr_cmp _ _ = Eq |- _ => apply sym_expr_cmp_eq in H; subst
        | H : unop_cmp _ _ = Eq |- _ => apply unop_cmp_eq in H; subst
        | H : binop_cmp _ _ = Eq |- _ => apply binop_cmp_eq in H; subst
        end; assumption
    | intros ? ?; repeat match goal with
        | H : Z.compare _ _ = Eq |- _ => apply Z.compare_eq in H; subst
        | H : scalar_ty_cmp _ _ = Eq |- _ => apply scalar_ty_cmp_eq in H; subst
        | H : sym_expr_cmp _ _ = Eq |- _ => apply sym_expr_cmp_eq in H; subst
        | H : unop_cmp _ _ = Eq |- _ => apply unop_cmp_eq in H; subst
        | H : binop_cmp _ _ = Eq |- _ => apply binop_cmp_eq in H; subst
        end; assumption
    | intros ? ?;
      first [ eapply Z_compare_trans_lt; eassumption
            | eapply scalar_ty_cmp_trans; eassumption
            | eapply bool_cmp_trans; eassumption
            | unfold unop_cmp in *; eapply Z_compare_trans_lt; eassumption
            | unfold binop_cmp in *; eapply Z_compare_trans_lt; eassumption
            | eauto ]
    | intros ? ? Ha Hb;
      repeat match goal with
        | H : Z.compare _ _ = Eq |- _ => apply Z.compare_eq in H; subst
        | H : scalar_ty_cmp _ _ = Eq |- _ => apply scalar_ty_cmp_eq in H; subst
        | H : sym_expr_cmp _ _ = Eq |- _ => apply sym_expr_cmp_eq in H; subst
        | H : unop_cmp _ _ = Eq |- _ => apply unop_cmp_eq in H; subst
        | H : binop_cmp _ _ = Eq |- _ => apply binop_cmp_eq in H; subst
        end ].
  induction e1; destruct e2, e3; simpl; intros H1 H2; try discriminate; try reflexivity.
  - step_lex H1 H2 Ha Hb. step_lex Ha Hb Hc Hd. eapply bool_cmp_trans; eassumption.
  - step_lex H1 H2 Ha Hb. eapply bool_cmp_trans; eassumption.
  - step_lex H1 H2 Ha Hb. step_lex Ha Hb Hc Hd. eapply bool_cmp_trans; eassumption.
  - step_lex H1 H2 Ha Hb. step_lex Ha Hb Hc Hd. eapply bool_cmp_trans; eassumption.
  - eapply IHe1; eassumption.
  - step_lex H1 H2 Ha Hb. step_lex Ha Hb Hc Hd. eapply scalar_ty_cmp_trans; eassumption.
  - step_lex H1 H2 Ha Hb. step_lex Ha Hb Hc Hd. step_lex Hc Hd He Hf. eapply scalar_ty_cmp_trans; eassumption.
  - step_lex H1 H2 Ha Hb. eapply IHe1; eassumption.
Qed.

(** ========================================================================= *)
(** Section 3: Concrete values, concrete memory, and evaluation               *)
(** ========================================================================= *)

(** Abstract values are [Cvalue.V] as verified in [CvalueVerified]; concrete
    values are its concretization domain.  Floats are IEEE-754 values:
    [-0.0] and [+0.0] are distinct concrete values, and NaN is a value. *)
Abbreviation aval := CvalTypes.cval.
Abbreviation conc := CvalTypes.cval_conc.
Abbreviation CCInt := CvalTypes.CCInt.
Abbreviation CCFloat32 := CvalTypes.CCFloat32.
Abbreviation CCFloat64 := CvalTypes.CCFloat64.
Abbreviation CCPtr := CvalTypes.CCPtr.
Abbreviation CCGarbled := CvalTypes.CCGarbled.
Abbreviation gamma_aval := CvalTypes.gamma_cval.
Abbreviation wf_aval := CvalTypes.wf_cval.

(** Integer modular wrap to a C bit-width and signedness (bitfields use
    their declared width). *)
Definition wrap_int (v bits : Z) (signed : bool) : Z :=
  if bits <=? 0 then v
  else
    let m := Z.pow 2 bits in
    let u := Z.modulo v m in
    if signed then
      let half := Z.pow 2 (bits - 1) in
      if u <? half then u else u - m
    else u.

Definition float_of_bits (bits : Z) (is_double : bool) : conc :=
  if is_double then CCFloat64 (IvalUnified.flt64_of_bits bits)
  else CCFloat32 (IvalUnified.flt32_of_bits bits).

(** C [==] on integers and on pointers into the same base. *)
Definition conc_eq (v1 v2 : conc) : option bool :=
  match v1, v2 with
  | CCInt a, CCInt b => Some (a =? b)
  | CCPtr b1 o1, CCPtr b2 o2 => if b1 =? b2 then Some (o1 =? o2) else None
  | _, _ => None
  end.

Definition eval_unop (op : unop) (v : conc) (ty : scalar_ty) : option conc :=
  match op, v, ty with
  | UNeg, CCInt a, TyInt bits s => Some (CCInt (wrap_int (- a) bits s))
  | UBitNot, CCInt a, TyInt bits s => Some (CCInt (wrap_int (Z.lnot a) bits s))
  | ULNot, CCInt a, TyInt _ _ => Some (CCInt (if a =? 0 then 1 else 0))
  | _, _, _ => None
  end.

Definition eval_binop (op : binop) (v1 v2 : conc) (ty : scalar_ty) : option conc :=
  match op, v1, v2, ty with
  | BAdd, CCInt a, CCInt b, TyInt bits s => Some (CCInt (wrap_int (a + b) bits s))
  | BSub, CCInt a, CCInt b, TyInt bits s => Some (CCInt (wrap_int (a - b) bits s))
  | BMul, CCInt a, CCInt b, TyInt bits s => Some (CCInt (wrap_int (a * b) bits s))
  | BDiv, CCInt a, CCInt b, TyInt bits s =>
      if b =? 0 then None else Some (CCInt (wrap_int (Z.quot a b) bits s))
  | BMod, CCInt a, CCInt b, TyInt bits s =>
      if b =? 0 then None else Some (CCInt (wrap_int (Z.rem a b) bits s))
  | BBitAnd, CCInt a, CCInt b, TyInt bits s => Some (CCInt (wrap_int (Z.land a b) bits s))
  | BBitOr, CCInt a, CCInt b, TyInt bits s => Some (CCInt (wrap_int (Z.lor a b) bits s))
  | BBitXor, CCInt a, CCInt b, TyInt bits s => Some (CCInt (wrap_int (Z.lxor a b) bits s))
  | BAdd, CCPtr base ofs, CCInt d, TyPtr => Some (CCPtr base (ofs + d))
  | BSub, CCPtr base ofs, CCInt d, TyPtr => Some (CCPtr base (ofs - d))
  | BEq, _, _, TyInt _ _ =>
      match conc_eq v1 v2 with
      | Some true => Some (CCInt 1)
      | Some false => Some (CCInt 0)
      | None => None
      end
  | BNe, _, _, TyInt _ _ =>
      match conc_eq v1 v2 with
      | Some true => Some (CCInt 0)
      | Some false => Some (CCInt 1)
      | None => None
      end
  | BLt, CCInt a, CCInt b, TyInt _ _ => Some (CCInt (if a <? b then 1 else 0))
  | BLe, CCInt a, CCInt b, TyInt _ _ => Some (CCInt (if a <=? b then 1 else 0))
  | BGt, CCInt a, CCInt b, TyInt _ _ => Some (CCInt (if b <? a then 1 else 0))
  | BGe, CCInt a, CCInt b, TyInt _ _ => Some (CCInt (if b <=? a then 1 else 0))
  | _, _, _, _ => None
  end.

Definition eval_cast (ty : scalar_ty) (v : conc) : option conc :=
  match ty, v with
  | TyInt bits s, CCInt a => Some (CCInt (wrap_int a bits s))
  | TyFloat true, CCFloat64 f => Some (CCFloat64 f)
  | TyFloat false, CCFloat32 f => Some (CCFloat32 f)
  | TyPtr, CCPtr b o => Some (CCPtr b o)
  | _, _ => None
  end.

(** Concrete memory: one value per cell [(base, offset)] and a liveness flag
    per base.  Cells of a dead base (left scope, freed) cannot be read. *)
Record cmem : Type := mk_cmem {
  cm_cell : base_id -> Z -> option conc;
  cm_live : base_id -> bool;
}.

Definition cell (st : cmem) (b : base_id) (p : Z) : option conc :=
  if cm_live st b then cm_cell st b p else None.

Definition cm_write (st : cmem) (b : base_id) (p : Z) (c : conc) : cmem :=
  mk_cmem
    (fun b' p' => if (b' =? b) && (p' =? p) then Some c else cm_cell st b' p')
    (cm_live st).

Definition cm_kill (D : list base_id) (st : cmem) : cmem :=
  mk_cmem (cm_cell st)
    (fun b => if existsb (Z.eqb b) D then false else cm_live st b).

Fixpoint raw_eval (st : cmem) (e : sym_expr) : option conc :=
  match e with
  | EConstInt v bits s => Some (CCInt (wrap_int v bits s))
  | EConstFloat bits64 d => Some (float_of_bits bits64 d)
  | ELVar vid _ _ => cell st vid 0
  | ELMem ptr _ _ =>
      match raw_eval st ptr with
      | Some (CCPtr b ofs) => cell st b ofs
      | _ => None
      end
  | EAddrOf lv =>
      match lv with
      | ELVar vid _ _ => Some (CCPtr vid 0)
      | ELMem ptr _ _ =>
          match raw_eval st ptr with
          | Some (CCPtr b ofs) => Some (CCPtr b ofs)
          | _ => None
          end
      | _ => None
      end
  | EUnOp op e1 ty =>
      match raw_eval st e1 with
      | Some v1 => eval_unop op v1 ty
      | None => None
      end
  | EBinOp op e1 e2 ty =>
      match raw_eval st e1, raw_eval st e2 with
      | Some v1, Some v2 => eval_binop op v1 v2 ty
      | _, _ => None
      end
  | ECast ty e1 =>
      match raw_eval st e1 with
      | Some v1 => eval_cast ty v1
      | None => None
      end
  end.

(** Address designated by an lvalue. *)
Definition eval_addr (st : cmem) (lv : sym_expr) : option (base_id * Z) :=
  match lv with
  | ELVar vid _ _ => Some (vid, 0)
  | ELMem ptr _ _ =>
      match raw_eval st ptr with
      | Some (CCPtr b ofs) => Some (b, ofs)
      | _ => None
      end
  | _ => None
  end.

Theorem raw_eval_lval : forall st lv,
  is_lval lv = true ->
  raw_eval st lv =
  match eval_addr st lv with
  | Some (b, p) => cell st b p
  | None => None
  end.
Proof.
  intros st lv Hl. destruct lv; simpl in Hl; try discriminate; simpl.
  - reflexivity.
  - destruct (raw_eval st lv) as [[z | f | f | b ofs | bs] |]; reflexivity.
Qed.

(** A pointer result into a dead base is a dangling value: Frama-C emits
    the alarm "accessing left-value that contains escaping addresses". *)
Definition nd (st : cmem) (c : conc) : Prop :=
  match c with
  | CCPtr b _ => cm_live st b = true
  | _ => True
  end.

(** IEEE-754 signed zeros are distinct concrete values. *)
Theorem float64_signed_zeros_distinct :
  float_of_bits 0 true <> float_of_bits (Z.shiftl 1 63) true.
Proof.
  intro H. vm_compute in H. discriminate H.
Qed.

Theorem float32_signed_zeros_distinct :
  float_of_bits 0 false <> float_of_bits (Z.shiftl 1 31) false.
Proof.
  intro H. vm_compute in H. discriminate H.
Qed.

Theorem wrap_int_bitfield_3 : wrap_int 300 3 false = 4.
Proof. reflexivity. Qed.

Theorem wrap_int_bitfield_5_signed : wrap_int 17 5 true = -15.
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** Section 4: Zones, footprints, and frame separation                        *)
(** ========================================================================= *)

Definition agree_on (z : zone) (st st' : cmem) : Prop :=
  forall b p, gamma_zone z b p -> cell st' b p = cell st b p.

Definition agree_outside (zw : zone) (st st' : cmem) : Prop :=
  forall b p, ~ gamma_zone zw b p -> cell st' b p = cell st b p.

Definition zones_disjoint (z1 z2 : zone) : Prop :=
  forall b p, gamma_zone z1 b p -> gamma_zone z2 b p -> False.

(** [z] is a footprint of [e] in [st]: the evaluation of [e] only depends
    on the cells of [z]. *)
Definition footprint (z : zone) (e : sym_expr) (st : cmem) : Prop :=
  forall st', agree_on z st st' -> raw_eval st' e = raw_eval st e.

Definition addr_footprint (z : zone) (lv : sym_expr) (st : cmem) : Prop :=
  forall st', agree_on z st st' -> eval_addr st' lv = eval_addr st lv.

Lemma agree_on_refl : forall z st, agree_on z st st.
Proof. intros z st b p _. reflexivity. Qed.

Lemma agree_on_trans : forall z st1 st2 st3,
  agree_on z st1 st2 -> agree_on z st2 st3 -> agree_on z st1 st3.
Proof.
  intros z st1 st2 st3 H12 H23 b p Hz.
  rewrite (H23 b p Hz). exact (H12 b p Hz).
Qed.

Lemma agree_on_sym : forall z st1 st2, agree_on z st1 st2 -> agree_on z st2 st1.
Proof. intros z st1 st2 H b p Hz. symmetry. exact (H b p Hz). Qed.

Lemma agree_on_mono : forall z1 z2 st st',
  (forall b p, gamma_zone z1 b p -> gamma_zone z2 b p) ->
  agree_on z2 st st' -> agree_on z1 st st'.
Proof. intros z1 z2 st st' Hi H b p Hz. exact (H b p (Hi b p Hz)). Qed.

Lemma agree_on_join_l : forall z1 z2 st st',
  wf_zone z1 -> wf_zone z2 -> agree_on (z_join z1 z2) st st' -> agree_on z1 st st'.
Proof.
  intros z1 z2 st st' H1 H2 H. apply (agree_on_mono z1 (z_join z1 z2)); [| exact H].
  intros b p Hz. apply z_join_sound; [exact H1 | exact H2 | left; exact Hz].
Qed.

Lemma agree_on_join_r : forall z1 z2 st st',
  wf_zone z1 -> wf_zone z2 -> agree_on (z_join z1 z2) st st' -> agree_on z2 st st'.
Proof.
  intros z1 z2 st st' H1 H2 H. apply (agree_on_mono z2 (z_join z1 z2)); [| exact H].
  intros b p Hz. apply z_join_sound; [exact H1 | exact H2 | right; exact Hz].
Qed.

Lemma disjoint_agree_on : forall z zw st st',
  zones_disjoint z zw -> agree_outside zw st st' -> agree_on z st st'.
Proof.
  intros z zw st st' Hd Ho b p Hz. apply Ho. intro Hw. exact (Hd b p Hz Hw).
Qed.

Lemma footprint_transport : forall z e st st',
  footprint z e st -> agree_on z st st' -> footprint z e st'.
Proof.
  intros z e st st' Hf Ha st'' Ha'.
  rewrite (Hf st'' (agree_on_trans z st st' st'' Ha Ha')).
  rewrite (Hf st' Ha). reflexivity.
Qed.

Lemma footprint_mono : forall z1 z2 e st,
  (forall b p, gamma_zone z1 b p -> gamma_zone z2 b p) ->
  footprint z1 e st -> footprint z2 e st.
Proof.
  intros z1 z2 e st Hi Hf st' Ha. apply Hf. exact (agree_on_mono z1 z2 st st' Hi Ha).
Qed.

(** Frame separation: a write confined to [zw] does not change the value of
    an expression whose footprint is disjoint from [zw]. *)
Theorem raw_eval_frame : forall z zw e st st',
  footprint z e st ->
  zones_disjoint z zw ->
  agree_outside zw st st' ->
  raw_eval st' e = raw_eval st e.
Proof.
  intros z zw e st st' Hf Hd Ho. apply Hf. exact (disjoint_agree_on z zw st st' Hd Ho).
Qed.

(** Syntactic dependency zone of an expression, given the location zone
    [loc lv] of each lvalue (Frama-C [zone_of_exp] over [get_locs]). *)
Fixpoint expr_zone (loc : sym_expr -> zone) (e : sym_expr) : zone :=
  match e with
  | EConstInt _ _ _ | EConstFloat _ _ => z_bottom
  | ELVar vid ty vol => loc (ELVar vid ty vol)
  | ELMem ptr ty vol => z_join (loc (ELMem ptr ty vol)) (expr_zone loc ptr)
  | EAddrOf lv =>
      match lv with
      | ELMem ptr _ _ => expr_zone loc ptr
      | _ => z_bottom
      end
  | EUnOp _ e1 _ => expr_zone loc e1
  | EBinOp _ e1 e2 _ => z_join (expr_zone loc e1) (expr_zone loc e2)
  | ECast _ e1 => expr_zone loc e1
  end.

(** Zone read to compute the address of an lvalue (Frama-C
    [indirect_zone_of_lval]). *)
Definition indirect_zone (loc : sym_expr -> zone) (lv : sym_expr) : zone :=
  match lv with
  | ELMem ptr _ _ => expr_zone loc ptr
  | _ => z_bottom
  end.

(** The location oracle covers the cell of every lvalue in [st]. *)
Definition loc_sound (loc : sym_expr -> zone) (st : cmem) : Prop :=
  (forall e, wf_zone (loc e)) /\
  (forall vid ty vol, gamma_zone (loc (ELVar vid ty vol)) vid 0) /\
  (forall ptr ty vol b ofs,
     raw_eval st ptr = Some (CCPtr b ofs) ->
     gamma_zone (loc (ELMem ptr ty vol)) b ofs).

Lemma expr_zone_wf : forall loc e,
  (forall e', wf_zone (loc e')) -> wf_zone (expr_zone loc e).
Proof.
  intros loc e Hw.
  cut (wf_zone (expr_zone loc e) /\
       match e with ELMem p _ _ => wf_zone (expr_zone loc p) | _ => True end).
  { intros [H _]. exact H. }
  induction e; simpl; split; try exact I; try exact z_bottom_wf.
  - apply Hw.
  - apply z_join_wf; [apply Hw | exact (proj1 IHe)].
  - exact (proj1 IHe).
  - destruct e; try exact z_bottom_wf. exact (proj2 IHe).
  - exact (proj1 IHe).
  - apply z_join_wf; [exact (proj1 IHe1) | exact (proj1 IHe2)].
  - exact (proj1 IHe).
Qed.

Lemma expr_zone_footprint_aux : forall loc st e,
  loc_sound loc st ->
  footprint (expr_zone loc e) e st /\
  match e with
  | ELMem p _ _ => footprint (expr_zone loc p) p st
  | _ => True
  end.
Proof.
  intros loc st e [Hw [Hvar Hmem]].
  induction e; simpl; split; try exact I; intros st' Ha; try reflexivity.
  - simpl. apply Ha. apply Hvar.
  - simpl.
    assert (Hp : raw_eval st' e = raw_eval st e).
    { apply (proj1 IHe).
      exact (agree_on_join_r _ _ st st' (Hw _) (expr_zone_wf loc e Hw) Ha). }
    rewrite Hp.
    destruct (raw_eval st e) as [[z | f | f | b ofs | bs] |] eqn:Ev; try reflexivity.
    apply (agree_on_join_l _ _ st st' (Hw _) (expr_zone_wf loc e Hw) Ha).
    exact (Hmem e ty vol b ofs Ev).
  - exact (proj1 IHe st' Ha).
  - destruct e; try reflexivity. simpl.
    rewrite (proj2 IHe st' Ha). reflexivity.
  - simpl. rewrite (proj1 IHe st' Ha). reflexivity.
  - simpl.
    rewrite (proj1 IHe1 st'
               (agree_on_join_l _ _ st st' (expr_zone_wf loc e1 Hw) (expr_zone_wf loc e2 Hw) Ha)).
    rewrite (proj1 IHe2 st'
               (agree_on_join_r _ _ st st' (expr_zone_wf loc e1 Hw) (expr_zone_wf loc e2 Hw) Ha)).
    reflexivity.
  - simpl. rewrite (proj1 IHe st' Ha). reflexivity.
Qed.

(** The syntactic zone is a footprint. *)
Theorem expr_zone_footprint : forall loc st e,
  loc_sound loc st -> footprint (expr_zone loc e) e st.
Proof. intros loc st e H. exact (proj1 (expr_zone_footprint_aux loc st e H)). Qed.

(** The indirect zone is a footprint of the address computation. *)
Theorem indirect_zone_addr_footprint : forall loc st lv,
  loc_sound loc st -> addr_footprint (indirect_zone loc lv) lv st.
Proof.
  intros loc st lv H st' Ha. destruct lv; simpl; try reflexivity.
  simpl in Ha.
  rewrite (proj2 (expr_zone_footprint_aux loc st (ELMem lv ty vol) H) st' Ha).
  reflexivity.
Qed.

(** Syntactic frame theorem: writes confined to [zw] do not change an
    expression whose syntactic zone is disjoint from [zw]. *)
Theorem expr_zone_frame : forall loc st st' zw e,
  loc_sound loc st ->
  agree_outside zw st st' ->
  zones_disjoint (expr_zone loc e) zw ->
  raw_eval st' e = raw_eval st e.
Proof.
  intros loc st st' zw e Hl Ho Hd.
  exact (raw_eval_frame _ zw e st st' (expr_zone_footprint loc st e Hl) Hd Ho).
Qed.

(** ========================================================================= *)
(** Section 5: Key metadata and validity of a binding                         *)
(** ========================================================================= *)

(** Variables syntactically present in a key (Frama-C [vars_exp] /
    [vars_lv]). *)
Fixpoint key_vars (e : sym_expr) : list base_id :=
  match e with
  | EConstInt _ _ _ | EConstFloat _ _ => []
  | ELVar vid _ _ => [vid]
  | ELMem ptr _ _ => key_vars ptr
  | EAddrOf lv => key_vars lv
  | EUnOp _ e1 _ => key_vars e1
  | EBinOp _ e1 e2 _ => key_vars e1 ++ key_vars e2
  | ECast _ e1 => key_vars e1
  end.

(** Bases a value may point to (Frama-C [v_deps]). *)
Definition aval_base_list (v : aval) : list base_id :=
  match v with
  | CvalTypes.CVMap m => map fst m
  | CvalTypes.CVTop _ _ => []
  end.

Definition is_cvmap (v : aval) : bool :=
  match v with
  | CvalTypes.CVMap _ => true
  | CvalTypes.CVTop _ _ => false
  end.

Definition is_zmap (z : zone) : bool :=
  match z with
  | ZMap _ => true
  | ZTop _ _ => false
  end.

Definition zone_base_list (z : zone) : list base_id :=
  match z with
  | ZMap m => map fst m
  | ZTop _ _ => []
  end.

Lemma map_lookup_some_in : forall m b iv,
  CvalTypes.map_lookup b m = Some iv -> In b (map fst m).
Proof.
  induction m as [| [k v] r IH]; simpl; intros b iv H.
  - discriminate.
  - destruct (Z.eqb k b) eqn:E.
    + left. apply Z.eqb_eq. exact E.
    + destruct (Z.ltb b k); [discriminate | right; exact (IH b iv H)].
Qed.

Lemma gamma_aval_ptr_base : forall v b ofs,
  is_cvmap v = true -> gamma_aval v (CCPtr b ofs) -> In b (aval_base_list v).
Proof.
  intros [bs o | m] b ofs Hc Hg; simpl in Hc; [discriminate |].
  simpl in Hg. destruct Hg as [_ Hg].
  destruct (CvalTypes.map_lookup b m) as [iv |] eqn:E; [| contradiction].
  exact (map_lookup_some_in m b iv E).
Qed.

Lemma zone_base_list_sound : forall z b p,
  wf_zone z -> is_zmap z = true -> gamma_zone z b p -> In b (zone_base_list z).
Proof.
  intros [bs o | m] b p Hw Hz Hg; simpl in Hz; [discriminate |].
  simpl. destruct Hg as [s [E _]].
  exact (am_find_some_key _ b s m (proj1 Hw) E).
Qed.

(** A binding [k -> v] with dependency zone [z] is valid in [st]: [k]
    evaluates without alarm to a non-dangling value of [gamma v], and [z] is
    a footprint of [k]. *)
Definition key_valid (st : cmem) (k : sym_expr) (v : aval) (z : zone) : Prop :=
  (exists c, raw_eval st k = Some c /\ gamma_aval v c /\ nd st c) /\
  footprint z k st.

Definition live_same (st st' : cmem) : Prop :=
  forall b, cm_live st' b = cm_live st b.

(** Only the bases of [D] may change (cells or liveness). *)
Definition base_frame (D : list base_id) (st st' : cmem) : Prop :=
  forall b, ~ In b D ->
    cm_live st' b = cm_live st b /\ forall p, cm_cell st' b p = cm_cell st b p.

Lemma nd_live_same : forall st st' c, live_same st st' -> nd st c -> nd st' c.
Proof.
  intros st st' c Hl Hn. destruct c; simpl in *; try exact I.
  rewrite Hl. exact Hn.
Qed.

(** Frame theorem for a write confined to a zone. *)
Theorem key_valid_frame_zone : forall st st' k v z zw,
  key_valid st k v z ->
  zones_disjoint z zw ->
  agree_outside zw st st' ->
  live_same st st' ->
  key_valid st' k v z.
Proof.
  intros st st' k v z zw [[c [He [Hg Hn]]] Hf] Hd Ho Hl.
  pose proof (disjoint_agree_on z zw st st' Hd Ho) as Ha.
  split.
  - exists c. split; [rewrite (Hf st' Ha); exact He |].
    split; [exact Hg | exact (nd_live_same st st' c Hl Hn)].
  - exact (footprint_transport z k st st' Hf Ha).
Qed.

(** Frame theorem for a change confined to a set of bases (scope exit,
    [free], call effects on whole bases). *)
Theorem key_valid_frame_bases : forall st st' k v z D,
  key_valid st k v z ->
  is_cvmap v = true ->
  base_frame D st st' ->
  (forall b p, In b D -> ~ gamma_zone z b p) ->
  (forall b, In b D -> ~ In b (aval_base_list v)) ->
  key_valid st' k v z.
Proof.
  intros st st' k v z D [[c [He [Hg Hn]]] Hf] Hc Hb Hz Hv.
  assert (Ha : agree_on z st st').
  { intros b p Hzb. unfold cell.
    assert (Hnb : ~ In b D) by (intro Hin; exact (Hz b p Hin Hzb)).
    destruct (Hb b Hnb) as [Hl Hcell]. rewrite Hl, Hcell. reflexivity. }
  split.
  - exists c. split; [rewrite (Hf st' Ha); exact He |].
    split; [exact Hg |].
    destruct c as [zc | f | f | b ofs | bs]; simpl in *; try exact I.
    assert (Hnb : ~ In b D).
    { intro Hin. exact (Hv b Hin (gamma_aval_ptr_base v b ofs Hc Hg)). }
    rewrite (proj1 (Hb b Hnb)). exact Hn.
  - exact (footprint_transport z k st st' Hf Ha).
Qed.

(** ========================================================================= *)
(** Section 6: Key maps and reverse indexes                                   *)
(** ========================================================================= *)

Lemma sym_expr_eqb_refl : forall k, sym_expr_eqb k k = true.
Proof. intro k. apply sym_expr_eqb_eq. reflexivity. Qed.

Lemma sym_expr_eqb_neq : forall k1 k2, k1 <> k2 -> sym_expr_eqb k1 k2 = false.
Proof.
  intros k1 k2 Hne. destruct (sym_expr_eqb k1 k2) eqn:E; [| reflexivity].
  apply sym_expr_eqb_eq in E. contradiction.
Qed.

(** Maps from keys to data ([Hptmap.Make (HCE)]), kept in ascending key
    order by [kadd]. *)
Definition kmap (A : Type) : Type := list (sym_expr * A).

Fixpoint kfind {A : Type} (k : sym_expr) (m : kmap A) : option A :=
  match m with
  | [] => None
  | (k', a) :: r => if sym_expr_eqb k k' then Some a else kfind k r
  end.

Fixpoint kadd {A : Type} (k : sym_expr) (a : A) (m : kmap A) : kmap A :=
  match m with
  | [] => [(k, a)]
  | (k', a') :: r =>
      match sym_expr_cmp k k' with
      | Eq => (k, a) :: r
      | Lt => (k, a) :: (k', a') :: r
      | Gt => (k', a') :: kadd k a r
      end
  end.

Definition kremove {A : Type} (k : sym_expr) (m : kmap A) : kmap A :=
  filter (fun e => negb (sym_expr_eqb k (fst e))) m.

Lemma kfind_add_eq : forall A k (a : A) m, kfind k (kadd k a m) = Some a.
Proof.
  intros A k a m. induction m as [| [k' a'] r IH]; simpl.
  - rewrite sym_expr_eqb_refl. reflexivity.
  - destruct (sym_expr_cmp k k') eqn:E; simpl.
    + rewrite sym_expr_eqb_refl. reflexivity.
    + rewrite sym_expr_eqb_refl. reflexivity.
    + assert (Hne : sym_expr_eqb k k' = false).
      { unfold sym_expr_eqb. rewrite E. reflexivity. }
      rewrite Hne. exact IH.
Qed.

Lemma kfind_add_neq : forall A k k2 (a : A) m,
  k2 <> k -> kfind k2 (kadd k a m) = kfind k2 m.
Proof.
  intros A k k2 a m Hne. induction m as [| [k' a'] r IH]; simpl.
  - rewrite (sym_expr_eqb_neq _ _ Hne). reflexivity.
  - destruct (sym_expr_cmp k k') eqn:E; simpl.
    + apply sym_expr_cmp_eq in E. subst k'.
      rewrite (sym_expr_eqb_neq _ _ Hne). reflexivity.
    + rewrite (sym_expr_eqb_neq _ _ Hne). reflexivity.
    + destruct (sym_expr_eqb k2 k'); [reflexivity | exact IH].
Qed.

Lemma kfind_remove_eq : forall A k (m : kmap A), kfind k (kremove k m) = None.
Proof.
  intros A k m. unfold kremove. induction m as [| [k' a'] r IH]; simpl.
  - reflexivity.
  - destruct (sym_expr_eqb k k') eqn:E; simpl.
    + exact IH.
    + rewrite E. exact IH.
Qed.

Lemma kfind_remove_neq : forall A k k2 (m : kmap A),
  k2 <> k -> kfind k2 (kremove k m) = kfind k2 m.
Proof.
  intros A k k2 m Hne. unfold kremove. induction m as [| [k' a'] r IH]; simpl.
  - reflexivity.
  - destruct (sym_expr_eqb k k') eqn:E; simpl.
    + apply sym_expr_eqb_eq in E. subst k'.
      rewrite (sym_expr_eqb_neq _ _ Hne). exact IH.
    + destruct (sym_expr_eqb k2 k'); [reflexivity | exact IH].
Qed.

Lemma kfind_In : forall A k (a : A) m, kfind k m = Some a -> In (k, a) m.
Proof.
  intros A k a m. induction m as [| [k' a'] r IH]; simpl; intro H.
  - discriminate.
  - destruct (sym_expr_eqb k k') eqn:E.
    + apply sym_expr_eqb_eq in E. subst k'. inversion H; subst. left. reflexivity.
    + right. exact (IH H).
Qed.

(** Canonical form: strictly ascending keys. *)
Fixpoint ksorted {A : Type} (m : kmap A) : Prop :=
  match m with
  | [] => True
  | (k, _) :: r =>
      match r with
      | [] => True
      | (k2, _) :: _ => sym_expr_cmp k k2 = Lt /\ ksorted r
      end
  end.

Lemma ksorted_tail : forall A (e : sym_expr * A) m, ksorted (e :: m) -> ksorted m.
Proof.
  intros A [k a] m H. destruct m as [| [k2 a2] r]; simpl in *; [exact I | exact (proj2 H)].
Qed.

Theorem kadd_sorted : forall A k (a : A) m, ksorted m -> ksorted (kadd k a m).
Proof.
  intros A k a m. induction m as [| [k' a'] r IH]; intro Hs.
  - simpl. exact I.
  - simpl. destruct (sym_expr_cmp k k') eqn:E.
    + apply sym_expr_cmp_eq in E. subst k'. exact Hs.
    + split; [exact E | exact Hs].
    + assert (Hlt : sym_expr_cmp k' k = Lt).
      { rewrite sym_expr_cmp_antisym, E. reflexivity. }
      specialize (IH (ksorted_tail A (k', a') r Hs)).
      destruct r as [| [k2 a2] r2].
      * simpl. split; [exact Hlt | exact I].
      * simpl in Hs. destruct Hs as [H12 Hr].
        simpl in IH. simpl.
        destruct (sym_expr_cmp k k2) eqn:E2.
        -- split; [exact Hlt | exact IH].
        -- split; [exact Hlt | exact IH].
        -- split; [exact H12 | exact IH].
Qed.

Theorem kremove_sorted : forall A k (m : kmap A), ksorted m -> ksorted (kremove k m).
Proof.
  intros A k m. unfold kremove.
  assert (Hgen : forall (m : kmap A), ksorted m ->
            ksorted (filter (fun e => negb (sym_expr_eqb k (fst e))) m) /\
            forall k0 a0, ksorted ((k0, a0) :: m) ->
              ksorted ((k0, a0) :: filter (fun e => negb (sym_expr_eqb k (fst e))) m)).
  { induction m0 as [| [k' a'] r IH]; intro Hs.
    - simpl. split; [exact I | intros k0 a0 _; exact I].
    - destruct (IH (ksorted_tail A (k', a') r Hs)) as [IH1 IH2].
      simpl. destruct (sym_expr_eqb k k') eqn:E; simpl.
      + split; [exact IH1 |].
        intros k0 a0 H0. apply (IH2 k0 a0).
        destruct r as [| [k2 a2] r2]; [exact I |].
        simpl in H0. destruct H0 as [H01 [H12 Hr]].
        simpl. split; [exact (sym_expr_cmp_trans _ _ _ H01 H12) | exact Hr].
      + split; [exact (IH2 k' a' Hs) |].
        intros k0 a0 H0. simpl in H0. destruct H0 as [H01 _].
        split; [exact H01 | exact (IH2 k' a' Hs)]. }
  intro Hs. exact (proj1 (Hgen m Hs)).
Qed.

(** Key sets ([Hcexprs.HCESet]). *)
Definition kmem (k : sym_expr) (l : list sym_expr) : bool :=
  existsb (sym_expr_eqb k) l.

Lemma kmem_In : forall k l, kmem k l = true <-> In k l.
Proof.
  intros k l. unfold kmem. rewrite existsb_exists. split.
  - intros [x [Hin He]]. apply sym_expr_eqb_eq in He. subst. exact Hin.
  - intro Hin. exists k. split; [exact Hin | apply sym_expr_eqb_refl].
Qed.

Lemma kmem_false : forall k l, kmem k l = false <-> ~ In k l.
Proof.
  intros k l. rewrite <- kmem_In. destruct (kmem k l); split; intro H;
    try discriminate; try reflexivity; try (exfalso; apply H; reflexivity);
    try (intro H'; discriminate).
Qed.

(** Reverse indexes from bases to key sets ([Hcexprs.BaseToHCESet]).  The
    set bound to a base is the union of all its entries. *)
Definition bmap : Type := list (base_id * list sym_expr).

Definition bfind (b : base_id) (m : bmap) : list sym_expr :=
  flat_map (fun e => if Z.eqb b (fst e) then snd e else []) m.

Definition badd (b : base_id) (k : sym_expr) (m : bmap) : bmap :=
  if kmem k (bfind b m) then m else (b, [k]) :: m.

Definition badd_all (bs : list base_id) (k : sym_expr) (m : bmap) : bmap :=
  fold_left (fun acc b => badd b k acc) bs m.

Definition bremove (k : sym_expr) (m : bmap) : bmap :=
  map (fun e => (fst e, filter (fun k' => negb (sym_expr_eqb k k')) (snd e))) m.

Lemma bfind_badd_same : forall b k m, In k (bfind b (badd b k m)).
Proof.
  intros b k m. unfold badd. destruct (kmem k (bfind b m)) eqn:E.
  - apply kmem_In. exact E.
  - simpl. rewrite Z.eqb_refl. simpl. left. reflexivity.
Qed.

Lemma bfind_badd_mono : forall b k m b' k',
  In k' (bfind b' m) -> In k' (bfind b' (badd b k m)).
Proof.
  intros b k m b' k' H. unfold badd. destruct (kmem k (bfind b m)); [exact H |].
  simpl. apply in_or_app. right. exact H.
Qed.

Lemma bfind_badd_all_mono : forall bs k m b' k',
  In k' (bfind b' m) -> In k' (bfind b' (badd_all bs k m)).
Proof.
  induction bs as [| b r IH]; intros k m b' k' H; simpl.
  - exact H.
  - apply IH. apply bfind_badd_mono. exact H.
Qed.

Lemma bfind_badd_all_same : forall bs k m b,
  In b bs -> In k (bfind b (badd_all bs k m)).
Proof.
  induction bs as [| b0 r IH]; intros k m b Hin; simpl.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + subst b0. apply bfind_badd_all_mono. apply bfind_badd_same.
    + apply IH. exact Hin.
Qed.

Lemma bfind_bremove : forall k m b k',
  In k' (bfind b (bremove k m)) <-> In k' (bfind b m) /\ k' <> k.
Proof.
  intros k m b k'. unfold bfind, bremove.
  induction m as [| [b0 s] r IH]; simpl.
  - split; [contradiction | intros [H _]; exact H].
  - rewrite !in_app_iff, IH. destruct (Z.eqb b b0); simpl.
    + rewrite filter_In, negb_true_iff. split.
      * intros [[H1 H2] | [H1 H2]].
        -- split; [left; exact H1 |].
           intro Heq. subst k'. rewrite sym_expr_eqb_refl in H2. discriminate.
        -- split; [right; exact H1 | exact H2].
      * intros [[H1 | H1] H2].
        -- left. split; [exact H1 |].
           apply sym_expr_eqb_neq. intro Heq. apply H2. symmetry. exact Heq.
        -- right. split; assumption.
    + split.
      * intros [H | [H1 H2]]; [contradiction | split; [right; exact H1 | exact H2]].
      * intros [[H | H1] H2]; [contradiction | right; split; assumption].
Qed.

Lemma bfind_app : forall b m1 m2 k,
  In k (bfind b (m1 ++ m2)) <-> In k (bfind b m1) \/ In k (bfind b m2).
Proof.
  intros b m1 m2 k. unfold bfind. rewrite flat_map_app, in_app_iff. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 7: Abstract state, well-formedness, and concretization            *)
(** ========================================================================= *)

(** The four fields of [Symbolic_locs.Memory.memory]. *)
Record sl_state : Type := mk_sl_state {
  sl_values : kmap aval;
  sl_zones : kmap zone;
  sl_deps : bmap;
  sl_syn : bmap;
}.

(** Well-formedness.  [sl_deps] and [sl_syn] must contain the inverse of
    [sl_zones] and of the syntactic dependencies; they may contain more
    (Frama-C leaves non-minimal dependencies after [reuse] / [overwrite]). *)
Definition wf_state (sc : Z) (s : sl_state) : Prop :=
  (forall k v, kfind k (sl_values s) = Some v ->
     wf_aval sc v /\ is_cvmap v = true /\ expr_is_volatile k = false /\
     exists z, kfind k (sl_zones s) = Some z) /\
  (forall k z, kfind k (sl_zones s) = Some z -> wf_zone z /\ is_zmap z = true) /\
  (forall k v z b p,
     kfind k (sl_values s) = Some v -> kfind k (sl_zones s) = Some z ->
     gamma_zone z b p -> In k (bfind b (sl_deps s))) /\
  (forall k v b,
     kfind k (sl_values s) = Some v ->
     In b (key_vars k ++ aval_base_list v) -> In k (bfind b (sl_syn s))).

(** Concretization: every binding is valid. *)
Definition gamma_state (s : sl_state) (st : cmem) : Prop :=
  forall k v z,
    kfind k (sl_values s) = Some v -> kfind k (sl_zones s) = Some z ->
    key_valid st k v z.

(** Volatile cells may change at any time; a state whose zones avoid them
    is stable. *)
Theorem gamma_state_volatile_stable : forall s st st' (isvol : base_id -> Z -> bool),
  gamma_state s st ->
  (forall k z b p, kfind k (sl_zones s) = Some z -> gamma_zone z b p -> isvol b p = false) ->
  (forall b p, isvol b p = false -> cell st' b p = cell st b p) ->
  live_same st st' ->
  gamma_state s st'.
Proof.
  intros s st st' isvol Hg Hz Hh Hl k v z Hv Hzk.
  destruct (Hg k v z Hv Hzk) as [[c [He [Hgc Hn]]] Hf].
  assert (Ha : agree_on z st st').
  { intros b p Hzb. apply Hh. exact (Hz k z b p Hzk Hzb). }
  split.
  - exists c. split; [rewrite (Hf st' Ha); exact He |].
    split; [exact Hgc | exact (nd_live_same st st' c Hl Hn)].
  - exact (footprint_transport z k st st' Hf Ha).
Qed.
