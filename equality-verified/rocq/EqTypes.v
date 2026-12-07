(** * EqTypes: Frozen foundation for Equality_core (Frama-C 34.0~beta Eva equality domain).

    Defines:
    - Symbolic expressions [sym_expr] with scalar types, unary/binary/cast ops,
      lvalues ([ELVar], [ELMem]), address-of ([EAddrOf]), and volatile tags.
    - Total decidable equality and strict total order [sym_expr_cmp] with
      complete order-law proofs.
    - Bit-level concrete values [cval] (explicitly distinguishing IEEE-754
      +0.0 vs -0.0 and NaN bit patterns, signed vs unsigned integer types,
      and pointers), C99 [==] semantics [cval_c99_eq], and concrete evaluation
      [eval_sym_expr].
    - Memory-footprint dependency maps [dep_map] over [ModelVerified.ModelTypes.zone]
      and [ModelVerified.MemoryZone], with syntactic dependency extraction and
      the frame-separation lemma.
    - Canonical equivalence classes [eq_class] ([Trivial | NonTrivial]),
      pairwise-disjoint partitions [eq_set], well-formedness predicates
      [wf_eq_class] / [wf_eq_set], and concretization [gamma_eq_class] /
      [gamma_eq_set].
    - Domain state [eq_domain_state] mirroring [Equality_domain.Internal]
      (partition, dependency map, modified zone). *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From Stdlib Require OrderedType FMapAVL FMapFacts.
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

Inductive kill_type : Type :=
| KModified
| KDeleted.

Inductive call_init_mode : Type :=
| CallISCaller
| CallISFormals
| CallISEmpty.

Inductive trivial (A : Type) : Type :=
| Trivial
| NonTrivial (x : A).

Arguments Trivial {A}.
Arguments NonTrivial {A} _.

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
(** Section 3: Concrete bit-level values, C99 [==], and evaluation            *)
(** ========================================================================= *)

(** Concrete values preserve exact bit-level object representation:
    - [CVInt v bits signed]: normalized integer value with bit-width and sign.
    - [CVFloat bits64 is_double]: exact IEEE-754 bit pattern (distinguishing
      +0.0 = 0 from -0.0 = 2^63 / 2^31 and distinguishing NaN payloads).
    - [CVPtr base ofs]: pointer to [base] at byte offset [ofs]. *)
Inductive cval : Type :=
| CVInt (v : Z) (bits : Z) (signed : bool)
| CVFloat (bits64 : Z) (is_double : bool)
| CVPtr (base : Z) (ofs : Z).

Definition ieee_neg_zero (is_double : bool) : Z :=
  if is_double then Z.shiftl 1 63 else Z.shiftl 1 31.

Definition ieee_is_nan (bits64 : Z) (is_double : bool) : bool :=
  if is_double then
    let exp := Z.land (Z.shiftr bits64 52) 2047 in
    let frac := Z.land bits64 (Z.shiftl 1 52 - 1) in
    (exp =? 2047) && negb (frac =? 0)
  else
    let exp := Z.land (Z.shiftr bits64 23) 255 in
    let frac := Z.land bits64 (Z.shiftl 1 23 - 1) in
    (exp =? 255) && negb (frac =? 0).

Definition ieee_is_zero (bits64 : Z) (is_double : bool) : bool :=
  (bits64 =? 0) || (bits64 =? ieee_neg_zero is_double).

(** C99 [==] semantics on concrete values of matching scalar category.
    Returns [None] for incomparable pointers (different bases) or mismatched
    types; returns [Some true] for [+0.0 == -0.0] and [Some false] for
    [NaN == NaN]. *)
Definition cval_c99_eq (v1 v2 : cval) : option bool :=
  match v1, v2 with
  | CVInt a b1 s1, CVInt b b2 s2 =>
      if (b1 =? b2) && Bool.eqb s1 s2 then Some (a =? b) else None
  | CVFloat a d1, CVFloat b d2 =>
      if Bool.eqb d1 d2 then
        if ieee_is_nan a d1 || ieee_is_nan b d2 then Some false
        else if ieee_is_zero a d1 && ieee_is_zero b d2 then Some true
        else Some (a =? b)
      else None
  | CVPtr b1 o1, CVPtr b2 o2 =>
      if b1 =? b2 then Some (o1 =? o2) else None
  | _, _ => None
  end.

(** Bit-level equality safety predicate: C99 [==] implies bit-level equality
    when neither operand is a +/-0.0 pair (and types match). *)
Definition cval_eq_implies_bit_eq (v1 v2 : cval) : Prop :=
  cval_c99_eq v1 v2 = Some true -> v1 = v2.

Theorem cval_c99_eq_bit_eq_safe : forall v1 v2,
  (match v1, v2 with
   | CVFloat a d1, CVFloat b d2 =>
       ~ (ieee_is_zero a d1 = true /\ ieee_is_zero b d2 = true /\ a <> b)
   | _, _ => True
   end) ->
  cval_c99_eq v1 v2 = Some true -> v1 = v2.
Proof.
  intros v1 v2 Hsafe Heq.
  destruct v1 as [a1 b1 s1 | a1 d1 | p1 o1], v2 as [a2 b2 s2 | a2 d2 | p2 o2];
    simpl in Heq; try discriminate.
  - destruct ((b1 =? b2) && Bool.eqb s1 s2) eqn:Et; [| discriminate].
    apply andb_true_iff in Et as [Hb Hs].
    apply Z.eqb_eq in Hb. apply Bool.eqb_prop in Hs.
    inversion Heq as [Hv]. apply Z.eqb_eq in Hv. subst. reflexivity.
  - destruct (Bool.eqb d1 d2) eqn:Ed; [| discriminate].
    apply Bool.eqb_prop in Ed. subst.
    destruct (ieee_is_nan a1 d2 || ieee_is_nan a2 d2) eqn:Enan;
      [discriminate |].
    destruct (ieee_is_zero a1 d2 && ieee_is_zero a2 d2) eqn:Ez.
    + apply andb_true_iff in Ez as [Hz1 Hz2].
      destruct (Z.eq_dec a1 a2) as [He | Hne].
      * subst. reflexivity.
      * exfalso. apply Hsafe. auto.
    + inversion Heq as [Hb]. apply Z.eqb_eq in Hb. subst. reflexivity.
  - destruct (p1 =? p2) eqn:Eb; [| discriminate].
    apply Z.eqb_eq in Eb. inversion Heq as [Ho]. apply Z.eqb_eq in Ho.
    subst. reflexivity.
Qed.

(** Integer modular wrap to C bit-width and signedness. *)
Definition wrap_int (v bits : Z) (signed : bool) : Z :=
  if bits <=? 0 then v
  else
    let m := Z.pow 2 bits in
    let u := Z.modulo v m in
    if signed then
      let half := Z.pow 2 (bits - 1) in
      if u <? half then u else u - m
    else u.

Definition eval_unop (op : unop) (v : cval) (ty : scalar_ty) : option cval :=
  match op, v, ty with
  | UNeg, CVInt a _ _, TyInt bits s => Some (CVInt (wrap_int (- a) bits s) bits s)
  | UBitNot, CVInt a _ _, TyInt bits s => Some (CVInt (wrap_int (Z.lnot a) bits s) bits s)
  | ULNot, CVInt a _ _, TyInt bits s =>
      Some (CVInt (if a =? 0 then 1 else 0) bits s)
  | _, _, _ => None
  end.

Definition eval_binop (op : binop) (v1 v2 : cval) (ty : scalar_ty) : option cval :=
  match op, v1, v2, ty with
  | BAdd, CVInt a _ _, CVInt b _ _, TyInt bits s =>
      Some (CVInt (wrap_int (a + b) bits s) bits s)
  | BSub, CVInt a _ _, CVInt b _ _, TyInt bits s =>
      Some (CVInt (wrap_int (a - b) bits s) bits s)
  | BMul, CVInt a _ _, CVInt b _ _, TyInt bits s =>
      Some (CVInt (wrap_int (a * b) bits s) bits s)
  | BDiv, CVInt a _ _, CVInt b _ _, TyInt bits s =>
      if b =? 0 then None else Some (CVInt (wrap_int (Z.quot a b) bits s) bits s)
  | BMod, CVInt a _ _, CVInt b _ _, TyInt bits s =>
      if b =? 0 then None else Some (CVInt (wrap_int (Z.rem a b) bits s) bits s)
  | BBitAnd, CVInt a _ _, CVInt b _ _, TyInt bits s =>
      Some (CVInt (wrap_int (Z.land a b) bits s) bits s)
  | BBitOr, CVInt a _ _, CVInt b _ _, TyInt bits s =>
      Some (CVInt (wrap_int (Z.lor a b) bits s) bits s)
  | BBitXor, CVInt a _ _, CVInt b _ _, TyInt bits s =>
      Some (CVInt (wrap_int (Z.lxor a b) bits s) bits s)
  | BAdd, CVPtr base ofs, CVInt d _ _, TyPtr =>
      Some (CVPtr base (ofs + d))
  | BSub, CVPtr base ofs, CVInt d _ _, TyPtr =>
      Some (CVPtr base (ofs - d))
  | BEq, _, _, TyInt bits s =>
      match cval_c99_eq v1 v2 with
      | Some true => Some (CVInt 1 bits s)
      | Some false => Some (CVInt 0 bits s)
      | None => None
      end
  | BNe, _, _, TyInt bits s =>
      match cval_c99_eq v1 v2 with
      | Some true => Some (CVInt 0 bits s)
      | Some false => Some (CVInt 1 bits s)
      | None => None
      end
  | BLt, CVInt a b1 s1, CVInt b b2 s2, TyInt bits s =>
      if (b1 =? b2) && Bool.eqb s1 s2 then
        Some (CVInt (if a <? b then 1 else 0) bits s)
      else None
  | BLe, CVInt a b1 s1, CVInt b b2 s2, TyInt bits s =>
      if (b1 =? b2) && Bool.eqb s1 s2 then
        Some (CVInt (if a <=? b then 1 else 0) bits s)
      else None
  | BGt, CVInt a b1 s1, CVInt b b2 s2, TyInt bits s =>
      if (b1 =? b2) && Bool.eqb s1 s2 then
        Some (CVInt (if b <? a then 1 else 0) bits s)
      else None
  | BGe, CVInt a b1 s1, CVInt b b2 s2, TyInt bits s =>
      if (b1 =? b2) && Bool.eqb s1 s2 then
        Some (CVInt (if b <=? a then 1 else 0) bits s)
      else None
  | _, _, _, _ => None
  end.

Definition eval_cast (ty : scalar_ty) (v : cval) : option cval :=
  match ty, v with
  | TyInt bits s, CVInt a _ _ => Some (CVInt (wrap_int a bits s) bits s)
  | TyFloat d, CVFloat bits64 d' =>
      if Bool.eqb d d' then Some (CVFloat bits64 d) else None
  | TyPtr, CVPtr b o => Some (CVPtr b o)
  | _, _ => None
  end.

(** Concrete memory state: maps [(base_id, bit_or_byte_offset)] to stored value. *)
Definition cstate : Type := base_id -> Z -> option cval.

Definition cstate_write (st : cstate) (b : base_id) (ofs : Z) (v : cval) : cstate :=
  fun b' ofs' => if (b' =? b) && (ofs' =? ofs) then Some v else st b' ofs'.

Fixpoint eval_sym_expr (st : cstate) (e : sym_expr) : option cval :=
  match e with
  | EConstInt v bits s => Some (CVInt (wrap_int v bits s) bits s)
  | EConstFloat bits64 d => Some (CVFloat bits64 d)
  | ELVar vid _ _ => st vid 0
  | ELMem ptr _ _ =>
      match eval_sym_expr st ptr with
      | Some (CVPtr b ofs) => st b ofs
      | _ => None
      end
  | EAddrOf lv =>
      match lv with
      | ELVar vid _ _ => Some (CVPtr vid 0)
      | ELMem ptr _ _ =>
          match eval_sym_expr st ptr with
          | Some (CVPtr b ofs) => Some (CVPtr b ofs)
          | _ => None
          end
      | _ => None
      end
  | EUnOp op e1 ty =>
      match eval_sym_expr st e1 with
      | Some v1 => eval_unop op v1 ty
      | None => None
      end
  | EBinOp op e1 e2 ty =>
      match eval_sym_expr st e1, eval_sym_expr st e2 with
      | Some v1, Some v2 => eval_binop op v1 v2 ty
      | _, _ => None
      end
  | ECast ty e1 =>
      match eval_sym_expr st e1 with
      | Some v1 => eval_cast ty v1
      | None => None
      end
  end.

(** ========================================================================= *)
(** Section 4: Memory-footprint dependency maps over [ModelTypes.zone]        *)
(** ========================================================================= *)

(** [sym_expr] under [sym_expr_cmp] as a Stdlib [OrderedType] (Leibniz
    equality), the key order of the dependency maps. *)
Lemma sym_expr_cmp_gt_lt_swap : forall x y, sym_expr_cmp x y = Gt -> sym_expr_cmp y x = Lt.
Proof. intros x y H. rewrite sym_expr_cmp_antisym, H. reflexivity. Qed.

Module SymExprOT <: OrderedType.OrderedType.
  Definition t := sym_expr.
  Definition eq := @Logic.eq sym_expr.
  Definition lt := sym_expr_lt.
  Lemma eq_refl : forall x : t, eq x x.
  Proof. intros x. reflexivity. Qed.
  Lemma eq_sym : forall x y : t, eq x y -> eq y x.
  Proof. intros x y H. symmetry. exact H. Qed.
  Lemma eq_trans : forall x y z : t, eq x y -> eq y z -> eq x z.
  Proof. intros x y z H1 H2. exact (Logic.eq_trans H1 H2). Qed.
  Lemma lt_trans : forall x y z : t, lt x y -> lt y z -> lt x z.
  Proof. exact sym_expr_cmp_trans. Qed.
  Lemma lt_not_eq : forall x y : t, lt x y -> ~ eq x y.
  Proof.
    intros x y H E. unfold eq in E. subst y. unfold lt, sym_expr_lt in H.
    rewrite sym_expr_cmp_refl in H. discriminate.
  Qed.
  Definition compare (x y : t) : OrderedType.Compare lt eq x y :=
    match sym_expr_cmp x y as c return sym_expr_cmp x y = c -> OrderedType.Compare lt eq x y with
    | Lt => fun H => OrderedType.LT H
    | Eq => fun H => OrderedType.EQ (proj1 (sym_expr_cmp_eq x y) H)
    | Gt => fun H => OrderedType.GT (sym_expr_cmp_gt_lt_swap x y H)
    end Logic.eq_refl.
  (** Transparent (extraction never reaches an opaque proof body). *)
  Definition eq_dec (x y : t) : {eq x y} + {~ eq x y} :=
    match sym_expr_eqb x y as b return sym_expr_eqb x y = b -> {eq x y} + {~ eq x y} with
    | true => fun H => left (proj1 (sym_expr_eqb_eq x y) H)
    | false => fun H => right (fun E => Bool.diff_false_true
                                 (Logic.eq_trans (Logic.eq_sym H) (proj2 (sym_expr_eqb_eq x y) E)))
    end Logic.eq_refl.
End SymExprOT.

(** Dependency maps are balanced binary search trees (Stdlib [FMapAVL])
    from lvalue keys to their footprint zone: logarithmic lookup and update,
    where the sorted association list of the first version cost O(n) per
    lookup and drove the scaling wall of [eqs_kill_zone]. *)
Module DM := FMapAVL.Make(SymExprOT).
Module DMF := FMapFacts.Facts DM.

Definition dep_map : Type := DM.t zone.

Definition dep_empty : dep_map := DM.empty zone.

Definition dep_find (e : sym_expr) (dm : dep_map) : option zone := DM.find e dm.

Definition dep_add (e : sym_expr) (z : zone) (dm : dep_map) : dep_map := DM.add e z dm.

Definition dep_remove (e : sym_expr) (dm : dep_map) : dep_map := DM.remove e dm.

(** The bindings in increasing key order (canonical). *)
Definition dep_bindings (dm : dep_map) : list (sym_expr * zone) := DM.elements dm.

Lemma dep_find_empty : forall e, dep_find e dep_empty = None.
Proof. intros e. apply DMF.empty_o. Qed.

Lemma dep_find_add : forall e z dm k,
  dep_find k (dep_add e z dm) = if sym_expr_eqb k e then Some z else dep_find k dm.
Proof.
  intros e z dm k. unfold dep_find, dep_add. rewrite DMF.add_o.
  destruct (DM.E.eq_dec e k) as [E|E]; destruct (sym_expr_eqb k e) eqn:B; try reflexivity.
  all: exfalso; first [ apply sym_expr_eqb_eq in B; apply E; symmetry; exact B
                     | assert (k = e) as Hk by (symmetry; exact E); apply sym_expr_eqb_eq in Hk; congruence ].
Qed.

Lemma dep_find_remove : forall e dm k,
  dep_find k (dep_remove e dm) = if sym_expr_eqb k e then None else dep_find k dm.
Proof.
  intros e dm k. unfold dep_find, dep_remove. rewrite DMF.remove_o.
  destruct (DM.E.eq_dec e k) as [E|E]; destruct (sym_expr_eqb k e) eqn:B; try reflexivity.
  all: exfalso; first [ apply sym_expr_eqb_eq in B; apply E; symmetry; exact B
                     | assert (k = e) as Hk by (symmetry; exact E); apply sym_expr_eqb_eq in Hk; congruence ].
Qed.

Lemma dep_find_bindings : forall e z dm, dep_find e dm = Some z <-> In (e, z) (dep_bindings dm).
Proof.
  intros e z dm. unfold dep_find, dep_bindings.
  rewrite <- DMF.find_mapsto_iff, DMF.elements_mapsto_iff, SetoidList.InA_alt.
  split.
  - intros [[k' z'] [[E1 E2] I]]. simpl in E1, E2. unfold DM.E.eq, SymExprOT.eq in E1. subst. exact I.
  - intros I. exists (e, z). split; [split; reflexivity | exact I].
Qed.

(** Memory footprint of an expression given a dependency map for lvalues.
    Note: for [EAddrOf (ELVar _ _ _)] the address is constant (no memory read),
    whereas for [EAddrOf (ELMem ptr _ _)] it depends on [ptr]'s footprint! *)
Fixpoint expr_deps (dm : dep_map) (e : sym_expr) : zone :=
  match e with
  | EConstInt _ _ _ | EConstFloat _ _ => z_bottom
  | ELVar _ _ _ =>
      match dep_find e dm with
      | Some z => z
      | None => z_top
      end
  | ELMem ptr _ _ =>
      let z_cell := match dep_find e dm with Some z => z | None => z_top end in
      z_join z_cell (expr_deps dm ptr)
  | EAddrOf lv =>
      match lv with
      | ELVar _ _ _ => z_bottom
      | ELMem ptr _ _ => expr_deps dm ptr
      | _ => z_bottom
      end
  | EUnOp _ e1 _ => expr_deps dm e1
  | EBinOp _ e1 e2 _ => z_join (expr_deps dm e1) (expr_deps dm e2)
  | ECast _ e1 => expr_deps dm e1
  end.

(** Soundness of a dependency map on a concrete state: every lvalue read
    location [(b, ofs)] is covered by [expr_deps dm lv]. *)
Definition dep_map_sound (dm : dep_map) (st : cstate) : Prop :=
  (forall vid ty vol,
     gamma_zone (expr_deps dm (ELVar vid ty vol)) vid 0) /\
  (forall ptr ty vol b ofs,
     eval_sym_expr st ptr = Some (CVPtr b ofs) ->
     gamma_zone (expr_deps dm (ELMem ptr ty vol)) b ofs).

(** Concrete states agree outside zone [z]. *)
Definition cstate_agree_outside (z : zone) (st1 st2 : cstate) : Prop :=
  forall b p, ~ gamma_zone z b p -> st1 b p = st2 b p.

(** Disjointness of two zones at the concretization level. *)
Definition zones_disjoint (z1 z2 : zone) : Prop :=
  forall b p, gamma_zone z1 b p -> gamma_zone z2 b p -> False.

Lemma z_join_disjoint_l : forall z1 z2 z,
  wf_zone z1 -> wf_zone z2 ->
  zones_disjoint (z_join z1 z2) z -> zones_disjoint z1 z.
Proof.
  intros z1 z2 z Hw1 Hw2 Hd b p H1 Hz.
  apply (Hd b p); [| exact Hz].
  apply (z_join_sound z1 z2 b p Hw1 Hw2). left. exact H1.
Qed.

Lemma z_join_disjoint_r : forall z1 z2 z,
  wf_zone z1 -> wf_zone z2 ->
  zones_disjoint (z_join z1 z2) z -> zones_disjoint z2 z.
Proof.
  intros z1 z2 z Hw1 Hw2 Hd b p H2 Hz.
  apply (Hd b p); [| exact Hz].
  apply (z_join_sound z1 z2 b p Hw1 Hw2). right. exact H2.
Qed.

Definition wf_dep_map (dm : dep_map) : Prop :=
  forall e z, dep_find e dm = Some z -> wf_zone z.

Lemma dep_find_wf : forall dm e z,
  wf_dep_map dm -> dep_find e dm = Some z -> wf_zone z.
Proof. intros dm e z Hw Hf. exact (Hw e z Hf). Qed.

Lemma dep_empty_wf : wf_dep_map dep_empty.
Proof. intros e z H. rewrite dep_find_empty in H. discriminate. Qed.

Lemma dep_add_wf : forall e z dm,
  wf_zone z -> wf_dep_map dm -> wf_dep_map (dep_add e z dm).
Proof.
  intros e z dm Hwz Hw k zk Hf. rewrite dep_find_add in Hf.
  destruct (sym_expr_eqb k e); [inversion Hf; subst; exact Hwz | exact (Hw k zk Hf)].
Qed.

Lemma expr_deps_wf : forall dm e,
  wf_dep_map dm -> wf_zone (expr_deps dm e).
Proof.
  intros dm e Hw.
  cut (wf_zone (expr_deps dm e) /\
       match e with ELMem p _ _ => wf_zone (expr_deps dm p) | _ => True end).
  { intros [H _]. exact H. }
  induction e; simpl; split; try exact I; try exact z_bottom_wf.
  - destruct (dep_find _ dm) eqn:E; [exact (dep_find_wf _ _ _ Hw E) | exact z_top_wf].
  - apply z_join_wf.
    + destruct (dep_find _ dm) eqn:E; [exact (dep_find_wf _ _ _ Hw E) | exact z_top_wf].
    + exact (proj1 IHe).
  - exact (proj1 IHe).
  - destruct e; try exact z_bottom_wf. exact (proj2 IHe).
  - exact (proj1 IHe).
  - apply z_join_wf; [exact (proj1 IHe1) | exact (proj1 IHe2)].
  - exact (proj1 IHe).
Qed.

(** Frame separation theorem: if [st1] and [st2] agree outside [zw], and
    [expr_deps dm e] is disjoint from [zw], then [eval_sym_expr st1 e = eval_sym_expr st2 e]. *)
Theorem eval_sym_expr_frame : forall dm st1 st2 zw e,
  wf_dep_map dm ->
  dep_map_sound dm st1 ->
  cstate_agree_outside zw st1 st2 ->
  zones_disjoint (expr_deps dm e) zw ->
  eval_sym_expr st1 e = eval_sym_expr st2 e.
Proof.
  intros dm st1 st2 zw e Hw [Hsvar Hsmem] Hagree.
  cut ((zones_disjoint (expr_deps dm e) zw -> eval_sym_expr st1 e = eval_sym_expr st2 e) /\
       match e with
       | ELMem p _ _ =>
           zones_disjoint (expr_deps dm p) zw -> eval_sym_expr st1 p = eval_sym_expr st2 p
       | _ => True
       end).
  { intros [H _]. exact H. }
  induction e; simpl; split; try exact I; intro Hdisj; try reflexivity.
  - apply Hagree. intro Hzw.
    apply (Hdisj vid 0); [apply Hsvar | exact Hzw].
  - destruct IHe as [IHp _].
    assert (Hdisj_p : zones_disjoint (expr_deps dm e) zw).
    { destruct (dep_find (ELMem e ty vol) dm) eqn:Ef.
      - exact (z_join_disjoint_r z (expr_deps dm e) zw
                 (dep_find_wf _ _ _ Hw Ef) (expr_deps_wf _ _ Hw) Hdisj).
      - exact (z_join_disjoint_r z_top (expr_deps dm e) zw
                 z_top_wf (expr_deps_wf _ _ Hw) Hdisj). }
    rewrite <- (IHp Hdisj_p).
    destruct (eval_sym_expr st1 e) as [v |] eqn:Ev; [| reflexivity].
    destruct v as [? ? ? | ? ? | b_ptr o_ptr]; try reflexivity.
    apply Hagree. intro Hzw.
    apply (Hdisj b_ptr o_ptr); [| exact Hzw].
    exact (Hsmem e ty vol b_ptr o_ptr Ev).
  - exact (proj1 IHe Hdisj).
  - destruct e; try reflexivity.
    rewrite <- (proj2 IHe Hdisj). reflexivity.
  - rewrite <- (proj1 IHe Hdisj). reflexivity.
  - assert (H1 : zones_disjoint (expr_deps dm e1) zw).
    { exact (z_join_disjoint_l (expr_deps dm e1) (expr_deps dm e2) zw
               (expr_deps_wf dm e1 Hw) (expr_deps_wf dm e2 Hw) Hdisj). }
    assert (H2 : zones_disjoint (expr_deps dm e2) zw).
    { exact (z_join_disjoint_r (expr_deps dm e1) (expr_deps dm e2) zw
               (expr_deps_wf dm e1 Hw) (expr_deps_wf dm e2 Hw) Hdisj). }
    rewrite <- (proj1 IHe1 H1), <- (proj1 IHe2 H2). reflexivity.
  - rewrite <- (proj1 IHe Hdisj). reflexivity.
Qed.

(** ========================================================================= *)
(** Section 5: Canonical equivalence classes, partitions, and concretization  *)
(** ========================================================================= *)

(** Strictly ascending sorted list of symbolic expressions under [sym_expr_cmp]. *)
Fixpoint strictly_sorted_exprs (l : list sym_expr) : Prop :=
  match l with
  | [] => True
  | x :: rest =>
      match rest with
      | [] => True
      | y :: _ => sym_expr_lt x y /\ strictly_sorted_exprs rest
      end
  end.

Definition eq_class : Type := list sym_expr.

Definition wf_eq_class (c : eq_class) : Prop :=
  strictly_sorted_exprs c /\ (2 <= length c)%nat.

Definition eq_set : Type := list eq_class.

Fixpoint strictly_sorted_heads (s : eq_set) : Prop :=
  match s with
  | [] => True
  | c1 :: rest =>
      match rest with
      | [] => True
      | c2 :: _ =>
          match c1, c2 with
          | h1 :: _, h2 :: _ => sym_expr_lt h1 h2 /\ strictly_sorted_heads rest
          | _, _ => False
          end
      end
  end.

Definition pairwise_disjoint (s : eq_set) : Prop :=
  forall i j c1 c2 e,
    nth_error s i = Some c1 ->
    nth_error s j = Some c2 ->
    In e c1 -> In e c2 -> i = j.

Definition wf_eq_set (s : eq_set) : Prop :=
  Forall wf_eq_class s /\ pairwise_disjoint s /\ strictly_sorted_heads s.

(** Concretization: every pair of expressions in the same equivalence class
    evaluates to the identical bit-level [option cval] in concrete state [st]. *)
Definition gamma_eq_class (c : eq_class) (st : cstate) : Prop :=
  forall e1 e2, In e1 c -> In e2 c -> eval_sym_expr st e1 = eval_sym_expr st e2.

Definition gamma_eq_set (s : eq_set) (st : cstate) : Prop :=
  Forall (fun c => gamma_eq_class c st) s.

(** Full domain state mirroring [Equality_domain.Internal]:
    partition of equalities + dependency map + modified memory zone. *)
Record eq_domain_state : Type := mk_eq_domain_state {
  eds_eqs : eq_set;
  eds_deps : dep_map;
  eds_modified : zone;
}.

Definition wf_eq_domain_state (s : eq_domain_state) : Prop :=
  wf_eq_set (eds_eqs s) /\
  wf_dep_map (eds_deps s) /\
  wf_zone (eds_modified s).

Definition gamma_eq_domain (s : eq_domain_state) (st : cstate) : Prop :=
  gamma_eq_set (eds_eqs s) st /\ dep_map_sound (eds_deps s) st.
