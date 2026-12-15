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
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptCombine HptPredicates.
From OffsetmapVerified Require Import IntIntervals.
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
(** Section 4: Pure expression hashing, sorted buckets, and HptmapVerified    *)
(**            dependency maps over [ModelTypes.zone]                         *)
(** ========================================================================= *)

(** Pure 30-bit non-negative structural hash of [sym_expr].
    All intermediate arithmetic fits in unboxed 63-bit OCaml Zarith ints.
    High bits of [EConstFloat] are mixed so [+0.0] and [-0.0] hash distinctly,
    and buckets are collision-safe via exact [sym_expr_cmp]. *)
Definition hash_mask : Z := 1073741823.

Definition hash_mix (h x : Z) : Z :=
  Z.land (Z.lxor (h * 65599) (Z.land x hash_mask)) hash_mask.

Definition hash_z64 (h v : Z) : Z :=
  let h1 := hash_mix h v in
  let h2 := hash_mix h1 (Z.shiftr v 30) in
  hash_mix h2 (Z.shiftr v 60).

Definition hash_bool (b : bool) : Z := if b then 1 else 0.

Definition hash_scalar_ty (t : scalar_ty) : Z :=
  match t with
  | TyInt bits s => hash_mix (hash_mix 1 bits) (hash_bool s)
  | TyFloat d => hash_mix 2 (hash_bool d)
  | TyPtr => 3
  end.

Fixpoint sym_expr_hash (e : sym_expr) : Z :=
  match e with
  | EConstInt v bits s =>
      hash_mix (hash_mix (hash_z64 11 v) bits) (hash_bool s)
  | EConstFloat bits64 d =>
      hash_mix (hash_z64 12 bits64) (hash_bool d)
  | ELVar vid ty vol =>
      hash_mix (hash_mix (hash_mix 13 vid) (hash_scalar_ty ty)) (hash_bool vol)
  | ELMem ptr ty vol =>
      hash_mix (hash_mix (hash_mix 14 (sym_expr_hash ptr)) (hash_scalar_ty ty)) (hash_bool vol)
  | EAddrOf lv =>
      hash_mix 15 (sym_expr_hash lv)
  | EUnOp op a ty =>
      hash_mix (hash_mix (hash_mix 16 (unop_tag op)) (sym_expr_hash a)) (hash_scalar_ty ty)
  | EBinOp op a b ty =>
      hash_mix (hash_mix (hash_mix (hash_mix 17 (binop_tag op)) (sym_expr_hash a))
                  (sym_expr_hash b)) (hash_scalar_ty ty)
  | ECast ty a =>
      hash_mix (hash_mix 18 (hash_scalar_ty ty)) (sym_expr_hash a)
  end.

(** Structural boolean equality on [zone] (for idempotent Patricia-tree merge
    combinators and fast no-op [dep_add] checks). *)
Fixpoint zpair_list_eqb (l1 l2 : list (Z * Z)) : bool :=
  match l1, l2 with
  | [], [] => true
  | (a1, b1) :: r1, (a2, b2) :: r2 =>
      Z.eqb a1 a2 && Z.eqb b1 b2 && zpair_list_eqb r1 r2
  | _, _ => false
  end.

Definition itvs_eqb (i1 i2 : int_intervals) : bool :=
  match i1, i2 with
  | IItvBot, IItvBot => true
  | IItvTop, IItvTop => true
  | IItvList l1, IItvList l2 => zpair_list_eqb l1 l2
  | _, _ => false
  end.

Fixpoint zlist_eqb (l1 l2 : list Z) : bool :=
  match l1, l2 with
  | [], [] => true
  | a1 :: r1, a2 :: r2 => Z.eqb a1 a2 && zlist_eqb r1 r2
  | _, _ => false
  end.

Definition bs_eqb (b1 b2 : base_set) : bool :=
  match b1, b2 with
  | CvalTypes.BSTop, CvalTypes.BSTop => true
  | CvalTypes.BSFin l1, CvalTypes.BSFin l2 => zlist_eqb l1 l2
  | _, _ => false
  end.

Fixpoint zmap_eqb (m1 m2 : list (base_id * int_intervals)) : bool :=
  match m1, m2 with
  | [], [] => true
  | (k1, i1) :: r1, (k2, i2) :: r2 =>
      Z.eqb k1 k2 && itvs_eqb i1 i2 && zmap_eqb r1 r2
  | _, _ => false
  end.

Definition zone_eqb (z1 z2 : zone) : bool :=
  match z1, z2 with
  | ZTop s1 o1, ZTop s2 o2 => bs_eqb s1 s2 && Z.eqb o1 o2
  | ZMap m1, ZMap m2 => zmap_eqb m1 m2
  | _, _ => false
  end.

Lemma zpair_list_eqb_eq : forall l1 l2, zpair_list_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [| [a1 b1] r1 IH]; intros [| [a2 b2] r2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H as [Hab Hr].
    apply andb_true_iff in Hab as [Ha Hb].
    apply Z.eqb_eq in Ha. apply Z.eqb_eq in Hb. apply IH in Hr. congruence.
  - inversion H; subst. rewrite !Z.eqb_refl. apply IH. reflexivity.
Qed.

Lemma itvs_eqb_eq : forall i1 i2, itvs_eqb i1 i2 = true <-> i1 = i2.
Proof.
  intros [| | l1] [| | l2]; simpl; split; intro H; try reflexivity; try discriminate.
  - apply zpair_list_eqb_eq in H. congruence.
  - inversion H; subst. apply zpair_list_eqb_eq. reflexivity.
Qed.

Lemma zlist_eqb_eq : forall l1 l2, zlist_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [| a1 r1 IH]; intros [| a2 r2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H as [Ha Hr].
    apply Z.eqb_eq in Ha. apply IH in Hr. congruence.
  - inversion H; subst. rewrite Z.eqb_refl. apply IH. reflexivity.
Qed.

Lemma bs_eqb_eq : forall b1 b2, bs_eqb b1 b2 = true <-> b1 = b2.
Proof.
  intros [| l1] [| l2]; simpl; split; intro H; try reflexivity; try discriminate.
  - apply zlist_eqb_eq in H. congruence.
  - inversion H; subst. apply zlist_eqb_eq. reflexivity.
Qed.

Lemma zmap_eqb_eq : forall m1 m2, zmap_eqb m1 m2 = true <-> m1 = m2.
Proof.
  induction m1 as [| [k1 i1] r1 IH]; intros [| [k2 i2] r2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H as [Hki Hr].
    apply andb_true_iff in Hki as [Hk Hi].
    apply Z.eqb_eq in Hk. apply itvs_eqb_eq in Hi. apply IH in Hr. congruence.
  - inversion H; subst. rewrite Z.eqb_refl.
    assert (Hi : itvs_eqb i2 i2 = true) by (apply itvs_eqb_eq; reflexivity).
    rewrite Hi. apply IH. reflexivity.
Qed.

Lemma zone_eqb_eq : forall z1 z2, zone_eqb z1 z2 = true <-> z1 = z2.
Proof.
  intros [s1 o1 | m1] [s2 o2 | m2]; simpl; split; intro H; try reflexivity; try discriminate.
  - apply andb_true_iff in H as [Hs Ho].
    apply bs_eqb_eq in Hs. apply Z.eqb_eq in Ho. congruence.
  - inversion H; subst. rewrite Z.eqb_refl.
    assert (Hs : bs_eqb s2 s2 = true) by (apply bs_eqb_eq; reflexivity).
    rewrite Hs. reflexivity.
  - apply zmap_eqb_eq in H. congruence.
  - inversion H; subst. apply zmap_eqb_eq. reflexivity.
Qed.

Lemma zone_eqb_refl : forall z, zone_eqb z z = true.
Proof. intro z. apply zone_eqb_eq. reflexivity. Qed.

(** Strictly ascending sorted association list keyed by [sym_expr]. *)
Fixpoint strictly_sorted_alist {V : Type} (l : list (sym_expr * V)) : Prop :=
  match l with
  | [] => True
  | (x, _) :: rest =>
      match rest with
      | [] => True
      | (y, _) :: _ => sym_expr_lt x y /\ strictly_sorted_alist rest
      end
  end.

Lemma sym_expr_cmp_gt_lt_swap : forall x y, sym_expr_cmp x y = Gt -> sym_expr_cmp y x = Lt.
Proof. intros x y H. rewrite sym_expr_cmp_antisym, H. reflexivity. Qed.

Lemma strictly_sorted_alist_tail : forall {V : Type} x (v : V) l,
  strictly_sorted_alist ((x, v) :: l) -> strictly_sorted_alist l.
Proof.
  intros V x v [| [y w] r] H; simpl in *; [exact I | exact (proj2 H)].
Qed.

Lemma strictly_sorted_alist_hd_lt : forall {V : Type} x (v : V) l y (w : V),
  strictly_sorted_alist ((x, v) :: l) -> In (y, w) l -> sym_expr_lt x y.
Proof.
  intros V x v l. revert x v.
  induction l as [| [z u] r IH]; intros x v y w Hs Hin; [contradiction |].
  destruct Hs as [Hlt Hr]. simpl in Hin. destruct Hin as [Heq | Hin].
  - inversion Heq; subst. exact Hlt.
  - exact (sym_expr_cmp_trans x z y Hlt (IH z u y w Hr Hin)).
Qed.

Lemma strictly_sorted_alist_cons_iff : forall {V : Type} x (v : V) l,
  strictly_sorted_alist ((x, v) :: l) <->
  strictly_sorted_alist l /\ (forall y w, In (y, w) l -> sym_expr_lt x y).
Proof.
  intros V x v [| [z u] r]; simpl; split.
  - intros _. split; [exact I | intros y w []].
  - intros _. exact I.
  - intros [Hlt Hr]. split; [exact Hr |].
    intros y w [Heq | Hin]; [inversion Heq; subst; exact Hlt |].
    exact (sym_expr_cmp_trans x z y Hlt (strictly_sorted_alist_hd_lt z u r y w Hr Hin)).
  - intros [Hr Hall]. split; [apply (Hall z u); left; reflexivity | exact Hr].
Qed.

Fixpoint alist_find {V : Type} (e : sym_expr) (l : list (sym_expr * V)) : option V :=
  match l with
  | [] => None
  | (k, v) :: rest =>
      match sym_expr_cmp e k with
      | Eq => Some v
      | Lt => None
      | Gt => alist_find e rest
      end
  end.

Fixpoint alist_add {V : Type} (e : sym_expr) (v : V) (l : list (sym_expr * V))
  : list (sym_expr * V) :=
  match l with
  | [] => [(e, v)]
  | (k, w) :: rest =>
      match sym_expr_cmp e k with
      | Eq => (e, v) :: rest
      | Lt => (e, v) :: l
      | Gt => (k, w) :: alist_add e v rest
      end
  end.

Fixpoint alist_remove {V : Type} (e : sym_expr) (l : list (sym_expr * V))
  : list (sym_expr * V) :=
  match l with
  | [] => []
  | (k, w) :: rest =>
      match sym_expr_cmp e k with
      | Eq => rest
      | Lt => l
      | Gt => (k, w) :: alist_remove e rest
      end
  end.

Lemma alist_find_In_iff : forall {V : Type} (l : list (sym_expr * V)) e v,
  strictly_sorted_alist l ->
  (alist_find e l = Some v <-> In (e, v) l).
Proof.
  intros V l. induction l as [| [k w] r IH]; intros e v Hs; simpl.
  - split; [discriminate | contradiction].
  - destruct (sym_expr_cmp e k) eqn:E.
    + apply sym_expr_cmp_eq in E. subst k. split.
      * intro H. inversion H; subst. left. reflexivity.
      * intros [Heq | Hin].
        -- inversion Heq; subst. reflexivity.
        -- exfalso. pose proof (strictly_sorted_alist_hd_lt e w r e v Hs Hin) as Hlt.
           unfold sym_expr_lt in Hlt. rewrite sym_expr_cmp_refl in Hlt. discriminate.
    + split; [discriminate |].
      intros [Heq | Hin].
      * inversion Heq; subst. rewrite sym_expr_cmp_refl in E. discriminate.
      * exfalso. pose proof (strictly_sorted_alist_hd_lt k w r e v Hs Hin) as Hlt.
        pose proof (sym_expr_cmp_trans e k e E Hlt) as Hc.
        rewrite sym_expr_cmp_refl in Hc. discriminate.
    + rewrite IH by exact (strictly_sorted_alist_tail k w r Hs).
      split; [intro Hin; right; exact Hin |].
      intros [Heq | Hin]; [| exact Hin].
      inversion Heq; subst. rewrite sym_expr_cmp_refl in E. discriminate.
Qed.

Lemma alist_add_nonempty : forall {V : Type} (e : sym_expr) (v : V) l,
  alist_add e v l <> [].
Proof.
  intros V e v [| [k w] r]; simpl; [discriminate |].
  destruct (sym_expr_cmp e k); discriminate.
Qed.

Lemma alist_add_in_iff : forall {V : Type} (e : sym_expr) (v : V) l x w,
  strictly_sorted_alist l ->
  (In (x, w) (alist_add e v l) <-> (x = e /\ w = v) \/ (x <> e /\ In (x, w) l)).
Proof.
  intros V e v l. induction l as [| [k u] r IH]; intros x w Hs; simpl.
  - split; [intros [H | []]; inversion H; subst; left; auto
          | intros [[Hx Hw] | [_ []]]; subst; left; reflexivity].
  - destruct (sym_expr_cmp e k) eqn:E; simpl.
    + apply sym_expr_cmp_eq in E. subst k. split.
      * intros [H | Hr].
        -- inversion H; subst. left. auto.
        -- right. split; [| right; exact Hr].
           intro Hx. subst x.
           pose proof (strictly_sorted_alist_hd_lt e u r e w Hs Hr) as Hlt.
           unfold sym_expr_lt in Hlt. rewrite sym_expr_cmp_refl in Hlt. discriminate.
      * intros [[Hx Hw] | [Hne [H | Hr]]].
        -- subst. left. reflexivity.
        -- inversion H; subst. contradiction.
        -- right. exact Hr.
    + split.
      * intros [H | [H | Hr]].
        -- inversion H; subst. left. auto.
        -- inversion H; subst. right. split; [| left; reflexivity].
           intro Hx. subst. rewrite sym_expr_cmp_refl in E. discriminate.
        -- right. split; [| right; exact Hr].
           intro Hx. subst. pose proof (strictly_sorted_alist_hd_lt k u r e w Hs Hr) as Hlt.
           pose proof (sym_expr_cmp_trans e k e E Hlt) as Hc.
           rewrite sym_expr_cmp_refl in Hc. discriminate.
      * intros [[Hx Hw] | [Hne [H | Hr]]].
        -- subst. left. reflexivity.
        -- right. left. exact H.
        -- right. right. exact Hr.
    + rewrite IH by exact (strictly_sorted_alist_tail k u r Hs). split.
      * intros [H | [[Hx Hw] | [Hne Hr]]].
        -- inversion H; subst. right. split; [| left; reflexivity].
           intro Hx. subst. rewrite sym_expr_cmp_refl in E. discriminate.
        -- left. auto.
        -- right. split; [exact Hne | right; exact Hr].
      * intros [[Hx Hw] | [Hne [H | Hr]]].
        -- right. left. auto.
        -- left. exact H.
        -- right. right. auto.
Qed.

Lemma alist_add_sorted : forall {V : Type} (e : sym_expr) (v : V) l,
  strictly_sorted_alist l ->
  strictly_sorted_alist (alist_add e v l).
Proof.
  intros V e v l. induction l as [| [k u] r IH]; intro Hs; simpl; [exact I |].
  destruct (sym_expr_cmp e k) eqn:E.
  - apply sym_expr_cmp_eq in E. subst k.
    apply strictly_sorted_alist_cons_iff in Hs as [Hr Hall].
    apply strictly_sorted_alist_cons_iff. split; assumption.
  - apply strictly_sorted_alist_cons_iff. split; [exact Hs |].
    intros y w [Heq | Hin].
    + inversion Heq; subst. exact E.
    + exact (sym_expr_cmp_trans e k y E (strictly_sorted_alist_hd_lt k u r y w Hs Hin)).
  - apply strictly_sorted_alist_cons_iff. split.
    + exact (IH (strictly_sorted_alist_tail k u r Hs)).
    + intros y w Hin.
      apply (alist_add_in_iff e v r y w (strictly_sorted_alist_tail k u r Hs)) in Hin.
      destruct Hin as [[Hy _] | [_ Hr]].
      * subst. apply sym_expr_cmp_gt_lt_swap. exact E.
      * exact (strictly_sorted_alist_hd_lt k u r y w Hs Hr).
Qed.

Lemma alist_find_add : forall {V : Type} (e : sym_expr) (v : V) l k,
  strictly_sorted_alist l ->
  alist_find k (alist_add e v l) = if sym_expr_eqb k e then Some v else alist_find k l.
Proof.
  intros V e v l k Hs.
  pose proof (alist_add_sorted e v l Hs) as Hs'.
  destruct (sym_expr_eqb k e) eqn:Ek.
  - apply sym_expr_eqb_eq in Ek. subst k.
    apply (alist_find_In_iff _ e v Hs').
    apply (alist_add_in_iff e v l e v Hs). left. auto.
  - assert (Hne : k <> e).
    { intro Heq. subst. rewrite (proj2 (sym_expr_eqb_eq e e) eq_refl) in Ek. discriminate. }
    destruct (alist_find k l) as [w|] eqn:Ef.
    + apply (alist_find_In_iff l k w Hs) in Ef.
      apply (alist_find_In_iff _ k w Hs').
      apply (alist_add_in_iff e v l k w Hs). right. auto.
    + destruct (alist_find k (alist_add e v l)) as [w|] eqn:Ef'; [| reflexivity].
      apply (alist_find_In_iff _ k w Hs') in Ef'.
      apply (alist_add_in_iff e v l k w Hs) in Ef' as [[Hk _] | [_ Hin]]; [contradiction |].
      apply (alist_find_In_iff l k w Hs) in Hin. congruence.
Qed.

Lemma alist_remove_in_iff : forall {V : Type} (e : sym_expr) l x (w : V),
  strictly_sorted_alist l ->
  (In (x, w) (alist_remove e l) <-> x <> e /\ In (x, w) l).
Proof.
  intros V e l. induction l as [| [k u] r IH]; intros x w Hs; simpl; [tauto |].
  destruct (sym_expr_cmp e k) eqn:E; simpl.
  - apply sym_expr_cmp_eq in E. subst k. split.
    + intro Hr. split; [| right; exact Hr].
      intro Hx. subst x.
      pose proof (strictly_sorted_alist_hd_lt e u r e w Hs Hr) as Hlt.
      unfold sym_expr_lt in Hlt. rewrite sym_expr_cmp_refl in Hlt. discriminate.
    + intros [Hne [H | Hr]]; [inversion H; subst; contradiction | exact Hr].
  - split.
    + intros [H | Hr].
      * inversion H; subst. split; [| left; reflexivity].
        intro Hx. subst. rewrite sym_expr_cmp_refl in E. discriminate.
      * split; [| right; exact Hr].
        intro Hx. subst. pose proof (strictly_sorted_alist_hd_lt k u r e w Hs Hr) as Hlt.
        pose proof (sym_expr_cmp_trans e k e E Hlt) as Hc.
        rewrite sym_expr_cmp_refl in Hc. discriminate.
    + intros [_ H]. exact H.
  - rewrite IH by exact (strictly_sorted_alist_tail k u r Hs). split.
    + intros [H | [Hne Hr]].
      * inversion H; subst. split; [| left; reflexivity].
        intro Hx. subst. rewrite sym_expr_cmp_refl in E. discriminate.
      * split; [exact Hne | right; exact Hr].
    + intros [Hne [H | Hr]]; [left; exact H | right; auto].
Qed.

Lemma alist_remove_sorted : forall {V : Type} (e : sym_expr) (l : list (sym_expr * V)),
  strictly_sorted_alist l ->
  strictly_sorted_alist (alist_remove e l).
Proof.
  intros V e l. induction l as [| [k u] r IH]; intro Hs; simpl; [exact I |].
  destruct (sym_expr_cmp e k) eqn:E.
  - exact (strictly_sorted_alist_tail k u r Hs).
  - exact Hs.
  - apply strictly_sorted_alist_cons_iff. split.
    + exact (IH (strictly_sorted_alist_tail k u r Hs)).
    + intros y w Hin.
      apply (alist_remove_in_iff e r y w (strictly_sorted_alist_tail k u r Hs)) in Hin as [_ Hr].
      exact (strictly_sorted_alist_hd_lt k u r y w Hs Hr).
Qed.

Lemma alist_find_remove : forall {V : Type} (e : sym_expr) (l : list (sym_expr * V)) k,
  strictly_sorted_alist l ->
  alist_find k (alist_remove e l) = if sym_expr_eqb k e then None else alist_find k l.
Proof.
  intros V e l k Hs.
  pose proof (alist_remove_sorted e l Hs) as Hs'.
  destruct (sym_expr_eqb k e) eqn:Ek.
  - apply sym_expr_eqb_eq in Ek. subst k.
    destruct (alist_find e (alist_remove e l)) as [w|] eqn:Ef; [| reflexivity].
    apply (alist_find_In_iff _ e w Hs') in Ef.
    apply (alist_remove_in_iff e l e w Hs) in Ef as [Hne _]. contradiction.
  - assert (Hne : k <> e).
    { intro Heq. subst. rewrite (proj2 (sym_expr_eqb_eq e e) eq_refl) in Ek. discriminate. }
    destruct (alist_find k l) as [w|] eqn:Ef.
    + apply (alist_find_In_iff l k w Hs) in Ef.
      apply (alist_find_In_iff _ k w Hs').
      apply (alist_remove_in_iff e l k w Hs). auto.
    + destruct (alist_find k (alist_remove e l)) as [w|] eqn:Ef'; [| reflexivity].
      apply (alist_find_In_iff _ k w Hs') in Ef'.
      apply (alist_remove_in_iff e l k w Hs) in Ef' as [_ Hin].
      apply (alist_find_In_iff l k w Hs) in Hin. congruence.
Qed.

Lemma strictly_sorted_alist_ext : forall {V : Type} (l1 l2 : list (sym_expr * V)),
  strictly_sorted_alist l1 ->
  strictly_sorted_alist l2 ->
  (forall k, alist_find k l1 = alist_find k l2) ->
  l1 = l2.
Proof.
  intros V l1. induction l1 as [| [x1 v1] r1 IH]; intros [| [x2 v2] r2] Hs1 Hs2 Hf.
  - reflexivity.
  - exfalso. specialize (Hf x2).
    assert (H2 : alist_find x2 ((x2, v2) :: r2) = Some v2)
      by (apply (alist_find_In_iff _ x2 v2 Hs2); left; reflexivity).
    rewrite H2 in Hf. discriminate.
  - exfalso. specialize (Hf x1).
    assert (H1 : alist_find x1 ((x1, v1) :: r1) = Some v1)
      by (apply (alist_find_In_iff _ x1 v1 Hs1); left; reflexivity).
    rewrite H1 in Hf. discriminate.
  - assert (H1 : alist_find x1 ((x1, v1) :: r1) = Some v1)
      by (apply (alist_find_In_iff _ x1 v1 Hs1); left; reflexivity).
    assert (H2 : alist_find x2 ((x2, v2) :: r2) = Some v2)
      by (apply (alist_find_In_iff _ x2 v2 Hs2); left; reflexivity).
    pose proof (Hf x1) as Hfx1. rewrite H1 in Hfx1.
    symmetry in Hfx1. apply (alist_find_In_iff _ x1 v1 Hs2) in Hfx1.
    pose proof (Hf x2) as Hfx2. rewrite H2 in Hfx2.
    apply (alist_find_In_iff _ x2 v2 Hs1) in Hfx2.
    assert (Hx : x1 = x2 /\ v1 = v2).
    { destruct Hfx1 as [Heq | Hr2]; [inversion Heq; auto |].
      destruct Hfx2 as [Heq | Hr1]; [inversion Heq; auto |].
      exfalso.
      pose proof (strictly_sorted_alist_hd_lt x1 v1 r1 x2 v2 Hs1 Hr1) as L1.
      pose proof (strictly_sorted_alist_hd_lt x2 v2 r2 x1 v1 Hs2 Hr2) as L2.
      pose proof (sym_expr_cmp_trans x1 x2 x1 L1 L2) as Hc.
      rewrite sym_expr_cmp_refl in Hc. discriminate. }
    destruct Hx as [Hx Hv]. subst x2 v2. f_equal.
    apply IH; [exact (strictly_sorted_alist_tail x1 v1 r1 Hs1)
              | exact (strictly_sorted_alist_tail x1 v1 r2 Hs2) |].
    intro k. destruct (sym_expr_eq_dec k x1) as [Heq | Hne].
    + subst k.
      destruct (alist_find x1 r1) as [w1|] eqn:E1.
      * exfalso. apply (alist_find_In_iff _ x1 w1 (strictly_sorted_alist_tail x1 v1 r1 Hs1)) in E1.
        pose proof (strictly_sorted_alist_hd_lt x1 v1 r1 x1 w1 Hs1 E1) as Hlt.
        unfold sym_expr_lt in Hlt. rewrite sym_expr_cmp_refl in Hlt. discriminate.
      * destruct (alist_find x1 r2) as [w2|] eqn:E2; [| reflexivity].
        exfalso. apply (alist_find_In_iff _ x1 w2 (strictly_sorted_alist_tail x1 v1 r2 Hs2)) in E2.
        pose proof (strictly_sorted_alist_hd_lt x1 v1 r2 x1 w2 Hs2 E2) as Hlt.
        unfold sym_expr_lt in Hlt. rewrite sym_expr_cmp_refl in Hlt. discriminate.
    + specialize (Hf k). simpl in Hf.
      destruct (sym_expr_cmp k x1) eqn:E.
      * apply sym_expr_cmp_eq in E. contradiction.
      * destruct (alist_find k r1) as [w1|] eqn:E1.
        -- exfalso. apply (alist_find_In_iff _ k w1 (strictly_sorted_alist_tail x1 v1 r1 Hs1)) in E1.
           pose proof (strictly_sorted_alist_hd_lt x1 v1 r1 k w1 Hs1 E1) as Hlt.
           pose proof (sym_expr_cmp_trans k x1 k E Hlt) as Hc.
           rewrite sym_expr_cmp_refl in Hc. discriminate.
        -- destruct (alist_find k r2) as [w2|] eqn:E2; [| reflexivity].
           exfalso. apply (alist_find_In_iff _ k w2 (strictly_sorted_alist_tail x1 v1 r2 Hs2)) in E2.
           pose proof (strictly_sorted_alist_hd_lt x1 v1 r2 k w2 Hs2 E2) as Hlt.
           pose proof (sym_expr_cmp_trans k x1 k E Hlt) as Hc.
           rewrite sym_expr_cmp_refl in Hc. discriminate.
      * exact Hf.
Qed.

(** Dependency maps: canonical Patricia trees ([HptmapVerified.ptree]) keyed
    by [sym_expr_hash e], with strictly-sorted collision-safe buckets. *)
Definition dep_bucket : Type := list (sym_expr * zone).
Definition dep_map : Type := ptree dep_bucket.

Definition dep_empty : dep_map := pt_empty.

Definition dep_find (e : sym_expr) (dm : dep_map) : option zone :=
  match pt_find (sym_expr_hash e) dm with
  | None => None
  | Some b => alist_find e b
  end.

Definition dep_add_hc (intern : dep_map -> dep_map) (e : sym_expr) (z : zone)
  (dm : dep_map) : dep_map :=
  pt_replace_hc intern
    (fun ob =>
       Some (match ob with
             | None => [(e, z)]
             | Some b => alist_add e z b
             end))
    (sym_expr_hash e) dm.

Definition dep_add (e : sym_expr) (z : zone) (dm : dep_map) : dep_map :=
  dep_add_hc (fun x => x) e z dm.

Definition dep_remove_hc (intern : dep_map -> dep_map) (e : sym_expr)
  (dm : dep_map) : dep_map :=
  pt_replace_hc intern
    (fun ob =>
       match ob with
       | None => None
       | Some b =>
           match alist_remove e b with
           | [] => None
           | b' => Some b'
           end
       end)
    (sym_expr_hash e) dm.

Definition dep_remove (e : sym_expr) (dm : dep_map) : dep_map :=
  dep_remove_hc (fun x => x) e dm.

Fixpoint dep_bucket_eqb (b1 b2 : dep_bucket) : bool :=
  match b1, b2 with
  | [], [] => true
  | (e1, z1) :: r1, (e2, z2) :: r2 =>
      sym_expr_eqb e1 e2 && zone_eqb z1 z2 && dep_bucket_eqb r1 r2
  | _, _ => false
  end.

Lemma dep_bucket_eqb_eq : forall b1 b2, dep_bucket_eqb b1 b2 = true <-> b1 = b2.
Proof.
  induction b1 as [| [e1 z1] r1 IH]; intros [| [e2 z2] r2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H as [Hez Hr].
    apply andb_true_iff in Hez as [He Hz].
    apply sym_expr_eqb_eq in He. apply zone_eqb_eq in Hz. apply IH in Hr. congruence.
  - inversion H; subst.
    rewrite (proj2 (sym_expr_eqb_eq e2 e2) eq_refl), zone_eqb_refl.
    apply IH. reflexivity.
Qed.

Lemma dep_bucket_eqb_refl : forall b, dep_bucket_eqb b b = true.
Proof. intro b. apply dep_bucket_eqb_eq. reflexivity. Qed.

(** Merge two sorted association lists by [sym_expr_cmp] (used by [dep_bindings]). *)
Fixpoint dep_merge_sorted (l1 l2 : dep_bucket) : dep_bucket :=
  match l1 with
  | [] => l2
  | (e1, z1) :: r1 =>
      (fix aux (m2 : dep_bucket) : dep_bucket :=
         match m2 with
         | [] => l1
         | (e2, z2) :: r2 =>
             match sym_expr_cmp e1 e2 with
             | Eq => (e1, z1) :: dep_merge_sorted r1 r2
             | Lt => (e1, z1) :: dep_merge_sorted r1 m2
             | Gt => (e2, z2) :: aux r2
             end
         end) l2
  end.

(** The bindings in strictly increasing [sym_expr_cmp] key order (canonical). *)
Definition dep_bindings (dm : dep_map) : list (sym_expr * zone) :=
  pt_fold (fun _ b acc => dep_merge_sorted b acc) dm [].

Definition wf_dep_bucket (k : Z) (b : dep_bucket) : Prop :=
  b <> [] /\
  strictly_sorted_alist b /\
  (forall e z, In (e, z) b -> sym_expr_hash e = k /\ wf_zone z).

Definition wf_dep_map (dm : dep_map) : Prop :=
  wf_ptree dm /\
  (forall k b, pt_find k dm = Some b -> wf_dep_bucket k b).

Lemma dep_find_empty : forall e, dep_find e dep_empty = None.
Proof. intros e. reflexivity. Qed.

Lemma dep_empty_wf : wf_dep_map dep_empty.
Proof.
  split; [exact wf_pt_empty | intros k b Hf; unfold dep_empty in Hf; rewrite pt_find_empty in Hf; discriminate].
Qed.

Lemma dep_find_wf : forall dm e z,
  wf_dep_map dm -> dep_find e dm = Some z -> wf_zone z.
Proof.
  intros dm e z [_ Hbk] Hf. unfold dep_find in Hf.
  destruct (pt_find (sym_expr_hash e) dm) as [b|] eqn:Ep; [| discriminate].
  destruct (Hbk _ b Ep) as [_ [Hs Hall]].
  apply (alist_find_In_iff b e z Hs) in Hf.
  exact (proj2 (Hall e z Hf)).
Qed.

Lemma dep_add_hc_wf : forall intern e z dm,
  (forall x, intern x = x) ->
  wf_zone z -> wf_dep_map dm -> wf_dep_map (dep_add_hc intern e z dm).
Proof.
  intros intern e z dm Hintern Hwz [Hwf Hbk]. unfold dep_add_hc. split.
  - apply wf_pt_replace_hc; assumption.
  - intros k b Hf. rewrite pt_find_replace_hc in Hf by assumption.
    destruct (Z.eqb k (sym_expr_hash e)) eqn:Ek.
    + apply Z.eqb_eq in Ek. subst k. inversion Hf; subst; clear Hf.
      destruct (pt_find (sym_expr_hash e) dm) as [b0|] eqn:Ep.
      * destruct (Hbk _ b0 Ep) as [_ [Hs0 Hall0]].
        split; [apply alist_add_nonempty |].
        split; [apply alist_add_sorted; exact Hs0 |].
        intros x zx Hin.
        apply (alist_add_in_iff e z b0 x zx Hs0) in Hin as [[Hx Hzx] | [_ Hin0]];
          [subst; auto | exact (Hall0 x zx Hin0)].
      * split; [discriminate | split; [exact I |]].
        intros x zx [Heq | []]. inversion Heq; subst; auto.
    + exact (Hbk k b Hf).
Qed.

Lemma dep_add_wf : forall e z dm,
  wf_zone z -> wf_dep_map dm -> wf_dep_map (dep_add e z dm).
Proof. intros e z dm. apply dep_add_hc_wf. intro x; reflexivity. Qed.

Lemma dep_find_add_hc : forall intern e z dm k,
  (forall x, intern x = x) ->
  wf_dep_map dm ->
  dep_find k (dep_add_hc intern e z dm) =
  if sym_expr_eqb k e then Some z else dep_find k dm.
Proof.
  intros intern e z dm k Hintern [Hwf Hbk]. unfold dep_find, dep_add_hc.
  rewrite pt_find_replace_hc by assumption.
  destruct (Z.eqb (sym_expr_hash k) (sym_expr_hash e)) eqn:Eh.
  - apply Z.eqb_eq in Eh.
    destruct (pt_find (sym_expr_hash e) dm) as [b0|] eqn:Ep.
    + rewrite Eh, Ep. destruct (Hbk _ b0 Ep) as [_ [Hs0 _]].
      apply alist_find_add. exact Hs0.
    + rewrite Eh, Ep. simpl.
      destruct (sym_expr_cmp k e) eqn:Ec; unfold sym_expr_eqb; rewrite Ec; reflexivity.
  - destruct (sym_expr_eqb k e) eqn:Ek; [| reflexivity].
    apply sym_expr_eqb_eq in Ek. subst k. rewrite Z.eqb_refl in Eh. discriminate.
Qed.

Lemma dep_find_add : forall e z dm k,
  wf_dep_map dm ->
  dep_find k (dep_add e z dm) = if sym_expr_eqb k e then Some z else dep_find k dm.
Proof. intros e z dm k. apply dep_find_add_hc. intro x; reflexivity. Qed.

Lemma dep_remove_hc_wf : forall intern e dm,
  (forall x, intern x = x) ->
  wf_dep_map dm -> wf_dep_map (dep_remove_hc intern e dm).
Proof.
  intros intern e dm Hintern [Hwf Hbk]. unfold dep_remove_hc. split.
  - apply wf_pt_replace_hc; assumption.
  - intros k b Hf. rewrite pt_find_replace_hc in Hf by assumption.
    destruct (Z.eqb k (sym_expr_hash e)) eqn:Ek.
    + apply Z.eqb_eq in Ek. subst k.
      destruct (pt_find (sym_expr_hash e) dm) as [b0|] eqn:Ep; [| discriminate].
      destruct (Hbk _ b0 Ep) as [_ [Hs0 Hall0]].
      destruct (alist_remove e b0) as [| p r] eqn:Er; [discriminate |].
      inversion Hf; subst b.
      split; [discriminate |].
      split; [rewrite <- Er; apply alist_remove_sorted; exact Hs0 |].
      intros x zx Hin. rewrite <- Er in Hin.
      apply (alist_remove_in_iff e b0 x zx Hs0) in Hin as [_ Hin0].
      exact (Hall0 x zx Hin0).
    + exact (Hbk k b Hf).
Qed.

Lemma dep_remove_wf : forall e dm,
  wf_dep_map dm -> wf_dep_map (dep_remove e dm).
Proof. intros e dm. apply dep_remove_hc_wf. intro x; reflexivity. Qed.

Lemma dep_find_remove_hc : forall intern e dm k,
  (forall x, intern x = x) ->
  wf_dep_map dm ->
  dep_find k (dep_remove_hc intern e dm) =
  if sym_expr_eqb k e then None else dep_find k dm.
Proof.
  intros intern e dm k Hintern [Hwf Hbk]. unfold dep_find, dep_remove_hc.
  rewrite pt_find_replace_hc by assumption.
  destruct (Z.eqb (sym_expr_hash k) (sym_expr_hash e)) eqn:Eh.
  - apply Z.eqb_eq in Eh. rewrite Eh.
    destruct (pt_find (sym_expr_hash e) dm) as [b0|] eqn:Ep.
    + destruct (Hbk _ b0 Ep) as [_ [Hs0 _]].
      pose proof (alist_find_remove e b0 k Hs0) as Hr.
      destruct (alist_remove e b0) as [| p r] eqn:Er; [| exact Hr].
      simpl in Hr. exact Hr.
    + destruct (sym_expr_eqb k e); reflexivity.
  - destruct (sym_expr_eqb k e) eqn:Ek; [| reflexivity].
    apply sym_expr_eqb_eq in Ek. subst k. rewrite Z.eqb_refl in Eh. discriminate.
Qed.

Lemma dep_find_remove : forall e dm k,
  wf_dep_map dm ->
  dep_find k (dep_remove e dm) = if sym_expr_eqb k e then None else dep_find k dm.
Proof. intros e dm k. apply dep_find_remove_hc. intro x; reflexivity. Qed.

Lemma dep_merge_sorted_in_disj : forall l1 l2 x z,
  strictly_sorted_alist l1 ->
  strictly_sorted_alist l2 ->
  (forall e z1 z2, In (e, z1) l1 -> In (e, z2) l2 -> False) ->
  (In (x, z) (dep_merge_sorted l1 l2) <-> In (x, z) l1 \/ In (x, z) l2).
Proof.
  induction l1 as [| [e1 z1] r1 IH1]; intros l2 x z Hs1 Hs2 Hdisj; simpl; [tauto |].
  induction l2 as [| [e2 z2] r2 IH2]; simpl; [tauto |].
  destruct (sym_expr_cmp e1 e2) eqn:E; simpl.
  - apply sym_expr_cmp_eq in E. subst e2.
    exfalso. exact (Hdisj e1 z1 z2 (or_introl eq_refl) (or_introl eq_refl)).
  - rewrite IH1;
      [simpl; tauto
      | exact (strictly_sorted_alist_tail e1 z1 r1 Hs1)
      | exact Hs2
      | intros e a b H1 H2; exact (Hdisj e a b (or_intror H1) H2)].
  - rewrite IH2;
      [simpl; tauto
      | exact (strictly_sorted_alist_tail e2 z2 r2 Hs2)
      | intros e a b H1 H2; exact (Hdisj e a b H1 (or_intror H2))].
Qed.

Lemma dep_merge_sorted_sorted : forall l1 l2,
  strictly_sorted_alist l1 ->
  strictly_sorted_alist l2 ->
  (forall e z1 z2, In (e, z1) l1 -> In (e, z2) l2 -> False) ->
  strictly_sorted_alist (dep_merge_sorted l1 l2).
Proof.
  induction l1 as [| [e1 z1] r1 IH1]; intros l2 Hs1 Hs2 Hdisj; simpl; [exact Hs2 |].
  induction l2 as [| [e2 z2] r2 IH2]; simpl; [exact Hs1 |].
  destruct (sym_expr_cmp e1 e2) eqn:E.
  - apply sym_expr_cmp_eq in E. subst e2.
    exfalso. exact (Hdisj e1 z1 z2 (or_introl eq_refl) (or_introl eq_refl)).
  - apply strictly_sorted_alist_cons_iff. split.
    + apply IH1; [exact (strictly_sorted_alist_tail e1 z1 r1 Hs1) | exact Hs2 |].
      intros e a b H1 H2. exact (Hdisj e a b (or_intror H1) H2).
    + intros y w Hin.
      apply dep_merge_sorted_in_disj in Hin;
        [| exact (strictly_sorted_alist_tail e1 z1 r1 Hs1) | exact Hs2
         | intros e a b H1 H2; exact (Hdisj e a b (or_intror H1) H2)].
      destruct Hin as [Hr1 | [Heq | Hr2]].
      * exact (strictly_sorted_alist_hd_lt e1 z1 r1 y w Hs1 Hr1).
      * inversion Heq; subst. exact E.
      * exact (sym_expr_cmp_trans e1 e2 y E (strictly_sorted_alist_hd_lt e2 z2 r2 y w Hs2 Hr2)).
  - apply strictly_sorted_alist_cons_iff. split.
    + apply IH2; [exact (strictly_sorted_alist_tail e2 z2 r2 Hs2) |].
      intros e a b H1 H2. exact (Hdisj e a b H1 (or_intror H2)).
    + intros y w Hin.
      change (In (y, w) (dep_merge_sorted ((e1, z1) :: r1) r2)) in Hin.
      apply dep_merge_sorted_in_disj in Hin;
        [| exact Hs1 | exact (strictly_sorted_alist_tail e2 z2 r2 Hs2)
         | intros e a b H1 H2; exact (Hdisj e a b H1 (or_intror H2))].
      apply sym_expr_cmp_gt_lt_swap in E.
      destruct Hin as [[Heq | Hr1] | Hr2].
      * inversion Heq; subst. exact E.
      * exact (sym_expr_cmp_trans e2 e1 y E (strictly_sorted_alist_hd_lt e1 z1 r1 y w Hs1 Hr1)).
      * exact (strictly_sorted_alist_hd_lt e2 z2 r2 y w Hs2 Hr2).
Qed.

Lemma fold_left_dep_merge_spec : forall l acc,
  strictly_sorted_alist acc ->
  NoDup (map fst l) ->
  (forall k b, In (k, b) l -> wf_dep_bucket k b) ->
  (forall k b e z1 z2, In (k, b) l -> In (e, z1) b -> In (e, z2) acc -> False) ->
  strictly_sorted_alist (fold_left (fun a kv => dep_merge_sorted (snd kv) a) l acc) /\
  (forall e z,
     In (e, z) (fold_left (fun a kv => dep_merge_sorted (snd kv) a) l acc) <->
     In (e, z) acc \/ exists k b, In (k, b) l /\ In (e, z) b).
Proof.
  induction l as [| [k b] r IH]; intros acc Hacc Hnd Hall Hdisj; simpl.
  - split; [exact Hacc | intros e z; split; [intro H; left; exact H | intros [H | [k [b [[] _]]]]; exact H]].
  - inversion Hnd as [| ? ? Hnotk Hndr]; subst.
    pose proof (Hall k b (or_introl eq_refl)) as [_ [Hsb Hhb]].
    assert (Hdisj_kb : forall e z1 z2, In (e, z1) b -> In (e, z2) acc -> False).
    { intros e z1 z2 H1 H2. exact (Hdisj k b e z1 z2 (or_introl eq_refl) H1 H2). }
    assert (Hacc' : strictly_sorted_alist (dep_merge_sorted b acc))
      by exact (dep_merge_sorted_sorted b acc Hsb Hacc Hdisj_kb).
    assert (Hdisj' : forall k' b' e z1 z2,
              In (k', b') r -> In (e, z1) b' -> In (e, z2) (dep_merge_sorted b acc) -> False).
    { intros k' b' e z1 z2 Hkr H1 H2.
      apply (dep_merge_sorted_in_disj b acc e z2 Hsb Hacc Hdisj_kb) in H2 as [Hb | Ha].
      - destruct (Hall k' b' (or_intror Hkr)) as [_ [_ Hhb']].
        destruct (Hhb' e z1 H1) as [Hk' _].
        destruct (Hhb e z2 Hb) as [Hk _].
        apply Hnotk. subst k. rewrite Hk'. apply in_map_iff. exists (k', b'). auto.
      - exact (Hdisj k' b' e z1 z2 (or_intror Hkr) H1 Ha). }
    destruct (IH (dep_merge_sorted b acc) Hacc' Hndr
                (fun k' b' Hin => Hall k' b' (or_intror Hin)) Hdisj') as [Hsr Hin_r].
    split; [exact Hsr |].
    intros e z. rewrite Hin_r, (dep_merge_sorted_in_disj b acc e z Hsb Hacc Hdisj_kb).
    split.
    + intros [[Hb | Ha] | [k' [b' [Hr Hb']]]].
      * right. exists k, b. split; [left; reflexivity | exact Hb].
      * left. exact Ha.
      * right. exists k', b'. split; [right; exact Hr | exact Hb'].
    + intros [Ha | [k' [b' [[Heq | Hr] Hb']]]].
      * left. right. exact Ha.
      * inversion Heq; subst. left. left. exact Hb'.
      * right. exists k', b'. split; assumption.
Qed.

Lemma sorted_encoded_hd_lt : forall {V : Type} k v (r : list (Z * V)) k' v',
  sorted_encoded ((k, v) :: r) -> In (k', v') r -> encode_key k < encode_key k'.
Proof.
  intros V k v r. revert k v.
  induction r as [| [k2 v2] r' IH]; intros k v k' v' Hs Hin; [contradiction |].
  inversion Hs as [| | ? ? ? ? ? Hlt Hr]; subst. destruct Hin as [Heq | Hin].
  - inversion Heq; subst. exact Hlt.
  - pose proof (IH k2 v2 k' v' Hr Hin). lia.
Qed.

Lemma sorted_keys_nodup : forall {V : Type} (l : list (Z * V)),
  sorted_encoded l -> NoDup (map fst l).
Proof.
  intros V l Hs. induction Hs as [| k v | k1 v1 k2 v2 r Hlt Hr IH]; simpl.
  - constructor.
  - constructor; [intros [] | constructor].
  - constructor; [| exact IH].
    intro Hin. destruct Hin as [Heq | Hin]; [subst; lia |].
    apply in_map_iff in Hin as [[k' v'] [Heq Hin]]. simpl in Heq. subst k'.
    pose proof (sorted_encoded_hd_lt k1 v1 ((k2, v2) :: r) k1 v'
                  (se_cons k1 v1 k2 v2 r Hlt Hr) (or_intror Hin)). lia.
Qed.

Lemma dep_find_bindings : forall e z dm,
  wf_dep_map dm ->
  (dep_find e dm = Some z <-> In (e, z) (dep_bindings dm)).
Proof.
  intros e z dm [Hwf Hbk]. unfold dep_bindings. rewrite pt_fold_to_list.
  pose proof (pt_to_list_sorted dm Hwf) as Hsort.
  assert (Hnd : NoDup (map fst (pt_to_list dm))) by exact (sorted_keys_nodup _ Hsort).
  assert (Hall : forall k b, In (k, b) (pt_to_list dm) -> wf_dep_bucket k b).
  { intros k b Hin. apply (pt_to_list_In_iff dm Hwf) in Hin. exact (Hbk k b Hin). }
  destruct (fold_left_dep_merge_spec (pt_to_list dm) [] I Hnd Hall
              (fun _ _ _ _ _ _ _ H => H)) as [_ Hiff].
  rewrite Hiff. split.
  - intro Hf. right. unfold dep_find in Hf.
    destruct (pt_find (sym_expr_hash e) dm) as [b|] eqn:Ep; [| discriminate].
    destruct (Hbk _ b Ep) as [_ [Hsb _]].
    exists (sym_expr_hash e), b. split.
    + apply (pt_to_list_In_iff dm Hwf). exact Ep.
    + apply (alist_find_In_iff b e z Hsb). exact Hf.
  - intros [[] | [k [b [Hin Heb]]]].
    apply (pt_to_list_In_iff dm Hwf) in Hin.
    destruct (Hbk k b Hin) as [_ [Hsb Hhb]].
    destruct (Hhb e z Heb) as [Hk _]. subst k.
    unfold dep_find. rewrite Hin. apply (alist_find_In_iff b e z Hsb). exact Heb.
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
    location [(b, ofs)] with a non-negative base is covered by
    [expr_deps dm lv]. Well-formed zones only describe bases [>= 0]
    ([gamma_zone_nonneg]), so cells of negative bases are outside every
    well-formed zone and the guard [0 <= b] restricts the statement to the
    cells a zone can describe. Without it no map is sound in any state:
    [ELVar (-1) ty vol] is unbound for some [ty], and [z_top] does not
    cover base [-1]. *)
Definition dep_map_sound (dm : dep_map) (st : cstate) : Prop :=
  (forall vid ty vol,
     0 <= vid ->
     gamma_zone (expr_deps dm (ELVar vid ty vol)) vid 0) /\
  (forall ptr ty vol b ofs,
     eval_sym_expr st ptr = Some (CVPtr b ofs) ->
     0 <= b ->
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

(** The empty dependency map is sound in every concrete state: every
    lvalue maps to [z_top], which covers every cell of a non-negative base.
    So [dep_map_sound] is satisfiable. *)
Theorem dep_empty_sound : forall st, dep_map_sound dep_empty st.
Proof.
  intro st. split.
  - intros vid ty vol Hv. exact Hv.
  - intros ptr ty vol b ofs _ Hb.
    assert (Hf : dep_find (ELMem ptr ty vol) dep_empty = None) by reflexivity.
    change (gamma_zone
              (z_join (match dep_find (ELMem ptr ty vol) dep_empty with
                       | Some z => z | None => z_top end)
                      (expr_deps dep_empty ptr)) b ofs).
    rewrite Hf.
    apply z_join_sound;
      [exact z_top_wf | exact (expr_deps_wf dep_empty ptr dep_empty_wf) | left; exact Hb].
Qed.

(** Frame separation theorem: if [st1] and [st2] agree outside the
    well-formed zone [zw], and [expr_deps dm e] is disjoint from [zw], then
    [eval_sym_expr st1 e = eval_sym_expr st2 e]. *)
Theorem eval_sym_expr_frame : forall dm st1 st2 zw e,
  wf_dep_map dm ->
  wf_zone zw ->
  dep_map_sound dm st1 ->
  cstate_agree_outside zw st1 st2 ->
  zones_disjoint (expr_deps dm e) zw ->
  eval_sym_expr st1 e = eval_sym_expr st2 e.
Proof.
  intros dm st1 st2 zw e Hw Hwzw [Hsvar Hsmem] Hagree.
  cut ((zones_disjoint (expr_deps dm e) zw -> eval_sym_expr st1 e = eval_sym_expr st2 e) /\
       match e with
       | ELMem p _ _ =>
           zones_disjoint (expr_deps dm p) zw -> eval_sym_expr st1 p = eval_sym_expr st2 p
       | _ => True
       end).
  { intros [H _]. exact H. }
  induction e; simpl; split; try exact I; intro Hdisj; try reflexivity.
  - apply Hagree. intro Hzw.
    apply (Hdisj vid 0); [| exact Hzw].
    exact (Hsvar vid ty vol (gamma_zone_nonneg zw vid 0 Hwzw Hzw)).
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
    exact (Hsmem e ty vol b_ptr o_ptr Ev (gamma_zone_nonneg zw b_ptr o_ptr Hwzw Hzw)).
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
(** Section 5: Canonical equivalence classes, Patricia-backed partitions,     *)
(**            reverse base index, hash-cons hooks, and concretization        *)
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

(** Patricia-backed partition: maps each participating expression (keyed by
    [sym_expr_hash e], with collision-safe sorted buckets) to its canonical
    equivalence class. *)
Definition eq_bucket : Type := list (sym_expr * eq_class).
Definition eq_set : Type := ptree eq_bucket.

Definition eqs_find (e : sym_expr) (s : eq_set) : option eq_class :=
  match pt_find (sym_expr_hash e) s with
  | None => None
  | Some b => alist_find e b
  end.

Definition wf_eq_bucket (k : Z) (b : eq_bucket) : Prop :=
  b <> [] /\
  strictly_sorted_alist b /\
  (forall e c, In (e, c) b -> sym_expr_hash e = k /\ wf_eq_class c /\ In e c).

Definition wf_eq_set (s : eq_set) : Prop :=
  wf_ptree s /\
  (forall k b, pt_find k s = Some b -> wf_eq_bucket k b) /\
  (forall e c, eqs_find e s = Some c -> forall e', In e' c -> eqs_find e' s = Some c).

(** Concretization: every pair of expressions in the same equivalence class
    evaluates to the identical bit-level [option cval] in concrete state [st]. *)
Definition gamma_eq_class (c : eq_class) (st : cstate) : Prop :=
  forall e1 e2, In e1 c -> In e2 c -> eval_sym_expr st e1 = eval_sym_expr st e2.

Definition gamma_eq_set (s : eq_set) (st : cstate) : Prop :=
  forall e c, eqs_find e s = Some c -> gamma_eq_class c st.

(** Reverse base-to-expressions index for O(affected) zone invalidation:
    maps each [base_id] to the sorted list of expressions depending on it,
    plus [eri_top] for expressions with unbounded ([BSTop]) footprints. *)
Definition rev_map : Type := ptree (list sym_expr).

Record eq_rev_index : Type := mk_eq_rev_index {
  eri_by_base : rev_map;
  eri_top : list sym_expr;
}.

Definition wf_rev_index (eqs : eq_set) (dm : dep_map) (rev : eq_rev_index) : Prop :=
  wf_ptree (eri_by_base rev) /\
  strictly_sorted_exprs (eri_top rev) /\
  (forall b l, pt_find b (eri_by_base rev) = Some l -> strictly_sorted_exprs l /\ l <> []) /\
  (forall e c, eqs_find e eqs = Some c ->
     In e (eri_top rev) \/
     match z_get_bases (expr_deps dm e) with
     | CvalTypes.BSTop => False
     | CvalTypes.BSFin bs =>
         forall b, In b bs ->
           exists l, pt_find b (eri_by_base rev) = Some l /\ In e l
     end).

(** Parametric pure hash-consing and O(1) fast-equality hooks supplied by an
    OCaml adapter (with [eq_hc_default] as the pure identity specialization). *)
Record eq_hc_hooks : Type := mk_eq_hc_hooks {
  hc_intern_eqs : eq_set -> eq_set;
  hc_fast_eq_eqs : eq_set -> eq_set -> bool;
  hc_val_eq_eqs : eq_bucket -> eq_bucket -> bool;
  hc_intern_dep : dep_map -> dep_map;
  hc_fast_eq_dep : dep_map -> dep_map -> bool;
  hc_val_eq_dep : dep_bucket -> dep_bucket -> bool;
  hc_intern_rev : rev_map -> rev_map;
  hc_fast_eq_rev : rev_map -> rev_map -> bool;
  hc_val_eq_rev : list sym_expr -> list sym_expr -> bool;
  hc_intern_zone : zone -> zone;
  hc_fast_eq_zone : zone -> zone -> bool;
}.

Definition wf_hc_hooks (h : eq_hc_hooks) : Prop :=
  (forall t, hc_intern_eqs h t = t) /\
  (forall t1 t2, hc_fast_eq_eqs h t1 t2 = true -> forall k, pt_find k t1 = pt_find k t2) /\
  (forall v1 v2, hc_val_eq_eqs h v1 v2 = true -> v1 = v2) /\
  (forall t, hc_intern_dep h t = t) /\
  (forall t1 t2, hc_fast_eq_dep h t1 t2 = true -> forall k, pt_find k t1 = pt_find k t2) /\
  (forall v1 v2, hc_val_eq_dep h v1 v2 = true -> v1 = v2) /\
  (forall t, hc_intern_rev h t = t) /\
  (forall t1 t2, hc_fast_eq_rev h t1 t2 = true -> forall k, pt_find k t1 = pt_find k t2) /\
  (forall v1 v2, hc_val_eq_rev h v1 v2 = true -> v1 = v2) /\
  (forall z, hc_intern_zone h z = z) /\
  (forall z1 z2, hc_fast_eq_zone h z1 z2 = true -> z1 = z2).

Definition eq_hc_default : eq_hc_hooks :=
  mk_eq_hc_hooks
    (fun t => t) (fun _ _ => false) (fun _ _ => false)
    (fun t => t) (fun _ _ => false) (fun _ _ => false)
    (fun t => t) (fun _ _ => false) (fun _ _ => false)
    (fun z => z) (fun _ _ => false).

Lemma eq_hc_default_wf : wf_hc_hooks eq_hc_default.
Proof.
  repeat split; simpl; intros; try reflexivity; discriminate.
Qed.

(** Full domain state mirroring [Equality_domain.Internal]:
    Patricia partition + Patricia dependency map + modified zone + reverse base index. *)
Record eq_domain_state : Type := mk_eq_domain_state {
  eds_eqs : eq_set;
  eds_deps : dep_map;
  eds_modified : zone;
  eds_rev : eq_rev_index;
}.

Definition wf_eq_domain_state (s : eq_domain_state) : Prop :=
  wf_eq_set (eds_eqs s) /\
  wf_dep_map (eds_deps s) /\
  wf_zone (eds_modified s) /\
  wf_rev_index (eds_eqs s) (eds_deps s) (eds_rev s).

Definition gamma_eq_domain (s : eq_domain_state) (st : cstate) : Prop :=
  gamma_eq_set (eds_eqs s) st /\ dep_map_sound (eds_deps s) st.
