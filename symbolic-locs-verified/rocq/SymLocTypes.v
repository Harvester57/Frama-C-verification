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
From IvalVerified Require IvalSpec.
From FvalVerified Require FvalFloat FvalSpec.
From OffsetmapVerified Require Import IntIntervals.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice IvalUnified.
From ModelVerified Require Import ModelTypes MemoryZone.
From HptmapVerified Require Import HptTree HptTreeOps HptCombine HptPredicates.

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

(** ========================================================================= *)
(** Section 6: Canonical Patricia-tree key maps [kmap] and reverse indexes    *)
(**            [bmap] (Hptmap_core) + structural equality + hash-cons hooks   *)
(** ========================================================================= *)

(** Pure 30-bit non-negative structural hash of [sym_expr].
    All intermediate arithmetic fits in unboxed 63-bit OCaml Zarith ints;
    high bits of [EConstFloat] are mixed so [+0.0] and [-0.0] hash distinctly,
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

(** Exact structural equality predicates for unconditionally idempotent
    Patricia-tree merge/join/inclusion combinators. *)
Fixpoint list_eqb {A : Type} (eqA : A -> A -> bool) (l1 l2 : list A) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: r1, y :: r2 => eqA x y && list_eqb eqA r1 r2
  | _, _ => false
  end.

Lemma list_eqb_eq : forall A (eqA : A -> A -> bool),
  (forall x y, eqA x y = true <-> x = y) ->
  forall l1 l2, list_eqb eqA l1 l2 = true <-> l1 = l2.
Proof.
  intros A eqA Heq l1. induction l1 as [| x r1 IH]; intros [| y r2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H as [H1 H2]. apply Heq in H1. apply IH in H2. congruence.
  - inversion H; subst. apply andb_true_iff. split; [apply Heq; reflexivity | apply IH; reflexivity].
Qed.

Definition opt_Z_eqb (o1 o2 : option Z) : bool :=
  match o1, o2 with
  | None, None => true
  | Some a, Some b => Z.eqb a b
  | _, _ => false
  end.

Lemma opt_Z_eqb_eq : forall o1 o2, opt_Z_eqb o1 o2 = true <-> o1 = o2.
Proof.
  intros [a |] [b |]; simpl; split; intro H; try reflexivity; try discriminate.
  - apply Z.eqb_eq in H. congruence.
  - inversion H; subst. apply Z.eqb_refl.
Qed.

Definition fval_eqb {prec emax : Z} (f1 f2 : FvalSpec.fval prec emax) : bool :=
  match f1, f2 with
  | FvalSpec.FNaN, FvalSpec.FNaN => true
  | FvalSpec.FItv lo1 hi1 n1, FvalSpec.FItv lo2 hi2 n2 =>
      FvalFloat.flt_eqb prec emax lo1 lo2 && FvalFloat.flt_eqb prec emax hi1 hi2 && Bool.eqb n1 n2
  | _, _ => false
  end.

Lemma fval_eqb_eq : forall prec emax (f1 f2 : FvalSpec.fval prec emax),
  1 < prec -> prec < emax ->
  fval_eqb f1 f2 = true <-> f1 = f2.
Proof.
  intros prec emax [| lo1 hi1 n1] [| lo2 hi2 n2] Hp Hm; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H as [H1 H2]. apply andb_true_iff in H1 as [Hlo Hhi].
    apply (FvalFloat.flt_eqb_eq prec emax lo1 lo2 Hp Hm) in Hlo.
    apply (FvalFloat.flt_eqb_eq prec emax hi1 hi2 Hp Hm) in Hhi.
    apply Bool.eqb_prop in H2. congruence.
  - inversion H; subst. rewrite !andb_true_iff. repeat split.
    + apply (FvalFloat.flt_eqb_eq prec emax); [exact Hp | exact Hm | reflexivity].
    + apply (FvalFloat.flt_eqb_eq prec emax); [exact Hp | exact Hm | reflexivity].
    + apply Bool.eqb_reflx.
Qed.

Definition ival_eqb (v1 v2 : CvalTypes.ival) : bool :=
  match v1, v2 with
  | CvalTypes.ISet s1, CvalTypes.ISet s2 => list_eqb Z.eqb s1 s2
  | CvalTypes.IFloat32 f1, CvalTypes.IFloat32 f2 => fval_eqb f1 f2
  | CvalTypes.IFloat64 f1, CvalTypes.IFloat64 f2 => fval_eqb f1 f2
  | CvalTypes.ITop iv1, CvalTypes.ITop iv2 =>
      opt_Z_eqb (IvalSpec.min iv1) (IvalSpec.min iv2) &&
      opt_Z_eqb (IvalSpec.max iv1) (IvalSpec.max iv2) &&
      Z.eqb (IvalSpec.rem iv1) (IvalSpec.rem iv2) &&
      Z.eqb (IvalSpec.modu iv1) (IvalSpec.modu iv2)
  | _, _ => false
  end.

Lemma ival_eqb_eq : forall v1 v2, ival_eqb v1 v2 = true <-> v1 = v2.
Proof.
  intros [s1 | f1 | f1 | [mn1 mx1 r1 m1]] [s2 | f2 | f2 | [mn2 mx2 r2 m2]];
    simpl; split; intro H; try discriminate.
  - apply (list_eqb_eq Z Z.eqb Z.eqb_eq) in H. congruence.
  - inversion H; subst. apply (list_eqb_eq Z Z.eqb Z.eqb_eq). reflexivity.
  - apply (fval_eqb_eq 24 128 f1 f2 ltac:(lia) ltac:(lia)) in H. congruence.
  - inversion H; subst. apply (fval_eqb_eq 24 128); try lia; reflexivity.
  - apply (fval_eqb_eq 53 1024 f1 f2 ltac:(lia) ltac:(lia)) in H. congruence.
  - inversion H; subst. apply (fval_eqb_eq 53 1024); try lia; reflexivity.
  - rewrite !andb_true_iff in H. destruct H as [[[H1 H2] H3] H4].
    apply opt_Z_eqb_eq in H1. apply opt_Z_eqb_eq in H2.
    apply Z.eqb_eq in H3. apply Z.eqb_eq in H4. congruence.
  - inversion H; subst. rewrite !andb_true_iff. repeat split;
      try (apply opt_Z_eqb_eq; reflexivity); apply Z.eqb_refl.
Qed.

Definition base_set_eqb (b1 b2 : CvalTypes.base_set) : bool :=
  match b1, b2 with
  | CvalTypes.BSTop, CvalTypes.BSTop => true
  | CvalTypes.BSFin l1, CvalTypes.BSFin l2 => list_eqb Z.eqb l1 l2
  | _, _ => false
  end.

Lemma base_set_eqb_eq : forall b1 b2, base_set_eqb b1 b2 = true <-> b1 = b2.
Proof.
  intros [| l1] [| l2]; simpl; split; intro H; try reflexivity; try discriminate.
  - apply (list_eqb_eq Z Z.eqb Z.eqb_eq) in H. congruence.
  - inversion H; subst. apply (list_eqb_eq Z Z.eqb Z.eqb_eq). reflexivity.
Qed.

Definition pair_eqb {A B : Type} (eqA : A -> A -> bool) (eqB : B -> B -> bool)
    (p1 p2 : A * B) : bool :=
  eqA (fst p1) (fst p2) && eqB (snd p1) (snd p2).

Lemma pair_eqb_eq : forall A B (eqA : A -> A -> bool) (eqB : B -> B -> bool),
  (forall x y, eqA x y = true <-> x = y) ->
  (forall x y, eqB x y = true <-> x = y) ->
  forall p1 p2, pair_eqb eqA eqB p1 p2 = true <-> p1 = p2.
Proof.
  intros A B eqA eqB HA HB [a1 b1] [a2 b2]. unfold pair_eqb; simpl.
  rewrite andb_true_iff, HA, HB. split; [intros [-> ->]; reflexivity | intro H; inversion H; auto].
Qed.

Definition aval_eqb (v1 v2 : aval) : bool :=
  match v1, v2 with
  | CvalTypes.CVTop bs1 o1, CvalTypes.CVTop bs2 o2 =>
      base_set_eqb bs1 bs2 && Z.eqb o1 o2
  | CvalTypes.CVMap m1, CvalTypes.CVMap m2 =>
      list_eqb (pair_eqb Z.eqb ival_eqb) m1 m2
  | _, _ => false
  end.

Lemma aval_eqb_eq : forall v1 v2, aval_eqb v1 v2 = true <-> v1 = v2.
Proof.
  intros [bs1 o1 | m1] [bs2 o2 | m2]; simpl; split; intro H; try discriminate.
  - apply andb_true_iff in H as [H1 H2]. apply base_set_eqb_eq in H1. apply Z.eqb_eq in H2. congruence.
  - inversion H; subst. apply andb_true_iff. split; [apply base_set_eqb_eq; reflexivity | apply Z.eqb_refl].
  - apply (list_eqb_eq _ _ (pair_eqb_eq _ _ Z.eqb ival_eqb Z.eqb_eq ival_eqb_eq)) in H. congruence.
  - inversion H; subst. apply (list_eqb_eq _ _ (pair_eqb_eq _ _ Z.eqb ival_eqb Z.eqb_eq ival_eqb_eq)). reflexivity.
Qed.

Definition itvs_eqb (i1 i2 : int_intervals) : bool :=
  match i1, i2 with
  | IItvBot, IItvBot => true
  | IItvTop, IItvTop => true
  | IItvList l1, IItvList l2 => list_eqb (pair_eqb Z.eqb Z.eqb) l1 l2
  | _, _ => false
  end.

Lemma itvs_eqb_eq : forall i1 i2, itvs_eqb i1 i2 = true <-> i1 = i2.
Proof.
  intros [| | l1] [| | l2]; simpl; split; intro H; try reflexivity; try discriminate.
  - apply (list_eqb_eq _ _ (pair_eqb_eq _ _ Z.eqb Z.eqb Z.eqb_eq Z.eqb_eq)) in H. congruence.
  - inversion H; subst. apply (list_eqb_eq _ _ (pair_eqb_eq _ _ Z.eqb Z.eqb Z.eqb_eq Z.eqb_eq)). reflexivity.
Qed.

Definition zone_eqb (z1 z2 : zone) : bool :=
  match z1, z2 with
  | ZTop bs1 o1, ZTop bs2 o2 => base_set_eqb bs1 bs2 && Z.eqb o1 o2
  | ZMap m1, ZMap m2 => list_eqb (pair_eqb Z.eqb itvs_eqb) m1 m2
  | _, _ => false
  end.

Lemma zone_eqb_eq : forall z1 z2, zone_eqb z1 z2 = true <-> z1 = z2.
Proof.
  intros [bs1 o1 | m1] [bs2 o2 | m2]; simpl; split; intro H; try discriminate.
  - apply andb_true_iff in H as [H1 H2]. apply base_set_eqb_eq in H1. apply Z.eqb_eq in H2. congruence.
  - inversion H; subst. apply andb_true_iff. split; [apply base_set_eqb_eq; reflexivity | apply Z.eqb_refl].
  - apply (list_eqb_eq _ _ (pair_eqb_eq _ _ Z.eqb itvs_eqb Z.eqb_eq itvs_eqb_eq)) in H. congruence.
  - inversion H; subst. apply (list_eqb_eq _ _ (pair_eqb_eq _ _ Z.eqb itvs_eqb Z.eqb_eq itvs_eqb_eq)). reflexivity.
Qed.

Definition klist_eqb (l1 l2 : list sym_expr) : bool := list_eqb sym_expr_eqb l1 l2.

Lemma klist_eqb_eq : forall l1 l2, klist_eqb l1 l2 = true <-> l1 = l2.
Proof. exact (list_eqb_eq sym_expr sym_expr_eqb sym_expr_eqb_eq). Qed.

(** Collision-safe sorted buckets for [kmap A]. *)
Fixpoint bkt_find {A : Type} (k : sym_expr) (b : list (sym_expr * A)) : option A :=
  match b with
  | [] => None
  | (k', a) :: r =>
      match sym_expr_cmp k k' with
      | Eq => Some a
      | Lt => None
      | Gt => bkt_find k r
      end
  end.

Fixpoint bkt_add {A : Type} (k : sym_expr) (a : A) (b : list (sym_expr * A))
    : list (sym_expr * A) :=
  match b with
  | [] => [(k, a)]
  | (k', a') :: r =>
      match sym_expr_cmp k k' with
      | Eq => (k, a) :: r
      | Lt => (k, a) :: (k', a') :: r
      | Gt => (k', a') :: bkt_add k a r
      end
  end.

Definition bkt_remove {A : Type} (k : sym_expr) (b : list (sym_expr * A))
    : option (list (sym_expr * A)) :=
  match filter (fun e => negb (sym_expr_eqb k (fst e))) b with
  | [] => None
  | res => Some res
  end.

Definition bkt_filter {A : Type} (f : sym_expr -> bool) (b : list (sym_expr * A))
    : option (list (sym_expr * A)) :=
  match filter (fun e => f (fst e)) b with
  | [] => None
  | res => Some res
  end.

Fixpoint bkt_sorted {A : Type} (b : list (sym_expr * A)) : Prop :=
  match b with
  | [] => True
  | (k, _) :: r =>
      match r with
      | [] => True
      | (k2, _) :: _ => sym_expr_cmp k k2 = Lt /\ bkt_sorted r
      end
  end.

Lemma bkt_sorted_tail : forall A (e : sym_expr * A) b, bkt_sorted (e :: b) -> bkt_sorted b.
Proof.
  intros A [k a] b H. destruct b as [| [k2 a2] r]; simpl in *; [exact I | exact (proj2 H)].
Qed.

Lemma bkt_sorted_lt_all : forall A k0 (a0 : A) b,
  bkt_sorted ((k0, a0) :: b) ->
  forall k a, In (k, a) b -> sym_expr_cmp k0 k = Lt.
Proof.
  intros A k0 a0 b. revert k0 a0. induction b as [| [k1 a1] r IH]; intros k0 a0 Hs k a Hin.
  - contradiction.
  - simpl in Hs. destruct Hs as [H01 Hr].
    destruct Hin as [Heq | Hin].
    + inversion Heq; subst. exact H01.
    + apply (sym_expr_cmp_trans k0 k1 k H01). exact (IH k1 a1 Hr k a Hin).
Qed.

Lemma bkt_find_In : forall A k (a : A) b, bkt_find k b = Some a -> In (k, a) b.
Proof.
  intros A k a b. induction b as [| [k' a'] r IH]; simpl; intro H.
  - discriminate.
  - destruct (sym_expr_cmp k k') eqn:E; try discriminate.
    + apply sym_expr_cmp_eq in E. subst k'. inversion H; subst. left. reflexivity.
    + right. exact (IH H).
Qed.

Lemma bkt_In_find : forall A k (a : A) b,
  bkt_sorted b -> In (k, a) b -> bkt_find k b = Some a.
Proof.
  intros A k a b. induction b as [| [k' a'] r IH]; intros Hs Hin; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + inversion Heq; subst. rewrite sym_expr_cmp_refl. reflexivity.
    + pose proof (bkt_sorted_lt_all A k' a' r Hs k a Hin) as Hlt.
      assert (Hgt : sym_expr_cmp k k' = Gt).
      { rewrite sym_expr_cmp_antisym, Hlt. reflexivity. }
      rewrite Hgt. exact (IH (bkt_sorted_tail A (k', a') r Hs) Hin).
Qed.

Lemma bkt_find_add_eq : forall A k (a : A) b, bkt_find k (bkt_add k a b) = Some a.
Proof.
  intros A k a b. induction b as [| [k' a'] r IH]; simpl.
  - rewrite sym_expr_cmp_refl. reflexivity.
  - destruct (sym_expr_cmp k k') eqn:E; simpl.
    + rewrite sym_expr_cmp_refl. reflexivity.
    + rewrite sym_expr_cmp_refl. reflexivity.
    + rewrite E. exact IH.
Qed.

Lemma bkt_find_add_neq : forall A k k2 (a : A) b,
  bkt_sorted b -> k2 <> k -> bkt_find k2 (bkt_add k a b) = bkt_find k2 b.
Proof.
  intros A k k2 a b. induction b as [| [k' a'] r IH]; intros Hs Hne; simpl.
  - destruct (sym_expr_cmp k2 k) eqn:E; [apply sym_expr_cmp_eq in E; contradiction | reflexivity | reflexivity].
  - destruct (sym_expr_cmp k k') eqn:E; simpl.
    + apply sym_expr_cmp_eq in E. subst k'.
      destruct (sym_expr_cmp k2 k) eqn:E2; [apply sym_expr_cmp_eq in E2; contradiction | reflexivity | reflexivity].
    + destruct (sym_expr_cmp k2 k) eqn:E2.
      * apply sym_expr_cmp_eq in E2; contradiction.
      * assert (Hlt : sym_expr_cmp k2 k' = Lt) by (eapply sym_expr_cmp_trans; eassumption).
        rewrite Hlt. reflexivity.
      * reflexivity.
    + destruct (sym_expr_cmp k2 k') eqn:E2; try reflexivity.
      exact (IH (bkt_sorted_tail A (k', a') r Hs) Hne).
Qed.

Lemma bkt_add_nonempty : forall A k (a : A) b, bkt_add k a b <> [].
Proof.
  intros A k a [| [k' a'] r]; simpl; [discriminate |].
  destruct (sym_expr_cmp k k'); discriminate.
Qed.

Lemma bkt_add_sorted : forall A k (a : A) b, bkt_sorted b -> bkt_sorted (bkt_add k a b).
Proof.
  intros A k a b. induction b as [| [k' a'] r IH]; intro Hs.
  - exact I.
  - simpl. destruct (sym_expr_cmp k k') eqn:E.
    + apply sym_expr_cmp_eq in E. subst k'. exact Hs.
    + split; [exact E | exact Hs].
    + assert (Hlt : sym_expr_cmp k' k = Lt).
      { rewrite sym_expr_cmp_antisym, E. reflexivity. }
      specialize (IH (bkt_sorted_tail A (k', a') r Hs)).
      destruct r as [| [k2 a2] r2].
      * simpl. split; [exact Hlt | exact I].
      * simpl in Hs. destruct Hs as [H12 Hr]. simpl in IH. simpl.
        destruct (sym_expr_cmp k k2) eqn:E2; split; assumption.
Qed.

Lemma bkt_add_In : forall A k (a : A) b k0 a0,
  In (k0, a0) (bkt_add k a b) -> (k0 = k /\ a0 = a) \/ In (k0, a0) b.
Proof.
  intros A k a b k0 a0. induction b as [| [k' a'] r IH]; simpl; intro Hin.
  - destruct Hin as [Heq | []]. inversion Heq; left; auto.
  - destruct (sym_expr_cmp k k') eqn:E; simpl in Hin.
    + destruct Hin as [Heq | Hr]; [inversion Heq; left; auto | right; right; exact Hr].
    + destruct Hin as [Heq | Hr]; [inversion Heq; left; auto | right; exact Hr].
    + destruct Hin as [Heq | Hr]; [right; left; exact Heq |].
      destruct (IH Hr) as [H | H]; [left; exact H | right; right; exact H].
Qed.

Lemma bkt_filter_sorted : forall A (f : sym_expr -> bool) (b : list (sym_expr * A)),
  bkt_sorted b -> bkt_sorted (filter (fun e => f (fst e)) b).
Proof.
  intros A f b.
  assert (Hgen : forall (b0 : list (sym_expr * A)), bkt_sorted b0 ->
            bkt_sorted (filter (fun e => f (fst e)) b0) /\
            forall k0 a0, bkt_sorted ((k0, a0) :: b0) ->
              bkt_sorted ((k0, a0) :: filter (fun e => f (fst e)) b0)).
  { induction b0 as [| [k' a'] r IH]; intro Hs.
    - simpl. split; [exact I | intros k0 a0 _; exact I].
    - destruct (IH (bkt_sorted_tail A (k', a') r Hs)) as [IH1 IH2].
      simpl. destruct (f k') eqn:Ef; simpl.
      + split; [exact (IH2 k' a' Hs) |].
        intros k0 a0 H0. simpl in H0. destruct H0 as [H01 _].
        split; [exact H01 | exact (IH2 k' a' Hs)].
      + split; [exact IH1 |].
        intros k0 a0 H0. apply (IH2 k0 a0).
        destruct r as [| [k2 a2] r2]; [exact I |].
        simpl in H0. destruct H0 as [H01 [H12 Hr]].
        simpl. split; [exact (sym_expr_cmp_trans _ _ _ H01 H12) | exact Hr]. }
  intro Hs. exact (proj1 (Hgen b Hs)).
Qed.

Lemma bkt_find_filter : forall A (f : sym_expr -> bool) (b : list (sym_expr * A)) k,
  bkt_sorted b ->
  bkt_find k (filter (fun e => f (fst e)) b) = if f k then bkt_find k b else None.
Proof.
  intros A f b k Hs.
  pose proof (bkt_filter_sorted A f b Hs) as Hfs.
  destruct (f k) eqn:Efk.
  - destruct (bkt_find k b) as [a |] eqn:Efind.
    + apply bkt_In_find; [exact Hfs |].
      apply filter_In. split; [exact (bkt_find_In _ _ _ _ Efind) | exact Efk].
    + destruct (bkt_find k (filter (fun e => f (fst e)) b)) as [a |] eqn:Ef2; [| reflexivity].
      apply bkt_find_In in Ef2. apply filter_In in Ef2 as [Hin _].
      rewrite (bkt_In_find _ _ _ _ Hs Hin) in Efind. discriminate.
  - destruct (bkt_find k (filter (fun e => f (fst e)) b)) as [a |] eqn:Ef2; [| reflexivity].
    apply bkt_find_In in Ef2. apply filter_In in Ef2 as [_ Hfk']. simpl in Hfk'.
    rewrite Efk in Hfk'. discriminate.
Qed.

Definition bkt_eqb {A : Type} (eqA : A -> A -> bool) (b1 b2 : list (sym_expr * A)) : bool :=
  list_eqb (pair_eqb sym_expr_eqb eqA) b1 b2.

Lemma bkt_eqb_eq : forall A (eqA : A -> A -> bool),
  (forall x y, eqA x y = true <-> x = y) ->
  forall b1 b2, bkt_eqb eqA b1 b2 = true <-> b1 = b2.
Proof.
  intros A eqA Heq.
  exact (list_eqb_eq _ _ (pair_eqb_eq _ _ sym_expr_eqb eqA sym_expr_eqb_eq Heq)).
Qed.

(** Sorted bucket intersection with unconditionally idempotent short-circuit. *)
Fixpoint bkt_inter_raw {A : Type} (comb : sym_expr -> A -> A -> option A)
    (b1 : list (sym_expr * A)) : list (sym_expr * A) -> list (sym_expr * A) :=
  match b1 with
  | [] => fun _ => []
  | (k1, v1) :: r1 =>
      fix go (b2 : list (sym_expr * A)) : list (sym_expr * A) :=
        match b2 with
        | [] => []
        | (k2, v2) :: r2 =>
            match sym_expr_cmp k1 k2 with
            | Eq =>
                match comb k1 v1 v2 with
                | Some v => (k1, v) :: bkt_inter_raw comb r1 r2
                | None => bkt_inter_raw comb r1 r2
                end
            | Lt => bkt_inter_raw comb r1 b2
            | Gt => go r2
            end
        end
  end.

Definition bkt_inter_opt {A : Type} (eqA : A -> A -> bool)
    (comb : sym_expr -> A -> A -> option A)
    (b1 b2 : list (sym_expr * A)) : option (list (sym_expr * A)) :=
  if bkt_eqb eqA b1 b2 then Some b1
  else match bkt_inter_raw comb b1 b2 with
       | [] => None
       | res => Some res
       end.

Lemma bkt_inter_opt_idem : forall A (eqA : A -> A -> bool)
    (comb : sym_expr -> A -> A -> option A),
  (forall x y, eqA x y = true <-> x = y) ->
  forall b, bkt_inter_opt eqA comb b b = Some b.
Proof.
  intros A eqA comb Heq b. unfold bkt_inter_opt.
  rewrite (proj2 (bkt_eqb_eq A eqA Heq b b) eq_refl). reflexivity.
Qed.

Lemma bkt_inter_raw_In : forall A (comb : sym_expr -> A -> A -> option A) b1 b2 k v,
  bkt_sorted b1 -> bkt_sorted b2 ->
  (In (k, v) (bkt_inter_raw comb b1 b2) <->
   exists v1 v2, bkt_find k b1 = Some v1 /\ bkt_find k b2 = Some v2 /\ comb k v1 v2 = Some v).
Proof.
  intros A comb b1. induction b1 as [| [k1 v1] r1 IH1]; intros b2 k v Hs1 Hs2.
  - simpl. split; [contradiction | intros [v1 [v2 [H _]]]; discriminate].
  - induction b2 as [| [k2 v2] r2 IH2].
    + simpl. split; [contradiction | intros [v1' [v2' [_ [H _]]]]; discriminate].
    + simpl. destruct (sym_expr_cmp k1 k2) eqn:Ecmp.
      * apply sym_expr_cmp_eq in Ecmp. subst k2.
        destruct (comb k1 v1 v2) as [vc |] eqn:Ecomb.
        -- simpl. rewrite (IH1 r2 k v (bkt_sorted_tail _ _ _ Hs1) (bkt_sorted_tail _ _ _ Hs2)).
           split.
           ++ intros [Heq | [va [vb [Ha [Hb Hc]]]]].
              ** inversion Heq; subst. exists v1, v2.
                 rewrite !sym_expr_cmp_refl. auto.
              ** exists va, vb.
                 pose proof (bkt_sorted_lt_all _ k1 v1 r1 Hs1 k va (bkt_find_In _ _ _ _ Ha)) as Hlt.
                 assert (Hgt : sym_expr_cmp k k1 = Gt) by (rewrite sym_expr_cmp_antisym, Hlt; reflexivity).
                 rewrite Hgt. auto.
           ++ intros [va [vb [Ha [Hb Hc]]]].
              destruct (sym_expr_cmp k k1) eqn:Ek1; try discriminate.
              ** apply sym_expr_cmp_eq in Ek1. subst k.
                 inversion Ha; inversion Hb; subst. rewrite Ecomb in Hc. inversion Hc; subst.
                 left; reflexivity.
              ** right. exists va, vb. auto.
        -- rewrite (IH1 r2 k v (bkt_sorted_tail _ _ _ Hs1) (bkt_sorted_tail _ _ _ Hs2)).
           split.
           ++ intros [va [vb [Ha [Hb Hc]]]]. exists va, vb.
              pose proof (bkt_sorted_lt_all _ k1 v1 r1 Hs1 k va (bkt_find_In _ _ _ _ Ha)) as Hlt.
              assert (Hgt : sym_expr_cmp k k1 = Gt) by (rewrite sym_expr_cmp_antisym, Hlt; reflexivity).
              rewrite Hgt. auto.
           ++ intros [va [vb [Ha [Hb Hc]]]].
              destruct (sym_expr_cmp k k1) eqn:Ek1; try discriminate.
              ** apply sym_expr_cmp_eq in Ek1. subst k.
                 inversion Ha; inversion Hb; subst. rewrite Ecomb in Hc. discriminate.
              ** exists va, vb. auto.
      * rewrite (IH1 ((k2, v2) :: r2) k v (bkt_sorted_tail _ _ _ Hs1) Hs2).
        split.
        -- intros [va [vb [Ha [Hb Hc]]]]. exists va, vb.
           pose proof (bkt_sorted_lt_all _ k1 v1 r1 Hs1 k va (bkt_find_In _ _ _ _ Ha)) as Hlt.
           assert (Hgt : sym_expr_cmp k k1 = Gt) by (rewrite sym_expr_cmp_antisym, Hlt; reflexivity).
           rewrite Hgt. auto.
        -- intros [va [vb [Ha [Hb Hc]]]].
           destruct (sym_expr_cmp k k1) eqn:Ek1; try discriminate.
           ++ apply sym_expr_cmp_eq in Ek1. subst k.
              rewrite Ecmp in Hb. discriminate.
           ++ exists va, vb. auto.
      * rewrite (IH2 (bkt_sorted_tail _ _ _ Hs2)).
        assert (H21 : sym_expr_cmp k2 k1 = Lt) by (rewrite sym_expr_cmp_antisym, Ecmp; reflexivity).
        split.
        -- intros [va [vb [Ha [Hb Hc]]]]. exists va, vb.
           pose proof (bkt_sorted_lt_all _ k2 v2 r2 Hs2 k vb (bkt_find_In _ _ _ _ Hb)) as Hlt.
           assert (Hgt : sym_expr_cmp k k2 = Gt) by (rewrite sym_expr_cmp_antisym, Hlt; reflexivity).
           rewrite Hgt. auto.
        -- intros [va [vb [Ha [Hb Hc]]]].
           destruct (sym_expr_cmp k k2) eqn:Ek2; try discriminate.
           ++ apply sym_expr_cmp_eq in Ek2. subst k.
              rewrite H21 in Ha. discriminate.
           ++ exists va, vb. auto.
Qed.

Lemma bkt_inter_raw_sorted : forall A (comb : sym_expr -> A -> A -> option A) b1 b2,
  bkt_sorted b1 -> bkt_sorted b2 -> bkt_sorted (bkt_inter_raw comb b1 b2).
Proof.
  intros A comb.
  assert (Hgen : forall b1 b2, bkt_sorted b1 -> bkt_sorted b2 ->
            bkt_sorted (bkt_inter_raw comb b1 b2) /\
            forall k0 v0,
              (forall k a, In (k, a) b1 -> sym_expr_cmp k0 k = Lt) ->
              bkt_sorted ((k0, v0) :: bkt_inter_raw comb b1 b2)).
  { intros b1. induction b1 as [| [k1 v1] r1 IH1]; intros b2 Hs1 Hs2.
    - simpl. split; [exact I | intros; exact I].
    - induction b2 as [| [k2 v2] r2 IH2].
      + simpl. split; [exact I | intros; exact I].
      + simpl. destruct (sym_expr_cmp k1 k2) eqn:Ecmp.
        * apply sym_expr_cmp_eq in Ecmp. subst k2.
          destruct (IH1 r2 (bkt_sorted_tail _ _ _ Hs1) (bkt_sorted_tail _ _ _ Hs2)) as [IHa IHb].
          destruct (comb k1 v1 v2) as [vc |].
          -- split.
             ++ apply (IHb k1 vc). exact (bkt_sorted_lt_all _ k1 v1 r1 Hs1).
             ++ intros k0 v0 Hlt. simpl. split.
                ** exact (Hlt k1 v1 (or_introl eq_refl)).
                ** apply (IHb k1 vc). exact (bkt_sorted_lt_all _ k1 v1 r1 Hs1).
          -- split; [exact IHa |].
             intros k0 v0 Hlt. apply (IHb k0 v0).
             intros k a Hin. exact (Hlt k a (or_intror Hin)).
        * destruct (IH1 ((k2, v2) :: r2) (bkt_sorted_tail _ _ _ Hs1) Hs2) as [IHa IHb].
          split; [exact IHa |].
          intros k0 v0 Hlt. apply (IHb k0 v0).
          intros k a Hin. exact (Hlt k a (or_intror Hin)).
        * exact (IH2 (bkt_sorted_tail _ _ _ Hs2)). }
  intros b1 b2 H1 H2. exact (proj1 (Hgen b1 b2 H1 H2)).
Qed.

(** Bucket inclusion: [bkt_included eqA fle b_small b_big] holds iff every key
    in [b_small] is bound in [b_big] to a smaller value (according to [eqA || fle]). *)
Definition bkt_included {A : Type} (eqA : A -> A -> bool) (fle : A -> A -> bool)
    (b_small b_big : list (sym_expr * A)) : bool :=
  if bkt_eqb eqA b_small b_big then true
  else forallb (fun e =>
         match bkt_find (fst e) b_big with
         | Some v_big => eqA v_big (snd e) || fle v_big (snd e)
         | None => false
         end) b_small.

Lemma bkt_included_refl : forall A (eqA fle : A -> A -> bool),
  (forall x y, eqA x y = true <-> x = y) ->
  forall b, bkt_included eqA fle b b = true.
Proof.
  intros A eqA fle Heq b. unfold bkt_included.
  rewrite (proj2 (bkt_eqb_eq A eqA Heq b b) eq_refl). reflexivity.
Qed.

Lemma bkt_included_spec : forall A (eqA fle : A -> A -> bool),
  (forall x y, eqA x y = true <-> x = y) ->
  forall b_small b_big,
    bkt_sorted b_small -> bkt_sorted b_big ->
    bkt_included eqA fle b_small b_big = true ->
    forall k vs, bkt_find k b_small = Some vs ->
      exists vb, bkt_find k b_big = Some vb /\ (vb = vs \/ fle vb vs = true).
Proof.
  intros A eqA fle Heq b_small b_big Hss Hsb Hinc k vs Hfs.
  unfold bkt_included in Hinc.
  destruct (bkt_eqb eqA b_small b_big) eqn:Eeq.
  - apply (bkt_eqb_eq A eqA Heq) in Eeq. subst b_big.
    exists vs. split; [exact Hfs | left; reflexivity].
  - rewrite forallb_forall in Hinc.
    specialize (Hinc (k, vs) (bkt_find_In _ _ _ _ Hfs)). simpl in Hinc.
    destruct (bkt_find k b_big) as [vb |] eqn:Efb; [| discriminate].
    exists vb. split; [reflexivity |].
    apply orb_true_iff in Hinc as [He | Hl]; [left; apply Heq; exact He | right; exact Hl].
Qed.

(** Canonical Patricia-tree key map [kmap A]: maps [sym_expr_hash k] to a
    non-empty strictly-sorted collision bucket. *)
Definition kmap (A : Type) : Type := ptree (list (sym_expr * A)).

Definition kempty {A : Type} : kmap A := pt_empty.

Definition kfind {A : Type} (k : sym_expr) (m : kmap A) : option A :=
  match pt_find (sym_expr_hash k) m with
  | None => None
  | Some b => bkt_find k b
  end.

Definition kadd_hc {A : Type} (intern : kmap A -> kmap A)
    (k : sym_expr) (a : A) (m : kmap A) : kmap A :=
  let h := sym_expr_hash k in
  let b := match pt_find h m with None => [(k, a)] | Some b0 => bkt_add k a b0 end in
  pt_add_hc intern h b m.

Definition kadd {A : Type} (k : sym_expr) (a : A) (m : kmap A) : kmap A :=
  kadd_hc (fun x => x) k a m.

Definition kremove_hc {A : Type} (intern : kmap A -> kmap A)
    (k : sym_expr) (m : kmap A) : kmap A :=
  let h := sym_expr_hash k in
  match pt_find h m with
  | None => m
  | Some b0 =>
      match bkt_remove k b0 with
      | None => pt_remove_hc intern h m
      | Some b1 => pt_add_hc intern h b1 m
      end
  end.

Definition kremove {A : Type} (k : sym_expr) (m : kmap A) : kmap A :=
  kremove_hc (fun x => x) k m.

Definition kfilter_hc {A : Type} (intern : kmap A -> kmap A)
    (f : sym_expr -> bool) (m : kmap A) : kmap A :=
  pt_filter_map_hc intern (fun _ b => bkt_filter f b) m.

Definition kfilter {A : Type} (f : sym_expr -> bool) (m : kmap A) : kmap A :=
  kfilter_hc (fun x => x) f m.

Definition kto_list {A : Type} (m : kmap A) : list (sym_expr * A) :=
  flat_map snd (pt_to_list m).

Definition kcardinal {A : Type} (m : kmap A) : nat :=
  pt_fold (fun _ b acc => (length b + acc)%nat) m 0%nat.

(** Canonical form for [kmap A]: well-formed Patricia tree with non-empty
    strictly-sorted hash-consistent buckets. *)
Definition wf_kmap {A : Type} (m : kmap A) : Prop :=
  wf_ptree m /\
  forall h b, pt_find h m = Some b ->
    b <> [] /\ bkt_sorted b /\ forall k a, In (k, a) b -> sym_expr_hash k = h.

Definition ksorted {A : Type} (m : kmap A) : Prop := wf_kmap m.

Lemma kempty_wf : forall A, wf_kmap (@kempty A).
Proof.
  intro A. unfold kempty. split; [constructor | intros h b H; rewrite pt_find_empty in H; discriminate].
Qed.

Lemma kfind_empty : forall A k, kfind k (@kempty A) = None.
Proof. intros A k. unfold kfind, kempty. rewrite pt_find_empty. reflexivity. Qed.

Lemma pt_add_hc_wf_and_find : forall {V : Type} (intern : ptree V -> ptree V) k v (t : ptree V),
  (forall x, intern x = x) -> wf_ptree t ->
  wf_ptree (pt_add_hc intern k v t) /\
  forall k', pt_find k' (pt_add_hc intern k v t) = if Z.eqb k' k then Some v else pt_find k' t.
Proof.
  intros V intern k v t Hint Hw. split.
  - apply wf_pt_add_hc; assumption.
  - intro k'. apply pt_find_add_hc; assumption.
Qed.

Lemma pt_remove_hc_wf_and_find : forall {V : Type} (intern : ptree V -> ptree V) k (t : ptree V),
  (forall x, intern x = x) -> wf_ptree t ->
  wf_ptree (pt_remove_hc intern k t) /\
  forall k', pt_find k' (pt_remove_hc intern k t) = if Z.eqb k' k then None else pt_find k' t.
Proof.
  intros V intern k t Hint Hw. split.
  - apply wf_pt_remove_hc; assumption.
  - intro k'. apply pt_find_remove_hc; assumption.
Qed.

Lemma kadd_hc_wf : forall A (intern : kmap A -> kmap A) k (a : A) m,
  (forall t, intern t = t) ->
  wf_kmap m -> wf_kmap (kadd_hc intern k a m).
Proof.
  intros A intern k a m Hint [Hpt Hb]. unfold kadd_hc.
  split.
  - exact (proj1 (pt_add_hc_wf_and_find intern (sym_expr_hash k) _ m Hint Hpt)).
  - intros h b Hf.
    rewrite (proj2 (pt_add_hc_wf_and_find intern (sym_expr_hash k) _ m Hint Hpt) h) in Hf.
    destruct (Z.eqb h (sym_expr_hash k)) eqn:Eh.
    + apply Z.eqb_eq in Eh. subst h. inversion Hf; subst b.
      destruct (pt_find (sym_expr_hash k) m) as [b0 |] eqn:Eb0.
      * destruct (Hb _ _ Eb0) as [_ [Hs0 Hh0]].
        split; [apply bkt_add_nonempty |].
        split; [apply bkt_add_sorted; exact Hs0 |].
        intros k0 a0 Hin. apply bkt_add_In in Hin as [[-> _] | Hin]; [reflexivity | exact (Hh0 k0 a0 Hin)].
      * split; [discriminate |]. split; [exact I |].
        intros k0 a0 [Heq | []]. inversion Heq; subst; reflexivity.
    + exact (Hb h b Hf).
Qed.

Lemma kfind_add_hc_eq : forall A (intern : kmap A -> kmap A) k (a : A) m,
  (forall t, intern t = t) -> wf_kmap m ->
  kfind k (kadd_hc intern k a m) = Some a.
Proof.
  intros A intern k a m Hint [Hpt _]. unfold kfind, kadd_hc.
  rewrite (proj2 (pt_add_hc_wf_and_find intern (sym_expr_hash k) _ m Hint Hpt) (sym_expr_hash k)).
  rewrite Z.eqb_refl.
  destruct (pt_find (sym_expr_hash k) m) as [b0 |].
  - apply bkt_find_add_eq.
  - simpl. rewrite sym_expr_cmp_refl. reflexivity.
Qed.

Lemma kfind_add_hc_neq : forall A (intern : kmap A -> kmap A) k k2 (a : A) m,
  (forall t, intern t = t) -> wf_kmap m -> k2 <> k ->
  kfind k2 (kadd_hc intern k a m) = kfind k2 m.
Proof.
  intros A intern k k2 a m Hint [Hpt Hb] Hne. unfold kfind, kadd_hc.
  rewrite (proj2 (pt_add_hc_wf_and_find intern (sym_expr_hash k) _ m Hint Hpt) (sym_expr_hash k2)).
  destruct (Z.eqb (sym_expr_hash k2) (sym_expr_hash k)) eqn:Eh.
  - apply Z.eqb_eq in Eh. rewrite Eh.
    destruct (pt_find (sym_expr_hash k) m) as [b0 |] eqn:Eb0.
    + apply bkt_find_add_neq; [exact (proj1 (proj2 (Hb _ _ Eb0))) | exact Hne].
    + simpl. destruct (sym_expr_cmp k2 k) eqn:Ec; [apply sym_expr_cmp_eq in Ec; contradiction | reflexivity | reflexivity].
  - reflexivity.
Qed.

Lemma kfind_add_eq : forall A k (a : A) m, wf_kmap m -> kfind k (kadd k a m) = Some a.
Proof. intros A k a m Hw. apply kfind_add_hc_eq; [intro; reflexivity | exact Hw]. Qed.

Lemma kfind_add_neq : forall A k k2 (a : A) m,
  wf_kmap m -> k2 <> k -> kfind k2 (kadd k a m) = kfind k2 m.
Proof. intros A k k2 a m Hw Hne. apply kfind_add_hc_neq; [intro; reflexivity | exact Hw | exact Hne]. Qed.

Theorem kadd_sorted : forall A k (a : A) m, ksorted m -> ksorted (kadd k a m).
Proof. intros A k a m Hw. apply kadd_hc_wf; [intro; reflexivity | exact Hw]. Qed.

Lemma kremove_hc_wf : forall A (intern : kmap A -> kmap A) k (m : kmap A),
  (forall t, intern t = t) ->
  wf_kmap m -> wf_kmap (kremove_hc intern k m).
Proof.
  intros A intern k m Hint [Hpt Hb]. unfold kremove_hc.
  destruct (pt_find (sym_expr_hash k) m) as [b0 |] eqn:Eb0; [| split; assumption].
  destruct (Hb _ _ Eb0) as [_ [Hs0 Hh0]].
  unfold bkt_remove.
  destruct (filter (fun e => negb (sym_expr_eqb k (fst e))) b0) as [| e1 r1] eqn:Eflt.
  - split.
    + exact (proj1 (pt_remove_hc_wf_and_find intern (sym_expr_hash k) m Hint Hpt)).
    + intros h b Hf.
      rewrite (proj2 (pt_remove_hc_wf_and_find intern (sym_expr_hash k) m Hint Hpt) h) in Hf.
      destruct (Z.eqb h (sym_expr_hash k)); [discriminate | exact (Hb h b Hf)].
  - split.
    + exact (proj1 (pt_add_hc_wf_and_find intern (sym_expr_hash k) (e1 :: r1) m Hint Hpt)).
    + intros h b Hf.
      rewrite (proj2 (pt_add_hc_wf_and_find intern (sym_expr_hash k) (e1 :: r1) m Hint Hpt) h) in Hf.
      destruct (Z.eqb h (sym_expr_hash k)) eqn:Eh.
      * apply Z.eqb_eq in Eh. subst h. inversion Hf; subst b.
        split; [discriminate |].
        split.
        -- rewrite <- Eflt. exact (bkt_filter_sorted A (fun k' => negb (sym_expr_eqb k k')) b0 Hs0).
        -- intros k0 a0 Hin. rewrite <- Eflt in Hin. apply filter_In in Hin as [Hin _].
           exact (Hh0 k0 a0 Hin).
      * exact (Hb h b Hf).
Qed.

Lemma kfind_remove_hc_eq : forall A (intern : kmap A -> kmap A) k (m : kmap A),
  (forall t, intern t = t) -> wf_kmap m ->
  kfind k (kremove_hc intern k m) = None.
Proof.
  intros A intern k m Hint [Hpt Hb]. unfold kfind, kremove_hc.
  destruct (pt_find (sym_expr_hash k) m) as [b0 |] eqn:Eb0.
  - destruct (Hb _ _ Eb0) as [_ [Hs0 _]].
    unfold bkt_remove.
    destruct (filter (fun e => negb (sym_expr_eqb k (fst e))) b0) as [| e1 r1] eqn:Eflt.
    + rewrite (proj2 (pt_remove_hc_wf_and_find intern (sym_expr_hash k) m Hint Hpt) (sym_expr_hash k)).
      rewrite Z.eqb_refl. reflexivity.
    + rewrite (proj2 (pt_add_hc_wf_and_find intern (sym_expr_hash k) (e1 :: r1) m Hint Hpt) (sym_expr_hash k)).
      rewrite Z.eqb_refl, <- Eflt.
      rewrite (bkt_find_filter A (fun k' => negb (sym_expr_eqb k k')) b0 k Hs0).
      rewrite sym_expr_eqb_refl. reflexivity.
  - rewrite Eb0. reflexivity.
Qed.

Lemma kfind_remove_hc_neq : forall A (intern : kmap A -> kmap A) k k2 (m : kmap A),
  (forall t, intern t = t) -> wf_kmap m -> k2 <> k ->
  kfind k2 (kremove_hc intern k m) = kfind k2 m.
Proof.
  intros A intern k k2 m Hint [Hpt Hb] Hne. unfold kfind, kremove_hc.
  destruct (pt_find (sym_expr_hash k) m) as [b0 |] eqn:Eb0; [| reflexivity].
  destruct (Hb _ _ Eb0) as [_ [Hs0 _]].
  unfold bkt_remove.
  destruct (filter (fun e => negb (sym_expr_eqb k (fst e))) b0) as [| e1 r1] eqn:Eflt.
  - rewrite (proj2 (pt_remove_hc_wf_and_find intern (sym_expr_hash k) m Hint Hpt) (sym_expr_hash k2)).
    destruct (Z.eqb (sym_expr_hash k2) (sym_expr_hash k)) eqn:Eh; [| reflexivity].
    apply Z.eqb_eq in Eh. rewrite Eh, Eb0.
    pose proof (bkt_find_filter A (fun k' => negb (sym_expr_eqb k k')) b0 k2 Hs0) as Hbf.
    cbn beta in Hbf. rewrite Eflt in Hbf. simpl in Hbf.
    rewrite (sym_expr_eqb_neq k k2 (fun H => Hne (eq_sym H))) in Hbf. simpl in Hbf.
    exact Hbf.
  - rewrite (proj2 (pt_add_hc_wf_and_find intern (sym_expr_hash k) (e1 :: r1) m Hint Hpt) (sym_expr_hash k2)).
    destruct (Z.eqb (sym_expr_hash k2) (sym_expr_hash k)) eqn:Eh; [| reflexivity].
    apply Z.eqb_eq in Eh. rewrite Eh, Eb0, <- Eflt.
    pose proof (bkt_find_filter A (fun k' => negb (sym_expr_eqb k k')) b0 k2 Hs0) as Hbf.
    cbn beta in Hbf. rewrite Hbf.
    rewrite (sym_expr_eqb_neq k k2 (fun H => Hne (eq_sym H))). reflexivity.
Qed.

Lemma kfind_remove_eq : forall A k (m : kmap A), wf_kmap m -> kfind k (kremove k m) = None.
Proof. intros A k m Hw. apply kfind_remove_hc_eq; [intro; reflexivity | exact Hw]. Qed.

Lemma kfind_remove_neq : forall A k k2 (m : kmap A),
  wf_kmap m -> k2 <> k -> kfind k2 (kremove k m) = kfind k2 m.
Proof. intros A k k2 m Hw Hne. apply kfind_remove_hc_neq; [intro; reflexivity | exact Hw | exact Hne]. Qed.

Theorem kremove_sorted : forall A k (m : kmap A), ksorted m -> ksorted (kremove k m).
Proof. intros A k m Hw. apply kremove_hc_wf; [intro; reflexivity | exact Hw]. Qed.

Lemma kfilter_hc_wf : forall A (intern : kmap A -> kmap A) (f : sym_expr -> bool) (m : kmap A),
  (forall t, intern t = t) -> wf_kmap m -> wf_kmap (kfilter_hc intern f m).
Proof.
  intros A intern f m Hint [Hpt Hb]. unfold kfilter_hc.
  destruct (pt_filter_map_hc_wf_and_find intern (fun _ b => bkt_filter f b) m Hint Hpt) as [Hpt' Hfind'].
  split; [exact Hpt' |].
  intros h b Hf. rewrite Hfind' in Hf.
  destruct (pt_find h m) as [b0 |] eqn:Eb0; [| discriminate].
  destruct (Hb _ _ Eb0) as [_ [Hs0 Hh0]].
  unfold bkt_filter in Hf.
  destruct (filter (fun e => f (fst e)) b0) as [| e1 r1] eqn:Eflt; [discriminate |].
  inversion Hf; subst b.
  split; [discriminate |].
  split; [rewrite <- Eflt; apply bkt_filter_sorted; exact Hs0 |].
  intros k0 a0 Hin. rewrite <- Eflt in Hin. apply filter_In in Hin as [Hin _].
  exact (Hh0 k0 a0 Hin).
Qed.

Lemma kfind_filter_hc : forall A (intern : kmap A -> kmap A) (f : sym_expr -> bool) (m : kmap A) k,
  (forall t, intern t = t) -> wf_kmap m ->
  kfind k (kfilter_hc intern f m) = if f k then kfind k m else None.
Proof.
  intros A intern f m k Hint [Hpt Hb]. unfold kfind, kfilter_hc.
  rewrite (proj2 (pt_filter_map_hc_wf_and_find intern (fun _ b => bkt_filter f b) m Hint Hpt) (sym_expr_hash k)).
  destruct (pt_find (sym_expr_hash k) m) as [b0 |] eqn:Eb0; [| destruct (f k); reflexivity].
  destruct (Hb _ _ Eb0) as [_ [Hs0 _]].
  unfold bkt_filter.
  pose proof (bkt_find_filter A f b0 k Hs0) as Hbf.
  destruct (filter (fun e => f (fst e)) b0) as [| e1 r1] eqn:Eflt; simpl in *; [exact Hbf | exact Hbf].
Qed.

Lemma kfind_In : forall A k (a : A) (m : kmap A),
  wf_kmap m -> kfind k m = Some a -> In (k, a) (kto_list m).
Proof.
  intros A k a m [Hpt Hb] Hf. unfold kfind in Hf.
  destruct (pt_find (sym_expr_hash k) m) as [b |] eqn:Eb; [| discriminate].
  unfold kto_list. apply in_flat_map. exists (sym_expr_hash k, b). split.
  - apply (proj2 (pt_to_list_In_iff m Hpt (sym_expr_hash k) b)). exact Eb.
  - simpl. exact (bkt_find_In _ _ _ _ Hf).
Qed.

(** Key sets ([Hcexprs.HCESet]): canonical strictly sorted lists of keys. *)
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

Fixpoint klist_sorted (l : list sym_expr) : Prop :=
  match l with
  | [] => True
  | k :: r =>
      match r with
      | [] => True
      | k2 :: _ => sym_expr_cmp k k2 = Lt /\ klist_sorted r
      end
  end.

Lemma klist_sorted_tail : forall k l, klist_sorted (k :: l) -> klist_sorted l.
Proof.
  intros k [| k2 r] H; [exact I | exact (proj2 H)].
Qed.

Fixpoint klist_insert (k : sym_expr) (l : list sym_expr) : list sym_expr :=
  match l with
  | [] => [k]
  | k' :: r =>
      match sym_expr_cmp k k' with
      | Eq => k' :: r
      | Lt => k :: k' :: r
      | Gt => k' :: klist_insert k r
      end
  end.

Lemma klist_insert_nonempty : forall k l, klist_insert k l <> [].
Proof.
  intros k [| k' r]; simpl; [discriminate |].
  destruct (sym_expr_cmp k k'); discriminate.
Qed.

Lemma klist_insert_sorted : forall k l, klist_sorted l -> klist_sorted (klist_insert k l).
Proof.
  intros k l. induction l as [| k' r IH]; intro Hs; [exact I |].
  simpl. destruct (sym_expr_cmp k k') eqn:E.
  - exact Hs.
  - split; [exact E | exact Hs].
  - assert (Hlt : sym_expr_cmp k' k = Lt) by (rewrite sym_expr_cmp_antisym, E; reflexivity).
    specialize (IH (klist_sorted_tail k' r Hs)).
    destruct r as [| k2 r2]; simpl in *; [split; [exact Hlt | exact I] |].
    destruct Hs as [H12 Hr].
    destruct (sym_expr_cmp k k2) eqn:E2; split; assumption.
Qed.

Lemma klist_insert_In : forall k l k',
  In k' (klist_insert k l) <-> k' = k \/ In k' l.
Proof.
  intros k l k'. induction l as [| k0 r IH]; simpl.
  - intuition congruence.
  - destruct (sym_expr_cmp k k0) eqn:E; simpl.
    + apply sym_expr_cmp_eq in E. subst k0. intuition congruence.
    + intuition congruence.
    + rewrite IH. intuition congruence.
Qed.

Definition klist_remove (k : sym_expr) (l : list sym_expr) : option (list sym_expr) :=
  match filter (fun k' => negb (sym_expr_eqb k k')) l with
  | [] => None
  | res => Some res
  end.

Lemma klist_remove_sorted : forall k l,
  klist_sorted l ->
  klist_sorted (filter (fun k' => negb (sym_expr_eqb k k')) l).
Proof.
  intros k l.
  assert (Hgen : forall l0, klist_sorted l0 ->
            klist_sorted (filter (fun k' => negb (sym_expr_eqb k k')) l0) /\
            forall k0, klist_sorted (k0 :: l0) ->
              klist_sorted (k0 :: filter (fun k' => negb (sym_expr_eqb k k')) l0)).
  { induction l0 as [| k' r IH]; intro Hs; simpl; [split; [exact I | intros; exact I] |].
    destruct (IH (klist_sorted_tail k' r Hs)) as [IH1 IH2].
    destruct (sym_expr_eqb k k') eqn:Ee; simpl.
    - split; [exact IH1 |].
      intros k0 H0. apply IH2. destruct r as [| k2 r2]; [exact I |].
      simpl in H0. destruct H0 as [H01 [H12 Hr]].
      split; [exact (sym_expr_cmp_trans _ _ _ H01 H12) | exact Hr].
    - split; [exact (IH2 k' Hs) |].
      intros k0 H0. simpl in H0. destruct H0 as [H01 _].
      split; [exact H01 | exact (IH2 k' Hs)]. }
  intro Hs. exact (proj1 (Hgen l Hs)).
Qed.

Fixpoint klist_union_raw (l1 : list sym_expr) : list sym_expr -> list sym_expr :=
  match l1 with
  | [] => fun l2 => l2
  | x :: r1 =>
      fix go (l2 : list sym_expr) : list sym_expr :=
        match l2 with
        | [] => x :: r1
        | y :: r2 =>
            match sym_expr_cmp x y with
            | Eq => x :: klist_union_raw r1 r2
            | Lt => x :: klist_union_raw r1 (y :: r2)
            | Gt => y :: go r2
            end
        end
  end.

Definition klist_union (l1 l2 : list sym_expr) : list sym_expr :=
  if klist_eqb l1 l2 then l1 else klist_union_raw l1 l2.

Lemma klist_union_idem : forall l, klist_union l l = l.
Proof.
  intro l. unfold klist_union. rewrite (proj2 (klist_eqb_eq l l) eq_refl). reflexivity.
Qed.

Lemma klist_union_raw_In : forall l1 l2 k,
  In k (klist_union_raw l1 l2) <-> In k l1 \/ In k l2.
Proof.
  induction l1 as [| x r1 IH1]; intros l2 k; simpl; [tauto |].
  induction l2 as [| y r2 IH2]; simpl; [tauto |].
  destruct (sym_expr_cmp x y) eqn:E; simpl.
  - apply sym_expr_cmp_eq in E. subst y. rewrite IH1. tauto.
  - rewrite IH1. simpl. tauto.
  - rewrite IH2. tauto.
Qed.

Lemma klist_union_In : forall l1 l2 k,
  In k (klist_union l1 l2) <-> In k l1 \/ In k l2.
Proof.
  intros l1 l2 k. unfold klist_union.
  destruct (klist_eqb l1 l2) eqn:Ee.
  - apply klist_eqb_eq in Ee. subst l2. tauto.
  - apply klist_union_raw_In.
Qed.

Lemma klist_union_raw_sorted : forall l1 l2,
  klist_sorted l1 -> klist_sorted l2 -> klist_sorted (klist_union_raw l1 l2).
Proof.
  assert (Hgen : forall l1 l2, klist_sorted l1 -> klist_sorted l2 ->
            klist_sorted (klist_union_raw l1 l2) /\
            forall k0, klist_sorted (k0 :: l1) -> klist_sorted (k0 :: l2) ->
              klist_sorted (k0 :: klist_union_raw l1 l2)).
  { induction l1 as [| x r1 IH1]; intros l2 Hs1 Hs2.
    - simpl. split; [exact Hs2 | intros k0 _ H02; exact H02].
    - induction l2 as [| y r2 IH2].
      + simpl. split; [exact Hs1 | intros k0 H01 _; exact H01].
      + simpl. destruct (sym_expr_cmp x y) eqn:E.
        * apply sym_expr_cmp_eq in E. subst y.
          destruct (IH1 r2 (klist_sorted_tail _ _ Hs1) (klist_sorted_tail _ _ Hs2)) as [_ IHb].
          split; [exact (IHb x Hs1 Hs2) |].
          intros k0 H01 _. simpl in H01. destruct H01 as [H0x _].
          split; [exact H0x | exact (IHb x Hs1 Hs2)].
        * destruct (IH1 (y :: r2) (klist_sorted_tail _ _ Hs1) Hs2) as [_ IHb].
          assert (Hxy : klist_sorted (x :: y :: r2)) by (split; [exact E | exact Hs2]).
          split; [exact (IHb x Hs1 Hxy) |].
          intros k0 H01 _. simpl in H01. destruct H01 as [H0x _].
          split; [exact H0x | exact (IHb x Hs1 Hxy)].
        * assert (Hyx : sym_expr_cmp y x = Lt) by (rewrite sym_expr_cmp_antisym, E; reflexivity).
          destruct (IH2 (klist_sorted_tail _ _ Hs2)) as [_ IHb].
          assert (Hy1 : klist_sorted (y :: x :: r1)) by (split; [exact Hyx | exact Hs1]).
          split; [exact (IHb y Hy1 Hs2) |].
          intros k0 _ H02. simpl in H02. destruct H02 as [H0y _].
          split; [exact H0y | exact (IHb y Hy1 Hs2)]. }
  intros l1 l2 H1 H2. exact (proj1 (Hgen l1 l2 H1 H2)).
Qed.

Lemma klist_union_sorted : forall l1 l2,
  klist_sorted l1 -> klist_sorted l2 -> klist_sorted (klist_union l1 l2).
Proof.
  intros l1 l2 H1 H2. unfold klist_union.
  destruct (klist_eqb l1 l2); [exact H1 | apply klist_union_raw_sorted; assumption].
Qed.

Lemma klist_union_nonempty : forall l1 l2,
  l1 <> [] -> l2 <> [] -> klist_union l1 l2 <> [].
Proof.
  intros [| x r1] [| y r2] H1 H2; try contradiction.
  unfold klist_union. destruct (klist_eqb (x :: r1) (y :: r2)); [discriminate |].
  simpl. destruct (sym_expr_cmp x y); discriminate.
Qed.

(** Canonical Patricia-tree reverse index from bases to key sets
    ([Hcexprs.BaseToHCESet]). *)
Definition bmap : Type := ptree (list sym_expr).

Definition bempty : bmap := pt_empty.

Definition bfind (b : base_id) (m : bmap) : list sym_expr :=
  match pt_find b m with
  | None => []
  | Some l => l
  end.

Definition badd_hc (intern : bmap -> bmap) (b : base_id) (k : sym_expr) (m : bmap) : bmap :=
  match pt_find b m with
  | None => pt_add_hc intern b [k] m
  | Some l =>
      if kmem k l then m
      else pt_add_hc intern b (klist_insert k l) m
  end.

Definition badd (b : base_id) (k : sym_expr) (m : bmap) : bmap :=
  badd_hc (fun x => x) b k m.

Definition badd_all_hc (intern : bmap -> bmap) (bs : list base_id) (k : sym_expr) (m : bmap) : bmap :=
  fold_left (fun acc b => badd_hc intern b k acc) bs m.

Definition badd_all (bs : list base_id) (k : sym_expr) (m : bmap) : bmap :=
  badd_all_hc (fun x => x) bs k m.

Definition bremove_at_hc (intern : bmap -> bmap) (b : base_id) (k : sym_expr) (m : bmap) : bmap :=
  match pt_find b m with
  | None => m
  | Some l =>
      match klist_remove k l with
      | None => pt_remove_hc intern b m
      | Some l' => pt_add_hc intern b l' m
      end
  end.

Definition bremove_bases_hc (intern : bmap -> bmap) (bs : list base_id)
    (k : sym_expr) (m : bmap) : bmap :=
  fold_left (fun acc b => bremove_at_hc intern b k acc) bs m.

Definition bremove_hc (intern : bmap -> bmap) (k : sym_expr) (m : bmap) : bmap :=
  pt_filter_map_hc intern (fun _ l => klist_remove k l) m.

Definition bremove (k : sym_expr) (m : bmap) : bmap :=
  bremove_hc (fun x => x) k m.

Definition wf_bmap (m : bmap) : Prop :=
  wf_ptree m /\
  forall b l, pt_find b m = Some l -> l <> [] /\ klist_sorted l.

Lemma bempty_wf : wf_bmap bempty.
Proof.
  unfold bempty. split; [constructor | intros b l H; rewrite pt_find_empty in H; discriminate].
Qed.

Lemma badd_hc_wf : forall intern b k m,
  (forall t, intern t = t) -> wf_bmap m -> wf_bmap (badd_hc intern b k m).
Proof.
  intros intern b k m Hint [Hpt Hb]. unfold badd_hc.
  destruct (pt_find b m) as [l |] eqn:Eb.
  - destruct (kmem k l); [split; assumption |].
    destruct (Hb _ _ Eb) as [_ Hsl].
    split; [exact (proj1 (pt_add_hc_wf_and_find intern b _ m Hint Hpt)) |].
    intros b0 l0 Hf.
    rewrite (proj2 (pt_add_hc_wf_and_find intern b _ m Hint Hpt) b0) in Hf.
    destruct (Z.eqb b0 b).
    + inversion Hf; subst l0. split; [apply klist_insert_nonempty | apply klist_insert_sorted; exact Hsl].
    + exact (Hb b0 l0 Hf).
  - split; [exact (proj1 (pt_add_hc_wf_and_find intern b [k] m Hint Hpt)) |].
    intros b0 l0 Hf.
    rewrite (proj2 (pt_add_hc_wf_and_find intern b [k] m Hint Hpt) b0) in Hf.
    destruct (Z.eqb b0 b).
    + inversion Hf; subst l0. split; [discriminate | exact I].
    + exact (Hb b0 l0 Hf).
Qed.

Lemma badd_all_hc_wf : forall intern bs k m,
  (forall t, intern t = t) -> wf_bmap m -> wf_bmap (badd_all_hc intern bs k m).
Proof.
  intros intern bs. induction bs as [| b r IH]; intros k m Hint Hw; simpl.
  - exact Hw.
  - apply IH; [exact Hint | apply badd_hc_wf; assumption].
Qed.

Lemma bfind_badd_hc_same : forall intern b k m,
  (forall t, intern t = t) -> wf_bmap m -> In k (bfind b (badd_hc intern b k m)).
Proof.
  intros intern b k m Hint [Hpt _]. unfold bfind, badd_hc.
  destruct (pt_find b m) as [l |] eqn:Eb.
  - destruct (kmem k l) eqn:Em.
    + rewrite Eb. apply kmem_In. exact Em.
    + rewrite (proj2 (pt_add_hc_wf_and_find intern b _ m Hint Hpt) b), Z.eqb_refl.
      apply klist_insert_In. left. reflexivity.
  - rewrite (proj2 (pt_add_hc_wf_and_find intern b [k] m Hint Hpt) b), Z.eqb_refl.
    left. reflexivity.
Qed.

Lemma bfind_badd_hc_mono : forall intern b k m b' k',
  (forall t, intern t = t) -> wf_bmap m ->
  In k' (bfind b' m) -> In k' (bfind b' (badd_hc intern b k m)).
Proof.
  intros intern b k m b' k' Hint [Hpt _] Hin. unfold bfind, badd_hc in *.
  destruct (pt_find b m) as [l |] eqn:Eb.
  - destruct (kmem k l); [exact Hin |].
    rewrite (proj2 (pt_add_hc_wf_and_find intern b _ m Hint Hpt) b').
    destruct (Z.eqb b' b) eqn:Eeq.
    + apply Z.eqb_eq in Eeq. subst b'. rewrite Eb in Hin.
      apply klist_insert_In. right. exact Hin.
    + exact Hin.
  - rewrite (proj2 (pt_add_hc_wf_and_find intern b [k] m Hint Hpt) b').
    destruct (Z.eqb b' b) eqn:Eeq.
    + apply Z.eqb_eq in Eeq. subst b'. rewrite Eb in Hin. contradiction.
    + exact Hin.
Qed.

Lemma bfind_badd_all_hc_mono : forall intern bs k m b' k',
  (forall t, intern t = t) -> wf_bmap m ->
  In k' (bfind b' m) -> In k' (bfind b' (badd_all_hc intern bs k m)).
Proof.
  intros intern bs. induction bs as [| b r IH]; intros k m b' k' Hint Hw Hin; simpl.
  - exact Hin.
  - apply IH; [exact Hint | apply badd_hc_wf; assumption | apply bfind_badd_hc_mono; assumption].
Qed.

Lemma bfind_badd_all_hc_same : forall intern bs k m b,
  (forall t, intern t = t) -> wf_bmap m ->
  In b bs -> In k (bfind b (badd_all_hc intern bs k m)).
Proof.
  intros intern bs. induction bs as [| b0 r IH]; intros k m b Hint Hw Hin; simpl.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + subst b0. apply bfind_badd_all_hc_mono;
        [exact Hint | apply badd_hc_wf; assumption | apply bfind_badd_hc_same; assumption].
    + apply IH; [exact Hint | apply badd_hc_wf; assumption | exact Hin].
Qed.

Lemma bremove_at_hc_wf : forall intern b k m,
  (forall t, intern t = t) -> wf_bmap m -> wf_bmap (bremove_at_hc intern b k m).
Proof.
  intros intern b k m Hint [Hpt Hb]. unfold bremove_at_hc.
  destruct (pt_find b m) as [l |] eqn:Eb; [| split; assumption].
  destruct (Hb _ _ Eb) as [_ Hsl].
  unfold klist_remove.
  destruct (filter (fun k' => negb (sym_expr_eqb k k')) l) as [| x r] eqn:Eflt.
  - split; [exact (proj1 (pt_remove_hc_wf_and_find intern b m Hint Hpt)) |].
    intros b0 l0 Hf.
    rewrite (proj2 (pt_remove_hc_wf_and_find intern b m Hint Hpt) b0) in Hf.
    destruct (Z.eqb b0 b); [discriminate | exact (Hb b0 l0 Hf)].
  - split; [exact (proj1 (pt_add_hc_wf_and_find intern b (x :: r) m Hint Hpt)) |].
    intros b0 l0 Hf.
    rewrite (proj2 (pt_add_hc_wf_and_find intern b (x :: r) m Hint Hpt) b0) in Hf.
    destruct (Z.eqb b0 b).
    + inversion Hf; subst l0. split; [discriminate | rewrite <- Eflt; apply klist_remove_sorted; exact Hsl].
    + exact (Hb b0 l0 Hf).
Qed.

Lemma bremove_bases_hc_wf : forall intern bs k m,
  (forall t, intern t = t) -> wf_bmap m -> wf_bmap (bremove_bases_hc intern bs k m).
Proof.
  intros intern bs. induction bs as [| b r IH]; intros k m Hint Hw; simpl.
  - exact Hw.
  - apply IH; [exact Hint | apply bremove_at_hc_wf; assumption].
Qed.

Lemma bfind_bremove_at_hc_neq : forall intern b0 k m b k',
  (forall t, intern t = t) -> wf_bmap m -> k' <> k ->
  In k' (bfind b (bremove_at_hc intern b0 k m)) <-> In k' (bfind b m).
Proof.
  intros intern b0 k m b k' Hint [Hpt _] Hne. unfold bfind, bremove_at_hc.
  destruct (pt_find b0 m) as [l |] eqn:Eb0; [| tauto].
  unfold klist_remove.
  destruct (filter (fun x => negb (sym_expr_eqb k x)) l) as [| x r] eqn:Eflt.
  - rewrite (proj2 (pt_remove_hc_wf_and_find intern b0 m Hint Hpt) b).
    destruct (Z.eqb b b0) eqn:Eeq; [| tauto].
    apply Z.eqb_eq in Eeq. subst b. rewrite Eb0.
    split; [contradiction |].
    intro Hin.
    assert (Hf : In k' (filter (fun x0 => negb (sym_expr_eqb k x0)) l)).
    { apply filter_In. split; [exact Hin | rewrite (sym_expr_eqb_neq k k' (fun H => Hne (eq_sym H))); reflexivity]. }
    rewrite Eflt in Hf. exact Hf.
  - rewrite (proj2 (pt_add_hc_wf_and_find intern b0 (x :: r) m Hint Hpt) b).
    destruct (Z.eqb b b0) eqn:Eeq; [| tauto].
    apply Z.eqb_eq in Eeq. subst b. rewrite Eb0, <- Eflt, filter_In.
    rewrite (sym_expr_eqb_neq k k' (fun H => Hne (eq_sym H))). simpl. tauto.
Qed.

Lemma bfind_bremove_bases_hc_neq : forall intern bs k m b k',
  (forall t, intern t = t) -> wf_bmap m -> k' <> k ->
  In k' (bfind b (bremove_bases_hc intern bs k m)) <-> In k' (bfind b m).
Proof.
  intros intern bs. induction bs as [| b0 r IH]; intros k m b k' Hint Hw Hne; simpl; [tauto |].
  rewrite (IH k _ b k' Hint (bremove_at_hc_wf intern b0 k m Hint Hw) Hne).
  exact (bfind_bremove_at_hc_neq intern b0 k m b k' Hint Hw Hne).
Qed.

Lemma bremove_hc_wf : forall intern k m,
  (forall t, intern t = t) -> wf_bmap m -> wf_bmap (bremove_hc intern k m).
Proof.
  intros intern k m Hint [Hpt Hb]. unfold bremove_hc.
  destruct (pt_filter_map_hc_wf_and_find intern (fun _ l => klist_remove k l) m Hint Hpt) as [Hpt' Hf'].
  split; [exact Hpt' |].
  intros b l Hf. rewrite Hf' in Hf.
  destruct (pt_find b m) as [l0 |] eqn:Eb0; [| discriminate].
  destruct (Hb _ _ Eb0) as [_ Hsl0]. unfold klist_remove in Hf.
  destruct (filter (fun k' => negb (sym_expr_eqb k k')) l0) as [| x r] eqn:Eflt; [discriminate |].
  inversion Hf; subst l. split; [discriminate | rewrite <- Eflt; apply klist_remove_sorted; exact Hsl0].
Qed.

Lemma bfind_bremove_hc : forall intern k m b k',
  (forall t, intern t = t) -> wf_bmap m ->
  In k' (bfind b (bremove_hc intern k m)) <-> In k' (bfind b m) /\ k' <> k.
Proof.
  intros intern k m b k' Hint [Hpt _]. unfold bfind, bremove_hc.
  rewrite (proj2 (pt_filter_map_hc_wf_and_find intern (fun _ l => klist_remove k l) m Hint Hpt) b).
  destruct (pt_find b m) as [l |] eqn:Eb; [| simpl; tauto].
  unfold klist_remove.
  destruct (filter (fun x => negb (sym_expr_eqb k x)) l) as [| x r] eqn:Eflt.
  - split; [contradiction |].
    intros [Hin Hne].
    assert (Hf : In k' (filter (fun x0 => negb (sym_expr_eqb k x0)) l)).
    { apply filter_In. split; [exact Hin | rewrite (sym_expr_eqb_neq k k' (fun H => Hne (eq_sym H))); reflexivity]. }
    rewrite Eflt in Hf. exact Hf.
  - rewrite <- Eflt, filter_In, negb_true_iff. split.
    + intros [Hin Hne]. split; [exact Hin | intro He; subst k'; rewrite sym_expr_eqb_refl in Hne; discriminate].
    + intros [Hin Hne]. split; [exact Hin | apply sym_expr_eqb_neq; intro He; apply Hne; symmetry; exact He].
Qed.

Lemma bfind_badd_same : forall b k m, wf_bmap m -> In k (bfind b (badd b k m)).
Proof. intros b k m Hw. apply bfind_badd_hc_same; [intro; reflexivity | exact Hw]. Qed.

Lemma bfind_badd_mono : forall b k m b' k',
  wf_bmap m -> In k' (bfind b' m) -> In k' (bfind b' (badd b k m)).
Proof. intros b k m b' k' Hw. apply bfind_badd_hc_mono; [intro; reflexivity | exact Hw]. Qed.

Lemma bfind_badd_all_mono : forall bs k m b' k',
  wf_bmap m -> In k' (bfind b' m) -> In k' (bfind b' (badd_all bs k m)).
Proof. intros bs k m b' k' Hw. apply bfind_badd_all_hc_mono; [intro; reflexivity | exact Hw]. Qed.

Lemma bfind_badd_all_same : forall bs k m b,
  wf_bmap m -> In b bs -> In k (bfind b (badd_all bs k m)).
Proof. intros bs k m b Hw. apply bfind_badd_all_hc_same; [intro; reflexivity | exact Hw]. Qed.

Lemma bfind_bremove : forall k m b k',
  wf_bmap m ->
  In k' (bfind b (bremove k m)) <-> In k' (bfind b m) /\ k' <> k.
Proof. intros k m b k' Hw. apply bfind_bremove_hc; [intro; reflexivity | exact Hw]. Qed.

(** Parametric pure hash-consing and O(1) fast-equality hooks supplied by an
    OCaml adapter (with [sl_hc_default] as the pure identity specialization). *)
Record sl_hc_hooks : Type := mk_sl_hc_hooks {
  slhc_intern_val : kmap aval -> kmap aval;
  slhc_fast_eq_val : kmap aval -> kmap aval -> bool;
  slhc_val_eq_val : list (sym_expr * aval) -> list (sym_expr * aval) -> bool;
  slhc_intern_zone : kmap zone -> kmap zone;
  slhc_fast_eq_zone : kmap zone -> kmap zone -> bool;
  slhc_val_eq_zone : list (sym_expr * zone) -> list (sym_expr * zone) -> bool;
  slhc_intern_bmap : bmap -> bmap;
  slhc_fast_eq_bmap : bmap -> bmap -> bool;
  slhc_val_eq_bmap : list sym_expr -> list sym_expr -> bool;
}.

Definition wf_sl_hc_hooks (h : sl_hc_hooks) : Prop :=
  (forall t, slhc_intern_val h t = t) /\
  (forall t1 t2, slhc_fast_eq_val h t1 t2 = true -> forall k, pt_find k t1 = pt_find k t2) /\
  (forall v1 v2, slhc_val_eq_val h v1 v2 = true -> v1 = v2) /\
  (forall t, slhc_intern_zone h t = t) /\
  (forall t1 t2, slhc_fast_eq_zone h t1 t2 = true -> forall k, pt_find k t1 = pt_find k t2) /\
  (forall v1 v2, slhc_val_eq_zone h v1 v2 = true -> v1 = v2) /\
  (forall t, slhc_intern_bmap h t = t) /\
  (forall t1 t2, slhc_fast_eq_bmap h t1 t2 = true -> forall k, pt_find k t1 = pt_find k t2) /\
  (forall v1 v2, slhc_val_eq_bmap h v1 v2 = true -> v1 = v2).

Definition sl_hc_default : sl_hc_hooks :=
  mk_sl_hc_hooks
    (fun t => t) (fun _ _ => false) (fun _ _ => false)
    (fun t => t) (fun _ _ => false) (fun _ _ => false)
    (fun t => t) (fun _ _ => false) (fun _ _ => false).

Lemma sl_hc_default_wf : wf_sl_hc_hooks sl_hc_default.
Proof.
  repeat split; simpl; intros; try reflexivity; discriminate.
Qed.

(** ========================================================================= *)
(** Section 7: Abstract state, well-formedness, and concretization            *)
(** ========================================================================= *)

(** The four fields of [Symbolic_locs.Memory.memory], all canonical Patricia
    trees backed by [HptmapVerified]. *)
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
  wf_kmap (sl_values s) /\
  wf_kmap (sl_zones s) /\
  wf_bmap (sl_deps s) /\
  wf_bmap (sl_syn s) /\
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
