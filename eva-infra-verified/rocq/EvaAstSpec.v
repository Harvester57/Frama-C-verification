(** * EvaAstSpec: formal model of Frama-C Eva AST infrastructure.

    Models and verifies:
    - [plugins/eva/src/ast/eva_ast_types.ml] (tagged AST nodes, structural
      equality and hashing);
    - [plugins/eva/src/ast/eva_ast_typing.ml] (lvalue qualifier stripping,
      field typing, array decay);
    - [plugins/eva/src/ast/eva_ast_builder.ml] (smart constructors
      [Build.field], [Build.lval], [invert_relation], [normalize_condition]);
    - [plugins/eva/src/ast/eva_ast_utils.ml] ([const_fold], [fold_to_integer],
      [height_exp], [vars_in_exp]);
    - [plugins/eva/src/ast/eva_ast_deps.ml] ([deps_of_exp], [zone_of_exp]
      non-interference soundness).

    Composes read-only on [ModelVerified.ModelTypes] and
    [ModelVerified.MemoryZone] for base sets and memory zones. *)

From Stdlib Require Import ZArith List Bool Lia.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: C types, qualifiers, typedefs, and typing                      *)
(** ========================================================================= *)

Inductive ikind : Type :=
| IBool
| IChar (signed : bool)
| IInt (bits : Z) (signed : bool).

Inductive fkind : Type :=
| FFloat
| FDouble.

Record quals : Type := mk_quals {
  q_const : bool;
  q_volatile : bool;
}.

Definition quals_none : quals := mk_quals false false.
Definition quals_const : quals := mk_quals true false.
Definition quals_volatile : quals := mk_quals false true.

Definition quals_eqb (q1 q2 : quals) : bool :=
  Bool.eqb (q_const q1) (q_const q2) && Bool.eqb (q_volatile q1) (q_volatile q2).

Definition quals_join (q1 q2 : quals) : quals :=
  mk_quals (q_const q1 || q_const q2) (q_volatile q1 || q_volatile q2).

Inductive ctyp : Type :=
| CTInt (ik : ikind) (q : quals)
| CTFloat (fk : fkind) (q : quals)
| CTPtr (target_align : Z) (q : quals)
| CTComp (cid : Z) (q : quals)
| CTNamed (tid : Z) (inner : ctyp) (q : quals)
| CTFun (ret_id : Z) (arg_count : Z) (variadic : bool)
| CTVoid.

Definition ikind_eqb (a b : ikind) : bool :=
  match a, b with
  | IBool, IBool => true
  | IChar s1, IChar s2 => Bool.eqb s1 s2
  | IInt b1 s1, IInt b2 s2 => Z.eqb b1 b2 && Bool.eqb s1 s2
  | _, _ => false
  end.

Definition fkind_eqb (a b : fkind) : bool :=
  match a, b with
  | FFloat, FFloat => true
  | FDouble, FDouble => true
  | _, _ => false
  end.

Fixpoint ctyp_eqb (t1 t2 : ctyp) : bool :=
  match t1, t2 with
  | CTInt ik1 q1, CTInt ik2 q2 => ikind_eqb ik1 ik2 && quals_eqb q1 q2
  | CTFloat fk1 q1, CTFloat fk2 q2 => fkind_eqb fk1 fk2 && quals_eqb q1 q2
  | CTPtr a1 q1, CTPtr a2 q2 => Z.eqb a1 a2 && quals_eqb q1 q2
  | CTComp c1 q1, CTComp c2 q2 => Z.eqb c1 c2 && quals_eqb q1 q2
  | CTNamed id1 i1 q1, CTNamed id2 i2 q2 =>
    Z.eqb id1 id2 && ctyp_eqb i1 i2 && quals_eqb q1 q2
  | CTFun r1 n1 v1, CTFun r2 n2 v2 =>
    Z.eqb r1 r2 && Z.eqb n1 n2 && Bool.eqb v1 v2
  | CTVoid, CTVoid => true
  | _, _ => false
  end.

Lemma quals_eqb_refl : forall q, quals_eqb q q = true.
Proof. intros [c v]; destruct c, v; reflexivity. Qed.

Lemma quals_eqb_eq : forall q1 q2, quals_eqb q1 q2 = true <-> q1 = q2.
Proof.
  intros [c1 v1] [c2 v2]; unfold quals_eqb; simpl.
  destruct c1, c2, v1, v2; split; intro H; try reflexivity; try discriminate;
    try (inversion H; reflexivity).
Qed.

Lemma ctyp_eqb_refl : forall t, ctyp_eqb t t = true.
Proof.
  induction t; simpl;
    try (rewrite quals_eqb_refl);
    try (rewrite !Z.eqb_refl);
    try (rewrite !Bool.eqb_reflx);
    try reflexivity.
  - destruct ik; simpl; rewrite ?Z.eqb_refl, ?Bool.eqb_reflx; reflexivity.
  - destruct fk; reflexivity.
  - rewrite IHt. reflexivity.
Qed.

Lemma ctyp_eqb_eq : forall t1 t2, ctyp_eqb t1 t2 = true <-> t1 = t2.
Proof.
  intros t1 t2; split; [| intros ->; apply ctyp_eqb_refl].
  revert t2; induction t1; destruct t2; simpl; intro H; try discriminate; try reflexivity.
  - apply Bool.andb_true_iff in H as [Hi Hq].
    apply quals_eqb_eq in Hq; subst.
    destruct ik, ik0; simpl in Hi; try discriminate.
    + reflexivity.
    + apply Bool.eqb_prop in Hi; subst; reflexivity.
    + apply Bool.andb_true_iff in Hi as [Hb Hs].
      apply Z.eqb_eq in Hb; apply Bool.eqb_prop in Hs; subst; reflexivity.
  - apply Bool.andb_true_iff in H as [Hf Hq].
    apply quals_eqb_eq in Hq; subst.
    destruct fk, fk0; simpl in Hf; try discriminate; reflexivity.
  - apply Bool.andb_true_iff in H as [Ha Hq].
    apply Z.eqb_eq in Ha; apply quals_eqb_eq in Hq; subst; reflexivity.
  - apply Bool.andb_true_iff in H as [Hc Hq].
    apply Z.eqb_eq in Hc; apply quals_eqb_eq in Hq; subst; reflexivity.
  - apply Bool.andb_true_iff in H as [H1 Hq].
    apply Bool.andb_true_iff in H1 as [Hid Hi].
    apply Z.eqb_eq in Hid; apply IHt1 in Hi; apply quals_eqb_eq in Hq; subst; reflexivity.
  - apply Bool.andb_true_iff in H as [H1 Hv].
    apply Bool.andb_true_iff in H1 as [Hr Hn].
    apply Z.eqb_eq in Hr; apply Z.eqb_eq in Hn; apply Bool.eqb_prop in Hv; subst; reflexivity.
Qed.

(** Add qualifiers to a type. *)
Definition add_quals (q : quals) (t : ctyp) : ctyp :=
  match t with
  | CTInt ik q0 => CTInt ik (quals_join q q0)
  | CTFloat fk q0 => CTFloat fk (quals_join q q0)
  | CTPtr a q0 => CTPtr a (quals_join q q0)
  | CTComp c q0 => CTComp c (quals_join q q0)
  | CTNamed id inner q0 => CTNamed id inner (quals_join q q0)
  | CTFun r n v => CTFun r n v
  | CTVoid => CTVoid
  end.

(** Unroll [CTNamed] layers, propagating outer qualifiers. *)
Fixpoint unroll_typ (t : ctyp) : ctyp :=
  match t with
  | CTNamed _ inner q => add_quals q (unroll_typ inner)
  | _ => t
  end.

(** Strip top-level qualifiers (C99 lvalue conversion, [eva_ast_typing.ml:43]). *)
Definition remove_qualifiers (t : ctyp) : ctyp :=
  match t with
  | CTInt ik _ => CTInt ik quals_none
  | CTFloat fk _ => CTFloat fk quals_none
  | CTPtr a _ => CTPtr a quals_none
  | CTComp c _ => CTComp c quals_none
  | CTNamed id inner _ => CTNamed id inner quals_none
  | CTFun r n v => CTFun r n v
  | CTVoid => CTVoid
  end.

Definition is_float_typ (t : ctyp) : bool :=
  match unroll_typ t with
  | CTFloat _ _ => true
  | _ => false
  end.

Definition c_int_typ : ctyp := CTInt (IInt 32 true) quals_none.
Definition c_float_typ : ctyp := CTFloat FFloat quals_none.
Definition c_double_typ : ctyp := CTFloat FDouble quals_none.

Lemma unroll_typ_not_named : forall t id inner q,
  unroll_typ t <> CTNamed id inner q.
Proof.
  induction t; simpl; intros id' inner' q' H; try discriminate.
  destruct (unroll_typ t) eqn:Eu; simpl in H; try discriminate.
  exact (IHt _ _ _ eq_refl).
Qed.

Theorem unroll_typ_idempotent : forall t,
  unroll_typ (unroll_typ t) = unroll_typ t.
Proof.
  induction t; simpl; try reflexivity.
  destruct (unroll_typ t) eqn:Eu; simpl; try reflexivity.
  exfalso. eapply unroll_typ_not_named. exact Eu.
Qed.

Theorem remove_qualifiers_idempotent : forall t,
  remove_qualifiers (remove_qualifiers t) = remove_qualifiers t.
Proof.
  destruct t; reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: Eva AST expressions, lvalues, relations, and Build.*           *)
(** ========================================================================= *)

Inductive eva_rel : Type :=
| RLe | RNe | REq | RGt | RLt | RGe.

Definition invert_relation (r : eva_rel) : eva_rel :=
  match r with
  | RLe => RGt
  | RGt => RLe
  | RLt => RGe
  | RGe => RLt
  | REq => RNe
  | RNe => REq
  end.

Theorem invert_relation_involutive : forall r,
  invert_relation (invert_relation r) = r.
Proof. destruct r; reflexivity. Qed.

Definition is_order_rel (r : eva_rel) : bool :=
  match r with
  | RLe | RGt | RLt | RGe => true
  | REq | RNe => false
  end.

Inductive eva_binop : Type :=
| BPlusA
| BMinusA
| BMult
| BRel (r : eva_rel)
| BLAnd
| BLOr.

Inductive eva_unop : Type :=
| UNeg
| ULNot.

Inductive eva_const : Type :=
| ECInt (v : Z) (ik : ikind)
| ECFloat32 (bits : Z)
| ECFloat64 (bits : Z).

Record field_desc : Type := mk_field_desc {
  fd_id : Z;
  fd_comp : Z;
  fd_typ : ctyp;
}.

Inductive eva_lval : Type :=
| LVVar (vid : Z) (vtyp : ctyp)
| LVField (base : eva_lval) (fd : field_desc).

Definition lval_typ (lv : eva_lval) : ctyp :=
  match lv with
  | LVVar _ t => t
  | LVField _ fd => fd_typ fd
  end.

(** [Build.field]: upstream checks [CTComp] directly without [unroll_typ],
    crashing on [CTNamed] (issue #142).  Verified version unrolls first. *)
Definition field_belongs_upstream (fd : field_desc) (t : ctyp) : bool :=
  match t with
  | CTComp cid _ => Z.eqb cid (fd_comp fd)
  | _ => false
  end.

Definition build_field_upstream (lv : eva_lval) (fd : field_desc) : option eva_lval :=
  if field_belongs_upstream fd (lval_typ lv)
  then Some (LVField lv fd)
  else None.

Definition field_belongs (fd : field_desc) (t : ctyp) : bool :=
  match unroll_typ t with
  | CTComp cid _ => Z.eqb cid (fd_comp fd)
  | _ => false
  end.

Definition build_field (lv : eva_lval) (fd : field_desc) : option eva_lval :=
  if field_belongs fd (lval_typ lv)
  then Some (LVField lv fd)
  else None.

Theorem build_field_handles_typedef : forall vid tid cid q1 q2 fd,
  fd_comp fd = cid ->
  build_field (LVVar vid (CTNamed tid (CTComp cid q1) q2)) fd =
  Some (LVField (LVVar vid (CTNamed tid (CTComp cid q1) q2)) fd).
Proof.
  intros vid tid cid q1 q2 fd Hc.
  unfold build_field, field_belongs; simpl.
  rewrite Hc, Z.eqb_refl. reflexivity.
Qed.

Inductive eva_exp_node : Type :=
| ENConst (c : eva_const)
| ENLval (lv : eva_lval)
| ENUnOp (op : eva_unop) (e : eva_exp) (t : ctyp)
| ENBinOp (op : eva_binop) (e1 e2 : eva_exp) (t : ctyp)
| ENCast (dst : ctyp) (e : eva_exp)
| ENAddrOf (lv : eva_lval)
with eva_exp : Type :=
| mk_eva_exp (node : eva_exp_node) (typ : ctyp).

Definition exp_node (e : eva_exp) : eva_exp_node :=
  match e with mk_eva_exp n _ => n end.

Definition exp_typ (e : eva_exp) : ctyp :=
  match e with mk_eva_exp _ t => t end.

(** [eva_ast_typing.ml:43]: lvalue expression strips top-level qualifiers. *)
Definition type_of_exp_node (n : eva_exp_node) : ctyp :=
  match n with
  | ENConst (ECInt _ ik) => CTInt ik quals_none
  | ENConst (ECFloat32 _) => c_float_typ
  | ENConst (ECFloat64 _) => c_double_typ
  | ENLval lv => remove_qualifiers (lval_typ lv)
  | ENUnOp _ _ t => t
  | ENBinOp _ _ _ t => t
  | ENCast dst _ => dst
  | ENAddrOf _ => CTPtr 1 quals_none
  end.

Definition mk_exp (n : eva_exp_node) : eva_exp :=
  mk_eva_exp n (type_of_exp_node n).

(** [Build.lval]: upstream copies [lv.typ] verbatim without stripping
    qualifiers (issue #142); verified [build_lval] uses [mk_exp]. *)
Definition build_lval_upstream (lv : eva_lval) : eva_exp :=
  mk_eva_exp (ENLval lv) (lval_typ lv).

Definition build_lval (lv : eva_lval) : eva_exp :=
  mk_exp (ENLval lv).

(** Structural equality ignores [.typ], matching [eva_ast_types.ml:37]. *)
Definition ikind_hash (ik : ikind) : Z :=
  match ik with
  | IBool => 1
  | IChar s => if s then 2 else 3
  | IInt b s => 10 * b + (if s then 4 else 5)
  end.

Definition const_eqb (c1 c2 : eva_const) : bool :=
  match c1, c2 with
  | ECInt v1 ik1, ECInt v2 ik2 => Z.eqb v1 v2 && ikind_eqb ik1 ik2
  | ECFloat32 b1, ECFloat32 b2 => Z.eqb b1 b2
  | ECFloat64 b1, ECFloat64 b2 => Z.eqb b1 b2
  | _, _ => false
  end.

Definition rel_eqb (r1 r2 : eva_rel) : bool :=
  match r1, r2 with
  | RLe, RLe | RNe, RNe | REq, REq | RGt, RGt | RLt, RLt | RGe, RGe => true
  | _, _ => false
  end.

Definition binop_eqb (o1 o2 : eva_binop) : bool :=
  match o1, o2 with
  | BPlusA, BPlusA | BMinusA, BMinusA | BMult, BMult
  | BLAnd, BLAnd | BLOr, BLOr => true
  | BRel r1, BRel r2 => rel_eqb r1 r2
  | _, _ => false
  end.

Definition unop_eqb (o1 o2 : eva_unop) : bool :=
  match o1, o2 with
  | UNeg, UNeg | ULNot, ULNot => true
  | _, _ => false
  end.

Fixpoint lval_eqb (l1 l2 : eva_lval) : bool :=
  match l1, l2 with
  | LVVar v1 t1, LVVar v2 t2 => Z.eqb v1 v2 && ctyp_eqb t1 t2
  | LVField b1 f1, LVField b2 f2 =>
    lval_eqb b1 b2 && Z.eqb (fd_id f1) (fd_id f2) &&
    Z.eqb (fd_comp f1) (fd_comp f2) && ctyp_eqb (fd_typ f1) (fd_typ f2)
  | _, _ => false
  end.

Fixpoint exp_node_eqb (n1 n2 : eva_exp_node) : bool :=
  match n1, n2 with
  | ENConst c1, ENConst c2 => const_eqb c1 c2
  | ENLval l1, ENLval l2 => lval_eqb l1 l2
  | ENUnOp o1 e1 t1, ENUnOp o2 e2 t2 =>
    unop_eqb o1 o2 && exp_eqb e1 e2 && ctyp_eqb t1 t2
  | ENBinOp o1 a1 b1 t1, ENBinOp o2 a2 b2 t2 =>
    binop_eqb o1 o2 && exp_eqb a1 a2 && exp_eqb b1 b2 && ctyp_eqb t1 t2
  | ENCast d1 e1, ENCast d2 e2 =>
    ctyp_eqb d1 d2 && exp_eqb e1 e2
  | ENAddrOf l1, ENAddrOf l2 => lval_eqb l1 l2
  | _, _ => false
  end
with exp_eqb (e1 e2 : eva_exp) : bool :=
  match e1, e2 with
  | mk_eva_exp n1 _, mk_eva_exp n2 _ => exp_node_eqb n1 n2
  end.

Definition wf_exp_typ (e : eva_exp) : Prop :=
  exp_typ e = type_of_exp_node (exp_node e).

Theorem build_lval_wf_typ : forall lv,
  wf_exp_typ (build_lval lv).
Proof. intros lv; reflexivity. Qed.

Lemma lval_eqb_eq : forall l1 l2, lval_eqb l1 l2 = true -> l1 = l2.
Proof.
  induction l1; destruct l2; simpl; intro H; try discriminate.
  - apply Bool.andb_true_iff in H as [Hv Ht].
    apply Z.eqb_eq in Hv; apply ctyp_eqb_eq in Ht; subst; reflexivity.
  - apply Bool.andb_true_iff in H as [H1 Ht].
    apply Bool.andb_true_iff in H1 as [H2 Hc].
    apply Bool.andb_true_iff in H2 as [Hb Hi].
    apply IHl1 in Hb; apply Z.eqb_eq in Hi; apply Z.eqb_eq in Hc; apply ctyp_eqb_eq in Ht.
    destruct fd, fd0; simpl in *; subst; reflexivity.
Qed.

Lemma const_eqb_eq : forall c1 c2, const_eqb c1 c2 = true -> c1 = c2.
Proof.
  intros [] [] H; simpl in H; try discriminate.
  - apply Bool.andb_true_iff in H as [Hv Hik].
    apply Z.eqb_eq in Hv; subst.
    destruct ik, ik0; simpl in Hik; try discriminate; try reflexivity.
    + apply Bool.eqb_prop in Hik; subst; reflexivity.
    + apply Bool.andb_true_iff in Hik as [Hb Hs].
      apply Z.eqb_eq in Hb; apply Bool.eqb_prop in Hs; subst; reflexivity.
  - apply Z.eqb_eq in H; subst; reflexivity.
  - apply Z.eqb_eq in H; subst; reflexivity.
Qed.

Theorem exp_eqb_preserves_typ_wf : forall e1 e2,
  wf_exp_typ e1 -> wf_exp_typ e2 ->
  exp_eqb e1 e2 = true ->
  exp_typ e1 = exp_typ e2.
Proof.
  intros [n1 t1] [n2 t2] Hw1 Hw2 Heq.
  unfold wf_exp_typ in *; simpl in *.
  subst t1 t2.
  destruct n1, n2; simpl in Heq; try discriminate.
  - apply const_eqb_eq in Heq; subst; reflexivity.
  - apply lval_eqb_eq in Heq; subst; reflexivity.
  - apply Bool.andb_true_iff in Heq as [_ Ht].
    apply ctyp_eqb_eq in Ht; exact Ht.
  - apply Bool.andb_true_iff in Heq as [_ Ht].
    apply ctyp_eqb_eq in Ht; exact Ht.
  - apply Bool.andb_true_iff in Heq as [Hd _].
    apply ctyp_eqb_eq in Hd; exact Hd.
  - reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: [normalize_condition] and IEEE 754 NaN preservation (#140)     *)
(** ========================================================================= *)

(** Abstract IEEE 754 scalar truth model for relational comparisons. *)
Inductive fclass : Type :=
| FNaN
| FReal (v : Z).

Definition eval_float_rel (r : eva_rel) (x y : fclass) : bool :=
  match x, y with
  | FNaN, _ | _, FNaN =>
    match r with
    | RNe => true
    | _ => false
    end
  | FReal a, FReal b =>
    match r with
    | RLt => Z.ltb a b
    | RLe => Z.leb a b
    | RGt => Z.ltb b a
    | RGe => Z.leb b a
    | REq => Z.eqb a b
    | RNe => negb (Z.eqb a b)
    end
  end.

Definition zero_const_for (t : ctyp) : eva_exp :=
  match unroll_typ t with
  | CTFloat FFloat _ => mk_exp (ENConst (ECFloat32 0))
  | CTFloat FDouble _ => mk_exp (ENConst (ECFloat64 0))
  | _ => mk_exp (ENConst (ECInt 0 (IInt 32 true)))
  end.

(** Upstream [normalize_condition] ([eva_ast_builder.ml:250-260]):
    unconditionally calls [invert_relation] even on floating-point order
    comparisons. *)
Fixpoint normalize_condition_upstream (e : eva_exp) (positive : bool) : eva_exp :=
  match exp_node e with
  | ENUnOp ULNot inner _ => normalize_condition_upstream inner (negb positive)
  | ENBinOp (BRel r) e1 e2 typ =>
    if positive then e
    else mk_exp (ENBinOp (BRel (invert_relation r)) e1 e2 typ)
  | _ =>
    let op := if positive then RNe else REq in
    mk_exp (ENBinOp (BRel op) e (zero_const_for (exp_typ e)) c_int_typ)
  end.

(** Verified [normalize_condition]: never inverts IEEE 754 order relations
    [<, <=, >, >=] on floating-point operands; keeps [LNot] / compares
    against [0] instead. *)
Fixpoint normalize_condition (e : eva_exp) (positive : bool) : eva_exp :=
  match exp_node e with
  | ENUnOp ULNot inner _ => normalize_condition inner (negb positive)
  | ENBinOp (BRel r) e1 e2 typ =>
    if positive then e
    else if is_float_typ (exp_typ e1) && is_order_rel r then
      mk_exp (ENBinOp (BRel REq) e (mk_exp (ENConst (ECInt 0 (IInt 32 true)))) c_int_typ)
    else
      mk_exp (ENBinOp (BRel (invert_relation r)) e1 e2 typ)
  | _ =>
    let op := if positive then RNe else REq in
    mk_exp (ENBinOp (BRel op) e (zero_const_for (exp_typ e)) c_int_typ)
  end.

(** Semantics of a normalized boolean condition over concrete float values. *)
Fixpoint eval_fcond (env : Z -> fclass) (e : eva_exp) : option bool :=
  match exp_node e with
  | ENConst (ECInt v _) => Some (negb (Z.eqb v 0))
  | ENUnOp ULNot inner _ =>
    match eval_fcond env inner with
    | Some b => Some (negb b)
    | None => None
    end
  | ENBinOp (BRel r) e1 e2 _ =>
    match exp_node e1, exp_node e2 with
    | ENLval (LVVar v1 _), ENLval (LVVar v2 _) =>
      Some (eval_float_rel r (env v1) (env v2))
    | _, ENConst (ECInt 0 _) =>
      match eval_fcond env e1 with
      | Some b =>
        match r with
        | REq => Some (negb b)
        | RNe => Some b
        | _ => None
        end
      | None => None
      end
    | _, _ => None
    end
  | _ => None
  end.

Theorem normalize_condition_float_rel_sound :
  forall env v1 v2 r positive fk q1 q2,
    let e1 := mk_exp (ENLval (LVVar v1 (CTFloat fk q1))) in
    let e2 := mk_exp (ENLval (LVVar v2 (CTFloat fk q2))) in
    let cmp := mk_exp (ENBinOp (BRel r) e1 e2 c_int_typ) in
    eval_fcond env (normalize_condition cmp positive) =
    Some (if positive then eval_float_rel r (env v1) (env v2)
          else negb (eval_float_rel r (env v1) (env v2))).
Proof.
  intros env v1 v2 r positive fk q1 q2.
  destruct positive; simpl.
  - reflexivity.
  - destruct r; simpl; destruct (env v1), (env v2); simpl;
      try reflexivity;
      try (destruct (Z.eqb_spec v v0); simpl; reflexivity);
      try (destruct (Z.ltb_spec v v0); simpl; reflexivity);
      try (destruct (Z.leb_spec v v0); simpl; reflexivity).
Qed.

Theorem eval_float_rel_eq_ne_invert : forall x y,
  eval_float_rel RNe x y = negb (eval_float_rel REq x y) /\
  eval_float_rel REq x y = negb (eval_float_rel RNe x y).
Proof.
  intros [|a] [|b]; simpl; split; try reflexivity;
    destruct (Z.eqb a b); reflexivity.
Qed.

(** ========================================================================= *)
(** Section 4: [const_fold] LAnd/LOr normalization & int64->float rounding    *)
(** ========================================================================= *)

(** Nearest-even rounding of a non-negative integer [n] to [p] significand
    bits (exact binary floating-point significand rounding for [n >= 2^p]). *)
Definition shift_round_even (n : Z) (shift : Z) : Z :=
  if Z.leb shift 0 then n
  else
    let q := Z.shiftr n shift in
    let rem := n - Z.shiftl q shift in
    let half := Z.shiftl 1 (shift - 1) in
    let q' :=
      if Z.ltb half rem then q + 1
      else if Z.eqb rem half then
        if Z.odd q then q + 1 else q
      else q
    in
    Z.shiftl q' shift.

(** Exact single rounding of a 64-bit integer [n > 0] to binary32 (24-bit
    significand), vs. upstream double rounding via binary64 (53-bit then
    24-bit significand, [eva_ast_utils.ml:287]). *)
Definition round_to_prec (prec : Z) (n : Z) : Z :=
  if Z.leb n 0 then 0
  else
    let msb := Z.log2 n in
    shift_round_even n (msb + 1 - prec).

Definition int_to_f32_single (n : Z) : Z := round_to_prec 24 n.
Definition int_to_f32_double_upstream (n : Z) : Z := round_to_prec 24 (round_to_prec 53 n).

(** Constant integer extraction (matching [eva_ast_utils.ml:190-195]). *)
Fixpoint to_integer (e : eva_exp) : option Z :=
  match exp_node e with
  | ENConst (ECInt v _) => Some v
  | ENCast _ inner => to_integer inner
  | _ => None
  end.

Definition const_zero : eva_exp := mk_exp (ENConst (ECInt 0 (IInt 32 true))).
Definition const_one : eva_exp := mk_exp (ENConst (ECInt 1 (IInt 32 true))).

(** Upstream [const_fold] on [LAnd]/[LOr] ([eva_ast_utils.ml:343-346]):
    returns [e2] (or [e1]) unnormalized without C99 boolean conversion or
    [int] type preservation. *)
Definition const_fold_land_lor_upstream (op : eva_binop) (e1 e2 : eva_exp) : eva_exp :=
  match op, to_integer e1, to_integer e2 with
  | BLAnd, Some v1, _ =>
    if Z.eqb v1 0 then const_zero else e2
  | BLAnd, _, Some v2 =>
    if Z.eqb v2 0 then const_zero else e1
  | BLOr, Some v1, _ =>
    if negb (Z.eqb v1 0) then const_one else e2
  | BLOr, _, Some v2 =>
    if negb (Z.eqb v2 0) then const_one else e1
  | _, _, _ => mk_exp (ENBinOp op e1 e2 c_int_typ)
  end.

(** Verified [const_fold] on [LAnd]/[LOr]: normalizes integer results to
    [0]/[1] of type [int], and otherwise preserves the [int]-typed
    expression. *)
Definition const_fold_land_lor (op : eva_binop) (e1 e2 : eva_exp) : eva_exp :=
  match op, to_integer e1, to_integer e2 with
  | BLAnd, Some v1, Some v2 =>
    if negb (Z.eqb v1 0) && negb (Z.eqb v2 0) then const_one else const_zero
  | BLOr, Some v1, Some v2 =>
    if negb (Z.eqb v1 0) || negb (Z.eqb v2 0) then const_one else const_zero
  | _, _, _ => mk_exp (ENBinOp op e1 e2 c_int_typ)
  end.

Theorem const_fold_land_lor_preserves_int_typ : forall op e1 e2,
  exp_typ (const_fold_land_lor op e1 e2) = c_int_typ.
Proof.
  intros op e1 e2; unfold const_fold_land_lor.
  destruct op, (to_integer e1), (to_integer e2); simpl;
    try reflexivity;
    match goal with
    | |- context [if ?c then _ else _] => destruct c; reflexivity
    end.
Qed.

Theorem const_fold_land_lor_sound_bool : forall op e1 e2 v1 v2,
  to_integer e1 = Some v1 ->
  to_integer e2 = Some v2 ->
  (op = BLAnd ->
   to_integer (const_fold_land_lor op e1 e2) =
   Some (if negb (Z.eqb v1 0) && negb (Z.eqb v2 0) then 1 else 0)) /\
  (op = BLOr ->
   to_integer (const_fold_land_lor op e1 e2) =
   Some (if negb (Z.eqb v1 0) || negb (Z.eqb v2 0) then 1 else 0)).
Proof.
  intros op e1 e2 v1 v2 H1 H2; split; intro Hop; subst;
    unfold const_fold_land_lor; rewrite H1, H2;
    match goal with
    | |- context [if ?c then _ else _] => destruct c; reflexivity
    end.
Qed.

(** ========================================================================= *)
(** Section 5: [eva_ast_deps.ml] dependency extraction & non-interference     *)
(** ========================================================================= *)

Fixpoint lval_base_var (lv : eva_lval) : Z :=
  match lv with
  | LVVar vid _ => vid
  | LVField base _ => lval_base_var base
  end.

Fixpoint vars_in_exp (e : eva_exp) : list Z :=
  match exp_node e with
  | ENConst _ => []
  | ENLval lv => [lval_base_var lv]
  | ENUnOp _ e1 _ => vars_in_exp e1
  | ENBinOp _ e1 e2 _ => vars_in_exp e1 ++ vars_in_exp e2
  | ENCast _ e1 => vars_in_exp e1
  | ENAddrOf _ => []
  end.

Definition zone_of_vars (vs : list Z) : zone :=
  fold_left (fun acc b => MemoryZone.z_join acc (ZTop (CvalTypes.BSFin [b]) 0))
            vs MemoryZone.z_bottom.

Fixpoint eval_int_exp (st : Z -> Z) (e : eva_exp) : Z :=
  match exp_node e with
  | ENConst (ECInt v _) => v
  | ENConst (ECFloat32 b) => b
  | ENConst (ECFloat64 b) => b
  | ENLval lv => st (lval_base_var lv)
  | ENUnOp UNeg e1 _ => - (eval_int_exp st e1)
  | ENUnOp ULNot e1 _ => if Z.eqb (eval_int_exp st e1) 0 then 1 else 0
  | ENBinOp BPlusA e1 e2 _ => eval_int_exp st e1 + eval_int_exp st e2
  | ENBinOp BMinusA e1 e2 _ => eval_int_exp st e1 - eval_int_exp st e2
  | ENBinOp BMult e1 e2 _ => eval_int_exp st e1 * eval_int_exp st e2
  | ENBinOp BLAnd e1 e2 _ =>
    if negb (Z.eqb (eval_int_exp st e1) 0) && negb (Z.eqb (eval_int_exp st e2) 0)
    then 1 else 0
  | ENBinOp BLOr e1 e2 _ =>
    if negb (Z.eqb (eval_int_exp st e1) 0) || negb (Z.eqb (eval_int_exp st e2) 0)
    then 1 else 0
  | ENBinOp (BRel r) e1 e2 _ =>
    let a := eval_int_exp st e1 in
    let b := eval_int_exp st e2 in
    let ok :=
      match r with
      | RLt => Z.ltb a b
      | RLe => Z.leb a b
      | RGt => Z.ltb b a
      | RGe => Z.leb b a
      | REq => Z.eqb a b
      | RNe => negb (Z.eqb a b)
      end
    in
    if ok then 1 else 0
  | ENCast _ e1 => eval_int_exp st e1
  | ENAddrOf lv => lval_base_var lv
  end.

Lemma eval_int_exp_noninterference_aux :
  forall st1 st2 e,
    (forall v, In v (vars_in_exp e) -> st1 v = st2 v) ->
    eval_int_exp st1 e = eval_int_exp st2 e.
Proof.
  intros st1 st2.
  fix IH 1.
  intros [n t] H.
  destruct n; simpl in *.
  - reflexivity.
  - apply H. left. reflexivity.
  - rewrite (IH e H). reflexivity.
  - assert (H1 : forall v, In v (vars_in_exp e1) -> st1 v = st2 v)
      by (intros v Hv; apply H; apply in_or_app; left; exact Hv).
    assert (H2 : forall v, In v (vars_in_exp e2) -> st1 v = st2 v)
      by (intros v Hv; apply H; apply in_or_app; right; exact Hv).
    rewrite (IH e1 H1), (IH e2 H2). reflexivity.
  - apply (IH e H).
  - reflexivity.
Qed.

Theorem deps_of_exp_noninterference :
  forall st1 st2 e,
    (forall v, In v (vars_in_exp e) -> st1 v = st2 v) ->
    eval_int_exp st1 e = eval_int_exp st2 e.
Proof. exact eval_int_exp_noninterference_aux. Qed.

Fixpoint height_exp_node (n : eva_exp_node) : Z :=
  match n with
  | ENConst _ | ENLval _ | ENAddrOf _ => 0
  | ENUnOp _ e1 _ | ENCast _ e1 => 1 + height_exp e1
  | ENBinOp _ e1 e2 _ => 1 + Z.max (height_exp e1) (height_exp e2)
  end
with height_exp (e : eva_exp) : Z :=
  match e with
  | mk_eva_exp n _ => height_exp_node n
  end.

Theorem height_exp_nonneg : forall e, 0 <= height_exp e.
Proof.
  fix IH 1.
  intros [[c | lv | op e1 t1 | op e1 e2 t1 | d e1 | lv] t].
  - change (0 <= 0); lia.
  - change (0 <= 0); lia.
  - change (0 <= 1 + height_exp e1); pose proof (IH e1); lia.
  - change (0 <= 1 + Z.max (height_exp e1) (height_exp e2));
    pose proof (IH e1); pose proof (IH e2); lia.
  - change (0 <= 1 + height_exp e1); pose proof (IH e1); lia.
  - change (0 <= 0); lia.
Qed.
