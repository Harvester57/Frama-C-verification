(** * HcexprsSpec: verified model of Frama-C 34.0~beta [Hcexprs]
    (plugins/eva/src/domains/hcexprs.ml) on a fragment of [Eva_ast].

    [Hcexprs] hash-conses expressions and lvalues ([HCE]) shared by the
    [Equality], [Symbolic_locs] and [Octagons] domains, gathers their
    syntactic lvalues, and replaces an lvalue by another term.  The key of
    the hash-consing table is [Eva_ast.Exp.equal], derived ([@@deriving eq])
    from [Eva_ast_types]: a floating-point constant
    [CReal of float * fkind * string option] is compared with OCaml's
    float [=], under which [0.0 = -0.0].  Constants built by
    [Eva_ast.const_fold] carry no source text ([None]), so [a * -0.] and
    [a * -(-0.)] are the same [HCE] and the second is replaced by the first.

    Floating-point constants are modelled by their binary64 bit pattern;
    the concrete semantics of [*] on doubles is CompCert's [Floats.Float.mul]. *)

From Stdlib Require Import ZArith Bool Lia List.
From compcert Require Import Integers Floats.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Expressions                                                    *)
(** ========================================================================= *)

Inductive constant : Type :=
| CInt (n : Z) (ik : Z)
| CReal (bits : Z) (fk : Z) (repr : option Z)
| COther (tag : Z).

Inductive unop : Type := UNeg | UBNot | ULNot.
Inductive binop : Type := BPlus | BMinus | BMult | BOtherOp (tag : Z).

Inductive exp : Type :=
| EConst (c : constant)
| ELval (lv : lval)
| EUnOp (op : unop) (e : exp)
| EBinOp (op : binop) (e1 e2 : exp)
| ECast (ty : Z) (e : exp)
| EAddrOf (lv : lval)
| EStartOf (lv : lval)
with lval : Type :=
| LVar (v : Z)
| LMem (e : exp)
| LIndex (lv : lval) (e : exp).

(** ========================================================================= *)
(** Section 2: Structural equality (upstream and fixed)                       *)
(** ========================================================================= *)

Definition pow52 : Z := 2 ^ 52.
Definition sign_bit64 : Z := 2 ^ 63.

Definition is_nan_bits (bits : Z) : bool :=
  (Z.land (Z.shiftr bits 52) 2047 =? 2047) && negb (Z.land bits (pow52 - 1) =? 0).

Definition is_zero_bits (bits : Z) : bool := (bits =? 0) || (bits =? sign_bit64).

(** OCaml's float [=] on binary64 bit patterns: the two zeros are equal,
    NaN is equal to nothing, any other value only to itself. *)
Definition float_eq_upstream (a b : Z) : bool :=
  (is_zero_bits a && is_zero_bits b) || ((a =? b) && negb (is_nan_bits a)).

(** Fixed: object-representation equality. *)
Definition float_eq_fixed (a b : Z) : bool := a =? b.

Definition opt_eqb (a b : option Z) : bool :=
  match a, b with
  | None, None => true
  | Some x, Some y => x =? y
  | _, _ => false
  end.

Definition const_eqb (feq : Z -> Z -> bool) (c1 c2 : constant) : bool :=
  match c1, c2 with
  | CInt n1 k1, CInt n2 k2 => (n1 =? n2) && (k1 =? k2)
  | CReal f1 k1 r1, CReal f2 k2 r2 => feq f1 f2 && (k1 =? k2) && opt_eqb r1 r2
  | COther t1, COther t2 => t1 =? t2
  | _, _ => false
  end.

Definition unop_eqb (a b : unop) : bool :=
  match a, b with UNeg, UNeg | UBNot, UBNot | ULNot, ULNot => true | _, _ => false end.

Definition binop_eqb (a b : binop) : bool :=
  match a, b with
  | BPlus, BPlus | BMinus, BMinus | BMult, BMult => true
  | BOtherOp x, BOtherOp y => x =? y
  | _, _ => false
  end.

Fixpoint exp_eqb (feq : Z -> Z -> bool) (e1 e2 : exp) {struct e1} : bool :=
  match e1, e2 with
  | EConst c1, EConst c2 => const_eqb feq c1 c2
  | ELval l1, ELval l2 => lval_eqb feq l1 l2
  | EUnOp o1 a1, EUnOp o2 a2 => unop_eqb o1 o2 && exp_eqb feq a1 a2
  | EBinOp o1 a1 b1, EBinOp o2 a2 b2 => binop_eqb o1 o2 && exp_eqb feq a1 a2 && exp_eqb feq b1 b2
  | ECast t1 a1, ECast t2 a2 => (t1 =? t2) && exp_eqb feq a1 a2
  | EAddrOf l1, EAddrOf l2 => lval_eqb feq l1 l2
  | EStartOf l1, EStartOf l2 => lval_eqb feq l1 l2
  | _, _ => false
  end
with lval_eqb (feq : Z -> Z -> bool) (l1 l2 : lval) {struct l1} : bool :=
  match l1, l2 with
  | LVar v1, LVar v2 => v1 =? v2
  | LMem a1, LMem a2 => exp_eqb feq a1 a2
  | LIndex x1 a1, LIndex x2 a2 => lval_eqb feq x1 x2 && exp_eqb feq a1 a2
  | _, _ => false
  end.

Definition exp_eqb_upstream : exp -> exp -> bool := exp_eqb float_eq_upstream.
Definition exp_eqb_fixed : exp -> exp -> bool := exp_eqb float_eq_fixed.
Definition lval_eqb_upstream : lval -> lval -> bool := lval_eqb float_eq_upstream.
Definition lval_eqb_fixed : lval -> lval -> bool := lval_eqb float_eq_fixed.

Lemma const_eqb_fixed_eq : forall c1 c2, const_eqb float_eq_fixed c1 c2 = true -> c1 = c2.
Proof.
  intros [n1 k1 | f1 k1 r1 | t1] [n2 k2 | f2 k2 r2 | t2] H; simpl in H; try discriminate.
  - apply andb_prop in H as [A B]. apply Z.eqb_eq in A. apply Z.eqb_eq in B. subst. reflexivity.
  - apply andb_prop in H as [H C]. apply andb_prop in H as [A B].
    unfold float_eq_fixed in A. apply Z.eqb_eq in A. apply Z.eqb_eq in B. subst.
    destruct r1, r2; simpl in C; try discriminate; [apply Z.eqb_eq in C; subst |]; reflexivity.
  - apply Z.eqb_eq in H. subst. reflexivity.
Qed.

Lemma unop_eqb_eq : forall a b, unop_eqb a b = true -> a = b.
Proof. intros [] [] H; simpl in H; try discriminate; reflexivity. Qed.

Lemma binop_eqb_eq : forall a b, binop_eqb a b = true -> a = b.
Proof.
  intros [| | | x] [| | | y] H; simpl in H; try discriminate; try reflexivity.
  apply Z.eqb_eq in H. subst. reflexivity.
Qed.

Fixpoint exp_eqb_fixed_eq_aux (e1 : exp) : forall e2, exp_eqb float_eq_fixed e1 e2 = true -> e1 = e2
with lval_eqb_fixed_eq_aux (l1 : lval) : forall l2, lval_eqb float_eq_fixed l1 l2 = true -> l1 = l2.
Proof.
  - destruct e1 as [c1 | l1 | o1 a1 | o1 a1 b1 | t1 a1 | l1 | l1]; intros [c2 | l2 | o2 a2 | o2 a2 b2 | t2 a2 | l2 | l2] H;
      simpl in H; try discriminate.
    + rewrite (const_eqb_fixed_eq c1 c2 H). reflexivity.
    + rewrite (lval_eqb_fixed_eq_aux l1 l2 H). reflexivity.
    + apply andb_prop in H as [A B]. rewrite (unop_eqb_eq o1 o2 A), (exp_eqb_fixed_eq_aux a1 a2 B). reflexivity.
    + apply andb_prop in H as [H C]. apply andb_prop in H as [A B].
      rewrite (binop_eqb_eq o1 o2 A), (exp_eqb_fixed_eq_aux a1 a2 B), (exp_eqb_fixed_eq_aux b1 b2 C). reflexivity.
    + apply andb_prop in H as [A B]. apply Z.eqb_eq in A. subst. rewrite (exp_eqb_fixed_eq_aux a1 a2 B). reflexivity.
    + rewrite (lval_eqb_fixed_eq_aux l1 l2 H). reflexivity.
    + rewrite (lval_eqb_fixed_eq_aux l1 l2 H). reflexivity.
  - destruct l1 as [v1 | a1 | x1 a1]; intros [v2 | a2 | x2 a2] H; simpl in H; try discriminate.
    + apply Z.eqb_eq in H. subst. reflexivity.
    + rewrite (exp_eqb_fixed_eq_aux a1 a2 H). reflexivity.
    + apply andb_prop in H as [A B]. rewrite (lval_eqb_fixed_eq_aux x1 x2 A), (exp_eqb_fixed_eq_aux a1 a2 B). reflexivity.
Qed.

Theorem exp_eqb_fixed_eq : forall e1 e2, exp_eqb_fixed e1 e2 = true -> e1 = e2.
Proof. exact exp_eqb_fixed_eq_aux. Qed.

Lemma const_eqb_fixed_refl : forall c, const_eqb float_eq_fixed c c = true.
Proof.
  intros [n k | f k r | t]; simpl; unfold float_eq_fixed; rewrite ?Z.eqb_refl; simpl; try reflexivity.
  destruct r; simpl; rewrite ?Z.eqb_refl; reflexivity.
Qed.

Fixpoint exp_eqb_fixed_refl_aux (e : exp) : exp_eqb float_eq_fixed e e = true
with lval_eqb_fixed_refl_aux (l : lval) : lval_eqb float_eq_fixed l l = true.
Proof.
  - destruct e as [c | l | o a | o a b | t a | l | l]; simpl.
    + apply const_eqb_fixed_refl.
    + apply lval_eqb_fixed_refl_aux.
    + rewrite exp_eqb_fixed_refl_aux. destruct o; reflexivity.
    + rewrite !exp_eqb_fixed_refl_aux. destruct o; simpl; rewrite ?Z.eqb_refl; reflexivity.
    + rewrite Z.eqb_refl, exp_eqb_fixed_refl_aux. reflexivity.
    + apply lval_eqb_fixed_refl_aux.
    + apply lval_eqb_fixed_refl_aux.
  - destruct l as [v | a | x a]; simpl.
    + apply Z.eqb_refl.
    + apply exp_eqb_fixed_refl_aux.
    + rewrite lval_eqb_fixed_refl_aux, exp_eqb_fixed_refl_aux. reflexivity.
Qed.

Theorem exp_eqb_fixed_refl : forall e, exp_eqb_fixed e e = true.
Proof. exact exp_eqb_fixed_refl_aux. Qed.

(** The upstream equality identifies the two zeros. *)
Theorem float_eq_upstream_zeros : float_eq_upstream 0 sign_bit64 = true.
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** Section 3: Hash-consing ([HCE.hashcons])                                  *)
(** ========================================================================= *)

(** The table returns the first registered expression equal to the query. *)
Definition hashcons (eqb : exp -> exp -> bool) (tbl : list exp) (e : exp) : list exp * exp :=
  match find (fun r => eqb r e) tbl with
  | Some r => (tbl, r)
  | None => (tbl ++ [e], e)
  end.

Definition hashcons_upstream := hashcons exp_eqb_upstream.
Definition hashcons_fixed := hashcons exp_eqb_fixed.

Theorem hashcons_fixed_same : forall tbl e, snd (hashcons_fixed tbl e) = e.
Proof.
  intros tbl e. unfold hashcons_fixed, hashcons.
  destruct (find (fun r => exp_eqb_fixed r e) tbl) as [r|] eqn:F; simpl; [| reflexivity].
  apply find_some in F as [_ E]. exact (exp_eqb_fixed_eq r e E).
Qed.

Theorem hashcons_fixed_idempotent : forall tbl e,
  snd (hashcons_fixed (fst (hashcons_fixed tbl e)) e) = e.
Proof. intros. apply hashcons_fixed_same. Qed.

(** ========================================================================= *)
(** Section 4: Concrete semantics                                             *)
(** ========================================================================= *)

Inductive value : Type :=
| VInt (n : Z)
| VFloat (bits : Z)
| VPtr (b : Z) (ofs : Z)
| VUndef.

(** Memory: the value stored at offset [ofs] of base [b]; a variable [v] is
    the base [v]. *)
Definition memory : Type := Z -> Z -> value.

Definition float_of_bits (bits : Z) : float := Float.of_bits (Int64.repr bits).
Definition bits_of_float (f : float) : Z := Int64.unsigned (Float.to_bits f).

Definition eval_binop (op : binop) (v1 v2 : value) : value :=
  match op, v1, v2 with
  | BPlus, VInt a, VInt b => VInt (a + b)
  | BMinus, VInt a, VInt b => VInt (a - b)
  | BMult, VInt a, VInt b => VInt (a * b)
  | BMult, VFloat a, VFloat b => VFloat (bits_of_float (Float.mul (float_of_bits a) (float_of_bits b)))
  | BPlus, VPtr b o, VInt n => VPtr b (o + n)
  | _, _, _ => VUndef
  end.

Definition eval_unop (op : unop) (v : value) : value :=
  match op, v with
  | UNeg, VInt a => VInt (- a)
  | UNeg, VFloat a => VFloat (bits_of_float (Float.neg (float_of_bits a)))
  | UBNot, VInt a => VInt (Z.lnot a)
  | ULNot, VInt a => VInt (if a =? 0 then 1 else 0)
  | _, _ => VUndef
  end.

Definition eval_const (c : constant) : value :=
  match c with
  | CInt n _ => VInt n
  | CReal bits _ _ => VFloat bits
  | COther _ => VUndef
  end.

Fixpoint eval (m : memory) (e : exp) {struct e} : value :=
  match e with
  | EConst c => eval_const c
  | ELval lv => match eval_addr m lv with Some (b, o) => m b o | None => VUndef end
  | EUnOp op a => eval_unop op (eval m a)
  | EBinOp op a b => eval_binop op (eval m a) (eval m b)
  | ECast _ a => eval m a
  | EAddrOf lv | EStartOf lv => match eval_addr m lv with Some (b, o) => VPtr b o | None => VUndef end
  end
with eval_addr (m : memory) (lv : lval) {struct lv} : option (Z * Z) :=
  match lv with
  | LVar v => Some (v, 0)
  | LMem a => match eval m a with VPtr b o => Some (b, o) | _ => None end
  | LIndex x a =>
      match eval_addr m x, eval m a with
      | Some (b, o), VInt n => Some (b, o + n)
      | _, _ => None
      end
  end.

(** [Hashcons] soundness specification: the representative returned for
    [e] evaluates as [e] in every memory. *)
Definition hashcons_spec (hc : list exp -> exp -> list exp * exp) : Prop :=
  forall tbl e m, eval m (snd (hc tbl e)) = eval m e.

Theorem hashcons_fixed_satisfies_spec : hashcons_spec hashcons_fixed.
Proof. intros tbl e m. rewrite hashcons_fixed_same. reflexivity. Qed.

(** ========================================================================= *)
(** Section 5: Dependencies and frame                                         *)
(** ========================================================================= *)

(** Cells read by the evaluation of an expression (the memory zone of its
    dependencies, [Eva_ast.PreciseDepsOf.zone_of_exp]). *)
Fixpoint deps (m : memory) (e : exp) {struct e} : list (Z * Z) :=
  match e with
  | EConst _ => []
  | ELval lv => match eval_addr m lv with Some a => a :: addr_deps m lv | None => addr_deps m lv end
  | EUnOp _ a | ECast _ a => deps m a
  | EBinOp _ a b => deps m a ++ deps m b
  | EAddrOf lv | EStartOf lv => addr_deps m lv
  end
with addr_deps (m : memory) (lv : lval) {struct lv} : list (Z * Z) :=
  match lv with
  | LVar _ => []
  | LMem a => deps m a
  | LIndex x a => addr_deps m x ++ deps m a
  end.

Definition agree (m1 m2 : memory) (cells : list (Z * Z)) : Prop :=
  forall b o, In (b, o) cells -> m1 b o = m2 b o.

Lemma agree_app_l : forall m1 m2 c1 c2, agree m1 m2 (c1 ++ c2) -> agree m1 m2 c1.
Proof. intros m1 m2 c1 c2 H b o I. apply H. apply in_or_app. left. exact I. Qed.

Lemma agree_app_r : forall m1 m2 c1 c2, agree m1 m2 (c1 ++ c2) -> agree m1 m2 c2.
Proof. intros m1 m2 c1 c2 H b o I. apply H. apply in_or_app. right. exact I. Qed.

(** Frame: two memories that agree on the dependencies of [e] give [e]
    the same value (and the same dependencies). *)
Fixpoint eval_frame (e : exp) : forall m1 m2, agree m1 m2 (deps m1 e) ->
  eval m1 e = eval m2 e /\ deps m1 e = deps m2 e
with eval_addr_frame (lv : lval) : forall m1 m2, agree m1 m2 (addr_deps m1 lv) ->
  eval_addr m1 lv = eval_addr m2 lv /\ addr_deps m1 lv = addr_deps m2 lv.
Proof.
  - destruct e as [c | lv | op a | op a b | t a | lv | lv]; intros m1 m2 H; simpl in *.
    + split; reflexivity.
    + destruct (eval_addr m1 lv) as [[b o]|] eqn:E1.
      * assert (A : agree m1 m2 (addr_deps m1 lv)) by (intros b' o' I; apply H; right; exact I).
        destruct (eval_addr_frame lv m1 m2 A) as [E D]. rewrite <- E, E1, <- D.
        split; [apply H; left; reflexivity | reflexivity].
      * destruct (eval_addr_frame lv m1 m2 H) as [E D]. rewrite <- E, E1, <- D. split; reflexivity.
    + destruct (eval_frame a m1 m2 H) as [E D]. rewrite E, D. split; reflexivity.
    + destruct (eval_frame a m1 m2 (agree_app_l _ _ _ _ H)) as [E1 D1].
      destruct (eval_frame b m1 m2 (agree_app_r _ _ _ _ H)) as [E2 D2].
      rewrite E1, E2, D1, D2. split; reflexivity.
    + destruct (eval_frame a m1 m2 H) as [E D]. rewrite E, D. split; reflexivity.
    + destruct (eval_addr_frame lv m1 m2 H) as [E D]. rewrite E, D. split; reflexivity.
    + destruct (eval_addr_frame lv m1 m2 H) as [E D]. rewrite E, D. split; reflexivity.
  - destruct lv as [v | a | x a]; intros m1 m2 H; simpl in *.
    + split; reflexivity.
    + destruct (eval_frame a m1 m2 H) as [E D]. rewrite E, D. split; reflexivity.
    + destruct (eval_addr_frame x m1 m2 (agree_app_l _ _ _ _ H)) as [E1 D1].
      destruct (eval_frame a m1 m2 (agree_app_r _ _ _ _ H)) as [E2 D2].
      rewrite E1, E2, D1, D2. split; reflexivity.
Qed.

Theorem hcexprs_deps_frame : forall e m1 m2, agree m1 m2 (deps m1 e) -> eval m1 e = eval m2 e.
Proof. intros e m1 m2 H. exact (proj1 (eval_frame e m1 m2 H)). Qed.

(** ========================================================================= *)
(** Section 6: Syntactic lvalues and replacement                             *)
(** ========================================================================= *)

(** [syntactic_lvalues]: lvalues read directly, and lvalues whose address
    is taken; the traversal does not enter lvalues. *)
Fixpoint syntactic_lvalues (e : exp) : list lval * list lval :=
  match e with
  | ELval lv => ([lv], [])
  | EAddrOf lv | EStartOf lv => ([], [lv])
  | EUnOp _ a | ECast _ a => syntactic_lvalues a
  | EBinOp _ a b =>
      let (r1, a1) := syntactic_lvalues a in
      let (r2, a2) := syntactic_lvalues b in
      (r2 ++ r1, a2 ++ a1)
  | EConst _ => ([], [])
  end.

(** Top-level lvalue occurrences of [e] (outside address computations). *)
Fixpoint top_lvals (e : exp) : list lval :=
  match e with
  | ELval lv | EAddrOf lv | EStartOf lv => [lv]
  | EUnOp _ a | ECast _ a => top_lvals a
  | EBinOp _ a b => top_lvals a ++ top_lvals b
  | EConst _ => []
  end.

Theorem syntactic_lvalues_complete : forall e lv, In lv (top_lvals e) ->
  In lv (fst (syntactic_lvalues e)) \/ In lv (snd (syntactic_lvalues e)).
Proof.
  induction e as [c | l | op a IH | op a IHa b IHb | t a IH | l | l]; intros lv I; simpl in *;
    try contradiction; try (left; exact I); try (right; exact I); try (apply IH; exact I).
  destruct (syntactic_lvalues a) as [r1 a1] eqn:Ea. destruct (syntactic_lvalues b) as [r2 a2] eqn:Eb.
  simpl. apply in_app_or in I as [I|I].
  - destruct (IHa lv I) as [J|J]; [left | right]; apply in_or_app; right; exact J.
  - destruct (IHb lv I) as [J|J]; [left | right]; apply in_or_app; left; exact J.
Qed.

Inductive kill_type : Type := Modified | Deleted.

(** [E.replace], parameterized by the lvalue equality ([Lval.equal]):
    [None] is the exception [NonExchangeable]. *)
Fixpoint replace (leq : lval -> lval -> bool) (kind : kill_type) (late : lval) (heir : exp) (e : exp)
  : option exp :=
  match e with
  | ELval lv => Some (if leq lv late then heir else e)
  | EAddrOf lv | EStartOf lv =>
      match kind with
      | Modified => Some e
      | Deleted => if leq lv late then None else Some e
      end
  | EUnOp op a => match replace leq kind late heir a with Some a' => Some (EUnOp op a') | None => None end
  | EBinOp op a b =>
      match replace leq kind late heir a, replace leq kind late heir b with
      | Some a', Some b' => Some (EBinOp op a' b')
      | _, _ => None
      end
  | ECast t a => match replace leq kind late heir a with Some a' => Some (ECast t a') | None => None end
  | EConst _ => Some e
  end.

Definition replace_upstream := replace lval_eqb_upstream.
Definition replace_fixed := replace lval_eqb_fixed.

Fixpoint height (e : exp) : nat :=
  match e with
  | EConst _ | ELval _ | EAddrOf _ | EStartOf _ => 1
  | EUnOp _ a | ECast _ a => S (height a)
  | EBinOp _ a b => S (Nat.max (height a) (height b))
  end.

Definition height_limit : nat := 8.

(** [HCE.replace]: an lvalue is replaced as a whole; an expression is
    rewritten and rejected above the height limit. *)
Definition hce_replace (leq : lval -> lval -> bool) (kind : kill_type) (late : lval) (heir : exp) (e : exp)
  : option exp :=
  match e with
  | ELval lv => Some (if leq lv late then heir else e)
  | _ =>
      match replace leq kind late heir e with
      | Some e' => if Nat.ltb height_limit (height e') then None else Some e'
      | None => None
      end
  end.

Theorem lval_eqb_fixed_eq : forall l1 l2, lval_eqb_fixed l1 l2 = true -> l1 = l2.
Proof. exact lval_eqb_fixed_eq_aux. Qed.

(** Replacement contract: [heir] has, after the modification, the value
    that [late] had before; the modification does not move [late]; and the
    other top-level lvalues of [e] keep their value and address (the caller
    removes the terms whose address computations depend on [late]).  Then
    the rewritten term has, after, the value [e] had before. *)
Theorem replace_fixed_sound : forall kind late heir e e' m0 m1,
  replace_fixed kind late heir e = Some e' ->
  eval m1 heir = eval m0 (ELval late) ->
  eval_addr m1 late = eval_addr m0 late ->
  (forall lv, In lv (top_lvals e) -> lval_eqb_fixed lv late = false ->
     eval m1 (ELval lv) = eval m0 (ELval lv) /\ eval_addr m1 lv = eval_addr m0 lv) ->
  eval m1 e' = eval m0 e.
Proof.
  intros kind late heir e. unfold replace_fixed.
  induction e as [c | lv | op a IH | op a IHa b IHb | t a IH | lv | lv];
    intros e' m0 m1 R Hh Ha Ho; simpl in R.
  - inversion R; subst. reflexivity.
  - inversion R; subst. destruct (lval_eqb_fixed lv late) eqn:E.
    + apply lval_eqb_fixed_eq in E. subst. exact Hh.
    + exact (proj1 (Ho lv (or_introl eq_refl) E)).
  - destruct (replace lval_eqb_fixed kind late heir a) as [a'|] eqn:Ea; [| discriminate].
    inversion R; subst. simpl. rewrite (IH a' m0 m1 eq_refl Hh Ha Ho). reflexivity.
  - destruct (replace lval_eqb_fixed kind late heir a) as [a'|] eqn:Ea; [| discriminate].
    destruct (replace lval_eqb_fixed kind late heir b) as [b'|] eqn:Eb; [| discriminate].
    inversion R; subst. simpl.
    rewrite (IHa a' m0 m1 eq_refl Hh Ha (fun lv I => Ho lv (in_or_app _ _ _ (or_introl I)))).
    rewrite (IHb b' m0 m1 eq_refl Hh Ha (fun lv I => Ho lv (in_or_app _ _ _ (or_intror I)))).
    reflexivity.
  - destruct (replace lval_eqb_fixed kind late heir a) as [a'|] eqn:Ea; [| discriminate].
    inversion R; subst. simpl. exact (IH a' m0 m1 eq_refl Hh Ha Ho).
  - assert (Hlv : eval_addr m1 lv = eval_addr m0 lv).
    { destruct (lval_eqb_fixed lv late) eqn:E.
      - apply lval_eqb_fixed_eq in E. subst. exact Ha.
      - exact (proj2 (Ho lv (or_introl eq_refl) E)). }
    destruct kind; [inversion R; subst; simpl; rewrite Hlv; reflexivity |].
    destruct (lval_eqb_fixed lv late); inversion R; subst. simpl. rewrite Hlv. reflexivity.
  - assert (Hlv : eval_addr m1 lv = eval_addr m0 lv).
    { destruct (lval_eqb_fixed lv late) eqn:E.
      - apply lval_eqb_fixed_eq in E. subst. exact Ha.
      - exact (proj2 (Ho lv (or_introl eq_refl) E)). }
    destruct kind; [inversion R; subst; simpl; rewrite Hlv; reflexivity |].
    destruct (lval_eqb_fixed lv late); inversion R; subst. simpl. rewrite Hlv. reflexivity.
Qed.

(** A [Deleted] kill refuses to keep a term that takes the address of the
    deleted lvalue. *)
Theorem replace_deleted_addrof : forall leq late heir,
  leq late late = true -> replace leq Deleted late heir (EAddrOf late) = None.
Proof. intros leq late heir H. simpl. rewrite H. reflexivity. Qed.

(** [replace] does not enter lvalues: an index expression mentioning
    [late] is left unchanged (documented precondition: the caller kills
    the terms whose address computations depend on the modified zone). *)
Theorem replace_keeps_inner_index : forall leq kind a x heir,
  leq (LIndex (LVar a) (ELval (LVar x))) (LVar x) = false ->
  replace leq kind (LVar x) heir (ELval (LIndex (LVar a) (ELval (LVar x)))) =
    Some (ELval (LIndex (LVar a) (ELval (LVar x)))).
Proof. intros leq kind a x heir H. simpl. rewrite H. reflexivity. Qed.


Theorem hce_replace_height_bound : forall leq kind late heir e e',
  (forall lv, e <> ELval lv) -> hce_replace leq kind late heir e = Some e' ->
  (height e' <= height_limit)%nat.
Proof.
  intros leq kind late heir e e' Hn H. unfold hce_replace in H.
  destruct e; try (exfalso; eapply Hn; reflexivity).
  all: match type of H with
       | context [replace ?a ?b ?c ?d ?f] => destruct (replace a b c d f) as [x|]
       end.
  all: try discriminate.
  all: destruct (Nat.ltb_spec height_limit (height x)); [discriminate | inversion H; subst; lia].
Qed.
