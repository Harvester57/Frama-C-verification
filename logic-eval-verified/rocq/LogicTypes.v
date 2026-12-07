(** * LogicTypes: syntax and concrete semantics of the ACSL fragment.

    Deep embedding of the ACSL terms and predicates that Frama-C 34.0~beta
    Eva evaluates in [legacy/eval_terms.ml]: mathematical integer arithmetic,
    C casts and the [(integer)] coercion, pointers and pointer arithmetic,
    memory reads, [\base_addr], [\offset], [\block_length], conditionals,
    the labels [Here] and [Pre] ([\old], [\at]), relations, connectives,
    bounded quantifiers, [\valid], [\valid_read], [\separated] and
    [\initialized] on ranges [p + (lo .. hi)].

    The concrete semantics is three-valued in the Kleene sense: [None] is
    "undefined" (read of an uninitialized cell, division by zero, comparison
    of pointers to different bases with an order relation, ill-typed
    operands).  The static environment of bases is [ModelTypes.model_env];
    validity of a byte range is [TrOffset.valid_access] on the base
    validity, in bits. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec.
From OffsetmapVerified Require Import BitVal TrOffset.
From ModelVerified Require Import ModelTypes.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Syntax                                                                    *)
(** ========================================================================= *)

(** Logic types, as far as [eval_terms.ml] distinguishes them in the [etype]
    field of its evaluation results. *)
Inductive lty : Type :=
| LInteger
| LInt (bits : Z) (sg : bool)
| LPtr.

Inductive label : Type :=
| LHere
| LPre.

Inductive unop : Type :=
| UNeg
| UBNot
| ULNot.

Inductive binop : Type :=
| BAdd
| BSub
| BMul
| BDiv
| BMod.

Inductive rel : Type :=
| RLt
| RLe
| RGt
| RGe
| REq
| RNe.

Inductive term : Type :=
| TConst (z : Z)
| TVar (n : nat)
| TAddr (b : base_id) (o : Z)
| TLoad (ty : lty) (p : term)
| TUnop (op : unop) (t : term)
| TBinop (op : binop) (t1 t2 : term)
| TPtrAdd (es : Z) (p i : term)
| TCast (bits : Z) (sg : bool) (t : term)
| TCoerce (t : term)
| TBaseAddr (p : term)
| TOffset (p : term)
| TBlockLength (p : term)
| TIf (c : pred) (t1 t2 : term)
| TAt (l : label) (t : term)
with pred : Type :=
| PTrue
| PFalse
| PRel (r : rel) (t1 t2 : term)
| PNot (p : pred)
| PAnd (p1 p2 : pred)
| POr (p1 p2 : pred)
| PImplies (p1 p2 : pred)
| PIf (c p1 p2 : pred)
| PForall (lo hi : Z) (p : pred)
| PExists (lo hi : Z) (p : pred)
| PValid (w : bool) (es : Z) (p lo hi : term)
| PSeparated (es1 : Z) (p1 lo1 hi1 : term) (es2 : Z) (p2 lo2 hi2 : term)
| PInitialized (p : term)
| PAt (l : label) (p : pred).

Scheme term_mut_ind := Induction for term Sort Prop
  with pred_mut_ind := Induction for pred Sort Prop.
Combined Scheme term_pred_ind from term_mut_ind, pred_mut_ind.

(** The C type that [eval_terms.ml] attaches to the result of a term (field
    [etype] of [eval_result]).  The [(integer)] coercion keeps the type of
    its operand (eval_terms.ml:1191-1199), arithmetic keeps the type of its
    first operand (eval_terms.ml:524-534), constants and logic variables are
    [int] (eval_terms.ml:448). *)
Definition int_ty : lty := LInt 32 true.

Fixpoint etype (t : term) : lty :=
  match t with
  | TConst _ => int_ty
  | TVar _ => int_ty
  | TAddr _ _ => LPtr
  | TLoad ty _ => ty
  | TUnop ULNot _ => int_ty
  | TUnop _ t => etype t
  | TBinop BMod _ _ => int_ty
  | TBinop _ t1 _ => etype t1
  | TPtrAdd _ _ _ => LPtr
  | TCast bits sg _ => LInt bits sg
  | TCoerce t => etype t
  | TBaseAddr _ => LPtr
  | TOffset _ => int_ty
  | TBlockLength _ => int_ty
  | TIf _ t1 _ => etype t1
  | TAt _ t => etype t
  end.

(** ========================================================================= *)
(** Concrete values and memories                                              *)
(** ========================================================================= *)

Inductive lval : Type :=
| VInt (z : Z)
| VPtr (b : base_id) (o : Z).

(** A memory maps a base and a byte offset to the scalar stored there;
    [None] is an uninitialized cell. *)
Definition cmem : Type := base_id -> Z -> option lval.

Record cenv : Type := mk_cenv {
  ce_env : model_env;
  ce_here : cmem;
  ce_pre : cmem;
  ce_vars : list Z
}.

Definition ce_at (l : label) (E : cenv) : cenv :=
  match l with
  | LHere => E
  | LPre => mk_cenv (ce_env E) (ce_pre E) (ce_pre E) (ce_vars E)
  end.

Definition ce_push (i : Z) (E : cenv) : cenv :=
  mk_cenv (ce_env E) (ce_here E) (ce_pre E) (i :: ce_vars E).

(** ========================================================================= *)
(** Validity of byte ranges                                                   *)
(** ========================================================================= *)

(** [range_valid env w b o n]: the [n] bytes from offset [o] of base [b]
    are valid for reading ([w = false]) or writing ([w = true]). *)
Definition range_valid (env : model_env) (w : bool) (b : base_id) (o n : Z) : bool :=
  (0 <? n) &&
  match validity_bounds (env_validity env b) with
  | None => false
  | Some (vmin, vmax) => (vmin <=? 8 * o) && (8 * o + 8 * n - 1 <=? vmax)
  end &&
  (negb w || negb (bi_read_only (env b))).

Theorem range_valid_iff : forall env w b o n,
  range_valid env w b o n = true <->
  (valid_access (env_validity env b) (8 * o) (8 * n) /\
   (w = true -> bi_read_only (env b) = false)).
Proof.
  intros env w b o n. unfold range_valid, valid_access.
  destruct (validity_bounds (env_validity env b)) as [[vmin vmax]|].
  - rewrite !andb_true_iff, orb_true_iff, !negb_true_iff, Z.ltb_lt, !Z.leb_le.
    split.
    + intros [[Hn [H1 H2]] Hw]. repeat split; try lia.
      intro Hw'. destruct Hw as [Hw|Hw]; congruence.
    + intros [[Hn [H1 H2]] Hw]. repeat split; try lia.
      destruct w; [right; auto | left; reflexivity].
  - rewrite andb_false_r. simpl. split; [discriminate | intros [[_ []] _]].
Qed.

(** A valid range is valid at every sub-range. *)
Theorem range_valid_sub : forall env w b o n o' n',
  range_valid env w b o n = true ->
  o <= o' -> o' + n' <= o + n -> 0 < n' ->
  range_valid env w b o' n' = true.
Proof.
  intros env w b o n o' n' H Ho Hn Hp.
  unfold range_valid in *.
  destruct (validity_bounds (env_validity env b)) as [[vmin vmax]|].
  - rewrite !andb_true_iff, Z.ltb_lt, !Z.leb_le in *.
    destruct H as [[H0 [H1 H2]] H3]. repeat split; try lia. exact H3.
  - rewrite andb_false_r in H. discriminate.
Qed.

(** Length in bytes of the block of a base, when its size is known. *)
Definition block_length (env : model_env) (b : base_id) : option Z :=
  match size_from_validity (env_validity env b) with
  | Value s => Some (s / 8)
  | Bottom => None
  end.

(** ========================================================================= *)
(** Concrete evaluation                                                       *)
(** ========================================================================= *)

Definition c_unop (op : unop) (v : lval) : option lval :=
  match op, v with
  | UNeg, VInt z => Some (VInt (- z))
  | UBNot, VInt z => Some (VInt (Z.lnot z))
  | ULNot, VInt z => Some (VInt (if z =? 0 then 1 else 0))
  | _, _ => None
  end.

Definition c_binop (op : binop) (x y : Z) : option Z :=
  match op with
  | BAdd => Some (x + y)
  | BSub => Some (x - y)
  | BMul => Some (x * y)
  | BDiv => if y =? 0 then None else Some (Z.quot x y)
  | BMod => if y =? 0 then None else Some (Z.rem x y)
  end.

Definition rel_holds (r : rel) (x y : Z) : Prop :=
  match r with
  | RLt => x < y
  | RLe => x <= y
  | RGt => x > y
  | RGe => x >= y
  | REq => x = y
  | RNe => x <> y
  end.

Definition rel_b (r : rel) (x y : Z) : bool :=
  match r with
  | RLt => x <? y
  | RLe => x <=? y
  | RGt => y <? x
  | RGe => y <=? x
  | REq => x =? y
  | RNe => negb (x =? y)
  end.

Theorem rel_b_iff : forall r x y, rel_b r x y = true <-> rel_holds r x y.
Proof.
  intros r x y. destruct r; simpl;
    rewrite ?negb_true_iff, ?Z.ltb_lt, ?Z.leb_le, ?Z.eqb_eq, ?Z.eqb_neq; lia.
Qed.

Definition rel_neg (r : rel) : rel :=
  match r with
  | RLt => RGe
  | RLe => RGt
  | RGt => RLe
  | RGe => RLt
  | REq => RNe
  | RNe => REq
  end.

Theorem rel_b_neg : forall r x y, rel_b (rel_neg r) x y = negb (rel_b r x y).
Proof.
  intros r x y. destruct r; simpl; rewrite ?negb_involutive; try reflexivity;
    try (rewrite Z.leb_antisym; reflexivity);
    try (rewrite Z.ltb_antisym; reflexivity).
Qed.

(** Relation on two values.  Pointers into different bases are different,
    and are not ordered. *)
Definition c_rel (r : rel) (v1 v2 : lval) : option bool :=
  match v1, v2 with
  | VInt x, VInt y => Some (rel_b r x y)
  | VPtr b1 o1, VPtr b2 o2 =>
      if b1 =? b2 then Some (rel_b r o1 o2)
      else match r with
           | REq => Some false
           | RNe => Some true
           | _ => None
           end
  | _, _ => None
  end.

(** Kleene connectives. *)
Definition knot (a : option bool) : option bool := option_map negb a.

Definition kand (a b : option bool) : option bool :=
  match a, b with
  | Some false, _ => Some false
  | _, Some false => Some false
  | Some true, Some true => Some true
  | _, _ => None
  end.

Definition kor (a b : option bool) : option bool :=
  match a, b with
  | Some true, _ => Some true
  | _, Some true => Some true
  | Some false, Some false => Some false
  | _, _ => None
  end.

(** [\valid(p + (l .. h))] on the range of elements of [es] bytes: an empty
    range is valid. *)
Definition c_valid (env : model_env) (w : bool) (es : Z) (b : base_id) (o l h : Z) : bool :=
  if h <? l then true else range_valid env w b (o + l * es) ((h - l + 1) * es).

(** Two byte ranges [(o, n)] of the same base are disjoint. *)
Definition bytes_disjoint (o1 n1 o2 n2 : Z) : bool :=
  (o1 + n1 <=? o2) || (o2 + n2 <=? o1).

Definition c_separated (es1 : Z) (b1 : base_id) (o1 l1 h1 : Z)
    (es2 : Z) (b2 : base_id) (o2 l2 h2 : Z) : bool :=
  if (h1 <? l1) || (h2 <? l2) then true
  else if negb (b1 =? b2) then true
  else bytes_disjoint (o1 + l1 * es1) ((h1 - l1 + 1) * es1)
                      (o2 + l2 * es2) ((h2 - l2 + 1) * es2).

Fixpoint ceval (E : cenv) (t : term) {struct t} : option lval :=
  match t with
  | TConst z => Some (VInt z)
  | TVar n => option_map VInt (nth_error (ce_vars E) n)
  | TAddr b o => Some (VPtr b o)
  | TLoad _ p =>
      match ceval E p with
      | Some (VPtr b o) => ce_here E b o
      | _ => None
      end
  | TUnop op t =>
      match ceval E t with
      | Some v => c_unop op v
      | None => None
      end
  | TBinop op t1 t2 =>
      match ceval E t1, ceval E t2 with
      | Some (VInt x), Some (VInt y) => option_map VInt (c_binop op x y)
      | _, _ => None
      end
  | TPtrAdd es p i =>
      match ceval E p, ceval E i with
      | Some (VPtr b o), Some (VInt k) => Some (VPtr b (o + k * es))
      | _, _ => None
      end
  | TCast bits sg t =>
      match ceval E t with
      | Some (VInt z) => Some (VInt (IvalSpec.z_cast bits sg z))
      | _ => None
      end
  | TCoerce t => ceval E t
  | TBaseAddr p =>
      match ceval E p with
      | Some (VPtr b _) => Some (VPtr b 0)
      | _ => None
      end
  | TOffset p =>
      match ceval E p with
      | Some (VPtr _ o) => Some (VInt o)
      | _ => None
      end
  | TBlockLength p =>
      match ceval E p with
      | Some (VPtr b _) => option_map VInt (block_length (ce_env E) b)
      | _ => None
      end
  | TIf c t1 t2 =>
      match peval E c with
      | Some true => ceval E t1
      | Some false => ceval E t2
      | None => None
      end
  | TAt l t => ceval (ce_at l E) t
  end
with peval (E : cenv) (p : pred) {struct p} : option bool :=
  match p with
  | PTrue => Some true
  | PFalse => Some false
  | PRel r t1 t2 =>
      match ceval E t1, ceval E t2 with
      | Some v1, Some v2 => c_rel r v1 v2
      | _, _ => None
      end
  | PNot p => knot (peval E p)
  | PAnd p1 p2 => kand (peval E p1) (peval E p2)
  | POr p1 p2 => kor (peval E p1) (peval E p2)
  | PImplies p1 p2 => kor (knot (peval E p1)) (peval E p2)
  | PIf c p1 p2 =>
      match peval E c with
      | Some true => peval E p1
      | Some false => peval E p2
      | None => None
      end
  | PForall lo hi q =>
      (fix go (n : nat) (i : Z) {struct n} : option bool :=
         match n with
         | O => Some true
         | S n' => kand (peval (ce_push i E) q) (go n' (i + 1))
         end) (Z.to_nat (hi - lo + 1)) lo
  | PExists lo hi q =>
      (fix go (n : nat) (i : Z) {struct n} : option bool :=
         match n with
         | O => Some false
         | S n' => kor (peval (ce_push i E) q) (go n' (i + 1))
         end) (Z.to_nat (hi - lo + 1)) lo
  | PValid w es p lo hi =>
      match ceval E p, ceval E lo, ceval E hi with
      | Some (VPtr b o), Some (VInt l), Some (VInt h) =>
          Some (c_valid (ce_env E) w es b o l h)
      | _, _, _ => None
      end
  | PSeparated es1 p1 lo1 hi1 es2 p2 lo2 hi2 =>
      match ceval E p1, ceval E lo1, ceval E hi1,
            ceval E p2, ceval E lo2, ceval E hi2 with
      | Some (VPtr b1 o1), Some (VInt l1), Some (VInt h1),
        Some (VPtr b2 o2), Some (VInt l2), Some (VInt h2) =>
          Some (c_separated es1 b1 o1 l1 h1 es2 b2 o2 l2 h2)
      | _, _, _, _, _, _ => None
      end
  | PInitialized p =>
      match ceval E p with
      | Some (VPtr b o) =>
          Some (match ce_here E b o with Some _ => true | None => false end)
      | _ => None
      end
  | PAt l p => peval (ce_at l E) p
  end.

(** The two quantifier loops, named. *)
Fixpoint forall_loop (f : Z -> option bool) (n : nat) (i : Z) : option bool :=
  match n with
  | O => Some true
  | S n' => kand (f i) (forall_loop f n' (i + 1))
  end.

Fixpoint exists_loop (f : Z -> option bool) (n : nat) (i : Z) : option bool :=
  match n with
  | O => Some false
  | S n' => kor (f i) (exists_loop f n' (i + 1))
  end.

Theorem peval_forall : forall E lo hi q,
  peval E (PForall lo hi q) =
  forall_loop (fun i => peval (ce_push i E) q) (Z.to_nat (hi - lo + 1)) lo.
Proof.
  intros E lo hi q. simpl.
  generalize (Z.to_nat (hi - lo + 1)) as n. intro n. revert lo.
  induction n as [|n IH]; intro lo; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Theorem peval_exists : forall E lo hi q,
  peval E (PExists lo hi q) =
  exists_loop (fun i => peval (ce_push i E) q) (Z.to_nat (hi - lo + 1)) lo.
Proof.
  intros E lo hi q. simpl.
  generalize (Z.to_nat (hi - lo + 1)) as n. intro n. revert lo.
  induction n as [|n IH]; intro lo; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

(** A true [\forall] holds at every index of its range; a false [\exists]
    is false at every index. *)
Theorem forall_loop_true : forall f n i,
  forall_loop f n i = Some true ->
  forall k, i <= k < i + Z.of_nat n -> f k = Some true.
Proof.
  intros f n. induction n as [|n IH]; intros i H k Hk.
  - simpl in Hk. lia.
  - simpl in H.
    destruct (f i) as [[|]|] eqn:Hf; simpl in H;
      destruct (forall_loop f n (i + 1)) as [[|]|] eqn:Hl; try discriminate.
    destruct (Z.eq_dec k i) as [->|Hne]; [exact Hf|].
    apply (IH (i + 1) Hl). lia.
Qed.

Theorem forall_loop_all : forall f n i,
  (forall k, i <= k < i + Z.of_nat n -> f k = Some true) ->
  forall_loop f n i = Some true.
Proof.
  intros f n. induction n as [|n IH]; intros i H; simpl; [reflexivity|].
  rewrite (H i) by lia. rewrite (IH (i + 1)); [reflexivity|].
  intros k Hk. apply H. lia.
Qed.

Theorem exists_loop_false : forall f n i,
  exists_loop f n i = Some false ->
  forall k, i <= k < i + Z.of_nat n -> f k = Some false.
Proof.
  intros f n. induction n as [|n IH]; intros i H k Hk.
  - simpl in Hk. lia.
  - simpl in H.
    destruct (f i) as [[|]|] eqn:Hf; simpl in H;
      destruct (exists_loop f n (i + 1)) as [[|]|] eqn:Hl; try discriminate.
    destruct (Z.eq_dec k i) as [->|Hne]; [exact Hf|].
    apply (IH (i + 1) Hl). lia.
Qed.

Theorem exists_loop_none : forall f n i,
  (forall k, i <= k < i + Z.of_nat n -> f k = Some false) ->
  exists_loop f n i = Some false.
Proof.
  intros f n. induction n as [|n IH]; intros i H; simpl; [reflexivity|].
  rewrite (H i) by lia. rewrite (IH (i + 1)); [reflexivity|].
  intros k Hk. apply H. lia.
Qed.

(** ACSL facts on the fragment: [\valid] of an empty range holds whatever
    the pointer, and bitwise complement of a mathematical integer is
    [- x - 1], never a wrapped value. *)
Theorem valid_empty_range : forall env w es b o l h,
  h < l -> c_valid env w es b o l h = true.
Proof.
  intros env w es b o l h H. unfold c_valid.
  destruct (h <? l) eqn:E; [reflexivity | apply Z.ltb_ge in E; lia].
Qed.

Theorem bnot_is_mathematical : forall E t z,
  ceval E t = Some (VInt z) ->
  ceval E (TUnop UBNot t) = Some (VInt (- z - 1)).
Proof.
  intros E t z H. simpl. rewrite H. simpl.
  replace (Z.lnot z) with (- z - 1); [reflexivity | unfold Z.lnot, Z.pred; lia].
Qed.

Theorem coerce_is_identity : forall E t, ceval E (TCoerce t) = ceval E t.
Proof. reflexivity. Qed.
