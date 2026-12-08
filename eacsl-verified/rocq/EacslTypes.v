(** * EacslTypes: deep-embedded ACSL fragment checked by E-ACSL

    Frama-C 35.0~~dev (Bromine, commit 438c6df) E-ACSL runtime assertion
    checking translates ACSL terms and predicates into C.  This module fixes
    the source side of that translation:
    - the E-ACSL number classification [cty] ([CInt bits signed], [Gmpz],
      [CFloat is_double], [RealQ], [NanTy]) used by [analyses/typing.ml];
    - an integer ACSL fragment over mathematical [Z] (arithmetic, shifts,
      bitwise operators, guarded conditionals, [\let], dereference) and
      predicates (relations, connectives, bounded quantifiers, [\valid],
      [\valid_read], [\initialized], [\separated]);
    - the observation memory read by the memory predicates (a block table with
      byte-level initialization shadow);
    - a computable 3-valued semantics: [Some true], [Some false], or [None]
      when a subterm is undefined (division by zero, negative shift count,
      dereference of an invalid location).

    All definitions are total, computable and free of Reals so that they
    extract to OCaml. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** Section 1: E-ACSL number classification                                   *)
(** ------------------------------------------------------------------------- *)

Inductive cty : Type :=
| CInt (bits : Z) (signed : bool)
| Gmpz
| CFloat (is_double : bool)
| RealQ
| NanTy.

Definition cty_eqb (a b : cty) : bool :=
  match a, b with
  | CInt n s, CInt n' s' => Z.eqb n n' && Bool.eqb s s'
  | Gmpz, Gmpz => true
  | CFloat d, CFloat d' => Bool.eqb d d'
  | RealQ, RealQ => true
  | NanTy, NanTy => true
  | _, _ => false
  end.

Lemma cty_eqb_refl : forall a, cty_eqb a a = true.
Proof.
  destruct a; simpl; try reflexivity.
  rewrite Z.eqb_refl; destruct signed; reflexivity.
  destruct is_double; reflexivity.
Qed.

Lemma cty_eqb_eq : forall a b, cty_eqb a b = true -> a = b.
Proof.
  destruct a, b; simpl; intros H; try discriminate; try reflexivity.
  - apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1.
    apply Bool.eqb_prop in H2. subst; reflexivity.
  - apply Bool.eqb_prop in H. subst; reflexivity.
Qed.

Definition is_cint (t : cty) : bool :=
  match t with CInt _ _ => true | _ => false end.

(** Bounds of a [bits]-wide C integer type. *)
Definition cint_min (bits : Z) (signed : bool) : Z :=
  if signed then - 2 ^ (bits - 1) else 0.

Definition cint_max (bits : Z) (signed : bool) : Z :=
  if signed then 2 ^ (bits - 1) - 1 else 2 ^ bits - 1.

Definition in_cint (bits : Z) (signed : bool) (v : Z) : bool :=
  (cint_min bits signed <=? v) && (v <=? cint_max bits signed).

(** Two's-complement reduction of a mathematical value into a C type. *)
Definition wrap (bits : Z) (signed : bool) (v : Z) : Z :=
  if signed then (v + 2 ^ (bits - 1)) mod 2 ^ bits - 2 ^ (bits - 1)
  else v mod 2 ^ bits.

Lemma wrap_in_range : forall bits signed v,
  1 <= bits -> wrap bits signed v = v <-> in_cint bits signed v = true.
Proof.
  intros bits signed v Hb.
  assert (Hp : 0 < 2 ^ (bits - 1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpow : 2 ^ bits = 2 * 2 ^ (bits - 1)).
  { replace bits with (Z.succ (bits - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. lia. }
  unfold wrap, in_cint, cint_min, cint_max.
  destruct signed; split; intros H.
  - pose proof (Z.mod_pos_bound (v + 2 ^ (bits - 1)) (2 ^ bits) ltac:(lia)).
    apply andb_true_intro; split; apply Z.leb_le; lia.
  - apply andb_prop in H as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
    rewrite Z.mod_small by lia. lia.
  - pose proof (Z.mod_pos_bound v (2 ^ bits) ltac:(lia)).
    apply andb_true_intro; split; apply Z.leb_le; lia.
  - apply andb_prop in H as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
    apply Z.mod_small; lia.
Qed.

(** Standard x86_64 (gcc_x86_64 machdep) integer kinds. *)
Definition c_int : cty := CInt 32 true.
Definition c_uint : cty := CInt 32 false.
Definition c_long : cty := CInt 64 true.
Definition c_ulong : cty := CInt 64 false.

(** ------------------------------------------------------------------------- *)
(** Section 2: Syntax                                                         *)
(** ------------------------------------------------------------------------- *)

Inductive binop : Type :=
| OAdd | OSub | OMul | ODiv | OMod | OShl | OShr | OAnd | OOr | OXor.

Inductive rel : Type := RLt | RLe | RGt | RGe | REq | RNe.

(** Terms.  [TVar x] reads C integer variable [x]; [TBound i] reads the
    [i]-th enclosing logic binder ([\let] or quantifier, innermost first);
    [TDeref x esz] reads the [esz]-byte object pointed to by pointer variable
    [x]. *)
Inductive term : Type :=
| TInt (z : Z)
| TVar (x : nat)
| TBound (i : nat)
| TNeg (t : term)
| TBin (op : binop) (t1 t2 : term)
| TDeref (x : nat) (esz : Z)
| TIf (c : pred) (t1 t2 : term)
| TLet (t1 t2 : term)
with pred : Type :=
| PTrue
| PFalse
| PRel (r : rel) (t1 t2 : term)
| PNot (p : pred)
| PAnd (p q : pred)
| POr (p q : pred)
| PImpl (p q : pred)
| PForall (lo hi : term) (body : pred)
| PExists (lo hi : term) (body : pred)
| PValid (x : nat) (esz : Z) (lo hi : term)
| PValidRead (x : nat) (esz : Z) (lo hi : term)
| PInitialized (x : nat) (esz : Z) (lo hi : term)
| PSeparated (x : nat) (esz1 : Z) (y : nat) (esz2 : Z).

(** ------------------------------------------------------------------------- *)
(** Section 3: Observation memory (block table + initialization shadow)       *)
(** ------------------------------------------------------------------------- *)

Record block : Type := mk_block {
  b_base : Z;
  b_size : Z;
  b_alive : bool;
  b_readonly : bool;
  b_heap : bool;
  b_init : Z -> bool        (* byte offset -> initialized *)
}.

Definition mem : Type := list block.

Definition in_block (b : block) (a : Z) : bool :=
  (b_base b <=? a) && (a <? b_base b + b_size b).

Fixpoint find_block (m : mem) (a : Z) : option block :=
  match m with
  | [] => None
  | b :: m' => if b_alive b && in_block b a then Some b else find_block m' a
  end.

(** [n] bytes starting at [a] lie inside one live block. *)
Definition range_in_block (m : mem) (a n : Z) : option block :=
  match find_block m a with
  | Some b => if a + n <=? b_base b + b_size b then Some b else None
  | None => None
  end.

(** All bytes [off .. off + k - 1] of [f] are set (k given in unary). *)
Fixpoint all_init_from (f : Z -> bool) (off : Z) (k : nat) : bool :=
  match k with
  | O => true
  | S k' => f off && all_init_from f (off + 1) k'
  end.

(** ACSL semantics of the memory predicates over a byte range [a, a + n).
    An empty range ([n <= 0]) denotes the empty set of locations, so every
    memory predicate holds on it (ACSL 1.x, section 2.7). *)
Definition sem_valid (m : mem) (a n : Z) : bool :=
  (n <=? 0) ||
  match range_in_block m a n with
  | Some b => negb (b_readonly b)
  | None => false
  end.

Definition sem_valid_read (m : mem) (a n : Z) : bool :=
  (n <=? 0) ||
  match range_in_block m a n with
  | Some _ => true
  | None => false
  end.

Definition sem_initialized (m : mem) (a n : Z) : bool :=
  (n <=? 0) ||
  match range_in_block m a n with
  | Some b => all_init_from (b_init b) (a - b_base b) (Z.to_nat n)
  | None => false
  end.

Definition sem_separated (a1 n1 a2 n2 : Z) : bool :=
  (n1 <=? 0) || (n2 <=? 0) || (a1 + n1 <=? a2) || (a2 + n2 <=? a1).

(** ------------------------------------------------------------------------- *)
(** Section 4: Program state                                                  *)
(** ------------------------------------------------------------------------- *)

Record state : Type := mk_state {
  st_var : nat -> Z;          (* C integer variables *)
  st_ptr : nat -> Z;          (* C pointer variables (byte addresses) *)
  st_load : Z -> Z -> Z;      (* object value at address, object size *)
  st_mem : mem                (* observation memory *)
}.

(** ------------------------------------------------------------------------- *)
(** Section 5: 3-valued ACSL semantics                                        *)
(** ------------------------------------------------------------------------- *)

(** Mathematical (ACSL [integer]) evaluation of a binary operator.  Division
    and modulo truncate toward zero as in C99 and ACSL; shifts are defined for
    non-negative counts and compute [x * 2^n] and [floor (x / 2^n)]. *)
Definition eval_binop (op : binop) (a b : Z) : option Z :=
  match op with
  | OAdd => Some (a + b)
  | OSub => Some (a - b)
  | OMul => Some (a * b)
  | ODiv => if Z.eqb b 0 then None else Some (Z.quot a b)
  | OMod => if Z.eqb b 0 then None else Some (Z.rem a b)
  | OShl => if b <? 0 then None else Some (Z.shiftl a b)
  | OShr => if b <? 0 then None else Some (Z.shiftr a b)
  | OAnd => Some (Z.land a b)
  | OOr => Some (Z.lor a b)
  | OXor => Some (Z.lxor a b)
  end.

Definition eval_rel (r : rel) (a b : Z) : bool :=
  match r with
  | RLt => a <? b
  | RLe => a <=? b
  | RGt => b <? a
  | RGe => b <=? a
  | REq => Z.eqb a b
  | RNe => negb (Z.eqb a b)
  end.

Definition bind_opt {A B : Type} (o : option A) (f : A -> option B) : option B :=
  match o with Some a => f a | None => None end.

(** Number of iterations of a bounded quantifier [lo <= i <= hi]. *)
Definition q_count (lo hi : Z) : nat := Z.to_nat (hi - lo + 1).

Fixpoint eval_term (s : state) (env : list Z) (t : term) {struct t} : option Z :=
  match t with
  | TInt z => Some z
  | TVar x => Some (st_var s x)
  | TBound i => nth_error env i
  | TNeg t1 => bind_opt (eval_term s env t1) (fun v => Some (- v))
  | TBin op t1 t2 =>
      bind_opt (eval_term s env t1) (fun a =>
      bind_opt (eval_term s env t2) (fun b => eval_binop op a b))
  | TDeref x esz =>
      if sem_valid_read (st_mem s) (st_ptr s x) esz && (0 <? esz)
      then Some (st_load s (st_ptr s x) esz) else None
  | TIf c t1 t2 =>
      match eval_pred s env c with
      | Some true => eval_term s env t1
      | Some false => eval_term s env t2
      | None => None
      end
  | TLet t1 t2 =>
      bind_opt (eval_term s env t1) (fun v => eval_term s (v :: env) t2)
  end
with eval_pred (s : state) (env : list Z) (p : pred) {struct p} : option bool :=
  match p with
  | PTrue => Some true
  | PFalse => Some false
  | PRel r t1 t2 =>
      bind_opt (eval_term s env t1) (fun a =>
      bind_opt (eval_term s env t2) (fun b => Some (eval_rel r a b)))
  | PNot p1 => bind_opt (eval_pred s env p1) (fun b => Some (negb b))
  | PAnd p1 p2 =>
      match eval_pred s env p1 with
      | Some true => eval_pred s env p2
      | Some false => Some false
      | None => None
      end
  | POr p1 p2 =>
      match eval_pred s env p1 with
      | Some true => Some true
      | Some false => eval_pred s env p2
      | None => None
      end
  | PImpl p1 p2 =>
      match eval_pred s env p1 with
      | Some true => eval_pred s env p2
      | Some false => Some true
      | None => None
      end
  | PForall lo hi body =>
      bind_opt (eval_term s env lo) (fun l =>
      bind_opt (eval_term s env hi) (fun h =>
      (fix go (i : Z) (k : nat) {struct k} : option bool :=
         match k with
         | O => Some true
         | S k' =>
             match eval_pred s (i :: env) body with
             | Some true => go (i + 1) k'
             | Some false => Some false
             | None => None
             end
         end) l (q_count l h)))
  | PExists lo hi body =>
      bind_opt (eval_term s env lo) (fun l =>
      bind_opt (eval_term s env hi) (fun h =>
      (fix go (i : Z) (k : nat) {struct k} : option bool :=
         match k with
         | O => Some false
         | S k' =>
             match eval_pred s (i :: env) body with
             | Some true => Some true
             | Some false => go (i + 1) k'
             | None => None
             end
         end) l (q_count l h)))
  | PValid x esz lo hi =>
      bind_opt (eval_term s env lo) (fun l =>
      bind_opt (eval_term s env hi) (fun h =>
      Some (sem_valid (st_mem s) (st_ptr s x + esz * l) (esz * (h - l + 1)))))
  | PValidRead x esz lo hi =>
      bind_opt (eval_term s env lo) (fun l =>
      bind_opt (eval_term s env hi) (fun h =>
      Some (sem_valid_read (st_mem s) (st_ptr s x + esz * l) (esz * (h - l + 1)))))
  | PInitialized x esz lo hi =>
      bind_opt (eval_term s env lo) (fun l =>
      bind_opt (eval_term s env hi) (fun h =>
      Some (sem_initialized (st_mem s) (st_ptr s x + esz * l) (esz * (h - l + 1)))))
  | PSeparated x esz1 y esz2 =>
      Some (sem_separated (st_ptr s x) esz1 (st_ptr s y) esz2)
  end.

(** Iterator shape of [PForall] / [PExists], exposed for proofs. *)
Fixpoint forall_iter (f : Z -> option bool) (i : Z) (k : nat) : option bool :=
  match k with
  | O => Some true
  | S k' =>
      match f i with
      | Some true => forall_iter f (i + 1) k'
      | Some false => Some false
      | None => None
      end
  end.

Fixpoint exists_iter (f : Z -> option bool) (i : Z) (k : nat) : option bool :=
  match k with
  | O => Some false
  | S k' =>
      match f i with
      | Some true => Some true
      | Some false => exists_iter f (i + 1) k'
      | None => None
      end
  end.

Lemma eval_pred_forall : forall s env lo hi body,
  eval_pred s env (PForall lo hi body) =
  bind_opt (eval_term s env lo) (fun l =>
  bind_opt (eval_term s env hi) (fun h =>
  forall_iter (fun i => eval_pred s (i :: env) body) l (q_count l h))).
Proof.
  intros s env lo hi body; simpl.
  destruct (eval_term s env lo) as [l|]; simpl; [|reflexivity].
  destruct (eval_term s env hi) as [h|]; simpl; [|reflexivity].
  generalize (q_count l h) as k; intros k; generalize l as i; induction k as [|k IH]; intros i; simpl; [reflexivity|].
  destruct (eval_pred s (i :: env) body) as [[|]|]; try reflexivity. apply IH.
Qed.

Lemma eval_pred_exists : forall s env lo hi body,
  eval_pred s env (PExists lo hi body) =
  bind_opt (eval_term s env lo) (fun l =>
  bind_opt (eval_term s env hi) (fun h =>
  exists_iter (fun i => eval_pred s (i :: env) body) l (q_count l h))).
Proof.
  intros s env lo hi body; simpl.
  destruct (eval_term s env lo) as [l|]; simpl; [|reflexivity].
  destruct (eval_term s env hi) as [h|]; simpl; [|reflexivity].
  generalize (q_count l h) as k; intros k; generalize l as i; induction k as [|k IH]; intros i; simpl; [reflexivity|].
  destruct (eval_pred s (i :: env) body) as [[|]|]; try reflexivity. apply IH.
Qed.

(** ------------------------------------------------------------------------- *)
(** Section 6: Basic semantic facts                                           *)
(** ------------------------------------------------------------------------- *)

Theorem forall_iter_true_spec : forall f i k,
  forall_iter f i k = Some true <->
  (forall j, i <= j < i + Z.of_nat k -> f j = Some true).
Proof.
  intros f i k; revert i; induction k as [|k IH]; intros i; simpl.
  - split; [intros _ j Hj; lia | reflexivity].
  - split.
    + destruct (f i) as [[|]|] eqn:Hf; try discriminate.
      intros H j Hj. destruct (Z.eq_dec j i) as [->|Hne]; [exact Hf|].
      apply (proj1 (IH (i + 1)) H); lia.
    + intros H. rewrite (H i) by lia.
      apply (proj2 (IH (i + 1))). intros j Hj; apply H; lia.
Qed.

Theorem forall_iter_false_spec : forall f i k,
  forall_iter f i k = Some false ->
  exists j, i <= j < i + Z.of_nat k /\ f j = Some false.
Proof.
  intros f i k; revert i; induction k as [|k IH]; intros i; simpl; [discriminate|].
  destruct (f i) as [[|]|] eqn:Hf; intros H; try discriminate.
  - destruct (IH (i + 1) H) as [j [Hj Hfj]]. exists j; split; [lia | exact Hfj].
  - exists i; split; [lia | exact Hf].
Qed.

Theorem exists_iter_true_spec : forall f i k,
  exists_iter f i k = Some true ->
  exists j, i <= j < i + Z.of_nat k /\ f j = Some true.
Proof.
  intros f i k; revert i; induction k as [|k IH]; intros i; simpl; [discriminate|].
  destruct (f i) as [[|]|] eqn:Hf; intros H; try discriminate.
  - exists i; split; [lia | exact Hf].
  - destruct (IH (i + 1) H) as [j [Hj Hfj]]. exists j; split; [lia | exact Hfj].
Qed.

Theorem exists_iter_false_spec : forall f i k,
  exists_iter f i k = Some false <->
  (forall j, i <= j < i + Z.of_nat k -> f j = Some false).
Proof.
  intros f i k; revert i; induction k as [|k IH]; intros i; simpl.
  - split; [intros _ j Hj; lia | reflexivity].
  - split.
    + destruct (f i) as [[|]|] eqn:Hf; try discriminate.
      intros H j Hj. destruct (Z.eq_dec j i) as [->|Hne]; [exact Hf|].
      apply (proj1 (IH (i + 1)) H); lia.
    + intros H. rewrite (H i) by lia.
      apply (proj2 (IH (i + 1))). intros j Hj; apply H; lia.
Qed.

Theorem q_count_empty : forall lo hi, hi < lo -> q_count lo hi = O.
Proof. intros lo hi H; unfold q_count; destruct (hi - lo + 1) eqn:E; [reflexivity | lia | reflexivity]. Qed.

Theorem forall_empty_range_true : forall s env lo hi body l h,
  eval_term s env lo = Some l -> eval_term s env hi = Some h -> h < l ->
  eval_pred s env (PForall lo hi body) = Some true.
Proof.
  intros s env lo hi body l h Hl Hh Hlt.
  rewrite eval_pred_forall, Hl, Hh; simpl. rewrite q_count_empty by exact Hlt. reflexivity.
Qed.

Theorem exists_empty_range_false : forall s env lo hi body l h,
  eval_term s env lo = Some l -> eval_term s env hi = Some h -> h < l ->
  eval_pred s env (PExists lo hi body) = Some false.
Proof.
  intros s env lo hi body l h Hl Hh Hlt.
  rewrite eval_pred_exists, Hl, Hh; simpl. rewrite q_count_empty by exact Hlt. reflexivity.
Qed.

Theorem sem_empty_range_holds : forall m a n,
  n <= 0 ->
  sem_valid m a n = true /\ sem_valid_read m a n = true /\ sem_initialized m a n = true.
Proof.
  intros m a n Hn. unfold sem_valid, sem_valid_read, sem_initialized.
  assert (H : (n <=? 0) = true) by (apply Z.leb_le; exact Hn). rewrite H. auto.
Qed.

Theorem sem_initialized_empty_any_address : forall m a,
  sem_initialized m a 0 = true.
Proof. intros; reflexivity. Qed.

Theorem implication_guard_defined : forall s env p q,
  eval_pred s env p = Some false -> eval_pred s env (PImpl p q) = Some true.
Proof. intros s env p q H; simpl; rewrite H; reflexivity. Qed.

Theorem conditional_term_guard_defined : forall s env c t1 t2 v,
  eval_pred s env c = Some false -> eval_term s env t2 = Some v ->
  eval_term s env (TIf c t1 t2) = Some v.
Proof. intros s env c t1 t2 v Hc Ht; simpl; rewrite Hc; exact Ht. Qed.

Theorem eval_binop_div_trunc : forall a b,
  b <> 0 -> eval_binop ODiv a b = Some (Z.quot a b) /\ eval_binop OMod a b = Some (Z.rem a b).
Proof.
  intros a b Hb; simpl. destruct (Z.eqb_spec b 0); [contradiction|]. auto.
Qed.

Theorem valid_implies_valid_read : forall m a n,
  sem_valid m a n = true -> sem_valid_read m a n = true.
Proof.
  intros m a n. unfold sem_valid, sem_valid_read.
  destruct (n <=? 0); [reflexivity|]. simpl.
  destruct (range_in_block m a n); [reflexivity | discriminate].
Qed.
