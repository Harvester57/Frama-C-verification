(* AcslScope.v -- Stage 40 (AcslTyping_core).

   Scoping and labels of the ACSL typechecker:

   - name resolution in Logic_typing (PLvar, lines 2726-2760): local
     logic variables (\let, \forall, \exists, \lambda, \sum binders,
     innermost first) shadow C variables and globals; [lookup_sound]
     shows that the innermost binding wins and [let_elim] that the
     typed [\let x = t; p] is the substitution of [t] for [x] in [p]
     (capture-free on the quantifier-free fragment);
   - the label environment (Lenv, lines 388-465): which labels may be
     used in which clause, the default label [Here], [\old] = [\at(_,Pre)]
     and the implicit [\old] around formals read in a post-state
     (old_val, 2706-2724): [formal_post_reads_pre]. *)

From Stdlib Require Import ZArith Lia List Bool.
From AcslTypingVerified Require Import AcslLogicConst.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Name resolution.                                                    *)
(* ------------------------------------------------------------------ *)

Inductive binding : Type :=
  | BLogic (id : nat)         (* local logic variable (unique id) *)
  | BC (id : nat).            (* C variable or global *)

(* Scope: stack of local logic names (innermost first) over the C
   scope. *)
Record scope := mk_scope {
  locals : list (nat * nat);  (* name, logic variable id *)
  cvars : list (nat * nat)    (* name, C variable id *)
}.

Fixpoint assoc (n : nat) (l : list (nat * nat)) : option nat :=
  match l with
  | [] => None
  | (m, i) :: r => if Nat.eqb m n then Some i else assoc n r
  end.

Definition lookup (s : scope) (n : nat) : option binding :=
  match assoc n (locals s) with
  | Some i => Some (BLogic i)
  | None => match assoc n (cvars s) with Some i => Some (BC i) | None => None end
  end.

Definition push (s : scope) (n i : nat) : scope :=
  mk_scope ((n, i) :: locals s) (cvars s).

Theorem lookup_innermost : forall s n i, lookup (push s n i) n = Some (BLogic i).
Proof. intros s n i. unfold lookup, push. simpl. rewrite Nat.eqb_refl. reflexivity. Qed.

Theorem lookup_other : forall s n m i, m <> n -> lookup (push s n i) m = lookup s m.
Proof.
  intros s n m i H. unfold lookup, push. simpl.
  destruct (Nat.eqb_spec n m); [congruence | reflexivity].
Qed.

Theorem lookup_logic_shadows_c : forall s n i c,
  assoc n (cvars s) = Some c -> lookup (push s n i) n = Some (BLogic i).
Proof. intros. apply lookup_innermost. Qed.

(* ------------------------------------------------------------------ *)
(* \let elimination by substitution (quantifier-free fragment).       *)
(* ------------------------------------------------------------------ *)

Fixpoint tsubst (v : nat) (u : term) (t : term) : term :=
  match t with
  | TK z => TK z
  | TV n => if Nat.eqb n v then u else TV n
  | TNeg a => TNeg (tsubst v u a)
  | TBin op a b => TBin op (tsubst v u a) (tsubst v u b)
  end.

Theorem tsubst_sound : forall e v u t,
  teval e (tsubst v u t) = teval (upd e v (teval e u)) t.
Proof.
  intros e v u t. induction t; simpl.
  - reflexivity.
  - unfold upd. destruct (Nat.eqb n v); reflexivity.
  - rewrite IHt. reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
Qed.

Fixpoint qfree (p : pred) : bool :=
  match p with
  | PT | PF | PRel _ _ _ => true
  | PAnd p q | POr p q | PXor p q | PImp p q | PIff p q => qfree p && qfree q
  | PNot p => qfree p
  | PIf c p q => qfree c && qfree p && qfree q
  | PForall _ _ | PExists _ _ | PLet _ _ _ => false
  end.

Fixpoint psubst (v : nat) (u : term) (p : pred) : pred :=
  match p with
  | PT => PT
  | PF => PF
  | PRel r a b => PRel r (tsubst v u a) (tsubst v u b)
  | PAnd p q => PAnd (psubst v u p) (psubst v u q)
  | POr p q => POr (psubst v u p) (psubst v u q)
  | PXor p q => PXor (psubst v u p) (psubst v u q)
  | PNot p => PNot (psubst v u p)
  | PImp p q => PImp (psubst v u p) (psubst v u q)
  | PIff p q => PIff (psubst v u p) (psubst v u q)
  | PIf c p q => PIf (psubst v u c) (psubst v u p) (psubst v u q)
  | _ => p
  end.

Theorem let_elim : forall e v u p, qfree p = true ->
  (holds e (PLet v u p) <-> holds e (psubst v u p)).
Proof.
  intros e v u p. simpl. induction p; simpl; intros H; try discriminate;
    repeat match goal with
    | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
    end;
    repeat match goal with
    | IH : qfree ?q = true -> _, H : qfree ?q = true |- _ => specialize (IH H)
    end;
    try tauto.
  rewrite !tsubst_sound. tauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Labels.                                                             *)
(* ------------------------------------------------------------------ *)

Inductive label : Type := LHere | LOld | LPre | LPost | LLoopEntry | LLoopCurrent | LInit.

Inductive clause_kind : Type :=
  | KRequires | KAssumes | KEnsures | KAssigns | KExits
  | KAssert | KLoopInvariant | KLemma.

(* Labels usable in each clause. Every entry below was probed live with
   frama-c -print (Frama-C 35.0~~dev): \old and Post are rejected in
   requires; Pre, Here and Init are accepted there; \old and Post are
   rejected in an assert, LoopEntry is accepted in an assert inside a loop;
   \old is rejected in a loop invariant, LoopEntry accepted; \old and
   Post are accepted in ensures and assigns; a global lemma rejects Here
   and accepts Init. LoopEntry is rejected in function contracts. *)
Definition label_ok (k : clause_kind) (l : label) : bool :=
  match k, l with
  | (KRequires | KAssumes), (LHere | LPre | LInit) => true
  | (KEnsures | KAssigns | KExits), (LHere | LOld | LPre | LPost | LInit) => true
  | KAssert, (LHere | LPre | LLoopEntry | LLoopCurrent | LInit) => true
  | KLoopInvariant, (LHere | LPre | LLoopEntry | LLoopCurrent | LInit) => true
  | KLemma, LInit => true
  | _, _ => false
  end.

(* Default (current) label of a clause, and the normalization of \old. *)
Definition default_label (k : clause_kind) : label :=
  match k with
  | KEnsures | KAssigns | KExits => LPost
  | _ => LHere
  end.

Definition norm_label (l : label) : label :=
  match l with LOld => LPre | _ => l end.

(* A memory per label; a formal is read at Pre in a post-state (C
   formals are local copies: the caller cannot observe their final
   value), so a formal [x] in an ensures clause denotes \old(x). *)
Definition state := label -> nat -> Z.

Definition read_var (k : clause_kind) (is_formal : bool) (st : state) (x : nat) : Z :=
  let l := default_label k in
  if is_formal && (match l with LPost => true | _ => false end)
  then st LPre x else st l x.

Theorem formal_post_reads_pre : forall st x,
  read_var KEnsures true st x = st (norm_label LOld) x.
Proof. reflexivity. Qed.

Theorem old_not_in_requires : label_ok KRequires LOld = false /\ label_ok KRequires LPost = false.
Proof. split; reflexivity. Qed.

(* A global lemma has no current program point: Here is rejected there
   (probed live), so the default label is only meaningful elsewhere. *)
Theorem default_label_ok : forall k, k <> KLemma -> label_ok k (default_label k) = true.
Proof. intros k H. destruct k; try reflexivity. congruence. Qed.

Theorem lemma_rejects_here : label_ok KLemma LHere = false /\ label_ok KLemma LInit = true.
Proof. split; reflexivity. Qed.

Theorem norm_label_preserves_ok : forall k l,
  label_ok k l = true -> label_ok k (norm_label l) = true.
Proof. intros k l. destruct k, l; simpl; congruence. Qed.
