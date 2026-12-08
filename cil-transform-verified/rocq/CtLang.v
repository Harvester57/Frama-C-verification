(** * CtLang: the CIL target language of CilTransform_core

    An executable model of the Frama-C CIL statements produced by
    [cabs2cil.ml] and rewritten by the kernel passes:
    - side-effect-free expressions [pexpr] over typed integer
      variables and arrays (memory [ident -> Z -> Z], offset [0] for
      scalars), evaluated with the checked arithmetic of [CtTypes];
    - instructions [Set] and [Call] (calls to external functions are
      observable events; their result is given by an oracle indexed by
      the length of the trace, so the order of calls is observable;
      [Call(Some lv)] stores the returned value as is, the CIL invariant
      being that the type of [lv] is the return type of the callee);
    - structured statements [If], [Loop] (CIL infinite loop exited by
      [Break]; [Continue] restarts the body), [Block] of labelled items,
      [Goto] to a label of an enclosing block (forward or backward, as
      the [__Cont] labels of [cabs2cil.ml:3603-3609] and the copies of
      [unfold_loops.ml]), [Return].
    The interpreter is fuel-bounded: [None] means out of fuel or
    undefined behaviour, so every preservation theorem is stated for a
    terminating, defined source execution.

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From CilTransformVerified Require Import CtTypes.
Import ListNotations.
Open Scope Z_scope.

Definition label := Z.

Inductive pexpr : Type :=
  | PConst (z : Z) (k : ikind)
  | PLv (x : ident) (off : pexpr)
  | PBin (o : binop) (a b : pexpr)
  | PNot (a : pexpr)
  | PCast (k : ikind) (a : pexpr).

Definition PVar (x : ident) : pexpr := PLv x (PConst 0 KInt).

Record state : Type := mkState {
  st_mem : ident -> Z -> Z;
  st_trace : list (ident * list Z)
}.

Section EVAL.

Variable tenv : ident -> ikind.

Fixpoint peval (m : ident -> Z -> Z) (e : pexpr) : option (Z * ikind) :=
  match e with
  | PConst z k => Some (z, k)  (* literals are typed by cabs2cil: z fits k *)
  | PLv x off =>
      match peval m off with
      | Some (o, _) => Some (m x o, tenv x)
      | None => None
      end
  | PBin o a b =>
      match peval m a, peval m b with
      | Some (va, ka), Some (vb, kb) => binop_eval o ka va kb vb
      | _, _ => None
      end
  | PNot a =>
      match peval m a with
      | Some (va, _) => Some (b2z (Z.eqb va 0), KInt)
      | None => None
      end
  | PCast k a =>
      match peval m a with
      | Some (va, _) => Some (conv k va, k)
      | None => None
      end
  end.

End EVAL.

Definition upd (m : ident -> Z -> Z) (x : ident) (o : Z) (v : Z) : ident -> Z -> Z :=
  fun y p => if Z.eqb y x && Z.eqb p o then v else m y p.

Lemma upd_same : forall m x o v, upd m x o v x o = v.
Proof. intros; unfold upd; rewrite !Z.eqb_refl; reflexivity. Qed.

Lemma upd_other : forall m x o v y p, (y <> x \/ p <> o) -> upd m x o v y p = m y p.
Proof.
  intros m x o v y p H; unfold upd.
  destruct (Z.eqb_spec y x), (Z.eqb_spec p o); simpl; auto; lia.
Qed.

Set Warnings "-register-all".

Inductive stmt : Type :=
  | SSkip
  | SSet (x : ident) (off : pexpr) (e : pexpr)
  | SCall (dst : option ident) (f : ident) (args : list pexpr)
  | SIf (c : pexpr) (s1 s2 : stmt)
  | SLoop (body : list (list label * stmt))
  | SBlock (items : list (list label * stmt))
  | SBreak
  | SContinue
  | SGoto (l : label)
  | SReturn (e : option pexpr).

Definition item : Type := (list label * stmt)%type.

Inductive outcome : Type :=
  | ONormal
  | OBreak
  | OContinue
  | OGoto (l : label)
  | OReturn (v : option Z).

Section EXEC.

Variable tenv : ident -> ikind.
(** Oracle of external functions: result of the [n]-th call. *)
Variable oracle : ident -> nat -> list Z -> Z.

Fixpoint peval_list (m : ident -> Z -> Z) (l : list pexpr) : option (list Z) :=
  match l with
  | [] => Some []
  | e :: r =>
      match peval tenv m e, peval_list m r with
      | Some (v, _), Some vs => Some (v :: vs)
      | _, _ => None
      end
  end.

(** Position of the first item carrying label [l]. *)
Fixpoint find_label (l : label) (items : list item) : option (list item) :=
  match items with
  | [] => None
  | (ls, s) :: r => if existsb (Z.eqb l) ls then Some items else find_label l r
  end.

Fixpoint exec (fuel : nat) (s : stmt) (st : state) {struct fuel} : option (outcome * state) :=
  match fuel with
  | O => None
  | S n =>
      match s with
      | SSkip => Some (ONormal, st)
      | SSet x off e =>
          match peval tenv (st_mem st) off, peval tenv (st_mem st) e with
          | Some (o, _), Some (v, _) =>
              Some (ONormal, mkState (upd (st_mem st) x o (conv (tenv x) v)) (st_trace st))
          | _, _ => None
          end
      | SCall dst f args =>
          match peval_list (st_mem st) args with
          | Some vs =>
              let r := oracle f (length (st_trace st)) vs in
              let tr := st_trace st ++ [(f, vs)] in
              match dst with
              | Some x => Some (ONormal, mkState (upd (st_mem st) x 0 r) tr)
              | None => Some (ONormal, mkState (st_mem st) tr)
              end
          | None => None
          end
      | SIf c s1 s2 =>
          match peval tenv (st_mem st) c with
          | Some (v, _) => exec n (if Z.eqb v 0 then s2 else s1) st
          | None => None
          end
      | SLoop body =>
          match exec_items n body body st with
          | Some (ONormal, st') | Some (OContinue, st') => exec n (SLoop body) st'
          | Some (OBreak, st') => Some (ONormal, st')
          | r => r
          end
      | SBlock items => exec_items n items items st
      | SBreak => Some (OBreak, st)
      | SContinue => Some (OContinue, st)
      | SGoto l => Some (OGoto l, st)
      | SReturn None => Some (OReturn None, st)
      | SReturn (Some e) =>
          match peval tenv (st_mem st) e with
          | Some (v, _) => Some (OReturn (Some v), st)
          | None => None
          end
      end
  end
(** [exec_items fuel all rest st]: run [rest], a suffix of the block
    [all]; a [Goto l] to a label of [all] resumes at that label. *)
with exec_items (fuel : nat) (all rest : list item) (st : state) {struct fuel} : option (outcome * state) :=
  match fuel with
  | O => None
  | S n =>
      match rest with
      | [] => Some (ONormal, st)
      | (_, s) :: r =>
          match exec n s st with
          | Some (ONormal, st') => exec_items n all r st'
          | Some (OGoto l, st') =>
              match find_label l all with
              | Some r' => exec_items n all r' st'
              | None => Some (OGoto l, st')
              end
          | res => res
          end
      end
  end.

(** Fuel monotonicity: more fuel never changes a defined result. *)
Lemma exec_mono : forall n s st r, exec n s st = Some r -> forall n', (n <= n')%nat -> exec n' s st = Some r
with exec_items_mono : forall n all rest st r, exec_items n all rest st = Some r ->
  forall n', (n <= n')%nat -> exec_items n' all rest st = Some r.
Proof.
  - intros n; destruct n as [|n]; [discriminate|].
    intros s st r H n' Hle; destruct n' as [|n']; [lia|].
    assert (Hle' : (n <= n')%nat) by lia.
    destruct s; simpl in *; auto.
    + destruct (peval tenv (st_mem st) c) as [[v k]|]; [|discriminate].
      eapply exec_mono; eauto.
    + destruct (exec_items n body body st) as [[o st']|] eqn:E; [|discriminate].
      rewrite (exec_items_mono _ _ _ _ _ E _ Hle').
      destruct o; auto; eapply exec_mono; eauto.
    + eapply exec_items_mono; eauto.
  - intros n; destruct n as [|n]; [discriminate|].
    intros all rest st r H n' Hle; destruct n' as [|n']; [lia|].
    assert (Hle' : (n <= n')%nat) by lia.
    destruct rest as [|[ls s] rest]; simpl in *; auto.
    destruct (exec n s st) as [[o st']|] eqn:E; [|discriminate].
    rewrite (exec_mono _ _ _ _ E _ Hle').
    destruct o; auto.
    + eapply exec_items_mono; eauto.
    + destruct (find_label l all); auto; eapply exec_items_mono; eauto.
Qed.

End EXEC.

(** ** Syntactic properties used by the passes *)

Fixpoint labels_of (s : stmt) : list label :=
  match s with
  | SIf _ s1 s2 => labels_of s1 ++ labels_of s2
  | SLoop b | SBlock b =>
      (fix go (l : list item) : list label :=
         match l with [] => [] | (ls, s) :: r => ls ++ labels_of s ++ go r end) b
  | _ => []
  end.

(** Labels that [s] may jump to without defining them in an enclosing
    block of [s] (an over-approximation: every [Goto] target). *)
Fixpoint gotos_of (s : stmt) : list label :=
  match s with
  | SGoto l => [l]
  | SIf _ s1 s2 => gotos_of s1 ++ gotos_of s2
  | SLoop b | SBlock b =>
      (fix go (l : list item) : list label :=
         match l with [] => [] | (_, s) :: r => gotos_of s ++ go r end) b
  | _ => []
  end.
