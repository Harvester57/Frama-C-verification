(** * WpSem: big-step operational semantics of the statement language

    A ClightBigstep-style judgement [exec fe le m s le' m' o] with
    outcomes ([ONormal], [OBreak], [OContinue], [OReturn v], [OFail]),
    a label environment [le] (C statement labels, [Pre], and the loop
    entry / iteration snapshots), C99 [switch] fallthrough, loops checked
    dynamically against their invariant and variant, ACSL assertions
    checked dynamically, and calls executing the callee body on the
    shared global memory after binding the formals.

    [OFail] is produced exactly when an assertion, a loop invariant or a
    loop variant is violated at run time: the WP soundness theorem of
    [WpCfgCalculus] shows that a valid VC excludes it. *)

From Stdlib Require Import ZArith Bool List Lia.
From WpVcVerified Require Import WpVcTypes.
Import ListNotations.
Open Scope Z_scope.

Definition lenv := label -> option mem.
Definition nolab : lenv := fun _ => None.
Definition lset (le : lenv) (l : label) (m : mem) : lenv :=
  fun l' => if label_eqb l' l then Some m else le l'.

Definition sat_at (le : lenv) (m : mem) (p : pred) : Prop := psat (ctx_of le m) p.

(** [switch] case selection: the suffix starting at the first matching
    [case], else at [default], else nothing. *)
Fixpoint select_case (v : Z) (cs : cases) : option cases :=
  match cs with
  | CNil => None
  | CCase (Some z) _ rest => if Z.eqb z v then Some cs else select_case v rest
  | CCase None _ rest => select_case v rest
  end.

Fixpoint select_default (cs : cases) : cases :=
  match cs with
  | CNil => CNil
  | CCase None _ _ => cs
  | CCase (Some _) _ rest => select_default rest
  end.

Definition select (v : Z) (cs : cases) : cases :=
  match select_case v cs with Some c => c | None => select_default cs end.

Definition switch_out (o : outcome) : outcome :=
  match o with OBreak => ONormal | _ => o end.

(** Loop variant obligation at the end of an iteration: non-negative at
    the iteration head ([LIter k]) and strictly decreasing. *)
Definition var_dec (k : nat) (var : option term) : pred :=
  match var with
  | None => PTrue
  | Some t => PAnd (PRel RLe (TConst 0) (TAt t (LIter k))) (PRel RLt t (TAt t (LIter k)))
  end.

(** The invariant is evaluated at the loop head, where [LoopCurrent]
    ([LIter k]) denotes the current state. *)

(** Value returned by a callee: [return e] or falling off the end (0). *)
Definition result_of (o : outcome) : option Z :=
  match o with ONormal => Some 0 | OReturn v => Some v | _ => None end.

Definition is_cont (o : outcome) : bool :=
  match o with ONormal | OContinue => true | _ => false end.

Section Exec.
Variable fe : fenv.

Inductive exec : lenv -> mem -> stmt -> lenv -> mem -> outcome -> Prop :=
  | X_Skip le m : exec le m SSkip le m ONormal
  | X_Assign le m x e : exec le m (SAssign x e) le (upd m x 0 (eval m e)) ONormal
  | X_Store le m x i e : exec le m (SStore x i e) le (upd m x (eval m i) (eval m e)) ONormal
  | X_SeqN le m s1 s2 le1 m1 le2 m2 o :
      exec le m s1 le1 m1 ONormal -> exec le1 m1 s2 le2 m2 o -> exec le m (SSeq s1 s2) le2 m2 o
  | X_SeqA le m s1 s2 le1 m1 o :
      exec le m s1 le1 m1 o -> o <> ONormal -> exec le m (SSeq s1 s2) le1 m1 o
  | X_If le m c s1 s2 le' m' o :
      exec le m (if Z.eqb (eval m c) 0 then s2 else s1) le' m' o -> exec le m (SIf c s1 s2) le' m' o
  | X_While le m k inv A var c b m' o :
      exec_loop (lset le (LLoop k) m) m k inv var c b m' o ->
      exec le m (SWhile k inv A var c b) le m' o
  | X_Break le m : exec le m SBreak le m OBreak
  | X_Continue le m : exec le m SContinue le m OContinue
  | X_Return le m e : exec le m (SReturn e) le m (OReturn (eval m e))
  | X_AssertOk le m p : sat_at le m p -> exec le m (SAssert p) le m ONormal
  | X_AssertFail le m p : ~ sat_at le m p -> exec le m (SAssert p) le m OFail
  | X_Label le m n s le' m' o :
      exec (lset le (LStmt n) m) m s le' m' o -> exec le m (SLabel n s) le' m' o
  | X_Switch le m e cs le' m' o :
      exec_cases le m (select (eval m e) cs) le' m' o -> exec le m (SSwitch e cs) le' m' (switch_out o)
  | X_Call le m r f args fd lc m2 o v :
      fe f = Some fd ->
      exec (lset nolab LPre (bind m (f_formals fd) (map (eval m) args)))
           (bind m (f_formals fd) (map (eval m) args)) (f_body fd) lc m2 o ->
      result_of o = Some v ->
      exec le m (SCall r f args) le (upd m2 r 0 v) ONormal
  | X_CallFail le m r f args fd lc m2 :
      fe f = Some fd ->
      exec (lset nolab LPre (bind m (f_formals fd) (map (eval m) args)))
           (bind m (f_formals fd) (map (eval m) args)) (f_body fd) lc m2 OFail ->
      exec le m (SCall r f args) le m2 OFail
with exec_loop : lenv -> mem -> nat -> pred -> option term -> expr -> stmt -> mem -> outcome -> Prop :=
  | L_InvFail le m k inv var c b :
      ~ sat_at le m (PSnap (LIter k) inv) -> exec_loop le m k inv var c b m OFail
  | L_Exit le m k inv var c b :
      sat_at le m (PSnap (LIter k) inv) -> eval m c = 0 -> exec_loop le m k inv var c b m ONormal
  | L_Break le m k inv var c b lb m1 :
      sat_at le m (PSnap (LIter k) inv) -> eval m c <> 0 ->
      exec (lset le (LIter k) m) m b lb m1 OBreak -> exec_loop le m k inv var c b m1 ONormal
  | L_Return le m k inv var c b lb m1 v :
      sat_at le m (PSnap (LIter k) inv) -> eval m c <> 0 ->
      exec (lset le (LIter k) m) m b lb m1 (OReturn v) -> exec_loop le m k inv var c b m1 (OReturn v)
  | L_BodyFail le m k inv var c b lb m1 :
      sat_at le m (PSnap (LIter k) inv) -> eval m c <> 0 ->
      exec (lset le (LIter k) m) m b lb m1 OFail -> exec_loop le m k inv var c b m1 OFail
  | L_VarFail le m k inv var c b lb m1 o :
      sat_at le m (PSnap (LIter k) inv) -> eval m c <> 0 ->
      exec (lset le (LIter k) m) m b lb m1 o -> is_cont o = true ->
      ~ sat_at (lset le (LIter k) m) m1 (var_dec k var) -> exec_loop le m k inv var c b m1 OFail
  | L_Iter le m k inv var c b lb m1 o m2 o2 :
      sat_at le m (PSnap (LIter k) inv) -> eval m c <> 0 ->
      exec (lset le (LIter k) m) m b lb m1 o -> is_cont o = true ->
      sat_at (lset le (LIter k) m) m1 (var_dec k var) ->
      exec_loop le m1 k inv var c b m2 o2 -> exec_loop le m k inv var c b m2 o2
with exec_cases : lenv -> mem -> cases -> lenv -> mem -> outcome -> Prop :=
  | C_Nil le m : exec_cases le m CNil le m ONormal
  | C_ConsN le m v s rest le1 m1 le2 m2 o :
      exec le m s le1 m1 ONormal -> exec_cases le1 m1 rest le2 m2 o ->
      exec_cases le m (CCase v s rest) le2 m2 o
  | C_ConsA le m v s rest le1 m1 o :
      exec le m s le1 m1 o -> o <> ONormal -> exec_cases le m (CCase v s rest) le1 m1 o.

Scheme exec_mut := Induction for exec Sort Prop
  with exec_loop_mut := Induction for exec_loop Sort Prop
  with exec_cases_mut := Induction for exec_cases Sort Prop.

Combined Scheme exec_combined from exec_mut, exec_loop_mut, exec_cases_mut.

End Exec.

(* ========================================================================= *)
(* Label-free statements leave the label environment unchanged               *)
(* ========================================================================= *)

Fixpoint nolabels (s : stmt) : bool :=
  match s with
  | SSeq s1 s2 | SIf _ s1 s2 => nolabels s1 && nolabels s2
  | SWhile _ _ _ _ _ b => nolabels b
  | SLabel _ _ => false
  | SSwitch _ cs => nolabels_cases cs
  | _ => true
  end
with nolabels_cases (cs : cases) : bool :=
  match cs with
  | CNil => true
  | CCase _ s rest => nolabels s && nolabels_cases rest
  end.

Lemma select_case_nolabels : forall v cs cs',
  nolabels_cases cs = true -> select_case v cs = Some cs' -> nolabels_cases cs' = true.
Proof.
  intros v cs; induction cs as [|[z|] s rest IH]; intros cs' H Hs; simpl in *; try discriminate.
  - destruct (Z.eqb z v); [inversion Hs; subst; simpl; exact H|].
    apply andb_prop in H as [_ H]; eauto.
  - apply andb_prop in H as [_ H]; eauto.
Qed.

Lemma select_default_nolabels : forall cs,
  nolabels_cases cs = true -> nolabels_cases (select_default cs) = true.
Proof.
  intros cs; induction cs as [|[z|] s rest IH]; intros H; simpl in *; auto.
  apply andb_prop in H as [_ H]; auto.
Qed.

Lemma select_nolabels : forall v cs,
  nolabels_cases cs = true -> nolabels_cases (select v cs) = true.
Proof.
  intros v cs H; unfold select; destruct (select_case v cs) eqn:E;
    [eapply select_case_nolabels; eauto | apply select_default_nolabels; exact H].
Qed.

Theorem exec_nolabels_le : forall fe le m s le' m' o,
  exec fe le m s le' m' o -> nolabels s = true -> le' = le.
Proof.
  intros fe.
  apply (exec_mut fe
    (fun le m s le' m' o _ => nolabels s = true -> le' = le)
    (fun le m k inv var c b m' o _ => True)
    (fun le m cs le' m' o _ => nolabels_cases cs = true -> le' = le));
    intros; simpl in *; auto.
  - apply andb_prop in H1 as [H1 H2]. rewrite (H0 H2), (H H1); reflexivity.
  - apply andb_prop in H0 as [H0 _]; auto.
  - apply H. destruct (Z.eqb (eval m c) 0); apply andb_prop in H0 as [? ?]; assumption.
  - discriminate.
  - apply H, select_nolabels, H0.
  - apply andb_prop in H1 as [H1 H2]. rewrite (H0 H2), (H H1); reflexivity.
  - apply andb_prop in H0 as [H0 _]; auto.
Qed.

(** Only C statement labels are (re)bound by a statement. *)
Theorem exec_le_other : forall fe le m s le' m' o,
  exec fe le m s le' m' o -> forall l, (forall n, l <> LStmt n) -> le' l = le l.
Proof.
  intros fe.
  apply (exec_mut fe
    (fun le m s le' m' o _ => forall l, (forall n, l <> LStmt n) -> le' l = le l)
    (fun le m k inv var c b m' o _ => True)
    (fun le m cs le' m' o _ => forall l, (forall n, l <> LStmt n) -> le' l = le l));
    intros; auto.
  - rewrite H0, H by assumption; reflexivity.
  - rewrite H by assumption. unfold lset.
    destruct (label_eqb l (LStmt n)) eqn:E; [apply label_eqb_spec in E; exfalso; eapply H0; exact E|].
    reflexivity.
  - rewrite H0, H by assumption; reflexivity.
Qed.
