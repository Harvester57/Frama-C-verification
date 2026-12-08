(** * EacslTranslate: verified RAC translation of ACSL into instrumented code

    Models the code generators of Frama-C 35.0~~dev E-ACSL
    ([translate_terms.ml], [translate_predicates.ml], [loops.ml],
    [quantif.ml], [memory_translate.ml], [assert.ml]) as a translation from
    the ACSL fragment of [EacslTypes] into a small C-like expression IR:
    - C operators are strict and undefined ([RUB]) on division by zero,
      negative shift counts and invalid loads;
    - [&&], [||], [?:] short-circuit as in C;
    - [EGuard g e] is an RTE assertion (abort when [g] is false);
    - [EForall] / [EExists] are the bounded quantifier loops of [loops.ml];
    - [EMem] are runtime calls of the observation model;
    - [EMix e] is a C integer passed where an [mpz_t] is expected, the
      undefined behavior produced by a stale operand type.

    Main theorems (verified translation [tr_pred]):
    - [rac_sound]: a check that completes normally certifies the predicate;
    - [rac_complete]: a false (defined) predicate aborts;
    - [rac_no_false_alarm]: a true predicate passes;
    - [rac_no_ub]: the instrumentation never has undefined behavior, also
      with value registration ([rac_regs_no_ub]). *)

From Stdlib Require Import ZArith Bool List Lia.
From EacslVerified Require Import EacslTypes EacslTyping EacslMemory.
Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** Section 1: The instrumented IR                                            *)
(** ------------------------------------------------------------------------- *)

Inductive memkind : Type := MValid | MValidRead | MInit | MInitUpstream.

Inductive cexp : Type :=
| EConst (z : Z)
| EVar (x : nat)
| EBound (i : nat)
| EPtr (x : nat)
| ELoad (a : cexp) (esz : Z)
| ENeg (e : cexp)
| EBin (op : binop) (e1 e2 : cexp)
| ECmp (r : rel) (e1 e2 : cexp)
| ENot (e : cexp)
| EAndThen (e1 e2 : cexp)
| EOrElse (e1 e2 : cexp)
| ECond (c e1 e2 : cexp)
| ELet (e1 e2 : cexp)
| EGuard (g e : cexp)
| EForall (lo hi body : cexp)
| EExists (lo hi body : cexp)
| EMem (k : memkind) (x : nat) (esz : Z) (lo hi : cexp)
| ESep (x : nat) (esz1 : Z) (y : nat) (esz2 : Z)
| EMix (e : cexp).

(** Results: a value, an E-ACSL abort (failed assertion / RTE guard), or
    undefined behavior of the generated code. *)
Inductive res : Type := RVal (z : Z) | RAbort | RUB.

Definition b2z (b : bool) : Z := if b then 1 else 0.
Definition truthy (v : Z) : Z := if Z.eqb v 0 then 0 else 1.

Definition mem_query (k : memkind) (m : mem) (a n : Z) : bool :=
  match k with
  | MValid => rac_valid m a n
  | MValidRead => rac_valid_read m a n
  | MInit => rac_initialized m a n
  | MInitUpstream => rac_initialized_upstream m a n
  end.

Fixpoint eval_cexp (s : state) (env : list Z) (e : cexp) {struct e} : res :=
  match e with
  | EConst z => RVal z
  | EVar x => RVal (st_var s x)
  | EBound i => match nth_error env i with Some v => RVal v | None => RAbort end
  | EPtr x => RVal (st_ptr s x)
  | ELoad a esz =>
      match eval_cexp s env a with
      | RVal ad => if sem_valid_read (st_mem s) ad esz && (0 <? esz)
                   then RVal (st_load s ad esz) else RUB
      | r => r
      end
  | ENeg e1 => match eval_cexp s env e1 with RVal v => RVal (- v) | r => r end
  | EBin op e1 e2 =>
      match eval_cexp s env e1 with
      | RVal a =>
          match eval_cexp s env e2 with
          | RVal b => match eval_binop op a b with Some v => RVal v | None => RUB end
          | r => r
          end
      | r => r
      end
  | ECmp r e1 e2 =>
      match eval_cexp s env e1 with
      | RVal a =>
          match eval_cexp s env e2 with
          | RVal b => RVal (b2z (eval_rel r a b))
          | x => x
          end
      | x => x
      end
  | ENot e1 => match eval_cexp s env e1 with RVal v => RVal (1 - truthy v) | r => r end
  | EAndThen e1 e2 =>
      match eval_cexp s env e1 with
      | RVal v => if Z.eqb v 0 then RVal 0
                  else match eval_cexp s env e2 with RVal w => RVal (truthy w) | r => r end
      | r => r
      end
  | EOrElse e1 e2 =>
      match eval_cexp s env e1 with
      | RVal v => if Z.eqb v 0
                  then match eval_cexp s env e2 with RVal w => RVal (truthy w) | r => r end
                  else RVal 1
      | r => r
      end
  | ECond c e1 e2 =>
      match eval_cexp s env c with
      | RVal v => if Z.eqb v 0 then eval_cexp s env e2 else eval_cexp s env e1
      | r => r
      end
  | ELet e1 e2 =>
      match eval_cexp s env e1 with
      | RVal v => eval_cexp s (v :: env) e2
      | r => r
      end
  | EGuard g e1 =>
      match eval_cexp s env g with
      | RVal v => if Z.eqb v 0 then RAbort else eval_cexp s env e1
      | r => r
      end
  | EForall lo hi body =>
      match eval_cexp s env lo with
      | RVal l =>
          match eval_cexp s env hi with
          | RVal h =>
              (fix go (i : Z) (k : nat) {struct k} : res :=
                 match k with
                 | O => RVal 1
                 | S k' =>
                     match eval_cexp s (i :: env) body with
                     | RVal v => if Z.eqb v 0 then RVal 0 else go (i + 1) k'
                     | r => r
                     end
                 end) l (q_count l h)
          | r => r
          end
      | r => r
      end
  | EExists lo hi body =>
      match eval_cexp s env lo with
      | RVal l =>
          match eval_cexp s env hi with
          | RVal h =>
              (fix go (i : Z) (k : nat) {struct k} : res :=
                 match k with
                 | O => RVal 0
                 | S k' =>
                     match eval_cexp s (i :: env) body with
                     | RVal v => if Z.eqb v 0 then go (i + 1) k' else RVal 1
                     | r => r
                     end
                 end) l (q_count l h)
          | r => r
          end
      | r => r
      end
  | EMem k x esz lo hi =>
      match eval_cexp s env lo with
      | RVal l =>
          match eval_cexp s env hi with
          | RVal h => RVal (b2z (mem_query k (st_mem s) (st_ptr s x + esz * l) (esz * (h - l + 1))))
          | r => r
          end
      | r => r
      end
  | ESep x esz1 y esz2 => RVal (b2z (sem_separated (st_ptr s x) esz1 (st_ptr s y) esz2))
  | EMix e1 => match eval_cexp s env e1 with RVal _ => RUB | r => r end
  end.

Fixpoint ir_forall (f : Z -> res) (i : Z) (k : nat) : res :=
  match k with
  | O => RVal 1
  | S k' => match f i with RVal v => if Z.eqb v 0 then RVal 0 else ir_forall f (i + 1) k' | r => r end
  end.

Fixpoint ir_exists (f : Z -> res) (i : Z) (k : nat) : res :=
  match k with
  | O => RVal 0
  | S k' => match f i with RVal v => if Z.eqb v 0 then ir_exists f (i + 1) k' else RVal 1 | r => r end
  end.

Lemma eval_cexp_forall : forall s env lo hi body,
  eval_cexp s env (EForall lo hi body) =
  match eval_cexp s env lo with
  | RVal l => match eval_cexp s env hi with
              | RVal h => ir_forall (fun i => eval_cexp s (i :: env) body) l (q_count l h)
              | r => r end
  | r => r end.
Proof.
  intros; simpl. destruct (eval_cexp s env lo) as [l| |]; try reflexivity.
  destruct (eval_cexp s env hi) as [h| |]; try reflexivity.
  generalize (q_count l h) as k; intros k; generalize l as i; induction k as [|k IH]; intros i;
    simpl; [reflexivity|].
  destruct (eval_cexp s (i :: env) body) as [v| |]; try reflexivity.
  destruct (Z.eqb v 0); [reflexivity | apply IH].
Qed.

Lemma eval_cexp_exists : forall s env lo hi body,
  eval_cexp s env (EExists lo hi body) =
  match eval_cexp s env lo with
  | RVal l => match eval_cexp s env hi with
              | RVal h => ir_exists (fun i => eval_cexp s (i :: env) body) l (q_count l h)
              | r => r end
  | r => r end.
Proof.
  intros; simpl. destruct (eval_cexp s env lo) as [l| |]; try reflexivity.
  destruct (eval_cexp s env hi) as [h| |]; try reflexivity.
  generalize (q_count l h) as k; intros k; generalize l as i; induction k as [|k IH]; intros i;
    simpl; [reflexivity|].
  destruct (eval_cexp s (i :: env) body) as [v| |]; try reflexivity.
  destruct (Z.eqb v 0); [apply IH | reflexivity].
Qed.

(** ------------------------------------------------------------------------- *)
(** Section 2: The verified translation                                       *)
(** ------------------------------------------------------------------------- *)

(** RTE guard of a binary operator ([rte_analysis.ml] + [translate_rtes]). *)
Definition binop_guard (op : binop) (e1 e2 : cexp) : cexp :=
  match op with
  | ODiv | OMod => EGuard (ECmp RNe e2 (EConst 0)) (EBin op e1 e2)
  | OShl | OShr => EGuard (ECmp RGe e2 (EConst 0)) (EBin op e1 e2)
  | _ => EBin op e1 e2
  end.

Definition deref_guard (x : nat) (esz : Z) : cexp :=
  EAndThen (ECmp RLt (EConst 0) (EConst esz)) (EMem MValidRead x esz (EConst 0) (EConst 0)).

Fixpoint tr_term (t : term) : cexp :=
  match t with
  | TInt z => EConst z
  | TVar x => EVar x
  | TBound i => EBound i
  | TNeg t1 => ENeg (tr_term t1)
  | TBin op t1 t2 => binop_guard op (tr_term t1) (tr_term t2)
  | TDeref x esz => EGuard (deref_guard x esz) (ELoad (EPtr x) esz)
  | TIf c t1 t2 => ECond (tr_pred c) (tr_term t1) (tr_term t2)
  | TLet t1 t2 => ELet (tr_term t1) (tr_term t2)
  end
with tr_pred (p : pred) : cexp :=
  match p with
  | PTrue => EConst 1
  | PFalse => EConst 0
  | PRel r t1 t2 => ECmp r (tr_term t1) (tr_term t2)
  | PNot p1 => ENot (tr_pred p1)
  | PAnd p1 p2 => EAndThen (tr_pred p1) (tr_pred p2)
  | POr p1 p2 => EOrElse (tr_pred p1) (tr_pred p2)
  | PImpl p1 p2 => EOrElse (ENot (tr_pred p1)) (tr_pred p2)
  | PForall lo hi body => EForall (tr_term lo) (tr_term hi) (tr_pred body)
  | PExists lo hi body => EExists (tr_term lo) (tr_term hi) (tr_pred body)
  | PValid x esz lo hi => EMem MValid x esz (tr_term lo) (tr_term hi)
  | PValidRead x esz lo hi => EMem MValidRead x esz (tr_term lo) (tr_term hi)
  | PInitialized x esz lo hi => EMem MInit x esz (tr_term lo) (tr_term hi)
  | PSeparated x esz1 y esz2 => ESep x esz1 y esz2
  end.

Definition lift_t (o : option Z) : res := match o with Some v => RVal v | None => RAbort end.
Definition lift_p (o : option bool) : res := match o with Some b => RVal (b2z b) | None => RAbort end.

Scheme term_mind := Induction for term Sort Prop
with pred_mind := Induction for pred Sort Prop.
Combined Scheme term_pred_mind from term_mind, pred_mind.

Lemma truthy_b2z : forall b, truthy (b2z b) = b2z b.
Proof. destruct b; reflexivity. Qed.

Lemma b2z_eqb0 : forall b, Z.eqb (b2z b) 0 = negb b.
Proof. destruct b; reflexivity. Qed.

Lemma deref_guard_eval : forall s env x esz,
  eval_cexp s env (deref_guard x esz) =
  RVal (b2z ((0 <? esz) && sem_valid_read (st_mem s) (st_ptr s x) esz)).
Proof.
  intros s env x esz; unfold deref_guard; simpl.
  destruct (Z.ltb_spec 0 esz) as [H|H]; simpl.
  - unfold mem_query.
    match goal with |- context [rac_valid_read _ ?a ?n] =>
      replace a with (st_ptr s x) by lia; replace n with esz by lia end.
    rewrite rac_valid_read_correct, truthy_b2z. reflexivity.
  - reflexivity.
Qed.

Lemma ir_forall_correct : forall (f : Z -> res) (g : Z -> option bool) i k,
  (forall j, f j = lift_p (g j)) -> ir_forall f i k = lift_p (forall_iter g i k).
Proof.
  intros f g i k Hfg; revert i; induction k as [|k IH]; intros i; simpl; [reflexivity|].
  rewrite Hfg. destruct (g i) as [[|]|]; simpl; [apply IH | reflexivity | reflexivity].
Qed.

Lemma ir_exists_correct : forall (f : Z -> res) (g : Z -> option bool) i k,
  (forall j, f j = lift_p (g j)) -> ir_exists f i k = lift_p (exists_iter g i k).
Proof.
  intros f g i k Hfg; revert i; induction k as [|k IH]; intros i; simpl; [reflexivity|].
  rewrite Hfg. destruct (g i) as [[|]|]; simpl; [reflexivity | apply IH | reflexivity].
Qed.

Theorem tr_correct : forall s,
  (forall t env, eval_cexp s env (tr_term t) = lift_t (eval_term s env t)) /\
  (forall p env, eval_cexp s env (tr_pred p) = lift_p (eval_pred s env p)).
Proof.
  intros s.
  apply (term_pred_mind
    (fun t => forall env, eval_cexp s env (tr_term t) = lift_t (eval_term s env t))
    (fun p => forall env, eval_cexp s env (tr_pred p) = lift_p (eval_pred s env p))).
  (* TInt *)
  - intros z env; reflexivity.
  (* TVar *)
  - intros x env; reflexivity.
  (* TBound *)
  - intros i env; simpl. destruct (nth_error env i); reflexivity.
  (* TNeg *)
  - intros t IH env; simpl; rewrite IH. destruct (eval_term s env t); reflexivity.
  (* TBin *)
  - intros op t1 IH1 t2 IH2 env; simpl.
    destruct op; simpl; rewrite ?IH1, ?IH2;
      destruct (eval_term s env t1) as [a|]; simpl; try reflexivity;
      destruct (eval_term s env t2) as [b|]; simpl; try reflexivity;
      try (destruct (Z.eqb_spec b 0); simpl; reflexivity);
      try (destruct (Z.ltb_spec b 0); destruct (Z.leb_spec 0 b); simpl; try lia; reflexivity).
  (* TDeref *)
  - intros x esz env; cbn [tr_term eval_cexp]. rewrite deref_guard_eval. simpl.
    destruct (Z.ltb_spec 0 esz); simpl;
      destruct (sem_valid_read (st_mem s) (st_ptr s x) esz); simpl; reflexivity.
  (* TIf *)
  - intros c IHc t1 IH1 t2 IH2 env; simpl. rewrite IHc.
    destruct (eval_pred s env c) as [[|]|]; simpl; [apply IH1 | apply IH2 | reflexivity].
  (* TLet *)
  - intros t1 IH1 t2 IH2 env; simpl. rewrite IH1.
    destruct (eval_term s env t1); simpl; [apply IH2 | reflexivity].
  (* PTrue, PFalse *)
  - intros env; reflexivity.
  - intros env; reflexivity.
  (* PRel *)
  - intros r t1 IH1 t2 IH2 env; simpl; rewrite IH1, IH2.
    destruct (eval_term s env t1); simpl; [|reflexivity].
    destruct (eval_term s env t2); reflexivity.
  (* PNot *)
  - intros p IH env; simpl; rewrite IH. destruct (eval_pred s env p) as [[|]|]; reflexivity.
  (* PAnd *)
  - intros p IHp q IHq env; simpl; rewrite IHp.
    destruct (eval_pred s env p) as [[|]|]; simpl; try reflexivity.
    rewrite IHq. destruct (eval_pred s env q) as [[|]|]; reflexivity.
  (* POr *)
  - intros p IHp q IHq env; simpl; rewrite IHp.
    destruct (eval_pred s env p) as [[|]|]; simpl; try reflexivity.
    rewrite IHq. destruct (eval_pred s env q) as [[|]|]; reflexivity.
  (* PImpl *)
  - intros p IHp q IHq env; simpl; rewrite IHp.
    destruct (eval_pred s env p) as [[|]|]; simpl; try reflexivity.
    rewrite IHq. destruct (eval_pred s env q) as [[|]|]; reflexivity.
  (* PForall *)
  - intros lo IHlo hi IHhi body IHb env. cbn [tr_pred].
    rewrite eval_cexp_forall, eval_pred_forall, IHlo, IHhi.
    destruct (eval_term s env lo) as [l|]; simpl; [|reflexivity].
    destruct (eval_term s env hi) as [h|]; simpl; [|reflexivity].
    apply ir_forall_correct. intros j; apply IHb.
  (* PExists *)
  - intros lo IHlo hi IHhi body IHb env. cbn [tr_pred].
    rewrite eval_cexp_exists, eval_pred_exists, IHlo, IHhi.
    destruct (eval_term s env lo) as [l|]; simpl; [|reflexivity].
    destruct (eval_term s env hi) as [h|]; simpl; [|reflexivity].
    apply ir_exists_correct. intros j; apply IHb.
  (* PValid *)
  - intros x esz lo IHlo hi IHhi env; simpl; rewrite IHlo, IHhi.
    destruct (eval_term s env lo); simpl; [|reflexivity].
    destruct (eval_term s env hi); simpl; [|reflexivity].
    rewrite rac_valid_correct; reflexivity.
  (* PValidRead *)
  - intros x esz lo IHlo hi IHhi env; simpl; rewrite IHlo, IHhi.
    destruct (eval_term s env lo); simpl; [|reflexivity].
    destruct (eval_term s env hi); simpl; [|reflexivity].
    rewrite rac_valid_read_correct; reflexivity.
  (* PInitialized *)
  - intros x esz lo IHlo hi IHhi env; simpl; rewrite IHlo, IHhi.
    destruct (eval_term s env lo); simpl; [|reflexivity].
    destruct (eval_term s env hi); simpl; [|reflexivity].
    rewrite rac_initialized_correct; reflexivity.
  (* PSeparated *)
  - intros x esz1 y esz2 env; reflexivity.
Qed.

Theorem tr_term_correct : forall s env t, eval_cexp s env (tr_term t) = lift_t (eval_term s env t).
Proof. intros s env t; apply (proj1 (tr_correct s)). Qed.

Theorem tr_pred_correct : forall s env p, eval_cexp s env (tr_pred p) = lift_p (eval_pred s env p).
Proof. intros s env p; apply (proj2 (tr_correct s)). Qed.

(** ------------------------------------------------------------------------- *)
(** Section 3: Executing a runtime assertion check                            *)
(** ------------------------------------------------------------------------- *)

Inductive outcome : Type := ONormal | OAbort | OUB.

Definition outcome_eqb (a b : outcome) : bool :=
  match a, b with
  | ONormal, ONormal | OAbort, OAbort | OUB, OUB => true
  | _, _ => false
  end.

(** [__e_acsl_assert(e, data)]: registered values are evaluated first (for the
    failure report), then the check. *)
Definition run_regs (s : state) (regs : list cexp) : bool :=
  forallb (fun e => match eval_cexp s [] e with RUB => false | _ => true end) regs.

Definition run_check (s : state) (regs : list cexp) (e : cexp) : outcome :=
  if run_regs s regs then
    match eval_cexp s [] e with
    | RVal v => if Z.eqb v 0 then OAbort else ONormal
    | RAbort => OAbort
    | RUB => OUB
    end
  else OUB.

(** Verified value registration: every dereference is registered through a
    validity guard and never aborts or reads an invalid location. *)
Definition reg_deref (x : nat) (esz : Z) : cexp :=
  ECond (deref_guard x esz) (ELoad (EPtr x) esz) (EConst 0).

Fixpoint regs_term (t : term) : list cexp :=
  match t with
  | TInt _ | TBound _ => []
  | TVar x => [EVar x]
  | TNeg t1 => regs_term t1
  | TBin _ t1 t2 => regs_term t1 ++ regs_term t2
  | TDeref x esz => [reg_deref x esz]
  | TIf c t1 t2 => regs_pred c ++ regs_term t1 ++ regs_term t2
  | TLet t1 _ => regs_term t1
  end
with regs_pred (p : pred) : list cexp :=
  match p with
  | PTrue | PFalse | PSeparated _ _ _ _ => []
  | PRel _ t1 t2 => regs_term t1 ++ regs_term t2
  | PNot p1 => regs_pred p1
  | PAnd p1 p2 | POr p1 p2 | PImpl p1 p2 => regs_pred p1 ++ regs_pred p2
  | PForall _ _ _ | PExists _ _ _ => []
  | PValid _ _ lo hi | PValidRead _ _ lo hi | PInitialized _ _ lo hi =>
      regs_term lo ++ regs_term hi
  end.

Definition rac (p : pred) : list cexp * cexp := (regs_pred p, tr_pred p).

Definition rac_exec (s : state) (p : pred) : outcome :=
  let '(regs, e) := rac p in run_check s regs e.

Lemma reg_deref_defined : forall s x esz, eval_cexp s [] (reg_deref x esz) <> RUB.
Proof.
  intros s x esz; unfold reg_deref. cbn [eval_cexp]. rewrite deref_guard_eval.
  destruct ((0 <? esz) && sem_valid_read (st_mem s) (st_ptr s x) esz) eqn:E; simpl; [|discriminate].
  apply andb_prop in E as [E1 E2]. rewrite E2, E1; simpl. discriminate.
Qed.

Lemma regs_defined : forall s,
  (forall t, Forall (fun e => eval_cexp s [] e <> RUB) (regs_term t)) /\
  (forall p, Forall (fun e => eval_cexp s [] e <> RUB) (regs_pred p)).
Proof.
  intros s.
  apply (term_pred_mind
    (fun t => Forall (fun e => eval_cexp s [] e <> RUB) (regs_term t))
    (fun p => Forall (fun e => eval_cexp s [] e <> RUB) (regs_pred p))).
  all: intros; cbn [regs_term regs_pred];
    repeat (apply (proj2 (Forall_app _ _ _)); split);
    try assumption;
    try (constructor; [discriminate | constructor]);
    try (constructor; [apply reg_deref_defined | constructor]);
    try constructor.
Qed.

Lemma run_regs_true : forall s regs,
  Forall (fun e => eval_cexp s [] e <> RUB) regs -> run_regs s regs = true.
Proof.
  intros s regs H; unfold run_regs. apply forallb_forall. intros e Hin.
  rewrite Forall_forall in H. specialize (H e Hin).
  destruct (eval_cexp s [] e); [reflexivity | reflexivity | contradiction].
Qed.

Lemma rac_exec_eq : forall s p,
  rac_exec s p =
  match eval_pred s [] p with
  | Some true => ONormal
  | Some false => OAbort
  | None => OAbort
  end.
Proof.
  intros s p; unfold rac_exec, rac, run_check.
  rewrite run_regs_true by apply (proj2 (regs_defined s)).
  rewrite tr_pred_correct. destruct (eval_pred s [] p) as [[|]|]; reflexivity.
Qed.

Theorem rac_sound : forall s p, rac_exec s p = ONormal -> eval_pred s [] p = Some true.
Proof.
  intros s p H; rewrite rac_exec_eq in H. destruct (eval_pred s [] p) as [[|]|]; congruence.
Qed.

Theorem rac_complete : forall s p, eval_pred s [] p = Some false -> rac_exec s p = OAbort.
Proof. intros s p H; rewrite rac_exec_eq, H; reflexivity. Qed.

Theorem rac_no_false_alarm : forall s p, eval_pred s [] p = Some true -> rac_exec s p = ONormal.
Proof. intros s p H; rewrite rac_exec_eq, H; reflexivity. Qed.

Theorem rac_undefined_aborts : forall s p, eval_pred s [] p = None -> rac_exec s p = OAbort.
Proof. intros s p H; rewrite rac_exec_eq, H; reflexivity. Qed.

Theorem rac_no_ub : forall s p, rac_exec s p <> OUB.
Proof. intros s p; rewrite rac_exec_eq. destruct (eval_pred s [] p) as [[|]|]; discriminate. Qed.

Theorem rac_regs_no_ub : forall s p, run_regs s (regs_pred p) = true.
Proof. intros s p; apply run_regs_true, (proj2 (regs_defined s)). Qed.

Theorem tr_term_never_ub : forall s env t, eval_cexp s env (tr_term t) <> RUB.
Proof. intros s env t; rewrite tr_term_correct; destruct (eval_term s env t); discriminate. Qed.

(** ------------------------------------------------------------------------- *)
(** Section 4: Upstream models of the live defects                            *)
(** ------------------------------------------------------------------------- *)

(** (a) [translate_terms.ml:829-850]: the branches of a conditional term are
    translated with the enclosing assertion data, so a dereference inside a
    branch is registered as a raw load evaluated before the check, outside
    the guard ([__e_acsl_assert_register_int(&data, "*p", 0, *p)]). *)
Fixpoint regs_term_upstream (guarded : bool) (t : term) : list cexp :=
  match t with
  | TInt _ | TBound _ => []
  | TVar x => [EVar x]
  | TNeg t1 => regs_term_upstream guarded t1
  | TBin _ t1 t2 => regs_term_upstream guarded t1 ++ regs_term_upstream guarded t2
  | TDeref x esz => if guarded then [ELoad (EPtr x) esz] else [reg_deref x esz]
  | TIf c t1 t2 => regs_pred c ++ regs_term_upstream true t1 ++ regs_term_upstream true t2
  | TLet t1 _ => regs_term_upstream guarded t1
  end.

Definition regs_pred_upstream (p : pred) : list cexp :=
  match p with
  | PRel _ t1 t2 => regs_term_upstream false t1 ++ regs_term_upstream false t2
  | _ => regs_pred p
  end.

Definition rac_exec_regs_upstream (s : state) (p : pred) : outcome :=
  run_check s (regs_pred_upstream p) (tr_pred p).

(** (b) [loops.ml:329-346]: the quantifier guard reuses the stale type of the
    upper bound; when it differs from the counter type the bound is a C value
    used as an [mpz_t]. *)
Definition tr_forall_upstream (binder : option (Z * bool)) (li hi_ : itv) (lo hi : term) (body : pred) : cexp :=
  let '(cnt, bnd) := quantif_guard_types_upstream binder li hi_ in
  EForall (tr_term lo) (if operand_ok cnt bnd then tr_term hi else EMix (tr_term hi)) (tr_pred body).

Definition tr_forall_typed (binder : option (Z * bool)) (li hi_ : itv) (lo hi : term) (body : pred) : cexp :=
  let '(cnt, bnd) := quantif_guard_types binder li hi_ in
  EForall (tr_term lo) (if operand_ok cnt bnd then tr_term hi else EMix (tr_term hi)) (tr_pred body).

Theorem tr_forall_typed_correct : forall binder li hi_ lo hi body,
  tr_forall_typed binder li hi_ lo hi body = tr_pred (PForall lo hi body).
Proof.
  intros; unfold tr_forall_typed, quantif_guard_types. rewrite operand_ok_refl. reflexivity.
Qed.

(** (c) [memory_translate.ml:219-227]: only [n1] is cloned for retyping; [n2]
    keeps its own C type inside the GMP size computation. *)
Definition tr_mem_upstream (k : memkind) (x : nat) (esz : Z) (n1i n2i : itv) (lo hi : term) : cexp :=
  let '(ctx, _, t2) := range_size_types_upstream esz n1i n2i in
  EMem k x esz (tr_term lo) (if operand_ok ctx t2 then tr_term hi else EMix (tr_term hi)).

Definition tr_mem_typed (k : memkind) (x : nat) (esz : Z) (n1i n2i : itv) (lo hi : term) : cexp :=
  let '(ctx, _, t2) := range_size_types esz n1i n2i in
  EMem k x esz (tr_term lo) (if operand_ok ctx t2 then tr_term hi else EMix (tr_term hi)).

Theorem tr_mem_typed_correct : forall x esz n1i n2i lo hi,
  tr_mem_typed MValid x esz n1i n2i lo hi = tr_pred (PValid x esz lo hi).
Proof.
  intros; unfold tr_mem_typed, range_size_types. rewrite operand_ok_refl. reflexivity.
Qed.

(** (d) Upstream runtime [eacsl_initialized] behind [\initialized]. *)
Fixpoint tr_pred_init_upstream (p : pred) : cexp :=
  match p with
  | PInitialized x esz lo hi => EMem MInitUpstream x esz (tr_term lo) (tr_term hi)
  | PNot p1 => ENot (tr_pred_init_upstream p1)
  | PAnd p1 p2 => EAndThen (tr_pred_init_upstream p1) (tr_pred_init_upstream p2)
  | POr p1 p2 => EOrElse (tr_pred_init_upstream p1) (tr_pred_init_upstream p2)
  | PImpl p1 p2 => EOrElse (ENot (tr_pred_init_upstream p1)) (tr_pred_init_upstream p2)
  | _ => tr_pred p
  end.

Definition rac_exec_init_upstream (s : state) (p : pred) : outcome :=
  run_check s (regs_pred p) (tr_pred_init_upstream p).

(** (e) [gmp.ml:100-112] ([Gmp.init_set]): a 64-bit unsigned C value is
    imported into an [mpz_t] through its address ([__gmpz_import(.., &lv)]),
    which is impossible for a bit-field lvalue ([Cil.mkAddrOf] raises
    "Taking the address of a bitfield"). *)
Inductive lval_kind : Type := LvVar | LvField | LvBitfield.

Inductive gmp_init_code : Type := InitSetSi | InitSetUi | ImportFromAddress | ImportFromTemp.

Definition gmp_init_strategy (ty : cty) : gmp_init_code :=
  match ty with
  | CInt 64 false => ImportFromAddress
  | CInt _ false => InitSetUi
  | _ => InitSetSi
  end.

Definition gmp_init_upstream (lk : lval_kind) (ty : cty) : option gmp_init_code :=
  match gmp_init_strategy ty, lk with
  | ImportFromAddress, LvBitfield => None
  | c, _ => Some c
  end.

Definition gmp_init_verified (lk : lval_kind) (ty : cty) : option gmp_init_code :=
  match gmp_init_strategy ty, lk with
  | ImportFromAddress, LvBitfield => Some ImportFromTemp
  | c, _ => Some c
  end.

Theorem gmp_init_verified_total : forall lk ty, gmp_init_verified lk ty <> None.
Proof.
  intros lk ty; unfold gmp_init_verified. destruct (gmp_init_strategy ty), lk; discriminate.
Qed.

Theorem gmp_init_verified_agrees : forall lk ty,
  lk <> LvBitfield -> gmp_init_verified lk ty = gmp_init_upstream lk ty.
Proof.
  intros lk ty H; unfold gmp_init_verified, gmp_init_upstream.
  destruct (gmp_init_strategy ty), lk; try reflexivity; contradiction.
Qed.

(** (f) [bound_variables.ml:578-604] ([visit_quantif_relations]): for
    [\exists i; lo <= i <= hi && c1 && ... && cn] (left-associated), the
    goal found while visiting the left operand of a conjunction is discarded
    and only the rightmost conjunct [cn] is kept as the goal; [c1 .. c(n-1)]
    are silently dropped. *)
Fixpoint conj_left (acc : pred) (cs : list pred) : pred :=
  match cs with
  | [] => acc
  | c :: cs' => conj_left (PAnd acc c) cs'
  end.

(** ACSL meaning of the conjuncts following the bounds. *)
Definition exists_body (cs : list pred) : pred :=
  match cs with
  | [] => PTrue
  | c :: cs' => conj_left c cs'
  end.

Definition exists_goal (cs : list pred) : pred := exists_body cs.

Definition exists_goal_upstream (cs : list pred) : pred := last cs PTrue.

Definition tr_exists_conj (lo hi : term) (cs : list pred) : cexp :=
  EExists (tr_term lo) (tr_term hi) (tr_pred (exists_goal cs)).

Definition tr_exists_conj_upstream (lo hi : term) (cs : list pred) : cexp :=
  EExists (tr_term lo) (tr_term hi) (tr_pred (exists_goal_upstream cs)).

Theorem exists_goal_correct : forall s env lo hi cs,
  eval_cexp s env (tr_exists_conj lo hi cs) = lift_p (eval_pred s env (PExists lo hi (exists_body cs))).
Proof. intros s env lo hi cs. exact (tr_pred_correct s env (PExists lo hi (exists_body cs))). Qed.

Theorem exists_goal_single_conjunct : forall c, exists_goal_upstream [c] = exists_goal [c].
Proof. reflexivity. Qed.
