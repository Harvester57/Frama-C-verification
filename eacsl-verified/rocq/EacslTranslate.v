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

    Main theorems (verified translation [tr_pred] and typed [tr_pred_typed]):
    - [tr_typed_correct] / [tr_term_typed_no_overflow]: [type_of_term] drives
      machine-width ([AMMachine]) vs. GMP ([AMGmpz]) arithmetic nodes in [cexp]
      and guarantees overflow-free evaluation matching [machine_eval];
    - [rac_sound] / [rac_typed_sound]: a passing check certifies the predicate;
    - [rac_complete] / [rac_typed_complete]: a false predicate aborts;
    - [rac_no_false_alarm] / [rac_typed_no_false_alarm]: a true predicate passes;
    - [rac_no_ub] / [rac_typed_no_ub]: instrumentation never has UB, also with
      value registration ([rac_regs_no_ub]). *)

From Stdlib Require Import ZArith Bool List Lia.
From EacslVerified Require Import EacslTypes EacslTyping EacslMemory.
Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** Section 1: The instrumented IR                                            *)
(** ------------------------------------------------------------------------- *)

Inductive memkind : Type := MValid | MValidRead | MInit | MInitUpstream.

(** Arithmetic execution mode selected by [EacslTyping.type_of_term]:
    fixed-width C machine integer (where signed overflow and signed
    [MIN / -1], [MIN % -1] are undefined behavior) or arbitrary-precision
    GMP ([__gmpz_*]). *)
Inductive arith_mode : Type :=
| AMMachine (bits : Z) (signed : bool)
| AMGmpz.

Inductive cexp : Type :=
| EConst (z : Z)
| EVar (x : nat)
| EBound (i : nat)
| EPtr (x : nat)
| ELoad (a : cexp) (esz : Z)
| EMCast (bits : Z) (signed : bool) (e : cexp)
| ENeg (am : arith_mode) (e : cexp)
| EBin (am : arith_mode) (op : binop) (e1 e2 : cexp)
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

(** Machine-width result conversion: signed out-of-range is C99 undefined
    behavior ([RUB]); unsigned wraps modulo [2^bits]. *)
Definition eval_machine_val (bits : Z) (signed : bool) (v : Z) : res :=
  if signed && negb (in_cint bits true v) then RUB
  else RVal (wrap bits signed v).

Lemma eval_machine_val_in_cint : forall bits signed v,
  1 <= bits -> in_cint bits signed v = true ->
  eval_machine_val bits signed v = RVal v.
Proof.
  intros bits signed v Hb Hin. unfold eval_machine_val.
  destruct signed; [rewrite Hin|]; cbn [andb negb];
    rewrite (proj2 (wrap_in_range _ _ _ Hb) Hin); reflexivity.
Qed.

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
      | RVal ad => if sem_valid_read (st_mem s) ad esz && (0 <? esz) then RVal (st_load s ad esz) else RUB
      | r => r
      end
  | EMCast bits signed e1 =>
      match eval_cexp s env e1 with RVal v => eval_machine_val bits signed v | r => r end
  | ENeg am e1 =>
      match eval_cexp s env e1 with
      | RVal v => match am with AMGmpz => RVal (- v) | AMMachine bits sg => eval_machine_val bits sg (- v) end
      | r => r
      end
  | EBin am op e1 e2 =>
      match eval_cexp s env e1 with
      | RVal a =>
          match eval_cexp s env e2 with
          | RVal b =>
              match am with
              | AMGmpz => match eval_binop op a b with Some v => RVal v | None => RUB end
              | AMMachine bits sg =>
                  if c_div_overflow bits sg op a b then RUB
                  else match eval_binop op a b with Some v => eval_machine_val bits sg v | None => RUB end
              end
          | r => r
          end
      | r => r
      end
  | ECmp r e1 e2 =>
      match eval_cexp s env e1 with
      | RVal a => match eval_cexp s env e2 with RVal b => RVal (b2z (eval_rel r a b)) | x => x end
      | x => x
      end
  | ENot e1 => match eval_cexp s env e1 with RVal v => RVal (1 - truthy v) | r => r end
  | EAndThen e1 e2 =>
      match eval_cexp s env e1 with
      | RVal v => if Z.eqb v 0 then RVal 0 else match eval_cexp s env e2 with RVal w => RVal (truthy w) | r => r end
      | r => r
      end
  | EOrElse e1 e2 =>
      match eval_cexp s env e1 with
      | RVal v => if Z.eqb v 0 then match eval_cexp s env e2 with RVal w => RVal (truthy w) | r => r end else RVal 1
      | r => r
      end
  | ECond c e1 e2 =>
      match eval_cexp s env c with RVal v => if Z.eqb v 0 then eval_cexp s env e2 else eval_cexp s env e1 | r => r end
  | ELet e1 e2 => match eval_cexp s env e1 with RVal v => eval_cexp s (v :: env) e2 | r => r end
  | EGuard g e1 => match eval_cexp s env g with RVal v => if Z.eqb v 0 then RAbort else eval_cexp s env e1 | r => r end
  | EForall lo hi body =>
      match eval_cexp s env lo with
      | RVal l => match eval_cexp s env hi with
                  | RVal h => (fix go (i : Z) (k : nat) {struct k} : res :=
                      match k with
                      | O => RVal 1
                      | S k' => match eval_cexp s (i :: env) body with
                                | RVal v => if Z.eqb v 0 then RVal 0 else go (i + 1) k'
                                | r => r end
                      end) l (q_count l h)
                  | r => r end
      | r => r end
  | EExists lo hi body =>
      match eval_cexp s env lo with
      | RVal l => match eval_cexp s env hi with
                  | RVal h => (fix go (i : Z) (k : nat) {struct k} : res :=
                      match k with
                      | O => RVal 0
                      | S k' => match eval_cexp s (i :: env) body with
                                | RVal v => if Z.eqb v 0 then go (i + 1) k' else RVal 1
                                | r => r end
                      end) l (q_count l h)
                  | r => r end
      | r => r end
  | EMem k x esz lo hi =>
      match eval_cexp s env lo with
      | RVal l => match eval_cexp s env hi with
                  | RVal h => RVal (b2z (mem_query k (st_mem s) (st_ptr s x + esz * l) (esz * (h - l + 1))))
                  | r => r end
      | r => r end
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
  intros; simpl; destruct (eval_cexp s env lo) as [l| |]; try reflexivity;
    destruct (eval_cexp s env hi) as [h| |]; try reflexivity.
  generalize (q_count l h) as k; intros k; generalize l as i; induction k as [|k IH]; intros i; simpl; [reflexivity|].
  destruct (eval_cexp s (i :: env) body) as [v| |]; try reflexivity; destruct (Z.eqb v 0); [reflexivity | apply IH].
Qed.

Lemma eval_cexp_exists : forall s env lo hi body,
  eval_cexp s env (EExists lo hi body) =
  match eval_cexp s env lo with
  | RVal l => match eval_cexp s env hi with
              | RVal h => ir_exists (fun i => eval_cexp s (i :: env) body) l (q_count l h)
              | r => r end
  | r => r end.
Proof.
  intros; simpl; destruct (eval_cexp s env lo) as [l| |]; try reflexivity;
    destruct (eval_cexp s env hi) as [h| |]; try reflexivity.
  generalize (q_count l h) as k; intros k; generalize l as i; induction k as [|k IH]; intros i; simpl; [reflexivity|].
  destruct (eval_cexp s (i :: env) body) as [v| |]; try reflexivity; destruct (Z.eqb v 0); [apply IH | reflexivity].
Qed.

(** ------------------------------------------------------------------------- *)
(** Section 2: The verified translation                                       *)
(** ------------------------------------------------------------------------- *)

(** RTE guard of a binary operator ([rte_analysis.ml] + [translate_rtes]). *)
Definition binop_guard (am : arith_mode) (op : binop) (e1 e2 : cexp) : cexp :=
  match op with
  | ODiv | OMod => EGuard (ECmp RNe e2 (EConst 0)) (EBin am op e1 e2)
  | OShl | OShr => EGuard (ECmp RGe e2 (EConst 0)) (EBin am op e1 e2)
  | _ => EBin am op e1 e2
  end.

Definition deref_guard (x : nat) (esz : Z) : cexp :=
  EAndThen (ECmp RLt (EConst 0) (EConst esz)) (EMem MValidRead x esz (EConst 0) (EConst 0)).

Fixpoint tr_term (t : term) : cexp :=
  match t with
  | TInt z => EConst z
  | TVar x => EVar x
  | TBound i => EBound i
  | TNeg t1 => ENeg AMGmpz (tr_term t1)
  | TBin op t1 t2 => binop_guard AMGmpz op (tr_term t1) (tr_term t2)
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
  (forall j, i <= j < i + Z.of_nat k -> f j = lift_p (g j)) ->
  ir_forall f i k = lift_p (forall_iter g i k).
Proof.
  intros f g i k; revert i; induction k as [|k IH]; intros i Hfg; simpl; [reflexivity|].
  rewrite Hfg by lia.
  destruct (g i) as [[|]|]; simpl; [apply IH; intros j Hj; apply Hfg; lia | reflexivity | reflexivity].
Qed.

Lemma ir_exists_correct : forall (f : Z -> res) (g : Z -> option bool) i k,
  (forall j, i <= j < i + Z.of_nat k -> f j = lift_p (g j)) ->
  ir_exists f i k = lift_p (exists_iter g i k).
Proof.
  intros f g i k; revert i; induction k as [|k IH]; intros i Hfg; simpl; [reflexivity|].
  rewrite Hfg by lia.
  destruct (g i) as [[|]|]; simpl; [reflexivity | apply IH; intros j Hj; apply Hfg; lia | reflexivity].
Qed.

Lemma eval_binop_guard_gmp : forall s env op e1 e2 oa ob,
  eval_cexp s env e1 = lift_t oa -> eval_cexp s env e2 = lift_t ob ->
  eval_cexp s env (binop_guard AMGmpz op e1 e2) =
  lift_t (bind_opt oa (fun a => bind_opt ob (fun b => eval_binop op a b))).
Proof.
  intros s env op e1 e2 oa ob H1 H2.
  destruct op; simpl; rewrite ?H1, ?H2;
    destruct oa as [a|]; destruct ob as [b|]; simpl; try reflexivity;
    try (destruct (Z.eqb_spec b 0); simpl; reflexivity);
    try (destruct (Z.leb_spec 0 b); destruct (Z.ltb_spec b 0); simpl; try lia; reflexivity);
    try (destruct (0 <=? b); reflexivity).
Qed.

Theorem tr_correct : forall s,
  (forall t env, eval_cexp s env (tr_term t) = lift_t (eval_term s env t)) /\
  (forall p env, eval_cexp s env (tr_pred p) = lift_p (eval_pred s env p)).
Proof.
  intros s.
  apply (term_pred_mind
    (fun t => forall env, eval_cexp s env (tr_term t) = lift_t (eval_term s env t))
    (fun p => forall env, eval_cexp s env (tr_pred p) = lift_p (eval_pred s env p))).
  - intros z env; reflexivity.
  - intros x env; reflexivity.
  - intros i env; simpl; destruct (nth_error env i); reflexivity.
  - intros t IH env; simpl; rewrite IH; destruct (eval_term s env t); reflexivity.
  - intros op t1 IH1 t2 IH2 env; cbn [tr_term eval_term]; apply eval_binop_guard_gmp; auto.
  - intros x esz env; cbn [tr_term eval_cexp]; rewrite deref_guard_eval; simpl.
    destruct (Z.ltb_spec 0 esz); simpl; destruct (sem_valid_read (st_mem s) (st_ptr s x) esz); reflexivity.
  - intros c IHc t1 IH1 t2 IH2 env; simpl; rewrite IHc.
    destruct (eval_pred s env c) as [[|]|]; simpl; [apply IH1 | apply IH2 | reflexivity].
  - intros t1 IH1 t2 IH2 env; simpl; rewrite IH1; destruct (eval_term s env t1); simpl; [apply IH2 | reflexivity].
  - intros env; reflexivity.
  - intros env; reflexivity.
  - intros r t1 IH1 t2 IH2 env; simpl; rewrite IH1, IH2.
    destruct (eval_term s env t1); simpl; [destruct (eval_term s env t2)|]; reflexivity.
  - intros p IH env; simpl; rewrite IH; destruct (eval_pred s env p) as [[|]|]; reflexivity.
  - intros p IHp q IHq env; simpl; rewrite IHp; destruct (eval_pred s env p) as [[|]|]; simpl; try reflexivity;
      rewrite IHq; destruct (eval_pred s env q) as [[|]|]; reflexivity.
  - intros p IHp q IHq env; simpl; rewrite IHp; destruct (eval_pred s env p) as [[|]|]; simpl; try reflexivity;
      rewrite IHq; destruct (eval_pred s env q) as [[|]|]; reflexivity.
  - intros p IHp q IHq env; simpl; rewrite IHp; destruct (eval_pred s env p) as [[|]|]; simpl; try reflexivity;
      rewrite IHq; destruct (eval_pred s env q) as [[|]|]; reflexivity.
  - intros lo IHlo hi IHhi body IHb env; cbn [tr_pred]; rewrite eval_cexp_forall, eval_pred_forall, IHlo, IHhi.
    destruct (eval_term s env lo); simpl; [destruct (eval_term s env hi); simpl; [apply ir_forall_correct; intros j _; apply IHb|]|]; reflexivity.
  - intros lo IHlo hi IHhi body IHb env; cbn [tr_pred]; rewrite eval_cexp_exists, eval_pred_exists, IHlo, IHhi.
    destruct (eval_term s env lo); simpl; [destruct (eval_term s env hi); simpl; [apply ir_exists_correct; intros j _; apply IHb|]|]; reflexivity.
  - intros x esz lo IHlo hi IHhi env; simpl; rewrite IHlo, IHhi;
      destruct (eval_term s env lo); simpl; [destruct (eval_term s env hi); simpl; [rewrite rac_valid_correct|]|]; reflexivity.
  - intros x esz lo IHlo hi IHhi env; simpl; rewrite IHlo, IHhi;
      destruct (eval_term s env lo); simpl; [destruct (eval_term s env hi); simpl; [rewrite rac_valid_read_correct|]|]; reflexivity.
  - intros x esz lo IHlo hi IHhi env; simpl; rewrite IHlo, IHhi;
      destruct (eval_term s env lo); simpl; [destruct (eval_term s env hi); simpl; [rewrite rac_initialized_correct|]|]; reflexivity.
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
(** Section 3b: Typed RAC translation driven by [EacslTyping.type_of_term]    *)
(** ------------------------------------------------------------------------- *)

Definition arith_mode_of (c : cty) : arith_mode :=
  match c with
  | CInt bits signed => AMMachine bits signed
  | _ => AMGmpz
  end.

Definition mode_valid (te : tenv) (benv : list itv) (am : arith_mode) (t : term) : Prop :=
  match am with
  | AMMachine bits signed => 1 <= bits /\ fits_all te benv bits signed t = true
  | AMGmpz => True
  end.

Lemma mode_valid_type_of_term : forall te benv t,
  mode_valid te benv (arith_mode_of (type_of_term te benv t)) t.
Proof.
  intros te benv t. unfold type_of_term.
  destruct (fits_all te benv 32 true t) eqn:H32; simpl; [split; [lia | exact H32]|].
  destruct (fits_all te benv 64 true t) eqn:H64; simpl; [split; [lia | exact H64] | exact I].
Qed.

(** Typed translation: [type_of_term] selects [AMMachine 32 true] ([int]),
    [AMMachine 64 true] ([long]), or [AMGmpz] (GMP) for each term.  Inside a
    machine-typed term, every subterm executes in that fixed two's-complement
    width; inside a GMP-typed term, subterms that fit in a C integer still
    compile to machine arithmetic. *)
Fixpoint tr_term_mode (te : tenv) (benv : list itv) (am : arith_mode) (t : term) {struct t} : cexp :=
  let sub_mode (t' : term) : arith_mode :=
    match am with
    | AMMachine bits signed => AMMachine bits signed
    | AMGmpz => arith_mode_of (type_of_term te benv t')
    end in
  match t with
  | TInt z => match am with AMMachine b s => EMCast b s (EConst z) | AMGmpz => EConst z end
  | TVar x => match am with AMMachine b s => EMCast b s (EVar x) | AMGmpz => EVar x end
  | TBound i => match am with AMMachine b s => EMCast b s (EBound i) | AMGmpz => EBound i end
  | TNeg t1 => ENeg am (tr_term_mode te benv (sub_mode t1) t1)
  | TBin op t1 t2 =>
      binop_guard am op (tr_term_mode te benv (sub_mode t1) t1)
                        (tr_term_mode te benv (sub_mode t2) t2)
  | TDeref x esz =>
      let ld := ELoad (EPtr x) esz in
      EGuard (deref_guard x esz) (match am with AMMachine b s => EMCast b s ld | AMGmpz => ld end)
  | TIf c t1 t2 =>
      ECond (tr_pred_typed te benv c)
            (tr_term_mode te benv (sub_mode t1) t1)
            (tr_term_mode te benv (sub_mode t2) t2)
  | TLet t1 t2 =>
      let e1 := tr_term_mode te benv (sub_mode t1) t1 in
      match interval_of_term te benv t1 with
      | Some i1 =>
          let m2 := match am with
                    | AMMachine b s => AMMachine b s
                    | AMGmpz => arith_mode_of (type_of_term te (i1 :: benv) t2)
                    end in
          ELet e1 (tr_term_mode te (i1 :: benv) m2 t2)
      | None => ELet e1 (tr_term t2)
      end
  end
with tr_pred_typed (te : tenv) (benv : list itv) (p : pred) {struct p} : cexp :=
  let tr_t (t : term) : cexp := tr_term_mode te benv (arith_mode_of (type_of_term te benv t)) t in
  match p with
  | PTrue => EConst 1
  | PFalse => EConst 0
  | PRel r t1 t2 => ECmp r (tr_t t1) (tr_t t2)
  | PNot p1 => ENot (tr_pred_typed te benv p1)
  | PAnd p1 p2 => EAndThen (tr_pred_typed te benv p1) (tr_pred_typed te benv p2)
  | POr p1 p2 => EOrElse (tr_pred_typed te benv p1) (tr_pred_typed te benv p2)
  | PImpl p1 p2 => EOrElse (ENot (tr_pred_typed te benv p1)) (tr_pred_typed te benv p2)
  | PForall lo hi body =>
      let ebody :=
        match interval_of_term te benv lo, interval_of_term te benv hi with
        | Some il, Some ih => tr_pred_typed te (mk_itv (ilo il) (ihi ih) :: benv) body
        | _, _ => tr_pred body
        end in
      EForall (tr_t lo) (tr_t hi) ebody
  | PExists lo hi body =>
      let ebody :=
        match interval_of_term te benv lo, interval_of_term te benv hi with
        | Some il, Some ih => tr_pred_typed te (mk_itv (ilo il) (ihi ih) :: benv) body
        | _, _ => tr_pred body
        end in
      EExists (tr_t lo) (tr_t hi) ebody
  | PValid x esz lo hi => EMem MValid x esz (tr_t lo) (tr_t hi)
  | PValidRead x esz lo hi => EMem MValidRead x esz (tr_t lo) (tr_t hi)
  | PInitialized x esz lo hi => EMem MInit x esz (tr_t lo) (tr_t hi)
  | PSeparated x esz1 y esz2 => ESep x esz1 y esz2
  end.

Definition tr_term_typed (te : tenv) (benv : list itv) (t : term) : cexp :=
  tr_term_mode te benv (arith_mode_of (type_of_term te benv t)) t.

Definition rac_typed (te : tenv) (p : pred) : list cexp * cexp := (regs_pred p, tr_pred_typed te [] p).

Definition rac_exec_typed (te : tenv) (s : state) (p : pred) : outcome :=
  let '(regs, e) := rac_typed te p in run_check s regs e.

Lemma eval_machine_fits : forall te s benv env bits signed t i v,
  1 <= bits -> state_typed te s -> env_typed benv env ->
  interval_of_term te benv t = Some i -> fits i bits signed = true ->
  eval_term s env t = Some v ->
  eval_machine_val bits signed v = RVal v.
Proof.
  intros te s benv env bits signed t i v Hb Hs He Hi Hf Hv.
  apply eval_machine_val_in_cint; [exact Hb|].
  eapply fits_in_cint; [exact Hf | eapply interval_of_term_sound; eauto].
Qed.

Lemma eval_binop_guard_machine : forall s env bits sg op e1 e2 oa ob,
  1 <= bits ->
  eval_cexp s env e1 = lift_t oa -> eval_cexp s env e2 = lift_t ob ->
  (forall a b v, oa = Some a -> ob = Some b -> eval_binop op a b = Some v ->
     c_div_overflow bits sg op a b = false /\ in_cint bits sg v = true) ->
  eval_cexp s env (binop_guard (AMMachine bits sg) op e1 e2) =
  lift_t (bind_opt oa (fun a => bind_opt ob (fun b => eval_binop op a b))).
Proof.
  intros s env bits sg op e1 e2 oa ob Hb H1 H2 Hsafe;
  destruct op; simpl; rewrite ?H1, ?H2;
    destruct oa as [a|]; destruct ob as [b|]; simpl;
    try reflexivity; try (destruct (Z.eqb b 0); reflexivity); try (destruct (0 <=? b); reflexivity);
    try (destruct (Z.eqb_spec b 0) as [->|Hne]; simpl; [reflexivity|]);
    try (destruct (Z.leb_spec 0 b) as [Hge|Hlt]; destruct (Z.ltb_spec b 0) as [Hlt2|Hge2]; simpl; try lia; try reflexivity);
    match goal with
    | H : forall _ _ _, _ -> _ -> eval_binop ?op0 _ _ = _ -> _ |- context [eval_machine_val _ _ ?v] =>
        assert (Hev : eval_binop op0 a b = Some v) by
          (simpl; try (destruct (Z.eqb_spec b 0); [lia|]); try (destruct (Z.ltb_spec b 0); [lia|]); reflexivity);
        destruct (H a b v eq_refl eq_refl Hev) as [Hov Hin];
        rewrite Hov; try (destruct (Z.eqb_spec b 0); [lia|]); try (destruct (Z.ltb_spec b 0); [lia|]);
        apply eval_machine_val_in_cint; assumption
    end.
Qed.

Theorem tr_typed_correct : forall te s,
  state_typed te s ->
  (forall t benv env am, env_typed benv env -> mode_valid te benv am t ->
     eval_cexp s env (tr_term_mode te benv am t) = lift_t (eval_term s env t)) /\
  (forall p benv env, env_typed benv env ->
     eval_cexp s env (tr_pred_typed te benv p) = lift_p (eval_pred s env p)).
Proof.
  intros te s Hs.
  apply (term_pred_mind
    (fun t => forall benv env am, env_typed benv env -> mode_valid te benv am t ->
       eval_cexp s env (tr_term_mode te benv am t) = lift_t (eval_term s env t))
    (fun p => forall benv env, env_typed benv env ->
       eval_cexp s env (tr_pred_typed te benv p) = lift_p (eval_pred s env p))).
  - intros z benv env [bits sg|] He Hm; [|reflexivity].
    destruct Hm as [Hb Hf]; destruct (fits_all_interval _ _ _ _ _ Hf) as [i [Hi Hfi]].
    simpl; eapply eval_machine_fits; eauto; reflexivity.
  - intros x benv env [bits sg|] He Hm; [|reflexivity].
    destruct Hm as [Hb Hf]; destruct (fits_all_interval _ _ _ _ _ Hf) as [i [Hi Hfi]].
    simpl; eapply eval_machine_fits; eauto; reflexivity.
  - intros k benv env [bits sg|] He Hm; simpl; [|destruct (nth_error env k); reflexivity].
    destruct Hm as [Hb Hf]; destruct (fits_all_interval _ _ _ _ _ Hf) as [i [Hi Hfi]].
    destruct (nth_error env k) as [v|] eqn:Hk; [eapply eval_machine_fits; eauto | reflexivity].
  - intros t1 IH1 benv env [bits sg|] He Hm; simpl.
    + destruct Hm as [Hb Hf]; destruct (fits_all_interval _ _ _ _ _ Hf) as [i [Hi Hfi]].
      cbn [fits_all] in Hf; rewrite Hi in Hf; apply andb_prop in Hf as [_ Hf1].
      rewrite (IH1 benv env (AMMachine bits sg) He (conj Hb Hf1)).
      destruct (eval_term s env t1) as [v1|] eqn:Hv1; [simpl; eapply eval_machine_fits with (t := TNeg t1); eauto; simpl; rewrite Hv1; reflexivity | reflexivity].
    + rewrite (IH1 benv env _ He (mode_valid_type_of_term te benv t1)); destruct (eval_term s env t1); reflexivity.
  - intros op t1 IH1 t2 IH2 benv env [bits sg|] He Hm; cbn [tr_term_mode eval_term].
    + destruct Hm as [Hb Hf]; destruct (fits_all_interval _ _ _ _ _ Hf) as [i [Hi Hfi]].
      cbn [fits_all] in Hf; rewrite Hi in Hf; apply andb_prop in Hf as [_ Hf12]; apply andb_prop in Hf12 as [Hf1 Hf2].
      eapply eval_binop_guard_machine; [exact Hb | apply IH1; [exact He | split; assumption] | apply IH2; [exact He | split; assumption]|].
      intros a b v Ha Hbb Hv; split; [eapply no_c_div_overflow; eauto|].
      eapply fits_in_cint; [exact Hfi | eapply interval_of_term_sound with (t := TBin op t1 t2); eauto; simpl; rewrite Ha, Hbb; exact Hv].
    + apply eval_binop_guard_gmp; [apply IH1 | apply IH2]; try exact He; apply mode_valid_type_of_term.
  - intros x esz benv env [bits sg|] He Hm; cbn [tr_term_mode eval_cexp]; rewrite deref_guard_eval; simpl.
    + destruct Hm as [Hb Hf]; destruct (fits_all_interval _ _ _ _ _ Hf) as [i [Hi Hfi]].
      destruct (Z.ltb_spec 0 esz); simpl; destruct (sem_valid_read (st_mem s) (st_ptr s x) esz) eqn:Hvr; simpl; try reflexivity.
      eapply eval_machine_fits with (t := TDeref x esz); eauto; simpl; rewrite Hvr; destruct (Z.ltb_spec 0 esz); [reflexivity | lia].
    + destruct (Z.ltb_spec 0 esz); simpl; destruct (sem_valid_read (st_mem s) (st_ptr s x) esz); reflexivity.
  - intros c IHc t1 IH1 t2 IH2 benv env [bits sg|] He Hm; simpl; rewrite (IHc benv env He).
    + destruct Hm as [Hb Hf]; destruct (fits_all_interval _ _ _ _ _ Hf) as [i [Hi Hfi]].
      cbn [fits_all] in Hf; rewrite Hi in Hf; apply andb_prop in Hf as [_ Hf12]; apply andb_prop in Hf12 as [Hf1 Hf2].
      destruct (eval_pred s env c) as [[|]|]; simpl; [apply IH1 | apply IH2 | reflexivity]; try exact He; split; assumption.
    + destruct (eval_pred s env c) as [[|]|]; simpl; [apply IH1 | apply IH2 | reflexivity]; try exact He; apply mode_valid_type_of_term.
  - intros t1 IH1 t2 IH2 benv env [bits sg|] He Hm; simpl.
    + destruct Hm as [Hb Hf]; destruct (fits_all_interval _ _ _ _ _ Hf) as [i [Hi Hfi]].
      cbn [fits_all] in Hf; rewrite Hi in Hf; apply andb_prop in Hf as [_ Hf12]; apply andb_prop in Hf12 as [Hf1 Hf2].
      destruct (interval_of_term te benv t1) as [i1|] eqn:Hi1; [|discriminate]; simpl.
      rewrite (IH1 benv env (AMMachine bits sg) He (conj Hb Hf1)).
      destruct (eval_term s env t1) as [v1|] eqn:Hv1; [simpl | reflexivity].
      apply IH2; [constructor; [eapply interval_of_term_sound; eauto | exact He] | split; assumption].
    + destruct (interval_of_term te benv t1) as [i1|] eqn:Hi1; simpl;
        rewrite (IH1 benv env _ He (mode_valid_type_of_term te benv t1));
        destruct (eval_term s env t1) as [v1|] eqn:Hv1; simpl; try reflexivity;
        [apply IH2; [constructor; [eapply interval_of_term_sound; eauto | exact He] | apply mode_valid_type_of_term] | apply tr_term_correct].
  - intros benv env _; reflexivity.
  - intros benv env _; reflexivity.
  - intros r t1 IH1 t2 IH2 benv env He; simpl;
      rewrite (IH1 benv env _ He (mode_valid_type_of_term te benv t1)), (IH2 benv env _ He (mode_valid_type_of_term te benv t2));
      destruct (eval_term s env t1); simpl; [destruct (eval_term s env t2)|]; reflexivity.
  - intros p1 IH1 benv env He; simpl; rewrite (IH1 benv env He); destruct (eval_pred s env p1) as [[|]|]; reflexivity.
  - intros p1 IH1 p2 IH2 benv env He; simpl; rewrite (IH1 benv env He); destruct (eval_pred s env p1) as [[|]|]; simpl; try reflexivity;
      rewrite (IH2 benv env He); destruct (eval_pred s env p2) as [[|]|]; reflexivity.
  - intros p1 IH1 p2 IH2 benv env He; simpl; rewrite (IH1 benv env He); destruct (eval_pred s env p1) as [[|]|]; simpl; try reflexivity;
      rewrite (IH2 benv env He); destruct (eval_pred s env p2) as [[|]|]; reflexivity.
  - intros p1 IH1 p2 IH2 benv env He; simpl; rewrite (IH1 benv env He); destruct (eval_pred s env p1) as [[|]|]; simpl; try reflexivity;
      rewrite (IH2 benv env He); destruct (eval_pred s env p2) as [[|]|]; reflexivity.
  - intros lo IHlo hi IHhi body IHb benv env He; cbn [tr_pred_typed];
      rewrite eval_cexp_forall, eval_pred_forall, (IHlo benv env _ He (mode_valid_type_of_term te benv lo)), (IHhi benv env _ He (mode_valid_type_of_term te benv hi)).
    destruct (eval_term s env lo) as [l|] eqn:Hl; simpl; [destruct (eval_term s env hi) as [h|] eqn:Hh; simpl|]; try reflexivity.
    destruct (interval_of_term te benv lo) as [il|] eqn:Hil; [destruct (interval_of_term te benv hi) as [ih|] eqn:Hih|];
      [| apply ir_forall_correct; intros j _; apply tr_pred_correct | apply ir_forall_correct; intros j _; apply tr_pred_correct].
    apply ir_forall_correct; intros j Hj; apply IHb; constructor; [|exact He].
    pose proof (interval_of_term_sound _ _ _ _ _ _ _ Hs He Hil Hl); pose proof (interval_of_term_sound _ _ _ _ _ _ _ Hs He Hih Hh);
      unfold q_count, in_itv in *; simpl in *; lia.
  - intros lo IHlo hi IHhi body IHb benv env He; cbn [tr_pred_typed];
      rewrite eval_cexp_exists, eval_pred_exists, (IHlo benv env _ He (mode_valid_type_of_term te benv lo)), (IHhi benv env _ He (mode_valid_type_of_term te benv hi)).
    destruct (eval_term s env lo) as [l|] eqn:Hl; simpl; [destruct (eval_term s env hi) as [h|] eqn:Hh; simpl|]; try reflexivity.
    destruct (interval_of_term te benv lo) as [il|] eqn:Hil; [destruct (interval_of_term te benv hi) as [ih|] eqn:Hih|];
      [| apply ir_exists_correct; intros j _; apply tr_pred_correct | apply ir_exists_correct; intros j _; apply tr_pred_correct].
    apply ir_exists_correct; intros j Hj; apply IHb; constructor; [|exact He].
    pose proof (interval_of_term_sound _ _ _ _ _ _ _ Hs He Hil Hl); pose proof (interval_of_term_sound _ _ _ _ _ _ _ Hs He Hih Hh);
      unfold q_count, in_itv in *; simpl in *; lia.
  - intros x esz lo IHlo hi IHhi benv env He; simpl;
      rewrite (IHlo benv env _ He (mode_valid_type_of_term te benv lo)), (IHhi benv env _ He (mode_valid_type_of_term te benv hi));
      destruct (eval_term s env lo); simpl; [destruct (eval_term s env hi); simpl; [rewrite rac_valid_correct|]|]; reflexivity.
  - intros x esz lo IHlo hi IHhi benv env He; simpl;
      rewrite (IHlo benv env _ He (mode_valid_type_of_term te benv lo)), (IHhi benv env _ He (mode_valid_type_of_term te benv hi));
      destruct (eval_term s env lo); simpl; [destruct (eval_term s env hi); simpl; [rewrite rac_valid_read_correct|]|]; reflexivity.
  - intros x esz lo IHlo hi IHhi benv env He; simpl;
      rewrite (IHlo benv env _ He (mode_valid_type_of_term te benv lo)), (IHhi benv env _ He (mode_valid_type_of_term te benv hi));
      destruct (eval_term s env lo); simpl; [destruct (eval_term s env hi); simpl; [rewrite rac_initialized_correct|]|]; reflexivity.
  - intros x esz1 y esz2 benv env _; reflexivity.
Qed.

(** Direct link between [EacslTyping.type_of_term_no_overflow], [machine_eval],
    and the typed RAC IR [tr_term_typed]: whenever [type_of_term] selects a
    fixed-width C integer, the translated IR executes in that machine width
    without overflow and matches both [machine_eval] and [eval_term]. *)
Theorem tr_term_typed_no_overflow : forall te s benv env t bits signed v,
  state_typed te s -> env_typed benv env ->
  type_of_term te benv t = CInt bits signed ->
  eval_term s env t = Some v ->
  eval_cexp s env (tr_term_typed te benv t) = RVal v /\
  machine_eval bits signed s env t = Some v /\
  in_cint bits signed v = true.
Proof.
  intros te s benv env t bits signed v Hs He Hty Hv.
  destruct (type_of_term_no_overflow te s t benv env bits signed v Hs He Hty Hv) as [Hin Hme].
  split; [|split; assumption].
  unfold tr_term_typed.
  rewrite (proj1 (tr_typed_correct te s Hs) t benv env _ He (mode_valid_type_of_term te benv t)), Hv.
  reflexivity.
Qed.

Lemma rac_exec_typed_eq : forall te s p,
  state_typed te s ->
  rac_exec_typed te s p =
  match eval_pred s [] p with
  | Some true => ONormal
  | Some false => OAbort
  | None => OAbort
  end.
Proof.
  intros te s p Hs; unfold rac_exec_typed, rac_typed, run_check.
  rewrite run_regs_true by apply (proj2 (regs_defined s)).
  rewrite (proj2 (tr_typed_correct te s Hs) p [] [] ltac:(constructor)).
  destruct (eval_pred s [] p) as [[|]|]; reflexivity.
Qed.

Theorem rac_typed_sound : forall te s p,
  state_typed te s -> rac_exec_typed te s p = ONormal -> eval_pred s [] p = Some true.
Proof.
  intros te s p Hs H; rewrite (rac_exec_typed_eq te s p Hs) in H.
  destruct (eval_pred s [] p) as [[|]|]; congruence.
Qed.

Theorem rac_typed_complete : forall te s p,
  state_typed te s -> eval_pred s [] p = Some false -> rac_exec_typed te s p = OAbort.
Proof. intros te s p Hs H; rewrite (rac_exec_typed_eq te s p Hs), H; reflexivity. Qed.

Theorem rac_typed_no_false_alarm : forall te s p,
  state_typed te s -> eval_pred s [] p = Some true -> rac_exec_typed te s p = ONormal.
Proof. intros te s p Hs H; rewrite (rac_exec_typed_eq te s p Hs), H; reflexivity. Qed.

Theorem rac_typed_undefined_aborts : forall te s p,
  state_typed te s -> eval_pred s [] p = None -> rac_exec_typed te s p = OAbort.
Proof. intros te s p Hs H; rewrite (rac_exec_typed_eq te s p Hs), H; reflexivity. Qed.

Theorem rac_typed_no_ub : forall te s p, state_typed te s -> rac_exec_typed te s p <> OUB.
Proof.
  intros te s p Hs; rewrite (rac_exec_typed_eq te s p Hs).
  destruct (eval_pred s [] p) as [[|]|]; discriminate.
Qed.

(** Non-vacuity of machine-width overflow UB in [cexp]: forcing 32-bit signed
    arithmetic on [INT_MAX + 1] or [INT_MIN % -1] yields [RUB], whereas
    [tr_term_typed] promotes both to 64-bit [long] and evaluates cleanly. *)
Theorem machine_overflow_ub_vs_typed :
  let te := mk_tenv (fun _ => mk_itv (-2147483648) 2147483647) (fun _ => mk_itv 0 0) in
  let s_add := mk_state (fun _ => 2147483647) (fun _ => 0) (fun _ _ => 0) [] in
  let s_rem := mk_state (fun x => match x with O => -2147483648 | _ => -1 end) (fun _ => 0) (fun _ _ => 0) [] in
  let t_add := TBin OAdd (TVar 0%nat) (TInt 1) in
  let t_rem := TBin OMod (TVar 0%nat) (TVar 1%nat) in
  eval_cexp s_add [] (EBin (AMMachine 32 true) OAdd (EVar 0%nat) (EConst 1)) = RUB /\
  eval_cexp s_add [] (tr_term_typed te [] t_add) = RVal 2147483648 /\
  eval_cexp s_rem [] (EBin (AMMachine 32 true) OMod (EVar 0%nat) (EVar 1%nat)) = RUB /\
  eval_cexp s_rem [] (tr_term_typed te [] t_rem) = RVal 0.
Proof. repeat split; vm_compute; reflexivity. Qed.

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

(** (f) [bound_variables.ml:578-604] ([visit_quantif_relations]): AST guard
    extraction for [\exists i; p].  Walking a conjunction AST [p] extracts a
    lower bound ([lo <= i] / [i >= lo]), an upper bound ([i <= hi] / [hi >= i]),
    and the remaining goal conjuncts.  The upstream traversal discards any
    previously collected goal when visiting a later conjunct, dropping earlier
    conjuncts on both left-associated ([\exists i; 0 <= i <= 1 && i == 100 && i >= 0])
    and parenthesized ([\exists i; 2 <= i <= 3 && (i == 100 && x >= i)]) ASTs. *)
Fixpoint term_no_bound (t : term) : bool :=
  match t with
  | TInt _ | TVar _ | TDeref _ _ => true
  | TBound _ | TLet _ _ => false
  | TNeg t1 => term_no_bound t1
  | TBin _ t1 t2 => term_no_bound t1 && term_no_bound t2
  | TIf c t1 t2 => pred_no_bound c && term_no_bound t1 && term_no_bound t2
  end
with pred_no_bound (p : pred) : bool :=
  match p with
  | PTrue | PFalse | PSeparated _ _ _ _ => true
  | PRel _ t1 t2 => term_no_bound t1 && term_no_bound t2
  | PNot p1 => pred_no_bound p1
  | PAnd p1 p2 | POr p1 p2 | PImpl p1 p2 => pred_no_bound p1 && pred_no_bound p2
  | PForall _ _ _ | PExists _ _ _ => false
  | PValid _ _ lo hi | PValidRead _ _ lo hi | PInitialized _ _ lo hi =>
      term_no_bound lo && term_no_bound hi
  end.

Lemma eval_no_bound : forall s,
  (forall t, term_no_bound t = true -> forall env1 env2, eval_term s env1 t = eval_term s env2 t) /\
  (forall p, pred_no_bound p = true -> forall env1 env2, eval_pred s env1 p = eval_pred s env2 p).
Proof.
  intros s.
  apply (term_pred_mind
    (fun t => term_no_bound t = true -> forall env1 env2, eval_term s env1 t = eval_term s env2 t)
    (fun p => pred_no_bound p = true -> forall env1 env2, eval_pred s env1 p = eval_pred s env2 p)).
  all: intros; simpl in *; try discriminate; try reflexivity;
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
    repeat match goal with
           | IH : _ -> forall _ _, eval_term _ _ _ = _, H : term_no_bound _ = true |- _ =>
               rewrite (IH H env1 env2); clear IH
           | IH : _ -> forall _ _, eval_pred _ _ _ = _, H : pred_no_bound _ = true |- _ =>
               rewrite (IH H env1 env2); clear IH
           end; reflexivity.
Qed.

Definition conjoin_opt (g1 g2 : option pred) : option pred :=
  match g1, g2 with None, g => g | g, None => g | Some p1, Some p2 => Some (PAnd p1 p2) end.

Definition as_lo_bound (p : pred) : option term :=
  match p with
  | PRel RLe t (TBound O) | PRel RGe (TBound O) t => if term_no_bound t then Some t else None
  | _ => None
  end.

Definition as_hi_bound (p : pred) : option term :=
  match p with
  | PRel RLe (TBound O) t | PRel RGe t (TBound O) => if term_no_bound t then Some t else None
  | _ => None
  end.

Definition extract_exists_leaf (keep_prev : bool) (lo hi : option term) (og : option pred) (p : pred)
    : option term * option term * option pred :=
  match lo, as_lo_bound p with
  | None, Some t => (Some t, hi, og)
  | _, _ =>
      match hi, as_hi_bound p with
      | None, Some t => (lo, Some t, og)
      | _, _ => (lo, hi, if keep_prev then conjoin_opt og (Some p) else Some p)
      end
  end.

(** Verified ([keep_prev = true]) vs. upstream ([keep_prev = false]) AST guard
    extractor: upstream overwrites [og] instead of conjoining ([bound_variables.ml:578-604]). *)
Fixpoint extract_exists_go (keep_prev : bool) (lo hi : option term) (og : option pred) (p : pred)
    : option term * option term * option pred :=
  match p with
  | PAnd p1 p2 =>
      let '(lo1, hi1, g1) := extract_exists_go keep_prev lo hi og p1 in
      extract_exists_go keep_prev lo1 hi1 g1 p2
  | _ => extract_exists_leaf keep_prev lo hi og p
  end.

Definition extract_exists_ast (p : pred) : option (term * term * pred) :=
  match extract_exists_go true None None None p with
  | (Some lo, Some hi, og) => Some (lo, hi, match og with Some g => g | None => PTrue end)
  | _ => None
  end.

Definition extract_exists_ast_upstream (p : pred) : option (term * term * pred) :=
  match extract_exists_go false None None None p with
  | (Some lo, Some hi, og) => Some (lo, hi, match og with Some g => g | None => PTrue end)
  | _ => None
  end.

Definition tr_exists_ast (p : pred) : option cexp :=
  option_map (fun '(lo, hi, g) => EExists (tr_term lo) (tr_term hi) (tr_pred g)) (extract_exists_ast p).

Definition tr_exists_ast_upstream (p : pred) : option cexp :=
  option_map (fun '(lo, hi, g) => EExists (tr_term lo) (tr_term hi) (tr_pred g)) (extract_exists_ast_upstream p).

Definition opt_lo_holds (s : state) (env : list Z) (i : Z) (lo : option term) : Prop :=
  match lo with None => True | Some t => exists l, eval_term s env t = Some l /\ l <= i end.

Definition opt_hi_holds (s : state) (env : list Z) (i : Z) (hi : option term) : Prop :=
  match hi with None => True | Some t => exists h, eval_term s env t = Some h /\ i <= h end.

Definition opt_goal_holds (s : state) (env : list Z) (i : Z) (og : option pred) : Prop :=
  match og with None => True | Some g => eval_pred s (i :: env) g = Some true end.

Lemma eval_pred_and_true : forall s env p1 p2,
  eval_pred s env (PAnd p1 p2) = Some true <->
  eval_pred s env p1 = Some true /\ eval_pred s env p2 = Some true.
Proof.
  intros s env p1 p2; simpl.
  destruct (eval_pred s env p1) as [[|]|]; split; intros H; try tauto; try discriminate.
Qed.

Lemma opt_goal_conjoin : forall s env i og p,
  opt_goal_holds s env i (conjoin_opt og (Some p)) <->
  opt_goal_holds s env i og /\ eval_pred s (i :: env) p = Some true.
Proof. intros s env i [g|] p; simpl; [apply eval_pred_and_true | tauto]. Qed.

Lemma as_lo_bound_spec : forall s env i p t,
  as_lo_bound p = Some t ->
  (eval_pred s (i :: env) p = Some true <-> exists l, eval_term s env t = Some l /\ l <= i).
Proof.
  intros s env i p t H. destruct p; try discriminate; destruct r; try discriminate;
    [destruct t2; try discriminate; destruct i0; try discriminate; simpl in H; destruct (term_no_bound t1) eqn:Hnb; [|discriminate]
    |destruct t1; try discriminate; destruct i0; try discriminate; simpl in H; destruct (term_no_bound t2) eqn:Hnb; [|discriminate]];
    inversion H; subst; simpl; rewrite (proj1 (eval_no_bound s) t Hnb (i :: env) env);
    destruct (eval_term s env t) as [l|]; simpl; split;
    try (intros Heq; inversion Heq as [Hb]; apply Z.leb_le in Hb; eauto);
    try (intros [l' [Hl' Hle]]; inversion Hl'; subst; apply f_equal, Z.leb_le, Hle);
    try discriminate; intros [? [? _]]; discriminate.
Qed.

Lemma as_hi_bound_spec : forall s env i p t,
  as_hi_bound p = Some t ->
  (eval_pred s (i :: env) p = Some true <-> exists h, eval_term s env t = Some h /\ i <= h).
Proof.
  intros s env i p t H. destruct p; try discriminate; destruct r; try discriminate;
    [destruct t1; try discriminate; destruct i0; try discriminate; simpl in H; destruct (term_no_bound t2) eqn:Hnb; [|discriminate]
    |destruct t2; try discriminate; destruct i0; try discriminate; simpl in H; destruct (term_no_bound t1) eqn:Hnb; [|discriminate]];
    inversion H; subst; simpl; rewrite (proj1 (eval_no_bound s) t Hnb (i :: env) env);
    destruct (eval_term s env t) as [h|]; simpl; split;
    try (intros Heq; inversion Heq as [Hb]; apply Z.leb_le in Hb; eauto);
    try (intros [h' [Hh' Hle]]; inversion Hh'; subst; apply f_equal, Z.leb_le, Hle);
    try discriminate; intros [? [? _]]; discriminate.
Qed.

Lemma extract_exists_leaf_equiv : forall s env i p lo0 hi0 og0 lo' hi' og',
  extract_exists_leaf true lo0 hi0 og0 p = (lo', hi', og') ->
  (opt_lo_holds s env i lo' /\ opt_hi_holds s env i hi' /\ opt_goal_holds s env i og') <->
  (opt_lo_holds s env i lo0 /\ opt_hi_holds s env i hi0 /\ opt_goal_holds s env i og0 /\
   eval_pred s (i :: env) p = Some true).
Proof.
  intros s env i p lo0 hi0 og0 lo' hi' og' H; unfold extract_exists_leaf in H.
  destruct lo0 as [l0|].
  - destruct hi0 as [h0|]; [inversion H; subst; rewrite opt_goal_conjoin; tauto|].
    destruct (as_hi_bound p) as [ht|] eqn:Hhi; inversion H; subst;
      [simpl; rewrite (as_hi_bound_spec s env i p ht Hhi); tauto | rewrite opt_goal_conjoin; tauto].
  - destruct (as_lo_bound p) as [lt|] eqn:Hlo;
      [inversion H; subst; simpl; rewrite (as_lo_bound_spec s env i p lt Hlo); tauto|].
    destruct hi0 as [h0|]; [inversion H; subst; rewrite opt_goal_conjoin; tauto|].
    destruct (as_hi_bound p) as [ht|] eqn:Hhi; inversion H; subst;
      [simpl; rewrite (as_hi_bound_spec s env i p ht Hhi); tauto | rewrite opt_goal_conjoin; tauto].
Qed.

Lemma extract_exists_go_equiv : forall s env i p lo0 hi0 og0 lo' hi' og',
  extract_exists_go true lo0 hi0 og0 p = (lo', hi', og') ->
  (opt_lo_holds s env i lo' /\ opt_hi_holds s env i hi' /\ opt_goal_holds s env i og') <->
  (opt_lo_holds s env i lo0 /\ opt_hi_holds s env i hi0 /\ opt_goal_holds s env i og0 /\
   eval_pred s (i :: env) p = Some true).
Proof.
  intros s env i p; induction p; intros lo0 hi0 og0 lo' hi' og' H;
    try (exact (extract_exists_leaf_equiv s env i _ lo0 hi0 og0 lo' hi' og' H)).
  simpl in H; destruct (extract_exists_go true lo0 hi0 og0 p1) as [[lo1 hi1] g1] eqn:He1.
  pose proof (IHp2 lo1 hi1 g1 lo' hi' og' H); pose proof (IHp1 lo0 hi0 og0 lo1 hi1 g1 He1).
  rewrite eval_pred_and_true; tauto.
Qed.

Theorem extract_exists_ast_equiv : forall s env i p lo hi g,
  extract_exists_ast p = Some (lo, hi, g) ->
  (eval_pred s (i :: env) p = Some true <->
   exists l h, eval_term s env lo = Some l /\ eval_term s env hi = Some h /\
               l <= i <= h /\ eval_pred s (i :: env) g = Some true).
Proof.
  intros s env i p lo hi g H. unfold extract_exists_ast in H.
  destruct (extract_exists_go true None None None p) as [[[lo0|] [hi0|]] og] eqn:Heq; try discriminate.
  inversion H; subst.
  pose proof (extract_exists_go_equiv s env i p None None None (Some lo) (Some hi) og Heq) as E; simpl in E.
  assert (Hg : opt_goal_holds s env i og <-> eval_pred s (i :: env) (match og with Some g0 => g0 | None => PTrue end) = Some true)
    by (destruct og; simpl; tauto).
  rewrite Hg in E; split.
  - intros Hp; destruct (proj2 E (conj I (conj I (conj I Hp)))) as [[l [Hl Hli]] [[h [Hh Hih]] Hgt]]; exists l, h; repeat split; try assumption; lia.
  - intros [l [h [Hl [Hh [Hrng Hgt]]]]]; apply (proj1 E); repeat split; [exists l; split; [exact Hl | lia] | exists h; split; [exact Hh | lia] | exact Hgt].
Qed.

Theorem tr_exists_ast_sound : forall s env p e,
  tr_exists_ast p = Some e ->
  eval_cexp s env e <> RUB /\
  (eval_cexp s env e = RVal 1 -> exists i, eval_pred s (i :: env) p = Some true) /\
  (eval_cexp s env e = RVal 0 -> forall i, eval_pred s (i :: env) p <> Some true).
Proof.
  intros s env p e H. unfold tr_exists_ast in H.
  destruct (extract_exists_ast p) as [[[lo hi] g]|] eqn:Hex; [|discriminate].
  inversion H; subst.
  pose proof (tr_pred_correct s env (PExists lo hi g)) as Htr.
  cbn [tr_pred] in Htr. rewrite Htr. repeat split.
  - destruct (eval_pred s env (PExists lo hi g)) as [[|]|]; discriminate.
  - intros Hv. destruct (eval_pred s env (PExists lo hi g)) as [[|]|] eqn:Hev; try discriminate.
    rewrite eval_pred_exists in Hev.
    destruct (eval_term s env lo) as [l|] eqn:Hl; [|discriminate]; simpl in Hev.
    destruct (eval_term s env hi) as [h|] eqn:Hh; [|discriminate]; simpl in Hev.
    destruct (exists_iter_true_spec _ _ _ Hev) as [j [Hj Hgj]].
    exists j. apply (proj2 (extract_exists_ast_equiv s env j p lo hi g Hex)).
    exists l, h; repeat split; try assumption; unfold q_count in Hj; lia.
  - intros Hv i Hpi. destruct (eval_pred s env (PExists lo hi g)) as [[|]|] eqn:Hev; try discriminate.
    rewrite eval_pred_exists in Hev.
    destruct (eval_term s env lo) as [l|] eqn:Hl; [|discriminate]; simpl in Hev.
    destruct (eval_term s env hi) as [h|] eqn:Hh; [|discriminate]; simpl in Hev.
    destruct (proj1 (extract_exists_ast_equiv s env i p lo hi g Hex) Hpi)
      as [l' [h' [Hl' [Hh' [Hrng Hgi]]]]].
    assert (l' = l) by congruence; assert (h' = h) by congruence; subst.
    pose proof (proj1 (exists_iter_false_spec _ _ _) Hev i) as Hfi.
    assert (Hi : l <= i < l + Z.of_nat (q_count l h)) by (unfold q_count; lia).
    specialize (Hfi Hi). congruence.
Qed.

(** List-based helper and compatibility wrappers built on the AST extractor. *)
Fixpoint conj_left (acc : pred) (cs : list pred) : pred :=
  match cs with [] => acc | c :: cs' => conj_left (PAnd acc c) cs' end.

Definition exists_body (cs : list pred) : pred :=
  match cs with [] => PTrue | c :: cs' => conj_left c cs' end.

Definition exists_ast_of (lo hi : term) (cs : list pred) : pred :=
  PAnd (PAnd (PRel RLe lo (TBound 0%nat)) (PRel RLe (TBound 0%nat) hi)) (exists_body cs).

Definition exists_goal (cs : list pred) : pred := exists_body cs.
Definition exists_goal_upstream (cs : list pred) : pred := last cs PTrue.

Definition tr_exists_conj (lo hi : term) (cs : list pred) : cexp :=
  match tr_exists_ast (exists_ast_of lo hi cs) with
  | Some e => e
  | None => EExists (tr_term lo) (tr_term hi) (tr_pred (exists_goal cs))
  end.

Definition tr_exists_conj_upstream (lo hi : term) (cs : list pred) : cexp :=
  match tr_exists_ast_upstream (exists_ast_of lo hi cs) with
  | Some e => e
  | None => EExists (tr_term lo) (tr_term hi) (tr_pred (exists_goal_upstream cs))
  end.

Theorem exists_goal_correct : forall s env lo hi cs,
  eval_cexp s env (tr_exists_conj lo hi cs) <> RUB /\
  (eval_cexp s env (tr_exists_conj lo hi cs) = RVal 1 ->
   eval_pred s env (PExists lo hi (exists_body cs)) = Some true \/
   exists i, eval_pred s (i :: env) (exists_ast_of lo hi cs) = Some true).
Proof.
  intros s env lo hi cs; unfold tr_exists_conj.
  destruct (tr_exists_ast (exists_ast_of lo hi cs)) as [e|] eqn:H.
  - destruct (tr_exists_ast_sound s env _ e H) as [Hnub [Hsnd _]].
    split; [exact Hnub | intros Hv; right; exact (Hsnd Hv)].
  - pose proof (tr_pred_correct s env (PExists lo hi (exists_body cs))) as Htr.
    cbn [tr_pred] in Htr; unfold exists_goal; rewrite Htr.
    split; [destruct (eval_pred s env (PExists lo hi (exists_body cs))) as [[|]|]; discriminate|].
    intros Hv; left. destruct (eval_pred s env (PExists lo hi (exists_body cs))) as [[|]|]; simpl in Hv; congruence.
Qed.

Theorem exists_goal_single_conjunct : forall lo hi c,
  term_no_bound lo = true -> term_no_bound hi = true ->
  (match c with PAnd _ _ => False | _ => True end) ->
  extract_exists_ast_upstream (exists_ast_of lo hi [c]) = extract_exists_ast (exists_ast_of lo hi [c]).
Proof.
  intros lo hi c Hlo Hhi Hna.
  unfold extract_exists_ast_upstream, extract_exists_ast, exists_ast_of, exists_body.
  cbn [extract_exists_go extract_exists_leaf as_lo_bound as_hi_bound].
  rewrite Hlo; cbn [extract_exists_leaf as_lo_bound as_hi_bound]; rewrite Hhi.
  destruct c; try contradiction; reflexivity.
Qed.
