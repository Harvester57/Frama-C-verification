(** * WpVcTypes: syntax and semantics shared by the WpVc_core theory

    Model of the objects manipulated by the Frama-C 35.0~~dev WP plug-in
    VC generator (plugins/wp/src): C statements (cfgCalculus.ml), ACSL
    terms and predicates with logic labels (LogicCompiler.ml,
    normAtLabels.ml, clabels.ml), assigns locations (LogicAssigns.ml) and
    memory states threaded across labels (Sigma.ml).

    - Memory: [mem = var -> Z -> Z] maps a base variable and an offset to
      a mathematical integer (scalars live at offset 0, arrays at their
      index).  Integers are unbounded: run-time errors are the business of
      the RTE plug-in (Stage 35) and of the WP arithmetic models (Stage 32).
    - Predicates [pred] are syntactic (extractable) but carry explicit
      memory-state transformers ([PLet], [PBind], [PHavoc], [PSnap],
      [PSetRes]) in the style of WP's [Sigma] chunks, so that the WP
      calculus needs no capture-avoiding substitution.
    - [psat] is the Prop-valued semantics; [psat_lab_ext] shows that a
      predicate depends on the label environment only through its free
      labels, the key fact behind label scoping. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Memory                                                                     *)
(* ========================================================================= *)

Definition var := nat.
Definition mem := var -> Z -> Z.

Definition upd (m : mem) (x : var) (i v : Z) : mem :=
  fun y j => if Nat.eqb y x && Z.eqb j i then v else m y j.

(** Simultaneous binding of scalars (formal parameters). *)
Fixpoint bind (m : mem) (xs : list var) (vs : list Z) : mem :=
  match xs, vs with
  | x :: xs', v :: vs' => bind (upd m x 0 v) xs' vs'
  | _, _ => m
  end.

Definition mem0 : mem := fun _ _ => 0.

(* ========================================================================= *)
(* C expressions                                                              *)
(* ========================================================================= *)

Inductive binop : Type :=
  | OAdd | OSub | OMul | ODiv | OMod
  | OLt | OLe | OEq | ONe | OLand | OLor
  | OBand | OBor | OBxor | OShl | OShr.

Definition b2z (b : bool) : Z := if b then 1 else 0.

(** C99 semantics on mathematical integers: truncated division and
    remainder ([Z.quot], [Z.rem], total with [x / 0 = 0]), booleans as
    0/1, arithmetic shifts. *)
Definition binop_sem (o : binop) (a b : Z) : Z :=
  match o with
  | OAdd => a + b
  | OSub => a - b
  | OMul => a * b
  | ODiv => Z.quot a b
  | OMod => Z.rem a b
  | OLt => b2z (a <? b)
  | OLe => b2z (a <=? b)
  | OEq => b2z (a =? b)
  | ONe => b2z (negb (a =? b))
  | OLand => b2z (negb (a =? 0) && negb (b =? 0))
  | OLor => b2z (negb (a =? 0) || negb (b =? 0))
  | OBand => Z.land a b
  | OBor => Z.lor a b
  | OBxor => Z.lxor a b
  | OShl => Z.shiftl a b
  | OShr => Z.shiftr a b
  end.

Inductive expr : Type :=
  | EConst (z : Z)
  | EVar (x : var)
  | EIdx (x : var) (i : expr)
  | EBin (o : binop) (a b : expr)
  | ENeg (a : expr)
  | ENot (a : expr).

Fixpoint eval (m : mem) (e : expr) : Z :=
  match e with
  | EConst z => z
  | EVar x => m x 0
  | EIdx x i => m x (eval m i)
  | EBin o a b => binop_sem o (eval m a) (eval m b)
  | ENeg a => - eval m a
  | ENot a => b2z (eval m a =? 0)
  end.

(* ========================================================================= *)
(* Logic labels (clabels.ml)                                                  *)
(* ========================================================================= *)

(** User labels: [Here], [Pre], [Old], [Post], [Init], [LoopEntry],
    [LoopCurrent] and C statement labels [LStmt n].  Internal labels
    created by the VC generator: [LLoop k] (entry of loop [k], target of
    [LoopEntry]), [LIter k] (head of the current iteration of loop [k],
    used by variants) and [LCallSite] (pre-state of a call). *)
Inductive label : Type :=
  | LHere | LPre | LOld | LPost | LInit | LLoopEntry | LLoopCurrent
  | LStmt (n : nat)
  | LLoop (k : nat)
  | LIter (k : nat)
  | LCallSite.

Definition label_eqb (a b : label) : bool :=
  match a, b with
  | LHere, LHere | LPre, LPre | LOld, LOld | LPost, LPost | LInit, LInit
  | LLoopEntry, LLoopEntry | LLoopCurrent, LLoopCurrent | LCallSite, LCallSite => true
  | LStmt n, LStmt n' | LLoop n, LLoop n' | LIter n, LIter n' => Nat.eqb n n'
  | _, _ => false
  end.

Lemma label_eqb_spec : forall a b, label_eqb a b = true <-> a = b.
Proof.
  intros [| | | | | | | n | n | n |] [| | | | | | | n' | n' | n' |]; simpl;
    split; intro H; try discriminate; try reflexivity;
    try (apply Nat.eqb_eq in H; subst; reflexivity);
    try (inversion H; subst; apply Nat.eqb_refl).
Qed.

Lemma label_eqb_refl : forall a, label_eqb a a = true.
Proof. intros a; apply label_eqb_spec; reflexivity. Qed.

Lemma label_eqb_false : forall a b, label_eqb a b = false <-> a <> b.
Proof.
  intros a b; split; intro H.
  - intro E; subst; rewrite label_eqb_refl in H; discriminate.
  - destruct (label_eqb a b) eqn:E; [apply label_eqb_spec in E; contradiction | reflexivity].
Qed.

(** Internal labels are never written by the user. *)
Definition internal_label (l : label) : bool :=
  match l with LLoop _ | LIter _ | LCallSite => true | _ => false end.

(* ========================================================================= *)
(* Assigns locations (LogicAssigns.ml)                                        *)
(* ========================================================================= *)

(** Locations with constant offsets: one cell, a closed range of cells,
    or every cell of a base. *)
Inductive aloc : Type :=
  | ALoc (x : var) (i : Z)
  | ARange (x : var) (lo hi : Z)
  | AAll (x : var).

Definition in_aloc1 (a : aloc) (x : var) (i : Z) : bool :=
  match a with
  | ALoc y j => Nat.eqb x y && Z.eqb i j
  | ARange y lo hi => Nat.eqb x y && Z.leb lo i && Z.leb i hi
  | AAll y => Nat.eqb x y
  end.

Definition in_alocs (A : list aloc) (x : var) (i : Z) : bool :=
  existsb (fun a => in_aloc1 a x i) A.

(** [m'] agrees with [m] on every location outside [A]. *)
Definition agree_out (A : list aloc) (m m' : mem) : Prop :=
  forall x i, in_alocs A x i = false -> m x i = m' x i.

Lemma agree_out_refl : forall A m, agree_out A m m.
Proof. intros A m x i _; reflexivity. Qed.

Lemma agree_out_trans : forall A m1 m2 m3,
  agree_out A m1 m2 -> agree_out A m2 m3 -> agree_out A m1 m3.
Proof. intros A m1 m2 m3 H1 H2 x i H; rewrite H1 by exact H; apply H2, H. Qed.

Lemma agree_out_upd : forall A m x i v,
  in_alocs A x i = true -> agree_out A m (upd m x i v).
Proof.
  intros A m x i v Hin y j Hy; unfold upd.
  destruct (Nat.eqb_spec y x); destruct (Z.eqb_spec j i); simpl; subst; try reflexivity.
  rewrite Hin in Hy; discriminate.
Qed.

Lemma in_alocs_app : forall A B x i,
  in_alocs (A ++ B) x i = in_alocs A x i || in_alocs B x i.
Proof. intros; unfold in_alocs; apply existsb_app. Qed.

Lemma agree_out_mono : forall A B m m',
  (forall x i, in_alocs A x i = true -> in_alocs B x i = true) ->
  agree_out A m m' -> agree_out B m m'.
Proof.
  intros A B m m' Hinc H x i Hb; apply H.
  destruct (in_alocs A x i) eqn:E; [rewrite (Hinc _ _ E) in Hb; discriminate | reflexivity].
Qed.

(** Static inclusion of location lists (decidable over constant offsets). *)
Definition aloc_incl1 (a b : aloc) : bool :=
  match a, b with
  | _, AAll y => match a with ALoc x _ | ARange x _ _ | AAll x => Nat.eqb x y end
  | ALoc x i, ALoc y j => Nat.eqb x y && Z.eqb i j
  | ALoc x i, ARange y lo hi => Nat.eqb x y && Z.leb lo i && Z.leb i hi
  | ARange x lo hi, ARange y lo' hi' => Nat.eqb x y && Z.leb lo' lo && Z.leb hi hi'
  | ARange x lo hi, ALoc y j => Nat.eqb x y && Z.eqb lo j && Z.eqb hi j
  | AAll _, _ => false
  end.

Definition alocs_incl (A B : list aloc) : bool :=
  forallb (fun a => existsb (aloc_incl1 a) B) A.

Lemma aloc_incl1_sound : forall a b x i,
  aloc_incl1 a b = true -> in_aloc1 a x i = true -> in_aloc1 b x i = true.
Proof.
  intros [y j | y lo hi | y] [y' j' | y' lo' hi' | y'] x i H Ha; simpl in *;
    repeat (match goal with
            | H : _ && _ = true |- _ => apply andb_prop in H; destruct H
            | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst
            | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H; subst
            | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
            end);
    try discriminate; rewrite ?Nat.eqb_refl, ?Z.eqb_refl; simpl; auto;
    repeat (apply andb_true_intro; split); try apply Z.leb_le; try apply Z.eqb_eq; try lia.
Qed.

Lemma alocs_incl_sound : forall A B x i,
  alocs_incl A B = true -> in_alocs A x i = true -> in_alocs B x i = true.
Proof.
  intros A B x i H Ha; unfold alocs_incl in H; unfold in_alocs in *.
  apply existsb_exists in Ha as [a [HinA Ha]].
  rewrite forallb_forall in H; specialize (H a HinA).
  apply existsb_exists in H as [b [HinB Hb]].
  apply existsb_exists; exists b; split; [exact HinB | eapply aloc_incl1_sound; eauto].
Qed.

(* ========================================================================= *)
(* ACSL terms and predicates with labels                                      *)
(* ========================================================================= *)

Inductive rel : Type := RLt | RLe | REq | RNe.

Definition rel_sem (r : rel) (a b : Z) : Prop :=
  match r with
  | RLt => a < b
  | RLe => a <= b
  | REq => a = b
  | RNe => a <> b
  end.

Definition rel_dec (r : rel) (a b : Z) : bool :=
  match r with
  | RLt => a <? b
  | RLe => a <=? b
  | REq => a =? b
  | RNe => negb (a =? b)
  end.

Lemma rel_dec_spec : forall r a b, rel_dec r a b = true <-> rel_sem r a b.
Proof.
  intros [] a b; simpl.
  - apply Z.ltb_lt.
  - apply Z.leb_le.
  - apply Z.eqb_eq.
  - rewrite negb_true_iff, Z.eqb_neq; tauto.
Qed.

Inductive term : Type :=
  | TConst (z : Z)
  | TVar (x : var)
  | TIdx (x : var) (i : term)
  | TLog (n : nat)
  | TResult
  | TBin (o : binop) (a b : term)
  | TNeg (a : term)
  | TNot (a : term)
  | TAt (t : term) (l : label).

Inductive pred : Type :=
  | PTrue
  | PFalse
  | PRel (r : rel) (a b : term)
  | PNot (p : pred)
  | PAnd (p q : pred)
  | POr (p q : pred)
  | PImp (p q : pred)
  | PForall (n : nat) (p : pred)
  | PExists (n : nat) (p : pred)
  | PAt (p : pred) (l : label)
  (* memory-state transformers generated by the VC calculus *)
  | PLet (x : var) (i v : term) (p : pred)
  | PBind (xs : list var) (ts : list term) (p : pred)
  | PHavoc (A : list aloc) (p : pred)
  | PSnap (l : label) (p : pred)
  | PSetRes (v : term) (p : pred)
  | PForallRes (p : pred).

(** Evaluation context: current memory ([Here]), label environment,
    logic variables and [\result]. *)
Record ctx : Type := mkctx {
  c_mem : mem;
  c_lab : label -> option mem;
  c_log : nat -> Z;
  c_res : Z
}.

Definition set_mem (c : ctx) (m : mem) : ctx := mkctx m (c_lab c) (c_log c) (c_res c).
Definition set_lab (c : ctx) (l : label) (m : mem) : ctx :=
  mkctx (c_mem c) (fun l' => if label_eqb l' l then Some m else c_lab c l') (c_log c) (c_res c).
Definition set_log (c : ctx) (n : nat) (v : Z) : ctx :=
  mkctx (c_mem c) (c_lab c) (fun n' => if Nat.eqb n' n then v else c_log c n') (c_res c).
Definition set_res (c : ctx) (v : Z) : ctx := mkctx (c_mem c) (c_lab c) (c_log c) v.
Definition with_labs (c : ctx) (L : label -> option mem) : ctx :=
  mkctx (c_mem c) L (c_log c) (c_res c).

Definition lab_mem (c : ctx) (l : label) : option mem :=
  match l with LHere => Some (c_mem c) | _ => c_lab c l end.

Fixpoint teval (c : ctx) (t : term) : Z :=
  match t with
  | TConst z => z
  | TVar x => c_mem c x 0
  | TIdx x i => c_mem c x (teval c i)
  | TLog n => c_log c n
  | TResult => c_res c
  | TBin o a b => binop_sem o (teval c a) (teval c b)
  | TNeg a => - teval c a
  | TNot a => b2z (teval c a =? 0)
  | TAt t l => match lab_mem c l with Some m => teval (set_mem c m) t | None => 0 end
  end.

Fixpoint psat (c : ctx) (p : pred) : Prop :=
  match p with
  | PTrue => True
  | PFalse => False
  | PRel r a b => rel_sem r (teval c a) (teval c b)
  | PNot p => ~ psat c p
  | PAnd p q => psat c p /\ psat c q
  | POr p q => psat c p \/ psat c q
  | PImp p q => psat c p -> psat c q
  | PForall n p => forall v, psat (set_log c n v) p
  | PExists n p => exists v, psat (set_log c n v) p
  | PAt p l => match lab_mem c l with Some m => psat (set_mem c m) p | None => False end
  | PLet x i v p => psat (set_mem c (upd (c_mem c) x (teval c i) (teval c v))) p
  | PBind xs ts p => psat (set_mem c (bind (c_mem c) xs (map (teval c) ts))) p
  | PHavoc A p => forall m', agree_out A (c_mem c) m' -> psat (set_mem c m') p
  | PSnap l p => psat (set_lab c l (c_mem c)) p
  | PSetRes v p => psat (set_res c (teval c v)) p
  | PForallRes p => forall v, psat (set_res c v) p
  end.

(** Embedding of C expressions into terms. *)
Fixpoint term_of_expr (e : expr) : term :=
  match e with
  | EConst z => TConst z
  | EVar x => TVar x
  | EIdx x i => TIdx x (term_of_expr i)
  | EBin o a b => TBin o (term_of_expr a) (term_of_expr b)
  | ENeg a => TNeg (term_of_expr a)
  | ENot a => TNot (term_of_expr a)
  end.

Lemma teval_term_of_expr : forall c e, teval c (term_of_expr e) = eval (c_mem c) e.
Proof. intros c e; induction e; simpl; congruence. Qed.

Definition log0 : nat -> Z := fun _ => 0.

Definition ctx_of (L : label -> option mem) (m : mem) : ctx := mkctx m L log0 0.

(* ========================================================================= *)
(* Free labels and label-environment extensionality                          *)
(* ========================================================================= *)

Fixpoint tlfree (l : label) (t : term) : bool :=
  match t with
  | TIdx _ i => tlfree l i
  | TBin _ a b => tlfree l a || tlfree l b
  | TNeg a | TNot a => tlfree l a
  | TAt t l' => (label_eqb l' l && negb (label_eqb l LHere)) || tlfree l t
  | _ => false
  end.

Fixpoint lfree (l : label) (p : pred) : bool :=
  match p with
  | PTrue | PFalse => false
  | PRel _ a b => tlfree l a || tlfree l b
  | PNot p | PForall _ p | PExists _ p | PHavoc _ p | PForallRes p => lfree l p
  | PAnd p q | POr p q | PImp p q => lfree l p || lfree l q
  | PAt p l' => (label_eqb l' l && negb (label_eqb l LHere)) || lfree l p
  | PLet _ i v p => tlfree l i || tlfree l v || lfree l p
  | PBind _ ts p => existsb (tlfree l) ts || lfree l p
  | PSnap l' p => negb (label_eqb l l') && lfree l p
  | PSetRes v p => tlfree l v || lfree l p
  end.

Lemma tlfree_not_here : forall t l, tlfree l t = true -> l <> LHere.
Proof.
  induction t; intros lb H; simpl in *; try discriminate; eauto.
  - apply orb_prop in H as [H|H]; eauto.
  - apply orb_prop in H as [H|H]; [|eauto].
    apply andb_prop in H as [_ H]; apply negb_true_iff, label_eqb_false in H; exact H.
Qed.

Lemma lfree_not_here : forall p l, lfree l p = true -> l <> LHere.
Proof.
  induction p; intros lb H; simpl in *; try discriminate;
    repeat (match goal with
            | H : _ || _ = true |- _ => apply orb_prop in H as [H|H]
            | H : _ && _ = true |- _ => apply andb_prop in H as [? H]
            end);
    try (match goal with
         | H : negb (label_eqb _ LHere) = true |- _ =>
             apply negb_true_iff, label_eqb_false in H; exact H
         end);
    eauto using tlfree_not_here.
  apply existsb_exists in H as [t [_ Ht]]; eauto using tlfree_not_here.
Qed.

Lemma lab_mem_ext : forall c L l,
  (l <> LHere -> c_lab c l = L l) -> lab_mem c l = lab_mem (with_labs c L) l.
Proof. intros c L [] H; simpl; try reflexivity; apply H; discriminate. Qed.

Lemma teval_lab_ext : forall t c L,
  (forall l, tlfree l t = true -> c_lab c l = L l) ->
  teval c t = teval (with_labs c L) t.
Proof.
  induction t; intros c L H; simpl in *; try reflexivity.
  - rewrite (IHt c L H); reflexivity.
  - rewrite (IHt1 c L), (IHt2 c L); [reflexivity | |];
      intros l Hl; apply H; rewrite Hl; [apply orb_true_r | reflexivity].
  - rewrite (IHt c L H); reflexivity.
  - rewrite (IHt c L H); reflexivity.
  - rewrite <- lab_mem_ext by (intros Hne; apply H; rewrite label_eqb_refl;
      apply label_eqb_false in Hne; rewrite Hne; reflexivity).
    destruct (lab_mem c l) as [m|]; [|reflexivity].
    change (with_labs (set_mem c m) L) with (set_mem (with_labs c L) m) in *.
    rewrite (IHt (set_mem c m) L); [reflexivity|].
    intros l' Hl'; apply H; rewrite Hl'; apply orb_true_r.
Qed.

Lemma map_teval_lab_ext : forall ts c L,
  (forall l, existsb (tlfree l) ts = true -> c_lab c l = L l) ->
  map (teval c) ts = map (teval (with_labs c L)) ts.
Proof.
  induction ts as [|t ts IH]; intros c L H; simpl; [reflexivity|].
  rewrite (teval_lab_ext t c L), (IH c L); [reflexivity| |];
    intros l Hl; apply H; simpl; rewrite Hl; [apply orb_true_r | reflexivity].
Qed.

(** A predicate depends on the label environment only at its free labels. *)
Theorem psat_lab_ext : forall p c L,
  (forall l, lfree l p = true -> c_lab c l = L l) ->
  (psat c p <-> psat (with_labs c L) p).
Proof.
  induction p; intros c L H; simpl in *; try tauto.
  - rewrite (teval_lab_ext a c L), (teval_lab_ext b c L); [tauto| |];
      intros l Hl; apply H; rewrite Hl; [apply orb_true_r | reflexivity].
  - rewrite (IHp c L H); tauto.
  - rewrite (IHp1 c L), (IHp2 c L); [tauto| |];
      intros l Hl; apply H; rewrite Hl; [apply orb_true_r | reflexivity].
  - rewrite (IHp1 c L), (IHp2 c L); [tauto| |];
      intros l Hl; apply H; rewrite Hl; [apply orb_true_r | reflexivity].
  - rewrite (IHp1 c L), (IHp2 c L); [tauto| |];
      intros l Hl; apply H; rewrite Hl; [apply orb_true_r | reflexivity].
  - split; intros Hp v; specialize (Hp v);
      [apply (IHp (set_log c n v) L H) | apply (IHp (set_log c n v) L H)]; exact Hp.
  - split; intros [v Hp]; exists v;
      [apply (IHp (set_log c n v) L H) | apply (IHp (set_log c n v) L H)]; exact Hp.
  - rewrite <- lab_mem_ext by (intros Hne; apply H; rewrite label_eqb_refl;
      apply label_eqb_false in Hne; rewrite Hne; reflexivity).
    destruct (lab_mem c l) as [m|]; [|tauto].
    apply (IHp (set_mem c m) L); intros l' Hl'; apply H; rewrite Hl'; apply orb_true_r.
  - rewrite <- (teval_lab_ext i c L), <- (teval_lab_ext v c L).
    + apply (IHp (set_mem c _) L); intros l Hl; apply H; rewrite Hl; rewrite !orb_true_r; reflexivity.
    + intros l Hl; apply H; rewrite Hl; rewrite orb_true_r; reflexivity.
    + intros l Hl; apply H; rewrite Hl; reflexivity.
  - rewrite <- (map_teval_lab_ext ts c L).
    + apply (IHp (set_mem c _) L); intros l Hl; apply H; rewrite Hl; apply orb_true_r.
    + intros l Hl; apply H; rewrite Hl; reflexivity.
  - split; intros Hp m' Hm'; specialize (Hp m' Hm');
      [apply (IHp (set_mem c m') L H) | apply (IHp (set_mem c m') L H)]; exact Hp.
  - set (L' := fun l' => if label_eqb l' l then Some (c_mem c) else L l').
    assert (Hag : forall l', lfree l' p = true -> c_lab (set_lab c l (c_mem c)) l' = L' l').
    { intros l' Hl'; unfold L'; simpl.
      destruct (label_eqb l' l) eqn:E; [reflexivity|].
      apply H; rewrite Hl', andb_true_r, E; reflexivity. }
    exact (IHp (set_lab c l (c_mem c)) L' Hag).
  - rewrite <- (teval_lab_ext v c L).
    + apply (IHp (set_res c _) L); intros l Hl; apply H; rewrite Hl; apply orb_true_r.
    + intros l Hl; apply H; rewrite Hl; reflexivity.
  - split; intros Hp v; specialize (Hp v);
      [apply (IHp (set_res c v) L H) | apply (IHp (set_res c v) L H)]; exact Hp.
Qed.

(* ========================================================================= *)
(* Statements, contracts and outcomes (cfgCalculus.ml, StmtSemantics.ml)      *)
(* ========================================================================= *)

Inductive outcome : Type :=
  | ONormal
  | OBreak
  | OContinue
  | OReturn (v : Z)
  | OFail.

(** Loops carry their identifier [k], invariant, loop assigns, optional
    variant, condition and body.  [SSwitch] keeps C fallthrough semantics
    over a list of case blocks ([None] = [default]). *)
Inductive stmt : Type :=
  | SSkip
  | SAssign (x : var) (e : expr)
  | SStore (x : var) (i e : expr)
  | SSeq (s1 s2 : stmt)
  | SIf (c : expr) (s1 s2 : stmt)
  | SWhile (k : nat) (inv : pred) (A : list aloc) (variant : option term) (c : expr) (body : stmt)
  | SBreak
  | SContinue
  | SReturn (e : expr)
  | SAssert (p : pred)
  | SLabel (n : nat) (s : stmt)
  | SSwitch (e : expr) (cs : cases)
  | SCall (r : var) (f : nat) (args : list expr)
with cases : Type :=
  | CNil
  | CCase (v : option Z) (s : stmt) (rest : cases).

Scheme stmt_ind2 := Induction for stmt Sort Prop
  with cases_ind2 := Induction for cases Sort Prop.

(** Function contract and body ([f_ens] reads [\result] and the label [LPre]). *)
Record fdecl : Type := mkfdecl {
  f_formals : list var;
  f_req : pred;
  f_ens : pred;
  f_asg : list aloc;
  f_body : stmt
}.

Definition fenv := nat -> option fdecl.

(** Postcondition per outcome kind ([q_r] reads [\result]). *)
Record post : Type := mkpost { q_n : pred; q_b : pred; q_c : pred; q_r : pred }.

Definition post_of (Q : post) (o : outcome) : ctx -> Prop :=
  fun c => match o with
           | ONormal => psat c (q_n Q)
           | OBreak => psat c (q_b Q)
           | OContinue => psat c (q_c Q)
           | OReturn v => psat (set_res c v) (q_r Q)
           | OFail => False
           end.
