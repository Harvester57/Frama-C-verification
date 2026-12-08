(** * GhostNonInterference: ghost-code checks and erasure soundness

    Model of [src/kernel/internals/typing/ghost_accesses.ml] and
    [ghost_cfg.ml] (Frama-C 35.0~~dev, git 438c6df4c2) on a ghost-tagged
    language with pointer variables, compiler builtins writing through an
    argument, inline asm, and calls to ghost functions.

    Static information ([ginfo]): ghost flag of every location, pointer
    variables and the ghost flag of their pointee ([int \ghost *] versus
    [int *]); the well-formedness rules of [Ast_types.C.is_wellformed_ghost]
    and the cast check [ghost_incompatible] are the [addr_ok] / [lv_ok_*]
    conditions.

    [chk true] is the upstream checker: in ghost code, the arguments of
    compiler builtins and the outputs of inline asm are not checked
    ([vinst], ml:155-211; [get_lvalue] returns [None] for [Asm], ml:64-67),
    and the body of a called ghost function may loop ([Ghost_cfg] skips
    ghost functions, ghost_cfg.ml:157; inline ghost loops are accepted
    unless their condition is a nonzero constant, the CFG check rejecting
    [while(1)]). [chk false] is the verified checker: every ghost write
    targets ghost memory and ghost code is loop-free, so it terminates.

    Main theorem [ghost_erasure_sound]: for a program accepted by the
    verified checker, every terminating execution of the program is matched
    by a terminating execution of the ghost-erased program from any state
    that agrees on non-ghost memory, with the same final non-ghost memory,
    and conversely (the converse uses ghost termination).

    Zero axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From KernelSpecVerified Require Import KernelSpecTypes.
Import ListNotations.
Open Scope Z_scope.

Section GHOST.

Variable gi : ginfo.
Variable fe : gfenv.

Let gh := gi_ghost gi.
Let ptr := gi_ptr gi.
Let pg := gi_pghost gi.

(* ========================================================================= *)
(* Semantics                                                                 *)
(* ========================================================================= *)

Definition upd (m : gmem) (l v : Z) : gmem := fun x => if Z.eqb x l then v else m x.

Fixpoint geval (m : gmem) (e : gexpr) : Z :=
  match e with
  | GConst z => z
  | GVar x => m x
  | GDeref p => m (m p)
  | GAdd a b => geval m a + geval m b
  end.

Definition gloc (m : gmem) (lv : glval) : Z :=
  match lv with LVar x => x | LDeref p => m p end.

Fixpoint gexec (fuel : nat) (s : gstmt) (m : gmem) {struct fuel} : option gmem :=
  match fuel with
  | O => None
  | S f =>
    match s with
    | SSkip => Some m
    | SInstr (ISet lv e) | SInstr (IBuiltin lv e) | SInstr (IAsm lv e) =>
      Some (upd m (gloc m lv) (geval m e))
    | SInstr (IAddr p x) => Some (upd m p x)
    | SInstr (ICall g) => match gf_find fe g with Some b => gexec f b m | None => Some m end
    | SGhost a => gexec f a m
    | SSeq a b => match gexec f a m with Some m1 => gexec f b m1 | None => None end
    | SIf e a b => if Z.eqb (geval m e) 0 then gexec f b m else gexec f a m
    | SWhile e b =>
      if Z.eqb (geval m e) 0 then Some m
      else match gexec f b m with Some m1 => gexec f (SWhile e b) m1 | None => None end
    end
  end.

Fixpoint erase (s : gstmt) : gstmt :=
  match s with
  | SGhost _ => SSkip
  | SSeq a b => SSeq (erase a) (erase b)
  | SIf e a b => SIf e (erase a) (erase b)
  | SWhile e b => SWhile e (erase b)
  | _ => s
  end.

(* ========================================================================= *)
(* Checkers                                                                  *)
(* ========================================================================= *)

Fixpoint reads_ghost (e : gexpr) : bool :=
  match e with
  | GConst _ => false
  | GVar x => gh x
  | GDeref p => gh p || pg p || negb (ptr p)
  | GAdd a b => reads_ghost a || reads_ghost b
  end.

Definition lv_ok_ng (lv : glval) : bool :=
  match lv with
  | LVar x => negb (gh x) && negb (ptr x)
  | LDeref p => ptr p && negb (gh p) && negb (pg p)
  end.

Definition lv_ok_g (lv : glval) : bool :=
  match lv with
  | LVar x => gh x && negb (ptr x)
  | LDeref p => ptr p && pg p
  end.

Definition addr_ok (p x : Z) : bool := ptr p && negb (ptr x) && Bool.eqb (gh x) (pg p).

Definition instr_ok_ng (i : ginstr) : bool :=
  match i with
  | ISet lv e | IBuiltin lv e | IAsm lv e => lv_ok_ng lv && negb (reads_ghost e)
  | IAddr p x => addr_ok p x && negb (gh p)
  | ICall _ => false
  end.

(** Ghost code without loops nor calls. *)
Fixpoint ghost_leaf (s : gstmt) : bool :=
  match s with
  | SSkip => true
  | SInstr (ISet lv _) | SInstr (IBuiltin lv _) | SInstr (IAsm lv _) => lv_ok_g lv
  | SInstr (IAddr p x) => addr_ok p x && gh p
  | SInstr (ICall _) => false
  | SGhost a => ghost_leaf a
  | SSeq a b | SIf _ a b => ghost_leaf a && ghost_leaf b
  | SWhile _ _ => false
  end.

(** Upstream check of a ghost function body (no call inside, loops and
    builtins accepted). *)
Fixpoint ghost_body_up (s : gstmt) : bool :=
  match s with
  | SSkip => true
  | SInstr (ISet lv _) => lv_ok_g lv
  | SInstr (IBuiltin _ _) | SInstr (IAsm _ _) => true
  | SInstr (IAddr p x) => addr_ok p x && gh p
  | SInstr (ICall _) => false
  | SGhost a => ghost_body_up a
  | SSeq a b | SIf _ a b => ghost_body_up a && ghost_body_up b
  | SWhile _ b => ghost_body_up b
  end.

Definition const_true (e : gexpr) : bool :=
  match e with GConst z => negb (Z.eqb z 0) | _ => false end.

Fixpoint chk_g (q : bool) (s : gstmt) : bool :=
  match s with
  | SSkip => true
  | SInstr (ISet lv _) => lv_ok_g lv
  | SInstr (IBuiltin lv _) | SInstr (IAsm lv _) => q || lv_ok_g lv
  | SInstr (IAddr p x) => addr_ok p x && gh p
  | SInstr (ICall g) =>
    match gf_find fe g with
    | Some b => if q then ghost_body_up b else ghost_leaf b
    | None => false
    end
  | SGhost a => chk_g q a
  | SSeq a b | SIf _ a b => chk_g q a && chk_g q b
  | SWhile e b => q && negb (const_true e) && chk_g q b
  end.

Fixpoint chk (q : bool) (s : gstmt) : bool :=
  match s with
  | SSkip => true
  | SInstr i => instr_ok_ng i
  | SGhost a => chk_g q a
  | SSeq a b => chk q a && chk q b
  | SIf e a b => negb (reads_ghost e) && chk q a && chk q b
  | SWhile e b => negb (reads_ghost e) && chk q b
  end.

Definition ghost_check := chk false.
Definition ghost_check_upstream := chk true.

(* ========================================================================= *)
(* Invariants                                                                *)
(* ========================================================================= *)

(** Well-typed memory: a pointer variable points to a non-pointer location
    whose ghost flag is the declared pointee flag. *)
Definition wt (m : gmem) : Prop :=
  forall p, ptr p = true -> gh (m p) = pg p /\ ptr (m p) = false.

Definition agree (m1 m2 : gmem) : Prop := forall l, gh l = false -> m1 l = m2 l.

Lemma agree_refl : forall m, agree m m.
Proof. intros m l _; reflexivity. Qed.

Lemma agree_sym : forall m1 m2, agree m1 m2 -> agree m2 m1.
Proof. intros m1 m2 H l G; symmetry; auto. Qed.

Lemma agree_trans : forall m1 m2 m3, agree m1 m2 -> agree m2 m3 -> agree m1 m3.
Proof. intros m1 m2 m3 H1 H2 l G; rewrite H1; auto. Qed.

Lemma upd_ghost_agree : forall m l v, gh l = true -> agree m (upd m l v).
Proof.
  intros m l v G x Gx; unfold upd; destruct (Z.eqb_spec x l); subst; congruence.
Qed.

Lemma upd_agree : forall m1 m2 l v, agree m1 m2 -> agree (upd m1 l v) (upd m2 l v).
Proof. intros m1 m2 l v H x G; unfold upd; destruct (Z.eqb x l); auto. Qed.

Lemma upd_wt_nonptr : forall m l v, wt m -> ptr l = false -> wt (upd m l v).
Proof.
  intros m l v W Pl p Pp; unfold upd.
  destruct (Z.eqb_spec p l); [subst; congruence|]; apply W; auto.
Qed.

Lemma upd_wt_addr : forall m p x, wt m -> addr_ok p x = true -> wt (upd m p x).
Proof.
  intros m p x W A q Pq; unfold upd, addr_ok in *.
  apply andb_true_iff in A; destruct A as [A E]; apply andb_true_iff in A; destruct A as [Pp Px].
  apply negb_true_iff in Px; apply Bool.eqb_prop in E.
  destruct (Z.eqb_spec q p); [subst; auto|apply W; auto].
Qed.

Lemma geval_agree : forall m1 m2 e, wt m1 -> wt m2 -> agree m1 m2 -> reads_ghost e = false ->
  geval m1 e = geval m2 e.
Proof.
  intros m1 m2 e W1 W2 A; induction e as [z|x|p|a IHa b IHb]; simpl; intros R; auto.
  - apply orb_false_iff in R; destruct R as [R P]; apply orb_false_iff in R; destruct R as [Gp Pgp].
    apply negb_false_iff in P.
    assert (E : m1 p = m2 p) by (apply A; exact Gp).
    rewrite <- E; apply A; destruct (W1 p P) as [G _]; unfold gh, pg in *; congruence.
  - apply orb_false_iff in R; destruct R; f_equal; auto.
Qed.

(** Locations written by an instruction accepted in non-ghost code are
    non-ghost non-pointer locations (or, for [IAddr], a non-ghost pointer
    variable), identical in two agreeing well-typed states. *)
Lemma gloc_ng : forall m1 m2 lv, wt m1 -> agree m1 m2 -> lv_ok_ng lv = true ->
  gloc m1 lv = gloc m2 lv /\ gh (gloc m1 lv) = false /\ ptr (gloc m1 lv) = false.
Proof.
  intros m1 m2 [x|p] W A H; simpl in *.
  - apply andb_true_iff in H; destruct H as [G P]; apply negb_true_iff in G, P; auto.
  - apply andb_true_iff in H; destruct H as [H Pg]; apply andb_true_iff in H; destruct H as [P G].
    apply negb_true_iff in G, Pg.
    destruct (W p P) as [Gm Pm]; repeat split; auto; unfold gh, pg in *; congruence.
Qed.

Lemma gloc_g : forall m lv, wt m -> lv_ok_g lv = true ->
  gh (gloc m lv) = true /\ ptr (gloc m lv) = false.
Proof.
  intros m [x|p] W H; simpl in *.
  - apply andb_true_iff in H; destruct H as [G P]; apply negb_true_iff in P; auto.
  - apply andb_true_iff in H; destruct H as [P G].
    destruct (W p P) as [Gm Pm]; unfold gh, pg in *; split; congruence.
Qed.

(* ========================================================================= *)
(* Ghost code: frame and termination                                         *)
(* ========================================================================= *)

Fixpoint leaf_depth (s : gstmt) : nat :=
  match s with
  | SGhost a => S (leaf_depth a)
  | SSeq a b | SIf _ a b => S (Nat.max (leaf_depth a) (leaf_depth b))
  | SWhile _ b => S (leaf_depth b)
  | _ => 1%nat
  end.

Fixpoint gdepth (s : gstmt) : nat :=
  match s with
  | SInstr (ICall g) => S (match gf_find fe g with Some b => leaf_depth b | None => O end)
  | SGhost a => S (gdepth a)
  | SSeq a b | SIf _ a b => S (Nat.max (gdepth a) (gdepth b))
  | SWhile _ b => S (gdepth b)
  | _ => 1%nat
  end.

Lemma leaf_frame : forall n s m m', ghost_leaf s = true -> wt m -> gexec n s m = Some m' ->
  agree m m' /\ wt m'.
Proof.
  induction n as [|n IH]; intros s m m' L W E; [discriminate|].
  destruct s as [|[lv e|p x|lv e|lv e|g]|a|a b|e a b|e b]; simpl in *; try discriminate.
  - inversion E; subst; auto using agree_refl.
  - inversion E; subst; destruct (gloc_g m lv W L);
      split; [apply upd_ghost_agree; auto|apply upd_wt_nonptr; auto].
  - inversion E; subst; apply andb_true_iff in L; destruct L as [A G];
      split; [apply upd_ghost_agree; auto|apply upd_wt_addr; auto].
  - inversion E; subst; destruct (gloc_g m lv W L);
      split; [apply upd_ghost_agree; auto|apply upd_wt_nonptr; auto].
  - inversion E; subst; destruct (gloc_g m lv W L);
      split; [apply upd_ghost_agree; auto|apply upd_wt_nonptr; auto].
  - eauto.
  - apply andb_true_iff in L; destruct L as [La Lb].
    destruct (gexec n a m) as [m1|] eqn:Ea; [|discriminate].
    destruct (IH _ _ _ La W Ea) as [A1 W1]; destruct (IH _ _ _ Lb W1 E) as [A2 W2].
    split; eauto using agree_trans.
  - apply andb_true_iff in L; destruct L as [La Lb].
    destruct (Z.eqb (geval m e) 0); eauto.
Qed.

Lemma leaf_terminates : forall s n m, ghost_leaf s = true -> (leaf_depth s <= n)%nat ->
  exists m', gexec n s m = Some m'.
Proof.
  induction s as [|[lv e|p x|lv e|lv e|g]|a IHa|a IHa b IHb|e a IHa b IHb|e b IHb];
    intros [|n] m L D; simpl in *; try lia; try discriminate; eauto.
  - apply IHa; auto; lia.
  - apply andb_true_iff in L; destruct L as [La Lb].
    destruct (IHa n m La ltac:(lia)) as [m1 E1]; rewrite E1; apply IHb; auto; lia.
  - apply andb_true_iff in L; destruct L as [La Lb].
    destruct (Z.eqb (geval m e) 0); [apply IHb|apply IHa]; auto; lia.
Qed.

(** [ghost_check_sound]: code accepted as ghost by the verified checker
    only writes ghost memory and keeps memory well typed. *)
Theorem ghost_check_sound : forall n s m m', chk_g false s = true -> wt m -> gexec n s m = Some m' ->
  agree m m' /\ wt m'.
Proof.
  induction n as [|n IH]; intros s m m' L W E; [discriminate|].
  destruct s as [|[lv e|p x|lv e|lv e|g]|a|a b|e a b|e b]; simpl in *; try discriminate.
  - inversion E; subst; auto using agree_refl.
  - inversion E; subst; destruct (gloc_g m lv W L);
      split; [apply upd_ghost_agree; auto|apply upd_wt_nonptr; auto].
  - inversion E; subst; apply andb_true_iff in L; destruct L as [A G];
      split; [apply upd_ghost_agree; auto|apply upd_wt_addr; auto].
  - inversion E; subst; destruct (gloc_g m lv W L);
      split; [apply upd_ghost_agree; auto|apply upd_wt_nonptr; auto].
  - inversion E; subst; destruct (gloc_g m lv W L);
      split; [apply upd_ghost_agree; auto|apply upd_wt_nonptr; auto].
  - destruct (gf_find fe g) as [b|]; [|discriminate]; eapply leaf_frame; eauto.
  - eauto.
  - apply andb_true_iff in L; destruct L as [La Lb].
    destruct (gexec n a m) as [m1|] eqn:Ea; [|discriminate].
    destruct (IH _ _ _ La W Ea) as [A1 W1]; destruct (IH _ _ _ Lb W1 E) as [A2 W2].
    split; eauto using agree_trans.
  - apply andb_true_iff in L; destruct L as [La Lb].
    destruct (Z.eqb (geval m e) 0); eauto.
Qed.

Theorem ghost_terminates : forall s n m, chk_g false s = true -> (gdepth s <= n)%nat ->
  exists m', gexec n s m = Some m'.
Proof.
  induction s as [|[lv e|p x|lv e|lv e|g]|a IHa|a IHa b IHb|e a IHa b IHb|e b IHb];
    intros [|n] m L D; simpl in *; try lia; try discriminate; eauto.
  - destruct (gf_find fe g) as [b|]; [|discriminate]; apply leaf_terminates; auto; lia.
  - apply IHa; auto; lia.
  - apply andb_true_iff in L; destruct L as [La Lb].
    destruct (IHa n m La ltac:(lia)) as [m1 E1]; rewrite E1; apply IHb; auto; lia.
  - apply andb_true_iff in L; destruct L as [La Lb].
    destruct (Z.eqb (geval m e) 0); [apply IHb|apply IHa]; auto; lia.
Qed.

(* ========================================================================= *)
(* Fuel monotonicity                                                         *)
(* ========================================================================= *)

Lemma gexec_mono : forall n s m m', gexec n s m = Some m' -> forall k, gexec (n + k) s m = Some m'.
Proof.
  induction n as [|n IH]; intros s m m' E k; [discriminate|].
  simpl in *; destruct s as [|[lv e|p x|lv e|lv e|g]|a|a b|e a b|e b]; auto.
  - destruct (gf_find fe g); auto.
  - destruct (gexec n a m) as [m1|] eqn:Ea; [|discriminate]; rewrite (IH _ _ _ Ea); auto.
  - destruct (Z.eqb (geval m e) 0); auto.
  - destruct (Z.eqb (geval m e) 0); auto.
    destruct (gexec n b m) as [m1|] eqn:Eb; [|discriminate]; rewrite (IH _ _ _ Eb); auto.
Qed.

Lemma gexec_mono_le : forall n n' s m m', gexec n s m = Some m' -> (n <= n')%nat -> gexec n' s m = Some m'.
Proof.
  intros n n' s m m' E L; replace n' with (n + (n' - n))%nat by lia; apply gexec_mono; auto.
Qed.

(* ========================================================================= *)
(* Erasure                                                                   *)
(* ========================================================================= *)

Lemma ng_instr_step : forall m1 m2 lv e, wt m1 -> wt m2 -> agree m1 m2 ->
  lv_ok_ng lv && negb (reads_ghost e) = true ->
  agree (upd m1 (gloc m1 lv) (geval m1 e)) (upd m2 (gloc m2 lv) (geval m2 e)) /\
  wt (upd m1 (gloc m1 lv) (geval m1 e)) /\ wt (upd m2 (gloc m2 lv) (geval m2 e)).
Proof.
  intros m1 m2 lv e W1 W2 A H; apply andb_true_iff in H; destruct H as [L R]; apply negb_true_iff in R.
  destruct (gloc_ng m1 m2 lv W1 A L) as (El & G & P).
  rewrite <- El, (geval_agree m1 m2 e W1 W2 A R).
  split; [apply upd_agree; auto|split; apply upd_wt_nonptr; auto].
Qed.

Lemma ng_addr_step : forall m1 m2 p x, wt m1 -> wt m2 -> agree m1 m2 ->
  addr_ok p x && negb (gh p) = true ->
  agree (upd m1 p x) (upd m2 p x) /\ wt (upd m1 p x) /\ wt (upd m2 p x).
Proof.
  intros m1 m2 p x W1 W2 A H; apply andb_true_iff in H; destruct H as [Ok _].
  split; [apply upd_agree; auto|split; apply upd_wt_addr; auto].
Qed.

(** Direction 1: an execution of the instrumented program is matched by
    the erased program, with the same fuel. *)
Lemma erase_forward : forall n s m1 m2 m1', chk false s = true -> wt m1 -> wt m2 -> agree m1 m2 ->
  gexec n s m1 = Some m1' ->
  exists m2', gexec n (erase s) m2 = Some m2' /\ agree m1' m2' /\ wt m1' /\ wt m2'.
Proof.
  induction n as [|n IH]; intros s m1 m2 m1' C W1 W2 A E; [discriminate|].
  destruct s as [|[lv e|p x|lv e|lv e|g]|a|a b|e a b|e b]; simpl in C, E |- *; try discriminate.
  - inversion E; subst; eauto.
  - inversion E; subst; destruct (ng_instr_step m1 m2 lv e W1 W2 A C) as (A' & W1' & W2'); eauto.
  - inversion E; subst; destruct (ng_addr_step m1 m2 p x W1 W2 A C) as (A' & W1' & W2'); eauto.
  - inversion E; subst; destruct (ng_instr_step m1 m2 lv e W1 W2 A C) as (A' & W1' & W2'); eauto.
  - inversion E; subst; destruct (ng_instr_step m1 m2 lv e W1 W2 A C) as (A' & W1' & W2'); eauto.
  - destruct (ghost_check_sound n a m1 m1' C W1 E) as [Ag Wg].
    exists m2; split; [reflexivity|].
    split; [eapply agree_trans; [apply agree_sym; exact Ag|exact A]|split; assumption].
  - apply andb_true_iff in C; destruct C as [Ca Cb].
    destruct (gexec n a m1) as [x1|] eqn:Ea; [|discriminate].
    destruct (IH _ _ _ _ Ca W1 W2 A Ea) as (x2 & E2 & A2 & W1a & W2a); rewrite E2.
    exact (IH b x1 x2 m1' Cb W1a W2a A2 E).
  - apply andb_true_iff in C; destruct C as [C Cb]; apply andb_true_iff in C; destruct C as [R Ca].
    apply negb_true_iff in R; rewrite <- (geval_agree m1 m2 e W1 W2 A R).
    destruct (Z.eqb (geval m1 e) 0);
      [exact (IH b m1 m2 m1' Cb W1 W2 A E)|exact (IH a m1 m2 m1' Ca W1 W2 A E)].
  - apply andb_true_iff in C; destruct C as [R Cb]; apply negb_true_iff in R.
    rewrite <- (geval_agree m1 m2 e W1 W2 A R).
    destruct (Z.eqb (geval m1 e) 0).
    + inversion E; subst; eauto.
    + destruct (gexec n b m1) as [x1|] eqn:Eb; [|discriminate].
      destruct (IH _ _ _ _ Cb W1 W2 A Eb) as (x2 & E2 & A2 & W1a & W2a); rewrite E2.
      assert (Cw : chk false (SWhile e b) = true) by (simpl; rewrite R, Cb; auto).
      destruct (IH _ _ _ _ Cw W1a W2a A2 E) as (y2 & Ey & Ay & Wy1 & Wy2).
      exists y2; split; auto.
Qed.

(** Ghost fuel bound of a program: the depth of its deepest ghost block. *)
Fixpoint gk (s : gstmt) : nat :=
  match s with
  | SGhost a => gdepth a
  | SSeq a b | SIf _ a b => Nat.max (gk a) (gk b)
  | SWhile _ b => gk b
  | _ => O
  end.

(** Direction 2: an execution of the erased program is matched by the
    instrumented program (ghost code terminates). *)
Lemma erase_backward : forall n s m1 m2 m2', chk false s = true -> wt m1 -> wt m2 -> agree m1 m2 ->
  gexec n (erase s) m2 = Some m2' ->
  exists m1', gexec (n + gk s) s m1 = Some m1' /\ agree m1' m2' /\ wt m1' /\ wt m2'.
Proof.
  induction n as [|n IH]; intros s m1 m2 m2' C W1 W2 A E; [discriminate|].
  destruct s as [|[lv e|p x|lv e|lv e|g]|a|a b|e a b|e b]; simpl in C, E |- *; try discriminate.
  - inversion E; subst; eauto.
  - inversion E; subst; destruct (ng_instr_step m1 m2 lv e W1 W2 A C) as (A' & W1' & W2'); eauto.
  - inversion E; subst; destruct (ng_addr_step m1 m2 p x W1 W2 A C) as (A' & W1' & W2'); eauto.
  - inversion E; subst; destruct (ng_instr_step m1 m2 lv e W1 W2 A C) as (A' & W1' & W2'); eauto.
  - inversion E; subst; destruct (ng_instr_step m1 m2 lv e W1 W2 A C) as (A' & W1' & W2'); eauto.
  - inversion E; subst.
    destruct (ghost_terminates a (n + gdepth a) m1 C ltac:(lia)) as [m1' Eg].
    destruct (ghost_check_sound _ a m1 m1' C W1 Eg) as [Ag Wg].
    exists m1'; split; [exact Eg|].
    split; [eapply agree_trans; [apply agree_sym; exact Ag|exact A]|split; assumption].
  - apply andb_true_iff in C; destruct C as [Ca Cb].
    destruct (gexec n (erase a) m2) as [x2|] eqn:Ea; [|discriminate].
    destruct (IH _ _ _ _ Ca W1 W2 A Ea) as (x1 & E1 & A1 & W1a & W2a).
    rewrite (gexec_mono_le _ (n + Nat.max (gk a) (gk b)) _ _ _ E1 ltac:(lia)).
    destruct (IH _ _ _ _ Cb W1a W2a A1 E) as (y1 & Ey & Ay & Wy1 & Wy2).
    exists y1; split; [eapply gexec_mono_le; [exact Ey|lia]|auto].
  - apply andb_true_iff in C; destruct C as [C Cb]; apply andb_true_iff in C; destruct C as [R Ca].
    apply negb_true_iff in R; rewrite (geval_agree m1 m2 e W1 W2 A R).
    destruct (Z.eqb (geval m2 e) 0).
    + destruct (IH _ _ _ _ Cb W1 W2 A E) as (y1 & Ey & Ay & Wy1 & Wy2).
      exists y1; split; [eapply gexec_mono_le; [exact Ey|lia]|auto].
    + destruct (IH _ _ _ _ Ca W1 W2 A E) as (y1 & Ey & Ay & Wy1 & Wy2).
      exists y1; split; [eapply gexec_mono_le; [exact Ey|lia]|auto].
  - apply andb_true_iff in C; destruct C as [R Cb]; apply negb_true_iff in R.
    rewrite (geval_agree m1 m2 e W1 W2 A R).
    destruct (Z.eqb (geval m2 e) 0).
    + inversion E; subst; eauto.
    + destruct (gexec n (erase b) m2) as [x2|] eqn:Eb; [|discriminate].
      destruct (IH _ _ _ _ Cb W1 W2 A Eb) as (x1 & E1 & A1 & W1a & W2a).
      rewrite E1.
      assert (Cw : chk false (SWhile e b) = true) by (simpl; rewrite R, Cb; auto).
      destruct (IH _ _ _ _ Cw W1a W2a A1 E) as (y1 & Ey & Ay & Wy1 & Wy2).
      exists y1; split; auto.
Qed.

(** Two-execution non-interference of ghost code (erasure soundness). *)
Definition erasure_spec (s : gstmt) : Prop :=
  (forall n m1 m2 m1', wt m1 -> wt m2 -> agree m1 m2 -> gexec n s m1 = Some m1' ->
     exists n' m2', gexec n' (erase s) m2 = Some m2' /\ agree m1' m2') /\
  (forall n m1 m2 m2', wt m1 -> wt m2 -> agree m1 m2 -> gexec n (erase s) m2 = Some m2' ->
     exists n' m1', gexec n' s m1 = Some m1' /\ agree m1' m2').

Theorem ghost_erasure_sound : forall s, ghost_check s = true -> erasure_spec s.
Proof.
  intros s C; split.
  - intros n m1 m2 m1' W1 W2 A E.
    destruct (erase_forward n s m1 m2 m1' C W1 W2 A E) as (m2' & E2 & A2 & _); eauto.
  - intros n m1 m2 m2' W1 W2 A E.
    destruct (erase_backward n s m1 m2 m2' C W1 W2 A E) as (m1' & E1 & A1 & _); eauto.
Qed.

(** The verified checker is stricter than the upstream one. *)
Lemma ghost_leaf_body_up : forall s, ghost_leaf s = true -> ghost_body_up s = true.
Proof.
  induction s as [|[lv e|p x|lv e|lv e|g]|a IHa|a IHa b IHb|e a IHa b IHb|e b IHb];
    simpl; intros H; auto; try discriminate;
    apply andb_true_iff in H; destruct H; rewrite ?IHa, ?IHb; auto.
Qed.

Lemma chk_g_upstream : forall s, chk_g false s = true -> chk_g true s = true.
Proof.
  induction s as [|[lv e|p x|lv e|lv e|g]|a IHa|a IHa b IHb|e a IHa b IHb|e b IHb];
    simpl; intros H; auto; try discriminate.
  - destruct (gf_find fe g); auto using ghost_leaf_body_up.
  - apply andb_true_iff in H; destruct H; rewrite IHa, IHb; auto.
  - apply andb_true_iff in H; destruct H; rewrite IHa, IHb; auto.
Qed.

Theorem ghost_check_refines_upstream : forall s, ghost_check s = true -> ghost_check_upstream s = true.
Proof.
  unfold ghost_check, ghost_check_upstream.
  induction s as [|i|a|a IHa b IHb|e a IHa b IHb|e b IHb]; simpl; intros H; auto using chk_g_upstream.
  - apply andb_true_iff in H; destruct H; rewrite IHa, IHb; auto.
  - apply andb_true_iff in H; destruct H as [H Hb]; apply andb_true_iff in H; destruct H as [R Ha].
    rewrite R, IHa, IHb; auto.
  - apply andb_true_iff in H; destruct H as [R Hb]; rewrite R, IHb; auto.
Qed.

End GHOST.
