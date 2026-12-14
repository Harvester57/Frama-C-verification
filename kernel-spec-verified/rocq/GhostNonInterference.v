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
    | SWhileVar vid e b =>
      if Z.eqb (geval m e) 0 then Some m
      else match gexec f b m with Some m1 => gexec f (SWhileVar vid e b) m1 | None => None end
    end
  end.

Fixpoint erase (s : gstmt) : gstmt :=
  match s with
  | SGhost _ => SSkip
  | SSeq a b => SSeq (erase a) (erase b)
  | SIf e a b => SIf e (erase a) (erase b)
  | SWhile e b => SWhile e (erase b)
  | SWhileVar vid e b => SWhileVar vid e (erase b)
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
  | SWhile _ _ | SWhileVar _ _ _ => false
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
  | SWhile _ b | SWhileVar _ _ b => ghost_body_up b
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
  | SWhile e b | SWhileVar _ e b => q && negb (const_true e) && chk_g q b
  end.

Fixpoint chk (q : bool) (s : gstmt) : bool :=
  match s with
  | SSkip => true
  | SInstr i => instr_ok_ng i
  | SGhost a => chk_g q a
  | SSeq a b => chk q a && chk q b
  | SIf e a b => negb (reads_ghost e) && chk q a && chk q b
  | SWhile e b | SWhileVar _ e b => negb (reads_ghost e) && chk q b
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
  | SWhile _ b | SWhileVar _ _ b => S (leaf_depth b)
  | _ => 1%nat
  end.

Fixpoint gdepth (s : gstmt) : nat :=
  match s with
  | SInstr (ICall g) => S (match gf_find fe g with Some b => leaf_depth b | None => O end)
  | SGhost a => S (gdepth a)
  | SSeq a b | SIf _ a b => S (Nat.max (gdepth a) (gdepth b))
  | SWhile _ b | SWhileVar _ _ b => S (gdepth b)
  | _ => 1%nat
  end.

Lemma leaf_frame : forall n s m m', ghost_leaf s = true -> wt m -> gexec n s m = Some m' ->
  agree m m' /\ wt m'.
Proof.
  induction n as [|n IH]; intros s m m' L W E; [discriminate|].
  destruct s as [|[lv e|p x|lv e|lv e|g]|a|a b|e a b|e b|vid e b]; simpl in *; try discriminate.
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
  induction s as [|[lv e|p x|lv e|lv e|g]|a IHa|a IHa b IHb|e a IHa b IHb|e b IHb|vid e b IHb];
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
  destruct s as [|[lv e|p x|lv e|lv e|g]|a|a b|e a b|e b|vid e b]; simpl in *; try discriminate.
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
  induction s as [|[lv e|p x|lv e|lv e|g]|a IHa|a IHa b IHb|e a IHa b IHb|e b IHb|vid e b IHb];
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
  simpl in *; destruct s as [|[lv e|p x|lv e|lv e|g]|a|a b|e a b|e b|vid e b]; auto.
  - destruct (gf_find fe g); auto.
  - destruct (gexec n a m) as [m1|] eqn:Ea; [|discriminate]; rewrite (IH _ _ _ Ea); auto.
  - destruct (Z.eqb (geval m e) 0); auto.
  - destruct (Z.eqb (geval m e) 0); auto.
    destruct (gexec n b m) as [m1|] eqn:Eb; [|discriminate]; rewrite (IH _ _ _ Eb); auto.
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
  destruct s as [|[lv e|p x|lv e|lv e|g]|a|a b|e a b|e b|vid e b]; simpl in C, E |- *; try discriminate.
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
  - apply andb_true_iff in C; destruct C as [R Cb]; apply negb_true_iff in R.
    rewrite <- (geval_agree m1 m2 e W1 W2 A R).
    destruct (Z.eqb (geval m1 e) 0).
    + inversion E; subst; eauto.
    + destruct (gexec n b m1) as [x1|] eqn:Eb; [|discriminate].
      destruct (IH _ _ _ _ Cb W1 W2 A Eb) as (x2 & E2 & A2 & W1a & W2a); rewrite E2.
      assert (Cw : chk false (SWhileVar vid e b) = true) by (simpl; rewrite R, Cb; auto).
      destruct (IH _ _ _ _ Cw W1a W2a A2 E) as (y2 & Ey & Ay & Wy1 & Wy2).
      exists y2; split; auto.
Qed.

(** Ghost fuel bound of a program: the depth of its deepest ghost block. *)
Fixpoint gk (s : gstmt) : nat :=
  match s with
  | SGhost a => gdepth a
  | SSeq a b | SIf _ a b => Nat.max (gk a) (gk b)
  | SWhile _ b | SWhileVar _ _ b => gk b
  | _ => O
  end.

(** Direction 2: an execution of the erased program is matched by the
    instrumented program (ghost code terminates). *)
Lemma erase_backward : forall n s m1 m2 m2', chk false s = true -> wt m1 -> wt m2 -> agree m1 m2 ->
  gexec n (erase s) m2 = Some m2' ->
  exists m1', gexec (n + gk s) s m1 = Some m1' /\ agree m1' m2' /\ wt m1' /\ wt m2'.
Proof.
  induction n as [|n IH]; intros s m1 m2 m2' C W1 W2 A E; [discriminate|].
  destruct s as [|[lv e|p x|lv e|lv e|g]|a|a b|e a b|e b|vid e b]; simpl in C, E |- *; try discriminate.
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
  - apply andb_true_iff in C; destruct C as [R Cb]; apply negb_true_iff in R.
    rewrite (geval_agree m1 m2 e W1 W2 A R).
    destruct (Z.eqb (geval m2 e) 0).
    + inversion E; subst; eauto.
    + destruct (gexec n (erase b) m2) as [x2|] eqn:Eb; [|discriminate].
      destruct (IH _ _ _ _ Cb W1 W2 A Eb) as (x1 & E1 & A1 & W1a & W2a).
      rewrite E1.
      assert (Cw : chk false (SWhileVar vid e b) = true) by (simpl; rewrite R, Cb; auto).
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
  induction s as [|[lv e|p x|lv e|lv e|g]|a IHa|a IHa b IHb|e a IHa b IHb|e b IHb|vid e b IHb];
    simpl; intros H; auto; try discriminate;
    apply andb_true_iff in H; destruct H; rewrite ?IHa, ?IHb; auto.
Qed.

Lemma chk_g_upstream : forall s, chk_g false s = true -> chk_g true s = true.
Proof.
  induction s as [|[lv e|p x|lv e|lv e|g]|a IHa|a IHa b IHb|e a IHa b IHb|e b IHb|vid e b IHb];
    simpl; intros H; auto; try discriminate.
  - destruct (gf_find fe g); auto using ghost_leaf_body_up.
  - apply andb_true_iff in H; destruct H; rewrite IHa, IHb; auto.
  - apply andb_true_iff in H; destruct H; rewrite IHa, IHb; auto.
Qed.

Theorem ghost_check_refines_upstream : forall s, ghost_check s = true -> ghost_check_upstream s = true.
Proof.
  unfold ghost_check, ghost_check_upstream.
  induction s as [|i|a|a IHa b IHb|e a IHa b IHb|e b IHb|vid e b IHb]; simpl; intros H; auto using chk_g_upstream.
  - apply andb_true_iff in H; destruct H; rewrite IHa, IHb; auto.
  - apply andb_true_iff in H; destruct H as [H Hb]; apply andb_true_iff in H; destruct H as [R Ha].
    rewrite R, IHa, IHb; auto.
  - apply andb_true_iff in H; destruct H as [R Hb]; rewrite R, IHb; auto.
  - apply andb_true_iff in H; destruct H as [R Hb]; rewrite R, IHb; auto.
Qed.

End GHOST.

(* ========================================================================= *)
(* Termination-aware ghost checking (loop variant + decreases recursion)     *)
(* ========================================================================= *)

Section GHOST_TERM.

Variable gi : ginfo.
Variable tfe : gtfenv.

Let fe : gfenv := gtf_to_gfenv tfe.

Lemma strong_ind_nat : forall P : nat -> Prop,
  (forall n, (forall m, (m < n)%nat -> P m) -> P n) -> forall n, P n.
Proof.
  intros P H n.
  assert (Hle : forall k, (k <= n)%nat -> P k).
  - induction n as [|n IH]; intros k Hk; apply H; intros m Hm; [lia | apply IH; lia].
  - apply Hle; lia.
Qed.

Lemma gf_find_gtf_find : forall g,
  gf_find fe g = match gtf_find tfe g with Some fg => Some (gft_body fg) | None => None end.
Proof.
  intro g; unfold fe, gtf_to_gfenv; induction tfe as [|e r IH]; simpl; auto.
  destruct (Z.eqb (gft_id e) g); auto.
Qed.

(** Direct ghost calls occurring syntactically in a statement. *)
Fixpoint stmt_calls (s : gstmt) : list Z :=
  match s with
  | SSkip => []
  | SInstr (ICall g) => [g]
  | SInstr _ => []
  | SGhost a => stmt_calls a
  | SSeq a b | SIf _ a b => stmt_calls a ++ stmt_calls b
  | SWhile _ b | SWhileVar _ _ b => stmt_calls b
  end.

(** Ghost calls appearing inside any [SGhost] block of a mixed program. *)
Fixpoint ghost_root_calls (s : gstmt) : list Z :=
  match s with
  | SGhost a => stmt_calls a
  | SSeq a b | SIf _ a b => ghost_root_calls a ++ ghost_root_calls b
  | SWhile _ b | SWhileVar _ _ b => ghost_root_calls b
  | _ => []
  end.

Fixpoint z_mem (x : Z) (l : list Z) : bool :=
  match l with
  | [] => false
  | y :: r => Z.eqb x y || z_mem x r
  end.

Lemma z_mem_iff : forall x l, z_mem x l = true <-> In x l.
Proof.
  intros x l; induction l as [|y r IH]; simpl; [split; [discriminate | contradiction]|].
  rewrite orb_true_iff, Z.eqb_eq, IH; split; intros [H|H]; subst; auto.
Qed.

Lemma z_mem_false_iff : forall x l, z_mem x l = false <-> ~ In x l.
Proof.
  intros x l; rewrite <- not_true_iff_false, z_mem_iff; tauto.
Qed.

Definition direct_callees (g : Z) : list Z :=
  match gtf_find tfe g with
  | Some fg => stmt_calls (gft_body fg)
  | None => []
  end.

Fixpoint add_unique (acc xs : list Z) : list Z :=
  match xs with
  | [] => acc
  | x :: r => add_unique (if z_mem x acc then acc else x :: acc) r
  end.

Lemma add_unique_In : forall xs acc y,
  In y (add_unique acc xs) <-> In y acc \/ In y xs.
Proof.
  induction xs as [|x r IH]; intros acc y; simpl; [tauto|].
  rewrite IH; destruct (z_mem x acc) eqn:E; simpl.
  - apply z_mem_iff in E; split; [tauto | intros [H|[<-|H]]; auto].
  - tauto.
Qed.

Lemma add_unique_NoDup : forall xs acc, NoDup acc -> NoDup (add_unique acc xs).
Proof.
  induction xs as [|x r IH]; intros acc ND; simpl; [exact ND|].
  apply IH; destruct (z_mem x acc) eqn:E; [exact ND|].
  constructor; [apply z_mem_false_iff; exact E | exact ND].
Qed.

Fixpoint reach_iter (fuel : nat) (vis : list Z) : list Z :=
  match fuel with
  | O => vis
  | S k =>
    let next := add_unique vis (flat_map direct_callees vis) in
    if Nat.eqb (length next) (length vis) then vis
    else reach_iter k next
  end.

Lemma reach_iter_NoDup : forall k vis, NoDup vis -> NoDup (reach_iter k vis).
Proof.
  induction k as [|k IH]; intros vis ND; simpl; [exact ND|].
  destruct (Nat.eqb (length (add_unique vis (flat_map direct_callees vis))) (length vis));
    [exact ND | apply IH, add_unique_NoDup; exact ND].
Qed.

Lemma reach_iter_sub : forall k vis y, In y vis -> In y (reach_iter k vis).
Proof.
  induction k as [|k IH]; intros vis y Hy; simpl; [exact Hy|].
  destruct (Nat.eqb (length (add_unique vis (flat_map direct_callees vis))) (length vis));
    [exact Hy | apply IH; rewrite add_unique_In; left; exact Hy].
Qed.

Definition closed_under_calls (vis : list Z) : bool :=
  forallb (fun g => forallb (fun h => z_mem h vis) (direct_callees g)) vis.

Lemma closed_under_calls_spec : forall vis,
  closed_under_calls vis = true ->
  forall g h, In g vis -> In h (direct_callees g) -> In h vis.
Proof.
  intros vis Hc g h Hg Hh; unfold closed_under_calls in Hc.
  rewrite forallb_forall in Hc; specialize (Hc g Hg).
  rewrite forallb_forall in Hc; apply z_mem_iff; exact (Hc h Hh).
Qed.

Lemma reach_iter_closed_bound : forall S,
  closed_under_calls S = true ->
  forall k vis, incl vis S -> incl (reach_iter k vis) S.
Proof.
  intros S Hs; induction k as [|k IH]; intros vis Hinc; simpl; [exact Hinc|].
  destruct (Nat.eqb (length (add_unique vis (flat_map direct_callees vis))) (length vis));
    [exact Hinc|].
  apply IH; intros y Hy; apply add_unique_In in Hy; destruct Hy as [Hy|Hy]; [auto|].
  apply in_flat_map in Hy; destruct Hy as [g [Hg Hy]].
  eapply closed_under_calls_spec; [exact Hs | apply Hinc; exact Hg | exact Hy].
Qed.

Definition reachable_funs (roots : list Z) : list Z :=
  reach_iter (S (length tfe)) (add_unique [] roots).

Definition reach_pos (g : Z) : list Z :=
  reach_iter (S (length tfe)) (add_unique [] (direct_callees g)).

Definition reach_refl (g : Z) : list Z :=
  if z_mem g (reach_pos g) then reach_pos g else g :: reach_pos g.

Lemma reach_pos_NoDup : forall g, NoDup (reach_pos g).
Proof. intro g; apply reach_iter_NoDup, add_unique_NoDup; constructor. Qed.

Lemma reach_refl_NoDup : forall g, NoDup (reach_refl g).
Proof.
  intro g; unfold reach_refl; destruct (z_mem g (reach_pos g)) eqn:E;
    [apply reach_pos_NoDup | constructor; [apply z_mem_false_iff; exact E | apply reach_pos_NoDup]].
Qed.

Lemma reach_refl_In : forall g x, In x (reach_refl g) <-> x = g \/ In x (reach_pos g).
Proof.
  intros g x; unfold reach_refl; destruct (z_mem g (reach_pos g)) eqn:E; simpl.
  - apply z_mem_iff in E; split; [right; exact H | intros [->|H]; assumption].
  - split; [intros [<-|H]; [left; reflexivity | right; exact H]
          | intros [->|H]; [left; reflexivity | right; exact H]].
Qed.

Lemma reach_pos_step : forall f g, In g (direct_callees f) -> In g (reach_pos f).
Proof.
  intros f g Hg; unfold reach_pos; apply reach_iter_sub; rewrite add_unique_In; right; exact Hg.
Qed.

Lemma reach_pos_trans : forall f g,
  closed_under_calls (reach_pos f) = true ->
  In g (direct_callees f) ->
  incl (reach_pos g) (reach_pos f).
Proof.
  intros f g Hf Hfg; unfold reach_pos at 1.
  apply reach_iter_closed_bound; [exact Hf|].
  intros y Hy; apply add_unique_In in Hy; destruct Hy as [[]|Hy].
  eapply closed_under_calls_spec; [exact Hf | apply reach_pos_step; exact Hfg | exact Hy].
Qed.

Lemma reach_refl_incl : forall f g,
  closed_under_calls (reach_pos f) = true ->
  In g (direct_callees f) ->
  incl (reach_refl g) (reach_refl f).
Proof.
  intros f g Hf Hfg x Hx; apply reach_refl_In in Hx; apply reach_refl_In; right.
  destruct Hx as [->|Hx].
  - apply reach_pos_step; exact Hfg.
  - eapply reach_pos_trans; eauto.
Qed.

Lemma reach_refl_lt_nonrec : forall f g,
  closed_under_calls (reach_pos f) = true ->
  In g (direct_callees f) ->
  z_mem f (reach_pos g) = false ->
  (length (reach_refl g) < length (reach_refl f))%nat.
Proof.
  intros f g Hf Hfg Hno.
  apply z_mem_false_iff in Hno.
  assert (Hneq : f <> g).
  { intro Heq; subst; apply Hno; apply reach_pos_step; exact Hfg. }
  assert (Hnotin : ~ In f (reach_refl g)).
  { intro Hin; apply reach_refl_In in Hin; destruct Hin as [Heq|Hin]; [exact (Hneq Heq) | exact (Hno Hin)]. }
  assert (Hnd : NoDup (f :: reach_refl g)) by (constructor; [exact Hnotin | apply reach_refl_NoDup]).
  assert (Hinc : incl (f :: reach_refl g) (reach_refl f)).
  { intros x [<-|Hx]; [apply reach_refl_In; left; reflexivity | eapply reach_refl_incl; eauto]. }
  pose proof (NoDup_incl_length Hnd Hinc) as Hlen; simpl in Hlen; lia.
Qed.

Lemma reach_refl_le : forall f g,
  closed_under_calls (reach_pos f) = true ->
  In g (direct_callees f) ->
  (length (reach_refl g) <= length (reach_refl f))%nat.
Proof.
  intros f g Hf Hfg.
  eapply NoDup_incl_length; [apply reach_refl_NoDup | eapply reach_refl_incl; eauto].
Qed.

(* ------------------------------------------------------------------------- *)
(* Termination-aware ghost checker                                           *)
(* ------------------------------------------------------------------------- *)

Fixpoint chk_g_body (s : gstmt) : bool :=
  match s with
  | SSkip => true
  | SInstr (ISet lv _) | SInstr (IBuiltin lv _) | SInstr (IAsm lv _) => lv_ok_g gi lv
  | SInstr (IAddr p x) => addr_ok gi p x && gi_ghost gi p
  | SInstr (ICall g) =>
    match gtf_find tfe g with
    | Some fg => gft_terminates_ok fg
    | None => false
    end
  | SGhost a => chk_g_body a
  | SSeq a b | SIf _ a b => chk_g_body a && chk_g_body b
  | SWhile _ _ => false
  | SWhileVar _ _ b => chk_g_body b
  end.

Fixpoint chk_mixed_term (s : gstmt) : bool :=
  match s with
  | SSkip => true
  | SInstr i => instr_ok_ng gi i
  | SGhost a => chk_g_body a
  | SSeq a b => chk_mixed_term a && chk_mixed_term b
  | SIf e a b => negb (reads_ghost gi e) && chk_mixed_term a && chk_mixed_term b
  | SWhile e b | SWhileVar _ e b => negb (reads_ghost gi e) && chk_mixed_term b
  end.

Definition gfun_ok (g : Z) : bool :=
  match gtf_find tfe g with
  | Some fg =>
    gft_terminates_ok fg &&
    chk_g_body (gft_body fg) &&
    closed_under_calls (reach_pos g) &&
    (gft_has_decreases fg || negb (z_mem g (reach_pos g)))
  | None => false
  end.

Definition ghost_check_term (s : gstmt) : bool :=
  let vis := reachable_funs (ghost_root_calls s) in
  chk_mixed_term s &&
  closed_under_calls vis &&
  forallb gfun_ok vis.

(* ------------------------------------------------------------------------- *)
(* Frame preservation (unconditional: requires no termination obligations)   *)
(* ------------------------------------------------------------------------- *)

Lemma gfun_ok_unpack : forall g,
  gfun_ok g = true ->
  exists fg,
    gtf_find tfe g = Some fg /\
    gft_terminates_ok fg = true /\
    chk_g_body (gft_body fg) = true /\
    closed_under_calls (reach_pos g) = true /\
    (gft_has_decreases fg = true \/ z_mem g (reach_pos g) = false).
Proof.
  intros g H; unfold gfun_ok in H; destruct (gtf_find tfe g) as [fg|] eqn:Ef; [|discriminate].
  apply andb_true_iff in H; destruct H as [H Hdec].
  apply andb_true_iff in H; destruct H as [H Hcl].
  apply andb_true_iff in H; destruct H as [Htok Hbody].
  exists fg; repeat split; auto.
  apply orb_true_iff in Hdec; destruct Hdec as [Hd|Hn]; [left; exact Hd | right; apply negb_true_iff; exact Hn].
Qed.

Lemma ghost_term_frame_aux : forall vis,
  closed_under_calls vis = true ->
  forallb gfun_ok vis = true ->
  forall n s m m',
    chk_g_body s = true ->
    incl (stmt_calls s) vis ->
    wt gi m ->
    gexec fe n s m = Some m' ->
    agree gi m m' /\ wt gi m'.
Proof.
  intros vis Hcl Hall; induction n as [|n IH]; intros s m m' Hc Hinc W E; [discriminate|].
  destruct s as [|[lv e|p x|lv e|lv e|g]|a|a b|e a b|e b|vid e b]; simpl in *; try discriminate.
  - inversion E; subst; auto using agree_refl.
  - inversion E; subst; destruct (gloc_g gi m lv W Hc);
      split; [apply upd_ghost_agree; auto | apply upd_wt_nonptr; auto].
  - inversion E; subst; apply andb_true_iff in Hc; destruct Hc as [A G];
      split; [apply upd_ghost_agree; auto | apply upd_wt_addr; auto].
  - inversion E; subst; destruct (gloc_g gi m lv W Hc);
      split; [apply upd_ghost_agree; auto | apply upd_wt_nonptr; auto].
  - inversion E; subst; destruct (gloc_g gi m lv W Hc);
      split; [apply upd_ghost_agree; auto | apply upd_wt_nonptr; auto].
  - assert (Hg : In g vis) by (apply Hinc; left; reflexivity).
    rewrite forallb_forall in Hall; destruct (gfun_ok_unpack g (Hall g Hg)) as (fg & Ef & _ & Hb & _ & _).
    rewrite gf_find_gtf_find, Ef in E.
    apply (IH (gft_body fg) m m' Hb); auto.
    intros h Hh; eapply closed_under_calls_spec; [exact Hcl | exact Hg | unfold direct_callees; rewrite Ef; exact Hh].
  - eapply IH; eauto.
  - apply andb_true_iff in Hc; destruct Hc as [Ha Hb].
    destruct (gexec fe n a m) as [m1|] eqn:Ea; [|discriminate].
    assert (Hia : incl (stmt_calls a) vis) by (intros x Hx; apply Hinc, in_or_app; left; exact Hx).
    assert (Hib : incl (stmt_calls b) vis) by (intros x Hx; apply Hinc, in_or_app; right; exact Hx).
    destruct (IH a m m1 Ha Hia W Ea) as [A1 W1].
    destruct (IH b m1 m' Hb Hib W1 E) as [A2 W2].
    split; eauto using agree_trans.
  - apply andb_true_iff in Hc; destruct Hc as [Ha Hb].
    assert (Hia : incl (stmt_calls a) vis) by (intros x Hx; apply Hinc, in_or_app; left; exact Hx).
    assert (Hib : incl (stmt_calls b) vis) by (intros x Hx; apply Hinc, in_or_app; right; exact Hx).
    destruct (Z.eqb (geval m e) 0); eauto.
  - destruct (Z.eqb (geval m e) 0).
    + inversion E; subst; auto using agree_refl.
    + destruct (gexec fe n b m) as [m1|] eqn:Eb; [|discriminate].
      destruct (IH b m m1 Hc Hinc W Eb) as [A1 W1].
      destruct (IH (SWhileVar vid e b) m1 m' Hc Hinc W1 E) as [A2 W2].
      split; eauto using agree_trans.
Qed.

Theorem ghost_term_frame : forall n s m m',
  ghost_check_term (SGhost s) = true ->
  wt gi m ->
  gexec fe n s m = Some m' ->
  agree gi m m' /\ wt gi m'.
Proof.
  intros n s m m' H W E; unfold ghost_check_term in H; simpl in H.
  apply andb_true_iff in H; destruct H as [H Hall].
  apply andb_true_iff in H; destruct H as [Hc Hcl].
  eapply ghost_term_frame_aux; [exact Hcl | exact Hall | exact Hc | | exact W | exact E].
  intros x Hx; unfold reachable_funs; apply reach_iter_sub; rewrite add_unique_In; right; exact Hx.
Qed.

(* ------------------------------------------------------------------------- *)
(* WP termination proof obligations (loop variant + decreases)               *)
(* ------------------------------------------------------------------------- *)

Inductive sub_gstmt : gstmt -> gstmt -> Prop :=
| Sub_refl : forall s, sub_gstmt s s
| Sub_ghost : forall w a, sub_gstmt w a -> sub_gstmt w (SGhost a)
| Sub_seq1 : forall w a b, sub_gstmt w a -> sub_gstmt w (SSeq a b)
| Sub_seq2 : forall w a b, sub_gstmt w b -> sub_gstmt w (SSeq a b)
| Sub_if1 : forall w e a b, sub_gstmt w a -> sub_gstmt w (SIf e a b)
| Sub_if2 : forall w e a b, sub_gstmt w b -> sub_gstmt w (SIf e a b)
| Sub_while : forall w e b, sub_gstmt w b -> sub_gstmt w (SWhile e b)
| Sub_while_var : forall w vid e b, sub_gstmt w b -> sub_gstmt w (SWhileVar vid e b).

Inductive reaches_call : gstmt -> gmem -> Z -> gmem -> Prop :=
| RC_Call : forall g m, reaches_call (SInstr (ICall g)) m g m
| RC_Ghost : forall a m0 g m, reaches_call a m0 g m -> reaches_call (SGhost a) m0 g m
| RC_Seq1 : forall a b m0 g m, reaches_call a m0 g m -> reaches_call (SSeq a b) m0 g m
| RC_Seq2 : forall a b m0 f m1 g m,
    gexec fe f a m0 = Some m1 -> reaches_call b m1 g m -> reaches_call (SSeq a b) m0 g m
| RC_IfT : forall e a b m0 g m,
    Z.eqb (geval m0 e) 0 = false -> reaches_call a m0 g m -> reaches_call (SIf e a b) m0 g m
| RC_IfF : forall e a b m0 g m,
    Z.eqb (geval m0 e) 0 = true -> reaches_call b m0 g m -> reaches_call (SIf e a b) m0 g m
| RC_WhileBody : forall e b m0 g m,
    Z.eqb (geval m0 e) 0 = false -> reaches_call b m0 g m -> reaches_call (SWhile e b) m0 g m
| RC_WhileNext : forall e b m0 f m1 g m,
    Z.eqb (geval m0 e) 0 = false -> gexec fe f b m0 = Some m1 ->
    reaches_call (SWhile e b) m1 g m -> reaches_call (SWhile e b) m0 g m
| RC_WhileVarBody : forall vid e b m0 g m,
    Z.eqb (geval m0 e) 0 = false -> reaches_call b m0 g m -> reaches_call (SWhileVar vid e b) m0 g m
| RC_WhileVarNext : forall vid e b m0 f m1 g m,
    Z.eqb (geval m0 e) 0 = false -> gexec fe f b m0 = Some m1 ->
    reaches_call (SWhileVar vid e b) m1 g m -> reaches_call (SWhileVar vid e b) m0 g m.

(** WP loop-variant proof obligation for [SWhileVar vid e b]: whenever the
    loop guard is non-zero in a well-typed state and one iteration terminates,
    the integer variant [lv vid] is non-negative and strictly decreases. *)
Definition loop_var_ok (lv : Z -> gmem -> Z) (vid : Z) (e : gexpr) (b : gstmt) : Prop :=
  forall m f m',
    wt gi m ->
    Z.eqb (geval m e) 0 = false ->
    gexec fe f b m = Some m' ->
    0 <= lv vid m /\ lv vid m' < lv vid m.

(** WP recursion-variant ([decreases]) proof obligation: whenever a recursive
    ghost function [f] reaches a call to [g] in its recursive cluster
    ([z_mem f (reach_pos g) = true]) and both carry [decreases] with
    unconditional [terminates], [dec f m0 >= 0] and [dec g m < dec f m0]. *)
Definition decreases_ok (dec : Z -> gmem -> Z) : Prop :=
  forall f fg g gg m0 m,
    gtf_find tfe f = Some fg ->
    gtf_find tfe g = Some gg ->
    gft_has_decreases fg = true ->
    gft_has_decreases gg = true ->
    gft_terminates_ok fg = true ->
    gft_terminates_ok gg = true ->
    z_mem f (reach_pos g) = true ->
    wt gi m0 ->
    reaches_call (gft_body fg) m0 g m ->
    0 <= dec f m0 /\ dec g m < dec f m0.

Definition all_loop_vars_ok (lv : Z -> gmem -> Z) (s : gstmt) : Prop :=
  (forall vid e b, sub_gstmt (SWhileVar vid e b) s -> loop_var_ok lv vid e b) /\
  (forall g fg vid e b,
     In g (reachable_funs (ghost_root_calls s)) ->
     gtf_find tfe g = Some fg ->
     gft_terminates_ok fg = true ->
     sub_gstmt (SWhileVar vid e b) (gft_body fg) ->
     loop_var_ok lv vid e b).

Definition term_obligations (lv dec : Z -> gmem -> Z) (s : gstmt) : Prop :=
  all_loop_vars_ok lv s /\ decreases_ok dec.

(* ------------------------------------------------------------------------- *)
(* Termination of variant-annotated loops and decreases-annotated recursion  *)
(* ------------------------------------------------------------------------- *)

Lemma ghost_stmt_terminates_given_calls :
  forall vis lv,
    closed_under_calls vis = true ->
    forallb gfun_ok vis = true ->
    forall s,
      chk_g_body s = true ->
      incl (stmt_calls s) vis ->
      (forall vid e b, sub_gstmt (SWhileVar vid e b) s -> loop_var_ok lv vid e b) ->
      forall m,
        wt gi m ->
        (forall g mc, In g (stmt_calls s) -> wt gi mc -> reaches_call s m g mc ->
           exists n m', gexec fe n (SInstr (ICall g)) mc = Some m') ->
        exists n m', gexec fe n s m = Some m'.
Proof.
  intros vis lv Hcl Hall s;
    induction s as [|[lv0 e|p x|lv0 e|lv0 e|g]|a IHa|a IHa b IHb|e a IHa b IHb|e b IHb|vid e b IHb];
    intros Hc Hinc Hlv m W Hcalls; simpl in *.
  - exists 1%nat, m; reflexivity.
  - exists 1%nat, (upd m (gloc m lv0) (geval m e)); reflexivity.
  - exists 1%nat, (upd m p x); reflexivity.
  - exists 1%nat, (upd m (gloc m lv0) (geval m e)); reflexivity.
  - exists 1%nat, (upd m (gloc m lv0) (geval m e)); reflexivity.
  - apply Hcalls; [left; reflexivity | exact W | constructor].
  - destruct (IHa Hc Hinc
                (fun v e0 b0 Hs => Hlv v e0 b0 (Sub_ghost _ _ Hs))
                m W
                (fun g mc Hg Wc Hrc => Hcalls g mc Hg Wc (RC_Ghost _ _ _ _ Hrc)))
      as (n & m' & En).
    exists (S n), m'; simpl; exact En.
  - apply andb_true_iff in Hc; destruct Hc as [Ha Hb].
    assert (Hia : incl (stmt_calls a) vis) by (intros x Hx; apply Hinc, in_or_app; left; exact Hx).
    assert (Hib : incl (stmt_calls b) vis) by (intros x Hx; apply Hinc, in_or_app; right; exact Hx).
    destruct (IHa Ha Hia
                (fun v e0 b0 Hs => Hlv v e0 b0 (Sub_seq1 _ _ _ Hs))
                m W
                (fun g mc Hg Wc Hrc =>
                   Hcalls g mc (in_or_app _ _ _ (or_introl Hg)) Wc (RC_Seq1 _ _ _ _ _ Hrc)))
      as (n1 & m1 & E1).
    destruct (ghost_term_frame_aux vis Hcl Hall n1 a m m1 Ha Hia W E1) as [_ W1].
    destruct (IHb Hb Hib
                (fun v e0 b0 Hs => Hlv v e0 b0 (Sub_seq2 _ _ _ Hs))
                m1 W1
                (fun g mc Hg Wc Hrc =>
                   Hcalls g mc (in_or_app _ _ _ (or_intror Hg)) Wc (RC_Seq2 _ _ _ _ _ _ _ E1 Hrc)))
      as (n2 & m2 & E2).
    exists (S (Nat.max n1 n2)), m2; simpl.
    rewrite (gexec_mono_le fe n1 (Nat.max n1 n2) a m m1 E1 ltac:(lia)).
    eapply gexec_mono_le; [exact E2 | lia].
  - apply andb_true_iff in Hc; destruct Hc as [Ha Hb].
    assert (Hia : incl (stmt_calls a) vis) by (intros x Hx; apply Hinc, in_or_app; left; exact Hx).
    assert (Hib : incl (stmt_calls b) vis) by (intros x Hx; apply Hinc, in_or_app; right; exact Hx).
    destruct (Z.eqb (geval m e) 0) eqn:Econd.
    + destruct (IHb Hb Hib
                  (fun v e0 b0 Hs => Hlv v e0 b0 (Sub_if2 _ _ _ _ Hs))
                  m W
                  (fun g mc Hg Wc Hrc =>
                     Hcalls g mc (in_or_app _ _ _ (or_intror Hg)) Wc (RC_IfF _ _ _ _ _ _ Econd Hrc)))
        as (n & m' & En).
      exists (S n), m'; simpl; rewrite Econd; exact En.
    + destruct (IHa Ha Hia
                  (fun v e0 b0 Hs => Hlv v e0 b0 (Sub_if1 _ _ _ _ Hs))
                  m W
                  (fun g mc Hg Wc Hrc =>
                     Hcalls g mc (in_or_app _ _ _ (or_introl Hg)) Wc (RC_IfT _ _ _ _ _ _ Econd Hrc)))
        as (n & m' & En).
      exists (S n), m'; simpl; rewrite Econd; exact En.
  - discriminate.
  - assert (Hloop : loop_var_ok lv vid e b) by (apply Hlv; constructor).
    assert (Hlv_b : forall v e0 b0, sub_gstmt (SWhileVar v e0 b0) b -> loop_var_ok lv v e0 b0)
      by (intros v e0 b0 Hs; apply Hlv; apply Sub_while_var; exact Hs).
    remember (Z.to_nat (lv vid m + 1)) as k eqn:Hk.
    revert m W Hcalls Hk.
    induction k as [k IHk] using strong_ind_nat; intros m W Hcalls Hk.
    destruct (Z.eqb (geval m e) 0) eqn:Econd.
    + exists 1%nat, m; simpl; rewrite Econd; reflexivity.
    + destruct (IHb Hc Hinc Hlv_b m W
                  (fun g mc Hg Wc Hrc =>
                     Hcalls g mc Hg Wc (RC_WhileVarBody _ _ _ _ _ _ Econd Hrc)))
        as (n1 & m1 & E1).
      destruct (ghost_term_frame_aux vis Hcl Hall n1 b m m1 Hc Hinc W E1) as [_ W1].
      destruct (Hloop m n1 m1 W Econd E1) as [Hnn Hdec].
      assert (Hlt : (Z.to_nat (lv vid m1 + 1) < k)%nat) by lia.
      destruct (IHk (Z.to_nat (lv vid m1 + 1)) Hlt m1 W1
                  (fun g mc Hg Wc Hrc =>
                     Hcalls g mc Hg Wc (RC_WhileVarNext _ _ _ _ _ _ _ _ Econd E1 Hrc))
                  eq_refl)
        as (n2 & m2 & E2).
      exists (S (Nat.max n1 n2)), m2; simpl; rewrite Econd.
      rewrite (gexec_mono_le fe n1 (Nat.max n1 n2) b m m1 E1 ltac:(lia)).
      eapply gexec_mono_le; [exact E2 | lia].
Qed.

Lemma gfun_term_terminates :
  forall vis lv dec,
    closed_under_calls vis = true ->
    forallb gfun_ok vis = true ->
    (forall g fg vid e b, In g vis -> gtf_find tfe g = Some fg ->
       gft_terminates_ok fg = true -> sub_gstmt (SWhileVar vid e b) (gft_body fg) ->
       loop_var_ok lv vid e b) ->
    decreases_ok dec ->
    forall f m0,
      In f vis ->
      wt gi m0 ->
      exists n m', gexec fe n (SInstr (ICall f)) m0 = Some m'.
Proof.
  intros vis lv dec Hcl Hall Hlv Hdec f m0 Hf W0.
  remember (length (reach_refl f)) as r eqn:Hr.
  revert f m0 Hf W0 Hr.
  induction r as [r IHr] using strong_ind_nat; intros f m0 Hf W0 Hr.
  remember (Z.to_nat (dec f m0 + 1)) as d eqn:Hd.
  revert f m0 Hf W0 Hr Hd.
  induction d as [d IHd] using strong_ind_nat; intros f m0 Hf W0 Hr Hd.
  assert (Hokf : gfun_ok f = true) by (rewrite forallb_forall in Hall; exact (Hall f Hf)).
  destruct (gfun_ok_unpack f Hokf) as (fg & Eff & Htokf & Hbodyf & Hclf & Hdecf).
  assert (Hincf : incl (stmt_calls (gft_body fg)) vis).
  { intros g Hg; eapply closed_under_calls_spec; [exact Hcl | exact Hf | unfold direct_callees; rewrite Eff; exact Hg]. }
  destruct (ghost_stmt_terminates_given_calls vis lv Hcl Hall (gft_body fg) Hbodyf Hincf
              (fun v e b Hs => Hlv f fg v e b Hf Eff Htokf Hs)
              m0 W0) as (nb & m' & Eb).
  - intros g mc Hg Wc Hrc.
    assert (Hfg_edge : In g (direct_callees f)) by (unfold direct_callees; rewrite Eff; exact Hg).
    assert (Hg_vis : In g vis) by (exact (Hincf g Hg)).
    destruct (z_mem f (reach_pos g)) eqn:Hcyc.
    + assert (Hokg : gfun_ok g = true) by (rewrite forallb_forall in Hall; exact (Hall g Hg_vis)).
      destruct (gfun_ok_unpack g Hokg) as (gg & Efg & Htokg & _ & Hclg & Hdecg).
      assert (Hfg_self : In f (reach_pos f)).
      { eapply reach_pos_trans; [exact Hclf | exact Hfg_edge | apply z_mem_iff; exact Hcyc]. }
      assert (Hgg_self : In g (reach_pos g)).
      { eapply closed_under_calls_spec; [exact Hclg | apply z_mem_iff; exact Hcyc | exact Hfg_edge]. }
      assert (Hdf : gft_has_decreases fg = true).
      { destruct Hdecf as [Hd1|Hno]; [exact Hd1 | apply z_mem_false_iff in Hno; contradiction]. }
      assert (Hdg : gft_has_decreases gg = true).
      { destruct Hdecg as [Hd1|Hno]; [exact Hd1 | apply z_mem_false_iff in Hno; contradiction]. }
      destruct (Hdec f fg g gg m0 mc Eff Efg Hdf Hdg Htokf Htokg Hcyc W0 Hrc) as [Hnn Hlt_d].
      assert (Hle_r : (length (reach_refl g) <= r)%nat).
      { subst r; apply reach_refl_le; [exact Hclf | exact Hfg_edge]. }
      destruct (le_lt_eq_dec (length (reach_refl g)) r Hle_r) as [Hlt_r|Heq_r].
      * exact (IHr (length (reach_refl g)) Hlt_r g mc Hg_vis Wc eq_refl).
      * exact (IHd (Z.to_nat (dec g mc + 1)) ltac:(lia) g mc Hg_vis Wc (eq_sym Heq_r) eq_refl).
    + assert (Hlt_r : (length (reach_refl g) < r)%nat).
      { subst r; apply reach_refl_lt_nonrec; [exact Hclf | exact Hfg_edge | exact Hcyc]. }
      exact (IHr (length (reach_refl g)) Hlt_r g mc Hg_vis Wc eq_refl).
  - exists (S nb), m'; simpl; rewrite gf_find_gtf_find, Eff; exact Eb.
Qed.

Theorem ghost_term_terminates : forall lv dec s m,
  ghost_check_term (SGhost s) = true ->
  term_obligations lv dec (SGhost s) ->
  wt gi m ->
  exists n m', gexec fe n s m = Some m'.
Proof.
  intros lv dec s m Hchk [Hlv Hdec] W.
  unfold ghost_check_term in Hchk; simpl in Hchk.
  apply andb_true_iff in Hchk; destruct Hchk as [Hchk Hall].
  apply andb_true_iff in Hchk; destruct Hchk as [Hbody Hcl].
  destruct Hlv as [Hlv_s Hlv_f].
  eapply ghost_stmt_terminates_given_calls;
    [exact Hcl | exact Hall | exact Hbody | | | exact W |].
  - intros g Hg; unfold reachable_funs; apply reach_iter_sub; rewrite add_unique_In; right; exact Hg.
  - intros v e b Hs; apply Hlv_s; apply Sub_ghost; exact Hs.
  - intros g mc Hg Wc _.
    eapply gfun_term_terminates; [exact Hcl | exact Hall | exact Hlv_f | exact Hdec | | exact Wc].
    unfold reachable_funs; apply reach_iter_sub; rewrite add_unique_In; right; exact Hg.
Qed.

(* ------------------------------------------------------------------------- *)
(* Two-execution erasure soundness under termination obligations             *)
(* ------------------------------------------------------------------------- *)

Lemma erase_forward_term_aux :
  forall vis,
    closed_under_calls vis = true ->
    forallb gfun_ok vis = true ->
    forall n s m1 m2 m1',
      chk_mixed_term s = true ->
      incl (ghost_root_calls s) vis ->
      wt gi m1 -> wt gi m2 -> agree gi m1 m2 ->
      gexec fe n s m1 = Some m1' ->
      exists m2', gexec fe n (erase s) m2 = Some m2' /\ agree gi m1' m2' /\ wt gi m1' /\ wt gi m2'.
Proof.
  intros vis Hcl Hall; induction n as [|n IH]; intros s m1 m2 m1' C Hinc W1 W2 A E; [discriminate|].
  destruct s as [|[lv e|p x|lv e|lv e|g]|a|a b|e a b|e b|vid e b]; simpl in C, E |- *; try discriminate.
  - inversion E; subst; eauto.
  - inversion E; subst; destruct (ng_instr_step gi m1 m2 lv e W1 W2 A C) as (A' & W1' & W2'); eauto.
  - inversion E; subst; destruct (ng_addr_step gi m1 m2 p x W1 W2 A C) as (A' & W1' & W2'); eauto.
  - inversion E; subst; destruct (ng_instr_step gi m1 m2 lv e W1 W2 A C) as (A' & W1' & W2'); eauto.
  - inversion E; subst; destruct (ng_instr_step gi m1 m2 lv e W1 W2 A C) as (A' & W1' & W2'); eauto.
  - destruct (ghost_term_frame_aux vis Hcl Hall n a m1 m1' C Hinc W1 E) as [Ag Wg].
    exists m2; split; [reflexivity|].
    split; [eapply agree_trans; [apply agree_sym; exact Ag | exact A] | split; assumption].
  - apply andb_true_iff in C; destruct C as [Ca Cb].
    assert (Hia : incl (ghost_root_calls a) vis) by (intros x Hx; apply Hinc, in_or_app; left; exact Hx).
    assert (Hib : incl (ghost_root_calls b) vis) by (intros x Hx; apply Hinc, in_or_app; right; exact Hx).
    destruct (gexec fe n a m1) as [x1|] eqn:Ea; [|discriminate].
    destruct (IH a m1 m2 x1 Ca Hia W1 W2 A Ea) as (x2 & E2 & A2 & W1a & W2a); rewrite E2.
    exact (IH b x1 x2 m1' Cb Hib W1a W2a A2 E).
  - apply andb_true_iff in C; destruct C as [C Cb]; apply andb_true_iff in C; destruct C as [R Ca].
    assert (Hia : incl (ghost_root_calls a) vis) by (intros x Hx; apply Hinc, in_or_app; left; exact Hx).
    assert (Hib : incl (ghost_root_calls b) vis) by (intros x Hx; apply Hinc, in_or_app; right; exact Hx).
    apply negb_true_iff in R; rewrite <- (geval_agree gi m1 m2 e W1 W2 A R).
    destruct (Z.eqb (geval m1 e) 0);
      [exact (IH b m1 m2 m1' Cb Hib W1 W2 A E) | exact (IH a m1 m2 m1' Ca Hia W1 W2 A E)].
  - apply andb_true_iff in C; destruct C as [R Cb]; apply negb_true_iff in R.
    rewrite <- (geval_agree gi m1 m2 e W1 W2 A R).
    destruct (Z.eqb (geval m1 e) 0).
    + inversion E; subst; eauto.
    + destruct (gexec fe n b m1) as [x1|] eqn:Eb; [|discriminate].
      destruct (IH b m1 m2 x1 Cb Hinc W1 W2 A Eb) as (x2 & E2 & A2 & W1a & W2a); rewrite E2.
      assert (Cw : chk_mixed_term (SWhile e b) = true) by (simpl; rewrite R, Cb; auto).
      destruct (IH (SWhile e b) x1 x2 m1' Cw Hinc W1a W2a A2 E) as (y2 & Ey & Ay & Wy1 & Wy2).
      exists y2; split; auto.
  - apply andb_true_iff in C; destruct C as [R Cb]; apply negb_true_iff in R.
    rewrite <- (geval_agree gi m1 m2 e W1 W2 A R).
    destruct (Z.eqb (geval m1 e) 0).
    + inversion E; subst; eauto.
    + destruct (gexec fe n b m1) as [x1|] eqn:Eb; [|discriminate].
      destruct (IH b m1 m2 x1 Cb Hinc W1 W2 A Eb) as (x2 & E2 & A2 & W1a & W2a); rewrite E2.
      assert (Cw : chk_mixed_term (SWhileVar vid e b) = true) by (simpl; rewrite R, Cb; auto).
      destruct (IH (SWhileVar vid e b) x1 x2 m1' Cw Hinc W1a W2a A2 E) as (y2 & Ey & Ay & Wy1 & Wy2).
      exists y2; split; auto.
Qed.

Lemma erase_backward_term_aux :
  forall vis lv dec,
    closed_under_calls vis = true ->
    forallb gfun_ok vis = true ->
    (forall g fg vid e b, In g vis -> gtf_find tfe g = Some fg ->
       gft_terminates_ok fg = true -> sub_gstmt (SWhileVar vid e b) (gft_body fg) ->
       loop_var_ok lv vid e b) ->
    decreases_ok dec ->
    forall n s m1 m2 m2',
      chk_mixed_term s = true ->
      incl (ghost_root_calls s) vis ->
      (forall vid e b, sub_gstmt (SWhileVar vid e b) s -> loop_var_ok lv vid e b) ->
      wt gi m1 -> wt gi m2 -> agree gi m1 m2 ->
      gexec fe n (erase s) m2 = Some m2' ->
      exists n1 m1', gexec fe n1 s m1 = Some m1' /\ agree gi m1' m2' /\ wt gi m1' /\ wt gi m2'.
Proof.
  intros vis lv dec Hcl Hall Hlv_f Hdec;
    induction n as [|n IH]; intros s m1 m2 m2' C Hinc Hlv_s W1 W2 A E; [discriminate|].
  destruct s as [|[lv0 e|p x|lv0 e|lv0 e|g]|a|a b|e a b|e b|vid e b]; simpl in C, E |- *; try discriminate.
  - inversion E; subst; exists 1%nat, m1; eauto.
  - inversion E; subst; destruct (ng_instr_step gi m1 m2 lv0 e W1 W2 A C) as (A' & W1' & W2');
      exists 1%nat, (upd m1 (gloc m1 lv0) (geval m1 e)); eauto.
  - inversion E; subst; destruct (ng_addr_step gi m1 m2 p x W1 W2 A C) as (A' & W1' & W2');
      exists 1%nat, (upd m1 p x); eauto.
  - inversion E; subst; destruct (ng_instr_step gi m1 m2 lv0 e W1 W2 A C) as (A' & W1' & W2');
      exists 1%nat, (upd m1 (gloc m1 lv0) (geval m1 e)); eauto.
  - inversion E; subst; destruct (ng_instr_step gi m1 m2 lv0 e W1 W2 A C) as (A' & W1' & W2');
      exists 1%nat, (upd m1 (gloc m1 lv0) (geval m1 e)); eauto.
  - inversion E; subst.
    destruct (ghost_stmt_terminates_given_calls vis lv Hcl Hall a C Hinc
                (fun v e0 b0 Hs => Hlv_s v e0 b0 (Sub_ghost _ _ Hs))
                m1 W1
                (fun g mc Hg Wc _ =>
                   gfun_term_terminates vis lv dec Hcl Hall Hlv_f Hdec g mc (Hinc g Hg) Wc))
      as (ng & m1' & Eg).
    destruct (ghost_term_frame_aux vis Hcl Hall ng a m1 m1' C Hinc W1 Eg) as [Ag Wg].
    exists (S ng), m1'; split; [simpl; exact Eg|].
    split; [eapply agree_trans; [apply agree_sym; exact Ag | exact A] | split; assumption].
  - apply andb_true_iff in C; destruct C as [Ca Cb].
    assert (Hia : incl (ghost_root_calls a) vis) by (intros x Hx; apply Hinc, in_or_app; left; exact Hx).
    assert (Hib : incl (ghost_root_calls b) vis) by (intros x Hx; apply Hinc, in_or_app; right; exact Hx).
    destruct (gexec fe n (erase a) m2) as [x2|] eqn:Ea; [|discriminate].
    destruct (IH a m1 m2 x2 Ca Hia (fun v e0 b0 Hs => Hlv_s v e0 b0 (Sub_seq1 _ _ _ Hs)) W1 W2 A Ea)
      as (n1 & x1 & E1 & A1 & W1a & W2a).
    destruct (IH b x1 x2 m2' Cb Hib (fun v e0 b0 Hs => Hlv_s v e0 b0 (Sub_seq2 _ _ _ Hs)) W1a W2a A1 E)
      as (n2 & y1 & E2 & A2 & Wy1 & Wy2).
    exists (S (Nat.max n1 n2)), y1; split; [|auto].
    simpl; rewrite (gexec_mono_le fe n1 (Nat.max n1 n2) a m1 x1 E1 ltac:(lia)).
    eapply gexec_mono_le; [exact E2 | lia].
  - apply andb_true_iff in C; destruct C as [C Cb]; apply andb_true_iff in C; destruct C as [R Ca].
    assert (Hia : incl (ghost_root_calls a) vis) by (intros x Hx; apply Hinc, in_or_app; left; exact Hx).
    assert (Hib : incl (ghost_root_calls b) vis) by (intros x Hx; apply Hinc, in_or_app; right; exact Hx).
    apply negb_true_iff in R.
    destruct (Z.eqb (geval m2 e) 0) eqn:Econd.
    + destruct (IH b m1 m2 m2' Cb Hib (fun v e0 b0 Hs => Hlv_s v e0 b0 (Sub_if2 _ _ _ _ Hs)) W1 W2 A E)
        as (n1 & y1 & E1 & A1 & Wy1 & Wy2).
      exists (S n1), y1; split; [simpl; rewrite (geval_agree gi m1 m2 e W1 W2 A R), Econd; exact E1 | auto].
    + destruct (IH a m1 m2 m2' Ca Hia (fun v e0 b0 Hs => Hlv_s v e0 b0 (Sub_if1 _ _ _ _ Hs)) W1 W2 A E)
        as (n1 & y1 & E1 & A1 & Wy1 & Wy2).
      exists (S n1), y1; split; [simpl; rewrite (geval_agree gi m1 m2 e W1 W2 A R), Econd; exact E1 | auto].
  - apply andb_true_iff in C; destruct C as [R Cb]; apply negb_true_iff in R.
    destruct (Z.eqb (geval m2 e) 0) eqn:Econd.
    + inversion E; subst; exists 1%nat, m1; split;
        [simpl; rewrite (geval_agree gi m1 m2' e W1 W2 A R), Econd; reflexivity | auto].
    + destruct (gexec fe n (erase b) m2) as [x2|] eqn:Eb; [|discriminate].
      destruct (IH b m1 m2 x2 Cb Hinc (fun v e0 b0 Hs => Hlv_s v e0 b0 (Sub_while _ _ _ Hs)) W1 W2 A Eb)
        as (n1 & x1 & E1 & A1 & W1a & W2a).
      assert (Cw : chk_mixed_term (SWhile e b) = true) by (simpl; rewrite R, Cb; auto).
      destruct (IH (SWhile e b) x1 x2 m2' Cw Hinc Hlv_s W1a W2a A1 E)
        as (n2 & y1 & E2 & A2 & Wy1 & Wy2).
      exists (S (Nat.max n1 n2)), y1; split; [|auto].
      simpl; rewrite (geval_agree gi m1 m2 e W1 W2 A R), Econd.
      rewrite (gexec_mono_le fe n1 (Nat.max n1 n2) b m1 x1 E1 ltac:(lia)).
      eapply gexec_mono_le; [exact E2 | lia].
  - apply andb_true_iff in C; destruct C as [R Cb]; apply negb_true_iff in R.
    destruct (Z.eqb (geval m2 e) 0) eqn:Econd.
    + inversion E; subst; exists 1%nat, m1; split;
        [simpl; rewrite (geval_agree gi m1 m2' e W1 W2 A R), Econd; reflexivity | auto].
    + destruct (gexec fe n (erase b) m2) as [x2|] eqn:Eb; [|discriminate].
      destruct (IH b m1 m2 x2 Cb Hinc (fun v e0 b0 Hs => Hlv_s v e0 b0 (Sub_while_var _ _ _ _ Hs)) W1 W2 A Eb)
        as (n1 & x1 & E1 & A1 & W1a & W2a).
      assert (Cw : chk_mixed_term (SWhileVar vid e b) = true) by (simpl; rewrite R, Cb; auto).
      destruct (IH (SWhileVar vid e b) x1 x2 m2' Cw Hinc Hlv_s W1a W2a A1 E)
        as (n2 & y1 & E2 & A2 & Wy1 & Wy2).
      exists (S (Nat.max n1 n2)), y1; split; [|auto].
      simpl; rewrite (geval_agree gi m1 m2 e W1 W2 A R), Econd.
      rewrite (gexec_mono_le fe n1 (Nat.max n1 n2) b m1 x1 E1 ltac:(lia)).
      eapply gexec_mono_le; [exact E2 | lia].
Qed.

Theorem ghost_erasure_term_sound : forall lv dec s,
  ghost_check_term s = true ->
  term_obligations lv dec s ->
  erasure_spec gi fe s.
Proof.
  intros lv dec s Hchk [[Hlv_s Hlv_f] Hdec].
  unfold ghost_check_term in Hchk.
  apply andb_true_iff in Hchk; destruct Hchk as [Hchk Hall].
  apply andb_true_iff in Hchk; destruct Hchk as [Hmix Hcl].
  assert (Hinc : incl (ghost_root_calls s) (reachable_funs (ghost_root_calls s))).
  { intros g Hg; unfold reachable_funs; apply reach_iter_sub; rewrite add_unique_In; right; exact Hg. }
  split.
  - intros n m1 m2 m1' W1 W2 A E.
    destruct (erase_forward_term_aux _ Hcl Hall n s m1 m2 m1' Hmix Hinc W1 W2 A E) as (m2' & E2 & A2 & _); eauto.
  - intros n m1 m2 m2' W1 W2 A E.
    destruct (erase_backward_term_aux _ lv dec Hcl Hall Hlv_f Hdec n s m1 m2 m2' Hmix Hinc Hlv_s W1 W2 A E)
      as (n1 & m1' & E1 & A1 & _); eauto.
Qed.

End GHOST_TERM.

(* ========================================================================= *)
(* Relation between strict [ghost_check] and [ghost_check_term]              *)
(* ========================================================================= *)

Definition gfenv_to_gtfenv (fe : gfenv) : gtfenv :=
  map (fun p => mkGFT (fst p) (snd p) false true) fe.

Lemma gtf_find_of_gfenv : forall fe g,
  gtf_find (gfenv_to_gtfenv fe) g =
  match gf_find fe g with Some b => Some (mkGFT g b false true) | None => None end.
Proof.
  intros fe g; induction fe as [|[h b] r IH]; simpl; auto.
  destruct (Z.eqb_spec h g); subst; [reflexivity | exact IH].
Qed.

Lemma ghost_leaf_no_calls : forall gi s, ghost_leaf gi s = true -> stmt_calls s = [].
Proof.
  intros gi s; induction s as [|[lv e|p x|lv e|lv e|g]|a IHa|a IHa b IHb|e a IHa b IHb|e b IHb|vid e b IHb];
    simpl; intros H; auto; try discriminate.
  - apply andb_true_iff in H; destruct H as [Ha Hb]; rewrite IHa, IHb; auto.
  - apply andb_true_iff in H; destruct H as [Ha Hb]; rewrite IHa, IHb; auto.
Qed.

Lemma ghost_leaf_chk_g_body : forall gi tfe s, ghost_leaf gi s = true -> chk_g_body gi tfe s = true.
Proof.
  intros gi tfe s; induction s as [|[lv e|p x|lv e|lv e|g]|a IHa|a IHa b IHb|e a IHa b IHb|e b IHb|vid e b IHb];
    simpl; intros H; auto; try discriminate;
    apply andb_true_iff in H; destruct H; rewrite ?IHa, ?IHb; auto.
Qed.

Lemma chk_g_strict_to_body : forall gi fe s,
  chk_g gi fe false s = true ->
  chk_g_body gi (gfenv_to_gtfenv fe) s = true /\
  (forall g, In g (stmt_calls s) ->
     exists b, gf_find fe g = Some b /\ ghost_leaf gi b = true).
Proof.
  intros gi fe s; induction s as [|[lv e|p x|lv e|lv e|g]|a IHa|a IHa b IHb|e a IHa b IHb|e b IHb|vid e b IHb];
    simpl; intros H; try discriminate;
    try (split; [exact H | intros g []]).
  - rewrite gtf_find_of_gfenv; destruct (gf_find fe g) as [b|] eqn:Ef; [|discriminate].
    split; [reflexivity | intros g' [<-|[]]; exists b; auto].
  - exact (IHa H).
  - apply andb_true_iff in H; destruct H as [Ha Hb].
    destruct (IHa Ha) as [Ca Fa]; destruct (IHb Hb) as [Cb Fb].
    split; [rewrite Ca, Cb; reflexivity|].
    intros g Hg; apply in_app_iff in Hg; destruct Hg; [apply Fa | apply Fb]; auto.
  - apply andb_true_iff in H; destruct H as [Ha Hb].
    destruct (IHa Ha) as [Ca Fa]; destruct (IHb Hb) as [Cb Fb].
    split; [rewrite Ca, Cb; reflexivity|].
    intros g Hg; apply in_app_iff in Hg; destruct Hg; [apply Fa | apply Fb]; auto.
Qed.

Lemma chk_strict_to_mixed : forall gi fe s,
  chk gi fe false s = true ->
  chk_mixed_term gi (gfenv_to_gtfenv fe) s = true /\
  (forall g, In g (ghost_root_calls s) ->
     exists b, gf_find fe g = Some b /\ ghost_leaf gi b = true).
Proof.
  intros gi fe s; induction s as [|i|a|a IHa b IHb|e a IHa b IHb|e b IHb|vid e b IHb];
    simpl; intros H; try (split; [exact H | intros g []]).
  - exact (chk_g_strict_to_body gi fe a H).
  - apply andb_true_iff in H; destruct H as [Ha Hb].
    destruct (IHa Ha) as [Ca Fa]; destruct (IHb Hb) as [Cb Fb].
    split; [rewrite Ca, Cb; reflexivity|].
    intros g Hg; apply in_app_iff in Hg; destruct Hg; [apply Fa | apply Fb]; auto.
  - apply andb_true_iff in H; destruct H as [H Hb]; apply andb_true_iff in H; destruct H as [R Ha].
    destruct (IHa Ha) as [Ca Fa]; destruct (IHb Hb) as [Cb Fb].
    split; [rewrite R, Ca, Cb; reflexivity|].
    intros g Hg; apply in_app_iff in Hg; destruct Hg; [apply Fa | apply Fb]; auto.
  - apply andb_true_iff in H; destruct H as [R Hb]; destruct (IHb Hb) as [Cb Fb].
    split; [rewrite R, Cb; reflexivity | exact Fb].
  - apply andb_true_iff in H; destruct H as [R Hb]; destruct (IHb Hb) as [Cb Fb].
    split; [rewrite R, Cb; reflexivity | exact Fb].
Qed.

Lemma reach_iter_empty_callees : forall tfe k vis,
  (forall g, In g vis -> direct_callees tfe g = []) ->
  reach_iter tfe k vis = vis.
Proof.
  intros tfe k vis Hempty; destruct k as [|k]; simpl; [reflexivity|].
  assert (Hfm : flat_map (direct_callees tfe) vis = []).
  { induction vis as [|g r IH]; simpl; auto.
    rewrite Hempty; [apply IH; intros x Hx; apply Hempty; right; exact Hx | left; reflexivity]. }
  rewrite Hfm; simpl; rewrite Nat.eqb_refl; reflexivity.
Qed.

Theorem ghost_check_implies_term : forall gi fe s,
  ghost_check gi fe s = true ->
  ghost_check_term gi (gfenv_to_gtfenv fe) s = true.
Proof.
  intros gi fe s H.
  destruct (chk_strict_to_mixed gi fe s H) as [Hmix Hroots].
  set (tfe := gfenv_to_gtfenv fe).
  assert (Hempty : forall g, In g (add_unique [] (ghost_root_calls s)) -> direct_callees tfe g = []).
  { intros g Hg; apply add_unique_In in Hg; destruct Hg as [[]|Hg].
    destruct (Hroots g Hg) as (b & Ef & Hleaf).
    unfold direct_callees, tfe; rewrite gtf_find_of_gfenv, Ef; simpl; eapply ghost_leaf_no_calls; eauto. }
  unfold ghost_check_term; fold tfe in Hmix |- *; unfold reachable_funs.
  rewrite (reach_iter_empty_callees tfe _ _ Hempty).
  rewrite Hmix; simpl; apply andb_true_iff; split.
  - unfold closed_under_calls; rewrite forallb_forall; intros g Hg; rewrite (Hempty g Hg); reflexivity.
  - rewrite forallb_forall; intros g Hg.
    assert (Hg' : In g (ghost_root_calls s)) by (apply add_unique_In in Hg; destruct Hg as [[]|Hg]; exact Hg).
    destruct (Hroots g Hg') as (b & Ef & Hleaf).
    unfold gfun_ok; change (gtf_find tfe g) with (gtf_find (gfenv_to_gtfenv fe) g).
    rewrite gtf_find_of_gfenv, Ef; simpl.
    rewrite (ghost_leaf_chk_g_body gi tfe b Hleaf).
    assert (Hrp : reach_pos tfe g = []).
    { unfold reach_pos; rewrite (Hempty g Hg); simpl; destruct (length tfe); reflexivity. }
    rewrite Hrp; reflexivity.
Qed.
