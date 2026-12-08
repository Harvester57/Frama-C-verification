(** * CtClone: function cloning and statement filtering

    [clone.ml] ([Clone.clone_defined_kernel_function]) copies a function
    body with fresh variables for its formals and locals; [ren_s] is
    that copy, for an injective renaming [ren] whose kinds agree.
    [clone_sound]: the clone executes in lockstep with the original
    (same fuel, outcome and trace, memories related by [ren]).

    [filter.ml] ([Filter.build_cil_file]) rebuilds a file keeping the
    statements a plug-in selected; [filter_s] models the selection that
    drops the stores to unobserved variables (the criterion of the
    slicing and sparecode plug-ins). [filter_sound]: when the kept code
    reads only observed variables, the filtered program has the same
    outcome, the same trace and the same observed memory.

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From CilTransformVerified Require Import CtTypes CtLang.
Import ListNotations.
Open Scope Z_scope.

(** ** Cloning *)

Section CLONE.
Variables (tenv tenv' : ident -> ikind) (oracle : ident -> nat -> list Z -> Z) (ren : ident -> ident).
Hypothesis ren_inj : forall x y, ren x = ren y -> x = y.
Hypothesis ren_kind : forall x, tenv' (ren x) = tenv x.

Fixpoint ren_e (e : pexpr) : pexpr :=
  match e with
  | PConst z k => PConst z k
  | PLv x off => PLv (ren x) (ren_e off)
  | PBin o a b => PBin o (ren_e a) (ren_e b)
  | PNot a => PNot (ren_e a)
  | PCast k a => PCast k (ren_e a)
  end.

Fixpoint ren_s (s : stmt) : stmt :=
  match s with
  | SSkip => SSkip
  | SSet x off e => SSet (ren x) (ren_e off) (ren_e e)
  | SCall d f args => SCall (option_map ren d) f (map ren_e args)
  | SIf c a b => SIf (ren_e c) (ren_s a) (ren_s b)
  | SLoop b => SLoop ((fix go (l : list item) : list item :=
                         match l with [] => [] | (ls, s) :: r => (ls, ren_s s) :: go r end) b)
  | SBlock b => SBlock ((fix go (l : list item) : list item :=
                           match l with [] => [] | (ls, s) :: r => (ls, ren_s s) :: go r end) b)
  | SBreak => SBreak
  | SContinue => SContinue
  | SGoto l => SGoto l
  | SReturn e => SReturn (option_map ren_e e)
  end.

Fixpoint ren_items (l : list item) : list item :=
  match l with [] => [] | (ls, s) :: r => (ls, ren_s s) :: ren_items r end.

Lemma ren_block : forall b,
  (fix go (l : list item) : list item := match l with [] => [] | (ls, s) :: r => (ls, ren_s s) :: go r end) b
  = ren_items b.
Proof. induction b as [|[ls s] r IH]; simpl; auto; try (rewrite IH; reflexivity). Qed.

Definition R (m1 m2 : ident -> Z -> Z) : Prop := forall x o, m2 (ren x) o = m1 x o.

Lemma ren_peval : forall m1 m2, R m1 m2 -> forall e, peval tenv' m2 (ren_e e) = peval tenv m1 e.
Proof.
  intros m1 m2 HR e; induction e as [z k|x off IH|o a IHa b IHb|a IH|k a IH]; simpl; auto.
  - rewrite IH. destruct (peval tenv m1 off) as [[v k]|]; auto. rewrite HR, ren_kind; reflexivity.
  - rewrite IHa, IHb; reflexivity.
  - rewrite IH; reflexivity.
  - rewrite IH; reflexivity.
Qed.

Lemma ren_peval_list : forall m1 m2, R m1 m2 -> forall l, peval_list tenv' m2 (map ren_e l) = peval_list tenv m1 l.
Proof.
  intros m1 m2 HR l; induction l as [|e l IH]; simpl; auto.
  rewrite (ren_peval _ _ HR), IH; reflexivity.
Qed.

Lemma R_upd : forall m1 m2 x o v, R m1 m2 -> R (upd m1 x o v) (upd m2 (ren x) o v).
Proof.
  intros m1 m2 x o v HR y p; unfold upd.
  destruct (Z.eqb_spec y x) as [->|Hy].
  - rewrite !Z.eqb_refl; simpl. destruct (Z.eqb p o); auto.
  - assert (Hr : ren y <> ren x) by (intro E; apply Hy; apply ren_inj; exact E).
    rewrite (proj2 (Z.eqb_neq _ _) Hr); simpl; auto.
Qed.

Lemma ren_find : forall l all, find_label l (ren_items all) = option_map ren_items (find_label l all).
Proof.
  intros l all; induction all as [|[ls s] u IH]; simpl; auto.
  destruct (existsb (Z.eqb l) ls); simpl; auto.
Qed.

Definition rel (st1 st2 : state) : Prop := R (st_mem st1) (st_mem st2) /\ st_trace st2 = st_trace st1.

Lemma ren_sim : forall n,
  (forall s st1 o st1' st2, exec tenv oracle n s st1 = Some (o, st1') -> rel st1 st2 ->
     exists st2', exec tenv' oracle n (ren_s s) st2 = Some (o, st2') /\ rel st1' st2') /\
  (forall all rest st1 o st1' st2, exec_items tenv oracle n all rest st1 = Some (o, st1') -> rel st1 st2 ->
     exists st2', exec_items tenv' oracle n (ren_items all) (ren_items rest) st2 = Some (o, st2') /\ rel st1' st2').
Proof.
  induction n as [|n IH]; [split; intros; discriminate|].
  destruct IH as [IHs IHi]. split.
  - intros s st1 o st1' st2 H [HR HT].
    destruct s as [|x off e|d f args|cnd a b|b|b| | |l|[e|]]; simpl in H |- *.
    + inversion H; subst. exists st2; split; [reflexivity|split; auto].
    + rewrite !(ren_peval _ _ HR).
      destruct (peval tenv (st_mem st1) off) as [[vo ko]|]; [|discriminate].
      destruct (peval tenv (st_mem st1) e) as [[v k]|]; [|discriminate].
      inversion H; subst. eexists; split; [reflexivity|]. split; simpl; auto.
      rewrite ren_kind; apply R_upd; exact HR.
    + rewrite (ren_peval_list _ _ HR).
      destruct (peval_list tenv (st_mem st1) args) as [vs|]; [|discriminate].
      rewrite HT. destruct d as [x|]; simpl; inversion H; subst; eexists; (split; [reflexivity|]);
        split; simpl; auto; try (rewrite HT; reflexivity). apply R_upd; exact HR.
    + rewrite (ren_peval _ _ HR).
      destruct (peval tenv (st_mem st1) cnd) as [[v k]|]; [|discriminate].
      destruct (Z.eqb v 0); eapply IHs; eauto; split; auto.
    + rewrite ren_block.
      destruct (exec_items tenv oracle n b b st1) as [[o1 s1]|] eqn:E; [|discriminate].
      destruct (IHi _ _ _ _ _ _ E (conj HR HT)) as [s2 [E2 Rel2]]. rewrite E2.
      destruct o1; try (inversion H; subst; exists s2; split; [reflexivity|exact Rel2]).
      * destruct (IHs _ _ _ _ _ H Rel2) as [s3 [E3 Rel3]]. simpl in E3; rewrite ren_block in E3.
        exists s3; split; auto.
      * destruct (IHs _ _ _ _ _ H Rel2) as [s3 [E3 Rel3]]. simpl in E3; rewrite ren_block in E3.
        exists s3; split; auto.
    + rewrite ren_block. eapply IHi; eauto. split; auto.
    + inversion H; subst. exists st2; split; [reflexivity|split; auto].
    + inversion H; subst. exists st2; split; [reflexivity|split; auto].
    + inversion H; subst. exists st2; split; [reflexivity|split; auto].
    + rewrite (ren_peval _ _ HR).
      destruct (peval tenv (st_mem st1) e) as [[v k]|]; [|discriminate].
      inversion H; subst. exists st2; split; [reflexivity|split; auto].
    + inversion H; subst. exists st2; split; [reflexivity|split; auto].
  - intros all rest st1 o st1' st2 H Rel.
    destruct rest as [|[ls s] r]; simpl in H |- *.
    + inversion H; subst. exists st2; split; auto.
    + destruct (exec tenv oracle n s st1) as [[o1 s1]|] eqn:E; [|discriminate].
      destruct (IHs _ _ _ _ _ E Rel) as [s2 [E2 Rel2]]. rewrite E2.
      destruct o1; try (inversion H; subst; exists s2; split; [reflexivity|exact Rel2]).
      * eapply IHi; eauto.
      * rewrite ren_find. destruct (find_label l all) as [r'|]; simpl.
        -- eapply IHi; eauto.
        -- inversion H; subst; exists s2; split; [reflexivity|exact Rel2].
Qed.

(** The clone of a body runs in lockstep with the original. *)
Theorem clone_sound : forall n s st1 o st1' st2,
  exec tenv oracle n s st1 = Some (o, st1') ->
  R (st_mem st1) (st_mem st2) -> st_trace st2 = st_trace st1 ->
  exists st2', exec tenv' oracle n (ren_s s) st2 = Some (o, st2') /\
    R (st_mem st1') (st_mem st2') /\ st_trace st2' = st_trace st1'.
Proof. intros n s st1 o st1' st2 H HR HT; exact (proj1 (ren_sim n) s st1 o st1' st2 H (conj HR HT)). Qed.

End CLONE.

(** ** Filtering *)

Section FILTER.
Variables (tenv : ident -> ikind) (oracle : ident -> nat -> list Z -> Z) (obs : ident -> bool).

Fixpoint reads_obs (e : pexpr) : bool :=
  match e with
  | PConst _ _ => true
  | PLv x off => obs x && reads_obs off
  | PBin _ a b => reads_obs a && reads_obs b
  | PNot a | PCast _ a => reads_obs a
  end.

Fixpoint filter_s (s : stmt) : stmt :=
  match s with
  | SSet x off e => if obs x then SSet x off e else SSkip
  | SIf c a b => SIf c (filter_s a) (filter_s b)
  | SLoop b => SLoop ((fix go (l : list item) : list item :=
                         match l with [] => [] | (ls, s) :: r => (ls, filter_s s) :: go r end) b)
  | SBlock b => SBlock ((fix go (l : list item) : list item :=
                           match l with [] => [] | (ls, s) :: r => (ls, filter_s s) :: go r end) b)
  | s => s
  end.

Fixpoint filter_items (l : list item) : list item :=
  match l with [] => [] | (ls, s) :: r => (ls, filter_s s) :: filter_items r end.

(** Kept code reads only observed variables. *)
Fixpoint fok (s : stmt) : bool :=
  match s with
  | SSet x off e => negb (obs x) || (reads_obs off && reads_obs e)
  | SCall _ _ args => forallb reads_obs args
  | SIf c a b => reads_obs c && fok a && fok b
  | SLoop b | SBlock b =>
      (fix go (l : list item) : bool := match l with [] => true | (_, s) :: r => fok s && go r end) b
  | SReturn (Some e) => reads_obs e
  | _ => true
  end.

Fixpoint fok_items (l : list item) : bool :=
  match l with [] => true | (_, s) :: r => fok s && fok_items r end.

Lemma filter_block : forall b,
  (fix go (l : list item) : list item := match l with [] => [] | (ls, s) :: r => (ls, filter_s s) :: go r end) b
  = filter_items b.
Proof. induction b as [|[ls s] r IH]; simpl; auto; try (rewrite IH; reflexivity). Qed.

Lemma fok_block : forall b,
  (fix go (l : list item) : bool := match l with [] => true | (_, s) :: r => fok s && go r end) b = fok_items b.
Proof. induction b as [|[ls s] r IH]; simpl; auto; try (rewrite IH; reflexivity). Qed.

Definition A (m1 m2 : ident -> Z -> Z) : Prop := forall x o, obs x = true -> m2 x o = m1 x o.

Lemma obs_peval : forall m1 m2, A m1 m2 -> forall e, reads_obs e = true -> peval tenv m2 e = peval tenv m1 e.
Proof.
  intros m1 m2 HA e; induction e as [z k|x off IH|o a IHa b IHb|a IH|k a IH]; simpl; intros F; auto.
  - apply andb_prop in F; destruct F as [F1 F2]. rewrite (IH F2).
    destruct (peval tenv m1 off) as [[v k]|]; auto. rewrite (HA x v F1); reflexivity.
  - apply andb_prop in F; destruct F as [F1 F2]. rewrite (IHa F1), (IHb F2); reflexivity.
  - rewrite (IH F); reflexivity.
  - rewrite (IH F); reflexivity.
Qed.

Lemma obs_peval_list : forall m1 m2, A m1 m2 -> forall l, forallb reads_obs l = true ->
  peval_list tenv m2 l = peval_list tenv m1 l.
Proof.
  intros m1 m2 HA l; induction l as [|e l IH]; simpl; intros F; auto.
  apply andb_prop in F; destruct F as [F1 F2]. rewrite (obs_peval _ _ HA e F1), (IH F2); reflexivity.
Qed.

Lemma A_upd : forall m1 m2 x o v, A m1 m2 -> A (upd m1 x o v) (upd m2 x o v).
Proof. intros m1 m2 x o v HA y p Hy; unfold upd. destruct (Z.eqb y x && Z.eqb p o); auto. Qed.

Lemma A_upd_dead : forall m1 m2 x o v, obs x = false -> A m1 m2 -> A (upd m1 x o v) m2.
Proof.
  intros m1 m2 x o v Hx HA y p Hy; unfold upd.
  destruct (Z.eqb_spec y x) as [->|]; [congruence|simpl; auto].
Qed.

Lemma filter_find : forall l all, find_label l (filter_items all) = option_map filter_items (find_label l all).
Proof.
  intros l all; induction all as [|[ls s] u IH]; simpl; auto.
  destruct (existsb (Z.eqb l) ls); simpl; auto.
Qed.

Lemma fok_find : forall l all r, find_label l all = Some r -> fok_items all = true -> fok_items r = true.
Proof.
  intros l all; induction all as [|[ls s] u IH]; simpl; intros r H F; [discriminate|].
  destruct (existsb (Z.eqb l) ls); [inversion H; subst; exact F|].
  apply andb_prop in F; destruct F as [_ F]; eauto.
Qed.

Definition frel (st1 st2 : state) : Prop := A (st_mem st1) (st_mem st2) /\ st_trace st2 = st_trace st1.

Lemma filter_sim : forall n,
  (forall s st1 o st1' st2, exec tenv oracle n s st1 = Some (o, st1') -> fok s = true -> frel st1 st2 ->
     exists st2', exec tenv oracle n (filter_s s) st2 = Some (o, st2') /\ frel st1' st2') /\
  (forall all rest st1 o st1' st2, exec_items tenv oracle n all rest st1 = Some (o, st1') ->
     fok_items all = true -> fok_items rest = true -> frel st1 st2 ->
     exists st2', exec_items tenv oracle n (filter_items all) (filter_items rest) st2 = Some (o, st2') /\
       frel st1' st2').
Proof.
  induction n as [|n IH]; [split; intros; discriminate|].
  destruct IH as [IHs IHi]. split.
  - intros s st1 o st1' st2 H F [HA HT].
    destruct s as [|x off e|d f args|cnd a b|b|b| | |l|[e|]]; simpl in H, F |- *.
    + inversion H; subst. exists st2; split; [reflexivity|split; auto].
    + destruct (peval tenv (st_mem st1) off) as [[vo ko]|] eqn:Eo; [|discriminate].
      destruct (peval tenv (st_mem st1) e) as [[v k]|] eqn:Ee; [|discriminate].
      inversion H; subst.
      destruct (obs x) eqn:Ox; simpl in F |- *.
      * apply andb_prop in F; destruct F as [F1 F2].
        rewrite (obs_peval _ _ HA off F1), (obs_peval _ _ HA e F2), Eo, Ee.
        eexists; split; [reflexivity|]. split; simpl; auto. apply A_upd; exact HA.
      * exists st2; split; [reflexivity|]. split; simpl; auto. apply A_upd_dead; auto.
    + rewrite (obs_peval_list _ _ HA args F).
      destruct (peval_list tenv (st_mem st1) args) as [vs|]; [|discriminate].
      rewrite HT. destruct d as [x|]; inversion H; subst; eexists; (split; [reflexivity|]);
        split; simpl; auto. apply A_upd; exact HA.
    + apply andb_prop in F; destruct F as [F F2]; apply andb_prop in F; destruct F as [F0 F1].
      rewrite (obs_peval _ _ HA cnd F0).
      destruct (peval tenv (st_mem st1) cnd) as [[v k]|]; [|discriminate].
      destruct (Z.eqb v 0); eapply IHs; eauto; split; auto.
    + rewrite filter_block. rewrite fok_block in F.
      destruct (exec_items tenv oracle n b b st1) as [[o1 s1]|] eqn:E; [|discriminate].
      destruct (IHi _ _ _ _ _ _ E F F (conj HA HT)) as [s2 [E2 Rel2]]. rewrite E2.
      assert (FL : fok (SLoop b) = true) by (simpl; rewrite fok_block; exact F).
      destruct o1; try (inversion H; subst; exists s2; split; [reflexivity|exact Rel2]).
      * destruct (IHs _ _ _ _ _ H FL Rel2) as [s3 [E3 Rel3]]. simpl in E3; rewrite filter_block in E3.
        exists s3; split; auto.
      * destruct (IHs _ _ _ _ _ H FL Rel2) as [s3 [E3 Rel3]]. simpl in E3; rewrite filter_block in E3.
        exists s3; split; auto.
    + rewrite filter_block. rewrite fok_block in F. eapply IHi; eauto. split; auto.
    + inversion H; subst. exists st2; split; [reflexivity|split; auto].
    + inversion H; subst. exists st2; split; [reflexivity|split; auto].
    + inversion H; subst. exists st2; split; [reflexivity|split; auto].
    + rewrite (obs_peval _ _ HA e F).
      destruct (peval tenv (st_mem st1) e) as [[v k]|]; [|discriminate].
      inversion H; subst. exists st2; split; [reflexivity|split; auto].
    + inversion H; subst. exists st2; split; [reflexivity|split; auto].
  - intros all rest st1 o st1' st2 H Fa Fr Rel.
    destruct rest as [|[ls s] r]; simpl in H, Fr |- *.
    + inversion H; subst. exists st2; split; auto.
    + apply andb_prop in Fr; destruct Fr as [Fs Fr].
      destruct (exec tenv oracle n s st1) as [[o1 s1]|] eqn:E; [|discriminate].
      destruct (IHs _ _ _ _ _ E Fs Rel) as [s2 [E2 Rel2]]. rewrite E2.
      destruct o1; try (inversion H; subst; exists s2; split; [reflexivity|exact Rel2]).
      * eapply IHi; eauto.
      * rewrite filter_find. destruct (find_label l all) as [r'|] eqn:Fl; simpl.
        -- eapply IHi; eauto. eapply fok_find; eauto.
        -- inversion H; subst; exists s2; split; [reflexivity|exact Rel2].
Qed.

(** Dropping the stores to unobserved variables keeps the outcome, the
    trace of external calls and every observed variable. *)
Theorem filter_sound : forall n s st1 o st1' st2,
  exec tenv oracle n s st1 = Some (o, st1') -> fok s = true ->
  A (st_mem st1) (st_mem st2) -> st_trace st2 = st_trace st1 ->
  exists st2', exec tenv oracle n (filter_s s) st2 = Some (o, st2') /\
    A (st_mem st1') (st_mem st2') /\ st_trace st2' = st_trace st1'.
Proof. intros n s st1 o st1' st2 H F HA HT; exact (proj1 (filter_sim n) s st1 o st1' st2 H F (conj HA HT)). Qed.

End FILTER.
