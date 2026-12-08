(** * CtOneret: verified single-return transformation ([oneret.ml])

    Model of [src/kernel/internals/typing/oneret.ml]: every [return e]
    of a function body becomes [{ __retres = e; goto return_label; }],
    every [return;] becomes [goto return_label;], and the body is
    followed by the single statement [return_label: return __retres;].
    [__retres] ([r]) is a fresh temporary of the return type, so the
    conversion of [e] to the return type (C99 6.8.6.4p3) is the store
    into [r].

    Theorem [oneret_sound]: if the original body ends by [return e]
    with value [v] in final state [st'], the transformed body returns
    [conv (tenv r) v] with the same trace and a state that agrees with
    [st'] everywhere except on [__retres]. The proof is a simulation up
    to the value of [r] ([ret_rw_exec]), which [r] being fresh (never
    read nor written by the body) and [return_label] being fresh make
    possible.

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From CilTransformVerified Require Import CtTypes CtLang CtLower CtUnroll.
Import ListNotations.
Open Scope Z_scope.

Section ONERET.

Variables (r lret : Z).
Variable tenv : ident -> ikind.
Variable oracle : ident -> nat -> list Z -> Z.

Fixpoint ret_rw (s : stmt) : stmt :=
  match s with
  | SReturn (Some e) => SBlock [([], SSet r zero_off e); ([], SGoto lret)]
  | SReturn None => SGoto lret
  | SIf c s1 s2 => SIf c (ret_rw s1) (ret_rw s2)
  | SLoop b => SLoop ((fix go (l : list item) : list item :=
                         match l with [] => [] | (ls, s) :: t => (ls, ret_rw s) :: go t end) b)
  | SBlock b => SBlock ((fix go (l : list item) : list item :=
                           match l with [] => [] | (ls, s) :: t => (ls, ret_rw s) :: go t end) b)
  | s => s
  end.

Fixpoint ret_items (l : list item) : list item :=
  match l with [] => [] | (ls, s) :: t => (ls, ret_rw s) :: ret_items t end.

Lemma ret_rw_loop : forall b, ret_rw (SLoop b) = SLoop (ret_items b).
Proof. intros b; simpl; f_equal; induction b as [|[ls s] t IH]; simpl; congruence. Qed.

Lemma ret_rw_block : forall b, ret_rw (SBlock b) = SBlock (ret_items b).
Proof. intros b; simpl; f_equal; induction b as [|[ls s] t IH]; simpl; congruence. Qed.

Lemma find_label_ret : forall l all, find_label l (ret_items all) = option_map ret_items (find_label l all).
Proof.
  intros l all; induction all as [|[ls s] t IH]; simpl; auto.
  destruct (existsb (Z.eqb l) ls); simpl; auto.
Qed.

(** ** Freshness of [r] and [lret] *)

Fixpoint reads_p (e : pexpr) : bool :=
  match e with
  | PConst _ _ => false
  | PLv x off => Z.eqb x r || reads_p off
  | PBin _ a b => reads_p a || reads_p b
  | PNot a | PCast _ a => reads_p a
  end.

Fixpoint fresh_s (s : stmt) : bool :=
  match s with
  | SSkip | SBreak | SContinue => true
  | SSet x off e => negb (Z.eqb x r) && negb (reads_p off) && negb (reads_p e)
  | SCall dst _ args =>
      match dst with Some x => negb (Z.eqb x r) | None => true end && forallb (fun e => negb (reads_p e)) args
  | SIf c s1 s2 => negb (reads_p c) && fresh_s s1 && fresh_s s2
  | SLoop b | SBlock b =>
      (fix go (l : list item) : bool :=
         match l with [] => true | (ls, s) :: t => negb (existsb (Z.eqb lret) ls) && fresh_s s && go t end) b
  | SGoto l => negb (Z.eqb l lret)
  | SReturn None => true
  | SReturn (Some e) => negb (reads_p e)
  end.

Fixpoint fresh_items (l : list item) : bool :=
  match l with [] => true | (ls, s) :: t => negb (existsb (Z.eqb lret) ls) && fresh_s s && fresh_items t end.

Lemma fresh_loop : forall b, fresh_s (SLoop b) = fresh_items b.
Proof. intros b; simpl; induction b as [|[ls s] t IH]; simpl; congruence. Qed.

Lemma fresh_block : forall b, fresh_s (SBlock b) = fresh_items b.
Proof. intros b; simpl; induction b as [|[ls s] t IH]; simpl; congruence. Qed.

Definition agree (m1 m2 : ident -> Z -> Z) : Prop := forall y o, y <> r -> m1 y o = m2 y o.

Lemma peval_agree : forall e m1 m2, reads_p e = false -> agree m1 m2 -> peval tenv m1 e = peval tenv m2 e.
Proof.
  induction e as [z k|x off IH|o a IHa b IHb|a IH|k a IH]; intros m1 m2 R A; simpl in *; auto.
  - apply orb_false_iff in R; destruct R as [Rx Ro]; apply Z.eqb_neq in Rx.
    rewrite (IH m1 m2 Ro A); destruct (peval tenv m2 off) as [[o k]|]; auto.
    rewrite (A x o Rx); reflexivity.
  - apply orb_false_iff in R; destruct R; rewrite (IHa m1 m2), (IHb m1 m2); auto.
  - rewrite (IH m1 m2); auto.
  - rewrite (IH m1 m2); auto.
Qed.

Lemma peval_list_agree : forall l m1 m2, forallb (fun e => negb (reads_p e)) l = true -> agree m1 m2 ->
  peval_list tenv m1 l = peval_list tenv m2 l.
Proof.
  induction l as [|e t IH]; intros m1 m2 F A; simpl in *; auto.
  apply andb_prop in F; destruct F as [F1 F2]; apply negb_true_iff in F1.
  rewrite (peval_agree e m1 m2 F1 A), (IH m1 m2 F2 A); reflexivity.
Qed.

Lemma agree_upd : forall m1 m2 x o v, agree m1 m2 -> agree (upd m1 x o v) (upd m2 x o v).
Proof. intros m1 m2 x o v A y p D; unfold upd; destruct (Z.eqb y x && Z.eqb p o); auto. Qed.

Lemma agree_upd_r : forall m1 m2 v, agree m1 m2 -> agree m1 (upd m2 r 0 v).
Proof. intros m1 m2 v A y p D; rewrite upd_other by auto; apply A; exact D. Qed.

(** Outcome correspondence: returns become [goto lret] with [__retres] set. *)
Definition out_rel (o : outcome) (o2 : outcome) (m2 : ident -> Z -> Z) : Prop :=
  match o with
  | OReturn (Some v) => o2 = OGoto lret /\ m2 r 0 = conv (tenv r) v
  | OReturn None => o2 = OGoto lret
  | o => o2 = o
  end.

Definition sim (n : nat) : Prop :=
  (forall s st o st', exec tenv oracle n s st = Some (o, st') -> fresh_s s = true ->
     forall st2, agree (st_mem st) (st_mem st2) -> st_trace st2 = st_trace st ->
     exists n2 o2 st2', exec tenv oracle n2 (ret_rw s) st2 = Some (o2, st2') /\
       agree (st_mem st') (st_mem st2') /\ st_trace st2' = st_trace st' /\ out_rel o o2 (st_mem st2')) /\
  (forall all rest st o st', exec_items tenv oracle n all rest st = Some (o, st') ->
     fresh_items all = true -> fresh_items rest = true ->
     forall st2, agree (st_mem st) (st_mem st2) -> st_trace st2 = st_trace st ->
     exists n2 o2 st2', exec_items tenv oracle n2 (ret_items all) (ret_items rest) st2 = Some (o2, st2') /\
       agree (st_mem st') (st_mem st2') /\ st_trace st2' = st_trace st' /\ out_rel o o2 (st_mem st2')).

Lemma find_label_fresh_items : forall all, fresh_items all = true -> find_label lret all = None.
Proof.
  induction all as [|[ls s] t IH]; simpl; intros F; auto.
  apply andb_prop in F; destruct F as [F F3]; apply andb_prop in F; destruct F as [F1 _].
  apply negb_true_iff in F1.
  assert (E : existsb (Z.eqb lret) ls = false) by exact F1. rewrite E; auto.
Qed.

Lemma find_label_suffix : forall l all t, find_label l all = Some t -> fresh_items all = true -> fresh_items t = true.
Proof.
  intros l all; induction all as [|[ls s] u IH]; simpl; intros t H F; [discriminate|].
  destruct (existsb (Z.eqb l) ls); [inversion H; subst; simpl; exact F|].
  apply andb_prop in F; destruct F as [_ F]; eauto.
Qed.

(** Ending of an item sequence after an outcome that stops it. *)
Lemma items_stop : forall n all ls s t st o st',
  exec tenv oracle n s st = Some (o, st') ->
  (o = OBreak \/ o = OContinue \/ (exists v, o = OReturn v) \/ (exists l, o = OGoto l /\ find_label l all = None)) ->
  exec_items tenv oracle (S n) all ((ls, s) :: t) st = Some (o, st').
Proof.
  intros n all ls s t st o st' H Ho; simpl; rewrite H.
  destruct Ho as [->|[->|[[v ->]|[l [-> F]]]]]; auto. rewrite F; reflexivity.
Qed.

Lemma sim_all : forall n, sim n.
Proof.
  induction n as [|n [IHs IHi]]; [split; intros; discriminate|].
  split.
  - intros s st o st' H F st2 A T.
    destruct s as [ | x off e | dst f args | c s1 s2 | b | b | | | l | [e|] ]; simpl in H.
    + inversion H; subst. exists 1%nat, ONormal, st2; repeat split; auto.
    + simpl in F. apply andb_prop in F; destruct F as [F F3]; apply andb_prop in F; destruct F as [F1 F2].
      apply negb_true_iff in F1, F2, F3; apply Z.eqb_neq in F1.
      destruct (peval tenv (st_mem st) off) as [[o0 k0]|] eqn:Eo; [|discriminate].
      destruct (peval tenv (st_mem st) e) as [[v kv]|] eqn:Ev; [|discriminate].
      inversion H; subst; clear H.
      exists 1%nat, ONormal, (mkState (upd (st_mem st2) x o0 (conv (tenv x) v)) (st_trace st2)).
      simpl. rewrite <- (peval_agree off _ _ F2 A), <- (peval_agree e _ _ F3 A), Eo, Ev.
      repeat split; simpl; auto. apply agree_upd; exact A.
    + simpl in F. apply andb_prop in F; destruct F as [Fd Fa].
      destruct (peval_list tenv (st_mem st) args) as [vs|] eqn:Ea; [|discriminate].
      assert (Ea2 : peval_list tenv (st_mem st2) args = Some vs) by (rewrite <- (peval_list_agree _ _ _ Fa A); exact Ea).
      destruct dst as [x|]; inversion H; subst; clear H.
      * apply negb_true_iff, Z.eqb_neq in Fd.
        exists 1%nat, ONormal, (mkState (upd (st_mem st2) x 0 (oracle f (length (st_trace st)) vs))
                                       (st_trace st ++ [(f, vs)])).
        simpl; rewrite Ea2, T; repeat split; simpl; auto. apply agree_upd; exact A.
      * exists 1%nat, ONormal, (mkState (st_mem st2) (st_trace st ++ [(f, vs)])).
        simpl; rewrite Ea2, T; repeat split; simpl; auto.
    + simpl in F. apply andb_prop in F; destruct F as [F F2]; apply andb_prop in F; destruct F as [Fc F1].
      apply negb_true_iff in Fc.
      destruct (peval tenv (st_mem st) c) as [[vc kc]|] eqn:Ec; [|discriminate].
      destruct (IHs _ _ _ _ H ltac:(destruct (Z.eqb vc 0); assumption) st2 A T) as (n2 & o2 & sr & X & R).
      exists (S n2), o2, sr; split; auto. simpl; rewrite <- (peval_agree c _ _ Fc A), Ec.
      destruct (Z.eqb vc 0); exact X.
    + (* loop *)
      rewrite fresh_loop in F. rewrite ret_rw_loop.
      destruct (exec_items tenv oracle n b b st) as [[o1 s1]|] eqn:E; [|discriminate].
      destruct (IHi _ _ _ _ _ E F F st2 A T) as (n1 & o2 & s2 & X & A1 & T1 & R1).
      assert (Gen : forall o' st'', exec tenv oracle n (SLoop b) s1 = Some (o', st'') ->
                exists n3 o3 st3, exec tenv oracle n3 (SLoop (ret_items b)) s2 = Some (o3, st3) /\
                  agree (st_mem st'') (st_mem st3) /\ st_trace st3 = st_trace st'' /\ out_rel o' o3 (st_mem st3)).
      { intros o' st'' H2. rewrite <- fresh_loop in F.
        destruct (IHs _ _ _ _ H2 F s2 A1 T1) as (n3 & o3 & st3 & X3 & R3).
        rewrite ret_rw_loop in X3. eauto. }
      destruct o1; simpl in R1.
      * subst o2. destruct (Gen o st' H) as (n3 & o3 & st3 & X3 & R3).
        exists (S (n1 + n3)), o3, st3; split; auto. simpl.
        rewrite (exec_items_mono _ _ _ _ _ _ _ X (n1 + n3) (Nat.le_add_r n1 n3)).
        exact (exec_mono _ _ _ _ _ _ X3 (n1 + n3) (Nat.le_add_l n3 n1)).
      * subst o2; inversion H; subst. exists (S n1), ONormal, s2; repeat split; auto. simpl; rewrite X; reflexivity.
      * subst o2. destruct (Gen o st' H) as (n3 & o3 & st3 & X3 & R3).
        exists (S (n1 + n3)), o3, st3; split; auto. simpl.
        rewrite (exec_items_mono _ _ _ _ _ _ _ X (n1 + n3) (Nat.le_add_r n1 n3)).
        exact (exec_mono _ _ _ _ _ _ X3 (n1 + n3) (Nat.le_add_l n3 n1)).
      * subst o2; inversion H; subst. exists (S n1), (OGoto l), s2; repeat split; auto. simpl; rewrite X; reflexivity.
      * inversion H; subst. destruct v as [v|]; simpl in R1.
        -- destruct R1 as [-> R1]. exists (S n1), (OGoto lret), s2; repeat split; auto. simpl; rewrite X; reflexivity.
        -- subst o2. exists (S n1), (OGoto lret), s2; repeat split; auto. simpl; rewrite X; reflexivity.
    + rewrite fresh_block in F. rewrite ret_rw_block.
      destruct (IHi _ _ _ _ _ H F F st2 A T) as (n1 & o2 & s2 & X & R).
      exists (S n1), o2, s2; split; auto.
    + inversion H; subst. exists 1%nat, OBreak, st2; repeat split; auto.
    + inversion H; subst. exists 1%nat, OContinue, st2; repeat split; auto.
    + inversion H; subst. exists 1%nat, (OGoto l), st2; repeat split; auto.
    + simpl in F; apply negb_true_iff in F.
      destruct (peval tenv (st_mem st) e) as [[v kv]|] eqn:Ev; [|discriminate].
      inversion H; subst; clear H.
      exists 4%nat, (OGoto lret), (mkState (upd (st_mem st2) r 0 (conv (tenv r) v)) (st_trace st2)).
      simpl. change (wrap_s 32 0) with 0. rewrite <- (peval_agree e _ _ F A), Ev. simpl.
      repeat split; simpl; auto; [apply agree_upd_r; exact A|apply upd_same].
    + inversion H; subst. exists 1%nat, (OGoto lret), st2; repeat split; auto.
  - intros all rest st o st' H Fa Fr st2 A T.
    destruct rest as [|[ls s] rest]; simpl in H.
    + inversion H; subst. exists 1%nat, ONormal, st2; repeat split; auto.
    + simpl in Fr. apply andb_prop in Fr; destruct Fr as [Fr Frest]; apply andb_prop in Fr; destruct Fr as [Fl Fs].
      destruct (exec tenv oracle n s st) as [[o1 s1]|] eqn:E; [|discriminate].
      destruct (IHs _ _ _ _ E Fs st2 A T) as (n1 & o2 & s2 & X & A1 & T1 & R1).
      destruct o1; simpl in R1.
      * subst o2. destruct (IHi _ _ _ _ _ H Fa Frest s2 A1 T1) as (n3 & o3 & st3 & X3 & R3).
        exists (S (n1 + n3)), o3, st3; split; auto. simpl.
        rewrite (exec_mono _ _ _ _ _ _ X (n1 + n3) (Nat.le_add_r n1 n3)).
        exact (exec_items_mono _ _ _ _ _ _ _ X3 (n1 + n3) (Nat.le_add_l n3 n1)).
      * subst o2; inversion H; subst. exists (S n1), OBreak, s2; repeat split; auto.
        apply (items_stop _ _ _ _ _ _ _ _ X); auto.
      * subst o2; inversion H; subst. exists (S n1), OContinue, s2; repeat split; auto.
        apply (items_stop _ _ _ _ _ _ _ _ X); auto.
      * subst o2.
        destruct (find_label l all) as [t|] eqn:FL; simpl.
        -- destruct (IHi _ _ _ _ _ H Fa (find_label_suffix _ _ _ FL Fa) s2 A1 T1) as (n3 & o3 & st3 & X3 & R3).
           exists (S (n1 + n3)), o3, st3; split; auto. simpl.
           rewrite (exec_mono _ _ _ _ _ _ X (n1 + n3) (Nat.le_add_r n1 n3)), find_label_ret, FL; simpl.
           exact (exec_items_mono _ _ _ _ _ _ _ X3 (n1 + n3) (Nat.le_add_l n3 n1)).
        -- inversion H; subst. exists (S n1), (OGoto l), s2; repeat split; auto.
           apply (items_stop _ _ _ _ _ _ _ _ X); right; right; right; exists l; split; auto.
           rewrite find_label_ret, FL; reflexivity.
      * inversion H; subst.
        assert (NL : find_label lret (ret_items all) = None) by (rewrite find_label_ret, find_label_fresh_items; auto).
        exists (S n1), o2, s2; split; [|repeat split; auto].
        destruct v as [v|]; simpl in R1; [destruct R1 as [-> _]|subst o2];
          apply (items_stop _ _ _ _ _ _ _ _ X); right; right; right; exists lret; split; auto.
Qed.

(** The transformed function bodies (value-returning and [void]). *)
Definition oneret_body (s : stmt) : stmt :=
  SBlock [([], ret_rw s); ([lret], SReturn (Some (PVar r)))].

Definition oneret_void_body (s : stmt) : stmt :=
  SBlock [([], ret_rw s); ([lret], SReturn None)].

Theorem oneret_sound : forall n s st v st',
  exec tenv oracle n s st = Some (OReturn (Some v), st') -> fresh_s s = true ->
  exists n2 st2, exec tenv oracle n2 (oneret_body s) st = Some (OReturn (Some (conv (tenv r) v)), st2) /\
    agree (st_mem st') (st_mem st2) /\ st_trace st2 = st_trace st'.
Proof.
  intros n s st v st' H F.
  destruct (proj1 (sim_all n) _ _ _ _ H F st (fun _ _ _ => eq_refl) eq_refl)
    as (n1 & o2 & s2 & X & A & T & [-> R]).
  set (B := [([], ret_rw s); ([lret], SReturn (Some (PVar r)))]).
  assert (F2 : find_label lret B = Some [([lret], SReturn (Some (PVar r)))]).
  { subst B; simpl; rewrite Z.eqb_refl; reflexivity. }
  assert (X2 : exec_items tenv oracle 2 B [([lret], SReturn (Some (PVar r)))] s2 =
               Some (OReturn (Some (conv (tenv r) v)), s2))
    by (simpl; change (wrap_s 32 0) with 0; rewrite R; reflexivity).
  destruct (ei_goto tenv oracle n1 2 (ret_rw s) st s2 B [] [([lret], SReturn (Some (PVar r)))] lret _ _ X F2 X2)
    as [n3 H3].
  exists (S n3), s2; split; [unfold oneret_body; apply ex_block; exact H3|split; auto].
Qed.

Theorem oneret_void_sound : forall n s st o st',
  (o = OReturn None \/ o = ONormal) ->
  exec tenv oracle n s st = Some (o, st') -> fresh_s s = true ->
  exists n2 st2, exec tenv oracle n2 (oneret_void_body s) st = Some (OReturn None, st2) /\
    agree (st_mem st') (st_mem st2) /\ st_trace st2 = st_trace st'.
Proof.
  intros n s st o st' Ho H F.
  destruct (proj1 (sim_all n) _ _ _ _ H F st (fun _ _ _ => eq_refl) eq_refl)
    as (n1 & o2 & s2 & X & A & T & R).
  set (B := [([], ret_rw s); ([lret], SReturn None)]).
  destruct Ho as [->| ->]; simpl in R; subst o2.
  - assert (F2 : find_label lret B = Some [([lret], SReturn None)]) by (subst B; simpl; rewrite Z.eqb_refl; reflexivity).
    assert (X2 : exec_items tenv oracle 2 B [([lret], SReturn None)] s2 = Some (OReturn None, s2)) by reflexivity.
    destruct (ei_goto tenv oracle n1 2 (ret_rw s) st s2 B [] [([lret], SReturn None)] lret _ _ X F2 X2) as [n3 H3].
    exists (S n3), s2; split; [unfold oneret_void_body; apply ex_block; exact H3|split; auto].
  - assert (X2 : exec_items tenv oracle 2 B [([lret], SReturn None)] s2 = Some (OReturn None, s2)) by reflexivity.
    destruct (ei_normal tenv oracle n1 2 (ret_rw s) st s2 B [] [([lret], SReturn None)] _ X X2) as [n3 H3].
    exists (S n3), s2; split; [unfold oneret_void_body; apply ex_block; exact H3|split; auto].
Qed.

End ONERET.
