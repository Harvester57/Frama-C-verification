(** * WpLabelsLogic: label normalization, logic compilation and assigns

    Model of plugins/wp/src/normAtLabels.ml, clabels.ml,
    LogicCompiler.ml / LogicSemantics.ml (label environments),
    LogicAssigns.ml and AssignsCompleteness.ml.

    - Section 1: well-formed user annotations ([pok]) and the context
      extensionality lemma [psat_ctx_ext]: a user annotation depends only
      on the current memory, its free labels, and (if it mentions it)
      [\result].
    - Section 2: label renaming [prelabel] and its soundness theorem
      [prelabel_sound]: renaming is sound exactly when no label other than
      [Here] is mapped to [Here] (absolute labels must stay absolute under
      nested [\at]).  [norm_label] (Old->Pre, LoopEntry->LLoop k,
      LoopCurrent->LIter k) satisfies it ([norm_at_sound]);
      [norm_label_here] (Post/LoopCurrent->Here) does not
      ([norm_here_nested_unsound]).
    - Section 3: nested [\at] flattening and the formals-in-postcondition
      rule.
    - Section 4: ACSL assigns compilation ([compile_asg_sound]) and the
      static assigns-completeness check ([swrites_frame]): a statement
      whose syntactic write set is covered by the clause modifies nothing
      outside it. *)

From Stdlib Require Import ZArith Bool List Lia.
From WpVcVerified Require Import WpVcTypes WpSem.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: well-formed user annotations                                    *)
(* ========================================================================= *)

Definition lab_ok (ok : label -> bool) (l : label) : bool := label_eqb l LHere || ok l.

Fixpoint tok (ok : label -> bool) (res : bool) (t : term) : bool :=
  match t with
  | TConst _ | TVar _ | TLog _ => true
  | TResult => res
  | TIdx _ i | TNeg i | TNot i => tok ok res i
  | TBin _ a b => tok ok res a && tok ok res b
  | TAt t l => lab_ok ok l && tok ok res t
  end.

Fixpoint pok (ok : label -> bool) (res : bool) (p : pred) : bool :=
  match p with
  | PTrue | PFalse => true
  | PRel _ a b => tok ok res a && tok ok res b
  | PNot p | PForall _ p | PExists _ p => pok ok res p
  | PAnd p q | POr p q | PImp p q => pok ok res p && pok ok res q
  | PAt p l => lab_ok ok l && pok ok res p
  | _ => false
  end.

Lemma tok_lfree : forall ok res t l,
  tok ok res t = true -> tlfree l t = true -> ok l = true.
Proof.
  induction t; intros lb H Hl; simpl in *; try discriminate; eauto.
  - apply andb_prop in H as [H1 H2]; apply orb_prop in Hl as [Hl|Hl]; eauto.
  - apply andb_prop in H as [H1 H2]; apply orb_prop in Hl as [Hl|Hl]; eauto.
    apply andb_prop in Hl as [E Hn]; apply label_eqb_spec in E; subst.
    unfold lab_ok in H1; rewrite negb_true_iff in Hn; rewrite Hn in H1; exact H1.
Qed.

Lemma pok_lfree : forall ok res p l,
  pok ok res p = true -> lfree l p = true -> ok l = true.
Proof.
  induction p; intros lb H Hl; simpl in *; try discriminate; eauto;
    try (apply andb_prop in H as [H1 H2]; apply orb_prop in Hl as [Hl|Hl]; eauto using tok_lfree).
  apply andb_prop in Hl as [E Hn]; apply label_eqb_spec in E; subst.
  unfold lab_ok in H1; rewrite negb_true_iff in Hn; rewrite Hn in H1; exact H1.
Qed.

Lemma teval_res_irrel : forall ok t c v,
  tok ok false t = true -> teval (set_res c v) t = teval c t.
Proof.
  induction t; intros c v H; cbn [teval tok] in *; try discriminate; try reflexivity.
  - rewrite IHt by exact H; reflexivity.
  - apply andb_prop in H as [H1 H2]; rewrite IHt1, IHt2 by assumption; reflexivity.
  - rewrite IHt by exact H; reflexivity.
  - rewrite IHt by exact H; reflexivity.
  - apply andb_prop in H as [_ H].
    change (lab_mem (set_res c v) l) with (lab_mem c l).
    destruct (lab_mem c l) as [m|]; [|reflexivity].
    change (set_mem (set_res c v) m) with (set_res (set_mem c m) v).
    apply IHt; exact H.
Qed.

Lemma psat_res_irrel : forall ok p c w,
  pok ok false p = true -> (psat (set_res c w) p <-> psat c p).
Proof.
  induction p; intros c w H; cbn [psat pok] in *; try discriminate; try tauto.
  - apply andb_prop in H as [H1 H2]; rewrite !(teval_res_irrel ok) by assumption; tauto.
  - rewrite IHp by exact H; tauto.
  - apply andb_prop in H as [H1 H2]; rewrite IHp1, IHp2 by assumption; tauto.
  - apply andb_prop in H as [H1 H2]; rewrite IHp1, IHp2 by assumption; tauto.
  - apply andb_prop in H as [H1 H2]; rewrite IHp1, IHp2 by assumption; tauto.
  - split; intros Hp v'; specialize (Hp v');
      [ apply (IHp (set_log c n v') w H); exact Hp
      | apply (IHp (set_log c n v') w H) in Hp; exact Hp ].
  - split; intros [v' Hp]; exists v';
      [ apply (IHp (set_log c n v') w H); exact Hp
      | apply (IHp (set_log c n v') w H) in Hp; exact Hp ].
  - apply andb_prop in H as [_ H].
    change (lab_mem (set_res c w) l) with (lab_mem c l).
    destruct (lab_mem c l) as [m|]; [|tauto].
    change (set_mem (set_res c w) m) with (set_res (set_mem c m) w).
    apply IHp; exact H.
Qed.

(** A user annotation depends on the context only through the memory,
    the logic variables, its free labels and (if [res]) [\result]. *)
Theorem psat_ctx_ext : forall ok res p c1 c2,
  pok ok res p = true ->
  c_mem c1 = c_mem c2 -> c_log c1 = c_log c2 ->
  (res = true -> c_res c1 = c_res c2) ->
  (forall l, l <> LHere -> ok l = true -> c_lab c1 l = c_lab c2 l) ->
  (psat c1 p <-> psat c2 p).
Proof.
  intros ok res p [m1 L1 g1 r1] [m2 L2 g2 r2] Hp Hm Hg Hr HL; simpl in *; subst m2 g2.
  rewrite (psat_lab_ext p (mkctx m1 L1 g1 r1) L2).
  - unfold with_labs; simpl. destruct res.
    + rewrite Hr by reflexivity; tauto.
    + symmetry; exact (psat_res_irrel ok p (mkctx m1 L2 g1 r1) r2 Hp).
  - intros l Hl; simpl. apply HL; [exact (lfree_not_here p l Hl) | exact (pok_lfree ok res p l Hp Hl)].
Qed.

Lemma lab_mem_not_here : forall c l, l <> LHere -> lab_mem c l = c_lab c l.
Proof. intros c [] H; try reflexivity; contradiction. Qed.

(** Two pointwise-equal label environments give the same meaning. *)
Lemma psat_labs_pointwise : forall p c L1 L2,
  (forall l, L1 l = L2 l) -> (psat (with_labs c L1) p <-> psat (with_labs c L2) p).
Proof.
  intros p c L1 L2 H. exact (psat_lab_ext p (with_labs c L1) L2 (fun l _ => H l)).
Qed.

(* ========================================================================= *)
(* Section 2: label renaming and normAtLabels                                 *)
(* ========================================================================= *)

Fixpoint trelabel (f : label -> label) (t : term) : term :=
  match t with
  | TIdx x i => TIdx x (trelabel f i)
  | TBin o a b => TBin o (trelabel f a) (trelabel f b)
  | TNeg a => TNeg (trelabel f a)
  | TNot a => TNot (trelabel f a)
  | TAt t l => TAt (trelabel f t) (f l)
  | _ => t
  end.

Fixpoint prelabel (f : label -> label) (p : pred) : pred :=
  match p with
  | PRel r a b => PRel r (trelabel f a) (trelabel f b)
  | PNot p => PNot (prelabel f p)
  | PAnd p q => PAnd (prelabel f p) (prelabel f q)
  | POr p q => POr (prelabel f p) (prelabel f q)
  | PImp p q => PImp (prelabel f p) (prelabel f q)
  | PForall n p => PForall n (prelabel f p)
  | PExists n p => PExists n (prelabel f p)
  | PAt p l => PAt (prelabel f p) (f l)
  | _ => p
  end.

(** A renaming keeps [Here] relative and every other label absolute. *)
Definition here_preserving (f : label -> label) : Prop :=
  f LHere = LHere /\ forall l, l <> LHere -> f l <> LHere.

Definition renv (c : ctx) (f : label -> label) : label -> option mem := fun l => c_lab c (f l).

Lemma lab_mem_relabel : forall f c l, here_preserving f ->
  lab_mem c (f l) = lab_mem (with_labs c (renv c f)) l.
Proof.
  intros f c l [Hh Hn]. destruct (label_eqb l LHere) eqn:E.
  - apply label_eqb_spec in E; subst; rewrite Hh; reflexivity.
  - apply label_eqb_false in E. rewrite (lab_mem_not_here _ _ (Hn l E)), (lab_mem_not_here _ _ E).
    reflexivity.
Qed.

Lemma trelabel_sound : forall f, here_preserving f -> forall t c,
  teval c (trelabel f t) = teval (with_labs c (renv c f)) t.
Proof.
  intros f Hf; induction t; intros c; simpl; try reflexivity.
  - rewrite IHt; reflexivity.
  - rewrite IHt1, IHt2; reflexivity.
  - rewrite IHt; reflexivity.
  - rewrite IHt; reflexivity.
  - rewrite (lab_mem_relabel f c l Hf). destruct (lab_mem _ l) as [m|]; [|reflexivity].
    rewrite IHt; reflexivity.
Qed.

(** Renaming soundness: on user annotations, [prelabel f] means the
    original annotation read in the label environment [l |-> f l]. *)
Theorem prelabel_sound : forall f, here_preserving f -> forall ok res p c,
  pok ok res p = true ->
  (psat c (prelabel f p) <-> psat (with_labs c (renv c f)) p).
Proof.
  intros f Hf ok res; induction p; intros c Hp; simpl in *; try discriminate; try tauto.
  - rewrite !(trelabel_sound f Hf); tauto.
  - rewrite (IHp c Hp); tauto.
  - apply andb_prop in Hp as [H1 H2]; rewrite (IHp1 c H1), (IHp2 c H2); tauto.
  - apply andb_prop in Hp as [H1 H2]; rewrite (IHp1 c H1), (IHp2 c H2); tauto.
  - apply andb_prop in Hp as [H1 H2]; rewrite (IHp1 c H1), (IHp2 c H2); tauto.
  - split; intros H v; specialize (H v); apply (IHp (set_log c n v) Hp); exact H.
  - split; intros [v H]; exists v; apply (IHp (set_log c n v) Hp); exact H.
  - apply andb_prop in Hp as [_ Hp].
    rewrite (lab_mem_relabel f c l Hf). destruct (lab_mem _ l) as [m|]; [|tauto].
    apply (IHp (set_mem c m) Hp).
Qed.

(** normAtLabels: [Old] is the function pre-state, [LoopEntry] the entry
    of the enclosing loop [k], [LoopCurrent] the head of its current
    iteration; every other label is kept. *)
Definition norm_label (k : option nat) (l : label) : label :=
  match l with
  | LOld => LPre
  | LLoopEntry => match k with Some k => LLoop k | None => LLoopEntry end
  | LLoopCurrent => match k with Some k => LIter k | None => LLoopCurrent end
  | _ => l
  end.

Lemma norm_label_here_preserving : forall k, here_preserving (norm_label k).
Proof.
  intros k; split; [reflexivity|]. intros l H; destruct l, k; simpl; congruence.
Qed.

Theorem norm_at_sound : forall k ok res p c,
  pok ok res p = true ->
  (psat c (prelabel (norm_label k) p) <-> psat (with_labs c (renv c (norm_label k))) p).
Proof. intros k; apply prelabel_sound, norm_label_here_preserving. Qed.

(** The ACSL meaning of [Post] in a postcondition: the current state.
    The verified normalization snapshots it ([PSnap LPost]) and keeps it
    absolute. *)
Definition post_env (c : ctx) (k : option nat) : label -> option mem :=
  fun l => if label_eqb l LPost then Some (c_mem c) else c_lab c (norm_label k l).

Theorem norm_post_snap_sound : forall k ok res p c,
  pok ok res p = true ->
  (psat c (PSnap LPost (prelabel (norm_label k) p)) <-> psat (with_labs c (post_env c k)) p).
Proof.
  intros k ok res p c Hp; simpl.
  rewrite (norm_at_sound k ok res p (set_lab c LPost (c_mem c)) Hp).
  change (psat (with_labs c (renv (set_lab c LPost (c_mem c)) (norm_label k))) p <->
          psat (with_labs c (post_env c k)) p).
  apply psat_labs_pointwise; intros l; unfold renv, post_env; simpl.
  destruct l, k; reflexivity.
Qed.

(** The alternative normalization [Post -> Here], [LoopCurrent -> Here]
    is not [here_preserving]; it changes the meaning of an absolute label
    nested under another [\at]. *)
Definition norm_label_here (l : label) : label :=
  match l with
  | LOld => LPre
  | LPost | LLoopCurrent => LHere
  | _ => l
  end.

Definition nested_post_probe : pred :=
  PRel REq (TAt (TAt (TVar 0%nat) LPost) LPre) (TConst 1).

Definition probe_ctx : ctx :=
  mkctx (fun _ _ => 1) (fun l => if label_eqb l LPre then Some mem0 else None) (fun _ => 0) 0.

Theorem norm_here_nested_unsound :
  psat (with_labs probe_ctx (post_env probe_ctx None)) nested_post_probe /\
  ~ psat probe_ctx (prelabel norm_label_here nested_post_probe).
Proof. split; simpl; [reflexivity | discriminate]. Qed.

(* ========================================================================= *)
(* Section 3: nested \at flattening and formals in postconditions             *)
(* ========================================================================= *)

Fixpoint tflat (t : term) : term :=
  match t with
  | TIdx x i => TIdx x (tflat i)
  | TBin o a b => TBin o (tflat a) (tflat b)
  | TNeg a => TNeg (tflat a)
  | TNot a => TNot (tflat a)
  | TAt t l =>
      match tflat t with
      | TAt u l' => if label_eqb l' LHere then TAt u l else TAt u l'
      | t' => TAt t' l
      end
  | _ => t
  end.

Definition labels_bound (c : ctx) : Prop := forall l, l <> LHere -> c_lab c l <> None.

(** [\at(\at(t, Here), L) = \at(t, L)]; [\at(\at(t, L'), L) = \at(t, L')]
    for an absolute [L'] (when [L] is bound). *)
Theorem tflat_sound : forall t c, labels_bound c -> teval c (tflat t) = teval c t.
Proof.
  induction t; intros c Hb; simpl; try reflexivity.
  - rewrite IHt by exact Hb; reflexivity.
  - rewrite IHt1, IHt2 by exact Hb; reflexivity.
  - rewrite IHt by exact Hb; reflexivity.
  - rewrite IHt by exact Hb; reflexivity.
  - assert (Hl : exists m, lab_mem c l = Some m).
    { destruct (label_eqb l LHere) eqn:E.
      - apply label_eqb_spec in E; subst; eexists; reflexivity.
      - apply label_eqb_false in E. rewrite lab_mem_not_here by exact E.
        destruct (c_lab c l) as [m|] eqn:Em; [eexists; reflexivity|]. exfalso; apply (Hb l E Em). }
    destruct Hl as [m Hm]. rewrite Hm.
    assert (IH' : teval (set_mem c m) (tflat t) = teval (set_mem c m) t) by (apply IHt; exact Hb).
    destruct (tflat t) eqn:Et; simpl in *; rewrite ?Hm; try exact IH'.
    destruct (label_eqb l0 LHere) eqn:E0.
    + apply label_eqb_spec in E0; subst; simpl in IH'. rewrite <- IH'. simpl. rewrite Hm. reflexivity.
    + apply label_eqb_false in E0. rewrite <- IH'. simpl.
      rewrite !lab_mem_not_here by exact E0. reflexivity.
Qed.

Fixpoint tformals (xs : list var) (t : term) : term :=
  match t with
  | TVar x => if existsb (Nat.eqb x) xs then TAt (TVar x) LPre else t
  | TIdx x i => TIdx x (tformals xs i)
  | TBin o a b => TBin o (tformals xs a) (tformals xs b)
  | TNeg a => TNeg (tformals xs a)
  | TNot a => TNot (tformals xs a)
  | _ => t
  end.

Fixpoint flat_term (xs : list var) (t : term) : bool :=
  match t with
  | TIdx x i => negb (existsb (Nat.eqb x) xs) && flat_term xs i
  | TBin _ a b => flat_term xs a && flat_term xs b
  | TNeg a | TNot a => flat_term xs a
  | TAt _ _ => false
  | _ => true
  end.

Definition restore (xs : list var) (pre m : mem) : mem :=
  fun y i => if existsb (Nat.eqb y) xs && Z.eqb i 0 then pre y 0 else m y i.

Lemma restore_nonformal : forall xs pre m x j,
  existsb (Nat.eqb x) xs = false -> restore xs pre m x j = m x j.
Proof. intros xs pre m x j H; unfold restore; rewrite H; reflexivity. Qed.

(** Formals in a postcondition denote their pre-state values. *)
Theorem tformals_sound : forall xs t c pre,
  c_lab c LPre = Some pre -> flat_term xs t = true ->
  teval c (tformals xs t) = teval (set_mem c (restore xs pre (c_mem c))) t.
Proof.
  intros xs t c pre Hpre; induction t; intros Hf; simpl in *; try reflexivity.
  - unfold restore; simpl. destruct (existsb (Nat.eqb x) xs); simpl; [rewrite Hpre|]; reflexivity.
  - apply andb_prop in Hf as [Hx Hi]. rewrite IHt by exact Hi.
    apply negb_true_iff in Hx; simpl; rewrite restore_nonformal by exact Hx; reflexivity.
  - apply andb_prop in Hf as [H1 H2]; rewrite IHt1, IHt2 by assumption; reflexivity.
  - rewrite IHt by exact Hf; reflexivity.
  - rewrite IHt by exact Hf; reflexivity.
  - discriminate.
Qed.

(* ========================================================================= *)
(* Section 4: assigns compilation and completeness                            *)
(* ========================================================================= *)

Inductive asg : Type :=
  | AsNothing
  | AsLoc (x : var) (i : term)
  | AsRange (x : var) (lo hi : term)
  | AsAll (x : var)
  | AsUnion (a b : asg).

Fixpoint tconst (t : term) : option Z :=
  match t with
  | TConst z => Some z
  | TNeg a => option_map Z.opp (tconst a)
  | TBin o a b =>
      match tconst a, tconst b with Some x, Some y => Some (binop_sem o x y) | _, _ => None end
  | _ => None
  end.

Lemma tconst_sound : forall t w c, tconst t = Some w -> teval c t = w.
Proof.
  induction t; intros w c H; simpl in *; try discriminate.
  - inversion H; reflexivity.
  - destruct (tconst t1) as [a|] eqn:E1; destruct (tconst t2) as [b|] eqn:E2; try discriminate.
    inversion H; subst; rewrite (IHt1 a c), (IHt2 b c) by reflexivity; reflexivity.
  - destruct (tconst t) as [a|] eqn:E; try discriminate; simpl in H; inversion H; subst.
    rewrite (IHt a c) by reflexivity; reflexivity.
Qed.

Fixpoint compile_asg (a : asg) : option (list aloc) :=
  match a with
  | AsNothing => Some []
  | AsLoc x i => option_map (fun z => [ALoc x z]) (tconst i)
  | AsRange x lo hi =>
      match tconst lo, tconst hi with Some l, Some h => Some [ARange x l h] | _, _ => None end
  | AsAll x => Some [AAll x]
  | AsUnion a b =>
      match compile_asg a, compile_asg b with Some A, Some B => Some (A ++ B) | _, _ => None end
  end.

Fixpoint asg_sem (c : ctx) (a : asg) (x : var) (i : Z) : Prop :=
  match a with
  | AsNothing => False
  | AsLoc y t => x = y /\ i = teval c t
  | AsRange y lo hi => x = y /\ teval c lo <= i <= teval c hi
  | AsAll y => x = y
  | AsUnion a b => asg_sem c a x i \/ asg_sem c b x i
  end.

(** LogicAssigns: the compiled location list denotes exactly the ACSL
    location set (ranges are closed, [\empty] is empty). *)
Theorem compile_asg_sound : forall a A c x i,
  compile_asg a = Some A -> (in_alocs A x i = true <-> asg_sem c a x i).
Proof.
  induction a; intros A c x0 i0 H; simpl in *.
  - inversion H; subst; simpl; split; [discriminate | contradiction].
  - destruct (tconst i) eqn:E; simpl in H; inversion H; subst.
    rewrite (tconst_sound i z c E). unfold in_alocs; simpl. rewrite orb_false_r.
    rewrite andb_true_iff, Nat.eqb_eq, Z.eqb_eq; tauto.
  - destruct (tconst lo) eqn:E1; destruct (tconst hi) eqn:E2; inversion H; subst.
    rewrite (tconst_sound lo z c E1), (tconst_sound hi z0 c E2). unfold in_alocs; simpl.
    rewrite orb_false_r, !andb_true_iff, Nat.eqb_eq, !Z.leb_le; tauto.
  - inversion H; subst. unfold in_alocs; simpl. rewrite orb_false_r, Nat.eqb_eq; tauto.
  - destruct (compile_asg a1) eqn:E1; destruct (compile_asg a2) eqn:E2; inversion H; subst.
    rewrite in_alocs_app, orb_true_iff, (IHa1 l c x0 i0 eq_refl), (IHa2 l0 c x0 i0 eq_refl); tauto.
Qed.

Definition formal_alocs (xs : list var) : list aloc := map (fun x => ALoc x 0) xs.

Definition call_alocs (fd : fdecl) : list aloc := f_asg fd ++ formal_alocs (f_formals fd).

Fixpoint swrites (fe : fenv) (s : stmt) : list aloc :=
  match s with
  | SAssign x _ => [ALoc x 0]
  | SStore x (EConst z) _ => [ALoc x z]
  | SStore x _ _ => [AAll x]
  | SSeq a b | SIf _ a b => swrites fe a ++ swrites fe b
  | SWhile _ _ _ _ _ b => swrites fe b
  | SLabel _ s => swrites fe s
  | SSwitch _ cs => swrites_cases fe cs
  | SCall r f _ => ALoc r 0 :: match fe f with Some fd => call_alocs fd | None => [] end
  | _ => []
  end
with swrites_cases (fe : fenv) (cs : cases) : list aloc :=
  match cs with
  | CNil => []
  | CCase _ s rest => swrites fe s ++ swrites_cases fe rest
  end.

(** Every callee's body is covered by its own assigns clause and formals. *)
Definition fenv_static_ok (fe : fenv) : Prop :=
  forall f fd, fe f = Some fd -> alocs_incl (swrites fe (f_body fd)) (call_alocs fd) = true.

Lemma agree_out_bind : forall xs vs m, agree_out (formal_alocs xs) m (bind m xs vs).
Proof.
  induction xs as [|x xs IH]; intros [|v vs] m; simpl; try apply agree_out_refl.
  eapply agree_out_trans.
  - apply (agree_out_upd (ALoc x 0 :: formal_alocs xs) m x 0 v).
    unfold in_alocs; simpl; rewrite Nat.eqb_refl; reflexivity.
  - eapply agree_out_mono; [|apply IH]. intros y j Hy; unfold in_alocs in *; simpl; rewrite Hy.
    apply orb_true_r.
Qed.

Lemma select_case_incl : forall fe v cs cs' x i,
  select_case v cs = Some cs' -> in_alocs (swrites_cases fe cs') x i = true ->
  in_alocs (swrites_cases fe cs) x i = true.
Proof.
  intros fe v cs; induction cs as [|[z|] s rest IH]; intros cs' x i Hs Hin; simpl in *; try discriminate.
  - destruct (Z.eqb z v); [inversion Hs; subst; exact Hin|].
    rewrite in_alocs_app, (IH cs' x i Hs Hin); apply orb_true_r.
  - rewrite in_alocs_app, (IH cs' x i Hs Hin); apply orb_true_r.
Qed.

Lemma select_default_incl : forall fe cs x i,
  in_alocs (swrites_cases fe (select_default cs)) x i = true ->
  in_alocs (swrites_cases fe cs) x i = true.
Proof.
  intros fe cs; induction cs as [|[z|] s rest IH]; intros x i Hin; simpl in *; auto.
  rewrite in_alocs_app, (IH x i Hin); apply orb_true_r.
Qed.

Lemma select_incl : forall fe v cs x i,
  in_alocs (swrites_cases fe (select v cs)) x i = true ->
  in_alocs (swrites_cases fe cs) x i = true.
Proof.
  intros fe v cs x i; unfold select; destruct (select_case v cs) eqn:E;
    [apply select_case_incl with (v := v); exact E | apply select_default_incl].
Qed.

Lemma in_alocs_cons : forall a A x i, in_alocs (a :: A) x i = in_aloc1 a x i || in_alocs A x i.
Proof. reflexivity. Qed.

Lemma incl_app_l : forall A B x i, in_alocs A x i = true -> in_alocs (A ++ B) x i = true.
Proof. intros; rewrite in_alocs_app, H; reflexivity. Qed.

Lemma incl_app_r : forall A B x i, in_alocs B x i = true -> in_alocs (A ++ B) x i = true.
Proof. intros; rewrite in_alocs_app, H; apply orb_true_r. Qed.

(** AssignsCompleteness: a statement modifies only its syntactic write
    set (callees contribute their declared assigns and formals). *)
Theorem swrites_frame : forall fe, fenv_static_ok fe ->
  forall le m s le' m' o, exec fe le m s le' m' o -> agree_out (swrites fe s) m m'.
Proof.
  intros fe Hfe.
  apply (exec_mut fe
    (fun le m s le' m' o _ => agree_out (swrites fe s) m m')
    (fun le m k inv var c b m' o _ => agree_out (swrites fe b) m m')
    (fun le m cs le' m' o _ => agree_out (swrites_cases fe cs) m m'));
    intros; simpl in *; try apply agree_out_refl.
  - apply agree_out_upd; unfold in_alocs; simpl; rewrite ?Nat.eqb_refl, ?Z.eqb_refl; reflexivity.
  - destruct i; apply agree_out_upd; unfold in_alocs; simpl; rewrite ?Nat.eqb_refl, ?Z.eqb_refl;
      reflexivity.
  - eapply agree_out_trans; [eapply agree_out_mono; [|exact H] | eapply agree_out_mono; [|exact H0]];
      intros; [apply incl_app_l | apply incl_app_r]; assumption.
  - eapply agree_out_mono; [|exact H]; intros; apply incl_app_l; assumption.
  - eapply agree_out_mono; [|exact H]; intros x0 i0 Hin.
    destruct (Z.eqb (eval m c) 0); [apply incl_app_r | apply incl_app_l]; exact Hin.
  - exact H.
  - exact H.
  - eapply agree_out_mono; [|exact H]; intros; eapply select_incl; eassumption.
  - rewrite e.
    assert (Hc : forall x0 i0, in_alocs (call_alocs fd) x0 i0 = true ->
                               in_alocs (ALoc r 0 :: call_alocs fd) x0 i0 = true)
      by (intros x0 i0 Hin; rewrite in_alocs_cons, Hin; apply orb_true_r).
    eapply agree_out_trans; [eapply agree_out_trans|].
    + eapply agree_out_mono; [|apply (agree_out_bind (f_formals fd) (map (eval m) args) m)].
      intros x0 i0 Hin; apply Hc; unfold call_alocs; apply incl_app_r; exact Hin.
    + eapply agree_out_mono; [|exact H]. intros x0 i0 Hin; apply Hc.
      exact (alocs_incl_sound _ _ _ _ (Hfe f fd e) Hin).
    + apply agree_out_upd; rewrite in_alocs_cons; simpl; rewrite ?Nat.eqb_refl; reflexivity.
  - rewrite e.
    assert (Hc : forall x0 i0, in_alocs (call_alocs fd) x0 i0 = true ->
                               in_alocs (ALoc r 0 :: call_alocs fd) x0 i0 = true)
      by (intros x0 i0 Hin; rewrite in_alocs_cons, Hin; apply orb_true_r).
    eapply agree_out_trans.
    + eapply agree_out_mono; [|apply (agree_out_bind (f_formals fd) (map (eval m) args) m)].
      intros x0 i0 Hin; apply Hc; unfold call_alocs; apply incl_app_r; exact Hin.
    + eapply agree_out_mono; [|exact H]. intros x0 i0 Hin; apply Hc.
      exact (alocs_incl_sound _ _ _ _ (Hfe f fd e) Hin).
  - exact H.
  - exact H.
  - exact H.
  - exact H.
  - eapply agree_out_trans; [exact H|exact H0].
  - eapply agree_out_trans; [eapply agree_out_mono; [|exact H] | eapply agree_out_mono; [|exact H0]];
      intros; [apply incl_app_l | apply incl_app_r]; assumption.
  - eapply agree_out_mono; [|exact H]; intros; apply incl_app_l; assumption.
Qed.

Theorem assigns_complete_sound : forall fe A, fenv_static_ok fe ->
  forall le m s le' m' o, alocs_incl (swrites fe s) A = true ->
  exec fe le m s le' m' o -> agree_out A m m'.
Proof.
  intros fe A Hfe le m s le' m' o Hinc Hx.
  eapply agree_out_mono; [|exact (swrites_frame fe Hfe _ _ _ _ _ _ Hx)].
  intros x i Hin; exact (alocs_incl_sound _ _ _ _ Hinc Hin).
Qed.
