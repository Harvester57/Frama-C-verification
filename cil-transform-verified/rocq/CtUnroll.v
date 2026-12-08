(** * CtUnroll: verified loop unrolling ([-ulevel], [loop pragma UNROLL])

    Model of [src/kernel/internals/typing/unfold_loops.ml]: a CIL loop
    [Loop body] is unrolled [k] times into nested blocks

      { copy(body); __Cont: Loop' ; __Brk: ; }

    where [copy] rewrites the [break] / [continue] of the loop's own
    level (not those of nested loops) into [goto __Brk] / [goto __Cont]
    ([rw_bc]). The theorem [unroll_sound] states that every terminating,
    defined execution of the loop is an execution of the unrolled
    statement with the same outcome and final state, for any labels
    [lb <> lc] that the body neither defines nor targets.

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From CilTransformVerified Require Import CtTypes CtLang.
Import ListNotations.
Open Scope Z_scope.

(** Outcomes of a loop are never [break] / [continue]. *)
Lemma loop_outcome : forall tenv oracle n body st o st', exec tenv oracle n (SLoop body) st = Some (o, st') ->
  o <> OBreak /\ o <> OContinue.
Proof.
  intros tenv oracle n; induction n as [|n IH]; intros body st o st' H; [discriminate|].
  simpl in H; destruct (exec_items tenv oracle n body body st) as [[o0 s0]|]; [|discriminate].
  destruct o0; inversion H; subst; try (split; discriminate); eauto.
Qed.

Section RW.

Variables lb lc : label.

Fixpoint rw_bc (s : stmt) : stmt :=
  match s with
  | SBreak => SGoto lb
  | SContinue => SGoto lc
  | SIf c s1 s2 => SIf c (rw_bc s1) (rw_bc s2)
  | SBlock items =>
      SBlock ((fix go (l : list item) : list item :=
                 match l with [] => [] | (ls, s) :: r => (ls, rw_bc s) :: go r end) items)
  | s => s
  end.

Fixpoint rw_items (l : list item) : list item :=
  match l with [] => [] | (ls, s) :: r => (ls, rw_bc s) :: rw_items r end.

Lemma rw_bc_block : forall items, rw_bc (SBlock items) = SBlock (rw_items items).
Proof.
  intros items; simpl; f_equal; induction items as [|[ls s] r IH]; simpl; congruence.
Qed.

Definition map_out (o : outcome) : outcome :=
  match o with OBreak => OGoto lb | OContinue => OGoto lc | o => o end.

Definition map_res (r : outcome * state) : outcome * state := (map_out (fst r), snd r).

Fixpoint top_labels (l : list item) : list label :=
  match l with [] => [] | (ls, _) :: r => ls ++ top_labels r end.

(** Labels defined anywhere in [s] inside a block that [rw_bc] rewrites. *)
Fixpoint rw_labels (s : stmt) : list label :=
  match s with
  | SIf _ s1 s2 => rw_labels s1 ++ rw_labels s2
  | SBlock b =>
      (fix go (l : list item) : list label :=
         match l with [] => [] | (ls, s) :: r => ls ++ rw_labels s ++ go r end) b
  | _ => []
  end.

Fixpoint rw_labels_items (l : list item) : list label :=
  match l with [] => [] | (ls, s) :: r => ls ++ rw_labels s ++ rw_labels_items r end.

Lemma rw_labels_block : forall b, rw_labels (SBlock b) = rw_labels_items b.
Proof. intros b; simpl; induction b as [|[ls s] r IH]; simpl; congruence. Qed.

Definition fresh_in (s : stmt) : Prop := ~ In lb (rw_labels s) /\ ~ In lc (rw_labels s).
Definition fresh_items (l : list item) : Prop := ~ In lb (rw_labels_items l) /\ ~ In lc (rw_labels_items l).

Lemma find_label_rw : forall l all, find_label l (rw_items all) = option_map rw_items (find_label l all).
Proof.
  intros l all; induction all as [|[ls s] r IH]; simpl; auto.
  destruct (existsb (Z.eqb l) ls); simpl; auto.
Qed.

Lemma find_label_in : forall l all r, find_label l all = Some r -> In l (top_labels all).
Proof.
  intros l all; induction all as [|[ls s] r' IH]; simpl; intros r H; [discriminate|].
  destruct (existsb (Z.eqb l) ls) eqn:E.
  - apply in_or_app; left. apply existsb_exists in E; destruct E as (x & I & Ex).
    apply Z.eqb_eq in Ex; subst; auto.
  - apply in_or_app; right; eauto.
Qed.

Lemma top_labels_sub : forall all x, In x (top_labels all) -> In x (rw_labels_items all).
Proof.
  intros all x; induction all as [|[ls s] r IH]; simpl; auto.
  rewrite !in_app_iff; intuition.
Qed.

Lemma find_label_fresh : forall all r, fresh_items all ->
  find_label lb all = None /\ find_label lc all = None /\ (find_label lb all = Some r -> False).
Proof.
  intros all r [F1 F2].
  assert (N1 : find_label lb all = None).
  { destruct (find_label lb all) eqn:E; auto. exfalso; apply F1, top_labels_sub; eapply find_label_in; eauto. }
  assert (N2 : find_label lc all = None).
  { destruct (find_label lc all) eqn:E; auto. exfalso; apply F2, top_labels_sub; eapply find_label_in; eauto. }
  repeat split; auto; congruence.
Qed.

Lemma find_label_suffix_fresh : forall l all r, find_label l all = Some r -> fresh_items all -> fresh_items r.
Proof.
  intros l all; induction all as [|[ls s] r' IH]; simpl; intros r H F; [discriminate|].
  destruct (existsb (Z.eqb l) ls).
  - inversion H; subst; auto.
  - apply (IH r H). destruct F as [F1 F2]; split; intro I; [apply F1|apply F2]; simpl; rewrite !in_app_iff; auto.
Qed.

Lemma fresh_items_tail : forall ls s r, fresh_items ((ls, s) :: r) -> fresh_in s /\ fresh_items r.
Proof.
  intros ls s r [F1 F2]; unfold fresh_in, fresh_items; simpl in F1, F2;
    rewrite !in_app_iff in F1, F2; tauto.
Qed.

Variable tenv : ident -> ikind.
Variable oracle : ident -> nat -> list Z -> Z.

Lemma rw_exec : forall n s st r, exec tenv oracle n s st = Some r -> fresh_in s ->
  exec tenv oracle n (rw_bc s) st = Some (map_res r)
with rw_exec_items : forall n all rest st r, exec_items tenv oracle n all rest st = Some r ->
  fresh_items all -> fresh_items rest ->
  exec_items tenv oracle n (rw_items all) (rw_items rest) st = Some (map_res r).
Proof.
  - intros n; destruct n as [|n]; [discriminate|].
    intros s st r H F.
    destruct s as [ | x off e | dst f args | c s1 s2 | body | items | | | l | e ];
      [ | | | | | simpl in H |- * | | | | ];
      try (simpl in H |- *; inversion H; subst; reflexivity).
    + simpl in H |- *.
      destruct (peval tenv (st_mem st) off) as [[o ko]|]; [|discriminate].
      destruct (peval tenv (st_mem st) e) as [[v kv]|]; [|discriminate].
      inversion H; reflexivity.
    + simpl in H |- *.
      destruct (peval_list tenv (st_mem st) args); [|discriminate].
      destruct dst; inversion H; reflexivity.
    + simpl in H |- *.
      destruct (peval tenv (st_mem st) c) as [[v k]|]; [|discriminate].
      destruct F as [F1 F2]; simpl in F1, F2; rewrite in_app_iff in F1, F2.
      destruct (Z.eqb v 0); apply rw_exec; auto; split; tauto.
    + (* SLoop: unchanged; outcomes are never break / continue *)
      simpl rw_bc. destruct r as [o st''].
      destruct (loop_outcome _ _ _ _ _ _ _ H) as [A B].
      unfold map_res; simpl; destruct o; try contradiction; exact H.
    + (* SBlock *)
      change (match rw_bc (SBlock items) with SBlock b => exec_items tenv oracle n b b st | _ => None end
              = Some (map_res r)).
      rewrite rw_bc_block.
      unfold fresh_in in F; rewrite rw_labels_block in F.
      apply rw_exec_items; auto.
    + simpl in H |- *. destruct e as [e|]; [|inversion H; reflexivity].
      destruct (peval tenv (st_mem st) e) as [[v k]|]; [|discriminate]; inversion H; reflexivity.
  - intros n; destruct n as [|n]; [discriminate|].
    intros all rest st r H Fa Fr.
    destruct rest as [|[ls s] rest]; simpl in H |- *; [inversion H; reflexivity|].
    destruct (fresh_items_tail _ _ _ Fr) as [Fs Fr'].
    destruct (exec tenv oracle n s st) as [[o st']|] eqn:E; [|discriminate].
    rewrite (rw_exec _ _ _ _ E Fs); simpl.
    destruct o; simpl.
    + apply rw_exec_items; auto.
    + inversion H; subst; simpl.
      destruct (find_label_fresh all [] Fa) as (N1 & _ & _).
      rewrite find_label_rw, N1; reflexivity.
    + inversion H; subst; simpl.
      destruct (find_label_fresh all [] Fa) as (_ & N2 & _).
      rewrite find_label_rw, N2; reflexivity.
    + rewrite find_label_rw.
      destruct (find_label l all) as [r'|] eqn:FL; simpl.
      * apply rw_exec_items; auto. eapply find_label_suffix_fresh; eauto.
      * inversion H; reflexivity.
    + inversion H; reflexivity.
Qed.

End RW.

(** ** The unrolling scheme *)

Fixpoint unroll (k : nat) (lb lc : label) (body : list item) : stmt :=
  match k with
  | O => SLoop body
  | S k' => SBlock [([], SBlock (rw_items lb lc body)); ([lc], unroll k' lb lc body); ([lb], SSkip)]
  end.

Section UNROLL.

Variable tenv : ident -> ikind.
Variable oracle : ident -> nat -> list Z -> Z.

Definition loop_fresh (lb lc : label) (body : list item) : Prop :=
  lb <> lc /\ fresh_items lb lc body /\ ~ In lb (gotos_of (SLoop body)) /\ ~ In lc (gotos_of (SLoop body)).

(** Gotos escaping a statement are among its [gotos_of]. *)
Lemma items_sub_find : forall l0 all r x, find_label l0 all = Some r ->
  In x (gotos_of (SBlock r)) -> In x (gotos_of (SBlock all)).
Proof.
  intros l0 all; induction all as [|[ls' s'] r' IH]; simpl; intros r x FL I; [discriminate|].
  destruct (existsb (Z.eqb l0) ls'); [inversion FL; subst; simpl in I; exact I|].
  rewrite in_app_iff; right; eapply IH; eauto.
Qed.

Lemma goto_escape_both : forall n,
  (forall s st l st', exec tenv oracle n s st = Some (OGoto l, st') -> In l (gotos_of s)) /\
  (forall all rest st l st', exec_items tenv oracle n all rest st = Some (OGoto l, st') ->
     (forall x, In x (gotos_of (SBlock rest)) -> In x (gotos_of (SBlock all))) ->
     In l (gotos_of (SBlock all))).
Proof.
  induction n as [|n [IHs IHi]]; [split; intros; discriminate|].
  split.
  - intros s st l st' H.
    destruct s; simpl in H |- *; try discriminate.
    + destruct (peval tenv (st_mem st) off) as [[o ko]|]; [|discriminate].
      destruct (peval tenv (st_mem st) e) as [[v kv]|]; discriminate.
    + destruct (peval_list tenv (st_mem st) args); [|discriminate]; destruct dst; discriminate.
    + destruct (peval tenv (st_mem st) c) as [[v k]|]; [|discriminate].
      rewrite in_app_iff; destruct (Z.eqb v 0); eauto.
    + destruct (exec_items tenv oracle n body body st) as [[o0 s0]|] eqn:E; [|discriminate].
      destruct o0; try discriminate.
      * exact (IHs _ _ _ _ H).
      * exact (IHs _ _ _ _ H).
      * inversion H; subst. exact (IHi _ _ _ _ _ E (fun x H => H)).
    + exact (IHi _ _ _ _ _ H (fun x H => H)).
    + inversion H; subst; auto.
    + destruct e as [e|]; [|discriminate]; destruct (peval tenv (st_mem st) e) as [[v k]|]; discriminate.
  - intros all rest st l st' H Sub.
    destruct rest as [|[ls s] rest]; simpl in H; [discriminate|].
    destruct (exec tenv oracle n s st) as [[o s1]|] eqn:E; [|discriminate].
    destruct o; try discriminate.
    + eapply IHi; eauto. intros x I; apply Sub; simpl; rewrite in_app_iff; auto.
    + destruct (find_label l0 all) eqn:FL.
      * eapply IHi; eauto. intros x I; eapply items_sub_find; eauto.
      * inversion H; subst. apply Sub; simpl; rewrite in_app_iff; left; eapply IHs; eauto.
Qed.

Lemma goto_escape : forall n s st l st', exec tenv oracle n s st = Some (OGoto l, st') -> In l (gotos_of s).
Proof. intros n; exact (proj1 (goto_escape_both n)). Qed.

Lemma goto_escape_items : forall n all rest st l st', exec_items tenv oracle n all rest st = Some (OGoto l, st') ->
  (forall x, In x (gotos_of (SBlock rest)) -> In x (gotos_of (SBlock all))) ->
  In l (gotos_of (SBlock all)).
Proof. intros n; exact (proj2 (goto_escape_both n)). Qed.

Lemma find_label_absent : forall l all, ~ In l (top_labels all) -> find_label l all = None.
Proof.
  intros l all H; destruct (find_label l all) eqn:E; auto; exfalso; apply H; eapply find_label_in; eauto.
Qed.

(** Composition lemmas with existential fuel. *)
Lemma ei_normal : forall n1 n2 s st st1 all ls r res,
  exec tenv oracle n1 s st = Some (ONormal, st1) -> exec_items tenv oracle n2 all r st1 = Some res ->
  exists n, exec_items tenv oracle n all ((ls, s) :: r) st = Some res.
Proof.
  intros n1 n2 s st st1 all ls r res H1 H2; exists (S (n1 + n2)); simpl.
  rewrite (exec_mono _ _ _ _ _ _ H1 (n1 + n2) (Nat.le_add_r n1 n2)).
  exact (exec_items_mono _ _ _ _ _ _ _ H2 (n1 + n2) (Nat.le_add_l n2 n1)).
Qed.

Lemma ei_goto : forall n1 n2 s st st1 all ls r l r' res,
  exec tenv oracle n1 s st = Some (OGoto l, st1) -> find_label l all = Some r' ->
  exec_items tenv oracle n2 all r' st1 = Some res ->
  exists n, exec_items tenv oracle n all ((ls, s) :: r) st = Some res.
Proof.
  intros n1 n2 s st st1 all ls r l r' res H1 F H2; exists (S (n1 + n2)); simpl.
  rewrite (exec_mono _ _ _ _ _ _ H1 (n1 + n2) (Nat.le_add_r n1 n2)), F.
  exact (exec_items_mono _ _ _ _ _ _ _ H2 (n1 + n2) (Nat.le_add_l n2 n1)).
Qed.

Lemma ei_stop : forall n1 s st o st1 all ls r,
  exec tenv oracle n1 s st = Some (o, st1) ->
  (o = OBreak \/ o = OContinue \/ (exists v, o = OReturn v) \/
   (exists l, o = OGoto l /\ find_label l all = None)) ->
  exists n, exec_items tenv oracle n all ((ls, s) :: r) st = Some (o, st1).
Proof.
  intros n1 s st o st1 all ls r H1 Ho; exists (S n1); simpl; rewrite H1.
  destruct Ho as [->|[->|[[v ->]|[l [-> F]]]]]; auto. rewrite F; reflexivity.
Qed.

Lemma ei_nil : forall all st, exists n, exec_items tenv oracle n all [] st = Some (ONormal, st).
Proof. intros all st; exists 1%nat; reflexivity. Qed.

Lemma ex_block : forall n b st res, exec_items tenv oracle n b b st = Some res ->
  exec tenv oracle (S n) (SBlock b) st = Some res.
Proof. intros; simpl; auto. Qed.

Lemma ex_skip : exists n, forall st, exec tenv oracle n SSkip st = Some (ONormal, st).
Proof. exists 1%nat; reflexivity. Qed.

Section TAIL.
Variables (lb lc : label) (c u : stmt).
Let B := [([], c); ([lc], u); ([lb], SSkip)].

Lemma tail_ok : forall n1 st1 o st', lb <> lc ->
  exec tenv oracle n1 u st1 = Some (o, st') -> o <> OBreak -> o <> OContinue ->
  (forall l, o = OGoto l -> l <> lb /\ l <> lc) ->
  exists n, exec_items tenv oracle n B [([lc], u); ([lb], SSkip)] st1 = Some (o, st').
Proof.
  intros n1 st1 o st' D H NB NC NG.
  destruct o.
  - destruct (ei_nil B st') as [n3 H3].
    destruct (ei_normal 1 n3 SSkip st' st' B [lb] [] _ eq_refl H3) as [n4 H4].
    exact (ei_normal _ _ _ _ _ _ _ _ _ H H4).
  - contradiction.
  - contradiction.
  - destruct (NG l eq_refl) as [N1 N2].
    apply (ei_stop _ _ _ _ _ _ _ _ H). right; right; right; exists l; split; auto.
    subst B; simpl. destruct (Z.eqb_spec l lc); [contradiction|]. destruct (Z.eqb_spec l lb); [contradiction|].
    reflexivity.
  - apply (ei_stop _ _ _ _ _ _ _ _ H); right; right; left; eauto.
Qed.

End TAIL.

Theorem unroll_sound : forall k lb lc body n st r,
  loop_fresh lb lc body ->
  exec tenv oracle n (SLoop body) st = Some r ->
  exists n', exec tenv oracle n' (unroll k lb lc body) st = Some r.
Proof.
  induction k as [|k IH]; intros lb lc body n st r Fr H; [exists n; exact H|].
  pose proof Fr as Fr0.
  destruct Fr as (Dl & Fi & Gb & Gc).
  destruct n as [|n]; [discriminate|].
  pose proof H as H0.
  simpl in H.
  destruct (exec_items tenv oracle n body body st) as [[o st1]|] eqn:E; [|discriminate].
  pose proof (rw_exec_items lb lc tenv oracle _ _ _ _ _ E Fi Fi) as Rw.
  pose proof (ex_block _ _ _ _ Rw) as Hcopy.
  set (B := [([], SBlock (rw_items lb lc body)); ([lc], unroll k lb lc body); ([lb], SSkip)]).
  assert (NB : find_label lb B = Some [([lb], SSkip)]).
  { subst B; simpl. rewrite Z.eqb_refl. destruct (Z.eqb_spec lb lc); [contradiction|]; reflexivity. }
  assert (NC : find_label lc B = Some [([lc], unroll k lb lc body); ([lb], SSkip)]).
  { subst B; simpl. rewrite Z.eqb_refl. reflexivity. }
  assert (Tail : forall st2 n2, exec tenv oracle n2 (SLoop body) st2 = Some r ->
            exists n, exec_items tenv oracle n B [([lc], unroll k lb lc body); ([lb], SSkip)] st2 = Some r).
  { intros st2 n2 H2. destruct (IH lb lc body n2 st2 r Fr0 H2) as [n1 H1].
    destruct r as [o' st']. destruct (loop_outcome _ _ _ _ _ _ _ H2) as [A1 A2].
    apply (tail_ok lb lc _ _ n1 st2 o' st' Dl H1 A1 A2).
    intros l ->. pose proof (goto_escape _ _ _ _ _ H2) as G. split; intros ->; contradiction. }
  destruct o; cbn [map_res map_out fst snd] in Hcopy.
  - destruct (Tail st1 n H) as [n2 T].
    destruct (ei_normal _ _ _ _ _ B [] _ _ Hcopy T) as [n3 H3].
    exists (S n3); apply ex_block; exact H3.
  - inversion H; subst.
    destruct (ei_nil B st1) as [n3 H3].
    destruct (ei_normal 1 n3 SSkip st1 st1 B [lb] [] _ eq_refl H3) as [n4 H4].
    destruct (ei_goto _ _ _ _ _ B [] [([lc], unroll k lb lc body); ([lb], SSkip)] lb _ _ Hcopy NB H4) as [n5 H5].
    exists (S n5); apply ex_block; exact H5.
  - destruct (Tail st1 n H) as [n2 T].
    destruct (ei_goto _ _ _ _ _ B [] [([lc], unroll k lb lc body); ([lb], SSkip)] lc _ _ Hcopy NC T) as [n5 H5].
    exists (S n5); apply ex_block; exact H5.
  - inversion H; subst.
    assert (Gl : In l (gotos_of (SLoop body))) by (eapply goto_escape; exact H0).
    assert (Ho : OGoto l = OBreak \/ OGoto l = OContinue \/ (exists v, OGoto l = OReturn v) \/
                 (exists l', OGoto l = OGoto l' /\ find_label l' B = None)).
    { right; right; right; exists l; split; auto.
      subst B; simpl. destruct (Z.eqb_spec l lc); [subst; contradiction|].
      destruct (Z.eqb_spec l lb); [subst; contradiction|]. reflexivity. }
    destruct (ei_stop _ _ _ _ _ B [] [([lc], unroll k lb lc body); ([lb], SSkip)] Hcopy Ho) as [n5 H5].
    exists (S n5); apply ex_block; exact H5.
  - inversion H; subst.
    assert (Ho : OReturn v = OBreak \/ OReturn v = OContinue \/ (exists v', OReturn v = OReturn v') \/
                 (exists l', OReturn v = OGoto l' /\ find_label l' B = None)) by (right; right; left; eauto).
    destruct (ei_stop _ _ _ _ _ B [] [([lc], unroll k lb lc body); ([lb], SSkip)] Hcopy Ho) as [n5 H5].
    exists (S n5); apply ex_block; exact H5.
Qed.

End UNROLL.
