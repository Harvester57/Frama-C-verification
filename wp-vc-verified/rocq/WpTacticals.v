(** * WpTacticals: WP interactive tacticals and their soundness

    Model of plugins/wp/src/Tactical.ml, WpTac.ml and the Tac*.ml rules
    on the sequents of [WpConditions].  A tactic maps a sequent to the
    list of subgoals it generates; [tactical_sound t] states that whenever
    every subgoal is valid, so is the goal.

    Verified tactics (each with a [*_sound] theorem): Cut, Clear, Split
    (and / implication / xor), NormalForm (CNF of xor), Range, Induction,
    Shift (lsl, lsr), ModMask, Rewrite, Overflow, Congruence (integer
    division), Compute (if-then-else), Separated, Filter and Lemma.

    Upstream variants reproduce the rules of Frama-C 35.0~~dev found
    unsound by the Stage 38 audit (issues #227, #229-#235); they are
    refuted in [NegativeWitnesses]. *)

From Stdlib Require Import ZArith Bool List Lia.
From WpVcVerified Require Import WpVcTypes WpConditions.
Import ListNotations.
Open Scope Z_scope.

Definition tactic := sequent -> option (list sequent).

Definition tactical_sound (t : tactic) : Prop :=
  forall s l, t s = Some l -> all_valid l -> valid s.

Definition with_hyp (s : sequent) (p : lform) (G : lform) : sequent := mkseq (SCons (Have p) (hyps s)) G.

Lemma all_valid_cons : forall s l, all_valid (s :: l) -> valid s /\ all_valid l.
Proof. intros s l H; split; [apply H; left; reflexivity | intros s' Hs'; apply H; right; exact Hs']. Qed.

Ltac av H := repeat (apply all_valid_cons in H; let V := fresh "V" in destruct H as [V H]).

Definition lv (n : nat) : lterm := LVar n.
Definition lc (z : Z) : lterm := LCst z.
Definition cmp (r : rel) (a b : lterm) : lform := FCmp r a b.

(* ========================================================================= *)
(* Cut and Clear (TacCut.ml, TacClear.ml)                                     *)
(* ========================================================================= *)

Definition tac_cut (p : lform) : tactic :=
  fun s => Some [mkseq (hyps s) p; with_hyp s p (goal s)].

Theorem tac_cut_sound : forall p, tactical_sound (tac_cut p).
Proof.
  intros p s l H Hv g Hh; inversion H; subst; clear H. av Hv.
  apply V0; simpl; split; [apply V; exact Hh | exact Hh].
Qed.

Fixpoint drop_nth (n : nat) (q : seqn) : seqn :=
  match n, q with
  | _, SNil => SNil
  | O, SCons _ r => r
  | S n', SCons s r => SCons s (drop_nth n' r)
  end.

Lemma drop_nth_weaker : forall n q g, seqn_sem g q -> seqn_sem g (drop_nth n q).
Proof.
  induction n; intros [|s r] g H; simpl in *; auto; [apply H|].
  destruct H as [H1 H2]; split; [exact H1 | apply IHn, H2].
Qed.

Definition tac_clear (n : nat) : tactic := fun s => Some [mkseq (drop_nth n (hyps s)) (goal s)].

Theorem tac_clear_sound : forall n, tactical_sound (tac_clear n).
Proof.
  intros n s l H Hv g Hh; inversion H; subst; clear H. av Hv. apply V; simpl; apply drop_nth_weaker, Hh.
Qed.

(* ========================================================================= *)
(* Split (TacSplit.ml) and NormalForm (WpTac.ml / TacNormalForm.ml)          *)
(* ========================================================================= *)

Definition tac_split : tactic :=
  fun s => match goal s with
           | FAnd p q => Some [mkseq (hyps s) p; mkseq (hyps s) q]
           | FImp p q => Some [with_hyp s p q]
           | FXor p q => Some [mkseq (hyps s) (FOr p q); mkseq (hyps s) (FImp p (FNot q));
                               mkseq (hyps s) (FImp q (FNot p))]
           | _ => None
           end.

(** TacSplit.ml:277-278: the [x \/ y] subgoal of a goal xor is missing. *)
Definition tac_split_upstream : tactic :=
  fun s => match goal s with
           | FXor p q => Some [mkseq (hyps s) (FImp p (FNot q)); mkseq (hyps s) (FImp q (FNot p))]
           | _ => tac_split s
           end.

Theorem tac_split_sound : tactical_sound tac_split.
Proof.
  intros [h gl] l H Hv g Hh; unfold tac_split in H; simpl in *.
  destruct gl; try discriminate; inversion H; subst; clear H; av Hv; simpl in *.
  - split; [apply V | apply V0]; exact Hh.
  - intros Hp; apply V; simpl; split; assumption.
  - destruct (V g Hh) as [Hp|Hq]; [left | right]; split; auto.
    + intro Hq; exact (V0 g Hh Hp Hq).
    + intro Hp; exact (V1 g Hh Hq Hp).
Qed.

(** CNF of [p xor q] is [(p \/ q) /\ (~p \/ ~q)] (WpTac.s_cnf_xor). *)
Definition tac_nf_xor : tactic :=
  fun s => match goal s with
           | FXor p q => Some [mkseq (hyps s) (FOr p q); mkseq (hyps s) (FOr (FNot p) (FNot q))]
           | _ => None
           end.

(** WpTac.ml:109: [~p -> q] and [~q -> p], the same clause twice. *)
Definition tac_nf_xor_upstream : tactic :=
  fun s => match goal s with
           | FXor p q => Some [mkseq (hyps s) (FImp (FNot p) q); mkseq (hyps s) (FImp (FNot q) p)]
           | _ => None
           end.

Theorem tac_nf_xor_sound : tactical_sound tac_nf_xor.
Proof.
  intros [h gl] l H Hv g Hh; unfold tac_nf_xor in H; simpl in *.
  destruct gl; try discriminate; inversion H; subst; clear H; av Hv; simpl in *.
  destruct (V g Hh) as [Hp|Hq]; destruct (V0 g Hh) as [Np|Nq].
  - contradiction.
  - left; split; assumption.
  - right; split; assumption.
  - contradiction.
Qed.

(* ========================================================================= *)
(* Range (TacRange.ml)                                                        *)
(* ========================================================================= *)

Definition zrange (lo hi : Z) : list Z :=
  map (fun i => lo + Z.of_nat i) (seq 0 (Z.to_nat (hi - lo + 1))).

Lemma zrange_in : forall lo hi v, lo <= v <= hi -> In v (zrange lo hi).
Proof.
  intros lo hi v H; unfold zrange; apply in_map_iff.
  exists (Z.to_nat (v - lo)); split; [rewrite Z2Nat.id by lia; lia|].
  apply in_seq; lia.
Qed.

(** Case split of a term [e] over [lo..hi]: [e < lo], each value, [e > hi]. *)
Definition tac_range (e : lterm) (lo hi : Z) : tactic :=
  fun s => if tclosed e then
             Some ([with_hyp s (cmp RLt e (lc lo)) (goal s)] ++
                   map (fun v => with_hyp s (cmp REq e (lc v)) (goal s)) (zrange lo hi) ++
                   [with_hyp s (cmp RLt (lc hi) e) (goal s)])
           else None.

Theorem tac_range_sound : forall e lo hi, tactical_sound (tac_range e lo hi).
Proof.
  intros e lo hi s l H Hv g Hh; unfold tac_range in H.
  destruct (tclosed e); inversion H; subst; clear H.
  set (v := leval g [] e).
  destruct (Z_lt_le_dec v lo) as [H1|H1]; [|destruct (Z_le_gt_dec v hi) as [H2|H2]].
  - apply (Hv (with_hyp s (cmp RLt e (lc lo)) (goal s))); [left; reflexivity|]. simpl; auto.
  - apply (Hv (with_hyp s (cmp REq e (lc v)) (goal s))).
    + right; apply in_app_iff; left; apply in_map_iff; exists v; split; [reflexivity|].
      apply zrange_in; lia.
    + simpl; auto.
  - apply (Hv (with_hyp s (cmp RLt (lc hi) e) (goal s))).
    + right; apply in_app_iff; right; left; reflexivity.
    + simpl; split; [lia | exact Hh].
Qed.

(* ========================================================================= *)
(* Variable occurrence and Induction (TacInduction.ml)                        *)
(* ========================================================================= *)

Fixpoint focc (x : nat) (f : lform) : bool :=
  match f with
  | FTrue | FFalse => false
  | FCmp _ a b => tocc x a || tocc x b
  | FNot p | FForall p | FExists p => focc x p
  | FAnd p q | FOr p q | FImp p q | FXor p q => focc x p || focc x q
  | FSep p lp q lq => tocc x p || tocc x lp || tocc x q || tocc x lq
  end.

Fixpoint step_occ (x : nat) (s : step) : bool :=
  match s with
  | Have p | When p | Core p | Init p | Typ p => focc x p
  | Branch c a b => focc x c || seqn_occ x a || seqn_occ x b
  | Either al => alts_occ x al
  end
with seqn_occ (x : nat) (q : seqn) : bool :=
  match q with SNil => false | SCons s r => step_occ x s || seqn_occ x r end
with alts_occ (x : nat) (al : alts) : bool :=
  match al with ANil => false | ACons q r => seqn_occ x q || alts_occ x r end.

Lemma fsat_occ_irrel : forall x p g b v, focc x p = false -> (fsat (gupd g x v) b p <-> fsat g b p).
Proof.
  intros x p; induction p; intros g b v H; simpl in *;
    repeat (match goal with H : _ || _ = false |- _ => apply orb_false_elim in H as [? ?] end);
    rewrite ?tocc_irrel by assumption; try tauto;
    try (rewrite IHp by assumption; tauto);
    try (rewrite IHp1, IHp2 by assumption; tauto).
  - split; intros Hp w; apply (IHp g (w :: b) v H), Hp.
  - split; intros [w Hp]; exists w; apply (IHp g (w :: b) v H), Hp.
Qed.

Lemma sem_occ_irrel : forall x g v,
  (forall s, step_occ x s = false -> (step_sem (gupd g x v) s <-> step_sem g s)) /\
  (forall q, seqn_occ x q = false -> (seqn_sem (gupd g x v) q <-> seqn_sem g q)) /\
  (forall al, alts_occ x al = false -> (alts_sem (gupd g x v) al <-> alts_sem g al)).
Proof.
  intros x g v; apply step_seqn_alts_ind; intros; simpl in *;
    repeat (match goal with H : _ || _ = false |- _ => apply orb_false_elim in H as [? ?] end);
    repeat (match goal with IH : ?a = false -> (_ <-> _), Ho : ?a = false |- _ =>
              rewrite (IH Ho); clear IH end);
    rewrite ?fsat_occ_irrel by assumption; tauto.
Qed.

Lemma gupd_twice : forall g x v w n, gupd (gupd g x v) x w n = gupd g x w n.
Proof. intros; unfold gupd; destruct (Nat.eqb n x); reflexivity. Qed.

Lemma gupd_comm : forall g x y v w n, x <> y -> gupd (gupd g x v) y w n = gupd (gupd g y w) x v n.
Proof.
  intros; unfold gupd; destruct (Nat.eqb_spec n y), (Nat.eqb_spec n x); subst; congruence.
Qed.

Lemma gupd_same : forall g x n, gupd g x (g x) n = g n.
Proof. intros; unfold gupd; destruct (Nat.eqb_spec n x); subst; reflexivity. Qed.

(** Induction on the free variable [x] from [n0], with a fresh [y]:
    base [G(n0)], upward step [n0 <= y, G(y) |- G(y+1)] and downward
    step [y <= n0, G(y) |- G(y-1)]; [x] must not occur in the
    hypotheses (they are moved into the goal by the upstream tactic). *)
Definition tac_induction (x y : nat) (n0 : Z) : tactic :=
  fun s =>
    if seqn_occ x (hyps s) || seqn_occ y (hyps s) || focc y (goal s) || Nat.eqb x y then None
    else
      let G := goal s in
      let Gy := fsubst x (lv y) G in
      Some [mkseq (hyps s) (fsubst x (lc n0) G);
            mkseq (SCons (Have (cmp RLe (lc n0) (lv y))) (SCons (Have Gy) (hyps s)))
                  (fsubst x (LOp OAdd (lv y) (lc 1)) G);
            mkseq (SCons (Have (cmp RLe (lv y) (lc n0))) (SCons (Have Gy) (hyps s)))
                  (fsubst x (LOp OSub (lv y) (lc 1)) G)].

Theorem tac_induction_sound : forall x y n0, tactical_sound (tac_induction x y n0).
Proof.
  intros x y n0 [h G] l H Hv g Hh; unfold tac_induction in H; simpl in *.
  destruct (seqn_occ x h) eqn:Ox; [discriminate|]; destruct (seqn_occ y h) eqn:Oy; [discriminate|];
    destruct (focc y G) eqn:Oyg; [discriminate|]; destruct (Nat.eqb_spec x y) as [Exy|Nxy]; [discriminate|].
  simpl in H; inversion H; subst; clear H. av Hv. simpl in *.
  (* G at x := n, for every n *)
  assert (Hh' : forall n, seqn_sem (gupd g x n) h) by (intros n; apply (proj1 (proj2 (sem_occ_irrel x g n))); auto).
  assert (Gat : forall n, fsat (gupd g x n) [] G -> forall w, fsat (gupd (gupd g y w) x n) [] G).
  { intros n Hn w.
    apply (proj2 (fsat_ext G (gupd (gupd g y w) x n) (gupd (gupd g x n) y w) []
                    (fun m => eq_sym (gupd_comm g x y n w m Nxy)))).
    apply (proj2 (fsat_occ_irrel y G (gupd g x n) [] w Oyg)); exact Hn. }
  assert (Step : forall n d, (d = 1 \/ d = -1) -> fsat (gupd g x n) [] G ->
                 (d = 1 -> n0 <= n) -> (d = -1 -> n <= n0) -> fsat (gupd g x (n + d)) [] G).
  { intros n d Hd Hn Hup Hdn.
    set (g' := gupd g y n).
    assert (Hyv : g' y = n) by (unfold g', gupd; rewrite Nat.eqb_refl; reflexivity).
    assert (Hhg' : seqn_sem g' h) by (apply (proj1 (proj2 (sem_occ_irrel y g n))); auto).
    assert (HGy : fsat g' [] (fsubst x (lv y) G)).
    { apply fsubst_sound; [reflexivity|]. simpl. rewrite Hyv. exact (Gat n Hn n). }
    assert (Fin : forall e, leval g' [] e = n + d -> fsat g' [] (fsubst x e G) -> tclosed e = true ->
                  fsat (gupd g x (n + d)) [] G).
    { intros e He Hf Hc. apply fsubst_sound in Hf; [|exact Hc]. rewrite He in Hf.
      apply (proj1 (fsat_ext G _ _ [] (fun m => gupd_comm g y x n (n + d) m (not_eq_sym Nxy)))) in Hf.
      exact (proj1 (fsat_occ_irrel y G (gupd g x (n + d)) [] n Oyg) Hf). }
    destruct Hd as [Hd|Hd]; subst d.
    - apply (Fin (LOp OAdd (lv y) (lc 1))); [simpl; rewrite Hyv; reflexivity | | reflexivity].
      apply (V0 g'); simpl; split; [rewrite Hyv; apply Hup; reflexivity | split; [exact HGy | exact Hhg']].
    - apply (Fin (LOp OSub (lv y) (lc 1))); [simpl; rewrite Hyv; lia | | reflexivity].
      apply (V1 g'); simpl; split; [rewrite Hyv; apply Hdn; reflexivity | split; [exact HGy | exact Hhg']]. }
  assert (Base : fsat (gupd g x n0) [] G)
    by (pose proof (V g Hh) as Vb; simpl in Vb; apply fsubst_sound in Vb; [exact Vb | reflexivity]).
  assert (Up : forall k, fsat (gupd g x (n0 + Z.of_nat k)) [] G).
  { induction k; [replace (n0 + Z.of_nat 0) with n0 by lia; exact Base|].
    replace (n0 + Z.of_nat (S k)) with (n0 + Z.of_nat k + 1) by lia.
    apply Step; [left; reflexivity | exact IHk | intros _; lia | intros; lia]. }
  assert (Dn : forall k, fsat (gupd g x (n0 - Z.of_nat k)) [] G).
  { induction k; [replace (n0 - Z.of_nat 0) with n0 by lia; exact Base|].
    replace (n0 - Z.of_nat (S k)) with (n0 - Z.of_nat k + -1) by lia.
    apply Step; [right; reflexivity | exact IHk | intros; lia | intros _; lia]. }
  apply (fsat_ext G _ _ [] (gupd_same g x)).
  destruct (Z_le_gt_dec n0 (g x)) as [Hle|Hgt].
  - replace (g x) with (n0 + Z.of_nat (Z.to_nat (g x - n0))) by (rewrite Z2Nat.id; lia). apply Up.
  - replace (g x) with (n0 - Z.of_nat (Z.to_nat (n0 - g x))) by (rewrite Z2Nat.id; lia). apply Dn.
Qed.

(* ========================================================================= *)
(* Term replacement and the rewriting tacticals                               *)
(* ========================================================================= *)

Definition binop_eqb (a b : binop) : bool :=
  match a, b with
  | OAdd, OAdd | OSub, OSub | OMul, OMul | ODiv, ODiv | OMod, OMod
  | OLt, OLt | OLe, OLe | OEq, OEq | ONe, ONe | OLand, OLand | OLor, OLor
  | OBand, OBand | OBor, OBor | OBxor, OBxor | OShl, OShl | OShr, OShr => true
  | _, _ => false
  end.

Lemma binop_eqb_eq : forall a b, binop_eqb a b = true -> a = b.
Proof. intros [] []; simpl; congruence. Qed.

Fixpoint lterm_eqb (a b : lterm) : bool :=
  match a, b with
  | LVar n, LVar m | LBnd n, LBnd m => Nat.eqb n m
  | LCst z, LCst w => Z.eqb z w
  | LOp o x y, LOp o' x' y' => binop_eqb o o' && lterm_eqb x x' && lterm_eqb y y'
  | LNeg x, LNeg x' => lterm_eqb x x'
  | LWrap l h x, LWrap l' h' x' => Z.eqb l l' && Z.eqb h h' && lterm_eqb x x'
  | LIte c x y, LIte c' x' y' => lterm_eqb c c' && lterm_eqb x x' && lterm_eqb y y'
  | _, _ => false
  end.

Lemma lterm_eqb_eq : forall a b, lterm_eqb a b = true -> a = b.
Proof.
  induction a; intros [] H; simpl in H; try discriminate;
    repeat (match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end);
    repeat (match goal with
            | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
            | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
            | H : binop_eqb _ _ = true |- _ => apply binop_eqb_eq in H
            end); subst;
    try reflexivity; f_equal; auto.
Qed.

Fixpoint trepl (u v t : lterm) : lterm :=
  if lterm_eqb t u then v else
  match t with
  | LOp o x y => LOp o (trepl u v x) (trepl u v y)
  | LNeg x => LNeg (trepl u v x)
  | LWrap lo hi x => LWrap lo hi (trepl u v x)
  | LIte c x y => LIte (trepl u v c) (trepl u v x) (trepl u v y)
  | _ => t
  end.

Fixpoint frepl (u v : lterm) (f : lform) : lform :=
  match f with
  | FTrue | FFalse => f
  | FCmp r a b => FCmp r (trepl u v a) (trepl u v b)
  | FNot p => FNot (frepl u v p)
  | FAnd p q => FAnd (frepl u v p) (frepl u v q)
  | FOr p q => FOr (frepl u v p) (frepl u v q)
  | FImp p q => FImp (frepl u v p) (frepl u v q)
  | FXor p q => FXor (frepl u v p) (frepl u v q)
  | FSep p lp q lq => FSep (trepl u v p) (trepl u v lp) (trepl u v q) (trepl u v lq)
  | FForall p => FForall (frepl u v p)
  | FExists p => FExists (frepl u v p)
  end.

Lemma trepl_hit : forall t u v g b, lterm_eqb t u = true -> tclosed u = true -> tclosed v = true ->
  leval g [] u = leval g [] v -> leval g b v = leval g b t.
Proof.
  intros t u v g b H Hu Hv E. apply lterm_eqb_eq in H; subst.
  rewrite (leval_closed v g b []), (leval_closed u g b []) by assumption. symmetry; exact E.
Qed.

Lemma trepl_eq : forall u v t, trepl u v t =
  if lterm_eqb t u then v else
  match t with
  | LOp o x y => LOp o (trepl u v x) (trepl u v y)
  | LNeg x => LNeg (trepl u v x)
  | LWrap lo hi x => LWrap lo hi (trepl u v x)
  | LIte c x y => LIte (trepl u v c) (trepl u v x) (trepl u v y)
  | _ => t
  end.
Proof. intros u v t; destruct t; reflexivity. Qed.

Lemma trepl_sound : forall u v g, tclosed u = true -> tclosed v = true ->
  leval g [] u = leval g [] v -> forall t b, leval g b (trepl u v t) = leval g b t.
Proof.
  intros u v g Hu Hv E t; induction t; intros b; rewrite trepl_eq;
    match goal with |- context [lterm_eqb ?t0 u] => destruct (lterm_eqb t0 u) eqn:Eq end;
    first [exact (trepl_hit _ u v g b Eq Hu Hv E)
          | simpl; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; reflexivity].
Qed.

Lemma frepl_sound : forall u v g, tclosed u = true -> tclosed v = true ->
  leval g [] u = leval g [] v -> forall f b, fsat g b (frepl u v f) <-> fsat g b f.
Proof.
  intros u v g Hu Hv E f; induction f; intros b; simpl;
    rewrite ?(trepl_sound u v g Hu Hv E); try tauto;
    try (rewrite IHf; tauto); try (rewrite IHf1, IHf2; tauto).
  - split; intros H w; apply IHf, H.
  - split; intros [w H]; exists w; apply IHf, H.
Qed.

(** Rewrite with a top-level hypothesis [u = v] (TacRewrite.ml). *)
Definition tac_rewrite : tactic :=
  fun s => match hyps s with
           | SCons (Have (FCmp REq u v)) _ =>
               if tclosed u && tclosed v then Some [mkseq (hyps s) (frepl u v (goal s))] else None
           | _ => None
           end.

Theorem tac_rewrite_sound : tactical_sound tac_rewrite.
Proof.
  intros [h G] l H Hv g Hh; unfold tac_rewrite in H; simpl in *.
  destruct h as [|st r]; try discriminate. destruct st; try discriminate. destruct p; try discriminate.
  destruct r0; try discriminate. destruct (tclosed x && tclosed y) eqn:E; [|discriminate].
  apply andb_prop in E as [Ex Ey]. inversion H; subst; clear H. av Hv.
  pose proof (V g Hh) as HG. simpl in HG. destruct Hh as [Hxy _]. simpl in Hxy.
  apply (frepl_sound x y g Ex Ey Hxy G []); exact HG.
Qed.

(** A conditional term rewrite: [u] replaced by [v] in the goal under
    hypothesis [c]; [side] lists the side goals proving [c]. *)
Definition rewrite_under (s : sequent) (c : lform) (u v : lterm) : list sequent :=
  [mkseq (hyps s) c; with_hyp s c (frepl u v (goal s))].

Lemma rewrite_under_sound : forall s c u v,
  tclosed u = true -> tclosed v = true ->
  (forall g, fsat g [] c -> leval g [] u = leval g [] v) ->
  all_valid (rewrite_under s c u v) -> valid s.
Proof.
  intros [h G] c u v Hu Hv E Hall g Hh; unfold rewrite_under in Hall; av Hall; simpl in *.
  assert (Hc : fsat g [] c) by (apply V; exact Hh).
  apply (frepl_sound u v g Hu Hv (E g Hc) G []). apply V0; simpl; split; assumption.
Qed.

(* ========================================================================= *)
(* Shift and ModMask (TacShift.ml, TacModMask.ml)                             *)
(* ========================================================================= *)

Definition nonneg (a : lterm) : lform := cmp RLe (lc 0) a.

(** [a << k = a * 2^k] for [k >= 0] (no side condition). *)
Definition tac_shift_left (a : lterm) (k : Z) : tactic :=
  fun s => if tclosed a && (0 <=? k) then
             Some (rewrite_under s FTrue (LOp OShl a (lc k)) (LOp OMul a (lc (2 ^ k))))
           else None.

(** [a >> k = a / 2^k] needs [0 <= a] (C division truncates). *)
Definition tac_shift_right (a : lterm) (k : Z) : tactic :=
  fun s => if tclosed a && (0 <=? k) then
             Some (rewrite_under s (nonneg a) (LOp OShr a (lc k)) (LOp ODiv a (lc (2 ^ k))))
           else None.

(** [a % 2^k = a & (2^k - 1)] needs [0 <= a]. *)
Definition tac_modmask (a : lterm) (k : Z) : tactic :=
  fun s => if tclosed a && (0 <=? k) then
             Some (rewrite_under s (nonneg a) (LOp OMod a (lc (2 ^ k))) (LOp OBand a (lc (2 ^ k - 1))))
           else None.

Theorem tac_shift_left_sound : forall a k, tactical_sound (tac_shift_left a k).
Proof.
  intros a k s l H Hv; unfold tac_shift_left in H.
  destruct (tclosed a && (0 <=? k)) eqn:E; [|discriminate]. apply andb_prop in E as [Ea Ek].
  apply Z.leb_le in Ek. inversion H; subst; clear H.
  apply (rewrite_under_sound s FTrue (LOp OShl a (lc k)) (LOp OMul a (lc (2 ^ k)))); simpl; try rewrite Ea; auto.
  intros g _; apply Z.shiftl_mul_pow2; exact Ek.
Qed.

Theorem tac_shift_right_sound : forall a k, tactical_sound (tac_shift_right a k).
Proof.
  intros a k s l H Hv; unfold tac_shift_right in H.
  destruct (tclosed a && (0 <=? k)) eqn:E; [|discriminate]. apply andb_prop in E as [Ea Ek].
  apply Z.leb_le in Ek. inversion H; subst; clear H.
  apply (rewrite_under_sound s (nonneg a) (LOp OShr a (lc k)) (LOp ODiv a (lc (2 ^ k)))); simpl; try rewrite Ea; auto.
  intros g Ha; simpl in Ha. rewrite Z.shiftr_div_pow2 by exact Ek.
  rewrite Z.quot_div_nonneg; [reflexivity | exact Ha | apply Z.pow_pos_nonneg; lia].
Qed.

Theorem tac_modmask_sound : forall a k, tactical_sound (tac_modmask a k).
Proof.
  intros a k s l H Hv; unfold tac_modmask in H.
  destruct (tclosed a && (0 <=? k)) eqn:E; [|discriminate]. apply andb_prop in E as [Ea Ek].
  apply Z.leb_le in Ek. inversion H; subst; clear H.
  apply (rewrite_under_sound s (nonneg a) (LOp OMod a (lc (2 ^ k))) (LOp OBand a (lc (2 ^ k - 1)))); simpl; try rewrite Ea; auto.
  intros g Ha; simpl in Ha.
  assert (E1 : 2 ^ k - 1 = Z.ones k) by (rewrite Z.ones_equiv; lia).
  rewrite E1, Z.land_ones by exact Ek.
  rewrite Z.rem_mod_nonneg; [reflexivity | exact Ha | apply Z.pow_pos_nonneg; lia].
Qed.

(* ========================================================================= *)
(* Overflow (TacOverflow.ml)                                                  *)
(* ========================================================================= *)

Definition ov_value (lo hi : Z) (a : lterm) : lterm :=
  LOp OAdd (lc lo) (LOp OMod (LOp OSub a (lc lo)) (lc (hi - lo + 1))).

(** Cases of [to_cint a] over [lo..hi]: in range it is [a]; above the
    range ([a - lo >= 0]) the truncated remainder is the wrap-around; below
    the range the term is kept. *)
Definition tac_overflow (lo hi : Z) (a : lterm) : tactic :=
  fun s =>
    if tclosed a && (lo <=? hi) then
      let w := LWrap lo hi a in
      Some [with_hyp s (FAnd (cmp RLe (lc lo) a) (cmp RLe a (lc hi))) (frepl w a (goal s));
            with_hyp s (cmp RLt a (lc lo)) (goal s);
            with_hyp s (cmp RLt (lc hi) a) (frepl w (ov_value lo hi a) (goal s))]
    else None.

(** TacOverflow.ml:34: the Lower case also uses [min + ((v - min) mod len)]
    with the truncated remainder, which is out of range for [v < min]. *)
Definition tac_overflow_upstream (lo hi : Z) (a : lterm) : tactic :=
  fun s =>
    if tclosed a && (lo <=? hi) then
      let w := LWrap lo hi a in
      Some [with_hyp s (FAnd (cmp RLe (lc lo) a) (cmp RLe a (lc hi))) (frepl w a (goal s));
            with_hyp s (cmp RLt a (lc lo)) (frepl w (ov_value lo hi a) (goal s));
            with_hyp s (cmp RLt (lc hi) a) (frepl w (ov_value lo hi a) (goal s))]
    else None.

Theorem tac_overflow_sound : forall lo hi a, tactical_sound (tac_overflow lo hi a).
Proof.
  intros lo hi a [h G] l H Hv g Hh; unfold tac_overflow in H.
  destruct (tclosed a && (lo <=? hi)) eqn:E; [|discriminate]. apply andb_prop in E as [Ea Elh].
  apply Z.leb_le in Elh. inversion H; subst; clear H. av Hv. simpl in *.
  set (x := leval g [] a).
  destruct (Z_lt_le_dec x lo) as [H1|H1]; [apply V0; simpl; split; assumption|].
  destruct (Z_le_gt_dec x hi) as [H2|H2].
  - apply (frepl_sound (LWrap lo hi a) a g); simpl; try rewrite Ea; auto.
    + unfold wrap. fold x. rewrite Z.mod_small by lia. lia.
    + apply V; simpl; split; [split; assumption | exact Hh].
  - apply (frepl_sound (LWrap lo hi a) (ov_value lo hi a) g); simpl; try rewrite Ea; auto.
    + unfold wrap; fold x. rewrite Z.rem_mod_nonneg by lia. reflexivity.
    + apply V1; simpl; split; [lia | exact Hh].
Qed.

(* ========================================================================= *)
(* Congruence on integer division (TacCongruence.ml)                          *)
(* ========================================================================= *)

(** [a / k <= b] with [k > 0]: verified side goals [0 <= a] and
    [a < k * (b + 1)]; the upstream rule (TacCongruence.ml:100) proves
    [a <= k * (b + 1)] only. *)
Definition tac_congruence (s : sequent) : option (list sequent) :=
  match goal s with
  | FCmp RLe (LOp ODiv a (LCst k)) b =>
      if (0 <? k) && tclosed a && tclosed b then
        Some [mkseq (hyps s) (nonneg a);
              mkseq (hyps s) (cmp RLt a (LOp OMul (lc k) (LOp OAdd b (lc 1))))]
      else None
  | _ => None
  end.

Definition tac_congruence_upstream (s : sequent) : option (list sequent) :=
  match goal s with
  | FCmp RLe (LOp ODiv a (LCst k)) b =>
      if (0 <? k) && tclosed a && tclosed b then
        Some [mkseq (hyps s) (cmp RLe a (LOp OMul (lc k) (LOp OAdd b (lc 1))))]
      else None
  | _ => None
  end.

Theorem tac_congruence_sound : tactical_sound tac_congruence.
Proof.
  intros [h G] l H Hv g Hh; unfold tac_congruence in H; simpl in *.
  destruct G as [| |r x y| | | | | | | |]; try discriminate.
  destruct r; try discriminate. destruct x as [| | |o a k| | |]; try discriminate.
  destruct o; try discriminate. destruct k as [| |k| | | |]; try discriminate.
  destruct ((0 <? k) && tclosed a && tclosed y) eqn:E; [|discriminate].
  apply andb_prop in E as [E _]; apply andb_prop in E as [Ek _]; apply Z.ltb_lt in Ek.
  inversion H; subst; clear H. av Hv. simpl in *.
  pose proof (V g Hh) as Ha; pose proof (V0 g Hh) as Hlt; simpl in Ha, Hlt.
  rewrite Z.quot_div_nonneg by lia.
  assert (leval g [] a / k < leval g [] y + 1); [apply Z.div_lt_upper_bound; lia | lia].
Qed.

(* ========================================================================= *)
(* Compute: if-then-else case split (TacCompute.ml)                           *)
(* ========================================================================= *)

Definition tac_compute_ite (c x y : lterm) : tactic :=
  fun s =>
    if tclosed c && tclosed x && tclosed y then
      let t := LIte c x y in
      Some [with_hyp s (cmp RNe c (lc 0)) (frepl t x (goal s));
            with_hyp s (cmp REq c (lc 0)) (frepl t y (goal s))]
    else None.

(** TacCompute.ml:22/42-47: [Split (c, a, b)] is matched as
    [Split (a, b, c)]: the guard is the else-branch and the then-case
    rewrites to the condition. *)
Definition tac_compute_ite_upstream (c x y : lterm) : tactic :=
  fun s =>
    if tclosed c && tclosed x && tclosed y then
      let t := LIte c x y in
      Some [with_hyp s (cmp RNe y (lc 0)) (frepl t c (goal s));
            with_hyp s (cmp REq y (lc 0)) (frepl t x (goal s))]
    else None.

Theorem tac_compute_ite_sound : forall c x y, tactical_sound (tac_compute_ite c x y).
Proof.
  intros c x y [h G] l H Hv g Hh; unfold tac_compute_ite in H.
  destruct (tclosed c && tclosed x && tclosed y) eqn:E; [|discriminate].
  apply andb_prop in E as [E Ey]; apply andb_prop in E as [Ec Ex].
  inversion H; subst; clear H. av Hv. simpl in *.
  destruct (Z.eqb_spec (leval g [] c) 0) as [Z0|NZ].
  - apply (frepl_sound (LIte c x y) y g); simpl; rewrite ?Ec, ?Ex, ?Ey; auto.
    + rewrite Z0; reflexivity.
    + apply V0; simpl; split; [exact Z0 | exact Hh].
  - apply (frepl_sound (LIte c x y) x g); simpl; rewrite ?Ec, ?Ex, ?Ey; auto.
    + destruct (Z.eqb_spec (leval g [] c) 0); [contradiction | reflexivity].
    + apply V; simpl; split; [exact NZ | exact Hh].
Qed.

(* ========================================================================= *)
(* Separated (TacHavoc.ml)                                                    *)
(* ========================================================================= *)

Definition sep_cases (p lp q lq : lterm) : lform :=
  FOr (cmp RLe lp (lc 0)) (FOr (cmp RLe lq (lc 0))
    (FOr (cmp RLe (LOp OAdd p lp) q) (cmp RLe (LOp OAdd q lq) p))).

(** Goal [!separated]: the verified rule unfolds the full definition of
    memaddr.mlw (empty ranges included). *)
Definition tac_separated : tactic :=
  fun s => match goal s with
           | FNot (FSep p lp q lq) => Some [with_hyp s (sep_cases p lp q lq) FFalse]
           | _ => None
           end.

(** TacHavoc.ml:68-76: the empty-range case is missing and the overlap
    case is guarded by [~(L /\ R)]. *)
Definition tac_separated_upstream : tactic :=
  fun s => match goal s with
           | FNot (FSep p lp q lq) =>
               let L := cmp RLe (LOp OAdd p lp) q in
               let R := cmp RLe (LOp OAdd q lq) p in
               Some [with_hyp s L FFalse; with_hyp s R FFalse; with_hyp s (FNot (FAnd L R)) FTrue]
           | _ => None
           end.

Theorem tac_separated_sound : tactical_sound tac_separated.
Proof.
  intros [h G] l H Hv g Hh; unfold tac_separated in H; simpl in *.
  destruct G as [| | | G0 | | | | | | |]; try discriminate.
  destruct G0 as [| | | | | | | | p lp q lq | |]; try discriminate.
  inversion H; subst; clear H. av Hv. simpl in *.
  intros Hs; apply (V g); simpl; split; [exact Hs | exact Hh].
Qed.

(* ========================================================================= *)
(* Filter (TacFilter.ml / Filtering.compute)                                  *)
(* ========================================================================= *)

Definition tac_filter (acc : lform -> bool) : tactic := fun s => Some [filter_seq acc s].
Definition tac_filter_upstream (acc : lform -> bool) : tactic := fun s => Some [filter_seq_upstream acc s].

Theorem tac_filter_sound : forall acc, tactical_sound (tac_filter acc).
Proof.
  intros acc s l H Hv; inversion H; subst; clear H. av Hv. exact (filter_sound acc s V).
Qed.

(* ========================================================================= *)
(* Lemma (TacLemma.ml)                                                        *)
(* ========================================================================= *)

(** Lemma database: [nth j db] is lemma [j]; lemma [cur] is being proved.
    The verified rule only cites lemmas strictly before [cur]. *)
Definition lemma_valid (db : list lform) (j : nat) : Prop := valid (mkseq SNil (nth j db FTrue)).

Definition tac_lemma (db : list lform) (cur j : nat) : tactic :=
  fun s => if Nat.ltb j cur then Some [with_hyp s (nth j db FTrue) (goal s)] else None.

(** TacLemma.ml:71: any lemma of the database is accepted, including the
    one being proved. *)
Definition tac_lemma_upstream (db : list lform) (cur j : nat) : tactic :=
  fun s => if Nat.ltb j (length db) then Some [with_hyp s (nth j db FTrue) (goal s)] else None.

Theorem tac_lemma_sound : forall db cur j,
  (forall i, (i < cur)%nat -> lemma_valid db i) -> tactical_sound (tac_lemma db cur j).
Proof.
  intros db cur j Hdb s l H Hv g Hh; unfold tac_lemma in H.
  destruct (Nat.ltb_spec j cur) as [Hj|Hj]; [|discriminate]. inversion H; subst; clear H. av Hv.
  apply V; simpl; split; [apply (Hdb j Hj g I) | exact Hh].
Qed.
