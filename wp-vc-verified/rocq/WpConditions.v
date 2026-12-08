(** * WpConditions: sequents and their simplifiers

    Model of plugins/wp/src/Conditions.ml, Pcond.ml, Letify.ml,
    Cleaning.ml, Filtering.ml and Splitter.ml on a first-order logic over
    mathematical integers ([lform]) with de Bruijn bound variables.

    - Sequents: a sequence of steps ([Have], [When], [Core], [Init],
      [Typ], [Branch], [Either]) and a goal; [valid] = for every
      valuation of the free variables, the steps imply the goal.
    - [simp] ([FTrue]/[FFalse] elimination, contradiction detection,
      constant [Branch] pruning), [letify] (definition [x = t] extraction
      with occurs-check and substitution everywhere), [clean] (hypothesis
      dropping), [filter_seq] (polarity-aware weakening, [Branch]
      conditions kept) and the splitters: each is proved sound in the
      direction "simplified sequents valid => original sequent valid"
      ([simp_sound], [letify_sound], [clean_sound], [filter_sound],
      [split_goal_sound], [split_branch_sound]).
    - [filter_seq_upstream] reproduces Conditions.map_condition
      (Conditions.ml:702): it also filters the [Branch] condition, which
      is unsound (issue #227, refuted in [NegativeWitnesses]). *)

From Stdlib Require Import ZArith Bool List Lia.
From WpVcVerified Require Import WpVcTypes.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Terms and formulas                                                         *)
(* ========================================================================= *)

Inductive lterm : Type :=
  | LVar (n : nat)
  | LBnd (k : nat)
  | LCst (z : Z)
  | LOp (o : binop) (x y : lterm)
  | LNeg (x : lterm)
  | LWrap (lo hi : Z) (x : lterm)
  | LIte (c x y : lterm).

Inductive lform : Type :=
  | FTrue
  | FFalse
  | FCmp (r : rel) (x y : lterm)
  | FNot (p : lform)
  | FAnd (p q : lform)
  | FOr (p q : lform)
  | FImp (p q : lform)
  | FXor (p q : lform)
  | FSep (p lp q lq : lterm)
  | FForall (p : lform)
  | FExists (p : lform).

Definition genv := nat -> Z.

(** [to_cint]: wrap-around into the range [lo..hi] (floor modulo). *)
Definition wrap (lo hi a : Z) : Z := lo + Z.modulo (a - lo) (hi - lo + 1).

Fixpoint leval (g : genv) (b : list Z) (t : lterm) : Z :=
  match t with
  | LVar n => g n
  | LBnd k => nth k b 0
  | LCst z => z
  | LOp o x y => binop_sem o (leval g b x) (leval g b y)
  | LNeg x => - leval g b x
  | LWrap lo hi x => wrap lo hi (leval g b x)
  | LIte c x y => if Z.eqb (leval g b c) 0 then leval g b y else leval g b x
  end.

(** [separated(p, lp, q, lq)] of share/why3/frama_c_wp/memaddr.mlw:81-85
    on addresses of one base. *)
Definition sep_sem (p lp q lq : Z) : Prop := lp <= 0 \/ lq <= 0 \/ p + lp <= q \/ q + lq <= p.

Fixpoint fsat (g : genv) (b : list Z) (f : lform) : Prop :=
  match f with
  | FTrue => True
  | FFalse => False
  | FCmp r x y => rel_sem r (leval g b x) (leval g b y)
  | FNot p => ~ fsat g b p
  | FAnd p q => fsat g b p /\ fsat g b q
  | FOr p q => fsat g b p \/ fsat g b q
  | FImp p q => fsat g b p -> fsat g b q
  | FXor p q => (fsat g b p /\ ~ fsat g b q) \/ (~ fsat g b p /\ fsat g b q)
  | FSep p lp q lq => sep_sem (leval g b p) (leval g b lp) (leval g b q) (leval g b lq)
  | FForall p => forall v, fsat g (v :: b) p
  | FExists p => exists v, fsat g (v :: b) p
  end.

(* ========================================================================= *)
(* Quantifier-free formulas are decidable                                     *)
(* ========================================================================= *)

Fixpoint qf (p : lform) : bool :=
  match p with
  | FForall _ | FExists _ => false
  | FNot q => qf q
  | FAnd a b | FOr a b | FImp a b | FXor a b => qf a && qf b
  | _ => true
  end.

Definition sep_dec (p lp q lq : Z) : bool :=
  (lp <=? 0) || (lq <=? 0) || (p + lp <=? q) || (q + lq <=? p).

Fixpoint fdec (g : genv) (b : list Z) (f : lform) : bool :=
  match f with
  | FTrue => true
  | FFalse => false
  | FCmp r x y => rel_dec r (leval g b x) (leval g b y)
  | FNot p => negb (fdec g b p)
  | FAnd p q => fdec g b p && fdec g b q
  | FOr p q => fdec g b p || fdec g b q
  | FImp p q => negb (fdec g b p) || fdec g b q
  | FXor p q => xorb (fdec g b p) (fdec g b q)
  | FSep p lp q lq => sep_dec (leval g b p) (leval g b lp) (leval g b q) (leval g b lq)
  | FForall _ | FExists _ => false
  end.

Ltac bconv :=
  match goal with
  | IH : true = true <-> ?P |- _ => assert (P) by (apply IH; reflexivity); clear IH
  | IH : false = true <-> ?P |- _ => assert (~ P) by (rewrite <- IH; discriminate); clear IH
  end.

Lemma fdec_spec : forall p g b, qf p = true -> (fdec g b p = true <-> fsat g b p).
Proof.
  induction p; intros g b H; simpl in *; try discriminate;
    try (split; intros; first [reflexivity | exact I | discriminate | contradiction]).
  - apply rel_dec_spec.
  - specialize (IHp g b H). destruct (fdec g b p); simpl;
      repeat bconv; split; intro Hx; try reflexivity; try discriminate; tauto.
  - apply andb_prop in H as [H1 H2]; specialize (IHp1 g b H1); specialize (IHp2 g b H2).
    destruct (fdec g b p1), (fdec g b p2); simpl;
      repeat bconv; split; intro Hx; try reflexivity; try discriminate; tauto.
  - apply andb_prop in H as [H1 H2]; specialize (IHp1 g b H1); specialize (IHp2 g b H2).
    destruct (fdec g b p1), (fdec g b p2); simpl;
      repeat bconv; split; intro Hx; try reflexivity; try discriminate; tauto.
  - apply andb_prop in H as [H1 H2]; specialize (IHp1 g b H1); specialize (IHp2 g b H2).
    destruct (fdec g b p1), (fdec g b p2); simpl;
      repeat bconv; split; intro Hx; try reflexivity; try discriminate; tauto.
  - apply andb_prop in H as [H1 H2]; specialize (IHp1 g b H1); specialize (IHp2 g b H2).
    destruct (fdec g b p1), (fdec g b p2); simpl;
      repeat bconv; split; intro Hx; try reflexivity; try discriminate; tauto.
  - unfold sep_dec, sep_sem. rewrite !orb_true_iff, !Z.leb_le; tauto.
Qed.

Lemma fsat_dec : forall p g b, qf p = true -> fsat g b p \/ ~ fsat g b p.
Proof.
  intros p g b H. destruct (fdec g b p) eqn:E.
  - left; apply fdec_spec; assumption.
  - right; intro C; apply fdec_spec in C; [congruence | exact H].
Qed.

(* ========================================================================= *)
(* Sequents (Conditions.ml)                                                   *)
(* ========================================================================= *)

Inductive step : Type :=
  | Have (p : lform)
  | When (p : lform)
  | Core (p : lform)
  | Init (p : lform)
  | Typ (p : lform)
  | Branch (c : lform) (th el : seqn)
  | Either (alts : alts)
with seqn : Type :=
  | SNil
  | SCons (s : step) (rest : seqn)
with alts : Type :=
  | ANil
  | ACons (q : seqn) (rest : alts).

Scheme step_ind3 := Induction for step Sort Prop
  with seqn_ind3 := Induction for seqn Sort Prop
  with alts_ind3 := Induction for alts Sort Prop.
Combined Scheme step_seqn_alts_ind from step_ind3, seqn_ind3, alts_ind3.

Fixpoint step_sem (g : genv) (s : step) : Prop :=
  match s with
  | Have p | When p | Core p | Init p | Typ p => fsat g [] p
  | Branch c a b => (fsat g [] c -> seqn_sem g a) /\ (~ fsat g [] c -> seqn_sem g b)
  | Either al => alts_sem g al
  end
with seqn_sem (g : genv) (q : seqn) : Prop :=
  match q with
  | SNil => True
  | SCons s rest => step_sem g s /\ seqn_sem g rest
  end
with alts_sem (g : genv) (al : alts) : Prop :=
  match al with
  | ANil => False
  | ACons q rest => seqn_sem g q \/ alts_sem g rest
  end.

Record sequent : Type := mkseq { hyps : seqn; goal : lform }.

Definition valid (s : sequent) : Prop := forall g, seqn_sem g (hyps s) -> fsat g [] (goal s).

Fixpoint sapp (a b : seqn) : seqn :=
  match a with SNil => b | SCons s r => SCons s (sapp r b) end.

Lemma sapp_sem : forall g a b, seqn_sem g (sapp a b) <-> seqn_sem g a /\ seqn_sem g b.
Proof. intros g a b; induction a as [|s r IH]; simpl; [tauto|]. rewrite IH; tauto. Qed.

(* ========================================================================= *)
(* Environment extensionality and closed terms                                *)
(* ========================================================================= *)

Lemma leval_ext : forall t g1 g2 b, (forall n, g1 n = g2 n) -> leval g1 b t = leval g2 b t.
Proof.
  induction t; intros g1 g2 b H; simpl;
    try rewrite (IHt g1 g2 b H); try rewrite (IHt1 g1 g2 b H); try rewrite (IHt2 g1 g2 b H);
    try rewrite (IHt3 g1 g2 b H); auto.
Qed.

Lemma fsat_ext : forall p g1 g2 b, (forall n, g1 n = g2 n) -> (fsat g1 b p <-> fsat g2 b p).
Proof.
  induction p; intros g1 g2 b H; simpl; try tauto;
    rewrite ?(leval_ext x g1 g2 b H), ?(leval_ext y g1 g2 b H); try tauto;
    try (rewrite (IHp g1 g2 b H); tauto);
    try (rewrite (IHp1 g1 g2 b H), (IHp2 g1 g2 b H); tauto).
  - rewrite (leval_ext p g1 g2 b H), (leval_ext lp g1 g2 b H), (leval_ext q g1 g2 b H),
      (leval_ext lq g1 g2 b H); tauto.
  - split; intros Hp v; apply (IHp g1 g2 (v :: b) H); apply Hp.
  - split; intros [v Hp]; exists v; apply (IHp g1 g2 (v :: b) H); exact Hp.
Qed.

Lemma sem_ext : forall g1 g2, (forall n, g1 n = g2 n) ->
  (forall s, step_sem g1 s <-> step_sem g2 s) /\
  (forall q, seqn_sem g1 q <-> seqn_sem g2 q) /\
  (forall al, alts_sem g1 al <-> alts_sem g2 al).
Proof.
  intros g1 g2 H.
  apply step_seqn_alts_ind; intros; simpl;
    try (apply fsat_ext; exact H); try tauto.
  - rewrite (fsat_ext c g1 g2 [] H); tauto.
Qed.

Fixpoint tclosed (t : lterm) : bool :=
  match t with
  | LBnd _ => false
  | LVar _ | LCst _ => true
  | LOp _ a b => tclosed a && tclosed b
  | LNeg a | LWrap _ _ a => tclosed a
  | LIte c a b => tclosed c && tclosed a && tclosed b
  end.

Lemma leval_closed : forall t g b1 b2, tclosed t = true -> leval g b1 t = leval g b2 t.
Proof.
  induction t; intros g b1 b2 H; simpl in *; try discriminate; try reflexivity;
    repeat (match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end);
    rewrite ?(IHt g b1 b2), ?(IHt1 g b1 b2), ?(IHt2 g b1 b2), ?(IHt3 g b1 b2) by assumption; reflexivity.
Qed.

(* ========================================================================= *)
(* Substitution of a free variable by a closed term                           *)
(* ========================================================================= *)

Fixpoint tsubst (x : nat) (u : lterm) (t : lterm) : lterm :=
  match t with
  | LVar n => if Nat.eqb n x then u else t
  | LBnd _ | LCst _ => t
  | LOp o a b => LOp o (tsubst x u a) (tsubst x u b)
  | LNeg a => LNeg (tsubst x u a)
  | LWrap lo hi a => LWrap lo hi (tsubst x u a)
  | LIte c a b => LIte (tsubst x u c) (tsubst x u a) (tsubst x u b)
  end.

Fixpoint fsubst (x : nat) (u : lterm) (f : lform) : lform :=
  match f with
  | FTrue | FFalse => f
  | FCmp r a b => FCmp r (tsubst x u a) (tsubst x u b)
  | FNot p => FNot (fsubst x u p)
  | FAnd p q => FAnd (fsubst x u p) (fsubst x u q)
  | FOr p q => FOr (fsubst x u p) (fsubst x u q)
  | FImp p q => FImp (fsubst x u p) (fsubst x u q)
  | FXor p q => FXor (fsubst x u p) (fsubst x u q)
  | FSep p lp q lq => FSep (tsubst x u p) (tsubst x u lp) (tsubst x u q) (tsubst x u lq)
  | FForall p => FForall (fsubst x u p)
  | FExists p => FExists (fsubst x u p)
  end.

Definition gupd (g : genv) (x : nat) (v : Z) : genv := fun n => if Nat.eqb n x then v else g n.

Lemma tsubst_sound : forall x u t g b, tclosed u = true ->
  leval g b (tsubst x u t) = leval (gupd g x (leval g [] u)) b t.
Proof.
  intros x u t g b Hu; induction t; simpl; try reflexivity.
  - unfold gupd; destruct (Nat.eqb n x); [apply leval_closed; exact Hu | reflexivity].
  - rewrite IHt1, IHt2; reflexivity.
  - rewrite IHt; reflexivity.
  - rewrite IHt; reflexivity.
  - rewrite IHt1, IHt2, IHt3; reflexivity.
Qed.

Lemma fsubst_sound : forall x u f g b, tclosed u = true ->
  (fsat g b (fsubst x u f) <-> fsat (gupd g x (leval g [] u)) b f).
Proof.
  intros x u f; induction f; intros g b Hu; simpl; rewrite ?tsubst_sound by exact Hu; try tauto;
    try (rewrite IHf by exact Hu; tauto);
    try (rewrite IHf1, IHf2 by exact Hu; tauto).
  - split; intros H v; apply IHf; auto.
  - split; intros [v H]; exists v; apply IHf; auto.
Qed.

Fixpoint step_subst (x : nat) (u : lterm) (s : step) : step :=
  match s with
  | Have p => Have (fsubst x u p)
  | When p => When (fsubst x u p)
  | Core p => Core (fsubst x u p)
  | Init p => Init (fsubst x u p)
  | Typ p => Typ (fsubst x u p)
  | Branch c a b => Branch (fsubst x u c) (seqn_subst x u a) (seqn_subst x u b)
  | Either al => Either (alts_subst x u al)
  end
with seqn_subst (x : nat) (u : lterm) (q : seqn) : seqn :=
  match q with
  | SNil => SNil
  | SCons s r => SCons (step_subst x u s) (seqn_subst x u r)
  end
with alts_subst (x : nat) (u : lterm) (al : alts) : alts :=
  match al with
  | ANil => ANil
  | ACons q r => ACons (seqn_subst x u q) (alts_subst x u r)
  end.

Lemma subst_sem : forall x u g, tclosed u = true ->
  (forall s, step_sem g (step_subst x u s) <-> step_sem (gupd g x (leval g [] u)) s) /\
  (forall q, seqn_sem g (seqn_subst x u q) <-> seqn_sem (gupd g x (leval g [] u)) q) /\
  (forall al, alts_sem g (alts_subst x u al) <-> alts_sem (gupd g x (leval g [] u)) al).
Proof.
  intros x u g Hu. apply step_seqn_alts_ind; intros; simpl;
    try (apply fsubst_sound; exact Hu); try tauto.
  - rewrite fsubst_sound by exact Hu; tauto.
Qed.

(* ========================================================================= *)
(* Letify (Letify.ml / Conditions.letify)                                    *)
(* ========================================================================= *)

Fixpoint tocc (x : nat) (t : lterm) : bool :=
  match t with
  | LVar n => Nat.eqb n x
  | LBnd _ | LCst _ => false
  | LOp _ a b => tocc x a || tocc x b
  | LNeg a | LWrap _ _ a => tocc x a
  | LIte c a b => tocc x c || tocc x a || tocc x b
  end.

(** A usable definition [x = t]: [t] closed and [x] not occurring in [t]. *)
Definition as_def (p : lform) : option (nat * lterm) :=
  match p with
  | FCmp REq (LVar x) t => if tclosed t && negb (tocc x t) then Some (x, t) else None
  | _ => None
  end.

(** Extract the first top-level definition, removing its step. *)
Fixpoint find_def (q : seqn) : option (nat * lterm * seqn) :=
  match q with
  | SNil => None
  | SCons (Have p) r =>
      match as_def p with
      | Some (x, t) => Some (x, t, r)
      | None => match find_def r with Some (x, t, r') => Some (x, t, SCons (Have p) r') | None => None end
      end
  | SCons s r => match find_def r with Some (x, t, r') => Some (x, t, SCons s r') | None => None end
  end.

Lemma tocc_irrel : forall x t g b v, tocc x t = false -> leval (gupd g x v) b t = leval g b t.
Proof.
  intros x t g b v; induction t; simpl; intros H; try reflexivity;
    repeat (match goal with H : _ || _ = false |- _ => apply orb_false_elim in H as [? ?] end);
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3 by assumption; try reflexivity.
  unfold gupd; rewrite H; reflexivity.
Qed.

Lemma as_def_sound : forall p x t g, as_def p = Some (x, t) -> fsat g [] p ->
  tclosed t = true /\ forall n, gupd g x (leval g [] t) n = g n.
Proof.
  intros p x t g H Hp.
  destruct p as [| | r a0 b0 | p0 | p0 q0 | p0 q0 | p0 q0 | p0 q0 | p0 lp q0 lq | p0 | p0];
    try discriminate. destruct r; try discriminate.
  destruct a0 as [n|k|z|o x1 y1|x1|lo hi x1|c x1 y1]; try discriminate. simpl in H.
  destruct (tclosed b0 && negb (tocc n b0)) eqn:E; inversion H; subst.
  apply andb_prop in E as [Ec _]. split; [exact Ec|].
  intros m; unfold gupd. simpl in Hp. destruct (Nat.eqb_spec m x); subst; [|reflexivity].
  symmetry; exact Hp.
Qed.

Lemma find_def_sound : forall q x t r g, find_def q = Some (x, t, r) -> seqn_sem g q ->
  seqn_sem g r /\ tclosed t = true /\ forall n, gupd g x (leval g [] t) n = g n.
Proof.
  induction q as [|s rest IH]; intros x t r g H Hq; simpl in H; [discriminate|].
  destruct Hq as [Hs Hr].
  assert (IH' : forall x' t' r', find_def rest = Some (x', t', r') ->
            seqn_sem g r' /\ tclosed t' = true /\ forall n, gupd g x' (leval g [] t') n = g n)
    by (intros x' t' r' E; exact (IH x' t' r' g E Hr)).
  clear IH.
  destruct s;
    try (destruct (find_def rest) as [[[x' t'] r']|] eqn:E; inversion H; subst;
         destruct (IH' x t r' ltac:(first [exact E | reflexivity])) as (H1 & H2 & H3); simpl; auto; fail).
  destruct (as_def p) as [[x' t']|] eqn:Ed.
  - inversion H; subst. destruct (as_def_sound p x t g Ed Hs); auto.
  - destruct (find_def rest) as [[[x' t'] r']|] eqn:E; inversion H; subst.
    destruct (IH' x t r' ltac:(first [exact E | reflexivity])) as (H1 & H2 & H3); simpl; auto.
Qed.

(** Letify one definition: substitute it everywhere and drop it. *)
Definition letify (s : sequent) : option sequent :=
  match find_def (hyps s) with
  | Some (x, t, r) => Some (mkseq (seqn_subst x t r) (fsubst x t (goal s)))
  | None => None
  end.

Theorem letify_sound : forall s s', letify s = Some s' -> valid s' -> valid s.
Proof.
  intros [h gl] s' H Hv g Hh; unfold letify in H; simpl in *.
  destruct (find_def h) as [[[x t] r]|] eqn:E; inversion H; subst; clear H.
  destruct (find_def_sound h x t r g E Hh) as (Hr & Hc & Hg).
  destruct (sem_ext _ _ Hg) as (_ & Hq & _).
  specialize (Hv g); simpl in Hv.
  assert (Hr' : seqn_sem g (seqn_subst x t r)).
  { destruct (subst_sem x t g Hc) as (_ & Hs & _). apply Hs, Hq, Hr. }
  specialize (Hv Hr'). apply fsubst_sound in Hv; [|exact Hc].
  apply (fsat_ext gl _ _ [] Hg); exact Hv.
Qed.

(* ========================================================================= *)
(* Constant simplification and contradiction (Conditions.simplify)           *)
(* ========================================================================= *)

(** [None] means the sequent is proved (a hypothesis is [False]). *)
Fixpoint simp_seqn (q : seqn) : option seqn :=
  match q with
  | SNil => Some SNil
  | SCons (Have FFalse) _ | SCons (When FFalse) _ | SCons (Core FFalse) _ => None
  | SCons (Have FTrue) r | SCons (When FTrue) r => simp_seqn r
  | SCons (Branch FTrue a _) r => option_map (sapp a) (simp_seqn r)
  | SCons (Branch FFalse _ b) r => option_map (sapp b) (simp_seqn r)
  | SCons s r => option_map (SCons s) (simp_seqn r)
  end.

Lemma simp_seqn_sound : forall q g, seqn_sem g q ->
  match simp_seqn q with None => False | Some q' => seqn_sem g q' end.
Proof.
  induction q as [|s r IH]; intros g H; [exact I|].
  destruct H as [Hs Hr]. specialize (IH g Hr).
  destruct s as [p|p|p|p|p|c th el|al]; simpl in Hs;
    [destruct p | destruct p | destruct p | | | destruct c | ]; simpl;
    try contradiction; try exact IH;
    destruct (simp_seqn r); simpl in *; try contradiction;
    try (split; assumption);
    apply sapp_sem; (split; [first [apply (proj1 Hs I) | apply (proj2 Hs (fun x => x))] | exact IH]).
Qed.

Definition simp (s : sequent) : option sequent :=
  match goal s with
  | FTrue => None
  | _ => option_map (fun q => mkseq q (goal s)) (simp_seqn (hyps s))
  end.

Theorem simp_sound : forall s,
  match simp s with None => valid s | Some s' => valid s' -> valid s end.
Proof.
  intros [h gl]; unfold simp; simpl.
  assert (Hgen : match option_map (fun q => mkseq q gl) (simp_seqn h) with
                 | None => valid (mkseq h gl)
                 | Some s' => valid s' -> valid (mkseq h gl) end).
  { destruct (simp_seqn h) eqn:E; simpl.
    - intros Hv g Hh. pose proof (simp_seqn_sound h g Hh) as Hs; rewrite E in Hs. apply Hv; exact Hs.
    - intros g Hh. pose proof (simp_seqn_sound h g Hh) as Hs; rewrite E in Hs; contradiction. }
  destruct gl; try exact Hgen. intros g _; exact I.
Qed.

(* ========================================================================= *)
(* Cleaning: dropping hypotheses                                              *)
(* ========================================================================= *)

Fixpoint clean (drop : lform -> bool) (q : seqn) : seqn :=
  match q with
  | SNil => SNil
  | SCons (Have p) r => if drop p then clean drop r else SCons (Have p) (clean drop r)
  | SCons (Typ p) r => if drop p then clean drop r else SCons (Typ p) (clean drop r)
  | SCons s r => SCons s (clean drop r)
  end.

Lemma clean_weaker : forall drop q g, seqn_sem g q -> seqn_sem g (clean drop q).
Proof.
  intros drop q g; induction q as [|s r IH]; intros H; [exact I|].
  destruct H as [Hs Hr]. specialize (IH Hr).
  destruct s; simpl;
    try exact (conj Hs IH);
    destruct (drop p); first [exact IH | exact (conj Hs IH)].
Qed.

Theorem clean_sound : forall drop s, valid (mkseq (clean drop (hyps s)) (goal s)) -> valid s.
Proof. intros drop [h gl] Hv g Hh; apply Hv; simpl; apply clean_weaker, Hh. Qed.

(* ========================================================================= *)
(* Filtering with polarity (Filtering.ml)                                     *)
(* ========================================================================= *)

(** [fweak acc pos p]: atoms rejected by [acc] become [True] in positive
    and [False] in negative position (a weakening of [p] when [pos]). *)
Fixpoint fweak (acc : lform -> bool) (pos : bool) (p : lform) : lform :=
  match p with
  | FCmp _ _ _ | FSep _ _ _ _ => if acc p then p else if pos then FTrue else FFalse
  | FNot q => FNot (fweak acc (negb pos) q)
  | FAnd a b => FAnd (fweak acc pos a) (fweak acc pos b)
  | FOr a b => FOr (fweak acc pos a) (fweak acc pos b)
  | FImp a b => FImp (fweak acc (negb pos) a) (fweak acc pos b)
  | FForall q => FForall (fweak acc pos q)
  | FExists q => FExists (fweak acc pos q)
  | _ => p
  end.

Lemma fweak_sound : forall acc p g b,
  (fsat g b p -> fsat g b (fweak acc true p)) /\ (fsat g b (fweak acc false p) -> fsat g b p).
Proof.
  intros acc p; induction p; intros g b; simpl; try tauto;
    try (destruct (acc _); simpl; tauto).
  - destruct (IHp g b); tauto.
  - destruct (IHp1 g b), (IHp2 g b); tauto.
  - destruct (IHp1 g b), (IHp2 g b); tauto.
  - destruct (IHp1 g b), (IHp2 g b); tauto.
  - split; intros H v; specialize (H v); destruct (IHp g (v :: b)); tauto.
  - split; intros [v H]; exists v; destruct (IHp g (v :: b)); tauto.
Qed.

Fixpoint filter_step (keep_cond : bool) (acc : lform -> bool) (s : step) : step :=
  match s with
  | Have p => Have (fweak acc true p)
  | When p => When (fweak acc true p)
  | Core p => Core (fweak acc true p)
  | Init p => Init (fweak acc true p)
  | Typ p => Typ (fweak acc true p)
  | Branch c a b =>
      Branch (if keep_cond then c else fweak acc true c)
             (filter_seqn keep_cond acc a) (filter_seqn keep_cond acc b)
  | Either al => Either (filter_alts keep_cond acc al)
  end
with filter_seqn (keep_cond : bool) (acc : lform -> bool) (q : seqn) : seqn :=
  match q with
  | SNil => SNil
  | SCons s r => SCons (filter_step keep_cond acc s) (filter_seqn keep_cond acc r)
  end
with filter_alts (keep_cond : bool) (acc : lform -> bool) (al : alts) : alts :=
  match al with
  | ANil => ANil
  | ACons q r => ACons (filter_seqn keep_cond acc q) (filter_alts keep_cond acc r)
  end.

(** Verified filter keeps [Branch] conditions; the upstream one
    (Conditions.map_condition) filters them too. *)
Definition filter_seq (acc : lform -> bool) (s : sequent) : sequent :=
  mkseq (filter_seqn true acc (hyps s)) (goal s).
Definition filter_seq_upstream (acc : lform -> bool) (s : sequent) : sequent :=
  mkseq (filter_seqn false acc (hyps s)) (goal s).

Lemma filter_weaker : forall acc g,
  (forall s, step_sem g s -> step_sem g (filter_step true acc s)) /\
  (forall q, seqn_sem g q -> seqn_sem g (filter_seqn true acc q)) /\
  (forall al, alts_sem g al -> alts_sem g (filter_alts true acc al)).
Proof.
  intros acc g; apply step_seqn_alts_ind; intros; simpl in *;
    try (apply (fweak_sound acc p g []); assumption); try tauto.
Qed.

Theorem filter_sound : forall acc s, valid (filter_seq acc s) -> valid s.
Proof.
  intros acc [h gl] Hv g Hh; apply Hv; simpl. destruct (filter_weaker acc g) as (_ & H & _); apply H, Hh.
Qed.

(* ========================================================================= *)
(* Splitter (Splitter.ml, Conditions.Branch / Either case splits)            *)
(* ========================================================================= *)

Definition all_valid (l : list sequent) : Prop := forall s, In s l -> valid s.

(** Goal conjunctions, top-level hypothesis disjunctions, and the first
    top-level [Branch]. *)
Definition split_goal (s : sequent) : option (list sequent) :=
  match goal s with
  | FAnd p q => Some [mkseq (hyps s) p; mkseq (hyps s) q]
  | _ => None
  end.

Definition split_branch (s : sequent) : option (list sequent) :=
  match hyps s with
  | SCons (Branch c a b) r =>
      if negb (qf c) then None else
      Some [mkseq (SCons (Have c) (sapp a r)) (goal s); mkseq (SCons (Have (FNot c)) (sapp b r)) (goal s)]
  | SCons (Have (FOr p q)) r => Some [mkseq (SCons (Have p) r) (goal s); mkseq (SCons (Have q) r) (goal s)]
  | _ => None
  end.

Theorem split_goal_sound : forall s l, split_goal s = Some l -> all_valid l -> valid s.
Proof.
  intros [h gl] l H Hv g Hh; unfold split_goal in H; simpl in *.
  destruct gl; try discriminate. inversion H; subst.
  split; [apply (Hv (mkseq h gl1)) | apply (Hv (mkseq h gl2))]; simpl; auto.
Qed.

Theorem split_branch_sound : forall s l, split_branch s = Some l -> all_valid l -> valid s.
Proof.
  intros [h gl] l H Hv g Hh; unfold split_branch in H; simpl in *.
  destruct h as [|st r]; try discriminate. destruct st; try discriminate.
  - destruct p; try discriminate. inversion H; subst. destruct Hh as [[Hp|Hp] Hr].
    + apply (Hv (mkseq (SCons (Have p1) r) gl)); simpl; auto.
    + apply (Hv (mkseq (SCons (Have p2) r) gl)); simpl; auto.
  - destruct (qf c) eqn:Eq; simpl in H; [|discriminate].
    inversion H; subst. destruct Hh as [[Ha Hb] Hr].
    destruct (fsat_dec c g [] Eq) as [Hc|Hc].
    + apply (Hv (mkseq (SCons (Have c) (sapp th r)) gl)); [left; reflexivity|].
      simpl; split; [exact Hc | apply sapp_sem; auto].
    + apply (Hv (mkseq (SCons (Have (FNot c)) (sapp el r)) gl)); [right; left; reflexivity|].
      simpl; split; [exact Hc | apply sapp_sem; auto].
Qed.
