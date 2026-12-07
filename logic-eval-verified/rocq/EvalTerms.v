(** * EvalTerms: abstract evaluation of terms and predicates.

    [aeval] and [apred] transcribe [eval_term] and [eval_predicate] of
    [legacy/eval_terms.ml] (Frama-C 34.0~beta) on the fragment of
    [LogicTypes]: a term evaluates to an abstract value or to nothing (an
    alarm or an unsupported construct, which upstream turns into the status
    [Unknown]), a predicate to a three-valued status.

    Both take a mode [up].  With [up = false] they are the verified
    evaluator.  With [up = true] the bitwise complement follows the
    upstream code (eval_terms.ml:1115-1123): it is computed at the C type
    [etype] of its operand, which the [(integer)] coercion and the
    arithmetic operators inherit from their first operand, so the
    complement of a mathematical integer whose first leaf is unsigned is
    wrapped.  No theorem is stated on [up = true] but in
    [NegativeWitnesses]. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice IvalArith IvalBackward IvalBitwise.
From OffsetmapVerified Require Import BitVal TrOffset.
From ModelVerified Require Import ModelTypes.
From LogicEvalVerified Require Import LogicTypes MemPredicates.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Abstract environments                                                     *)
(** ========================================================================= *)

Record aenv : Type := mk_aenv {
  ae_env : model_env;
  ae_here : astate;
  ae_pre : astate;
  ae_vars : list itv
}.

Definition ae_at (l : label) (A : aenv) : aenv :=
  match l with
  | LHere => A
  | LPre => mk_aenv (ae_env A) (ae_pre A) (ae_pre A) (ae_vars A)
  end.

Definition ae_push (i : itv) (A : aenv) : aenv :=
  mk_aenv (ae_env A) (ae_here A) (ae_pre A) (i :: ae_vars A).

Definition gamma_env (A : aenv) (E : cenv) : Prop :=
  ae_env A = ce_env E /\
  gamma_state (ae_here A) (ce_here E) /\
  gamma_state (ae_pre A) (ce_pre E) /\
  Forall2 IvalSpec.gamma (ae_vars A) (ce_vars E).

Definition wf_aenv (A : aenv) : Prop :=
  wf_state (ae_here A) /\ wf_state (ae_pre A) /\ Forall IvalSpec.wf (ae_vars A).

Lemma gamma_env_at : forall l A E, gamma_env A E -> gamma_env (ae_at l A) (ce_at l E).
Proof.
  intros [] A E H; [exact H|]. destruct H as [H1 [H2 [H3 H4]]].
  repeat split; assumption.
Qed.

Lemma wf_aenv_at : forall l A, wf_aenv A -> wf_aenv (ae_at l A).
Proof.
  intros [] A H; [exact H|]. destruct H as [H1 [H2 H3]]. repeat split; assumption.
Qed.

Lemma gamma_env_push : forall i z A E,
  igamma i z -> gamma_env A E -> gamma_env (ae_push i A) (ce_push z E).
Proof.
  intros i z A E Hi [H1 [H2 [H3 H4]]]. repeat split; try assumption.
  simpl. constructor; assumption.
Qed.

Lemma wf_aenv_push : forall i A, iwf i -> wf_aenv A -> wf_aenv (ae_push i A).
Proof.
  intros i A Hi [H1 [H2 H3]]. repeat split; try assumption.
  simpl. constructor; assumption.
Qed.

Lemma vars_nth : forall (la : list itv) (lc : list Z) n i,
  Forall2 IvalSpec.gamma la lc -> nth_error la n = Some i ->
  exists z, nth_error lc n = Some z /\ igamma i z.
Proof.
  intros la lc n i H. revert n. induction H as [|a c la lc Hac H IH]; intros n Hn.
  - destruct n; discriminate.
  - destruct n as [|n]; simpl in *.
    + inversion Hn; subst. exists c. split; [reflexivity | exact Hac].
    + apply IH. exact Hn.
Qed.

Lemma vars_nth_wf : forall (la : list itv) n i,
  Forall IvalSpec.wf la -> nth_error la n = Some i -> iwf i.
Proof.
  intros la n i H Hn. rewrite Forall_forall in H. apply H.
  eapply nth_error_In. exact Hn.
Qed.

(** ========================================================================= *)
(** Operators                                                                 *)
(** ========================================================================= *)

Definition lnot_itv (i : itv) : itv :=
  match IvalBackward.forward_comp IvalSpec.Eq i (isingle 0) with
  | IvalSpec.True => isingle 1
  | IvalSpec.False => isingle 0
  | IvalSpec.Unknown => IvalSpec.inject_range (Some 0) (Some 1)
  end.

(** Bitwise complement.  The verified evaluator complements the
    mathematical integer.  The upstream mode complements at the C type of
    the operand: an unsigned type wraps the result. *)
Definition bnot_itv (up : bool) (ty : lty) (i : itv) : itv :=
  if up then
    match ty with
    | LInt bits false =>
        if 1 <=? bits then IvalBitwise.bitwise_unsigned_not bits i
        else IvalBitwise.bitwise_signed_not i
    | _ => IvalBitwise.bitwise_signed_not i
    end
  else IvalBitwise.bitwise_signed_not i.

Definition a_unop (up : bool) (op : unop) (ty : lty) (v : aval) : option aval :=
  match op, v with
  | UNeg, AInt i => Some (AInt (IvalArith.neg i))
  | UBNot, AInt i => Some (AInt (bnot_itv up ty i))
  | ULNot, AInt i => Some (AInt (lnot_itv i))
  | _, _ => None
  end.

Definition a_binop (op : binop) (i j : itv) : option itv :=
  match op with
  | BAdd => Some (IvalArith.add i j)
  | BSub => Some (IvalArith.sub i j)
  | BMul => Some (IvalArith.mul i j)
  | BDiv =>
      if IvalSpec.mem 0 j then None
      else match IvalArith.div i j with
           | IvalSpec.Value r => Some r
           | IvalSpec.Bottom => None
           end
  | BMod =>
      if IvalSpec.mem 0 j then None
      else match IvalArith.c_rem i j with
           | IvalSpec.Value r => Some r
           | IvalSpec.Bottom => None
           end
  end.

Definition to_irel (r : rel) : IvalSpec.relation :=
  match r with
  | RLt => IvalSpec.Lt
  | RLe => IvalSpec.Le
  | RGt => IvalSpec.Gt
  | RGe => IvalSpec.Ge
  | REq => IvalSpec.Eq
  | RNe => IvalSpec.Ne
  end.

Definition irel_status (r : rel) (i j : itv) : status :=
  status_of_truth (IvalBackward.forward_comp (to_irel r) i j).

Definition bases_disjoint (l1 l2 : list (base_id * itv)) : bool :=
  forallb (fun x => forallb (fun y => negb (fst x =? fst y)) l2) l1.

Definition a_rel (r : rel) (a1 a2 : aval) : status :=
  match a1, a2 with
  | AInt i, AInt j => irel_status r i j
  | APtr l1, APtr l2 =>
      if bases_disjoint l1 l2 then
        match r with
        | REq => SFalse
        | RNe => STrue
        | _ => SUnknown
        end
      else
        match l1, l2 with
        | [(b1, i1)], [(b2, i2)] => if b1 =? b2 then irel_status r i1 i2 else SUnknown
        | _, _ => SUnknown
        end
  | _, _ => SUnknown
  end.

Definition a_ptr_add (es : Z) (l : list (base_id * itv)) (k : itv) : list (base_id * itv) :=
  map (fun bi => (fst bi, IvalArith.add (snd bi) (IvalArith.mul k (isingle es)))) l.

Definition a_base_addr (l : list (base_id * itv)) : list (base_id * itv) :=
  map (fun bi => (fst bi, isingle 0)) l.

(** Join of an integer quantity computed on every base of a pointer. *)
Fixpoint a_join_map (f : base_id * itv -> option itv) (l : list (base_id * itv))
  : option itv :=
  match l with
  | [] => None
  | x :: r =>
      match f x with
      | Some i =>
          match r with
          | [] => Some i
          | _ :: _ =>
              match a_join_map f r with
              | Some j => Some (IvalLattice.join i j)
              | None => None
              end
          end
      | None => None
      end
  end.

Definition f_offset (bi : base_id * itv) : option itv := Some (snd bi).

Definition f_block_length (env : model_env) (bi : base_id * itv) : option itv :=
  option_map (fun n => isingle n) (block_length env (fst bi)).

(** ========================================================================= *)
(** The evaluator                                                             *)
(** ========================================================================= *)

Fixpoint aeval (up : bool) (A : aenv) (t : term) {struct t} : option aval :=
  match t with
  | TConst z => Some (AInt (isingle z))
  | TVar n => option_map AInt (nth_error (ae_vars A) n)
  | TAddr b o => Some (APtr [(b, isingle o)])
  | TLoad _ p =>
      match aeval up A p with
      | Some (APtr l) => a_load (ae_here A) l
      | _ => None
      end
  | TUnop op t =>
      match aeval up A t with
      | Some v => a_unop up op (etype t) v
      | None => None
      end
  | TBinop op t1 t2 =>
      match aeval up A t1, aeval up A t2 with
      | Some (AInt i), Some (AInt j) => option_map AInt (a_binop op i j)
      | _, _ => None
      end
  | TPtrAdd es p i =>
      match aeval up A p, aeval up A i with
      | Some (APtr l), Some (AInt k) => Some (APtr (a_ptr_add es l k))
      | _, _ => None
      end
  | TCast bits sg t =>
      match aeval up A t with
      | Some (AInt i) => if 1 <=? bits then Some (AInt (IvalArith.cast bits sg i)) else None
      | _ => None
      end
  | TCoerce t => aeval up A t
  | TBaseAddr p =>
      match aeval up A p with
      | Some (APtr l) => Some (APtr (a_base_addr l))
      | _ => None
      end
  | TOffset p =>
      match aeval up A p with
      | Some (APtr l) => option_map AInt (a_join_map f_offset l)
      | _ => None
      end
  | TBlockLength p =>
      match aeval up A p with
      | Some (APtr l) => option_map AInt (a_join_map (f_block_length (ae_env A)) l)
      | _ => None
      end
  | TIf c t1 t2 =>
      match apred up A c with
      | STrue => aeval up A t1
      | SFalse => aeval up A t2
      | SUnknown => None
      end
  | TAt l t => aeval up (ae_at l A) t
  end
with apred (up : bool) (A : aenv) (p : pred) {struct p} : status :=
  match p with
  | PTrue => STrue
  | PFalse => SFalse
  | PRel r t1 t2 =>
      match aeval up A t1, aeval up A t2 with
      | Some a1, Some a2 => a_rel r a1 a2
      | _, _ => SUnknown
      end
  | PNot p => snot (apred up A p)
  | PAnd p1 p2 => sand (apred up A p1) (apred up A p2)
  | POr p1 p2 => sor (apred up A p1) (apred up A p2)
  | PImplies p1 p2 => sor (snot (apred up A p1)) (apred up A p2)
  | PIf c p1 p2 =>
      match apred up A c with
      | STrue => apred up A p1
      | SFalse => apred up A p2
      | SUnknown => SUnknown
      end
  | PForall lo hi q =>
      if hi <? lo then STrue
      else apred up (ae_push (IvalSpec.inject_range (Some lo) (Some hi)) A) q
  | PExists lo hi q =>
      if hi <? lo then SFalse
      else apred up (ae_push (IvalSpec.inject_range (Some lo) (Some hi)) A) q
  | PValid w es p lo hi =>
      match aeval up A p, aeval up A lo, aeval up A hi with
      | Some (APtr l), Some (AInt il), Some (AInt ih) => a_valid (ae_env A) w es l il ih
      | _, _, _ => SUnknown
      end
  | PSeparated es1 p1 lo1 hi1 es2 p2 lo2 hi2 =>
      match aeval up A p1, aeval up A lo1, aeval up A hi1,
            aeval up A p2, aeval up A lo2, aeval up A hi2 with
      | Some (APtr l1), Some (AInt il1), Some (AInt ih1),
        Some (APtr l2), Some (AInt il2), Some (AInt ih2) =>
          a_separated es1 l1 il1 ih1 es2 l2 il2 ih2
      | _, _, _, _, _, _ => SUnknown
      end
  | PInitialized p =>
      match aeval up A p with
      | Some (APtr l) => a_initialized (ae_here A) l
      | _ => SUnknown
      end
  | PAt l p => apred up (ae_at l A) p
  end.

(** ========================================================================= *)
(** Soundness of the operators                                                *)
(** ========================================================================= *)

Lemma single_gamma : forall z, igamma (isingle z) z.
Proof. intro z. apply IvalSpec.inject_singleton_sound. reflexivity. Qed.

Lemma single_eq : forall z x, igamma (isingle z) x -> x = z.
Proof. intros z x H. apply IvalSpec.inject_singleton_sound. exact H. Qed.

Lemma range01_wf : iwf (IvalSpec.inject_range (Some 0) (Some 1)).
Proof. apply IvalSpec.inject_range_wf. lia. Qed.

Lemma lnot_itv_wf : forall i, iwf (lnot_itv i).
Proof.
  intro i. unfold lnot_itv.
  destruct (IvalBackward.forward_comp IvalSpec.Eq i (isingle 0));
    try apply IvalSpec.inject_singleton_wf; apply range01_wf.
Qed.

Lemma lnot_itv_sound : forall i z,
  iwf i -> igamma i z -> igamma (lnot_itv i) (if z =? 0 then 1 else 0).
Proof.
  intros i z Wi Hz. unfold lnot_itv.
  destruct (IvalBackward.forward_comp_sound IvalSpec.Eq i (isingle 0) Wi
              (IvalSpec.inject_singleton_wf 0) z 0 Hz (single_gamma 0)) as [Ht Hf].
  destruct (IvalBackward.forward_comp IvalSpec.Eq i (isingle 0)).
  - specialize (Ht eq_refl). simpl in Ht. subst. apply single_gamma.
  - specialize (Hf eq_refl). simpl in Hf.
    destruct (z =? 0) eqn:E; [apply Z.eqb_eq in E; contradiction | apply single_gamma].
  - apply IvalSpec.inject_range_sound. unfold IvalSpec.bound_le, IvalSpec.bound_ge.
    destruct (z =? 0); lia.
Qed.

Theorem a_unop_sound : forall op ty i av z,
  iwf i -> igamma i z -> a_unop false op ty (AInt i) = Some av ->
  wf_aval av /\ exists v, c_unop op (VInt z) = Some v /\ gamma_aval av v.
Proof.
  intros op ty i av z Wi Hz H. destruct op; simpl in H; inversion H; subst; simpl.
  - split; [apply IvalArith.neg_wf; exact Wi|].
    eexists. split; [reflexivity|]. simpl. apply IvalArith.neg_sound; assumption.
  - split; [apply IvalBitwise.bitwise_signed_not_wf; exact Wi|].
    eexists. split; [reflexivity|]. simpl.
    apply IvalBitwise.bitwise_signed_not_sound; assumption.
  - split; [apply lnot_itv_wf|].
    eexists. split; [reflexivity|]. simpl. apply lnot_itv_sound; assumption.
Qed.

Lemma not_mem_nonzero : forall j y, IvalSpec.mem 0 j = false -> igamma j y -> y <> 0.
Proof.
  intros j y Hm Hy Heq. subst. apply IvalSpec.mem_iff in Hy. congruence.
Qed.

Theorem a_binop_sound : forall op i j r x y,
  iwf i -> iwf j -> igamma i x -> igamma j y -> a_binop op i j = Some r ->
  iwf r /\ exists z, c_binop op x y = Some z /\ igamma r z.
Proof.
  intros op i j r x y Wi Wj Hx Hy H. destruct op; simpl in H.
  - inversion H; subst. split; [apply IvalArith.add_wf; assumption|].
    eexists. split; [reflexivity|]. apply IvalArith.add_sound; assumption.
  - inversion H; subst. split; [apply IvalArith.sub_wf; assumption|].
    eexists. split; [reflexivity|]. apply IvalArith.sub_sound; assumption.
  - inversion H; subst. split; [apply IvalArith.mul_wf; assumption|].
    eexists. split; [reflexivity|]. apply IvalArith.mul_sound; assumption.
  - destruct (IvalSpec.mem 0 j) eqn:Em; [discriminate|].
    pose proof (not_mem_nonzero _ _ Em Hy) as Hnz.
    destruct (IvalArith.div_sound i j Wi Wj x y Hx Hy Hnz) as [q [Eq Hq]].
    rewrite Eq in H. inversion H; subst.
    split; [eapply IvalArith.div_wf; exact Eq|].
    simpl. destruct (y =? 0) eqn:E0; [apply Z.eqb_eq in E0; contradiction|].
    eexists. split; [reflexivity | exact Hq].
  - destruct (IvalSpec.mem 0 j) eqn:Em; [discriminate|].
    pose proof (not_mem_nonzero _ _ Em Hy) as Hnz.
    destruct (IvalArith.c_rem_sound i j Wi Wj x y Hx Hy Hnz) as [q [Eq Hq]].
    rewrite Eq in H. inversion H; subst.
    split; [eapply IvalArith.c_rem_wf; exact Eq|].
    simpl. destruct (y =? 0) eqn:E0; [apply Z.eqb_eq in E0; contradiction|].
    eexists. split; [reflexivity | exact Hq].
Qed.

Lemma to_irel_holds : forall r x y, IvalSpec.eval_rel (to_irel r) x y <-> rel_holds r x y.
Proof. intros [] x y; simpl; reflexivity. Qed.

Theorem irel_status_sound : forall r i j x y,
  iwf i -> iwf j -> igamma i x -> igamma j y ->
  status_sound (irel_status r i j) (Some (rel_b r x y)).
Proof.
  intros r i j x y Wi Wj Hx Hy. unfold irel_status.
  destruct (IvalBackward.forward_comp_sound (to_irel r) i j Wi Wj x y Hx Hy) as [Ht Hf].
  destruct (IvalBackward.forward_comp (to_irel r) i j); simpl.
  - f_equal. apply rel_b_iff. apply to_irel_holds. apply Ht. reflexivity.
  - f_equal. destruct (rel_b r x y) eqn:E; [|reflexivity].
    exfalso. apply (Hf eq_refl). apply to_irel_holds. apply rel_b_iff. exact E.
  - exact I.
Qed.

Lemma bases_disjoint_sound : forall l1 l2 b1 i1 b2 i2,
  bases_disjoint l1 l2 = true -> In (b1, i1) l1 -> In (b2, i2) l2 -> (b1 =? b2) = false.
Proof.
  intros l1 l2 b1 i1 b2 i2 H In1 In2. unfold bases_disjoint in H.
  rewrite forallb_forall in H. pose proof (H _ In1) as H1.
  rewrite forallb_forall in H1. pose proof (H1 _ In2) as H2. simpl in H2.
  apply negb_true_iff in H2. exact H2.
Qed.

Theorem a_rel_sound : forall r a1 a2 v1 v2,
  wf_aval a1 -> wf_aval a2 -> gamma_aval a1 v1 -> gamma_aval a2 v2 ->
  status_sound (a_rel r a1 a2) (c_rel r v1 v2).
Proof.
  intros r [i|l1] [j|l2] [x|b1 o1] [y|b2 o2] W1 W2 G1 G2; simpl in G1, G2;
    try contradiction; try exact I.
  - simpl. apply irel_status_sound; assumption.
  - destruct G1 as [i1 [In1 Go1]]. destruct G2 as [i2 [In2 Go2]].
    unfold a_rel. destruct (bases_disjoint l1 l2) eqn:Ed.
    + pose proof (bases_disjoint_sound _ _ _ _ _ _ Ed In1 In2) as Hb.
      unfold c_rel. rewrite Hb. destruct r; simpl; trivial.
    + destruct l1 as [|[c1 k1] [|? ?]]; try exact I.
      destruct l2 as [|[c2 k2] [|? ?]]; try exact I.
      destruct In1 as [Q1|[]]. destruct In2 as [Q2|[]].
      inversion Q1; subst. inversion Q2; subst.
      destruct (b1 =? b2) eqn:Eb; [|exact I].
      unfold c_rel. rewrite Eb. apply irel_status_sound; try assumption.
      * apply (W1 b1 i1). left. reflexivity.
      * apply (W2 b2 i2). left. reflexivity.
Qed.

Lemma a_ptr_add_wf : forall es l k, wf_ptr l -> iwf k -> wf_ptr (a_ptr_add es l k).
Proof.
  intros es l k Wl Wk b i Hin. unfold a_ptr_add in Hin. apply in_map_iff in Hin.
  destruct Hin as [[b' i'] [Heq Hin]]. simpl in Heq. inversion Heq; subst.
  apply IvalArith.add_wf; [eapply Wl; exact Hin|].
  apply IvalArith.mul_wf; [exact Wk | apply IvalSpec.inject_singleton_wf].
Qed.

Lemma a_ptr_add_sound : forall es l k b o z,
  wf_ptr l -> iwf k -> (exists i, In (b, i) l /\ igamma i o) -> igamma k z ->
  exists i, In (b, i) (a_ptr_add es l k) /\ igamma i (o + z * es).
Proof.
  intros es l k b o z Wl Wk [i [Hin Ho]] Hz.
  exists (IvalArith.add i (IvalArith.mul k (isingle es))). split.
  - unfold a_ptr_add. apply in_map_iff. exists (b, i). split; [reflexivity | exact Hin].
  - apply IvalArith.add_sound; try assumption.
    + eapply Wl; exact Hin.
    + apply IvalArith.mul_wf; [exact Wk | apply IvalSpec.inject_singleton_wf].
    + apply IvalArith.mul_sound; try assumption;
        [apply IvalSpec.inject_singleton_wf | apply single_gamma].
Qed.

Lemma a_join_map_spec : forall f l j,
  (forall x i, In x l -> f x = Some i -> iwf i) ->
  a_join_map f l = Some j ->
  iwf j /\ forall x, In x l -> exists i, f x = Some i /\ forall z, igamma i z -> igamma j z.
Proof.
  intros f l. induction l as [|x r IH]; intros j Wf H; simpl in H; [discriminate|].
  destruct (f x) as [i|] eqn:Ef; [|discriminate].
  assert (Wi : iwf i) by (apply (Wf x i); [left; reflexivity | exact Ef]).
  destruct r as [|y r'].
  - inversion H; subst. split; [exact Wi|].
    intros x' [->|[]]. exists j. split; [exact Ef | auto].
  - destruct (a_join_map f (y :: r')) as [j'|] eqn:Ej; [|discriminate].
    inversion H; subst.
    destruct (IH j' (fun x0 i0 Hin => Wf x0 i0 (or_intror Hin)) eq_refl) as [Wj Hall].
    split; [apply IvalLattice.join_wf; assumption|].
    intros x' [->|Hin].
    + exists i. split; [exact Ef|]. intros z Hz.
      apply IvalLattice.join_sound; auto.
    + destruct (Hall x' Hin) as [i' [Ei' Hi']]. exists i'. split; [exact Ei'|].
      intros z Hz. apply IvalLattice.join_sound; auto.
Qed.

(** ========================================================================= *)
(** Soundness of the evaluator                                                *)
(** ========================================================================= *)

Definition term_sound (t : term) : Prop :=
  forall A E av,
    wf_aenv A -> gamma_env A E -> aeval false A t = Some av ->
    wf_aval av /\ exists v, ceval E t = Some v /\ gamma_aval av v.

Definition pred_sound (p : pred) : Prop :=
  forall A E,
    wf_aenv A -> gamma_env A E -> status_sound (apred false A p) (peval E p).

Ltac eval_arg IH A E W G name :=
  let av := fresh "a" name in
  let Ea := fresh "Ea" name in
  let Wa := fresh "W" name in
  let v := fresh "v" name in
  let Ev := fresh "Ev" name in
  let Gv := fresh "G" name in
  match goal with
  | H : context [aeval false A ?t] |- _ =>
      destruct (aeval false A t) as [av|] eqn:Ea; [|try discriminate; try exact I];
      [destruct (IH A E av W G Ea) as [Wa [v [Ev Gv]]]|..]
  end.

Lemma evaluator_sound_mutual :
  (forall t, term_sound t) /\ (forall p, pred_sound p).
Proof.
  apply term_pred_ind; unfold term_sound, pred_sound.
  - (* TConst *)
    intros z A E av W G H. simpl in H. inversion H; subst. split.
    + simpl. apply IvalSpec.inject_singleton_wf.
    + exists (VInt z). split; [reflexivity | apply single_gamma].
  - (* TVar *)
    intros n A E av W G H. simpl in H.
    destruct (nth_error (ae_vars A) n) as [i|] eqn:En; [|discriminate].
    inversion H; subst. destruct W as [_ [_ Wv]]. destruct G as [_ [_ [_ Gv]]].
    destruct (vars_nth _ _ _ _ Gv En) as [z [Ez Hz]]. split.
    + simpl. eapply vars_nth_wf; eassumption.
    + exists (VInt z). simpl. rewrite Ez. split; [reflexivity | exact Hz].
  - (* TAddr *)
    intros b o A E av W G H. simpl in H. inversion H; subst. split.
    + simpl. intros b' i [Heq|[]]. inversion Heq; subst. apply IvalSpec.inject_singleton_wf.
    + exists (VPtr b o). split; [reflexivity|]. simpl.
      exists (isingle o). split; [left; reflexivity | apply single_gamma].
  - (* TLoad *)
    intros ty p IH A E av W G H. simpl in H.
    destruct (aeval false A p) as [[i|l]|] eqn:Ep; try discriminate.
    destruct (IH A E _ W G Ep) as [Wp [v [Ev Gv]]].
    destruct v as [z|b o]; [contradiction|]. simpl in Gv.
    destruct W as [Wh W']. destruct G as [Genv [Gh G']]. split.
    + eapply a_load_wf; eassumption.
    + simpl. rewrite Ev. eapply a_load_sound; eassumption.
  - (* TUnop *)
    intros op t IH A E av W G H. simpl in H.
    destruct (aeval false A t) as [a|] eqn:Et; [|discriminate].
    destruct (IH A E _ W G Et) as [Wt [v [Ev Gv]]].
    destruct a as [i|l]; [|destruct op; discriminate].
    destruct v as [z|b o]; [|contradiction].
    simpl. rewrite Ev. eapply a_unop_sound; eassumption.
  - (* TBinop *)
    intros op t1 IH1 t2 IH2 A E av W G H. simpl in H.
    destruct (aeval false A t1) as [[i|l]|] eqn:E1; try discriminate.
    destruct (aeval false A t2) as [[j|l]|] eqn:E2; try discriminate.
    destruct (IH1 A E _ W G E1) as [W1 [v1 [Ev1 G1]]].
    destruct (IH2 A E _ W G E2) as [W2 [v2 [Ev2 G2]]].
    destruct v1 as [x|? ?]; [|contradiction]. destruct v2 as [y|? ?]; [|contradiction].
    destruct (a_binop op i j) as [r|] eqn:Eb; [|discriminate]. inversion H; subst.
    destruct (a_binop_sound _ _ _ _ _ _ W1 W2 G1 G2 Eb) as [Wr [z [Ez Gz]]].
    split; [exact Wr|]. simpl. rewrite Ev1, Ev2, Ez. exists (VInt z).
    split; [reflexivity | exact Gz].
  - (* TPtrAdd *)
    intros es p IHp i IHi A E av W G H. simpl in H.
    destruct (aeval false A p) as [[?|l]|] eqn:E1; try discriminate.
    destruct (aeval false A i) as [[k|?]|] eqn:E2; try discriminate.
    inversion H; subst.
    destruct (IHp A E _ W G E1) as [W1 [v1 [Ev1 G1]]].
    destruct (IHi A E _ W G E2) as [W2 [v2 [Ev2 G2]]].
    destruct v1 as [?|b o]; [contradiction|]. destruct v2 as [z|? ?]; [|contradiction].
    split; [simpl; apply a_ptr_add_wf; assumption|].
    simpl. rewrite Ev1, Ev2. exists (VPtr b (o + z * es)). split; [reflexivity|].
    simpl. apply a_ptr_add_sound; assumption.
  - (* TCast *)
    intros bits sg t IH A E av W G H. simpl in H.
    destruct (aeval false A t) as [[i|?]|] eqn:Et; try discriminate.
    destruct (1 <=? bits) eqn:Eb; [|discriminate]. inversion H; subst.
    apply Z.leb_le in Eb.
    destruct (IH A E _ W G Et) as [Wt [v [Ev Gv]]].
    destruct v as [z|? ?]; [|contradiction].
    split; [simpl; apply IvalArith.cast_wf; assumption|].
    simpl. rewrite Ev. eexists. split; [reflexivity|].
    simpl. apply IvalArith.cast_sound; assumption.
  - (* TCoerce *)
    intros t IH A E av W G H. simpl in H. simpl. exact (IH A E av W G H).
  - (* TBaseAddr *)
    intros p IH A E av W G H. simpl in H.
    destruct (aeval false A p) as [[?|l]|] eqn:Ep; try discriminate.
    inversion H; subst.
    destruct (IH A E _ W G Ep) as [Wp [v [Ev Gv]]].
    destruct v as [?|b o]; [contradiction|]. simpl in Gv. destruct Gv as [i [Hin Hg]].
    split.
    + simpl. intros b' i' Hin'. unfold a_base_addr in Hin'. apply in_map_iff in Hin'.
      destruct Hin' as [[? ?] [Heq _]]. inversion Heq; subst.
      apply IvalSpec.inject_singleton_wf.
    + simpl. rewrite Ev. exists (VPtr b 0). split; [reflexivity|]. simpl.
      exists (isingle 0). split; [|apply single_gamma].
      unfold a_base_addr. apply in_map_iff. exists (b, i). split; [reflexivity | exact Hin].
  - (* TOffset *)
    intros p IH A E av W G H. simpl in H.
    destruct (aeval false A p) as [[?|l]|] eqn:Ep; try discriminate.
    destruct (a_join_map f_offset l) as [j|] eqn:Ej; [|discriminate]. inversion H; subst.
    destruct (IH A E _ W G Ep) as [Wp [v [Ev Gv]]].
    destruct v as [?|b o]; [contradiction|]. simpl in Gv. destruct Gv as [i [Hin Hg]].
    assert (Wf : forall x i0, In x l -> f_offset x = Some i0 -> iwf i0).
    { intros [bx ix] i0 Hx Hf. unfold f_offset in Hf. simpl in Hf. inversion Hf; subst.
      eapply Wp. exact Hx. }
    destruct (a_join_map_spec _ _ _ Wf Ej) as [Wj Hall].
    split; [exact Wj|]. simpl. rewrite Ev. exists (VInt o). split; [reflexivity|].
    simpl. destruct (Hall _ Hin) as [i' [Ei' Hi']]. unfold f_offset in Ei'. simpl in Ei'.
    inversion Ei'; subst. apply Hi'. exact Hg.
  - (* TBlockLength *)
    intros p IH A E av W G H. simpl in H.
    destruct (aeval false A p) as [[?|l]|] eqn:Ep; try discriminate.
    destruct (a_join_map (f_block_length (ae_env A)) l) as [j|] eqn:Ej; [|discriminate].
    inversion H; subst.
    destruct (IH A E _ W G Ep) as [Wp [v [Ev Gv]]].
    destruct v as [?|b o]; [contradiction|]. simpl in Gv. destruct Gv as [i [Hin Hg]].
    assert (Wf : forall x i0, In x l -> f_block_length (ae_env A) x = Some i0 -> iwf i0).
    { intros [bx ix] i0 Hx Hf. unfold f_block_length in Hf. simpl in Hf.
      destruct (block_length (ae_env A) bx); [|discriminate]. inversion Hf; subst.
      apply IvalSpec.inject_singleton_wf. }
    destruct (a_join_map_spec _ _ _ Wf Ej) as [Wj Hall].
    split; [exact Wj|]. simpl. rewrite Ev.
    destruct (Hall _ Hin) as [i' [Ei' Hi']]. unfold f_block_length in Ei'. simpl in Ei'.
    destruct G as [Genv _]. rewrite <- Genv.
    destruct (block_length (ae_env A) b) as [n|]; [|discriminate]. inversion Ei'; subst.
    exists (VInt n). split; [reflexivity|]. simpl. apply Hi'. apply single_gamma.
  - (* TIf *)
    intros c IHc t1 IH1 t2 IH2 A E av W G H. simpl in H.
    pose proof (IHc A E W G) as Hc.
    destruct (apred false A c); simpl in Hc; try discriminate.
    + simpl. rewrite Hc. exact (IH1 A E av W G H).
    + simpl. rewrite Hc. exact (IH2 A E av W G H).
  - (* TAt *)
    intros l t IH A E av W G H. simpl in H. simpl.
    apply (IH (ae_at l A) (ce_at l E)); [apply wf_aenv_at | apply gamma_env_at |]; assumption.
  - (* PTrue *)
    intros A E W G. reflexivity.
  - (* PFalse *)
    intros A E W G. reflexivity.
  - (* PRel *)
    intros r t1 IH1 t2 IH2 A E W G. simpl.
    destruct (aeval false A t1) as [a1|] eqn:E1; [|exact I].
    destruct (aeval false A t2) as [a2|] eqn:E2; [|exact I].
    destruct (IH1 A E _ W G E1) as [W1 [v1 [Ev1 G1]]].
    destruct (IH2 A E _ W G E2) as [W2 [v2 [Ev2 G2]]].
    rewrite Ev1, Ev2. apply a_rel_sound; assumption.
  - (* PNot *)
    intros p IH A E W G. simpl. apply snot_sound. apply IH; assumption.
  - (* PAnd *)
    intros p1 IH1 p2 IH2 A E W G. simpl. apply sand_sound; [apply IH1 | apply IH2]; assumption.
  - (* POr *)
    intros p1 IH1 p2 IH2 A E W G. simpl. apply sor_sound; [apply IH1 | apply IH2]; assumption.
  - (* PImplies *)
    intros p1 IH1 p2 IH2 A E W G. simpl.
    apply sor_sound; [apply snot_sound; apply IH1 | apply IH2]; assumption.
  - (* PIf *)
    intros c IHc p1 IH1 p2 IH2 A E W G. simpl.
    pose proof (IHc A E W G) as Hc.
    destruct (apred false A c); simpl in Hc; [| |exact I].
    + rewrite Hc. apply IH1; assumption.
    + rewrite Hc. apply IH2; assumption.
  - (* PForall *)
    intros lo hi q IH A E W G. rewrite peval_forall.
    change (apred false A (PForall lo hi q)) with
      (if hi <? lo then STrue
       else apred false (ae_push (IvalSpec.inject_range (Some lo) (Some hi)) A) q).
    destruct (hi <? lo) eqn:Ehl.
    + apply Z.ltb_lt in Ehl. replace (Z.to_nat (hi - lo + 1)) with O by lia. reflexivity.
    + apply Z.ltb_ge in Ehl.
      set (R := IvalSpec.inject_range (Some lo) (Some hi)).
      assert (WR : iwf R) by (apply IvalSpec.inject_range_wf; exact Ehl).
      assert (Hk : forall k, lo <= k <= hi ->
                status_sound (apred false (ae_push R A) q) (peval (ce_push k E) q)).
      { intros k Hk. apply IH; [apply wf_aenv_push; assumption|].
        apply gamma_env_push; [|exact G].
        apply IvalSpec.inject_range_sound. unfold IvalSpec.bound_le, IvalSpec.bound_ge. lia. }
      destruct (apred false (ae_push R A) q) eqn:Es; simpl; [| |exact I].
      * apply forall_loop_all. intros k Hr. apply (Hk k). lia.
      * destruct (Z.to_nat (hi - lo + 1)) as [|n] eqn:En; [lia|].
        simpl. pose proof (Hk lo ltac:(lia)) as H0. simpl in H0. rewrite H0. reflexivity.
  - (* PExists *)
    intros lo hi q IH A E W G. rewrite peval_exists.
    change (apred false A (PExists lo hi q)) with
      (if hi <? lo then SFalse
       else apred false (ae_push (IvalSpec.inject_range (Some lo) (Some hi)) A) q).
    destruct (hi <? lo) eqn:Ehl.
    + apply Z.ltb_lt in Ehl. replace (Z.to_nat (hi - lo + 1)) with O by lia. reflexivity.
    + apply Z.ltb_ge in Ehl.
      set (R := IvalSpec.inject_range (Some lo) (Some hi)).
      assert (WR : iwf R) by (apply IvalSpec.inject_range_wf; exact Ehl).
      assert (Hk : forall k, lo <= k <= hi ->
                status_sound (apred false (ae_push R A) q) (peval (ce_push k E) q)).
      { intros k Hk. apply IH; [apply wf_aenv_push; assumption|].
        apply gamma_env_push; [|exact G].
        apply IvalSpec.inject_range_sound. unfold IvalSpec.bound_le, IvalSpec.bound_ge. lia. }
      destruct (apred false (ae_push R A) q) eqn:Es; simpl; [| |exact I].
      * destruct (Z.to_nat (hi - lo + 1)) as [|n] eqn:En; [lia|].
        simpl. pose proof (Hk lo ltac:(lia)) as H0. simpl in H0. rewrite H0. reflexivity.
      * apply exists_loop_none. intros k Hr. apply (Hk k). lia.
  - (* PValid *)
    intros w es p IHp lo IHlo hi IHhi A E W G. simpl.
    destruct (aeval false A p) as [[?|l]|] eqn:E1; try exact I.
    destruct (aeval false A lo) as [[il|?]|] eqn:E2; try exact I.
    destruct (aeval false A hi) as [[ih|?]|] eqn:E3; try exact I.
    destruct (IHp A E _ W G E1) as [W1 [v1 [Ev1 G1]]].
    destruct (IHlo A E _ W G E2) as [W2 [v2 [Ev2 G2]]].
    destruct (IHhi A E _ W G E3) as [W3 [v3 [Ev3 G3]]].
    destruct v1 as [?|b o]; [contradiction|].
    destruct v2 as [lz|? ?]; [|contradiction].
    destruct v3 as [hz|? ?]; [|contradiction].
    rewrite Ev1, Ev2, Ev3. destruct G as [Genv _]. rewrite <- Genv.
    apply a_valid_sound; assumption.
  - (* PSeparated *)
    intros es1 p1 IH1 lo1 IH2 hi1 IH3 es2 p2 IH4 lo2 IH5 hi2 IH6 A E W G. simpl.
    destruct (aeval false A p1) as [[?|l1]|] eqn:E1; try exact I.
    destruct (aeval false A lo1) as [[il1|?]|] eqn:E2; try exact I.
    destruct (aeval false A hi1) as [[ih1|?]|] eqn:E3; try exact I.
    destruct (aeval false A p2) as [[?|l2]|] eqn:E4; try exact I.
    destruct (aeval false A lo2) as [[il2|?]|] eqn:E5; try exact I.
    destruct (aeval false A hi2) as [[ih2|?]|] eqn:E6; try exact I.
    destruct (IH1 A E _ W G E1) as [W1 [v1 [Ev1 G1]]].
    destruct (IH2 A E _ W G E2) as [W2 [v2 [Ev2 G2]]].
    destruct (IH3 A E _ W G E3) as [W3 [v3 [Ev3 G3]]].
    destruct (IH4 A E _ W G E4) as [W4 [v4 [Ev4 G4]]].
    destruct (IH5 A E _ W G E5) as [W5 [v5 [Ev5 G5]]].
    destruct (IH6 A E _ W G E6) as [W6 [v6 [Ev6 G6]]].
    destruct v1 as [?|b1 o1]; [contradiction|].
    destruct v2 as [a1|? ?]; [|contradiction].
    destruct v3 as [h1|? ?]; [|contradiction].
    destruct v4 as [?|b2 o2]; [contradiction|].
    destruct v5 as [a2|? ?]; [|contradiction].
    destruct v6 as [h2|? ?]; [|contradiction].
    rewrite Ev1, Ev2, Ev3, Ev4, Ev5, Ev6.
    apply a_separated_sound; assumption.
  - (* PInitialized *)
    intros p IH A E W G. simpl.
    destruct (aeval false A p) as [[?|l]|] eqn:Ep; try exact I.
    destruct (IH A E _ W G Ep) as [Wp [v [Ev Gv]]].
    destruct v as [?|b o]; [contradiction|]. rewrite Ev.
    destruct G as [_ [Gh _]]. apply a_initialized_sound; assumption.
  - (* PAt *)
    intros l p IH A E W G. simpl.
    apply (IH (ae_at l A) (ce_at l E)); [apply wf_aenv_at | apply gamma_env_at]; assumption.
Qed.

(** A term that evaluates abstractly is defined concretely, and its value
    is in the concretization of the abstract result. *)
Theorem aeval_sound : forall t A E av,
  wf_aenv A -> gamma_env A E -> aeval false A t = Some av ->
  wf_aval av /\ exists v, ceval E t = Some v /\ gamma_aval av v.
Proof. exact (proj1 evaluator_sound_mutual). Qed.

(** A predicate with status [True] (resp. [False]) is defined and true
    (resp. false) in every concrete state of the abstract environment. *)
Theorem apred_sound : forall p A E,
  wf_aenv A -> gamma_env A E -> status_sound (apred false A p) (peval E p).
Proof. exact (proj2 evaluator_sound_mutual). Qed.

Theorem apred_true_holds : forall p A E,
  wf_aenv A -> gamma_env A E -> apred false A p = STrue -> peval E p = Some true.
Proof.
  intros p A E W G H. pose proof (apred_sound p A E W G) as S. rewrite H in S. exact S.
Qed.

Theorem apred_false_fails : forall p A E,
  wf_aenv A -> gamma_env A E -> apred false A p = SFalse -> peval E p = Some false.
Proof.
  intros p A E W G H. pose proof (apred_sound p A E W G) as S. rewrite H in S. exact S.
Qed.
