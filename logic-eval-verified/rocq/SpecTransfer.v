(** * SpecTransfer: reduction by predicates, annotations and contracts.

    [reduce] transcribes the backward propagation of
    [legacy/eval_terms.ml] ([reduce_by_predicate]): the state is narrowed
    by a predicate assumed true or false, and becomes bottom ([None])
    when the predicate has the opposite status.  [annot_transfer]
    transcribes the treatment of [assert], [check] and [admit] of
    [engine/transfer_logic.ml], and [call_transfer] the use of a function
    contract at a call site of [engine/transfer_specification.ml]:
    reduction by [requires], havoc of the [assigns] zone, reduction by the
    [ensures] of the behaviors whose [assumes] hold.

    The soundness statements all have the same shape: no concrete state
    that satisfies the predicate is dropped. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice IvalArith IvalBackward IvalBitwise.
From OffsetmapVerified Require Import BitVal TrOffset.
From ModelVerified Require Import ModelTypes.
From LogicEvalVerified Require Import LogicTypes MemPredicates EvalTerms.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Relations                                                                 *)
(** ========================================================================= *)

Definition rel_swap (r : rel) : rel :=
  match r with
  | RLt => RGt
  | RLe => RGe
  | RGt => RLt
  | RGe => RLe
  | REq => REq
  | RNe => RNe
  end.

Lemma rel_swap_b : forall r x y, rel_b (rel_swap r) y x = rel_b r x y.
Proof.
  intros [] x y; simpl; try reflexivity.
  - apply Z.eqb_sym.
  - f_equal. apply Z.eqb_sym.
Qed.

Lemma c_rel_swap : forall r v1 v2, c_rel (rel_swap r) v2 v1 = c_rel r v1 v2.
Proof.
  intros r [x|b1 o1] [y|b2 o2]; simpl; try reflexivity.
  - f_equal. apply rel_swap_b.
  - rewrite (Z.eqb_sym b2 b1). destruct (b1 =? b2).
    + f_equal. apply rel_swap_b.
    + destruct r; reflexivity.
Qed.

Lemma c_rel_neg_true : forall r v1 v2,
  c_rel r v1 v2 = Some false -> c_rel (rel_neg r) v1 v2 = Some true.
Proof.
  intros r [x|b1 o1] [y|b2 o2] H; simpl in *; try discriminate.
  - inversion H as [H0]. rewrite rel_b_neg, H0. reflexivity.
  - destruct (b1 =? b2).
    + inversion H as [H0]. rewrite rel_b_neg, H0. reflexivity.
    + destruct r; simpl; try discriminate; reflexivity.
Qed.

(** ========================================================================= *)
(** Reduction by a predicate                                                  *)
(** ========================================================================= *)

Definition set_here (A : aenv) (s : astate) : aenv :=
  mk_aenv (ae_env A) s (ae_pre A) (ae_vars A).

(** Reduction of the memory cell read by the left operand of a relation. *)
Definition reduce_side (A : aenv) (r : rel) (t1 t2 : term) : option aenv :=
  match t1 with
  | TLoad _ (TAddr b o) =>
      match afind b o (ae_here A) with
      | Some (ACVal (AInt i)) =>
          match aeval false A t2 with
          | Some (AInt j) =>
              match IvalBackward.backward_comp_left (to_irel r) i j with
              | IvalSpec.Value i' =>
                  Some (set_here A (aset b o (ACVal (AInt i')) (ae_here A)))
              | IvalSpec.Bottom => None
              end
          | _ => Some A
          end
      | _ => Some A
      end
  | _ => Some A
  end.

Fixpoint reduce_rec (A : aenv) (pos : bool) (p : pred) {struct p} : option aenv :=
  match p with
  | PRel r t1 t2 =>
      match reduce_side A (if pos then r else rel_neg r) t1 t2 with
      | Some A1 => reduce_side A1 (rel_swap (if pos then r else rel_neg r)) t2 t1
      | None => None
      end
  | PNot q => reduce_rec A (negb pos) q
  | PAnd p1 p2 =>
      if pos then
        match reduce_rec A true p1 with
        | Some A1 => reduce_rec A1 true p2
        | None => None
        end
      else
        match apred false A p1 with
        | STrue => reduce_rec A false p2
        | _ =>
            match apred false A p2 with
            | STrue => reduce_rec A false p1
            | _ => Some A
            end
        end
  | POr p1 p2 =>
      if pos then
        match apred false A p1 with
        | SFalse => reduce_rec A true p2
        | _ =>
            match apred false A p2 with
            | SFalse => reduce_rec A true p1
            | _ => Some A
            end
        end
      else
        match reduce_rec A false p1 with
        | Some A1 => reduce_rec A1 false p2
        | None => None
        end
  | PImplies p1 p2 =>
      if pos then
        match apred false A p1 with
        | STrue => reduce_rec A true p2
        | _ =>
            match apred false A p2 with
            | SFalse => reduce_rec A false p1
            | _ => Some A
            end
        end
      else
        match reduce_rec A true p1 with
        | Some A1 => reduce_rec A1 false p2
        | None => None
        end
  | PIf c p1 p2 =>
      match apred false A c with
      | STrue => reduce_rec A pos p1
      | SFalse => reduce_rec A pos p2
      | SUnknown => Some A
      end
  | _ => Some A
  end.

Definition contradicts (pos : bool) (s : status) : bool :=
  match pos, s with
  | true, SFalse => true
  | false, STrue => true
  | _, _ => false
  end.

(** Reduction of [A] by [p] assumed to evaluate to [pos]; [None] is bottom. *)
Definition reduce (A : aenv) (pos : bool) (p : pred) : option aenv :=
  if contradicts pos (apred false A p) then None else reduce_rec A pos p.

Definition kept (A : aenv) (E : cenv) (r : option aenv) : Prop :=
  exists A', r = Some A' /\ wf_aenv A' /\ gamma_env A' E /\ ae_env A' = ae_env A.

Lemma kept_same : forall A E, wf_aenv A -> gamma_env A E -> kept A E (Some A).
Proof. intros A E W G. exists A. split; [reflexivity|]. split; [exact W|]. split; [exact G | reflexivity]. Qed.

Lemma kept_trans : forall A A1 E r,
  ae_env A1 = ae_env A -> kept A1 E r -> kept A E r.
Proof.
  intros A A1 E r He [A2 [R [W [G He2]]]]. exists A2. split; [exact R|]. split; [exact W|]. split; [exact G|].
  congruence.
Qed.

Lemma reduce_side_sound : forall A E r t1 t2 v1 v2,
  wf_aenv A -> gamma_env A E ->
  ceval E t1 = Some v1 -> ceval E t2 = Some v2 -> c_rel r v1 v2 = Some true ->
  kept A E (reduce_side A r t1 t2).
Proof.
  intros A E r t1 t2 v1 v2 W G H1 H2 Hr.
  destruct t1; try (apply kept_same; assumption).
  destruct t1; try (apply kept_same; assumption).
  unfold reduce_side.
  destruct (afind b o (ae_here A)) as [[[i|l]|]|] eqn:Ef; try (apply kept_same; assumption).
  destruct (aeval false A t2) as [[j|l]|] eqn:E2; try (apply kept_same; assumption).
  pose proof W as [Wh [Wp Wv]]. pose proof G as [Ge [Gh [Gp Gv]]].
  simpl in H1.
  destruct (Gh b o _ Ef) as [x0 [Hx0 Gx0]]. rewrite H1 in Hx0. inversion Hx0; subst x0.
  destruct v1 as [x|? ?]; [|contradiction]. simpl in Gx0.
  pose proof (Wh b o _ Ef) as Wi. simpl in Wi.
  destruct (aeval_sound t2 A E _ W G E2) as [Wj [w [Hw Gw]]].
  rewrite H2 in Hw. inversion Hw; subst w.
  destruct v2 as [y|? ?]; [|contradiction]. simpl in Gw, Wj.
  simpl in Hr. inversion Hr as [Hb].
  assert (Hrel : IvalSpec.eval_rel (to_irel r) x y).
  { apply to_irel_holds. apply rel_b_iff. exact Hb. }
  destruct (IvalBackward.backward_comp_left_sound (to_irel r) i j Wi Wj x y Gx0 Gw Hrel)
    as [t [Et Gt]].
  rewrite Et. eexists. split; [reflexivity|]. split; [|split; [|reflexivity]].
  - split; [|split; assumption]. simpl. apply aset_wf; [|exact Wh].
    simpl. eapply IvalBackward.backward_comp_left_wf; [exact Wi | exact Wj | exact Et].
  - split; [exact Ge|]. split; [|split; assumption]. simpl.
    apply aset_sound; [exact Gh|]. simpl. exists (VInt x). split; [exact H1 | exact Gt].
Qed.

Ltac keep_same := apply kept_same; assumption.

Lemma reduce_rec_sound : forall p A E pos,
  wf_aenv A -> gamma_env A E -> peval E p = Some pos -> kept A E (reduce_rec A pos p).
Proof.
  induction p; intros A E pos W G H; try (simpl; keep_same).
  - (* PRel *)
    simpl in H.
    destruct (ceval E t1) as [v1|] eqn:E1; [|discriminate].
    destruct (ceval E t2) as [v2|] eqn:E2; [|discriminate].
    set (r' := if pos then r else rel_neg r).
    assert (Hr : c_rel r' v1 v2 = Some true).
    { unfold r'. destruct pos; [exact H | apply c_rel_neg_true; exact H]. }
    change (reduce_rec A pos (PRel r t1 t2)) with
      (match reduce_side A r' t1 t2 with
       | Some A1 => reduce_side A1 (rel_swap r') t2 t1
       | None => None
       end).
    destruct (reduce_side_sound A E r' t1 t2 v1 v2 W G E1 E2 Hr) as [A1 [R1 [W1 [G1 He1]]]].
    rewrite R1. apply (kept_trans A A1); [exact He1|].
    apply (reduce_side_sound A1 E (rel_swap r') t2 t1 v2 v1); try assumption.
    rewrite c_rel_swap. exact Hr.
  - (* PNot *)
    simpl in H. simpl. apply IHp; try assumption.
    all: try (destruct (peval E p) as [[]|]; destruct pos; simpl in H; try discriminate; reflexivity).
  - (* PAnd *)
    simpl in H. destruct pos; simpl.
    + destruct (peval E p1) as [[]|] eqn:E1; destruct (peval E p2) as [[]|] eqn:E2;
        simpl in H; try discriminate.
      destruct (IHp1 A E true W G E1) as [A1 [R1 [W1 [G1 He1]]]]. rewrite R1.
      apply (kept_trans A A1); [exact He1|]. apply IHp2; assumption.
    + pose proof (apred_sound p1 A E W G) as S1. pose proof (apred_sound p2 A E W G) as S2.
      destruct (apred false A p1); simpl in S1.
      * rewrite S1 in H. apply IHp2; try assumption.
        all: try (destruct (peval E p2) as [[]|]; simpl in H; try discriminate; reflexivity).
      * destruct (apred false A p2); simpl in S2; try keep_same.
        rewrite S2 in H. apply IHp1; try assumption.
        all: try (destruct (peval E p1) as [[]|]; simpl in H; try discriminate; reflexivity).
      * destruct (apred false A p2); simpl in S2; try keep_same.
        rewrite S2 in H. apply IHp1; try assumption.
        all: try (destruct (peval E p1) as [[]|]; simpl in H; try discriminate; reflexivity).
  - (* POr *)
    simpl in H. destruct pos; simpl.
    + pose proof (apred_sound p1 A E W G) as S1. pose proof (apred_sound p2 A E W G) as S2.
      destruct (apred false A p1); simpl in S1.
      * destruct (apred false A p2); simpl in S2; try keep_same.
        rewrite S2 in H. apply IHp1; try assumption.
        all: try (destruct (peval E p1) as [[]|]; simpl in H; try discriminate; reflexivity).
      * rewrite S1 in H. apply IHp2; try assumption.
        all: try (destruct (peval E p2) as [[]|]; simpl in H; try discriminate; reflexivity).
      * destruct (apred false A p2); simpl in S2; try keep_same.
        rewrite S2 in H. apply IHp1; try assumption.
        all: try (destruct (peval E p1) as [[]|]; simpl in H; try discriminate; reflexivity).
    + destruct (peval E p1) as [[]|] eqn:E1; destruct (peval E p2) as [[]|] eqn:E2;
        simpl in H; try discriminate.
      destruct (IHp1 A E false W G E1) as [A1 [R1 [W1 [G1 He1]]]]. rewrite R1.
      apply (kept_trans A A1); [exact He1|]. apply IHp2; assumption.
  - (* PImplies *)
    simpl in H. destruct pos; simpl.
    + pose proof (apred_sound p1 A E W G) as S1. pose proof (apred_sound p2 A E W G) as S2.
      destruct (apred false A p1); simpl in S1.
      * rewrite S1 in H. apply IHp2; try assumption.
        all: try (destruct (peval E p2) as [[]|]; simpl in H; try discriminate; reflexivity).
      * destruct (apred false A p2); simpl in S2; try keep_same.
        rewrite S2 in H. apply IHp1; try assumption.
        all: try (destruct (peval E p1) as [[]|]; simpl in H; try discriminate; reflexivity).
      * destruct (apred false A p2); simpl in S2; try keep_same.
        rewrite S2 in H. apply IHp1; try assumption.
        all: try (destruct (peval E p1) as [[]|]; simpl in H; try discriminate; reflexivity).
    + destruct (peval E p1) as [[]|] eqn:E1; destruct (peval E p2) as [[]|] eqn:E2;
        simpl in H; try discriminate.
      destruct (IHp1 A E true W G E1) as [A1 [R1 [W1 [G1 He1]]]]. rewrite R1.
      apply (kept_trans A A1); [exact He1|]. apply IHp2; assumption.
  - (* PIf *)
    simpl in H. simpl.
    pose proof (apred_sound p1 A E W G) as S1.
    destruct (apred false A p1); simpl in S1; try keep_same.
    + rewrite S1 in H. apply IHp2; assumption.
    + rewrite S1 in H. apply IHp3; assumption.
Qed.

(** Reduction never drops a concrete state in which the predicate has the
    assumed truth value. *)
Theorem reduce_sound : forall p A E pos,
  wf_aenv A -> gamma_env A E -> peval E p = Some pos ->
  exists A', reduce A pos p = Some A' /\ wf_aenv A' /\ gamma_env A' E.
Proof.
  intros p A E pos W G H. unfold reduce.
  pose proof (apred_sound p A E W G) as S.
  assert (Hc : contradicts pos (apred false A p) = false).
  { destruct (apred false A p); simpl in S; destruct pos; try reflexivity; rewrite H in S; discriminate. }
  rewrite Hc. destruct (reduce_rec_sound p A E pos W G H) as [A2 [R [W' [G' _]]]].
  exists A2. split; [exact R|]. split; assumption.
Qed.

(** A bottom result proves that no concrete state gives the predicate the
    assumed truth value. *)
Theorem reduce_bottom_sound : forall p A E pos,
  wf_aenv A -> gamma_env A E -> reduce A pos p = None -> peval E p <> Some pos.
Proof.
  intros p A E pos W G Hn H.
  destruct (reduce_sound p A E pos W G H) as [A' [R _]]. congruence.
Qed.

(** ========================================================================= *)
(** Annotations                                                               *)
(** ========================================================================= *)

Inductive annot_kind : Type :=
| KAssert
| KCheck
| KAdmit.

(** Status of the annotation and state propagated after it.  A [check] is
    evaluated but never used to reduce the state. *)
Definition annot_transfer (k : annot_kind) (A : aenv) (p : pred) : status * option aenv :=
  (apred false A p,
   match k with
   | KCheck => Some A
   | KAssert | KAdmit => reduce A true p
   end).

Theorem annot_status_sound : forall k p A E,
  wf_aenv A -> gamma_env A E -> status_sound (fst (annot_transfer k A p)) (peval E p).
Proof. intros k p A E W G. simpl. apply apred_sound; assumption. Qed.

Theorem annot_check_keeps_state : forall p A, snd (annot_transfer KCheck A p) = Some A.
Proof. reflexivity. Qed.

Theorem annot_transfer_sound : forall k p A E,
  wf_aenv A -> gamma_env A E -> peval E p = Some true ->
  exists A', snd (annot_transfer k A p) = Some A' /\ wf_aenv A' /\ gamma_env A' E.
Proof.
  intros k p A E W G H. destruct k; simpl.
  - apply reduce_sound; assumption.
  - exists A. split; [reflexivity|]. split; assumption.
  - apply reduce_sound; assumption.
Qed.

(** ========================================================================= *)
(** Function contracts                                                        *)
(** ========================================================================= *)

Record behavior : Type := mk_behavior {
  bh_assumes : pred;
  bh_ensures : pred
}.

(** [ct_assigns] lists pointer terms [p]: the clause is [assigns *p, ...],
    and the empty list is [assigns \nothing]. *)
Record contract : Type := mk_contract {
  ct_requires : pred;
  ct_assigns : list term;
  ct_behaviors : list behavior
}.

(** Zone of a list of locations, as in [legacy/logic_inout.ml]. *)
Fixpoint locs_zone (A : aenv) (ts : list term) : option (list (base_id * itv)) :=
  match ts with
  | [] => Some []
  | t :: r =>
      match aeval false A t with
      | Some (APtr l) =>
          match locs_zone A r with
          | Some z => Some (l ++ z)
          | None => None
          end
      | _ => None
      end
  end.

Definition in_zone (z : list (base_id * itv)) (b : base_id) (o : Z) : bool :=
  existsb (fun bi => (fst bi =? b) && IvalSpec.mem o (snd bi)) z.

Definition assigned (E : cenv) (ts : list term) (b : base_id) (o : Z) : Prop :=
  exists t, In t ts /\ ceval E t = Some (VPtr b o).

Theorem locs_zone_sound : forall ts A E z b o,
  wf_aenv A -> gamma_env A E -> locs_zone A ts = Some z ->
  assigned E ts b o -> in_zone z b o = true.
Proof.
  induction ts as [|t r IH]; intros A E z b o W G H [t0 [Hin Hc]]; [destruct Hin|].
  simpl in H.
  destruct (aeval false A t) as [[?|l]|] eqn:Et; try discriminate.
  destruct (locs_zone A r) as [z'|] eqn:Ez; [|discriminate]. inversion H; subst.
  unfold in_zone. rewrite existsb_app. apply orb_true_iff.
  destruct Hin as [->|Hin].
  - left. destruct (aeval_sound t0 A E _ W G Et) as [_ [v [Ev Gv]]].
    rewrite Hc in Ev. inversion Ev; subst v. simpl in Gv. destruct Gv as [i [Hi Go]].
    apply existsb_exists. exists (b, i). split; [exact Hi|]. simpl.
    rewrite Z.eqb_refl. simpl. apply IvalSpec.mem_iff. exact Go.
  - right. apply (IH A E z' b o W G Ez). exists t0. split; assumption.
Qed.

(** State after the call, before the postconditions: every cell of the
    [assigns] zone is forgotten.  When the zone cannot be evaluated the
    whole state is. *)
Definition havoc (A : aenv) (ts : list term) : astate :=
  match locs_zone A ts with
  | Some z => akill (in_zone z) (ae_here A)
  | None => []
  end.

Definition call_env (A : aenv) (s : astate) : aenv :=
  mk_aenv (ae_env A) s (ae_here A) (ae_vars A).

Definition post_cenv (E : cenv) (m' : cmem) : cenv :=
  mk_cenv (ce_env E) m' (ce_here E) (ce_vars E).

Fixpoint reduce_behaviors (Apre : aenv) (bs : list behavior) (Apost : aenv)
  : option aenv :=
  match bs with
  | [] => Some Apost
  | bh :: r =>
      match apred false Apre (bh_assumes bh) with
      | STrue =>
          match reduce Apost true (bh_ensures bh) with
          | Some A1 => reduce_behaviors Apre r A1
          | None => None
          end
      | _ => reduce_behaviors Apre r Apost
      end
  end.

Definition call_transfer (A : aenv) (c : contract) : option aenv :=
  match reduce A true (ct_requires c) with
  | Some A1 =>
      reduce_behaviors A1 (ct_behaviors c) (call_env A1 (havoc A1 (ct_assigns c)))
  | None => None
  end.

(** What the callee guarantees when called in [E] with its precondition:
    memory outside the [assigns] locations (evaluated in the pre-state) is
    unchanged, and each behavior whose [assumes] held ensures its
    postcondition, in which [\old] is the pre-state. *)
Definition callee_ok (c : contract) (E : cenv) (m' : cmem) : Prop :=
  (forall b o, ~ assigned E (ct_assigns c) b o -> m' b o = ce_here E b o) /\
  (forall bh, In bh (ct_behaviors c) ->
     peval E (bh_assumes bh) = Some true ->
     peval (post_cenv E m') (bh_ensures bh) = Some true).

Theorem havoc_sound : forall A E ts m',
  wf_aenv A -> gamma_env A E ->
  (forall b o, ~ assigned E ts b o -> m' b o = ce_here E b o) ->
  wf_state (havoc A ts) /\ gamma_state (havoc A ts) m'.
Proof.
  intros A E ts m' W G Hf. pose proof W as [Wh _]. pose proof G as [_ [Gh _]].
  unfold havoc. destruct (locs_zone A ts) as [z|] eqn:Ez.
  - split; [apply akill_wf; exact Wh|].
    apply (akill_sound _ _ (ce_here E)); [exact Gh|].
    intros b o Hk. apply Hf. intro Ha.
    rewrite (locs_zone_sound ts A E z b o W G Ez Ha) in Hk. discriminate.
  - split; [apply wf_state_nil | apply gamma_state_nil].
Qed.

Lemma reduce_behaviors_sound : forall bs Apre E Apost Ep,
  wf_aenv Apre -> gamma_env Apre E -> wf_aenv Apost -> gamma_env Apost Ep ->
  (forall bh, In bh bs -> peval E (bh_assumes bh) = Some true ->
     peval Ep (bh_ensures bh) = Some true) ->
  exists A', reduce_behaviors Apre bs Apost = Some A' /\ wf_aenv A' /\ gamma_env A' Ep.
Proof.
  induction bs as [|bh r IH]; intros Apre E Apost Ep W G Wp Gp Hb.
  - exists Apost. split; [reflexivity|]. split; assumption.
  - simpl. pose proof (apred_sound (bh_assumes bh) Apre E W G) as S.
    assert (Hr : forall bh0, In bh0 r -> peval E (bh_assumes bh0) = Some true ->
               peval Ep (bh_ensures bh0) = Some true).
    { intros bh0 Hin. apply Hb. right. exact Hin. }
    destruct (apred false Apre (bh_assumes bh)); simpl in S.
    + destruct (reduce_sound (bh_ensures bh) Apost Ep true Wp Gp
                  (Hb bh (or_introl eq_refl) S)) as [A1 [R1 [W1 G1]]].
      rewrite R1. apply (IH Apre E A1 Ep); assumption.
    + apply (IH Apre E Apost Ep); assumption.
    + apply (IH Apre E Apost Ep); assumption.
Qed.

(** The state computed after a call contains every memory the callee may
    return, with the memory of the call site as pre-state. *)
Theorem call_transfer_sound : forall c A E m',
  wf_aenv A -> gamma_env A E ->
  peval E (ct_requires c) = Some true -> callee_ok c E m' ->
  exists A', call_transfer A c = Some A' /\ wf_aenv A' /\ gamma_env A' (post_cenv E m').
Proof.
  intros c A E m' W G Hreq [Hframe Hens]. unfold call_transfer.
  destruct (reduce_sound (ct_requires c) A E true W G Hreq) as [A1 [R1 [W1 G1]]].
  rewrite R1.
  destruct (havoc_sound A1 E (ct_assigns c) m' W1 G1 Hframe) as [Wk Gk].
  pose proof W1 as [Wh [Wp Wv]]. pose proof G1 as [Ge [Gh [Gp Gv]]].
  apply (reduce_behaviors_sound (ct_behaviors c) A1 E); try assumption.
  - split; [exact Wk|]. split; assumption.
  - split; [exact Ge|]. split; [exact Gk|]. split; assumption.
Qed.

(** A call whose precondition is false in every state yields bottom. *)
Theorem call_requires_status_sound : forall c A E,
  wf_aenv A -> gamma_env A E ->
  status_sound (apred false A (ct_requires c)) (peval E (ct_requires c)).
Proof. intros c A E W G. apply apred_sound; assumption. Qed.

(** ========================================================================= *)
(** Complete and disjoint behaviors                                           *)
(** ========================================================================= *)

Fixpoint complete_pred (bs : list behavior) : pred :=
  match bs with
  | [] => PFalse
  | bh :: r => POr (bh_assumes bh) (complete_pred r)
  end.

Fixpoint disjoint_with (a : pred) (bs : list behavior) : pred :=
  match bs with
  | [] => PTrue
  | bh :: r => PAnd (PNot (PAnd a (bh_assumes bh))) (disjoint_with a r)
  end.

Fixpoint disjoint_pred (bs : list behavior) : pred :=
  match bs with
  | [] => PTrue
  | bh :: r => PAnd (disjoint_with (bh_assumes bh) r) (disjoint_pred r)
  end.

Definition complete_status (A : aenv) (bs : list behavior) : status :=
  apred false A (complete_pred bs).

Definition disjoint_status (A : aenv) (bs : list behavior) : status :=
  apred false A (disjoint_pred bs).

Lemma complete_true_covers : forall bs E,
  peval E (complete_pred bs) = Some true ->
  exists bh, In bh bs /\ peval E (bh_assumes bh) = Some true.
Proof.
  induction bs as [|bh r IH]; intros E H; simpl in H; [discriminate|].
  destruct (peval E (bh_assumes bh)) as [[]|] eqn:Ea.
  - exists bh. split; [left; reflexivity | exact Ea].
  - destruct (peval E (complete_pred r)) as [[]|] eqn:Er; simpl in H; try discriminate.
    destruct (IH E Er) as [bh' [Hin Hb]]. exists bh'. split; [right; exact Hin | exact Hb].
  - destruct (peval E (complete_pred r)) as [[]|] eqn:Er; simpl in H; try discriminate.
    destruct (IH E Er) as [bh' [Hin Hb]]. exists bh'. split; [right; exact Hin | exact Hb].
Qed.

(** [complete behaviors] proved: some behavior applies in every state. *)
Theorem complete_status_sound : forall bs A E,
  wf_aenv A -> gamma_env A E -> complete_status A bs = STrue ->
  exists bh, In bh bs /\ peval E (bh_assumes bh) = Some true.
Proof.
  intros bs A E W G H. apply complete_true_covers.
  apply (apred_true_holds _ A E W G H).
Qed.

Lemma disjoint_with_true : forall bs a E bh,
  peval E (disjoint_with a bs) = Some true -> In bh bs ->
  peval E a = Some true -> peval E (bh_assumes bh) = Some false.
Proof.
  induction bs as [|b0 r IH]; intros a E bh H Hin Ha; [destruct Hin|].
  simpl in H. rewrite Ha in H.
  destruct (peval E (bh_assumes b0)) as [[]|] eqn:E0; simpl in H;
    destruct (peval E (disjoint_with a r)) as [[]|] eqn:Er; simpl in H; try discriminate.
  destruct Hin as [->|Hin]; [exact E0|]. apply (IH a E bh Er Hin Ha).
Qed.

(** [disjoint behaviors] proved: the first behavior that applies excludes
    every later one. *)
Theorem disjoint_status_sound : forall b1 r A E b2,
  wf_aenv A -> gamma_env A E -> disjoint_status A (b1 :: r) = STrue ->
  In b2 r -> peval E (bh_assumes b1) = Some true ->
  peval E (bh_assumes b2) = Some false.
Proof.
  intros b1 r A E b2 W G H Hin Ha.
  pose proof (apred_true_holds _ A E W G H) as Hp. simpl in Hp.
  destruct (peval E (disjoint_with (bh_assumes b1) r)) as [[]|] eqn:Ed;
    destruct (peval E (disjoint_pred r)) as [[]|]; simpl in Hp; try discriminate.
  apply (disjoint_with_true r (bh_assumes b1) E b2 Ed Hin Ha).
Qed.
