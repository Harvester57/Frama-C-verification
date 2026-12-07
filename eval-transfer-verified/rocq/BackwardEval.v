(** * BackwardEval: backward reduction, write-back and [assume].

    [bwd] mirrors [backward_eval] / [internal_backward] /
    [recursive_descent] / [backward_loc] of Frama-C 34.0~beta
    [engine/evaluation.ml] (lines 1296-1506):
    - [backward_reduction] (lines 1296-1306): a new value is narrowed with
      the cached one; if it is not more precise, a pending [Forward]
      reduction is still propagated with kind [Neither];
    - volatile records are never updated (lines 1322-1338), but the
      descent into their operands continues;
    - comparisons, signed additions and subtractions, unary negation,
      logical negation and value-preserving casts propagate the reduction
      to their operands ([Value.backward_binop], [backward_unop],
      [backward_cast]);
    - for a memory read [*p], [backward_loc] (lines 1445-1462) keeps the
      candidate bases whose cell may hold the reduced value, and reduces the
      pointer accordingly ([Loc.backward_pointer], lines 1469-1486).

    [update] mirrors [Cvalue_transfer.update]
    ([domains/cvalue/cvalue_transfer.ml] lines 74-98): the [Reduced]
    records of scalar lvalues with an exact (single, non-volatile) location
    are written back into the state; volatile records are skipped by
    [Evaluation.to_domain_valuation] (lines 1621-1625).

    [reduce] mirrors [Evaluation.reduce] (lines 1698-1718): the condition is
    normalized into [e == 0] ([e != 0] for the negative branch), evaluated
    forward, and reduced backward to [0].

    The theorems state that no concrete run satisfying the guard is
    dropped: [bwd_sound] (the cache stays sound for every run whose value
    is in the reduction target), [update_sound] and [reduce_sound]. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice IvalArith IvalBackward.
From EngineVerified Require EngineTypes.
From EvalTransferVerified Require Import ValuationTypes ForwardEval.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: backward operators                                             *)
(** ========================================================================= *)

Definition backward_reduction (old : itv) (red : reduction_kind) (nv : option itv)
  : IvalSpec.or_bottom (option (itv * reduction_kind)) :=
  let fwdr := reduction_eqb red Forward in
  match nv with
  | None => IvalSpec.Value (if fwdr then Some (old, Neither) else None)
  | Some v =>
    match IvalLattice.narrow old v with
    | IvalSpec.Bottom => IvalSpec.Bottom
    | IvalSpec.Value w =>
      IvalSpec.Value
        (if IvalSpec.is_included old w then (if fwdr then Some (old, Neither) else None)
         else Some (w, Backward))
    end
  end.

Lemma backward_reduction_sound : forall old red nv z,
  IvalSpec.wf old -> IvalSpec.gamma old z ->
  (forall t, nv = Some t -> IvalSpec.gamma t z /\ IvalSpec.wf t) ->
  backward_reduction old red nv <> IvalSpec.Bottom /\
  (forall w kind, backward_reduction old red nv = IvalSpec.Value (Some (w, kind)) ->
     IvalSpec.gamma w z /\ IvalSpec.wf w).
Proof.
  intros old red nv z Hw Hz Hnv. unfold backward_reduction.
  destruct nv as [v|].
  - destruct (Hnv v eq_refl) as [Hzv Hwv].
    destruct (IvalLattice.narrow_sound old v Hw Hwv z Hz Hzv) as [w [Hn Hzw]].
    rewrite Hn. split; [discriminate |].
    intros w' kind H. inversion H as [H'].
    destruct (IvalSpec.is_included old w).
    + destruct (reduction_eqb red Forward); inversion H'; subst. auto.
    + inversion H'; subst. split; [exact Hzw |].
      eapply IvalLattice.narrow_wf; [exact Hw | exact Hwv | exact Hn].
  - split; [discriminate |]. intros w kind H. inversion H as [H'].
    destruct (reduction_eqb red Forward); inversion H'; subst. auto.
Qed.

Definition swap_rel (r : IvalSpec.relation) : IvalSpec.relation :=
  match r with
  | IvalSpec.Lt => IvalSpec.Gt
  | IvalSpec.Le => IvalSpec.Ge
  | IvalSpec.Gt => IvalSpec.Lt
  | IvalSpec.Ge => IvalSpec.Le
  | IvalSpec.Eq => IvalSpec.Eq
  | IvalSpec.Ne => IvalSpec.Ne
  end.

Definition neg_rel (r : IvalSpec.relation) : IvalSpec.relation :=
  match r with
  | IvalSpec.Lt => IvalSpec.Ge
  | IvalSpec.Le => IvalSpec.Gt
  | IvalSpec.Gt => IvalSpec.Le
  | IvalSpec.Ge => IvalSpec.Lt
  | IvalSpec.Eq => IvalSpec.Ne
  | IvalSpec.Ne => IvalSpec.Eq
  end.

Lemma swap_rel_spec : forall r x y, IvalSpec.eval_rel r x y -> IvalSpec.eval_rel (swap_rel r) y x.
Proof. intros [] x y; simpl; lia. Qed.

Lemma neg_rel_spec : forall r x y, ~ IvalSpec.eval_rel r x y -> IvalSpec.eval_rel (neg_rel r) x y.
Proof. intros [] x y; simpl; lia. Qed.

Definition both (a b : IvalSpec.or_bottom itv) : IvalSpec.or_bottom (option itv * option itv) :=
  match a, b with
  | IvalSpec.Value t1, IvalSpec.Value t2 => IvalSpec.Value (Some t1, Some t2)
  | _, _ => IvalSpec.Bottom
  end.

Definition cmp_back (r : IvalSpec.relation) (a1 a2 : itv)
  : IvalSpec.or_bottom (option itv * option itv) :=
  both (IvalBackward.backward_comp_left r a1 a2)
       (IvalBackward.backward_comp_left (swap_rel r) a2 a1).

(** [Value.backward_binop]: the reductions of the two operands, from the
    reduced result [w] and the cached operand values. *)
Definition binop_back (op : binop) (k : ikind) (a1 a2 w : itv)
  : IvalSpec.or_bottom (option itv * option itv) :=
  match op with
  | BAdd =>
    IvalSpec.Value (if ik_signed k then (Some (IvalArith.sub w a2), Some (IvalArith.sub w a1))
                    else (None, None))
  | BSub =>
    IvalSpec.Value (if ik_signed k then (Some (IvalArith.add w a2), Some (IvalArith.sub a1 w))
                    else (None, None))
  | BCmp r =>
    if IvalSpec.is_included w (singleton 1) then cmp_back r a1 a2
    else if IvalSpec.is_included w (singleton 0) then cmp_back (neg_rel r) a1 a2
    else IvalSpec.Value (None, None)
  | _ => IvalSpec.Value (None, None)
  end.

(** [Value.backward_unop]. *)
Definition unop_back (op : unop) (k : ikind) (a1 : option itv) (w : itv)
  : IvalSpec.or_bottom (option itv) :=
  match op with
  | UNeg => IvalSpec.Value (if ik_signed k then Some (IvalArith.neg w) else None)
  | UBNot => IvalSpec.Value None
  | ULNot =>
    if IvalSpec.is_included w (singleton 0) then
      match a1 with
      | Some a =>
        match IvalBackward.diff_if_one a (singleton 0) with
        | IvalSpec.Bottom => IvalSpec.Bottom
        | IvalSpec.Value t => IvalSpec.Value (Some t)
        end
      | None => IvalSpec.Value None
      end
    else if IvalSpec.is_included w (singleton 1) then IvalSpec.Value (Some (singleton 0))
    else IvalSpec.Value None
  end.

(** [backward_loc]: may the cell [(b, off)] hold a value of [w]? *)
Definition cell_compat (S : amem) (b off : Z) (w : itv) : bool :=
  match ac_val (S b off) with
  | Some t =>
    match IvalLattice.narrow t w with
    | IvalSpec.Value _ => true
    | IvalSpec.Bottom => false
    end
  | None => false
  end.

(** ========================================================================= *)
(** Section 2: the backward evaluation                                        *)
(** ========================================================================= *)

Fixpoint bwd (E : venv) (S : amem) (V : valuation) (e : expr) (nv : option itv) {struct e}
  : IvalSpec.or_bottom valuation :=
  match vfind V e with
  | None => IvalSpec.Value V
  | Some r =>
    match backward_reduction (vr_value r) (vr_reduction r) nv with
    | IvalSpec.Bottom => IvalSpec.Bottom
    | IvalSpec.Value None =>
      (* [recursive_descent] *)
      match e with
      | EConst _ _ | EVar _ _ _ => IvalSpec.Value V
      | EMem p _ _ | EUnop _ p _ | ECast _ p => bwd E S V p None
      | EBinop _ e1 e2 _ =>
        match bwd E S V e1 None with
        | IvalSpec.Bottom => IvalSpec.Bottom
        | IvalSpec.Value V' => bwd E S V' e2 None
        end
      end
    | IvalSpec.Value (Some (w, kind)) =>
      let V1 := if vr_volatile r then V else vadd V e (reduce_record r kind w) in
      match e with
      | EConst _ _ | EVar _ _ _ => IvalSpec.Value V1
      | EMem p off _ =>
        match filter (fun b => is_volb E b || cell_compat S b off w) (vr_loc r) with
        | [] => IvalSpec.Bottom
        | bases => bwd E S V1 p (Some (hull bases))
        end
      | EUnop op e1 k =>
        match unop_back op k (option_map vr_value (vfind V1 e1)) w with
        | IvalSpec.Bottom => IvalSpec.Bottom
        | IvalSpec.Value n1 => bwd E S V1 e1 n1
        end
      | EBinop op e1 e2 k =>
        match vfind V1 e1, vfind V1 e2 with
        | Some r1, Some r2 =>
          match binop_back op k (vr_value r1) (vr_value r2) w with
          | IvalSpec.Bottom => IvalSpec.Bottom
          | IvalSpec.Value (n1, n2) =>
            match bwd E S V1 e1 n1 with
            | IvalSpec.Bottom => IvalSpec.Bottom
            | IvalSpec.Value V2 => bwd E S V2 e2 n2
            end
          end
        | _, _ =>
          match bwd E S V1 e1 None with
          | IvalSpec.Bottom => IvalSpec.Bottom
          | IvalSpec.Value V2 => bwd E S V2 e2 None
          end
        end
      | ECast k e1 =>
        match vfind V1 e1 with
        | Some r1 =>
          bwd E S V1 e1 (if IvalSpec.is_included (vr_value r1) (range_itv k) then Some w else None)
        | None => bwd E S V1 e1 None
        end
      end
    end
  end.

(** ========================================================================= *)
(** Section 3: soundness of the backward operators                            *)
(** ========================================================================= *)

Definition nv_ok (nv : option itv) (z : Z) : Prop :=
  forall t, nv = Some t -> IvalSpec.gamma t z /\ IvalSpec.wf t.

Lemma nv_ok_none : forall z, nv_ok None z.
Proof. intros z t H; discriminate. Qed.

Lemma both_sound : forall r a1 a2 z1 z2,
  IvalSpec.wf a1 -> IvalSpec.wf a2 -> IvalSpec.gamma a1 z1 -> IvalSpec.gamma a2 z2 ->
  IvalSpec.eval_rel r z1 z2 ->
  exists n1 n2, cmp_back r a1 a2 = IvalSpec.Value (n1, n2) /\ nv_ok n1 z1 /\ nv_ok n2 z2.
Proof.
  intros r a1 a2 z1 z2 W1 W2 H1 H2 Hr. unfold cmp_back, both.
  destruct (IvalBackward.backward_comp_left_sound r a1 a2 W1 W2 z1 z2 H1 H2 Hr) as [t1 [E1 G1]].
  destruct (IvalBackward.backward_comp_left_sound (swap_rel r) a2 a1 W2 W1 z2 z1 H2 H1
              (swap_rel_spec r z1 z2 Hr)) as [t2 [E2 G2]].
  rewrite E1, E2. exists (Some t1), (Some t2). split; [reflexivity |].
  split; intros t Ht; inversion Ht; subst; split; auto.
  - eapply IvalBackward.backward_comp_left_wf; [exact W1 | exact W2 | exact E1].
  - eapply IvalBackward.backward_comp_left_wf; [exact W2 | exact W1 | exact E2].
Qed.

Lemma binop_back_sound : forall op k a1 a2 w z1 z2 z,
  IvalSpec.wf a1 -> IvalSpec.wf a2 -> IvalSpec.wf w ->
  IvalSpec.gamma a1 z1 -> IvalSpec.gamma a2 z2 -> IvalSpec.gamma w z ->
  sem_binop op k z1 z2 = RVal z ->
  exists n1 n2, binop_back op k a1 a2 w = IvalSpec.Value (n1, n2) /\ nv_ok n1 z1 /\ nv_ok n2 z2.
Proof.
  intros op k a1 a2 w z1 z2 z W1 W2 Ww H1 H2 Hw Hsem.
  destruct op; simpl;
    try (exists None, None; split; [reflexivity | split; apply nv_ok_none]).
  - simpl in Hsem. unfold arith in Hsem.
    destruct (ik_signed k) eqn:Hs; [| exists None, None; split; [reflexivity | split; apply nv_ok_none]].
    destruct (in_rangeb k (z1 + z2)); inversion Hsem; subst.
    eexists _, _. split; [reflexivity |]. split; intros t Ht; inversion Ht; subst; split.
    + replace z1 with ((z1 + z2) - z2) by lia. apply IvalArith.sub_sound; auto.
    + apply IvalArith.sub_wf; auto.
    + replace z2 with ((z1 + z2) - z1) by lia. apply IvalArith.sub_sound; auto.
    + apply IvalArith.sub_wf; auto.
  - simpl in Hsem. unfold arith in Hsem.
    destruct (ik_signed k) eqn:Hs; [| exists None, None; split; [reflexivity | split; apply nv_ok_none]].
    destruct (in_rangeb k (z1 - z2)); inversion Hsem; subst.
    eexists _, _. split; [reflexivity |]. split; intros t Ht; inversion Ht; subst; split.
    + replace z1 with ((z1 - z2) + z2) by lia. apply IvalArith.add_sound; auto.
    + apply IvalArith.add_wf; auto.
    + replace z2 with (z1 - (z1 - z2)) by lia. apply IvalArith.sub_sound; auto.
    + apply IvalArith.sub_wf; auto.
  - simpl in Hsem. inversion Hsem; subst.
    destruct (IvalSpec.is_included w (singleton 1)) eqn:H1i.
    + pose proof (IvalSpec.is_included_sound w (singleton 1) Ww (singleton_wf 1) H1i _ Hw) as Hz.
      apply singleton_inv in Hz.
      destruct (eval_relb r z1 z2) eqn:Hr; [| discriminate].
      apply eval_relb_spec in Hr. apply both_sound; auto.
    + destruct (IvalSpec.is_included w (singleton 0)) eqn:H0i;
        [| exists None, None; split; [reflexivity | split; apply nv_ok_none]].
      pose proof (IvalSpec.is_included_sound w (singleton 0) Ww (singleton_wf 0) H0i _ Hw) as Hz.
      apply singleton_inv in Hz.
      destruct (eval_relb r z1 z2) eqn:Hr; [discriminate |].
      apply both_sound; auto. apply neg_rel_spec. intros C. apply eval_relb_spec in C. congruence.
Qed.

Lemma unop_back_sound : forall op k a1 w z1 z,
  (forall a, a1 = Some a -> IvalSpec.wf a /\ IvalSpec.gamma a z1) ->
  IvalSpec.wf w -> IvalSpec.gamma w z ->
  sem_unop op k z1 = RVal z ->
  exists n1, unop_back op k a1 w = IvalSpec.Value n1 /\ nv_ok n1 z1.
Proof.
  intros op k a1 w z1 z Ha Ww Hw Hsem. destruct op; simpl in *.
  - unfold arith in Hsem. destruct (ik_signed k) eqn:Hs.
    + destruct (in_rangeb k (- z1)); inversion Hsem; subst.
      eexists. split; [reflexivity |]. intros t Ht. inversion Ht; subst. split.
      * replace z1 with (- - z1) by lia. apply IvalArith.neg_sound; auto.
      * apply IvalArith.neg_wf; auto.
    + eexists. split; [reflexivity | apply nv_ok_none].
  - eexists. split; [reflexivity | apply nv_ok_none].
  - inversion Hsem; subst.
    destruct (IvalSpec.is_included w (singleton 0)) eqn:H0i.
    + pose proof (IvalSpec.is_included_sound w (singleton 0) Ww (singleton_wf 0) H0i _ Hw) as Hz.
      apply singleton_inv in Hz.
      destruct (Z.eqb_spec z1 0) as [_ | Hne]; [discriminate |].
      destruct a1 as [a|]; [| eexists; split; [reflexivity | apply nv_ok_none]].
      destruct (Ha a eq_refl) as [Wa Ga].
      destruct (IvalBackward.diff_if_one_sound a (singleton 0) Wa (singleton_wf 0) z1 0 Ga
                  (singleton_sound 0) Hne) as [t [Ht Gt]].
      rewrite Ht. eexists. split; [reflexivity |]. intros t' Ht'. inversion Ht'; subst.
      split; [exact Gt | eapply IvalBackward.diff_if_one_wf; [exact Wa | exact Ht]].
    + destruct (IvalSpec.is_included w (singleton 1)) eqn:H1i;
        [| eexists; split; [reflexivity | apply nv_ok_none]].
      pose proof (IvalSpec.is_included_sound w (singleton 1) Ww (singleton_wf 1) H1i _ Hw) as Hz.
      apply singleton_inv in Hz.
      destruct (Z.eqb_spec z1 0) as [-> | Hne]; [| discriminate].
      eexists. split; [reflexivity |]. intros t Ht. inversion Ht; subst.
      split; [apply singleton_sound | apply singleton_wf].
Qed.

(** A reduction of the record of a non-volatile expression by a value
    holding its (unique) defined result keeps the cache sound. *)
Lemma reduce_record_sound : forall E M e r kind w z,
  rsound E M e r -> vr_volatile r = false -> ceval E M e (RVal z) ->
  IvalSpec.gamma w z -> IvalSpec.wf w -> rsound E M e (reduce_record r kind w).
Proof.
  intros E M e r kind w z Hr Hv Hz Gw Ww.
  destruct Hr as [Hwf Hval Hal Hdet Hran Hloc].
  constructor; simpl; auto.
  intros z' Hz'. pose proof (Hdet Hv _ _ Hz' Hz) as Heq. inversion Heq; subst. exact Gw.
Qed.

(** ========================================================================= *)
(** Section 4: soundness of [bwd]                                             *)
(** ========================================================================= *)

Lemma vfind_value_sound : forall E M V e z,
  vsound E M V -> ceval E M e (RVal z) ->
  forall a, option_map vr_value (vfind V e) = Some a -> IvalSpec.wf a /\ IvalSpec.gamma a z.
Proof.
  intros E M V e z HV Hz a Ha. destruct (vfind V e) as [r|] eqn:Hf; [| discriminate].
  simpl in Ha. inversion Ha; subst. pose proof (vsound_find _ _ _ _ _ HV Hf) as Hr.
  split; [exact (rs_wf _ _ _ _ Hr) | exact (rs_value _ _ _ _ Hr z Hz)].
Qed.

Lemma ceval_unop_inv : forall E M op e k z,
  ceval E M (EUnop op e k) (RVal z) -> exists z1, ceval E M e (RVal z1) /\ sem_unop op k z1 = RVal z.
Proof. intros E M op e k z H. inversion H; subst; eauto. Qed.

Lemma ceval_binop_inv : forall E M op e1 e2 k z,
  ceval E M (EBinop op e1 e2 k) (RVal z) ->
  exists z1 z2, ceval E M e1 (RVal z1) /\ ceval E M e2 (RVal z2) /\ sem_binop op k z1 z2 = RVal z.
Proof. intros E M op e1 e2 k z H. inversion H; subst; eauto 6. Qed.

Lemma ceval_cast_inv : forall E M k e z,
  ceval E M (ECast k e) (RVal z) -> exists z1, ceval E M e (RVal z1) /\ z = wrap k z1.
Proof. intros E M k e z H. inversion H; subst; eauto. Qed.

Lemma ceval_mem_inv : forall E M p off k z,
  ceval E M (EMem p off k) (RVal z) -> exists b, ceval E M p (RVal b) /\ cread E M b off k (RVal z).
Proof. intros E M p off k z H. inversion H; subst; eauto. Qed.

Theorem bwd_sound : forall E S M e V nv z,
  wf_amem S -> gamma_mem E S M -> wf_expr e -> vsound E M V ->
  ceval E M e (RVal z) -> nv_ok nv z ->
  exists V', bwd E S V e nv = IvalSpec.Value V' /\ vsound E M V'.
Proof.
  intros E S M e. induction e as [c k | x off k | p IHp off k | op e1 IH1 k
                                 | op e1 IH1 e2 IH2 k | k e1 IH1];
    intros V nv z HS HM Hwf HV Hz Hnv; cbn [bwd];
    destruct (vfind V _) as [r|] eqn:Hf; try (eexists; split; [reflexivity | exact HV]).
  all: pose proof (vsound_find _ _ _ _ _ HV Hf) as Hr.
  all: destruct (backward_reduction_sound (vr_value r) (vr_reduction r) nv z
                   (rs_wf _ _ _ _ Hr) (rs_value _ _ _ _ Hr z Hz) Hnv) as [Hnb Hred].
  all: destruct (backward_reduction (vr_value r) (vr_reduction r) nv) as [| [[w kind]|]] eqn:Hbr;
         [congruence | | ].
  all: try (match goal with
            | |- context [if vr_volatile ?r0 then ?V0 else vadd ?V0 ?e0 (reduce_record ?r0 ?kd ?w0)] =>
              destruct (Hred w0 kd eq_refl) as [Gw Ww];
              assert (HV1 : vsound E M (if vr_volatile r0 then V0 else vadd V0 e0 (reduce_record r0 kd w0)))
                by (destruct (vr_volatile r0) eqn:Hvol; [exact HV |];
                    apply vsound_add; [exact HV | eapply reduce_record_sound; eauto]);
              set (V1 := if vr_volatile r0 then V0 else vadd V0 e0 (reduce_record r0 kd w0)) in *
            end).
  - (* EConst, reduction *) eexists; split; [reflexivity | exact HV1].
  - (* EConst, descent *) eexists; split; [reflexivity | exact HV].
  - (* EVar, reduction *) eexists; split; [reflexivity | exact HV1].
  - (* EVar, descent *) eexists; split; [reflexivity | exact HV].
  - (* EMem, reduction: backward_loc *)
    simpl in Hwf. destruct Hwf as [Hk Hwp].
    destruct (ceval_mem_inv _ _ _ _ _ _ Hz) as [b [Hpb Hrd]].
    assert (Hbv : validb E b off = true) by (inversion Hrd; assumption).
    pose proof (rs_loc _ _ _ _ Hr) as [Hloc _].
    assert (Hin : In b (filter (fun b0 => is_volb E b0 || cell_compat S b0 off w) (vr_loc r))).
    { apply filter_In. split; [apply Hloc; auto |].
      destruct (is_volb E b) eqn:Hvb; [reflexivity |]. simpl.
      inversion Hrd as [| | z0 Hv0 Hvol0 Hm |]; subst; [congruence |].
      pose proof (HM b off Hbv Hvb) as Hc. rewrite Hm in Hc. destruct Hc as [t [Ht Gt]].
      unfold cell_compat. rewrite Ht.
      pose proof (HS b off) as Wt. unfold wf_cell in Wt. rewrite Ht in Wt.
      destruct (IvalLattice.narrow_sound t w Wt Ww z Gt Gw) as [t' [Hn _]]. rewrite Hn. reflexivity. }
    destruct (filter (fun b0 => is_volb E b0 || cell_compat S b0 off w) (vr_loc r)) as [| b1 bs];
      [destruct Hin |].
    apply (IHp _ _ b HS HM Hwp HV1 Hpb).
    intros t Ht. inversion Ht; subst. split; [exact (hull_sound (b1 :: bs) b Hin) | exact (hull_wf (b1 :: bs))].
  - (* EMem, descent *)
    simpl in Hwf. destruct Hwf as [Hk Hwp].
    destruct (ceval_mem_inv _ _ _ _ _ _ Hz) as [b [Hpb _]].
    exact (IHp _ _ b HS HM Hwp HV Hpb (nv_ok_none b)).
  - (* EUnop, reduction *)
    simpl in Hwf. destruct Hwf as [Hk Hw1].
    destruct (ceval_unop_inv _ _ _ _ _ _ Hz) as [z1 [Hz1 Hsem]].
    destruct (unop_back_sound op k (option_map vr_value (vfind V1 e1)) w z1 z
                (vfind_value_sound E M V1 e1 z1 HV1 Hz1)
                Ww Gw Hsem) as [n1 [Hn1 Ok1]].
    rewrite Hn1. exact (IH1 V1 n1 z1 HS HM Hw1 HV1 Hz1 Ok1).
  - (* EUnop, descent *)
    simpl in Hwf. destruct Hwf as [Hk Hw1].
    destruct (ceval_unop_inv _ _ _ _ _ _ Hz) as [z1 [Hz1 _]].
    exact (IH1 V None z1 HS HM Hw1 HV Hz1 (nv_ok_none z1)).
  - (* EBinop, reduction *)
    simpl in Hwf. destruct Hwf as [Hk [Hw1 Hw2]].
    destruct (ceval_binop_inv _ _ _ _ _ _ _ Hz) as [z1 [z2 [Hz1 [Hz2 Hsem]]]].
    assert (Hseq : forall n1 n2, nv_ok n1 z1 -> nv_ok n2 z2 ->
              exists V', match bwd E S V1 e1 n1 with
                         | IvalSpec.Bottom => IvalSpec.Bottom
                         | IvalSpec.Value V2 => bwd E S V2 e2 n2
                         end = IvalSpec.Value V' /\ vsound E M V').
    { intros n1 n2 O1 O2. destruct (IH1 V1 n1 z1 HS HM Hw1 HV1 Hz1 O1) as [V2 [-> HV2]].
      exact (IH2 V2 n2 z2 HS HM Hw2 HV2 Hz2 O2). }
    destruct (vfind V1 e1) as [r1|] eqn:Hf1; [destruct (vfind V1 e2) as [r2|] eqn:Hf2 |];
      try (apply Hseq; apply nv_ok_none).
    pose proof (vsound_find _ _ _ _ _ HV1 Hf1) as R1.
    pose proof (vsound_find _ _ _ _ _ HV1 Hf2) as R2.
    destruct (binop_back_sound op k (vr_value r1) (vr_value r2) w z1 z2 z
                (rs_wf _ _ _ _ R1) (rs_wf _ _ _ _ R2) Ww
                (rs_value _ _ _ _ R1 z1 Hz1) (rs_value _ _ _ _ R2 z2 Hz2) Gw Hsem)
      as [n1 [n2 [Hb [O1 O2]]]].
    rewrite Hb. apply Hseq; auto.
  - (* EBinop, descent *)
    simpl in Hwf. destruct Hwf as [Hk [Hw1 Hw2]].
    destruct (ceval_binop_inv _ _ _ _ _ _ _ Hz) as [z1 [z2 [Hz1 [Hz2 _]]]].
    destruct (IH1 V None z1 HS HM Hw1 HV Hz1 (nv_ok_none z1)) as [V2 [-> HV2]].
    exact (IH2 V2 None z2 HS HM Hw2 HV2 Hz2 (nv_ok_none z2)).
  - (* ECast, reduction *)
    simpl in Hwf. destruct Hwf as [Hk Hw1].
    destruct (ceval_cast_inv _ _ _ _ _ Hz) as [z1 [Hz1 ->]].
    destruct (vfind V1 e1) as [r1|] eqn:Hf1; [| exact (IH1 V1 None z1 HS HM Hw1 HV1 Hz1 (nv_ok_none z1))].
    apply (IH1 V1 _ z1 HS HM Hw1 HV1 Hz1).
    destruct (IvalSpec.is_included (vr_value r1) (range_itv k)) eqn:Hinc; [| apply nv_ok_none].
    intros t Ht. inversion Ht; subst. split; [| exact Ww].
    pose proof (vsound_find _ _ _ _ _ HV1 Hf1) as R1.
    pose proof (IvalSpec.is_included_sound _ _ (rs_wf _ _ _ _ R1) (range_itv_wf k Hk) Hinc z1
                  (rs_value _ _ _ _ R1 z1 Hz1)) as Hrg.
    apply range_itv_inv in Hrg. rewrite wrap_id in Gw by assumption. exact Gw.
  - (* ECast, descent *)
    simpl in Hwf. destruct Hwf as [Hk Hw1].
    destruct (ceval_cast_inv _ _ _ _ _ Hz) as [z1 [Hz1 _]].
    exact (IH1 V None z1 HS HM Hw1 HV Hz1 (nv_ok_none z1)).
Qed.

(** ========================================================================= *)
(** Section 5: write-back ([Cvalue_transfer.update])                          *)
(** ========================================================================= *)

Definition write_back (E : venv) (e : expr) (r : vrecord) (S : amem) : amem :=
  match e with
  | EVar _ off _ | EMem _ off _ =>
    if reductness_eqb (vr_reductness r) Reduced && negb (vr_volatile r) then
      match vr_loc r with
      | [b] => if is_volb E b then S else astore S b off (mk_acell (Some (vr_value r)) false)
      | _ => S
      end
    else S
  | _ => S
  end.

Fixpoint update (E : venv) (V : valuation) (S : amem) : amem :=
  match V with
  | [] => S
  | (e, r) :: V' => write_back E e r (update E V' S)
  end.

Lemma write_back_sound : forall E M e r S,
  rsound E M e r -> wf_amem S -> gamma_mem E S M ->
  wf_amem (write_back E e r S) /\ gamma_mem E (write_back E e r S) M.
Proof.
  intros E M e r S Hr HS HM. unfold write_back.
  destruct e as [c k | x off k | p off k | op e1 k | op e1 e2 k | k e1]; try (split; assumption).
  all: destruct (reductness_eqb (vr_reductness r) Reduced && negb (vr_volatile r)) eqn:Hc;
         [| split; assumption].
  all: apply andb_true_iff in Hc; destruct Hc as [_ Hnv]; apply negb_true_iff in Hnv.
  all: destruct (vr_loc r) as [| b [| b' l]] eqn:Hl; try (split; assumption).
  all: destruct (is_volb E b) eqn:Hvb; [split; assumption |].
  all: destruct (rs_ran _ _ _ _ Hr) as [z Hz].
  all: assert (Hcell : M b off = CInt z /\ validb E b off = true).
  all: try (inversion Hz as [| ? ? ? ? Hrd | | | | | | | | |]; subst;
            pose proof (rs_loc _ _ _ _ Hr) as [Hlx _]; rewrite Hl in Hlx; inversion Hlx; subst;
            inversion Hrd; subst; [congruence | split; assumption]).
  all: try (destruct (ceval_mem_inv _ _ _ _ _ _ Hz) as [b0 [Hpb Hrd]];
            pose proof (rs_loc _ _ _ _ Hr) as [Hlm _];
            assert (Hbv : validb E b0 off = true) by (inversion Hrd; assumption);
            specialize (Hlm b0 Hpb Hbv); rewrite Hl in Hlm; destruct Hlm as [-> | []];
            inversion Hrd; subst; [congruence | split; assumption]).
  all: destruct Hcell as [Hm Hv].
  all: split; [apply astore_wf; [exact HS | exact (rs_wf _ _ _ _ Hr)] |].
  all: intros b1 o1 Hv1 Hvol1; unfold astore;
       destruct (Z.eqb_spec b1 b) as [-> | Hne]; destruct (Z.eqb_spec o1 off) as [-> | Hne'];
       simpl; try (apply HM; assumption).
  all: rewrite Hm; exists (vr_value r); split; [reflexivity | exact (rs_value _ _ _ _ Hr z Hz)].
Qed.

Theorem update_sound : forall E M V S,
  vsound E M V -> wf_amem S -> gamma_mem E S M ->
  wf_amem (update E V S) /\ gamma_mem E (update E V S) M.
Proof.
  intros E M V S HV HS HM. induction V as [| [e r] V IH]; simpl; [auto |].
  assert (HV' : vsound E M V) by (intros e' r' Hin; apply HV; right; exact Hin).
  destruct (IH HV') as [W G].
  apply write_back_sound; [apply HV; left; reflexivity | exact W | exact G].
Qed.

(** ========================================================================= *)
(** Section 6: [Evaluation.reduce] and the [assume] transfer                  *)
(** ========================================================================= *)

(** [normalize_condition e (not positive)]: [e == 0] for the positive branch,
    [e != 0] for the negative one; the result is reduced to [0]. *)
Definition cond_expr (e : expr) (positive : bool) : expr :=
  EBinop (BCmp (if positive then IvalSpec.Eq else IvalSpec.Ne)) e (EConst 0 (ekind e)) k_int.

Definition reduce (E : venv) (S : amem) (e : expr) (positive : bool)
  : IvalSpec.or_bottom amem * list alarm :=
  let c := cond_expr e positive in
  let '(V, r) := fwd E S [] c in
  match fr_val r with
  | IvalSpec.Bottom => (IvalSpec.Bottom, fr_alarms r)
  | IvalSpec.Value _ =>
    match bwd E S V c (Some (singleton 0)) with
    | IvalSpec.Bottom => (IvalSpec.Bottom, fr_alarms r)
    | IvalSpec.Value V' => (IvalSpec.Value (update E V' S), fr_alarms r)
    end
  end.

Lemma wf_expr_kind : forall e, wf_expr e -> wf_ik (ekind e).
Proof. intros [] H; simpl in *; tauto. Qed.

Lemma k_int_wf : wf_ik k_int.
Proof. unfold wf_ik, k_int; simpl; lia. Qed.

Definition truthy (positive : bool) (z : Z) : Prop :=
  if positive then z <> 0 else z = 0.

Lemma cond_expr_run : forall E M e positive z,
  ceval E M e (RVal z) -> truthy positive z -> ceval E M (cond_expr e positive) (RVal 0).
Proof.
  intros E M e positive z Hz Ht. unfold cond_expr.
  replace (RVal 0) with (sem_binop (BCmp (if positive then IvalSpec.Eq else IvalSpec.Ne))
                                   k_int z 0).
  - apply CE_binop; [exact Hz | constructor].
  - simpl. unfold truthy in Ht. destruct positive; simpl.
    + rewrite (proj2 (Z.eqb_neq z 0) Ht). reflexivity.
    + subst. reflexivity.
Qed.

(** No concrete state where the guard holds is dropped by [assume]. *)
Theorem reduce_sound : forall E S M e positive z,
  wf_amem S -> gamma_mem E S M -> wf_expr e ->
  ceval E M e (RVal z) -> truthy positive z ->
  exists S', fst (reduce E S e positive) = IvalSpec.Value S' /\ wf_amem S' /\ gamma_mem E S' M.
Proof.
  intros E S M e positive z HS HM Hwf Hz Ht. unfold reduce.
  set (c := cond_expr e positive).
  assert (Hwc : wf_expr c).
  { unfold c, cond_expr. simpl. split; [exact k_int_wf |].
    split; [exact Hwf | exact (wf_expr_kind e Hwf)]. }
  pose proof (cond_expr_run E M e positive z Hz Ht) as Hc. fold c in Hc.
  pose proof (fwd_sound E S M c [] HS HM Hwc (vsound_nil E M)) as [_ [_ Hval]].
  destruct (fwd E S [] c) as [V r]. simpl in Hval.
  destruct (Hval 0 Hc) as [HV [v [rc [Hv _]]]]. rewrite Hv.
  destruct (bwd_sound E S M c V (Some (singleton 0)) 0 HS HM Hwc HV Hc) as [V' [Hb HV']].
  { intros t Ht0. inversion Ht0; subst. split; [apply singleton_sound | apply singleton_wf]. }
  rewrite Hb. destruct (update_sound E M V' S HV' HS HM) as [W G].
  exists (update E V' S). simpl. auto.
Qed.

(** An undefined evaluation of the guard emits an alarm. *)
Theorem reduce_alarms : forall E S M e positive a,
  wf_amem S -> gamma_mem E S M -> wf_expr e ->
  ceval E M e (RUB a) -> snd (reduce E S e positive) <> [].
Proof.
  intros E S M e positive a HS HM Hwf Ha. unfold reduce.
  set (c := cond_expr e positive).
  assert (Hwc : wf_expr c).
  { unfold c, cond_expr. simpl. split; [exact k_int_wf |].
    split; [exact Hwf | exact (wf_expr_kind e Hwf)]. }
  pose proof (fwd_sound E S M c [] HS HM Hwc (vsound_nil E M)) as [_ [Hal _]].
  assert (Hc : ceval E M c (RUB a)) by (unfold c, cond_expr; apply CE_binop_ub1; exact Ha).
  specialize (Hal a Hc).
  destruct (fwd E S [] c) as [V r]. simpl in Hal.
  destruct (fr_val r); [exact Hal |].
  destruct (bwd E S V c (Some (singleton 0))); exact Hal.
Qed.
