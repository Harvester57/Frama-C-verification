(** * ForwardEval: the cached forward evaluation of [evaluation.ml].

    [fwd] mirrors [root_forward_eval] / [coop_forward_eval] /
    [internal_forward_eval] / [eval_lval] of Frama-C 34.0~beta
    [engine/evaluation.ml] (lines 830-1167):
    - a cache hit returns the stored value, alarms and volatile flag
      (lines 832-838);
    - constants are [Dull] (line 913); lvalues are [Reduced] exactly when the
      read emits an alarm (lines 1162-1163); other nodes are [Created],
      because the Cvalue domain answers [top] for them (lines 896-898, and
      [Cvalue_queries.extract_expr], [domains/cvalue/cvalue_queries.ml]
      lines 26-27);
    - the volatile flag is the disjunction of the flags of the operands and
      of the location (lines 941-986, 1149);
    - signed overflows emit an alarm and truncate the result to the range of
      its kind; unsigned arithmetic wraps ([handle_overflow], lines 464-479);
    - a possible division by zero emits an alarm and reduces the divisor to
      its non-zero part ([assume_valid_div], lines 552-570), through
      [reduce_expr_recording], which skips volatile records;
    - a memory read through a pointer reduces the location to its valid part
      and the pointer value with it ([reduced_lval_to_loc], lines
      1048-1060), and emits an initialization alarm when a candidate cell
      may be indeterminate ([assume_valid_value]).

    The main theorem [fwd_sound] states, for every concrete state of the
    abstract memory and every sound cache:
    - alarm soundness: an undefined run makes the evaluation emit an alarm;
    - value soundness: a defined run is in the result, and the new cache is
      sound (every record holds every defined run of its expression, is
      deterministic when not volatile, and was evaluated on the path). *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice IvalArith IvalBackward.
From EngineVerified Require EngineTypes.
From EvalTransferVerified Require Import ValuationTypes.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: abstract operators                                             *)
(** ========================================================================= *)

Definition singleton (z : Z) : itv := IvalSpec.inject_singleton z.
Definition zero_one : itv := IvalSpec.inject_range (Some 0) (Some 1).

Lemma singleton_wf : forall z, IvalSpec.wf (singleton z).
Proof. intros z. apply IvalSpec.inject_singleton_wf. Qed.

Lemma singleton_sound : forall z, IvalSpec.gamma (singleton z) z.
Proof. intros z. apply IvalSpec.inject_singleton_sound. reflexivity. Qed.

Lemma singleton_inv : forall z x, IvalSpec.gamma (singleton z) x -> x = z.
Proof. intros z x H. apply IvalSpec.inject_singleton_sound in H. exact H. Qed.

Lemma zero_one_wf : IvalSpec.wf zero_one.
Proof. apply IvalSpec.inject_range_wf. lia. Qed.

Lemma zero_one_sound : forall x, 0 <= x <= 1 -> IvalSpec.gamma zero_one x.
Proof. intros x Hx. apply IvalSpec.inject_range_sound. simpl. lia. Qed.

Lemma mem_gamma : forall z t, IvalSpec.gamma t z -> IvalSpec.mem z t = true.
Proof. intros z t H. apply IvalSpec.mem_iff. exact H. Qed.

Lemma mem_false : forall z t, IvalSpec.mem z t = false -> ~ IvalSpec.gamma t z.
Proof. intros z t H Hg. apply mem_gamma in Hg. congruence. Qed.

Local Arguments join_opt : simpl never.

(** [handle_overflow]: signed results are checked against the range of their
    kind (alarm and truncation); unsigned results wrap. *)
Definition handle_overflow (k : ikind) (v : itv) : IvalSpec.or_bottom itv * list alarm :=
  if ik_signed k then
    if IvalSpec.is_included v (range_itv k) then (IvalSpec.Value v, [])
    else (IvalLattice.narrow v (range_itv k), [a_ovf])
  else (IvalSpec.Value (IvalArith.cast (ik_size k) false v), []).

Definition lnot_itv (v : itv) : itv :=
  if negb (IvalSpec.mem 0 v) then singleton 0
  else if IvalSpec.is_included v (singleton 0) then singleton 1
  else zero_one.

Definition cmp_itv (r : IvalSpec.relation) (v1 v2 : itv) : itv :=
  match IvalBackward.forward_comp r v1 v2 with
  | IvalSpec.True => singleton 1
  | IvalSpec.False => singleton 0
  | IvalSpec.Unknown => zero_one
  end.

Definition unop_abs (op : unop) (k : ikind) (v : itv) : IvalSpec.or_bottom itv * list alarm :=
  match op with
  | UNeg => handle_overflow k (IvalArith.neg v)
  | UBNot => (IvalSpec.Value (range_itv k), [])
  | ULNot => (IvalSpec.Value (lnot_itv v), [])
  end.

(** Alarms of a division or remainder: division by zero, and the signed
    overflow of [min / -1] (or of an operand outside its kind). *)
Definition div_alarms (k : ikind) (v1 v2 : itv) : list alarm :=
  (if IvalSpec.mem 0 v2 then [a_div0] else []) ++
  (if ik_signed k &&
      negb (IvalSpec.is_included v1 (range_itv k) &&
            (negb (IvalSpec.mem (ik_min k) v1) || negb (IvalSpec.mem (-1) v2)))
   then [a_ovf] else []).

Definition binop_abs (op : binop) (k : ikind) (v1 v2 : itv) : IvalSpec.or_bottom itv * list alarm :=
  match op with
  | BAdd => handle_overflow k (IvalArith.add v1 v2)
  | BSub => handle_overflow k (IvalArith.sub v1 v2)
  | BMul => handle_overflow k (IvalArith.mul v1 v2)
  | BDiv | BMod => (IvalSpec.Value (range_itv k), div_alarms k v1 v2)
  | BCmp r => (IvalSpec.Value (cmp_itv r v1 v2), [])
  end.

Definition cast_abs (k : ikind) (v : itv) : itv := IvalArith.cast (ik_size k) (ik_signed k) v.

(** ========================================================================= *)
(** Section 2: soundness of the operators                                     *)
(** ========================================================================= *)

Definition obot_sound (ov : IvalSpec.or_bottom itv) (z : Z) : Prop :=
  exists t, ov = IvalSpec.Value t /\ IvalSpec.gamma t z.

Definition obot_wf (ov : IvalSpec.or_bottom itv) : Prop :=
  forall t, ov = IvalSpec.Value t -> IvalSpec.wf t.

Lemma handle_overflow_wf : forall k v, wf_ik k -> IvalSpec.wf v -> obot_wf (fst (handle_overflow k v)).
Proof.
  intros k v Hk Hv t Ht. unfold handle_overflow in Ht.
  destruct (ik_signed k).
  - destruct (IvalSpec.is_included v (range_itv k)); simpl in Ht.
    + inversion Ht; subst; exact Hv.
    + eapply IvalLattice.narrow_wf; [exact Hv | apply range_itv_wf; exact Hk | exact Ht].
  - simpl in Ht. inversion Ht; subst. apply IvalArith.cast_wf; [exact Hk | exact Hv].
Qed.

Lemma handle_overflow_sound : forall k v r,
  wf_ik k -> IvalSpec.wf v -> IvalSpec.gamma v r ->
  (forall a, arith k r = RUB a -> snd (handle_overflow k v) <> []) /\
  (forall z, arith k r = RVal z -> obot_sound (fst (handle_overflow k v)) z).
Proof.
  intros k v r Hk Hv Hr. unfold arith, handle_overflow.
  destruct (ik_signed k) eqn:Hs.
  - destruct (in_rangeb k r) eqn:Hin.
    + split; [intros a Ha; discriminate |].
      intros z Hz. inversion Hz; subst.
      apply in_rangeb_spec in Hin.
      destruct (IvalSpec.is_included v (range_itv k)) eqn:Hinc; simpl.
      * exists v. split; auto.
      * destruct (IvalLattice.narrow_sound v (range_itv k) Hv (range_itv_wf k Hk) z Hr
                    (range_itv_sound k z Hin)) as [t [Ht Hz']].
        exists t. split; auto.
    + split; [| intros z Hz; discriminate].
      intros a _. destruct (IvalSpec.is_included v (range_itv k)) eqn:Hinc; simpl; [| discriminate].
      exfalso.
      pose proof (IvalSpec.is_included_sound v (range_itv k) Hv (range_itv_wf k Hk) Hinc r Hr) as H.
      apply range_itv_inv, in_rangeb_spec in H. congruence.
  - split; [intros a Ha; discriminate |].
    intros z Hz. inversion Hz; subst. simpl.
    eexists. split; [reflexivity |]. unfold wrap. rewrite Hs.
    apply IvalArith.cast_sound; [exact Hk | exact Hv | exact Hr].
Qed.

Lemma lnot_itv_wf : forall v, IvalSpec.wf (lnot_itv v).
Proof.
  intros v. unfold lnot_itv.
  destruct (negb (IvalSpec.mem 0 v)); [apply singleton_wf |].
  destruct (IvalSpec.is_included v (singleton 0)); [apply singleton_wf | apply zero_one_wf].
Qed.

Lemma lnot_itv_sound : forall v z, IvalSpec.wf v -> IvalSpec.gamma v z ->
  IvalSpec.gamma (lnot_itv v) (if Z.eqb z 0 then 1 else 0).
Proof.
  intros v z Hv Hz. unfold lnot_itv.
  destruct (IvalSpec.mem 0 v) eqn:Hm; simpl.
  - destruct (IvalSpec.is_included v (singleton 0)) eqn:Hinc.
    + pose proof (IvalSpec.is_included_sound v (singleton 0) Hv (singleton_wf 0) Hinc z Hz) as H.
      apply singleton_inv in H. subst. simpl. apply singleton_sound.
    + apply zero_one_sound. destruct (Z.eqb z 0); lia.
  - destruct (Z.eqb_spec z 0) as [-> | Hne].
    + exfalso. apply (mem_false 0 v Hm). exact Hz.
    + apply singleton_sound.
Qed.

Lemma cmp_itv_wf : forall r v1 v2, IvalSpec.wf (cmp_itv r v1 v2).
Proof.
  intros r v1 v2. unfold cmp_itv.
  destruct (IvalBackward.forward_comp r v1 v2); first [apply singleton_wf | apply zero_one_wf].
Qed.

Lemma cmp_itv_sound : forall r v1 v2 z1 z2,
  IvalSpec.wf v1 -> IvalSpec.wf v2 -> IvalSpec.gamma v1 z1 -> IvalSpec.gamma v2 z2 ->
  IvalSpec.gamma (cmp_itv r v1 v2) (if eval_relb r z1 z2 then 1 else 0).
Proof.
  intros r v1 v2 z1 z2 H1 H2 Hz1 Hz2. unfold cmp_itv.
  destruct (IvalBackward.forward_comp_sound r v1 v2 H1 H2 z1 z2 Hz1 Hz2) as [Ht Hf].
  destruct (IvalBackward.forward_comp r v1 v2).
  - rewrite (proj2 (eval_relb_spec r z1 z2) (Ht eq_refl)). apply singleton_sound.
  - destruct (eval_relb r z1 z2) eqn:He.
    + exfalso. apply (Hf eq_refl). apply eval_relb_spec. exact He.
    + apply singleton_sound.
  - apply zero_one_sound. destruct (eval_relb r z1 z2); lia.
Qed.

Lemma unop_abs_wf : forall op k v, wf_ik k -> IvalSpec.wf v -> obot_wf (fst (unop_abs op k v)).
Proof.
  intros op k v Hk Hv t Ht. destruct op; simpl in Ht.
  - eapply handle_overflow_wf; [exact Hk | apply IvalArith.neg_wf; exact Hv | exact Ht].
  - inversion Ht; subst. apply range_itv_wf; exact Hk.
  - inversion Ht; subst. apply lnot_itv_wf.
Qed.

Lemma unop_abs_sound : forall op k v z,
  wf_ik k -> IvalSpec.wf v -> IvalSpec.gamma v z ->
  (forall a, sem_unop op k z = RUB a -> snd (unop_abs op k v) <> []) /\
  (forall z', sem_unop op k z = RVal z' -> obot_sound (fst (unop_abs op k v)) z').
Proof.
  intros op k v z Hk Hv Hz. destruct op; simpl.
  - apply handle_overflow_sound; [exact Hk | apply IvalArith.neg_wf; exact Hv |].
    apply IvalArith.neg_sound; [exact Hv | exact Hz].
  - split; [intros a Ha; discriminate |]. intros z' Hz'. inversion Hz'; subst.
    eexists; split; [reflexivity |]. apply range_itv_sound, wrap_in_range; exact Hk.
  - split; [intros a Ha; discriminate |]. intros z' Hz'. inversion Hz'; subst.
    eexists; split; [reflexivity |]. apply lnot_itv_sound; auto.
Qed.

Lemma quot_in_range : forall k z1 z2,
  wf_ik k -> ik_signed k = true -> in_range k z1 -> z2 <> 0 ->
  (z1 <> ik_min k \/ z2 <> -1) -> in_range k (Z.quot z1 z2).
Proof.
  intros [s sg] z1 z2 Hk Hs Hr Hz2 Hc. unfold wf_ik in Hk; simpl in *. subst sg.
  unfold in_range, ik_min, ik_max in *; simpl in *.
  set (m := 2 ^ (s - 1)) in *.
  assert (Hm : 0 < m) by (apply Z.pow_pos_nonneg; lia).
  destruct (Z.eq_dec z2 1) as [-> | H1].
  - rewrite Z.quot_1_r. lia.
  - destruct (Z.eq_dec z2 (-1)) as [-> | H2].
    + replace (-1) with (- (1)) by reflexivity. rewrite Z.quot_opp_r by lia.
      rewrite Z.quot_1_r. destruct Hc as [Hc | Hc]; [lia | congruence].
    + assert (Habs : 2 <= Z.abs z2) by lia.
      assert (Hq : Z.abs (Z.quot z1 z2) < m).
      { rewrite <- Z.quot_abs by lia.
        rewrite Z.quot_div_nonneg by lia.
        apply Z.div_lt_upper_bound; [lia |].
        assert (Z.abs z1 <= m) by lia. nia. }
      lia.
Qed.

Lemma rem_in_range : forall k z1 z2,
  wf_ik k -> ik_signed k = true -> in_range k z1 -> z2 <> 0 -> in_range k (Z.rem z1 z2).
Proof.
  intros [s sg] z1 z2 Hk Hs Hr Hz2. unfold wf_ik in Hk; simpl in *. subst sg.
  unfold in_range, ik_min, ik_max in *; simpl in *.
  assert (Hb : Z.abs (Z.rem z1 z2) <= Z.abs z1).
  { rewrite <- Z.rem_abs by lia. apply Z.rem_le; lia. }
  assert (Hsg : 0 <= z1 -> 0 <= Z.rem z1 z2) by (intros; apply Z.rem_nonneg; lia).
  assert (Hsg' : z1 <= 0 -> Z.rem z1 z2 <= 0) by (intros; apply Z.rem_nonpos; lia).
  destruct (Z.le_gt_cases 0 z1); [specialize (Hsg H) | specialize (Hsg' ltac:(lia))]; lia.
Qed.

Lemma div_alarms_sound : forall op k v1 v2 z1 z2 a,
  wf_ik k -> IvalSpec.wf v1 -> IvalSpec.wf v2 ->
  IvalSpec.gamma v1 z1 -> IvalSpec.gamma v2 z2 ->
  (op = BDiv \/ op = BMod) -> sem_binop op k z1 z2 = RUB a -> div_alarms k v1 v2 <> [].
Proof.
  intros op k v1 v2 z1 z2 a Hk H1 H2 Hz1 Hz2 Hop Hsem. unfold div_alarms.
  destruct (IvalSpec.mem 0 v2) eqn:Hm0; [discriminate |].
  assert (Hnz : z2 <> 0) by (intros ->; apply (mem_false 0 v2 Hm0); exact Hz2).
  simpl.
  destruct (ik_signed k && _) eqn:Hc; [discriminate | exfalso].
  assert (Hq : ik_signed k = true -> in_range k (Z.quot z1 z2) /\ in_range k z1).
  { intros Hs. rewrite Hs in Hc. simpl in Hc. apply negb_false_iff, andb_true_iff in Hc.
    destruct Hc as [Hinc Hor].
    pose proof (IvalSpec.is_included_sound v1 (range_itv k) H1 (range_itv_wf k Hk) Hinc z1 Hz1)
      as Hz1r. apply range_itv_inv in Hz1r.
    split; [| exact Hz1r].
    apply quot_in_range; auto.
    apply orb_true_iff in Hor. destruct Hor as [Hm | Hm]; apply negb_true_iff in Hm.
    - left. intros ->. apply (mem_false _ _ Hm). exact Hz1.
    - right. intros ->. apply (mem_false _ _ Hm). exact Hz2. }
  apply Z.eqb_neq in Hnz.
  destruct Hop as [-> | ->]; simpl in Hsem; rewrite Hnz in Hsem; unfold arith in Hsem.
  - destruct (ik_signed k) eqn:Hs; [| discriminate].
    destruct (Hq eq_refl) as [Hqr _]. apply in_rangeb_spec in Hqr. rewrite Hqr in Hsem. discriminate.
  - destruct (ik_signed k) eqn:Hs; [| discriminate].
    destruct (Hq eq_refl) as [Hqr Hz1r]. apply in_rangeb_spec in Hqr. rewrite Hqr in Hsem.
    apply Z.eqb_neq in Hnz.
    pose proof (rem_in_range k z1 z2 Hk Hs Hz1r Hnz) as Hrr. apply in_rangeb_spec in Hrr.
    rewrite Hrr in Hsem. discriminate.
Qed.

Lemma div_value_sound : forall op k z1 z2 z,
  wf_ik k -> (op = BDiv \/ op = BMod) -> sem_binop op k z1 z2 = RVal z ->
  IvalSpec.gamma (range_itv k) z.
Proof.
  intros op k z1 z2 z Hk Hop Hsem. apply range_itv_sound.
  assert (Ha : forall r, arith k r = RVal z -> in_range k z).
  { intros r Hr. unfold arith in Hr. destruct (ik_signed k).
    - destruct (in_rangeb k r) eqn:Hin; [| discriminate]. inversion Hr; subst.
      apply in_rangeb_spec; exact Hin.
    - inversion Hr; subst. apply wrap_in_range; exact Hk. }
  destruct Hop as [-> | ->]; simpl in Hsem; destruct (Z.eqb z2 0); try discriminate.
  - eapply Ha; exact Hsem.
  - destruct (arith k (Z.quot z1 z2)); [eapply Ha; exact Hsem | discriminate].
Qed.

Lemma binop_abs_wf : forall op k v1 v2,
  wf_ik k -> IvalSpec.wf v1 -> IvalSpec.wf v2 -> obot_wf (fst (binop_abs op k v1 v2)).
Proof.
  intros op k v1 v2 Hk H1 H2 t Ht. destruct op; unfold binop_abs in Ht; cbn [fst] in Ht.
  - apply (handle_overflow_wf k (IvalArith.add v1 v2) Hk (IvalArith.add_wf v1 v2 H1 H2) t Ht).
  - apply (handle_overflow_wf k (IvalArith.sub v1 v2) Hk (IvalArith.sub_wf v1 v2 H1 H2) t Ht).
  - apply (handle_overflow_wf k (IvalArith.mul v1 v2) Hk (IvalArith.mul_wf v1 v2 H1 H2) t Ht).
  - inversion Ht; subst. apply range_itv_wf; exact Hk.
  - inversion Ht; subst. apply range_itv_wf; exact Hk.
  - inversion Ht; subst. apply cmp_itv_wf.
Qed.

Lemma binop_abs_sound : forall op k v1 v2 z1 z2,
  wf_ik k -> IvalSpec.wf v1 -> IvalSpec.wf v2 ->
  IvalSpec.gamma v1 z1 -> IvalSpec.gamma v2 z2 ->
  (forall a, sem_binop op k z1 z2 = RUB a -> snd (binop_abs op k v1 v2) <> []) /\
  (forall z, sem_binop op k z1 z2 = RVal z -> obot_sound (fst (binop_abs op k v1 v2)) z).
Proof.
  intros op k v1 v2 z1 z2 Hk H1 H2 Hz1 Hz2. destruct op.
  - apply handle_overflow_sound; [exact Hk | apply IvalArith.add_wf; auto |].
    apply IvalArith.add_sound; auto.
  - apply handle_overflow_sound; [exact Hk | apply IvalArith.sub_wf; auto |].
    apply IvalArith.sub_sound; auto.
  - apply handle_overflow_sound; [exact Hk | apply IvalArith.mul_wf; auto |].
    apply IvalArith.mul_sound; auto.
  - split.
    + intros a Ha. exact (div_alarms_sound BDiv k v1 v2 z1 z2 a Hk H1 H2 Hz1 Hz2 (or_introl eq_refl) Ha).
    + intros z Hz. eexists; split; [reflexivity |]. exact (div_value_sound BDiv k z1 z2 z Hk (or_introl eq_refl) Hz).
  - split.
    + intros a Ha. exact (div_alarms_sound BMod k v1 v2 z1 z2 a Hk H1 H2 Hz1 Hz2 (or_intror eq_refl) Ha).
    + intros z Hz. eexists; split; [reflexivity |]. exact (div_value_sound BMod k z1 z2 z Hk (or_intror eq_refl) Hz).
  - split; [intros a Ha; discriminate |]. intros z Hz. simpl in Hz. inversion Hz; subst.
    eexists; split; [reflexivity |]. apply cmp_itv_sound; auto.
Qed.

Lemma cast_abs_wf : forall k v, wf_ik k -> IvalSpec.wf v -> IvalSpec.wf (cast_abs k v).
Proof. intros k v Hk Hv. apply IvalArith.cast_wf; auto. Qed.

Lemma cast_abs_sound : forall k v z,
  wf_ik k -> IvalSpec.wf v -> IvalSpec.gamma v z -> IvalSpec.gamma (cast_abs k v) (wrap k z).
Proof. intros k v z Hk Hv Hz. apply IvalArith.cast_sound; auto. Qed.

(** ========================================================================= *)
(** Section 3: locations                                                      *)
(** ========================================================================= *)

Fixpoint zrange (lo : Z) (n : nat) : list Z :=
  match n with
  | O => []
  | S n' => lo :: zrange (lo + 1) n'
  end.

Lemma zrange_in : forall n lo z, lo <= z < lo + Z.of_nat n -> In z (zrange lo n).
Proof.
  induction n as [| n IH]; simpl; intros lo z Hz; [lia |].
  destruct (Z.eq_dec z lo) as [-> | Hne]; [left; reflexivity | right; apply IH; lia].
Qed.

(** The members of a small bounded value, if it has at most [1024]
    elements in its hull. *)
Definition enum_itv (t : itv) : option (list Z) :=
  match IvalSpec.min t, IvalSpec.max t with
  | Some lo, Some hi =>
    if (hi - lo <=? 1024) && (lo <=? hi)
    then Some (filter (fun z => IvalSpec.mem z t) (zrange lo (Z.to_nat (hi - lo + 1))))
    else None
  | _, _ => None
  end.

Lemma enum_itv_sound : forall t l z, enum_itv t = Some l -> IvalSpec.gamma t z -> In z l.
Proof.
  intros t l z. unfold enum_itv.
  destruct (IvalSpec.min t) as [lo|] eqn:Hlo; [| discriminate].
  destruct (IvalSpec.max t) as [hi|] eqn:Hhi; [| discriminate].
  destruct ((hi - lo <=? 1024) && (lo <=? hi)) eqn:Hc; [| discriminate].
  intros H Hz. inversion H; subst. apply filter_In. split; [| apply mem_gamma; exact Hz].
  destruct Hz as [Hzl [Hzh _]]. rewrite Hlo in Hzl. rewrite Hhi in Hzh. simpl in *.
  apply andb_true_iff in Hc. destruct Hc as [_ Hc]. apply Z.leb_le in Hc.
  apply zrange_in. rewrite Z2Nat.id by lia. lia.
Qed.

(** The candidate bases of a location [*p + off] where [p] has value [pv]:
    the valid bases of the value, and whether an invalid address is
    possible ([Loc.assume_valid_location]). *)
Definition candidates (E : venv) (pv : itv) (off : Z) : list Z * bool :=
  match enum_itv pv with
  | Some l => (filter (fun b => validb E b off) l, existsb (fun b => negb (validb E b off)) l)
  | None => (filter (fun b => IvalSpec.mem b pv && validb E b off) (map fst E), true)
  end.

Lemma vlookup_in : forall E b vi, vlookup E b = Some vi -> In b (map fst E).
Proof.
  induction E as [| [y w] E IH]; simpl; intros b vi H; [discriminate |].
  destruct (Z.eqb_spec b y) as [-> | Hne]; [left; reflexivity | right; eapply IH; eauto].
Qed.

Lemma validb_in : forall E b off, validb E b off = true -> In b (map fst E).
Proof.
  intros E b off. unfold validb. destruct (vlookup E b) as [vi|] eqn:H; [| discriminate].
  intros _. eapply vlookup_in; eauto.
Qed.

Lemma candidates_valid : forall E pv off b,
  IvalSpec.gamma pv b -> validb E b off = true -> In b (fst (candidates E pv off)).
Proof.
  intros E pv off b Hb Hv. unfold candidates.
  destruct (enum_itv pv) as [l|] eqn:He; simpl.
  - apply filter_In. split; [eapply enum_itv_sound; eauto | exact Hv].
  - apply filter_In. split; [eapply validb_in; eauto |].
    rewrite (mem_gamma _ _ Hb), Hv. reflexivity.
Qed.

Lemma candidates_invalid : forall E pv off b,
  IvalSpec.gamma pv b -> validb E b off = false -> snd (candidates E pv off) = true.
Proof.
  intros E pv off b Hb Hv. unfold candidates.
  destruct (enum_itv pv) as [l|] eqn:He; simpl; [| reflexivity].
  apply existsb_exists. exists b. split; [eapply enum_itv_sound; eauto | rewrite Hv; reflexivity].
Qed.

Lemma candidates_in_valid : forall E pv off b,
  In b (fst (candidates E pv off)) -> validb E b off = true /\ IvalSpec.gamma pv b.
Proof.
  intros E pv off b. unfold candidates.
  destruct (enum_itv pv) as [l|] eqn:He; simpl; intros H; apply filter_In in H; destruct H as [Hl Hv].
  - split; [exact Hv |].
    unfold enum_itv in He.
    destruct (IvalSpec.min pv), (IvalSpec.max pv); try discriminate.
    destruct (_ && _); [| discriminate]. inversion He; subst.
    apply filter_In in Hl. destruct Hl as [_ Hm]. apply IvalSpec.mem_iff; exact Hm.
  - apply andb_true_iff in Hv. destruct Hv as [Hm Hv]. split; [exact Hv |].
    apply IvalSpec.mem_iff; exact Hm.
Qed.

(** The hull of a non-empty list of bases. *)
Definition hull (bs : list Z) : itv :=
  match bs with
  | [] => IvalSpec.top
  | b :: r => fold_left (fun acc x => IvalLattice.join acc (singleton x)) r (singleton b)
  end.

Lemma hull_fold_wf : forall r acc, IvalSpec.wf acc ->
  IvalSpec.wf (fold_left (fun acc x => IvalLattice.join acc (singleton x)) r acc).
Proof.
  induction r as [| x r IH]; simpl; intros acc H; auto.
  apply IH. apply IvalLattice.join_wf; [exact H | apply singleton_wf].
Qed.

Lemma hull_fold_sound : forall r acc z, IvalSpec.wf acc ->
  (IvalSpec.gamma acc z \/ In z r) ->
  IvalSpec.gamma (fold_left (fun acc x => IvalLattice.join acc (singleton x)) r acc) z.
Proof.
  induction r as [| x r IH]; simpl; intros acc z H Hz.
  - destruct Hz as [Hz | []]; exact Hz.
  - apply IH; [apply IvalLattice.join_wf; [exact H | apply singleton_wf] |].
    destruct Hz as [Hz | [-> | Hz]].
    + left. apply IvalLattice.join_sound; [exact H | apply singleton_wf | left; exact Hz].
    + left. apply IvalLattice.join_sound; [exact H | apply singleton_wf | right; apply singleton_sound].
    + right; exact Hz.
Qed.

Lemma hull_wf : forall bs, IvalSpec.wf (hull bs).
Proof.
  intros [| b r]; simpl; [apply IvalSpec.top_wf | apply hull_fold_wf, singleton_wf].
Qed.

Lemma hull_sound : forall bs z, In z bs -> IvalSpec.gamma (hull bs) z.
Proof.
  intros [| b r] z H; simpl; [destruct H |].
  apply hull_fold_sound; [apply singleton_wf |].
  destruct H as [-> | H]; [left; apply singleton_sound | right; exact H].
Qed.

(** Reading the cells [(b, off)] of the candidate bases: the join of their
    values (the range of the kind for a volatile base, [make_volatile]),
    whether one may be indeterminate, whether one is volatile. *)
Fixpoint read_bases (E : venv) (S : amem) (bs : list Z) (off : Z) (k : ikind)
  : option itv * bool * bool :=
  match bs with
  | [] => (None, false, false)
  | b :: r =>
    let '(v, u, vo) := read_bases E S r off k in
    if is_volb E b then (join_opt (Some (range_itv k)) v, u, true)
    else (join_opt (ac_val (S b off)) v, ac_uninit (S b off) || u, vo)
  end.

Lemma join_opt_sound_l : forall t a z, IvalSpec.wf t -> wf_cell (mk_acell a false) ->
  IvalSpec.gamma t z -> exists t', join_opt (Some t) a = Some t' /\ IvalSpec.gamma t' z.
Proof.
  intros t [x|] z Ht Ha Hz; simpl; eexists; split; try reflexivity; auto.
  apply IvalLattice.join_sound; auto.
Qed.

Lemma join_opt_sound_r : forall a t z, wf_cell (mk_acell a false) -> IvalSpec.wf t ->
  IvalSpec.gamma t z -> exists t', join_opt a (Some t) = Some t' /\ IvalSpec.gamma t' z.
Proof.
  intros [x|] t z Ha Ht Hz; unfold join_opt; eexists; split; try reflexivity; auto.
  apply IvalLattice.join_sound; auto.
Qed.

Lemma read_bases_wf : forall E S bs off k, wf_amem S -> wf_ik k ->
  wf_cell (mk_acell (fst (fst (read_bases E S bs off k))) false).
Proof.
  intros E S bs off k HS Hk. induction bs as [| b r IH]; simpl; [exact I |].
  destruct (read_bases E S r off k) as [[v u] vo]. simpl in IH.
  destruct (is_volb E b); simpl.
  - apply join_opt_wf; [apply range_itv_wf; exact Hk | exact IH].
  - apply join_opt_wf; [exact (HS b off) | exact IH].
Qed.

Lemma read_bases_sound : forall E S M bs off k b z,
  wf_amem S -> wf_ik k -> gamma_mem E S M -> In b bs ->
  cread E M b off k (RVal z) ->
  exists t, fst (fst (read_bases E S bs off k)) = Some t /\ IvalSpec.gamma t z.
Proof.
  intros E S M bs off k b z HS Hk HM. induction bs as [| b' r IH]; simpl; intros Hin Hr;
    [destruct Hin |].
  pose proof (read_bases_wf E S r off k HS Hk) as Hwr.
  destruct (read_bases E S r off k) as [[v u] vo] eqn:Hrb. simpl in *.
  destruct Hin as [-> | Hin].
  - inversion Hr as [| z0 Hv Hvol Hrg | z0 Hv Hvol Hm |]; subst.
    + rewrite Hvol. apply join_opt_sound_l; [apply range_itv_wf; exact Hk | exact Hwr |].
      apply range_itv_sound; exact Hrg.
    + rewrite Hvol. pose proof (HM b off Hv Hvol) as Hc. rewrite Hm in Hc.
      destruct Hc as [t [Ht Hz]]. rewrite Ht.
      pose proof (HS b off) as W. unfold wf_cell in W. rewrite Ht in W.
      apply join_opt_sound_l; [exact W | exact Hwr | exact Hz].
  - destruct (IH Hin Hr) as [t [Ht Hz]]. subst v.
    destruct (is_volb E b'); simpl.
    + apply join_opt_sound_r; [apply range_itv_wf; exact Hk | | exact Hz].
      exact Hwr.
    + apply join_opt_sound_r; [exact (HS b' off) | | exact Hz].
      exact Hwr.
Qed.

Lemma read_bases_uninit : forall E S M bs off k b,
  gamma_mem E S M -> In b bs -> cread E M b off k (RUB a_init) ->
  snd (fst (read_bases E S bs off k)) = true.
Proof.
  intros E S M bs off k b HM. induction bs as [| b' r IH]; simpl; intros Hin Hr; [destruct Hin |].
  destruct (read_bases E S r off k) as [[v u] vo] eqn:Hrb. simpl in *.
  destruct Hin as [-> | Hin].
  - inversion Hr as [| | | Hv Hvol Hm]; subst. rewrite Hvol. simpl.
    pose proof (HM b off Hv Hvol) as Hc. rewrite Hm in Hc. simpl in Hc. rewrite Hc. reflexivity.
  - specialize (IH Hin Hr). destruct (is_volb E b'); simpl; [exact IH | rewrite IH; apply orb_true_r].
Qed.

Lemma read_bases_nonvol : forall E S bs off k b,
  snd (read_bases E S bs off k) = false -> In b bs -> is_volb E b = false.
Proof.
  intros E S bs off k b. induction bs as [| b' r IH]; simpl; intros H Hin; [destruct Hin |].
  destruct (read_bases E S r off k) as [[v u] vo] eqn:Hrb. simpl in *.
  destruct (is_volb E b') eqn:Hb'; simpl in H; [discriminate |].
  destruct Hin as [-> | Hin]; [exact Hb' | apply IH; auto].
Qed.

Lemma cread_det : forall E M b off k r1 r2,
  is_volb E b = false -> cread E M b off k r1 -> cread E M b off k r2 -> r1 = r2.
Proof.
  intros E M b off k r1 r2 Hv H1 H2.
  inversion H1; inversion H2; subst; congruence.
Qed.

(** ========================================================================= *)
(** Section 4: the forward evaluation                                         *)
(** ========================================================================= *)

Record fres : Type := mk_fres {
  fr_val : IvalSpec.or_bottom itv;
  fr_alarms : list alarm;
  fr_vol : bool
}.

(** Caching of a compound node ([Created]: the domain value was [top]). *)
Definition finish (V : valuation) (e : expr) (ov : IvalSpec.or_bottom itv)
    (al_pre al : list alarm) (vol : bool) : valuation * fres :=
  match ov with
  | IvalSpec.Bottom => (V, mk_fres IvalSpec.Bottom (al_pre ++ al) vol)
  | IvalSpec.Value v =>
    (vadd V e (mk_vr v Created vol (al_pre ++ al)
                     (match al with [] => Neither | _ => Forward end) []),
     mk_fres (IvalSpec.Value v) (al_pre ++ al) vol)
  end.

(** Caching of an lvalue read ([eval_lval]): [Reduced] when the read emits
    an initialization alarm. *)
Definition lval_result (V : valuation) (e : expr) (ov : option itv) (u vo : bool)
    (al_pre : list alarm) (bases : list Z) : valuation * fres :=
  let al := al_pre ++ (if u then [a_init] else []) in
  match ov with
  | None => (V, mk_fres IvalSpec.Bottom al vo)
  | Some v =>
    (vadd V e (mk_vr v (if u then Reduced else Unreduced) vo al
                     (if u then Forward else Neither) bases),
     mk_fres (IvalSpec.Value v) al vo)
  end.

Fixpoint fwd (E : venv) (S : amem) (V : valuation) (e : expr) {struct e} : valuation * fres :=
  match vfind V e with
  | Some r => (V, mk_fres (IvalSpec.Value (vr_value r)) (vr_alarms r) (vr_volatile r))
  | None =>
    match e with
    | EConst z k =>
      (vadd V e (mk_vr (singleton z) Dull false [] Neither []),
       mk_fres (IvalSpec.Value (singleton z)) [] false)
    | EVar x off k =>
      if validb E x off then
        let '(ov, u, vo) := read_bases E S [x] off k in
        lval_result V e ov u vo [] [x]
      else (V, mk_fres IvalSpec.Bottom [a_mem] false)
    | EMem p off k =>
      let '(V1, rp) := fwd E S V p in
      match fr_val rp with
      | IvalSpec.Bottom => (V1, rp)
      | IvalSpec.Value pv =>
        let '(bases, inv) := candidates E pv off in
        let am := if inv then [a_mem] else [] in
        match bases with
        | [] => (V1, mk_fres IvalSpec.Bottom (fr_alarms rp ++ am) (fr_vol rp))
        | _ :: _ =>
          let V2 :=
            if inv then
              match IvalLattice.narrow pv (hull bases) with
              | IvalSpec.Value t => vreduce V1 p Forward t
              | IvalSpec.Bottom => V1
              end
            else V1 in
          let '(ov, u, vo) := read_bases E S bases off k in
          lval_result V2 e ov u (fr_vol rp || vo) (fr_alarms rp ++ am) bases
        end
      end
    | EUnop op e1 k =>
      let '(V1, r1) := fwd E S V e1 in
      match fr_val r1 with
      | IvalSpec.Bottom => (V1, r1)
      | IvalSpec.Value v1 =>
        let '(ov, al) := unop_abs op k v1 in
        finish V1 e ov (fr_alarms r1) al (fr_vol r1)
      end
    | EBinop op e1 e2 k =>
      let '(V1, r1) := fwd E S V e1 in
      match fr_val r1 with
      | IvalSpec.Bottom => (V1, r1)
      | IvalSpec.Value v1 =>
        let '(V2, r2) := fwd E S V1 e2 in
        match fr_val r2 with
        | IvalSpec.Bottom => (V2, mk_fres IvalSpec.Bottom (fr_alarms r1 ++ fr_alarms r2)
                                         (fr_vol r1 || fr_vol r2))
        | IvalSpec.Value v2 =>
          let '(ov, al) := binop_abs op k v1 v2 in
          let vol := fr_vol r1 || fr_vol r2 in
          let al_pre := fr_alarms r1 ++ fr_alarms r2 in
          match op with
          | BDiv | BMod =>
            if IvalSpec.mem 0 v2 then
              match IvalBackward.diff_if_one v2 (singleton 0) with
              | IvalSpec.Bottom => (V2, mk_fres IvalSpec.Bottom (al_pre ++ al) vol)
              | IvalSpec.Value t2 => finish (vreduce V2 e2 Forward t2) e ov al_pre al vol
              end
            else finish V2 e ov al_pre al vol
          | _ => finish V2 e ov al_pre al vol
          end
        end
      end
    | ECast k e1 =>
      let '(V1, r1) := fwd E S V e1 in
      match fr_val r1 with
      | IvalSpec.Bottom => (V1, r1)
      | IvalSpec.Value v1 => finish V1 e (IvalSpec.Value (cast_abs k v1)) (fr_alarms r1) [] (fr_vol r1)
      end
    end
  end.

(** ========================================================================= *)
(** Section 5: soundness                                                      *)
(** ========================================================================= *)

(** The postcondition of [fwd]: the cache only grows; an undefined run
    emits an alarm; a defined run is in the (non-bottom) result, which is
    the value of the new record of the expression, and the new cache is
    sound. *)
Definition fwd_post (E : venv) (M : cmem) (V : valuation) (e : expr)
    (V' : valuation) (r : fres) : Prop :=
  (exists W, V' = W ++ V) /\
  (forall a, ceval E M e (RUB a) -> fr_alarms r <> []) /\
  (forall z, ceval E M e (RVal z) ->
     vsound E M V' /\
     exists v rc, fr_val r = IvalSpec.Value v /\ IvalSpec.gamma v z /\ IvalSpec.wf v /\
       vfind V' e = Some rc /\ vr_value rc = v /\ vr_volatile rc = fr_vol r /\
       (forall z', ceval E M e (RVal z') -> IvalSpec.gamma v z')).

Lemma app_ne_l : forall {A} (l1 l2 : list A), l1 <> [] -> l1 ++ l2 <> [].
Proof. intros A [| x l1] l2 H; [congruence | discriminate]. Qed.

Lemma app_ne_r : forall {A} (l1 l2 : list A), l2 <> [] -> l1 ++ l2 <> [].
Proof. intros A l1 [| x l2] H; [congruence |]. destruct l1; discriminate. Qed.

Lemma vreduce_grows : forall V e kind v, exists W, vreduce V e kind v = W ++ V.
Proof.
  intros V e kind v. unfold vreduce.
  destruct (vfind V e) as [r|]; [destruct (vr_volatile r) |];
    [exists [] | exists [(e, reduce_record r kind v)] | exists []]; reflexivity.
Qed.

Lemma vsound_grow_inv : forall E M V W, vsound E M (W ++ V) -> vsound E M V.
Proof. intros E M V W H e r Hin. apply H. apply in_or_app. right; exact Hin. Qed.

Lemma vfind_vreduce_vol : forall V e kind v e' rc,
  vfind (vreduce V e kind v) e' = Some rc ->
  exists rc0, vfind V e' = Some rc0 /\ vr_volatile rc = vr_volatile rc0 /\
    (e' <> e -> rc = rc0).
Proof.
  intros V e kind v e' rc. unfold vreduce.
  destruct (vfind V e) as [r|] eqn:Hf; [| intros H; exists rc; auto].
  destruct (vr_volatile r) eqn:Hv; [intros H; exists rc; auto |].
  unfold vadd; simpl. destruct (expr_eq_dec e' e) as [-> | Hne].
  - intros H. inversion H; subst. exists r. split; [exact Hf |]. split; [reflexivity |].
    intros C; congruence.
  - intros H. exists rc. auto.
Qed.

Lemma det_binop : forall E M op e1 e2 k,
  det E M e1 -> det E M e2 ->
  (exists z1, ceval E M e1 (RVal z1)) -> (exists z2, ceval E M e2 (RVal z2)) ->
  det E M (EBinop op e1 e2 k).
Proof.
  intros E M op e1 e2 k D1 D2 [z1 R1] [z2 R2] r r' H H'.
  inversion H; subst; inversion H'; subst;
    repeat match goal with
           | Ha : ceval E M e1 ?x, Hb : ceval E M e1 ?y |- _ =>
             assert (x = y) by (apply D1; assumption); clear Ha
           | Ha : ceval E M e2 ?x, Hb : ceval E M e2 ?y |- _ =>
             assert (x = y) by (apply D2; assumption); clear Ha
           end; congruence.
Qed.

Lemma det_unop : forall E M op e k,
  det E M e -> (exists z, ceval E M e (RVal z)) -> det E M (EUnop op e k).
Proof.
  intros E M op e k D [z R] r r' H H'.
  inversion H; subst; inversion H'; subst;
    repeat match goal with
           | Ha : ceval E M e ?x, Hb : ceval E M e ?y |- _ =>
             assert (x = y) by (apply D; assumption); clear Ha
           end; congruence.
Qed.

Lemma det_cast : forall E M e k,
  det E M e -> (exists z, ceval E M e (RVal z)) -> det E M (ECast k e).
Proof.
  intros E M e k D [z R] r r' H H'.
  inversion H; subst; inversion H'; subst;
    repeat match goal with
           | Ha : ceval E M e ?x, Hb : ceval E M e ?y |- _ =>
             assert (x = y) by (apply D; assumption); clear Ha
           end; congruence.
Qed.

(** Soundness of [finish] for compound nodes. *)
Lemma finish_post : forall E M V e ov al_pre al vol z,
  vsound E M V ->
  obot_wf ov ->
  (forall z', ceval E M e (RVal z') -> obot_sound ov z') ->
  (forall a, ceval E M e (RUB a) -> al_pre ++ al <> []) ->
  (vol = false -> det E M e) ->
  (match e with EVar _ _ _ | EMem _ _ _ => False | _ => True end) ->
  ceval E M e (RVal z) ->
  let '(V', r) := finish V e ov al_pre al vol in
  vsound E M V' /\
  exists v rc, fr_val r = IvalSpec.Value v /\ IvalSpec.gamma v z /\ IvalSpec.wf v /\
    vfind V' e = Some rc /\ vr_value rc = v /\ vr_volatile rc = fr_vol r /\
    (forall z', ceval E M e (RVal z') -> IvalSpec.gamma v z').
Proof.
  intros E M V e ov al_pre al vol z HV Hwf Hall Hal Hdet Hnl Hz.
  destruct (Hall z Hz) as [t [Ht Htz]]. subst ov. simpl.
  assert (Hvals : forall z', ceval E M e (RVal z') -> IvalSpec.gamma t z').
  { intros z' Hz'. destruct (Hall z' Hz') as [t' [Ht' Hg]]. inversion Ht'; subst; exact Hg. }
  split.
  - apply vsound_add; [exact HV |]. constructor; simpl.
    + apply Hwf; reflexivity.
    + exact Hvals.
    + exact Hal.
    + exact Hdet.
    + exists z; exact Hz.
    + destruct e; simpl; tauto.
  - exists t. eexists. split; [reflexivity |]. split; [exact Htz |].
    split; [apply Hwf; reflexivity |].
    split; [unfold vadd; simpl; destruct (expr_eq_dec e e) as [_ | C]; [reflexivity | congruence] |].
    simpl. split; [reflexivity |]. split; [reflexivity | exact Hvals].
Qed.

Lemma finish_grows : forall V e ov al_pre al vol, exists W, fst (finish V e ov al_pre al vol) = W ++ V.
Proof.
  intros V e [|v] al_pre al vol; simpl; [exists []; reflexivity | eexists [_]; reflexivity].
Qed.

Lemma finish_alarms : forall V e ov al_pre al vol, fr_alarms (snd (finish V e ov al_pre al vol)) = al_pre ++ al.
Proof. intros V e [|v] al_pre al vol; reflexivity. Qed.


(** ========================================================================= *)
(** Section 6: the main soundness theorem                                     *)
(** ========================================================================= *)

Lemma vfind_vadd_same : forall V e r, vfind (vadd V e r) e = Some r.
Proof.
  intros V e r. unfold vadd, vfind. destruct (expr_eq_dec e e) as [_ | C]; [reflexivity | congruence].
Qed.

Definition ext (V' V : valuation) : Prop := exists W, V' = W ++ V.

Lemma ext_refl : forall V, ext V V.
Proof. intros V. exists []. reflexivity. Qed.

Lemma ext_trans : forall V3 V2 V1, ext V3 V2 -> ext V2 V1 -> ext V3 V1.
Proof.
  intros V3 V2 V1 [W2 ->] [W1 ->]. exists (W2 ++ W1). apply app_assoc.
Qed.

Lemma ext_vadd : forall V e r, ext (vadd V e r) V.
Proof. intros V e r. exists [(e, r)]. reflexivity. Qed.

Lemma ext_vreduce : forall V e kind v, ext (vreduce V e kind v) V.
Proof. intros V e kind v. apply vreduce_grows. Qed.

Lemma ext_finish : forall V e ov al_pre al vol, ext (fst (finish V e ov al_pre al vol)) V.
Proof. intros. apply finish_grows. Qed.

Lemma lval_result_alarms : forall V e ov u vo al_pre bases,
  fr_alarms (snd (lval_result V e ov u vo al_pre bases)) = al_pre ++ (if u then [a_init] else []).
Proof. intros V e [v|] u vo al_pre bases; reflexivity. Qed.

Lemma ext_lval_result : forall V e ov u vo al_pre bases,
  ext (fst (lval_result V e ov u vo al_pre bases)) V.
Proof. intros V e [v|] u vo al_pre bases; [apply ext_vadd | apply ext_refl]. Qed.

Ltac red_goal := cbn [fst snd fr_val fr_alarms fr_vol].

(** The forward evaluation never forgets a cache binding. *)
Lemma fwd_grows : forall E S e V, ext (fst (fwd E S V e)) V.
Proof.
  intros E S e. induction e; intros V; cbn [fwd]; destruct (vfind V _); red_goal;
    try apply ext_refl.
  - apply ext_vadd.
  - destruct (validb E x off); [| apply ext_refl].
    destruct (read_bases E S [x] off k) as [[ov u] vo]. red_goal. apply ext_lval_result.
  - specialize (IHe V). destruct (fwd E S V e) as [V1 rp]. cbn [fst] in IHe. red_goal.
    destruct (fr_val rp) as [|pv]; red_goal; [exact IHe |].
    destruct (candidates E pv off) as [[|b bs] inv]; red_goal; [exact IHe |].
    destruct (read_bases E S (b :: bs) off k) as [[ov u] vo]. red_goal.
    eapply ext_trans; [apply ext_lval_result |]. eapply ext_trans; [| exact IHe].
    destruct inv; [destruct (IvalLattice.narrow pv (hull (b :: bs))) |];
      first [apply ext_refl | apply ext_vreduce].
  - specialize (IHe V). destruct (fwd E S V e) as [V1 r1]. cbn [fst] in IHe. red_goal.
    destruct (fr_val r1) as [|v1]; red_goal; [exact IHe |].
    destruct (unop_abs op k v1) as [ov al]. red_goal.
    eapply ext_trans; [apply ext_finish | exact IHe].
  - specialize (IHe1 V). destruct (fwd E S V e1) as [V1 r1]. cbn [fst] in IHe1. red_goal.
    destruct (fr_val r1) as [|v1]; red_goal; [exact IHe1 |].
    specialize (IHe2 V1). destruct (fwd E S V1 e2) as [V2 r2]. cbn [fst] in IHe2. red_goal.
    destruct (fr_val r2) as [|v2]; red_goal; [eapply ext_trans; eauto |].
    destruct (binop_abs op k v1 v2) as [ov al]. red_goal.
    assert (G : forall V3, ext V3 V2 -> ext (fst (finish V3 (EBinop op e1 e2 k) ov
                  (fr_alarms r1 ++ fr_alarms r2) al (fr_vol r1 || fr_vol r2))) V).
    { intros V3 H3. eapply ext_trans; [apply ext_finish |].
      eapply ext_trans; [exact H3 |]. eapply ext_trans; eauto. }
    destruct op; try (apply G, ext_refl);
      (destruct (IvalSpec.mem 0 v2); [| apply G, ext_refl]);
      (destruct (IvalBackward.diff_if_one v2 (singleton 0)); red_goal;
       [eapply ext_trans; eauto | apply G, ext_vreduce]).
  - specialize (IHe V). destruct (fwd E S V e) as [V1 r1]. cbn [fst] in IHe. red_goal.
    destruct (fr_val r1) as [|v1]; red_goal; [exact IHe |].
    eapply ext_trans; [apply ext_finish | exact IHe].
Qed.

Lemma cread_det_valid : forall E M b off k,
  (validb E b off = true -> is_volb E b = false) ->
  forall r1 r2, cread E M b off k r1 -> cread E M b off k r2 -> r1 = r2.
Proof.
  intros E M b off k Hv r1 r2 H1 H2.
  inversion H1; inversion H2; subst; try congruence;
    match goal with
    | H : validb E b off = true |- _ => specialize (Hv H); congruence
    end.
Qed.

(** The value part of [fwd_post]. *)
Definition val_post (E : venv) (M : cmem) (e : expr) (z : Z) (V' : valuation) (r : fres) : Prop :=
  vsound E M V' /\
  exists v rc, fr_val r = IvalSpec.Value v /\ IvalSpec.gamma v z /\ IvalSpec.wf v /\
    vfind V' e = Some rc /\ vr_value rc = v /\ vr_volatile rc = fr_vol r /\
    (forall z', ceval E M e (RVal z') -> IvalSpec.gamma v z').

Lemma finish_val_post : forall E M V e ov al_pre al vol z,
  vsound E M V ->
  obot_wf ov ->
  (forall z', ceval E M e (RVal z') -> obot_sound ov z') ->
  (forall a, ceval E M e (RUB a) -> al_pre ++ al <> []) ->
  (vol = false -> det E M e) ->
  (match e with EVar _ _ _ | EMem _ _ _ => False | _ => True end) ->
  ceval E M e (RVal z) ->
  val_post E M e z (fst (finish V e ov al_pre al vol)) (snd (finish V e ov al_pre al vol)).
Proof.
  intros E M V e ov al_pre al vol z HV Hwf Hall Hal Hdet Hnl Hz.
  pose proof (finish_post E M V e ov al_pre al vol z HV Hwf Hall Hal Hdet Hnl Hz) as P.
  destruct (finish V e ov al_pre al vol) as [V' r]. exact P.
Qed.

(** Soundness of [lval_result] once the location is known. *)
Lemma lval_result_val_post : forall E S M V e bases off k ov (u vo : bool) al_pre z,
  wf_amem S -> wf_ik k -> gamma_mem E S M -> vsound E M V ->
  fst (fst (read_bases E S bases off k)) = ov ->
  (forall a, ceval E M e (RUB a) -> al_pre ++ (if u then [a_init] else []) <> []) ->
  (forall z', ceval E M e (RVal z') -> exists b, In b bases /\ cread E M b off k (RVal z')) ->
  (vo = false -> det E M e) ->
  loc_sound E M e (mk_vr IvalSpec.top Unreduced vo [] Neither bases) ->
  ceval E M e (RVal z) ->
  val_post E M e z (fst (lval_result V e ov u vo al_pre bases))
                   (snd (lval_result V e ov u vo al_pre bases)).
Proof.
  intros E S M V e bases off k ov u vo al_pre z HS Hk HM HV Hrb Hal Hruns Hdet Hloc Hz.
  pose proof (read_bases_wf E S bases off k HS Hk) as Hw. rewrite Hrb in Hw. simpl in Hw.
  assert (Hall : forall z', ceval E M e (RVal z') -> exists t, ov = Some t /\ IvalSpec.gamma t z').
  { intros z' Hz'. destruct (Hruns z' Hz') as [b [Hb Hr]].
    destruct (read_bases_sound E S M bases off k b z' HS Hk HM Hb Hr) as [t [Ht Hg]].
    rewrite Hrb in Ht. exists t. split; [exact Ht | exact Hg]. }
  destruct (Hall z Hz) as [t [Hov Htz]]. subst ov. rewrite Hov in Hw |- *. simpl in Hw. unfold lval_result, val_post.
  assert (Hvals : forall z', ceval E M e (RVal z') -> IvalSpec.gamma t z').
  { intros z' Hz'. destruct (Hall z' Hz') as [t' [Ht' Hg]]. rewrite Hov in Ht'. inversion Ht'; subst; exact Hg. }
  simpl. split.
  - apply vsound_add; [exact HV |]. constructor; simpl.
    + exact Hw.
    + exact Hvals.
    + exact Hal.
    + exact Hdet.
    + exists z; exact Hz.
    + destruct e; simpl in *; auto.
  - exists t. eexists. split; [reflexivity |]. split; [exact Htz |]. split; [exact Hw |].
    split; [destruct (expr_eq_dec e e) as [_ | C]; [reflexivity | congruence] |].
    simpl. split; [reflexivity |]. split; [reflexivity | exact Hvals].
Qed.


(** Facts on a sub-evaluation that returned [Bottom]: it has no defined
    run. *)
Lemma post_bottom_norun : forall E M V e V' r,
  fwd_post E M V e V' r -> fr_val r = IvalSpec.Bottom ->
  forall z, ceval E M e (RVal z) -> False.
Proof.
  intros E M V e V' r [_ [_ Hval]] Hb z Hz.
  destruct (Hval z Hz) as [_ [v [rc [C _]]]]. congruence.
Qed.

Lemma post_runs : forall E M V e V' r v,
  fwd_post E M V e V' r -> fr_val r = IvalSpec.Value v ->
  forall z, ceval E M e (RVal z) -> IvalSpec.gamma v z /\ IvalSpec.wf v.
Proof.
  intros E M V e V' r v [_ [_ Hval]] Hv z Hz.
  destruct (Hval z Hz) as [_ [v' [rc [Hv' [Hg [Hw _]]]]]]. rewrite Hv in Hv'.
  inversion Hv'; subst. auto.
Qed.

Theorem fwd_sound : forall E S M e V,
  wf_amem S -> gamma_mem E S M -> wf_expr e -> vsound E M V ->
  fwd_post E M V e (fst (fwd E S V e)) (snd (fwd E S V e)).
Proof.
  intros E S M e. induction e as [z k | x off k | p IHp off k | op e1 IH1 k
                                 | op e1 IH1 e2 IH2 k | k e1 IH1];
    intros V HS HM Hwf HV; cbn [fwd];
    destruct (vfind V _) as [rc|] eqn:Hf.
  (* ---- cache hits ---- *)
  all: try (pose proof (vsound_find _ _ _ _ _ HV Hf) as Hrc;
            unfold fwd_post; red_goal;
            split; [apply ext_refl |];
            split; [intros a Ha; exact (rs_alarms _ _ _ _ Hrc a Ha) |];
            intros z0 Hz0; split; [exact HV |];
            exists (vr_value rc), rc;
            split; [reflexivity |]; split; [exact (rs_value _ _ _ _ Hrc z0 Hz0) |];
            split; [exact (rs_wf _ _ _ _ Hrc) |]; split; [exact Hf |];
            split; [reflexivity |]; split; [reflexivity |];
            exact (rs_value _ _ _ _ Hrc)).
  - (* EConst *)
    unfold fwd_post; red_goal. split; [apply ext_vadd |]. split.
    + intros a Ha. inversion Ha.
    + intros z0 Hz0. inversion Hz0; subst. split.
      * apply vsound_add; [exact HV |]. constructor; simpl.
        -- apply singleton_wf.
        -- intros z' Hz'. inversion Hz'; subst. apply singleton_sound.
        -- intros a Ha. inversion Ha.
        -- intros _ r1 r2 H1 H2. inversion H1; inversion H2; subst; reflexivity.
        -- exists z0. constructor.
        -- exact I.
      * exists (singleton z0). eexists. split; [reflexivity |].
        split; [apply singleton_sound |]. split; [apply singleton_wf |].
        split; [apply vfind_vadd_same |].
        simpl. split; [reflexivity |]. split; [reflexivity |].
        intros z' Hz'. inversion Hz'; subst. apply singleton_sound.
  - (* EVar *)
    simpl in Hwf. unfold fwd_post. destruct (validb E x off) eqn:Hv.
    + destruct (read_bases E S [x] off k) as [[ov u] vo] eqn:Hrb. red_goal.
      assert (Hal : forall a, ceval E M (EVar x off k) (RUB a) ->
                     [] ++ (if u then [a_init] else []) <> []).
      { intros a Ha. inversion Ha as [| ? ? ? ? Hr | | | | | | | | |]; subst.
        inversion Hr; subst; [congruence |].
        assert (Hu : snd (fst (read_bases E S [x] off k)) = true)
          by (eapply read_bases_uninit; [exact HM | left; reflexivity | exact Hr]).
        rewrite Hrb in Hu. simpl in Hu. subst u. discriminate. }
      assert (Hvo : vo = is_volb E x).
      { simpl in Hrb. destruct (is_volb E x); inversion Hrb; reflexivity. }
      split; [apply ext_lval_result |].
      split; [intros a Ha; rewrite lval_result_alarms; exact (Hal a Ha) |].
      intros z0 Hz0.
      apply (lval_result_val_post E S M V (EVar x off k) [x] off k ov u vo [] z0
               HS Hwf HM HV); [rewrite Hrb; reflexivity | exact Hal | | | | exact Hz0].
      * intros z' Hz'. exists x. split; [left; reflexivity |]. inversion Hz'; subst; assumption.
      * intros Hvo0 r1 r2 H1 H2. inversion H1; inversion H2; subst.
        eapply cread_det; [| eassumption | eassumption]. congruence.
      * simpl. split; [reflexivity | intros H; congruence].
    + red_goal. split; [apply ext_refl |]. split; [intros a Ha; discriminate |].
      intros z0 Hz0. exfalso. inversion Hz0 as [| ? ? ? ? Hr | | | | | | | | |]; subst.
      inversion Hr; congruence.
  - (* EMem *)
    simpl in Hwf. destruct Hwf as [Hk Hwp].
    specialize (IHp V HS HM Hwp HV).
    destruct (fwd E S V p) as [V1 rp] eqn:Hfp. simpl in IHp.
    unfold fwd_post. red_goal.
    pose proof IHp as [Hext1 [Hal1 Hval1]].
    destruct (fr_val rp) as [|pv] eqn:Hpv.
    + red_goal. split; [exact Hext1 |]. split.
      * intros a Ha. inversion Ha as [| | ? ? ? ? Hpa | ? ? ? b ? Hpb _ | | | | | | |]; subst;
          [exact (Hal1 a Hpa) | exfalso; exact (post_bottom_norun _ _ _ _ _ _ IHp Hpv b Hpb)].
      * intros z0 Hz0. exfalso.
        inversion Hz0 as [| | | ? ? ? b ? Hpb _ | | | | | | |]; subst.
        exact (post_bottom_norun _ _ _ _ _ _ IHp Hpv b Hpb).
    + pose proof (post_runs _ _ _ _ _ _ _ IHp Hpv) as Hruns_p.
      destruct (candidates E pv off) as [bases inv] eqn:Hc.
      assert (Hcand : forall b, ceval E M p (RVal b) -> validb E b off = true -> In b bases).
      { intros b Hb Hvb. pose proof (candidates_valid E pv off b (proj1 (Hruns_p b Hb)) Hvb) as H.
        rewrite Hc in H. exact H. }
      assert (Hinv : forall b, ceval E M p (RVal b) -> validb E b off = false -> inv = true).
      { intros b Hb Hvb. pose proof (candidates_invalid E pv off b (proj1 (Hruns_p b Hb)) Hvb) as H.
        rewrite Hc in H. exact H. }
      assert (Hal : forall a, ceval E M (EMem p off k) (RUB a) ->
                     (fr_alarms rp ++ (if inv then [a_mem] else [])) <> [] \/
                     exists b, ceval E M p (RVal b) /\ In b bases /\
                               cread E M b off k (RUB a_init)).
      { intros a Ha. inversion Ha as [| | ? ? ? ? Hpa | ? ? ? b ? Hpb Hr | | | | | | |]; subst.
        - left. apply app_ne_l. exact (Hal1 a Hpa).
        - inversion Hr; subst.
          + left. apply app_ne_r. rewrite (Hinv b Hpb ltac:(assumption)). discriminate.
          + right. exists b. split; [exact Hpb |]. split; [apply Hcand; auto |]. exact Hr. }
      destruct bases as [| b0 bs].
      * red_goal. split; [exact Hext1 |]. split.
        -- intros a Ha. destruct (Hal a Ha) as [H | [b [_ [[] _]]]]. exact H.
        -- intros z0 Hz0. exfalso. inversion Hz0 as [| | | ? ? ? b ? Hpb Hr | | | | | | |]; subst.
           inversion Hr; subst; try (apply (Hcand b Hpb ltac:(assumption))); congruence.
      * set (bases := b0 :: bs) in *.
        set (V2 := if inv then
                     match IvalLattice.narrow pv (hull bases) with
                     | IvalSpec.Value t => vreduce V1 p Forward t
                     | IvalSpec.Bottom => V1
                     end
                   else V1).
        assert (Hext2 : ext V2 V1).
        { unfold V2. destruct inv; [destruct (IvalLattice.narrow pv (hull bases)) |];
            first [apply ext_refl | apply ext_vreduce]. }
        destruct (read_bases E S bases off k) as [[ov u] vo] eqn:Hrb.
        red_goal. fold V2.
        assert (Hal' : forall a, ceval E M (EMem p off k) (RUB a) ->
                  (fr_alarms rp ++ (if inv then [a_mem] else [])) ++
                  (if u then [a_init] else []) <> []).
        { intros a Ha. destruct (Hal a Ha) as [H | [b [Hpb [Hb Hr]]]].
          - apply app_ne_l; exact H.
          - destruct (Hval1 b Hpb) as [HV1 _].
            assert (Hu : snd (fst (read_bases E S bases off k)) = true)
              by (eapply read_bases_uninit; eauto).
            rewrite Hrb in Hu. simpl in Hu. subst u. apply app_ne_r; discriminate. }
        split; [eapply ext_trans; [apply ext_lval_result | eapply ext_trans; eauto] |].
        split; [intros a Ha; rewrite lval_result_alarms; exact (Hal' a Ha) |].
        intros z0 Hz0.
        inversion Hz0 as [| | | ? ? ? b ? Hpb Hr | | | | | | |]; subst.
        destruct (Hval1 b Hpb) as [HV1 [v [rcp [Hv0 [_ [Hwv [Hfp1 [_ [Hrcvol _]]]]]]]]].
        try rewrite Hpv in Hv0. inversion Hv0; subst v.
        assert (Hbv : validb E b off = true) by (inversion Hr; assumption).
        assert (Hbin : In b bases) by (apply Hcand; auto).
        assert (HV2 : vsound E M V2).
        { unfold V2. destruct inv; [| exact HV1].
          destruct (IvalLattice.narrow pv (hull bases)) as [|t] eqn:Hn; [exact HV1 |].
          apply vreduce_sound; [exact HV1 | |].
          - eapply IvalLattice.narrow_wf; [exact Hwv | apply hull_wf | exact Hn].
          - intros r0 Hf0 Hvol0 z' Hz'.
            pose proof (vsound_find _ _ _ _ _ HV1 Hf0) as Hr0.
            pose proof (rs_det _ _ _ _ Hr0 Hvol0 _ _ Hz' Hpb) as Heq. inversion Heq; subst z'.
            destruct (IvalLattice.narrow_sound pv (hull bases) Hwv (hull_wf bases) b
                        (proj1 (Hruns_p b Hpb)) (hull_sound bases b Hbin)) as [t' [Ht' Hg]].
            rewrite Hn in Ht'. inversion Ht'; subst. exact Hg. }
        apply (lval_result_val_post E S M V2 (EMem p off k) bases off k ov u (fr_vol rp || vo)
                 (fr_alarms rp ++ (if inv then [a_mem] else [])) z0
                 HS Hk HM HV2); [rewrite Hrb; reflexivity | exact Hal' | | | | exact Hz0].
        -- intros z' Hz'. inversion Hz' as [| | | ? ? ? b' ? Hpb' Hr' | | | | | | |]; subst.
           exists b'. split; [apply Hcand; [exact Hpb' | inversion Hr'; assumption] | exact Hr'].
        -- intros Hvo0. apply orb_false_iff in Hvo0. destruct Hvo0 as [Hvp Hvo1].
           rewrite <- Hrcvol in Hvp.
           pose proof (vsound_find _ _ _ _ _ HV1 Hfp1) as Hrp.
           intros r1 r2 H1 H2.
           inversion H1 as [| | ? ? ? a1 Hp1 | ? ? ? b1 ? Hp1 Hr1 | | | | | | |]; subst;
             inversion H2 as [| | ? ? ? a2 Hp2 | ? ? ? b2 ? Hp2 Hr2 | | | | | | |]; subst;
             pose proof (rs_det _ _ _ _ Hrp Hvp _ _ Hp1 Hp2) as Heq; try congruence.
           inversion Heq; subst b2.
           eapply cread_det_valid; [| exact Hr1 | exact Hr2].
           intros Hvb. eapply read_bases_nonvol; [rewrite Hrb; first [exact Hvo1 | reflexivity] |].
           apply Hcand; auto.
        -- simpl. split.
           ++ intros b' Hb' Hvb'. apply Hcand; auto.
           ++ intros Hvo0 b' Hb'. apply orb_false_iff in Hvo0. destruct Hvo0 as [_ Hvo1].
              eapply read_bases_nonvol; [rewrite Hrb; exact Hvo1 | exact Hb'].
  - (* EUnop *)
    simpl in Hwf. destruct Hwf as [Hk Hw1].
    specialize (IH1 V HS HM Hw1 HV).
    destruct (fwd E S V e1) as [V1 r1] eqn:Hf1. simpl in IH1.
    unfold fwd_post. red_goal.
    pose proof IH1 as [Hext1 [Hal1 Hval1]].
    destruct (fr_val r1) as [|v1] eqn:Hv1.
    + red_goal. split; [exact Hext1 |]. split.
      * intros a Ha. inversion Ha as [| | | | ? ? ? ? Hea | ? ? ? z1 Hz1 | | | | |]; subst;
          [exact (Hal1 a Hea) | exfalso; exact (post_bottom_norun _ _ _ _ _ _ IH1 Hv1 z1 Hz1)].
      * intros z0 Hz0. exfalso.
        inversion Hz0 as [| | | | | ? ? ? z1 Hz1 | | | | |]; subst.
        exact (post_bottom_norun _ _ _ _ _ _ IH1 Hv1 z1 Hz1).
    + pose proof (post_runs _ _ _ _ _ _ _ IH1 Hv1) as Hruns1.
      destruct (unop_abs op k v1) as [ov al] eqn:Hu. red_goal.
      assert (Hal : forall a, ceval E M (EUnop op e1 k) (RUB a) -> fr_alarms r1 ++ al <> []).
      { intros a Ha. inversion Ha as [| | | | ? ? ? ? Hea | ? ? ? z1 Hz1 | | | | |]; subst.
        - apply app_ne_l. exact (Hal1 a Hea).
        - apply app_ne_r. destruct (Hruns1 z1 Hz1) as [Hg Hw].
          pose proof (proj1 (unop_abs_sound op k v1 z1 Hk Hw Hg) a) as P.
          rewrite Hu in P. apply P. congruence. }
      split; [eapply ext_trans; [apply ext_finish | exact Hext1] |].
      split; [intros a Ha; rewrite finish_alarms; exact (Hal a Ha) |].
      intros z0 Hz0.
      assert (Hrun1 : exists z1, ceval E M e1 (RVal z1)).
      { inversion Hz0; subst. eexists; eassumption. }
      destruct Hrun1 as [z1 Hz1].
      destruct (Hval1 z1 Hz1) as [HV1 [v [rc1 [Hv0 [_ [Hw [Hfr1 [_ [Hvol1 _]]]]]]]]].
      try rewrite Hv1 in Hv0. inversion Hv0; subst v.
      apply finish_val_post; [exact HV1 | | | exact Hal | | exact I | exact Hz0].
      * pose proof (unop_abs_wf op k v1 Hk Hw) as W. rewrite Hu in W. exact W.
      * intros z' Hz'. inversion Hz' as [| | | | | ? ? ? z1' Hz1' | | | | |]; subst.
        destruct (Hruns1 z1' Hz1') as [Hg Hw'].
        pose proof (proj2 (unop_abs_sound op k v1 z1' Hk Hw' Hg) z') as P.
        rewrite Hu in P. apply P. congruence.
      * intros Hvol. rewrite <- Hvol1 in Hvol.
        pose proof (vsound_find _ _ _ _ _ HV1 Hfr1) as Hr1.
        apply det_unop; [exact (rs_det _ _ _ _ Hr1 Hvol) | exists z1; exact Hz1].
  - (* EBinop *)
    simpl in Hwf. destruct Hwf as [Hk [Hw1 Hw2]].
    specialize (IH1 V HS HM Hw1 HV).
    destruct (fwd E S V e1) as [V1 r1] eqn:Hf1. simpl in IH1.
    unfold fwd_post. red_goal.
    pose proof IH1 as [Hext1 [Hal1 Hval1]].
    destruct (fr_val r1) as [|v1] eqn:Hv1.
    + red_goal. split; [exact Hext1 |]. split.
      * intros a Ha.
        inversion Ha as [| | | | | | ? ? ? ? ? Hea | ? ? ? ? ? Hea | ? ? ? ? z1 z2 Hz1 _ | |];
          subst.
        -- exact (Hal1 a Hea).
        -- destruct (ceval_total E M e1 Hw1) as [[z1 | a1] Hz1].
           ++ exfalso; exact (post_bottom_norun _ _ _ _ _ _ IH1 Hv1 z1 Hz1).
           ++ exact (Hal1 a1 Hz1).
        -- exfalso; exact (post_bottom_norun _ _ _ _ _ _ IH1 Hv1 z1 Hz1).
      * intros z0 Hz0. exfalso.
        inversion Hz0 as [| | | | | | | | ? ? ? ? z1 z2 Hz1 _ | |]; subst.
        exact (post_bottom_norun _ _ _ _ _ _ IH1 Hv1 z1 Hz1).
    + pose proof (post_runs _ _ _ _ _ _ _ IH1 Hv1) as Hruns1.
      assert (Hrun1_alarms : (exists z1, ceval E M e1 (RVal z1)) \/ fr_alarms r1 <> []).
      { destruct (ceval_total E M e1 Hw1) as [[z1 | a1] Hz1]; [left; eauto | right; eauto]. }
      destruct (fwd E S V1 e2) as [V2 r2] eqn:Hf2. red_goal.
      assert (IH2' : forall z1, ceval E M e1 (RVal z1) -> fwd_post E M V1 e2 V2 r2).
      { intros z1 Hz1. destruct (Hval1 z1 Hz1) as [HV1 _].
        pose proof (IH2 V1 HS HM Hw2 HV1) as P. rewrite Hf2 in P. exact P. }
      assert (Hext2 : ext V2 V1).
      { destruct (fwd_grows E S e2 V1) as [W HW]. rewrite Hf2 in HW. exists W. exact HW. }
      destruct (fr_val r2) as [|v2] eqn:Hv2.
      * red_goal. split; [eapply ext_trans; eauto |]. split.
        -- intros a Ha.
           destruct Hrun1_alarms as [[z1 Hz1] | Hne]; [| apply app_ne_l; exact Hne].
           pose proof (IH2' z1 Hz1) as P2. destruct P2 as [_ [Hal2 _]].
           inversion Ha as [| | | | | | ? ? ? ? ? Hea | ? ? ? ? ? Hea | ? ? ? ? z1' z2' Hz1' Hz2' | |];
             subst.
           ++ apply app_ne_l. exact (Hal1 a Hea).
           ++ apply app_ne_r. exact (Hal2 a Hea).
           ++ exfalso. exact (post_bottom_norun _ _ _ _ _ _ (IH2' z1 Hz1) Hv2 z2' Hz2').
        -- intros z0 Hz0. exfalso.
           inversion Hz0 as [| | | | | | | | ? ? ? ? z1 z2 Hz1 Hz2 | |]; subst.
           exact (post_bottom_norun _ _ _ _ _ _ (IH2' z1 Hz1) Hv2 z2 Hz2).
      * assert (Hruns2 : forall z1 z2, ceval E M e1 (RVal z1) -> ceval E M e2 (RVal z2) ->
                          IvalSpec.gamma v2 z2 /\ IvalSpec.wf v2).
        { intros z1 z2 Hz1 Hz2. exact (post_runs _ _ _ _ _ _ _ (IH2' z1 Hz1) Hv2 z2 Hz2). }
        destruct (binop_abs op k v1 v2) as [ov al] eqn:Hb. red_goal.
        set (al_pre := fr_alarms r1 ++ fr_alarms r2).
        assert (Hal : forall a, ceval E M (EBinop op e1 e2 k) (RUB a) -> al_pre ++ al <> []).
        { intros a Ha. unfold al_pre.
          destruct Hrun1_alarms as [[z1 Hz1] | Hne]; [| apply app_ne_l, app_ne_l; exact Hne].
          pose proof (IH2' z1 Hz1) as P2. destruct P2 as [_ [Hal2 _]].
          inversion Ha as [| | | | | | ? ? ? ? ? Hea | ? ? ? ? ? Hea | ? ? ? ? z1' z2' Hz1' Hz2' | |];
            subst.
          - apply app_ne_l, app_ne_l. exact (Hal1 a Hea).
          - apply app_ne_l, app_ne_r. exact (Hal2 a Hea).
          - apply app_ne_r. destruct (Hruns1 z1' Hz1') as [Hg1 W1].
            destruct (Hruns2 z1' z2' Hz1' Hz2') as [Hg2 W2].
            pose proof (proj1 (binop_abs_sound op k v1 v2 z1' z2' Hk W1 W2 Hg1 Hg2) a) as P.
            rewrite Hb in P. apply P. congruence. }
        assert (Hvals : forall z', ceval E M (EBinop op e1 e2 k) (RVal z') -> obot_sound ov z').
        { intros z' Hz'.
          inversion Hz' as [| | | | | | | | ? ? ? ? z1' z2' Hz1' Hz2' Hsem | |]; subst.
          destruct (Hruns1 z1' Hz1') as [Hg1 W1].
          destruct (Hruns2 z1' z2' Hz1' Hz2') as [Hg2 W2].
          pose proof (proj2 (binop_abs_sound op k v1 v2 z1' z2' Hk W1 W2 Hg1 Hg2) z') as P.
          rewrite Hb in P. apply P. congruence. }
        assert (Hgrow : forall V3, ext V3 V2 ->
                  ext (fst (finish V3 (EBinop op e1 e2 k) ov al_pre al (fr_vol r1 || fr_vol r2))) V).
        { intros V3 H3. eapply ext_trans; [apply ext_finish |].
          eapply ext_trans; [exact H3 |]. eapply ext_trans; eauto. }
        assert (Halr : forall V3,
                  fr_alarms (snd (finish V3 (EBinop op e1 e2 k) ov al_pre al (fr_vol r1 || fr_vol r2)))
                  = al_pre ++ al) by (intros; apply finish_alarms).
        (* The value part, for a run of the node. *)
        assert (Hval : forall z0, ceval E M (EBinop op e1 e2 k) (RVal z0) ->
                  forall V3, vsound E M V3 ->
                  val_post E M (EBinop op e1 e2 k) z0
                    (fst (finish V3 (EBinop op e1 e2 k) ov al_pre al (fr_vol r1 || fr_vol r2)))
                    (snd (finish V3 (EBinop op e1 e2 k) ov al_pre al (fr_vol r1 || fr_vol r2)))).
        { intros z0 Hz0 V3 HV3.
          inversion Hz0 as [| | | | | | | | ? ? ? ? z1 z2 Hz1 Hz2 Hsem | |]; subst.
          destruct (Hval1 z1 Hz1) as [HV1 [v [rc1 [Hv0 [_ [W1 [Hfr1 [_ [Hvol1 _]]]]]]]]].
          try rewrite Hv1 in Hv0. inversion Hv0; subst v.
          pose proof (IH2' z1 Hz1) as P2. destruct P2 as [_ [_ Hval2]].
          destruct (Hval2 z2 Hz2) as [HV2 [v [rc2 [Hv0' [_ [W2 [Hfr2 [_ [Hvol2 _]]]]]]]]].
          try rewrite Hv2 in Hv0'. inversion Hv0'; subst v.
          apply finish_val_post; [exact HV3 | | exact Hvals | exact Hal | | exact I | exact Hz0].
          - pose proof (binop_abs_wf op k v1 v2 Hk W1 W2) as W. rewrite Hb in W. exact W.
          - intros Hvol. apply orb_false_iff in Hvol. destruct Hvol as [Hva Hvb].
            rewrite <- Hvol1 in Hva. rewrite <- Hvol2 in Hvb.
            apply det_binop.
            + exact (rs_det _ _ _ _ (vsound_find _ _ _ _ _ HV1 Hfr1) Hva).
            + exact (rs_det _ _ _ _ (vsound_find _ _ _ _ _ HV2 Hfr2) Hvb).
            + exists z1; exact Hz1.
            + exists z2; exact Hz2. }
        assert (HV2run : forall z0, ceval E M (EBinop op e1 e2 k) (RVal z0) -> vsound E M V2).
        { intros z0 Hz0. inversion Hz0 as [| | | | | | | | ? ? ? ? z1 z2 Hz1 Hz2 Hsem | |]; subst.
          pose proof (IH2' z1 Hz1) as P2. destruct P2 as [_ [_ Hval2]].
          exact (proj1 (Hval2 z2 Hz2)). }
        destruct op;
          try (split; [apply Hgrow, ext_refl |]; split; [intros a Ha; rewrite Halr; exact (Hal a Ha) |];
               intros z0 Hz0; exact (Hval z0 Hz0 V2 (HV2run z0 Hz0))).
        (* division and remainder *)
        all: destruct (IvalSpec.mem 0 v2) eqn:Hm0;
          [| split; [apply Hgrow, ext_refl |]; split; [intros a Ha; rewrite Halr; exact (Hal a Ha) |];
             intros z0 Hz0; exact (Hval z0 Hz0 V2 (HV2run z0 Hz0))].
        all: destruct (IvalBackward.diff_if_one v2 (singleton 0)) as [|t2] eqn:Hd; red_goal.
        1,3: (split; [eapply ext_trans; [exact Hext2 | exact Hext1] |]; split; [intros a Ha; exact (Hal a Ha) |];
                  intros z0 Hz0; exfalso;
                  inversion Hz0 as [| | | | | | | | ? ? ? ? z1 z2 Hz1 Hz2 Hsem | |]; subst;
                  destruct (Hruns2 z1 z2 Hz1 Hz2) as [Hg2 W2];
                  assert (Hnz : z2 <> 0) by (intros ->; repeat match goal with H : context [sem_binop] |- _ => simpl in H end; discriminate);
                  destruct (IvalBackward.diff_if_one_sound v2 (singleton 0) W2 (singleton_wf 0) z2 0
                              Hg2 (singleton_sound 0) Hnz) as [t [Ht _]];
                  congruence).
        all: split; [apply Hgrow, ext_vreduce |];
             split; [intros a Ha; rewrite Halr; exact (Hal a Ha) |];
             intros z0 Hz0; apply (Hval z0 Hz0);
             inversion Hz0 as [| | | | | | | | ? ? ? ? z1 z2 Hz1 Hz2 Hsem | |]; subst;
             destruct (Hruns2 z1 z2 Hz1 Hz2) as [Hg2 W2];
             assert (Hnz : z2 <> 0) by (intros ->; repeat match goal with H : context [sem_binop] |- _ => simpl in H end; discriminate);
             pose proof (HV2run _ Hz0) as HV2;
             apply vreduce_sound; [exact HV2 | eapply IvalBackward.diff_if_one_wf; [exact W2 | exact Hd] |];
             intros r0 Hf0 Hvol0 z' Hz';
             pose proof (rs_det _ _ _ _ (vsound_find _ _ _ _ _ HV2 Hf0) Hvol0 _ _ Hz' Hz2) as Heq;
             inversion Heq; subst z';
             destruct (IvalBackward.diff_if_one_sound v2 (singleton 0) W2 (singleton_wf 0) z2 0
                         Hg2 (singleton_sound 0) Hnz) as [t [Ht Hgt]];
             rewrite Hd in Ht; inversion Ht; subst; exact Hgt.
  - (* ECast *)
    simpl in Hwf. destruct Hwf as [Hk Hw1].
    specialize (IH1 V HS HM Hw1 HV).
    destruct (fwd E S V e1) as [V1 r1] eqn:Hf1. simpl in IH1.
    unfold fwd_post. red_goal.
    pose proof IH1 as [Hext1 [Hal1 Hval1]].
    destruct (fr_val r1) as [|v1] eqn:Hv1.
    + red_goal. split; [exact Hext1 |]. split.
      * intros a Ha. inversion Ha as [| | | | | | | | | ? ? ? Hea | ? ? z1 Hz1]; subst.
          exact (Hal1 a Hea).
      * intros z0 Hz0. exfalso.
        inversion Hz0 as [| | | | | | | | | | ? ? z1 Hz1]; subst.
        exact (post_bottom_norun _ _ _ _ _ _ IH1 Hv1 z1 Hz1).
    + pose proof (post_runs _ _ _ _ _ _ _ IH1 Hv1) as Hruns1. red_goal.
      assert (Hal : forall a, ceval E M (ECast k e1) (RUB a) -> fr_alarms r1 ++ [] <> []).
      { intros a Ha. inversion Ha as [| | | | | | | | | ? ? ? Hea |]; subst.
        apply app_ne_l. exact (Hal1 a Hea). }
      split; [eapply ext_trans; [apply ext_finish | exact Hext1] |].
      split; [intros a Ha; rewrite finish_alarms; exact (Hal a Ha) |].
      intros z0 Hz0.
      inversion Hz0 as [| | | | | | | | | | ? ? z1 Hz1]; subst.
      destruct (Hval1 z1 Hz1) as [HV1 [v [rc1 [Hv0 [_ [Hw [Hfr1 [_ [Hvol1 _]]]]]]]]].
      try rewrite Hv1 in Hv0. inversion Hv0; subst v.
      apply finish_val_post; [exact HV1 | | | exact Hal | | exact I | exact Hz0].
      * intros t Ht. inversion Ht; subst. apply cast_abs_wf; auto.
      * intros z' Hz'. inversion Hz' as [| | | | | | | | | | ? ? z1' Hz1']; subst.
        destruct (Hruns1 z1' Hz1') as [Hg Hw']. eexists; split; [reflexivity |].
        apply cast_abs_sound; auto.
      * intros Hvol. rewrite <- Hvol1 in Hvol.
        pose proof (vsound_find _ _ _ _ _ HV1 Hfr1) as Hr1.
        apply det_cast; [exact (rs_det _ _ _ _ Hr1 Hvol) | exists z1; exact Hz1].
Qed.
