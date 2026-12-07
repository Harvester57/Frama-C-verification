(** * UpstreamModels: local decisions of the upstream evaluator.

    Each section isolates one decision of [legacy/eval_terms.ml],
    [legacy/eval_op.ml] or [engine/transfer_logic.ml] (Frama-C 34.0~beta)
    that sits outside the deep-embedded fragment of [LogicTypes]: set
    results with their may-be-empty flag, [\subset], set comprehensions,
    alignment, casts to [_Bool] and from floating-point values, the
    initialization of aggregates, the label and the const shortcut of
    [\valid], and the status of behavior clauses.

    For each decision the file gives the verified operation with its
    soundness theorem, and the [_upstream] transcription of the code,
    on which no theorem is stated here: [NegativeWitnesses] refutes them. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice IvalArith IvalBackward IvalBitwise.
From OffsetmapVerified Require Import BitVal TrOffset.
From ModelVerified Require Import ModelTypes.
From LogicEvalVerified Require Import LogicTypes MemPredicates EvalTerms SpecTransfer.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Reduction by a negated existential (eval_terms.ml:2388-2397)              *)
(** ========================================================================= *)

Definition pop_var (A A1 : aenv) : aenv :=
  mk_aenv (ae_env A1) (ae_here A1) (ae_pre A1) (ae_vars A).

(** Upstream binds the variable and reduces by the body assumed true,
    for [\forall] assumed true and for [\exists] assumed false alike. *)
Definition reduce_nexists_upstream (A : aenv) (lo hi : Z) (q : pred) : option aenv :=
  option_map (pop_var A)
    (reduce_rec (ae_push (IvalSpec.inject_range (Some lo) (Some hi)) A) true q).

Definition reduce_nexists (A : aenv) (lo hi : Z) (q : pred) : option aenv :=
  reduce A false (PExists lo hi q).

Definition nexists_reduce_spec (red : aenv -> Z -> Z -> pred -> option aenv) : Prop :=
  forall A E lo hi q,
    wf_aenv A -> gamma_env A E -> peval E (PExists lo hi q) = Some false ->
    exists A', red A lo hi q = Some A' /\ gamma_env A' E.

Theorem reduce_nexists_sound : nexists_reduce_spec reduce_nexists.
Proof.
  intros A E lo hi q W G H.
  destruct (reduce_sound (PExists lo hi q) A E false W G H) as [A' [R [_ G']]].
  exists A'. split; assumption.
Qed.

(** ========================================================================= *)
(** Reduction by an alignment (eval_terms.ml:2331-2347)                       *)
(** ========================================================================= *)

Definition aligned_itv (n : Z) : itv := IvalSpec.mk_itv None None 0 n.

Definition reduce_aligned (pos : bool) (i : itv) (n : Z) : IvalSpec.or_bottom itv :=
  if pos then IvalLattice.narrow i (aligned_itv n) else IvalSpec.Value i.

(** Upstream does not read the polarity. *)
Definition reduce_aligned_upstream (pos : bool) (i : itv) (n : Z) : IvalSpec.or_bottom itv :=
  IvalLattice.narrow i (aligned_itv n).

Definition aligned_reduce_spec
    (red : bool -> itv -> Z -> IvalSpec.or_bottom itv) : Prop :=
  forall pos i n x,
    0 < n -> iwf i -> igamma i x -> (x mod n =? 0) = pos ->
    exists t, red pos i n = IvalSpec.Value t /\ igamma t x.

Lemma aligned_itv_wf : forall n, 0 < n -> iwf (aligned_itv n).
Proof. intros n Hn. unfold IvalSpec.wf, aligned_itv. simpl. repeat split; lia. Qed.

Theorem reduce_aligned_sound : aligned_reduce_spec reduce_aligned.
Proof.
  intros pos i n x Hn Wi Gx Hp. unfold reduce_aligned. destruct pos.
  - apply IvalLattice.narrow_sound; try assumption; [apply aligned_itv_wf; exact Hn|].
    apply Z.eqb_eq in Hp. unfold IvalSpec.gamma, aligned_itv. simpl.
    repeat split; try exact I. exact Hp.
  - exists i. split; [reflexivity | exact Gx].
Qed.

(** ========================================================================= *)
(** Set results and \subset (eval_terms.ml:411-417, 2772-2788)                *)
(** ========================================================================= *)

(** Result of the evaluation of a set of integers: an over-approximation,
    an under-approximation ([None] is bottom) and the flag [sr_empty],
    which says that the set may be empty. *)
Record set_res : Type := mk_set_res {
  sr_over : option itv;
  sr_under : option itv;
  sr_empty : bool
}.

Definition ogamma (o : option itv) (x : Z) : Prop :=
  match o with
  | Some i => igamma i x
  | None => Logic.False
  end.

Definition owf (o : option itv) : Prop :=
  match o with
  | Some i => iwf i
  | None => Logic.True
  end.

Definition wf_set (r : set_res) : Prop := owf (sr_over r) /\ owf (sr_under r).

Definition gamma_set (r : set_res) (S : list Z) : Prop :=
  (forall x, In x S -> ogamma (sr_over r) x) /\
  (forall x, ogamma (sr_under r) x -> In x S) /\
  (sr_empty r = false -> S <> []).

Definition o_is_bottom (a : option itv) : bool :=
  match a with
  | None => true
  | Some _ => false
  end.

Definition o_included (a b : option itv) : bool :=
  match a, b with
  | None, _ => true
  | Some _, None => false
  | Some x, Some y => IvalSpec.is_included x y
  end.

Definition o_intersects (a b : option itv) : bool :=
  match a, b with
  | Some x, Some y =>
      match IvalLattice.narrow x y with
      | IvalSpec.Value _ => true
      | IvalSpec.Bottom => false
      end
  | _, _ => false
  end.

Definition o_mem (z : Z) (o : option itv) : bool :=
  match o with
  | Some i => IvalSpec.mem z i
  | None => false
  end.

Definition subset_upstream (l r : set_res) : status :=
  if sr_empty r then
    if o_is_bottom (sr_over l) then STrue
    else if negb (o_is_bottom (sr_under l) || sr_empty l) then SFalse
    else SUnknown
  else if o_included (sr_over l) (sr_under r) then STrue
  else if negb (o_included (sr_under l) (sr_over r))
          || negb (o_intersects (sr_over l) (sr_over r))
  then SFalse
  else SUnknown.

(** An element of a well-formed interval. *)
Definition witness (u : itv) : Z :=
  match IvalSpec.min u with
  | Some a => a
  | None =>
      match IvalSpec.max u with
      | Some b => b
      | None => IvalSpec.rem u
      end
  end.

Lemma witness_gamma : forall u, iwf u -> igamma u (witness u).
Proof.
  intros [mn mx r m]. unfold IvalSpec.wf, IvalSpec.gamma, witness. simpl.
  intros (Hm & Hr & Hmn & Hmx & Hle).
  destruct mn as [a|]; destruct mx as [b|]; simpl; repeat split; try lia; try assumption.
  apply Z.mod_small. lia.
Qed.

Definition subset_status (l r : set_res) : status :=
  if o_included (sr_over l) (sr_under r) then STrue
  else
    match sr_under l with
    | Some u => if o_mem (witness u) (sr_over r) then SUnknown else SFalse
    | None => SUnknown
    end.

Definition subset_b (L R : list Z) : bool :=
  forallb (fun x => existsb (Z.eqb x) R) L.

Definition subset_sound_spec (f : set_res -> set_res -> status) : Prop :=
  forall l r L R,
    wf_set l -> wf_set r -> gamma_set l L -> gamma_set r R ->
    status_sound (f l r) (Some (subset_b L R)).

Theorem subset_status_sound : subset_sound_spec subset_status.
Proof.
  intros l r L R [Wlo Wlu] [Wro Wru] [Glo [Glu _]] [Gro [Gru _]].
  unfold subset_status. destruct (o_included (sr_over l) (sr_under r)) eqn:Ei.
  - simpl. f_equal. unfold subset_b. apply forallb_forall. intros x Hx.
    apply existsb_exists. exists x. split; [|apply Z.eqb_refl].
    apply Gru. specialize (Glo x Hx).
    destruct (sr_over l) as [a|]; [|exact (False_ind _ Glo)].
    destruct (sr_under r) as [b|]; [|discriminate].
    exact (IvalSpec.is_included_sound a b Wlo Wru Ei x Glo).
  - destruct (sr_under l) as [u|] eqn:Eu; [|exact I].
    destruct (o_mem (witness u) (sr_over r)) eqn:Em; [exact I|].
    simpl. f_equal. destruct (subset_b L R) eqn:Hs; [|reflexivity]. exfalso.
    unfold subset_b in Hs. rewrite forallb_forall in Hs.
    assert (Hw : In (witness u) L).
    { apply Glu. simpl. apply witness_gamma. exact Wlu. }
    specialize (Hs _ Hw). apply existsb_exists in Hs. destruct Hs as [y [Hy Heq]].
    apply Z.eqb_eq in Heq. subst y. specialize (Gro _ Hy).
    destruct (sr_over r) as [i|]; [|exact (False_ind _ Gro)].
    apply (proj2 (IvalSpec.mem_iff (witness u) i)) in Gro. unfold o_mem in Em. congruence.
Qed.

(** ========================================================================= *)
(** Set comprehensions and \separated (eval_terms.ml:1350-1357, 2660-2695)    *)
(** ========================================================================= *)

(** [{ t | integer i; c }]: the set of [t] when [c] holds, empty otherwise.
    Upstream keeps the under-approximation of [t]. *)
Definition comprehension_upstream (body : set_res) : set_res :=
  mk_set_res (sr_over body) (sr_under body) true.

Definition comprehension (body : set_res) : set_res :=
  mk_set_res (sr_over body) None true.

Definition comprehension_spec (f : set_res -> set_res) : Prop :=
  forall body S (c : bool), gamma_set body S -> gamma_set (f body) (if c then S else []).

Theorem comprehension_sound : comprehension_spec comprehension.
Proof.
  intros body S c [Go [Gu Ge]]. unfold comprehension, gamma_set. simpl.
  split; [|split].
  - intros x Hx. destruct c; [apply Go; exact Hx | destruct Hx].
  - intros x [].
  - discriminate.
Qed.

(** Separation of two sets of byte offsets in one base. *)
Definition set_separated (l r : set_res) : status :=
  if negb (o_intersects (sr_over l) (sr_over r)) then STrue
  else
    match sr_under l, sr_under r with
    | Some u, Some v => if witness u =? witness v then SFalse else SUnknown
    | _, _ => SUnknown
    end.

Definition disjoint_b (L R : list Z) : bool :=
  forallb (fun x => negb (existsb (Z.eqb x) R)) L.

Theorem set_separated_sound : forall l r L R,
  wf_set l -> wf_set r -> gamma_set l L -> gamma_set r R ->
  status_sound (set_separated l r) (Some (disjoint_b L R)).
Proof.
  intros l r L R [Wlo Wlu] [Wro Wru] [Glo [Glu _]] [Gro [Gru _]].
  unfold set_separated. destruct (o_intersects (sr_over l) (sr_over r)) eqn:Ei; simpl.
  - destruct (sr_under l) as [u|] eqn:Eu; [|exact I].
    destruct (sr_under r) as [v|] eqn:Ev; [|exact I].
    destruct (witness u =? witness v) eqn:Ew; [|exact I].
    simpl. f_equal. destruct (disjoint_b L R) eqn:Hd; [|reflexivity]. exfalso.
    unfold disjoint_b in Hd. rewrite forallb_forall in Hd.
    assert (Hl : In (witness u) L) by (apply Glu; simpl; apply witness_gamma; exact Wlu).
    assert (Hr : In (witness v) R) by (apply Gru; simpl; apply witness_gamma; exact Wru).
    specialize (Hd _ Hl). apply negb_true_iff in Hd.
    assert (Ht : existsb (Z.eqb (witness u)) R = true).
    { apply existsb_exists. exists (witness v). split; [exact Hr | exact Ew]. }
    congruence.
  - f_equal. unfold disjoint_b. apply forallb_forall. intros x Hx.
    apply negb_true_iff. destruct (existsb (Z.eqb x) R) eqn:He; [|reflexivity]. exfalso.
    apply existsb_exists in He. destruct He as [y [Hy Heq]]. apply Z.eqb_eq in Heq. subst y.
    specialize (Glo _ Hx). specialize (Gro _ Hy).
    destruct (sr_over l) as [a|]; [|exact (False_ind _ Glo)].
    destruct (sr_over r) as [b|]; [|exact (False_ind _ Gro)]. unfold o_intersects in Ei.
    destruct (IvalLattice.narrow_sound a b Wlo Wro x Glo Gro) as [t [Et _]].
    rewrite Et in Ei. discriminate.
Qed.

(** ========================================================================= *)
(** Reduction by !\initialized (eval_terms.ml:2357-2377, eval_op.ml:70-117)   *)
(** ========================================================================= *)

(** Initialization of one binding of the offsetmap of an aggregate. *)
Inductive iflag : Type :=
| FInit
| FUninit
| FMaybe.

Definition gamma_flag (f : iflag) (b : bool) : Prop :=
  match f with
  | FInit => b = true
  | FUninit => b = false
  | FMaybe => Logic.True
  end.

(** Upstream reduces every binding to its uninitialized part, and the
    state is bottom as soon as one of them has none. *)
Fixpoint reduce_not_initialized_upstream (l : list iflag) : option (list iflag) :=
  match l with
  | [] => Some []
  | FInit :: _ => None
  | _ :: r => option_map (cons FUninit) (reduce_not_initialized_upstream r)
  end.

Definition reduce_not_initialized (l : list iflag) : option (list iflag) :=
  match l with
  | [FInit] => None
  | [_] => Some [FUninit]
  | _ => Some l
  end.

Definition not_initialized_spec (red : list iflag -> option (list iflag)) : Prop :=
  forall l bs,
    Forall2 gamma_flag l bs -> forallb (fun b => b) bs = false ->
    exists l', red l = Some l' /\ Forall2 gamma_flag l' bs.

Theorem reduce_not_initialized_sound : not_initialized_spec reduce_not_initialized.
Proof.
  intros l bs H Hn. destruct H as [|f b l bs Hf Hr].
  - exists []. split; [reflexivity | constructor].
  - destruct Hr as [|g c l bs Hg Hr].
    + simpl in Hn. rewrite andb_true_r in Hn. subst b.
      destruct f; simpl in Hf; try discriminate;
        (exists [FUninit]; split; [reflexivity | constructor; [reflexivity | constructor]]).
    + exists (f :: g :: l). split; [destruct f; reflexivity|].
      constructor; [exact Hf|]. constructor; assumption.
Qed.

(** ========================================================================= *)
(** Cast to _Bool (eval_terms.ml:1178-1189, 548-563)                          *)
(** ========================================================================= *)

Definition cast_bool (src_bits : Z) (src_signed : bool) (i : itv) : itv :=
  lnot_itv (lnot_itv i).

(** Upstream tests whether the cast is a no-op on integer ranges first,
    and [_Bool] has the range of an 8-bit unsigned type. *)
Definition cast_bool_upstream (src_bits : Z) (src_signed : bool) (i : itv) : itv :=
  if negb src_signed && (src_bits <=? 8) then i else lnot_itv (lnot_itv i).

Definition cast_bool_spec (f : Z -> bool -> itv -> itv) : Prop :=
  forall src_bits src_signed i x,
    iwf i -> igamma i x -> igamma (f src_bits src_signed i) (if x =? 0 then 0 else 1).

Theorem cast_bool_sound : cast_bool_spec cast_bool.
Proof.
  intros sb sg i x Wi Gx. unfold cast_bool.
  pose proof (lnot_itv_sound (lnot_itv i) _ (lnot_itv_wf i) (lnot_itv_sound i x Wi Gx)) as H.
  destruct (x =? 0); exact H.
Qed.

(** ========================================================================= *)
(** Type of \block_length (eval_terms.ml:1322, 524-534)                       *)
(** ========================================================================= *)

Definition is_integral (ty : lty) : bool :=
  match ty with
  | LPtr => false
  | _ => true
  end.

(** [infer_binop_res_type] on [%], shifts and bitwise operators: the
    assertion on the type of the left operand is the [None] result. *)
Definition int_only_res_type (ty : lty) : option lty :=
  if is_integral ty then Some int_ty else None.

Definition block_length_etype_upstream : lty := LPtr.
Definition block_length_etype : lty := etype (TBlockLength (TAddr 0 0)).

Definition block_length_total_spec (ty : lty) : Prop := int_only_res_type ty <> None.

Theorem block_length_etype_sound : block_length_total_spec block_length_etype.
Proof. discriminate. Qed.

(** ========================================================================= *)
(** Cast of a floating-point value to an integer type (eval_terms.ml:786-791) *)
(** ========================================================================= *)

Definition int_range (bits : Z) : itv :=
  IvalSpec.inject_range (Some (- 2 ^ (bits - 1))) (Some (2 ^ (bits - 1) - 1)).

(** The operand is the interval of the truncated values.  Upstream keeps
    the part that fits, with no alarm ([None]) for the rest. *)
Definition cast_f2i_upstream (bits : Z) (i : itv) : option itv :=
  match IvalLattice.narrow i (int_range bits) with
  | IvalSpec.Value t => Some t
  | IvalSpec.Bottom => None
  end.

Definition cast_f2i (bits : Z) (i : itv) : option itv :=
  if IvalSpec.is_included i (int_range bits) then Some i else None.

(** A result without alarm contains the value of every operand. *)
Definition cast_f2i_spec (f : Z -> itv -> option itv) : Prop :=
  forall bits i r x, iwf i -> igamma i x -> f bits i = Some r -> igamma r x.

Theorem cast_f2i_sound : cast_f2i_spec cast_f2i.
Proof.
  intros bits i r x Wi Gx H. unfold cast_f2i in H.
  destruct (IvalSpec.is_included i (int_range bits)); [|discriminate].
  inversion H; subst. exact Gx.
Qed.

(** ========================================================================= *)
(** Integer variable compared with a real (eval_terms.ml:1881-1883)           *)
(** ========================================================================= *)

Inductive num : Type :=
| NInt (i : itv)
| NFloat.

(** [Ival.narrow] of an integer with a float returns the float. *)
Definition narrow_by_real_upstream (v : num) : num := NFloat.
Definition narrow_by_real (v : num) : num := v.

(** [Ival.add_int] asserts that its operands are integers. *)
Definition num_add_int (v : num) (k : Z) : option num :=
  match v with
  | NInt i => Some (NInt (IvalArith.add i (IvalSpec.inject_singleton k)))
  | NFloat => None
  end.

Definition narrow_by_real_spec (red : num -> num) : Prop :=
  forall i k, num_add_int (red (NInt i)) k <> None.

Theorem narrow_by_real_sound : narrow_by_real_spec narrow_by_real.
Proof. intros i k. discriminate. Qed.

(** ========================================================================= *)
(** \valid on a pointer to const (eval_terms.ml:2509-2512)                    *)
(** ========================================================================= *)

Definition valid_const_upstream (is_const : bool) (env : model_env) (w : bool) (es : Z)
    (l : list (base_id * itv)) (il ih : itv) : status :=
  if w && is_const then SFalse else a_valid env w es l il ih.

Definition valid_const (is_const : bool) (env : model_env) (w : bool) (es : Z)
    (l : list (base_id * itv)) (il ih : itv) : status :=
  a_valid env w es l il ih.

Definition valid_const_spec
    (f : bool -> model_env -> bool -> Z -> list (base_id * itv) -> itv -> itv -> status)
  : Prop :=
  forall is_const env w es pl il ih b o l h,
    iwf il -> iwf ih ->
    (exists i, In (b, i) pl /\ igamma i o) -> igamma il l -> igamma ih h ->
    status_sound (f is_const env w es pl il ih) (Some (c_valid env w es b o l h)).

Theorem valid_const_sound : valid_const_spec valid_const.
Proof. intros is_const. apply a_valid_sound. Qed.

(** ========================================================================= *)
(** Label of \valid (eval_terms.ml:2498-2501)                                 *)
(** ========================================================================= *)

Definition valid_at_upstream (env_here env_at : model_env) (w : bool) (es : Z)
    (l : list (base_id * itv)) (il ih : itv) : status :=
  a_valid env_here w es l il ih.

Definition valid_at (env_here env_at : model_env) (w : bool) (es : Z)
    (l : list (base_id * itv)) (il ih : itv) : status :=
  a_valid env_at w es l il ih.

Definition valid_at_spec
    (f : model_env -> model_env -> bool -> Z -> list (base_id * itv) -> itv -> itv -> status)
  : Prop :=
  forall env_here env_at w es pl il ih b o l h,
    iwf il -> iwf ih ->
    (exists i, In (b, i) pl /\ igamma i o) -> igamma il l -> igamma ih h ->
    status_sound (f env_here env_at w es pl il ih) (Some (c_valid env_at w es b o l h)).

Theorem valid_at_sound : valid_at_spec valid_at.
Proof. intros env_here. apply a_valid_sound. Qed.

(** ========================================================================= *)
(** Status of a behavior clause (transfer_logic.ml:398-445)                   *)
(** ========================================================================= *)

(** Upstream emits the status of the clause as evaluated, unless the
    behavior is known to be inactive. *)
Definition behavior_clause_status_upstream (sa se : status) : status :=
  match sa with
  | SFalse => STrue
  | _ => se
  end.

Definition behavior_clause_status (sa se : status) : status :=
  match sa with
  | STrue => se
  | SFalse => STrue
  | SUnknown =>
      match se with
      | STrue => STrue
      | _ => SUnknown
      end
  end.

Definition behavior_clause_spec (f : status -> status -> status) : Prop :=
  forall sa se a e,
    status_sound sa a -> status_sound se e -> status_sound (f sa se) (kor (knot a) e).

Theorem behavior_clause_status_sound : behavior_clause_spec behavior_clause_status.
Proof.
  intros [] [] a e Ha He; simpl in *; subst; simpl; try exact I; try reflexivity;
    destruct a as [[]|]; simpl; try reflexivity; destruct e as [[]|]; reflexivity.
Qed.
