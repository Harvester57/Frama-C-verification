(** * SpecExt: behaviors, specification transfer and library fallback.

    - Part 1: active behaviors (active_behaviors.ml) and the statuses of
      the clauses of a behavior.  A clause [P] of a behavior with
      [assumes A] states [A ==> P]: its status is [st_implies] of the
      status of [A] and of the status of [P] in the states where [A] may
      hold.  Upstream [refine_active] (transfer_logic.ml:398-401) treats an
      Unknown [assumes] as active on the per-behavior route and emits the
      raw status of [P]; [interp_annot] (transfer_logic.ml:553-587) does
      the same for [for b:] code annotations.
    - Part 2: postconditions under [-eva-use-spec]: the post-state comes
      from the [assigns] clauses of the specification, not from the body,
      so the status of an [ensures] clause is only valid under the
      hypothesis that the body satisfies them.  Upstream
      [emit_postcond_status] (transfer_logic.ml:54-56, 81) emits it with no
      hypothesis.
    - Part 3: [assigns ... \from] checked against the dependencies computed
      by From (logic_inout.ml:148-193).  Upstream looks the dependencies
      up at the under-approximation of the assigned lvalue.
    - Part 4: the value of [\result] of a function without body
      (library_functions.ml [returned_value], cvalue_domain.ml:325-329)
      joined with the contents of its [\from] clause. *)

From Stdlib Require Import ZArith List Bool Lia.
From LogicEvalExtVerified Require Import ExtCommon.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: behaviors                                                         *)
(** ========================================================================= *)

(** [Active_behaviors.active_behaviors]: the behaviors whose [assumes] is
    not surely false. *)
Definition active_behaviors (assumes : list status) : list bool :=
  map (fun s => negb (status_eqb s SFalse)) assumes.

Theorem active_behaviors_sound : forall {St : Type} (S : St -> Prop) (As : list (St -> Prop)) sts,
  Forall2 (fun A s => status_sound S A s) As sts ->
  forall i A, nth_error As i = Some A ->
  (exists x, S x /\ A x) ->
  nth_error (active_behaviors sts) i = Some true.
Proof.
  intros St S As sts H. induction H as [| A0 s0 As' sts' H0 Hr IH]; intros i A Hi Hex.
  - destruct i; discriminate.
  - destruct i as [| i]; simpl in Hi |- *.
    + inversion Hi; subst A0. destruct Hex as [x [Hx HA]].
      destruct s0; simpl in *; try reflexivity. exfalso. exact (H0 x Hx HA).
    + exact (IH i A Hi Hex).
Qed.

(** Status emitted for a clause of a behavior, from the status [a] of its
    [assumes] in the states [S] and the status [p] of the clause in the
    states [SA] where the evaluation reduced [S] by the [assumes]. *)
Definition emitter_spec (emit : status -> status -> status) : Prop :=
  forall (S SA A P : Z * Z -> Prop) a p,
    status_sound S A a ->
    (forall x, S x -> A x -> SA x) ->
    status_sound SA P p ->
    status_sound S (fun x => A x -> P x) (emit a p).

(** Verified emission. *)
Definition behavior_clause_status (a p : status) : status := st_implies a p.

Theorem behavior_clause_status_satisfies_spec : emitter_spec behavior_clause_status.
Proof.
  intros S SA A P a p Ha Hsub Hp. unfold behavior_clause_status.
  exact (st_implies_sound S SA A P a p Ha Hsub Hp).
Qed.

(** Upstream per-behavior route: [refine_active] answers [active = true]
    for an Unknown [assumes] (transfer_logic.ml:398-401), and the raw
    status of the clause is emitted. *)
Definition refine_active (per_behavior : bool) (a : status) : option bool :=
  match a with
  | STrue => Some true
  | SFalse => None
  | SUnknown => Some per_behavior
  end.

Definition per_behavior_status_upstream (a p : status) : status :=
  match refine_active true a with
  | None => STrue
  | Some true => p
  | Some false => st_weaken p
  end.

(** Upstream [interp_annot] for [for b: assert P] with an Unknown
    [assumes]: no reduction, then [emit code_annot res] with the raw
    status. *)
Definition for_behavior_annot_upstream (in_behavior p : status) : status :=
  match in_behavior with
  | SFalse => STrue
  | _ => p
  end.

(** Verified: the status of [for b: P] is the status of [assumes_b ==> P]. *)
Definition for_behavior_annot (in_behavior p : status) : status := st_implies in_behavior p.

Theorem for_behavior_annot_satisfies_spec : emitter_spec for_behavior_annot.
Proof. exact behavior_clause_status_satisfies_spec. Qed.

(** The witness of the live reproducers: [a == b] in every state,
    [assumes a != b], clause [a == 5] (or [a == 7]). *)
Definition eq_states (x : Z * Z) : Prop := fst x = snd x /\ 0 <= fst x <= 1.
Definition assumes_ne (x : Z * Z) : Prop := fst x <> snd x.
Definition clause_a_is (k : Z) (x : Z * Z) : Prop := fst x = k.

Lemma witness_inputs : forall k, 1 < k ->
  status_sound eq_states assumes_ne SUnknown /\
  (forall x, eq_states x -> assumes_ne x -> eq_states x) /\
  status_sound eq_states (clause_a_is k) SFalse.
Proof.
  intros k Hk. split; [exact I | split; [auto |]].
  intros [a b] [_ Hr] Hc. unfold clause_a_is in Hc. simpl in *. lia.
Qed.

Lemma vacuous_clause : forall k, status_sound eq_states (fun x => assumes_ne x -> clause_a_is k x) STrue.
Proof. intros k [a b] [Heq _] Hne. exfalso. exact (Hne Heq). Qed.

(** ========================================================================= *)
(** Part 2: postconditions under [-eva-use-spec]                              *)
(** ========================================================================= *)

(** States are pairs (pre-state, post-state) of one integer global. *)
Definition use_spec_spec (emit : status -> bool -> option emission) : Prop :=
  forall (Pre : Z -> Prop) (body assigns_ok E : Z -> Z -> Prop) e assigns_verified,
    (assigns_verified = true -> forall s s', Pre s -> body s s' -> assigns_ok s s') ->
    status_sound (fun p => Pre (fst p) /\ assigns_ok (fst p) (snd p)) (fun p => E (fst p) (snd p)) e ->
    consolidate (emit e assigns_verified) = CValid ->
    forall s s', Pre s -> body s s' -> E s s'.

(** Upstream [PostUseSpec]: emitted like [PostBody], with no hypothesis. *)
Definition use_spec_post_upstream (e : status) (_assigns_verified : bool) : option emission :=
  Some (mk_emission e []).

(** Verified: the status depends on the [assigns] clauses it was computed
    from. *)
Definition use_spec_post (e : status) (assigns_verified : bool) : option emission :=
  Some (mk_emission e [assigns_verified]).

Theorem use_spec_post_satisfies_spec : use_spec_spec use_spec_post.
Proof.
  intros Pre body assigns_ok E e av Hav He Hc s s' Hs Hb.
  apply consolidate_valid in Hc as [Hst Hh]. simpl in Hst, Hh. subst e.
  rewrite andb_true_r in Hh. subst av.
  exact (He (s, s') (conj Hs (Hav eq_refl s s' Hs Hb))).
Qed.

(** ========================================================================= *)
(** Part 3: [assigns ... \from] against From                                  *)
(** ========================================================================= *)

(** [deps w]: the inputs on which From says that the location [w] depends
    after the call.  [under] and [over] approximate the locations of the
    assigned lvalue; [stated] are the locations of the [\from] clause. *)
Definition incl_b (l1 l2 : list Z) : bool := forallb (fun x => existsb (Z.eqb x) l2) l1.

Lemma incl_b_sound : forall l1 l2, incl_b l1 l2 = true -> incl l1 l2.
Proof.
  intros l1 l2 H x Hx. unfold incl_b in H. rewrite forallb_forall in H.
  specialize (H x Hx). apply existsb_exists in H as [y [Hy E]].
  apply Z.eqb_eq in E. subst y. exact Hy.
Qed.

Definition found_deps (deps : Z -> list Z) (zone : list Z) : list Z :=
  flat_map deps zone.

(** Upstream [check_from]: the dependencies are looked up at the
    under-approximated zone. *)
Definition check_from_upstream (under over stated : list Z) (deps : Z -> list Z) : status :=
  if incl_b (found_deps deps under) stated then STrue else SUnknown.

(** Verified: they are looked up at the over-approximated zone. *)
Definition check_from (under over stated : list Z) (deps : Z -> list Z) : status :=
  if incl_b (found_deps deps over) stated then STrue else SUnknown.

(** Specification: a valid [\from] clause bounds the dependencies of
    every location the clause may assign. *)
Definition from_spec (check : list Z -> list Z -> list Z -> (Z -> list Z) -> status) : Prop :=
  forall under over stated deps,
    incl under over ->
    check under over stated deps = STrue ->
    forall w, In w over -> incl (deps w) stated.

Theorem check_from_satisfies_spec : from_spec check_from.
Proof.
  intros under over stated deps _ H w Hw x Hx. unfold check_from in H.
  destruct (incl_b _ _) eqn:E; [| discriminate].
  apply (incl_b_sound _ _ E). apply in_flat_map. exists w. split; assumption.
Qed.

(** ========================================================================= *)
(** Part 4: [\result] of a function without body                              *)
(** ========================================================================= *)

Inductive rtype : Type := RInt | RFloat | RPtr | RStructArith | RStructPtr.

(** Abstract value: may it be any integer, and the bases it may point to
    (base [0] is [NULL]). *)
Record rval : Type := mk_rval { rv_int : bool; rv_bases : list Z }.

(** [Library_functions.returned_value]: the initial value of [\result]. *)
Definition returned_value (t : rtype) : rval :=
  match t with
  | RInt | RFloat | RStructArith => mk_rval true []
  | RPtr | RStructPtr => mk_rval false [0]
  end.

(** [assigns \result \from args]: weak update ([~exact:false]) with the
    contents of the [\from] arguments, topified. *)
Definition result_after_from (t : rtype) (from_vals : list rval) : rval :=
  let init := returned_value t in
  mk_rval (rv_int init || existsb rv_int from_vals || negb (match t with RPtr | RStructPtr => true | _ => false end))
          (rv_bases init ++ flat_map rv_bases from_vals).

(** A concrete result consistent with the specification: an integer, or
    [NULL], or a pointer into a base the [\from] arguments may point to. *)
Inductive cresult : Type := CInt (z : Z) | CPtr (b : Z) (o : Z).

Definition rgamma (v : rval) (c : cresult) : Prop :=
  match c with
  | CInt _ => rv_int v = true
  | CPtr b _ => In b (rv_bases v)
  end.

Definition from_consistent (t : rtype) (from_vals : list rval) (c : cresult) : Prop :=
  match c with
  | CInt _ => (match t with RPtr | RStructPtr => existsb rv_int from_vals = true | _ => True end)
  | CPtr b _ =>
      (b = 0 /\ (match t with RPtr | RStructPtr => True | _ => False end))
      \/ exists v, In v from_vals /\ In b (rv_bases v)
  end.

Theorem result_after_from_sound : forall t from_vals c,
  from_consistent t from_vals c -> rgamma (result_after_from t from_vals) c.
Proof.
  intros t from_vals [z | b o] H; unfold result_after_from, rgamma; simpl.
  - destruct t; simpl in *; try reflexivity; rewrite H; reflexivity.
  - apply in_or_app. destruct H as [[-> Ht] | [v [Hv Hb]]].
    + left. destruct t; simpl in *; try contradiction; left; reflexivity.
    + right. apply in_flat_map. exists v. split; assumption.
Qed.
