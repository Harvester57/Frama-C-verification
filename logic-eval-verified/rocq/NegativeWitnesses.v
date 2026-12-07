(** * NegativeWitnesses: catalogue of the behaviours of the Frama-C 34.0~beta
    Eva logic evaluation ([legacy/eval_terms.ml], [legacy/eval_op.ml],
    [engine/transfer_logic.ml]) that the verified LogicEval_core does not
    reproduce.

    Every entry has a stem.  Its theorems are named after the stem only:
    - [refute_<stem>]: the faithful model of the upstream behaviour
      violates a specification predicate (statement of the form
      [~ spec op], proved on a concrete, computed instance);
    - [fixed_<stem>_satisfies_spec]: the positive counterpart, for every
      input, proved for the verified LogicEval_core operation;
    - [companion_<stem>_<what>]: a concrete instance or consequence.
    Every theorem of this file is closed under the global context.

    Machine-readable witness catalogue (read by verify.sh):

    WITNESS stem=bnot_unsigned_etype class=bug lines=eval_terms.ml:1115-1123,1191-1199,524-534 diff=live_bnot_unsigned_etype
    WITNESS stem=nexists_positive_reduce class=bug lines=eval_terms.ml:2388-2397 diff=live_nexists_positive_reduce
    WITNESS stem=not_aligned_reduce class=bug lines=eval_terms.ml:2331-2347 diff=live_not_aligned_reduce
    WITNESS stem=subset_maybe_empty class=bug lines=eval_terms.ml:2772-2788,1129-1176 diff=live_subset_maybe_empty
    WITNESS stem=not_initialized_aggregate class=bug lines=eval_terms.ml:2357-2377,eval_op.ml:70-117 diff=live_not_initialized_aggregate
    WITNESS stem=bool_cast_noop class=bug lines=eval_terms.ml:1178-1189,548-563,567-591 diff=live_bool_cast_noop
    WITNESS stem=block_length_etype_crash class=bug lines=eval_terms.ml:1322,524-534,cvalue_forward.ml:483-492 diff=live_block_length_etype_crash
    WITNESS stem=float_to_int_cast_range class=bug lines=eval_terms.ml:777-799 diff=live_float_to_int_cast_range
    WITNESS stem=integer_var_real_narrow_crash class=bug lines=eval_terms.ml:1881-1883,2124-2129 diff=live_integer_var_real_narrow_crash
    WITNESS stem=valid_const_empty class=bug lines=eval_terms.ml:2509-2512 diff=live_valid_const_empty
    WITNESS stem=valid_label_ignored class=bug lines=eval_terms.ml:2498-2501,2319-2326 diff=live_valid_label_ignored
    WITNESS stem=inactive_behavior_invalid class=bug lines=transfer_logic.ml:398-402,417-445,450-499 diff=live_inactive_behavior_invalid
    WITNESS stem=comprehension_under_separated class=bug lines=eval_terms.ml:1350-1357,2660-2695 diff=live_comprehension_under_separated
*)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice IvalArith IvalBackward IvalBitwise.
From OffsetmapVerified Require Import BitVal TrOffset.
From ModelVerified Require Import ModelTypes.
From LogicEvalVerified Require Import
  LogicTypes MemPredicates EvalTerms SpecTransfer UpstreamModels.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Shared concrete material                                                  *)
(** ========================================================================= *)

(** One 4-byte global (base 1) holding an integer: abstractly any value of
    an interval, concretely one value. *)
Definition nw_env : model_env := fun _ => mk_base_info BKGlobal (VKnown 0 31) false.
Definition nw_env_dead : model_env := fun _ => mk_base_info BKLocal VInvalid false.

Definition nw_state (i : itv) : astate := [(1, 0, ACVal (AInt i))].
Definition nw_aenv (i : itv) : aenv := mk_aenv nw_env (nw_state i) (nw_state i) [].

Definition nw_mem (z : Z) : cmem :=
  fun b o => if (b =? 1) && (o =? 0) then Some (VInt z) else None.
Definition nw_cenv (z : Z) : cenv := mk_cenv nw_env (nw_mem z) (nw_mem z) [].

Lemma nw_state_wf : forall i, iwf i -> wf_state (nw_state i).
Proof.
  intros i Wi b o c H. change (nw_state i) with (aset 1 0 (ACVal (AInt i)) []) in H.
  rewrite afind_aset in H. destruct ((1 =? b) && (0 =? o)); [|discriminate H].
  inversion H; subst. exact Wi.
Qed.

Lemma nw_state_sound : forall i z, igamma i z -> gamma_state (nw_state i) (nw_mem z).
Proof.
  intros i z Gz b o c H. change (nw_state i) with (aset 1 0 (ACVal (AInt i)) []) in H.
  rewrite afind_aset in H. destruct ((1 =? b) && (0 =? o)) eqn:Eb; [|discriminate H].
  inversion H; subst. apply andb_true_iff in Eb. destruct Eb as [Hb Ho].
  apply Z.eqb_eq in Hb. apply Z.eqb_eq in Ho. subst.
  simpl. exists (VInt z). split; [reflexivity | exact Gz].
Qed.

Lemma nw_aenv_wf : forall i, iwf i -> wf_aenv (nw_aenv i).
Proof.
  intros i Wi. split; [apply nw_state_wf; exact Wi|].
  split; [apply nw_state_wf; exact Wi | constructor].
Qed.

Lemma nw_aenv_sound : forall i z, igamma i z -> gamma_env (nw_aenv i) (nw_cenv z).
Proof.
  intros i z Gz. split; [reflexivity|]. split; [apply nw_state_sound; exact Gz|].
  split; [apply nw_state_sound; exact Gz | constructor].
Qed.

Definition nw_range (lo hi : Z) : itv := IvalSpec.inject_range (Some lo) (Some hi).

Lemma nw_range_wf : forall lo hi, lo <= hi -> iwf (nw_range lo hi).
Proof. intros lo hi H. apply IvalSpec.inject_range_wf. exact H. Qed.

Lemma nw_range_sound : forall lo hi z, lo <= z <= hi -> igamma (nw_range lo hi) z.
Proof.
  intros lo hi z H. apply IvalSpec.inject_range_sound.
  unfold IvalSpec.bound_le, IvalSpec.bound_ge. lia.
Qed.

(** Refutes a computed membership [igamma i z] that fails on a bound. *)
Ltac nw_gamma_absurd H :=
  let G1 := fresh in let G2 := fresh in let G3 := fresh in
  destruct H as (G1 & G2 & G3); vm_compute in G1, G2, G3;
  first [ apply G1; reflexivity | apply G2; reflexivity | discriminate G3 ].

(** ========================================================================= *)
(** bnot_unsigned_etype (eval_terms.ml:1115-1123)                             *)
(** ========================================================================= *)

(** The specification of a predicate evaluator: a status [True] or [False]
    is the truth value of the predicate in every concrete state. *)
Definition eval_pred_sound_spec (ev : aenv -> pred -> status) : Prop :=
  forall p A E, wf_aenv A -> gamma_env A E -> status_sound (ev A p) (peval E p).

Definition nw_uint : itv := nw_range 0 4294967295.
Definition nw_A : aenv := nw_aenv nw_uint.
Definition nw_E : cenv := nw_cenv 5.

Lemma nw_A_wf : wf_aenv nw_A.
Proof. apply nw_aenv_wf. apply nw_range_wf. lia. Qed.

Lemma nw_A_sound : gamma_env nw_A nw_E.
Proof. apply nw_aenv_sound. apply nw_range_sound. lia. Qed.

(** [u + 0]: a term of logic type [integer] whose recorded C type is the
    [unsigned int] of its first operand. *)
Definition nw_u : term := TLoad (LInt 32 false) (TAddr 1 0).
Definition nw_u_plus_0 : term := TBinop BAdd nw_u (TConst 0).

(** [~(u + 0) < 0]: true for every unsigned [u]. *)
Definition nw_bnot_neg : pred := PRel RLt (TUnop UBNot nw_u_plus_0) (TConst 0).

Theorem fixed_bnot_unsigned_etype_satisfies_spec : eval_pred_sound_spec (apred false).
Proof. intros p A E W G. apply apred_sound; assumption. Qed.

Theorem companion_bnot_unsigned_etype_stale_type :
  etype nw_u_plus_0 = LInt 32 false.
Proof. reflexivity. Qed.

Theorem companion_bnot_unsigned_etype_concrete_true :
  peval nw_E nw_bnot_neg = Some true.
Proof. reflexivity. Qed.

Theorem companion_bnot_unsigned_etype_upstream_invalid :
  apred true nw_A nw_bnot_neg = SFalse.
Proof. vm_compute. reflexivity. Qed.

Theorem companion_bnot_unsigned_etype_fixed_valid :
  apred false nw_A nw_bnot_neg = STrue.
Proof. vm_compute. reflexivity. Qed.

Theorem refute_bnot_unsigned_etype : ~ eval_pred_sound_spec (apred true).
Proof.
  intro H. pose proof (H nw_bnot_neg nw_A nw_E nw_A_wf nw_A_sound) as S.
  rewrite companion_bnot_unsigned_etype_upstream_invalid in S.
  rewrite companion_bnot_unsigned_etype_concrete_true in S. discriminate.
Qed.

(** The assertion is used to reduce the state: the upstream status makes
    the state after it bottom, although a concrete state reaches it. *)
Definition assert_upstream (A : aenv) (p : pred) : option aenv :=
  if contradicts true (apred true A p) then None else reduce_rec A true p.

Theorem companion_bnot_unsigned_etype_upstream_stops :
  assert_upstream nw_A nw_bnot_neg = None.
Proof. vm_compute. reflexivity. Qed.

Theorem companion_bnot_unsigned_etype_fixed_continues :
  exists A', snd (annot_transfer KAssert nw_A nw_bnot_neg) = Some A' /\ gamma_env A' nw_E.
Proof.
  destruct (annot_transfer_sound KAssert nw_bnot_neg nw_A nw_E nw_A_wf nw_A_sound
              companion_bnot_unsigned_etype_concrete_true) as [A' [R [_ G]]].
  exists A'. split; assumption.
Qed.

(** ========================================================================= *)
(** nexists_positive_reduce (eval_terms.ml:2388-2397)                         *)
(** ========================================================================= *)

(** [x] in [{0; 1}] abstractly and [0] concretely; the body [x == 1]. *)
Definition nw_x_eq_1 : pred := PRel REq (TLoad int_ty (TAddr 1 0)) (TConst 1).

Theorem fixed_nexists_positive_reduce_satisfies_spec : nexists_reduce_spec reduce_nexists.
Proof. exact reduce_nexists_sound. Qed.

Theorem companion_nexists_positive_reduce_holds :
  peval (nw_cenv 0) (PExists 0 0 nw_x_eq_1) = Some false.
Proof. vm_compute. reflexivity. Qed.

(** The upstream reduction narrows [x] to the values equal to 1, and the
    concrete value 0 is not one of them. *)
Theorem refute_nexists_positive_reduce : ~ nexists_reduce_spec reduce_nexists_upstream.
Proof.
  intro H.
  destruct (H (nw_aenv (nw_range 0 1)) (nw_cenv 0) 0 0 nw_x_eq_1
              (nw_aenv_wf _ (nw_range_wf 0 1 ltac:(lia)))
              (nw_aenv_sound _ 0 (nw_range_sound 0 1 0 ltac:(lia)))
              companion_nexists_positive_reduce_holds) as [A' [R [_ [Gh _]]]].
  cbv - [IvalLattice.narrow] in R.
  match type of R with
  | context [IvalLattice.narrow ?a ?b] =>
      destruct (IvalLattice.narrow a b) as [|t] eqn:En
  end; [discriminate R|].
  injection R as R. subst A'.
  destruct (Gh 1 0 (ACVal (AInt t)) eq_refl) as [x [Hx Gx]].
  change (ce_here (nw_cenv 0) 1 0) with (Some (VInt 0)) in Hx.
  injection Hx as Hx. subst x.
  destruct (IvalLattice.narrow_complete (nw_range 0 1) (isingle 1) t
              (nw_range_wf 0 1 ltac:(lia))
              (IvalSpec.inject_singleton_wf 1) En 0 Gx) as [_ G1].
  apply single_eq in G1. discriminate.
Qed.

(** ========================================================================= *)
(** not_aligned_reduce (eval_terms.ml:2331-2347)                              *)
(** ========================================================================= *)

Theorem fixed_not_aligned_reduce_satisfies_spec : aligned_reduce_spec reduce_aligned.
Proof. exact reduce_aligned_sound. Qed.

(** Offsets [{0; 1}] of a [char *] in an [int] array, and [!\aligned(p, 4)]:
    the offset 1 satisfies it and is dropped. *)
Theorem refute_not_aligned_reduce : ~ aligned_reduce_spec reduce_aligned_upstream.
Proof.
  intro H.
  destruct (H false (nw_range 0 1) 4 1 ltac:(lia) (nw_range_wf 0 1 ltac:(lia))
              (nw_range_sound 0 1 1 ltac:(lia)) eq_refl) as [t [Et Gt]].
  unfold reduce_aligned_upstream in Et.
  destruct (IvalLattice.narrow_complete _ _ _ (nw_range_wf 0 1 ltac:(lia))
              (aligned_itv_wf 4 ltac:(lia)) Et 1 Gt) as [_ G1].
  nw_gamma_absurd G1.
Qed.

Theorem companion_not_aligned_reduce_fixed_keeps :
  reduce_aligned false (nw_range 0 1) 4 = IvalSpec.Value (nw_range 0 1).
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** subset_maybe_empty (eval_terms.ml:2772-2788)                              *)
(** ========================================================================= *)

Definition nw_sing (z : Z) : set_res :=
  mk_set_res (Some (IvalSpec.inject_singleton z)) (Some (IvalSpec.inject_singleton z)) false.

(** [(0 .. n)] with [n] in [{-1; 5}]: over-approximation [0 .. 5], bottom
    under-approximation, and the set may be empty. *)
Definition nw_0_n : set_res := mk_set_res (Some (nw_range 0 5)) None true.

Definition nw_10_20 : set_res :=
  mk_set_res (Some (nw_range 10 20)) (Some (nw_range 10 20)) false.

Lemma nw_sing_wf : forall z, wf_set (nw_sing z).
Proof. intro z. split; apply IvalSpec.inject_singleton_wf. Qed.

Lemma nw_sing_sound : forall z, gamma_set (nw_sing z) [z].
Proof.
  intro z. split; [|split].
  - intros x [<-|[]]. apply single_gamma.
  - intros x Hx. left. symmetry. apply single_eq. exact Hx.
  - discriminate.
Qed.

Lemma nw_0_n_wf : wf_set nw_0_n.
Proof. split; [apply nw_range_wf; lia | exact I]. Qed.

Lemma nw_0_n_sound : gamma_set nw_0_n [0; 1; 2; 3; 4; 5].
Proof.
  split; [|split].
  - intros x Hx. apply nw_range_sound. simpl in Hx. intuition lia.
  - intros x [].
  - discriminate.
Qed.

Theorem fixed_subset_maybe_empty_satisfies_spec : subset_sound_spec subset_status.
Proof. exact subset_status_sound. Qed.

(** [\subset(0, (0 .. n))] is true when [n = 5]. *)
Theorem refute_subset_maybe_empty : ~ subset_sound_spec subset_upstream.
Proof.
  intro H.
  pose proof (H (nw_sing 0) nw_0_n [0] [0; 1; 2; 3; 4; 5]
                (nw_sing_wf 0) nw_0_n_wf (nw_sing_sound 0) nw_0_n_sound) as S.
  vm_compute in S. discriminate.
Qed.

(** [\subset((0 .. n), (10 .. 20))] is true when [n = -1]: the second
    wrong branch, on an empty left operand. *)
Lemma nw_disjoint_ranges : forall a b c d,
  a <= b -> c <= d -> b < c ->
  o_intersects (Some (nw_range a b)) (Some (nw_range c d)) = false.
Proof.
  intros a b c d Hab Hcd Hbc. unfold o_intersects.
  destruct (IvalLattice.narrow (nw_range a b) (nw_range c d)) as [|t] eqn:En;
    [reflexivity|]. exfalso.
  pose proof (IvalLattice.narrow_wf _ _ _ (nw_range_wf a b Hab) (nw_range_wf c d Hcd) En) as Wt.
  destruct (IvalLattice.narrow_complete _ _ _ (nw_range_wf a b Hab) (nw_range_wf c d Hcd)
              En _ (witness_gamma t Wt)) as [G1 G2].
  apply IvalSpec.inject_range_sound in G1. apply IvalSpec.inject_range_sound in G2.
  unfold IvalSpec.bound_le, IvalSpec.bound_ge in *. lia.
Qed.

Theorem companion_subset_maybe_empty_left :
  subset_upstream nw_0_n nw_10_20 = SFalse /\ subset_b [] [10; 20] = true.
Proof.
  split; [|reflexivity].
  unfold subset_upstream, nw_0_n, nw_10_20. cbn [sr_empty sr_over sr_under].
  rewrite (nw_disjoint_ranges 0 5 10 20) by lia. reflexivity.
Qed.

Theorem companion_subset_maybe_empty_fixed_unknown :
  subset_status (nw_sing 0) nw_0_n = SUnknown /\ subset_status nw_0_n nw_10_20 = SUnknown.
Proof. split; vm_compute; reflexivity. Qed.

(** ========================================================================= *)
(** not_initialized_aggregate (eval_terms.ml:2357-2377, eval_op.ml:70-117)    *)
(** ========================================================================= *)

Theorem fixed_not_initialized_aggregate_satisfies_spec :
  not_initialized_spec reduce_not_initialized.
Proof. exact reduce_not_initialized_sound. Qed.

(** A struct whose first field is initialized and whose second may not be;
    concretely the second one is not. *)
Theorem refute_not_initialized_aggregate :
  ~ not_initialized_spec reduce_not_initialized_upstream.
Proof.
  intro H.
  assert (G : Forall2 gamma_flag [FInit; FMaybe] [true; false]).
  { constructor; [reflexivity|]. constructor; [exact I | constructor]. }
  destruct (H [FInit; FMaybe] [true; false] G eq_refl) as [l' [R _]].
  simpl in R. discriminate.
Qed.

Theorem companion_not_initialized_aggregate_fixed_keeps :
  reduce_not_initialized [FInit; FMaybe] = Some [FInit; FMaybe].
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** bool_cast_noop (eval_terms.ml:1178-1189)                                  *)
(** ========================================================================= *)

Theorem fixed_bool_cast_noop_satisfies_spec : cast_bool_spec cast_bool.
Proof. exact cast_bool_sound. Qed.

(** [(_Bool)c] with [unsigned char c = 2]. *)
Theorem refute_bool_cast_noop : ~ cast_bool_spec cast_bool_upstream.
Proof.
  intro H.
  pose proof (H 8 false (isingle 2) 2 (IvalSpec.inject_singleton_wf 2) (single_gamma 2)) as G.
  change (igamma (isingle 2) 1) in G. apply single_eq in G. discriminate.
Qed.

Theorem companion_bool_cast_noop_fixed_one :
  igamma (cast_bool 8 false (isingle 2)) 1.
Proof.
  exact (cast_bool_sound 8 false (isingle 2) 2 (IvalSpec.inject_singleton_wf 2) (single_gamma 2)).
Qed.

(** ========================================================================= *)
(** block_length_etype_crash (eval_terms.ml:1322, 524-534)                    *)
(** ========================================================================= *)

Theorem fixed_block_length_etype_crash_satisfies_spec :
  block_length_total_spec block_length_etype.
Proof. exact block_length_etype_sound. Qed.

Theorem refute_block_length_etype_crash :
  ~ block_length_total_spec block_length_etype_upstream.
Proof. intro H. apply H. reflexivity. Qed.

(** ========================================================================= *)
(** float_to_int_cast_range (eval_terms.ml:786-791)                           *)
(** ========================================================================= *)

Theorem fixed_float_to_int_cast_range_satisfies_spec : cast_f2i_spec cast_f2i.
Proof. exact cast_f2i_sound. Qed.

(** [(int)d] with [d] in [0 .. 3e9]: a result is returned, and it does not
    contain 3e9. *)
Theorem refute_float_to_int_cast_range : ~ cast_f2i_spec cast_f2i_upstream.
Proof.
  intro H.
  assert (W : iwf (nw_range 0 3000000000)) by (apply nw_range_wf; lia).
  assert (Wr : iwf (int_range 32)) by (apply IvalSpec.inject_range_wf; simpl; lia).
  assert (G0 : igamma (int_range 32) 0).
  { apply IvalSpec.inject_range_sound. unfold IvalSpec.bound_le, IvalSpec.bound_ge.
    simpl. lia. }
  destruct (IvalLattice.narrow_sound _ _ W Wr 0
              (nw_range_sound 0 3000000000 0 ltac:(lia)) G0) as [t [Et _]].
  assert (Ec : cast_f2i_upstream 32 (nw_range 0 3000000000) = Some t).
  { unfold cast_f2i_upstream. rewrite Et. reflexivity. }
  pose proof (H 32 _ t 3000000000 W
                (nw_range_sound 0 3000000000 3000000000 ltac:(lia)) Ec) as G.
  destruct (IvalLattice.narrow_complete _ _ _ W Wr Et _ G) as [_ G1].
  nw_gamma_absurd G1.
Qed.

Theorem companion_float_to_int_cast_range_fixed_alarm :
  cast_f2i 32 (nw_range 0 3000000000) = None.
Proof. vm_compute. reflexivity. Qed.

(** ========================================================================= *)
(** integer_var_real_narrow_crash (eval_terms.ml:1881-1883)                   *)
(** ========================================================================= *)

Theorem fixed_integer_var_real_narrow_crash_satisfies_spec :
  narrow_by_real_spec narrow_by_real.
Proof. exact narrow_by_real_sound. Qed.

Theorem refute_integer_var_real_narrow_crash :
  ~ narrow_by_real_spec narrow_by_real_upstream.
Proof. intro H. apply (H IvalSpec.top 1). reflexivity. Qed.

(** ========================================================================= *)
(** valid_const_empty (eval_terms.ml:2509-2512)                               *)
(** ========================================================================= *)

Theorem fixed_valid_const_empty_satisfies_spec : valid_const_spec valid_const.
Proof. exact valid_const_sound. Qed.

Lemma nw_ptr_in : forall z, exists i, In (1, i) [(1, isingle z)] /\ igamma i z.
Proof. intro z. exists (isingle z). split; [left; reflexivity | apply single_gamma]. Qed.

(** [\valid(p + (1 .. 0))] with [p] a pointer to const. *)
Theorem refute_valid_const_empty : ~ valid_const_spec valid_const_upstream.
Proof.
  intro H.
  pose proof (H true nw_env true 4 [(1, isingle 0)] (isingle 1) (isingle 0) 1 0 1 0
                (IvalSpec.inject_singleton_wf 1) (IvalSpec.inject_singleton_wf 0)
                (nw_ptr_in 0) (single_gamma 1) (single_gamma 0)) as S.
  vm_compute in S. discriminate.
Qed.

Theorem companion_valid_const_empty_fixed_valid :
  valid_const true nw_env true 4 [(1, isingle 0)] (isingle 1) (isingle 0) = STrue.
Proof. vm_compute. reflexivity. Qed.

(** ========================================================================= *)
(** valid_label_ignored (eval_terms.ml:2498-2501)                             *)
(** ========================================================================= *)

Theorem fixed_valid_label_ignored_satisfies_spec : valid_at_spec valid_at.
Proof. exact valid_at_sound. Qed.

(** [\valid{L}(&y)]: [y] is valid here and does not exist at [L]. *)
Theorem refute_valid_label_ignored : ~ valid_at_spec valid_at_upstream.
Proof.
  intro H.
  pose proof (H nw_env nw_env_dead true 4 [(1, isingle 0)] (isingle 0) (isingle 0) 1 0 0 0
                (IvalSpec.inject_singleton_wf 0) (IvalSpec.inject_singleton_wf 0)
                (nw_ptr_in 0) (single_gamma 0) (single_gamma 0)) as S.
  vm_compute in S. discriminate.
Qed.

Theorem companion_valid_label_ignored_fixed_invalid :
  valid_at nw_env nw_env_dead true 4 [(1, isingle 0)] (isingle 0) (isingle 0) = SFalse.
Proof. vm_compute. reflexivity. Qed.

(** ========================================================================= *)
(** inactive_behavior_invalid (transfer_logic.ml:398-445)                     *)
(** ========================================================================= *)

Theorem fixed_inactive_behavior_invalid_satisfies_spec :
  behavior_clause_spec behavior_clause_status.
Proof. exact behavior_clause_status_sound. Qed.

(** [assumes] unknown and false in the state, [ensures] false. *)
Theorem refute_inactive_behavior_invalid :
  ~ behavior_clause_spec behavior_clause_status_upstream.
Proof.
  intro H. pose proof (H SUnknown SFalse (Some false) (Some false) I eq_refl) as S.
  simpl in S. discriminate.
Qed.

Theorem companion_inactive_behavior_invalid_fixed_unknown :
  behavior_clause_status SUnknown SFalse = SUnknown.
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** comprehension_under_separated (eval_terms.ml:1350-1357, 2660-2695)        *)
(** ========================================================================= *)

Theorem fixed_comprehension_under_separated_satisfies_spec :
  comprehension_spec comprehension.
Proof. exact comprehension_sound. Qed.

(** [{ &x | integer i; c != 0 }] with [c = 0]: the set is empty. *)
Theorem refute_comprehension_under_separated :
  ~ comprehension_spec comprehension_upstream.
Proof.
  intro H. destruct (H (nw_sing 0) [0] false (nw_sing_sound 0)) as [_ [Gu _]].
  exact (Gu 0 (single_gamma 0)).
Qed.

Lemma nw_sing_intersects : forall z,
  o_intersects (Some (isingle z)) (Some (isingle z)) = true.
Proof.
  intro z. unfold o_intersects.
  destruct (IvalLattice.narrow_sound _ _ (IvalSpec.inject_singleton_wf z)
              (IvalSpec.inject_singleton_wf z) z (single_gamma z) (single_gamma z))
    as [t [Et _]].
  rewrite Et. reflexivity.
Qed.

Theorem companion_comprehension_under_separated_invalid :
  set_separated (comprehension_upstream (nw_sing 0)) (nw_sing 0) = SFalse
  /\ disjoint_b [] [0] = true.
Proof.
  split; [|reflexivity].
  unfold set_separated, comprehension_upstream, nw_sing. cbn [sr_over sr_under].
  rewrite (nw_sing_intersects 0). reflexivity.
Qed.

Theorem companion_comprehension_under_separated_fixed_unknown :
  set_separated (comprehension (nw_sing 0)) (nw_sing 0) = SUnknown.
Proof.
  unfold set_separated, comprehension, nw_sing. cbn [sr_over sr_under].
  rewrite (nw_sing_intersects 0). reflexivity.
Qed.
