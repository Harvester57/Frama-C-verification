(** * NegativeWitnesses: catalogue of the behaviours of Frama-C 34.0~beta
    Eva (extended ACSL evaluation, specification transfer, library
    fallback) that the verified LogicEvalExt_core does not reproduce.

    Every entry has a stem.  Its theorems are named after the stem only:
    - [refute_buggy_<stem>]: the faithful model of the upstream behaviour
      violates a specification predicate (statement of the form
      [~ spec op], proved on a concrete, computed instance);
    - [fixed_<stem>_satisfies_spec]: the positive counterpart, for every
      input, proved for the verified LogicEvalExt_core operation;
    - [companion_<stem>_<what>]: a concrete instance or consequence.
    No theorem of this file depends on a CompCert parameter.

    Machine-readable witness catalogue (read by verify.sh):

    WITNESS stem=freeable_ignores_free class=bug lines=eval_terms.ml:2716-2718,builtins_malloc.ml:584-599 diff=live_freeable_ignores_free
    WITNESS stem=extremum_real_empty_range_crash class=bug lines=eval_terms.ml:1665-1668,ival.ml:140 diff=live_extremum_real_empty_range_crash
    WITNESS stem=offsm_under_interval_misaligned class=bug lines=eval_op.ml:225-232 diff=live_offsm_under_interval_misaligned
    WITNESS stem=from_verify_under_assigns_zone class=bug lines=logic_inout.ml:148-159,165-193 diff=live_from_verify_under_assigns_zone
    WITNESS stem=use_spec_post_valid_without_hyps class=bug lines=transfer_logic.ml:54-56,81 diff=live_use_spec_post_valid_without_hyps
    WITNESS stem=per_behavior_unknown_assumes_active class=bug lines=transfer_logic.ml:398-401,478,529,transfer_specification.ml:423-424,512 diff=live_per_behavior_unknown_assumes_active
    WITNESS stem=for_behavior_annot_raw_status class=bug lines=transfer_logic.ml:553-587 diff=live_for_behavior_annot_raw_status
*)

From Stdlib Require Import ZArith QArith List Bool Lia.
From IvalVerified Require IvalSpec.
From LogicEvalExtVerified Require Import
  ExtCommon FloatReal Lifetime EvalOpUnder SpecExt.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** freeable_ignores_free                                                     *)
(** ========================================================================= *)

Definition freeable_spec (f : astate -> aptr -> status) : Prop :=
  forall a s p,
    status_sound (ptr_set s a p) (fun bo => c_freeable s (fst bo) (snd bo)) (f a p).

(** Base 1 was returned by [malloc], then freed. *)
Definition nw_freed_state : cstate := mk_cstate (fun _ => KHeap) (fun _ => Freed).
Definition nw_freed_astate : astate :=
  mk_astate (fun _ => KHeap) (fun _ => mk_alife false true) [1].
Definition nw_ptr : aptr := [(1, IvalSpec.inject_singleton 0)].

Lemma nw_freed_gamma : gamma_state nw_freed_astate nw_freed_state.
Proof.
  unfold gamma_state; simpl. repeat split; intros; try reflexivity; try discriminate.
Qed.

Theorem companion_freeable_ignores_free_upstream_valid :
  freeable_upstream nw_freed_astate nw_ptr = STrue.
Proof. reflexivity. Qed.

Theorem companion_freeable_ignores_free_fixed_invalid :
  freeable_fixed nw_freed_astate nw_ptr = SFalse.
Proof. reflexivity. Qed.

Theorem refute_buggy_freeable_ignores_free : ~ freeable_spec freeable_upstream.
Proof.
  intro H. specialize (H nw_freed_astate nw_freed_state nw_ptr).
  rewrite companion_freeable_ignores_free_upstream_valid in H.
  assert (Hin : ptr_set nw_freed_state nw_freed_astate nw_ptr (1, 0)).
  { split; [exact nw_freed_gamma |]. exists (IvalSpec.inject_singleton 0).
    split; [left; reflexivity | apply IvalSpec.inject_singleton_sound; reflexivity]. }
  destruct (H (1, 0) Hin) as [_ [Hl _]]. discriminate.
Qed.

Theorem fixed_freeable_ignores_free_satisfies_spec : freeable_spec freeable_fixed.
Proof. intros a s p. apply freeable_fixed_sound. Qed.

(** ========================================================================= *)
(** extremum_real_empty_range_crash                                           *)
(** ========================================================================= *)

(** [\max(0, 19, \lambda integer i; (real)i / 2.0)]. *)
Definition nw_half : rexpr := EDivC EVar 2%Q.

Theorem companion_extremum_real_empty_range_crash_upstream_aborts :
  extremum_upstream 0 19 nw_half = None.
Proof. reflexivity. Qed.

Theorem companion_extremum_real_empty_range_crash_cast_only_total :
  extremum_upstream 0 19 EVar <> None.
Proof. discriminate. Qed.

Theorem refute_buggy_extremum_real_empty_range_crash : ~ extremum_spec extremum_upstream.
Proof.
  intro H. destruct (H 0 19 nw_half ltac:(lia)) as [v [Hv _]].
  rewrite companion_extremum_real_empty_range_crash_upstream_aborts in Hv. discriminate.
Qed.

Theorem fixed_extremum_real_empty_range_crash_satisfies_spec : extremum_spec extremum_fixed.
Proof. exact extremum_fixed_satisfies_spec. Qed.

(** The maximum [9.5] is in the verified value. *)
Theorem companion_extremum_real_empty_range_crash_max_contained :
  exists v m, extremum_fixed 0 19 nw_half = Some v /\ cmax nw_half 0 19 = Some m /\ ngamma v m.
Proof.
  destruct (cmax_in_extremum extremum_fixed 0 19 nw_half (19 # 2)
              extremum_fixed_satisfies_spec ltac:(lia) ltac:(vm_compute; reflexivity)) as [v [Hv Hg]].
  exists v, (19 # 2). split; [exact Hv | split; [vm_compute; reflexivity | exact Hg]].
Qed.

(** ========================================================================= *)
(** offsm_under_interval_misaligned                                           *)
(** ========================================================================= *)

Theorem refute_buggy_offsm_under_interval_misaligned : ~ under_spec under_upstream.
Proof.
  intro H. destruct (H om_partial 32 288 32 32 7 ltac:(lia) ltac:(lia) under_upstream_partial)
    as [o [Ho Hr]].
  exact (no_read_of_7 o Ho Hr).
Qed.

Theorem fixed_offsm_under_interval_misaligned_satisfies_spec : under_spec under_fixed.
Proof. exact under_fixed_satisfies_spec. Qed.

Theorem companion_offsm_under_interval_misaligned_fixed_drops_7 :
  ~ In 7 (under_fixed om_partial 32 288 32 32).
Proof. exact under_fixed_partial. Qed.

(** ========================================================================= *)
(** from_verify_under_assigns_zone                                            *)
(** ========================================================================= *)

(** [*p] with [p] in [{&a, &b}] (locations 1 and 2): the under-approximated
    zone is empty; From says that [a] depends on [g] (location 3); the
    clause is [\from \nothing]. *)
Definition nw_deps (w : Z) : list Z := if (w =? 1) || (w =? 2) then [3] else [].

Theorem companion_from_verify_under_assigns_zone_upstream_valid :
  check_from_upstream [] [1; 2] [] nw_deps = STrue.
Proof. reflexivity. Qed.

Theorem companion_from_verify_under_assigns_zone_fixed_unknown :
  check_from [] [1; 2] [] nw_deps = SUnknown.
Proof. reflexivity. Qed.

Theorem refute_buggy_from_verify_under_assigns_zone : ~ from_spec check_from_upstream.
Proof.
  intro H. assert (Hi : incl (@nil Z) [1; 2]) by (intros x []).
  pose proof (H [] [1; 2] [] nw_deps Hi companion_from_verify_under_assigns_zone_upstream_valid 1
                ltac:(left; reflexivity) 3 ltac:(left; reflexivity)) as Hc.
  destruct Hc.
Qed.

Theorem fixed_from_verify_under_assigns_zone_satisfies_spec : from_spec check_from.
Proof. exact check_from_satisfies_spec. Qed.

(** ========================================================================= *)
(** use_spec_post_valid_without_hyps                                          *)
(** ========================================================================= *)

(** [assigns \nothing; ensures g == \old(g);] on a body that does [g++]:
    the [assigns] clause is not verified. *)
Theorem refute_buggy_use_spec_post_valid_without_hyps : ~ use_spec_spec use_spec_post_upstream.
Proof.
  intro H.
  assert (He : status_sound (fun p : Z * Z => (fun _ => True) (fst p) /\ (fun s s' => s' = s) (fst p) (snd p))
                            (fun p => (fun s s' => s' = s) (fst p) (snd p)) STrue).
  { intros [s s'] [_ E]. exact E. }
  pose proof (H (fun _ => True) (fun s s' => s' = s + 1) (fun s s' => s' = s) (fun s s' => s' = s)
                STrue false ltac:(discriminate) He eq_refl 0 1 I eq_refl) as Hc.
  discriminate.
Qed.

Theorem fixed_use_spec_post_valid_without_hyps_satisfies_spec : use_spec_spec use_spec_post.
Proof. exact use_spec_post_satisfies_spec. Qed.

Theorem companion_use_spec_post_valid_without_hyps_fixed_not_valid :
  consolidate (use_spec_post STrue false) = CUnknown.
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** per_behavior_unknown_assumes_active                                       *)
(** ========================================================================= *)

Theorem refute_buggy_per_behavior_unknown_assumes_active : ~ emitter_spec per_behavior_status_upstream.
Proof.
  intro H. destruct (witness_inputs 5 ltac:(lia)) as [Ha [Hsub Hp]].
  pose proof (H eq_states eq_states assumes_ne (clause_a_is 5) SUnknown SFalse Ha Hsub Hp) as Hc.
  simpl in Hc. apply (Hc (0, 0)); [split; simpl; lia |].
  intro Hne. exfalso. apply Hne. reflexivity.
Qed.

Theorem fixed_per_behavior_unknown_assumes_active_satisfies_spec : emitter_spec behavior_clause_status.
Proof. exact behavior_clause_status_satisfies_spec. Qed.

Theorem companion_per_behavior_unknown_assumes_active_statuses :
  per_behavior_status_upstream SUnknown SFalse = SFalse /\ behavior_clause_status SUnknown SFalse = SUnknown.
Proof. split; reflexivity. Qed.

(** ========================================================================= *)
(** for_behavior_annot_raw_status                                             *)
(** ========================================================================= *)

Theorem refute_buggy_for_behavior_annot_raw_status : ~ emitter_spec for_behavior_annot_upstream.
Proof.
  intro H. destruct (witness_inputs 7 ltac:(lia)) as [Ha [Hsub Hp]].
  pose proof (H eq_states eq_states assumes_ne (clause_a_is 7) SUnknown SFalse Ha Hsub Hp) as Hc.
  simpl in Hc. apply (Hc (1, 1)); [split; simpl; lia |].
  intro Hne. exfalso. apply Hne. reflexivity.
Qed.

Theorem fixed_for_behavior_annot_raw_status_satisfies_spec : emitter_spec for_behavior_annot.
Proof. exact for_behavior_annot_satisfies_spec. Qed.

Theorem companion_for_behavior_annot_raw_status_statuses :
  for_behavior_annot_upstream SUnknown SFalse = SFalse /\ for_behavior_annot SUnknown SFalse = SUnknown.
Proof. split; reflexivity. Qed.
