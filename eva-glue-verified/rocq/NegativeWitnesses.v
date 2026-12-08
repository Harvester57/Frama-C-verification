(** * NegativeWitnesses: refutations of the live Eva driver / glue defects

    For every defect confirmed live on Frama-C 35.0~~dev (438c6df4c2) by
    [../diff/run_diff.sh], this file proves a pair:
    - [refute_buggy_<stem>...]: the faithful upstream model violates the
      specification (stated as a negation);
    - [fixed_<stem>...]: the verified model satisfies it.  A fixed theorem
      ends in [_satisfies_spec] or, for the general form, in
      [_preserves_alarms].
    The general theorems behind the fixed side of #198 are
    [EvaEqualityCoop.eq_coop_fixed_sound] and
    [EvaEvalMonad.emitted_lval_sound] / [emitted_expr_sound].

    Catalogue (one line per defect; parsed by verify.sh gate 6):

    WITNESS stem=eq_coop_eval class=bug lines=plugins/eva/src/domains/equality/equality_domain.ml:229-246,plugins/eva/src/domains/domain_product.ml:60,plugins/eva/src/engine/evaluation.ml:1139-1153 diff=bug_eq_free
    WITNESS stem=eq_coop_scope class=bug lines=plugins/eva/src/domains/equality/equality_domain.ml:229-246,plugins/eva/src/domains/equality/equality_domain.ml:528 diff=bug_eq_scope
    WITNESS stem=eq_coop_free_maybe class=bug lines=plugins/eva/src/domains/equality/equality_domain.ml:229-246,dropin-integration/eva_plugins/verified_equality/verified_equality.ml:540-553 diff=bug_59_free_dangling
    WITNESS stem=precision_enables_equality class=bug lines=plugins/eva/src/parameters.ml:1404-1410,plugins/eva/src/domains/equality/equality_domain.ml:229-246 diff=bug_precision3
    WITNESS stem=precision_overrides_user_option class=bug lines=plugins/eva/src/parameters.ml:1369-1392 diff=bug_precision_then_override
    WITNESS stem=shift_lhs_message_direction class=bug lines=plugins/eva/src/alarmset.ml:296-297 diff=bug_shift_lhs_message_direction
    WITNESS stem=help_unknown_option class=bug lines=plugins/eva/src/parameters.ml:210-211 diff=bug_help_unknown_option
    WITNESS stem=eq_coop_compound_atom class=design lines=plugins/eva/src/engine/evaluation.ml:876-886,plugins/eva/src/domains/equality/equality_domain.ml:248 diff=none
    WITNESS stem=eq_coop_inconsistent_bottom class=bug lines=plugins/eva/src/domains/domain_product.ml:59-60,plugins/eva/src/domains/equality/equality_domain.ml:229-246 diff=bug_eq_inconsistent_bottom
    WITNESS stem=hull_zero_test class=design lines=dropin-integration/kernel_patch/verified-kernel.patch:294-309 diff=none

    Issues: #198 (eq_coop_eval, eq_coop_scope, eq_coop_free_maybe,
    precision_enables_equality, eq_coop_inconsistent_bottom, and the
    design case eq_coop_compound_atom), #216 (precision_overrides_user_option),
    #217 (shift_lhs_message_direction), #218 (help_unknown_option).

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From EvaGlueVerified Require Import
  EvaGlueTypes EvaAlarmset EvaEvalMonad EvaEqualityCoop EvaParameters DropinAdapters.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* #198: coop_eval returns Alarmset.none                                     *)
(* ========================================================================= *)

(** Witness 1 ([eq_free.c]): the read of [q] after [free(p)] on one path. *)
Theorem refute_buggy_eq_coop_eval_alarmset_none :
  ~ read_spec eq_coop_upstream free_states free_eq 2.
Proof.
  destruct free_witness_facts as (Hc & _ & Hd & _). apply eq_coop_upstream_unsound; assumption.
Qed.

(** The same witness, read of [p] ([int ok = (r == p)]). *)
Theorem refute_buggy_eq_coop_eval_read_p :
  ~ read_spec eq_coop_upstream free_states free_eq 1.
Proof.
  apply eq_coop_upstream_unsound; [reflexivity|].
  eexists; split; [left; reflexivity|reflexivity].
Qed.

Theorem fixed_eq_coop_eval_satisfies_spec : read_spec eq_coop_fixed free_states free_eq 2.
Proof. apply eq_coop_fixed_read_spec. Qed.

(** General form: for every collecting set, equality state and variable,
    the fixed [coop_eval] satisfies [read_spec] and preserves every alarm
    status (and reachability flag) of cvalue alone. *)
Theorem fixed_eq_coop_eval_preserves_alarms : forall S E x,
  read_spec eq_coop_fixed S E x /\
  fst (read_alarms eq_coop_fixed S E x) = fst (read_alarms_cvalue S x) /\
  forall a, find a (snd (read_alarms eq_coop_fixed S E x)) = find a (snd (read_alarms_cvalue S x)).
Proof.
  intros S E x. split; [apply eq_coop_fixed_read_spec|].
  rewrite read_alarms_fixed_eq_cvalue. split; [reflexivity|intros a; reflexivity].
Qed.

(** Witness 2 ([eq_scope.c]): a pointed local leaves its scope. *)
Theorem refute_buggy_eq_coop_scope : ~ read_spec eq_coop_upstream scope_states scope_eq 2.
Proof.
  destruct scope_witness_facts as (Hc & Hd & _). apply eq_coop_upstream_unsound; assumption.
Qed.

Theorem fixed_eq_coop_scope_satisfies_spec : read_spec eq_coop_fixed scope_states scope_eq 2.
Proof. apply eq_coop_fixed_read_spec. Qed.

(** Witness 3 ([59_free_dangling.c]): [t[i] = p; if (nd) free(p); r = t[i];]. *)
Theorem refute_buggy_eq_coop_free_maybe : ~ read_spec eq_coop_upstream maybe_states maybe_eq 4.
Proof.
  destruct maybe_witness_facts as (Hc & Hd & _). apply eq_coop_upstream_unsound; assumption.
Qed.

Theorem fixed_eq_coop_free_maybe_satisfies_spec : read_spec eq_coop_fixed maybe_states maybe_eq 4.
Proof. apply eq_coop_fixed_read_spec. Qed.

(* ========================================================================= *)
(* #198 through -eva-precision                                               *)
(* ========================================================================= *)

Definition precision_sound (c : coop) : Prop :=
  forall n, 0 <= n <= 11 -> free_read_sound c (precision_domains n).

Theorem refute_buggy_precision_enables_equality : ~ precision_sound eq_coop_upstream.
Proof.
  intros H. apply (upstream_coop_unsound_with_equality (precision_domains 2) eq_refl).
  apply H; lia.
Qed.

Theorem fixed_precision_enables_equality_satisfies_spec : precision_sound eq_coop_fixed.
Proof. intros n _. apply fixed_coop_all_domains_sound. Qed.

(* ========================================================================= *)
(* #216: -eva-precision overrides an explicit user value                     *)
(* ========================================================================= *)

Theorem refute_buggy_precision_overrides_user_option :
  ~ (user_value_kept (o_val slevel_then_scenario) 10 /\
     user_value_kept (o_val domains_then_scenario) dom_cvalue_only).
Proof. intros [H _]. unfold user_value_kept in H. vm_compute in H. discriminate. Qed.

Theorem refute_buggy_precision_overrides_user_option_domains :
  ~ user_value_kept (o_val domains_then_scenario) dom_cvalue_only.
Proof. unfold user_value_kept. vm_compute. discriminate. Qed.

Theorem fixed_precision_overrides_user_option_satisfies_spec :
  user_value_kept (v_val vslevel_then_scenario) 10 /\
  user_value_kept (v_val vdomains_then_scenario) dom_cvalue_only.
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* #217 and #218: diagnostics                                                *)
(* ========================================================================= *)

Theorem refute_buggy_shift_lhs_message_direction : ~ msg_describes lhs_shift_msg_upstream ShRight.
Proof. intros [H|H]; discriminate. Qed.

Theorem fixed_shift_lhs_message_direction_satisfies_spec :
  forall d, msg_describes lhs_shift_msg_fixed d.
Proof. intros d; right; reflexivity. Qed.

Theorem refute_buggy_help_unknown_option : ~ help_refs_registered help_refers_upstream.
Proof.
  intros H. specialize (H OEqualityThroughCallsFunction OEqualityCall (or_introl eq_refl)). discriminate.
Qed.

Theorem fixed_help_unknown_option_satisfies_spec : help_refs_registered help_refers_fixed.
Proof. intros [] r Hr; simpl in Hr; try contradiction; destruct Hr as [<-|[]]; reflexivity. Qed.

(* ========================================================================= *)
(* Compound atoms, silent Bottom and the kernel hull                         *)
(* ========================================================================= *)

(** Compound atoms (evaluation.ml:886): [inter Fwd none] erases the alarms
    of the atom's sub-expressions.  [Fwd] carries the [Dangling q] status
    of the read of [q] inside, e.g., [q + 1]; cvalue's [extract_expr] is
    [all]. *)
Definition compound_alarms (c : coop) : bool * EvaAlarmset.t :=
  emitted_expr (cv_lval free_states 2) [EvaAlarmset.all; c free_eq 2].

Theorem refute_buggy_eq_coop_compound_atom :
  ~ sound (viol_at free_states 2) (all_at free_states 2) (snd (compound_alarms eq_coop_upstream)).
Proof.
  intros H. destruct (H (dangling 2)) as [T _]. apply T.
  - vm_compute. reflexivity.
  - split; [reflexivity|]. eexists; split; [left; reflexivity|reflexivity].
Qed.

Theorem fixed_eq_coop_compound_atom_satisfies_spec :
  sound (viol_at free_states 2) (all_at free_states 2) (snd (compound_alarms eq_coop_fixed)).
Proof.
  unfold compound_alarms.
  destruct (emitted_expr_sound (viol_at free_states 2) (all_at free_states 2)
              (cv_lval free_states 2) [EvaAlarmset.all; eq_coop_fixed free_eq 2]
              (W_imp_V free_states 2) (cv_lval_sound free_states 2)
              (Forall_cons _ (all_sound _ _) (Forall_cons _ (all_sound _ _) (Forall_nil _))))
    as [r [-> Hr]].
  exact Hr.
Qed.

(** Every path dangling ([bug_eq_inconsistent_bottom.c]:
    [{ int y, z; p = nd ? &y : &z; q = p; } r = *q;], y = block 50, z =
    block 51): cvalue says [False], [inter False True] is [`Inconsistent],
    the product returns [`Bottom] with no alarm: the read is silently dead
    (no red alarm), confirmed live. *)
Definition prog_always : list stmt := [SNondetAddr 1 50 51; SCopy 2 1; SLeave 50; SLeave 51].
Definition always_states : list cstate := run_c prog_always (s0 [50; 51]).
Definition always_eq : eqstate := run_eq prog_always [].

Theorem refute_buggy_eq_coop_inconsistent_bottom :
  ~ read_spec eq_coop_upstream always_states always_eq 2.
Proof.
  apply eq_coop_upstream_unsound; [reflexivity|].
  eexists; split; [left; reflexivity|reflexivity].
Qed.

Theorem companion_eq_coop_inconsistent_bottom_dead :
  cv_status always_states 2 = SFalse /\ fst (read_alarms eq_coop_upstream always_states always_eq 2) = false.
Proof. split; vm_compute; reflexivity. Qed.

Theorem fixed_eq_coop_inconsistent_bottom_satisfies_spec :
  read_spec eq_coop_fixed always_states always_eq 2 /\
  fst (read_alarms eq_coop_fixed always_states always_eq 2) = true.
Proof. split; [apply eq_coop_fixed_read_spec|vm_compute; reflexivity]. Qed.

(** Kernel patch [backward_mult_int_left]: the hull of a zero-free set may
    contain 0, so the hull-based zero test cannot reduce (precision only;
    the hull itself is sound, [DropinAdapters.hull_sound]). *)
Definition zero_free_hull (l : list Z) : bool :=
  match hull l with Some (lo, hi) => negb (Z.leb lo 0 && Z.leb 0 hi) | None => true end.

Definition zero_free_exact (l : list Z) : bool := negb (existsb (Z.eqb 0) l).

Theorem refute_buggy_hull_zero_test : ~ (zero_free_hull [-6; 6] = zero_free_exact [-6; 6]).
Proof. vm_compute. discriminate. Qed.

Theorem fixed_hull_zero_test_satisfies_spec : zero_free_exact [-6; 6] = true.
Proof. reflexivity. Qed.
