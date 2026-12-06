(** * NegativeWitnesses: Closed Refutation Theorems for Subdivided Evaluation

    Every theorem in this file is [Closed under the global context] (zero
    axioms, zero [Stdlib.Reals], zero CompCert parameters).

    Tags audited by [verify.sh] gate 6 against [diff_report.json]:
      WITNESS bug_subdiv_volatile_lvalue_unsound diff=bug_subdiv_volatile_lvalue_unsound

    Contents:
    1. [SUBDIV-01] (live confirmed Frama-C 34.0~beta soundness bug, Issue #42):
       [Subdivided_evaluation.Make.make_info_list] does not filter volatile
       lvalues, causing [volatile unsigned char v; int r = v - v;] to be
       subdivided into [{0}] instead of [[-255..255]] and dropping overflow /
       non-finite alarms.
    2. Structural hazard: dropping alarms from bottom disjuncts in [flatten]
       (e.g., [100 / (d * d - 4)] when [d = 2] yields [Bottom] with
       [AKDivisionByZero]).
    3. Structural hazard: subdividing an imprecise / non-singleton pointer
       dereference [*p - *p] where [p] may alias two distinct locations.
    4. Structural hazard: IEEE-754 float splitting that drops [-0.0] or [NaN].
    5. Precision / invariant hazard: Frama-C's [bounds_int] injecting [Z.zero]
       for an unbounded congruence [Top(None, None, 1, 2)] (odd integers),
       where [0] is not a member of the concretization. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From CvalueVerified Require Import CvalTypes CvalSpec CvalLattice.
From EngineVerified Require Import EngineTypes AlarmsetSpec.
From SubdividedEvalVerified Require Import SubdivSplit SubdivEval.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** 1. SUBDIV-01 (Issue #42): Volatile Lvalue Subdivision                     *)
(**    WITNESS bug_subdiv_volatile_lvalue_unsound diff=bug_subdiv_volatile_lvalue_unsound *)
(** ========================================================================= *)

(** Concrete volatile semantics for [v - v] where [v : volatile unsigned char]:
    each read of [v] may independently return any integer in [0..255]. *)
Definition concrete_volatile_sub_possible (res : Z) : Prop :=
  exists v1 v2, 0 <= v1 <= 255 /\ 0 <= v2 <= 255 /\ res = v1 - v2.

(** Buggy subdivision model (Frama-C 34.0~beta [make_info_list]):
    correlates both reads of volatile [v] to the same singleton [k], yielding
    [k - k = 0] on every disjunct, so the joined result is [{0}]. *)
Definition buggy_volatile_sub_result : CvalTypes.cval :=
  cv_inject_int 0.

Theorem refute_buggy_subdiv_volatile_lvalue :
  exists res,
    concrete_volatile_sub_possible res /\
    ~ gamma_cval buggy_volatile_sub_result (CCInt res).
Proof.
  exists 255. split.
  - exists 255, 0. repeat split; lia.
  - unfold buggy_volatile_sub_result, cv_inject_int. simpl.
    intros [H | []]. lia.
Qed.

(** Verified [select_nonlinear_vars] rejects volatile lvalues, so [v - v]
    is not subdivided on [v]. *)
Theorem fixed_subdiv_volatile_lvalue_rejected :
  let occs := [mk_lval_occ 1 true true; mk_lval_occ 1 true true] in
  let v_uchar := CVMap [(base_null, ITop (inject_range (Some 0) (Some 255)))] in
  select_nonlinear_vars occs (fun id => if Z.eqb id 1 then Some v_uchar else None) = [].
Proof.
  reflexivity.
Qed.

(** Without volatile subdivision, the interval difference [[0..255] - [0..255]]
    is [[-255..255]], which soundly covers every concrete outcome of [v - v]. *)
Theorem fixed_subdiv_volatile_lvalue_sound : forall res,
  concrete_volatile_sub_possible res ->
  gamma_cval (CVMap [(base_null, ITop (inject_range (Some (-255)) (Some 255)))]) (CCInt res).
Proof.
  intros res [v1 [v2 [H1 [H2 ->]]]].
  simpl. unfold IvalSpec.gamma, bound_le, bound_ge; simpl.
  repeat split; [lia | lia | apply Z.mod_1_r].
Qed.

(** ========================================================================= *)
(** 2. Structural Hazard: Dropping Alarms from Bottom Disjuncts in [flatten]  *)
(** ========================================================================= *)

Definition div0_key : Z := alarm_key AKDivisionByZero 1.

(** Two disjuncts from subdividing [100 / (d * d - 4)]:
    - disjunct 1 ([d = 0]): value [{-25}], no alarm ([as_none]);
    - disjunct 2 ([d = 2]): value [cv_bottom], division-by-zero alarm ([STFalse]). *)
Definition disj_ok : subdiv_disjunct :=
  mk_disjunct [cv_inject_int 0] (cv_inject_int (-25)) as_none.

Definition disj_bot : subdiv_disjunct :=
  mk_disjunct [cv_inject_int 2] cv_bottom (as_singleton STFalse div0_key).

(** Buggy flatten: skips alarms of bottom disjuncts. *)
Definition buggy_flatten_alarms (ds : list subdiv_disjunct) : alarmset :=
  fold_left (fun acc d =>
    if cv_is_bottom d.(sd_val) then acc else as_union acc d.(sd_alarms))
    ds as_none.

(** Concrete interpretation where division-by-zero occurs (assertion fails). *)
Definition interp_div0_fails : alarm_interp := fun k => k <> div0_key.

Theorem refute_buggy_flatten_drop_bottom_alarms :
  as_holds interp_div0_fails disj_bot.(sd_alarms) /\
  ~ as_holds interp_div0_fails (buggy_flatten_alarms [disj_ok; disj_bot]).
Proof.
  split.
  - intros k. unfold disj_bot; cbn [sd_alarms]. rewrite as_singleton_find.
    destruct (Z.eqb_spec div0_key k) as [<- | Hne]; simpl.
    + unfold interp_div0_fails. intros H. apply H. reflexivity.
    + unfold interp_div0_fails. lia.
  - intro H. specialize (H div0_key).
    unfold buggy_flatten_alarms in H. simpl in H.
    unfold interp_div0_fails in H. apply H. reflexivity.
Qed.

Theorem fixed_flatten_preserves_bottom_alarms :
  as_find div0_key (flatten_disjuncts 8 1 [disj_ok; disj_bot]).(sd_alarms) = STUnknown /\
  as_holds interp_div0_fails (flatten_disjuncts 8 1 [disj_ok; disj_bot]).(sd_alarms).
Proof.
  split.
  - vm_compute. reflexivity.
  - intros k.
    assert (Hwf1 : wf_alarmset as_none) by exact as_none_wf.
    assert (Hwf2 : wf_alarmset disj_ok.(sd_alarms)) by exact as_none_wf.
    assert (Hwf3 : wf_alarmset disj_bot.(sd_alarms)) by apply as_singleton_wf.
    unfold flatten_disjuncts, flatten_step; cbn [fold_left sd_alarms sd_val cv_is_bottom].
    rewrite !as_union_find by (repeat apply as_union_wf; assumption).
    rewrite !as_none_find. unfold disj_bot; cbn [sd_alarms]. rewrite as_singleton_find.
    destruct (Z.eqb_spec div0_key k) as [<- | Hne]; simpl; [exact I | unfold interp_div0_fails; lia].
Qed.

(** ========================================================================= *)
(** 3. Structural Hazard: Imprecise / Non-Singleton Pointer Dereference       *)
(** ========================================================================= *)

Theorem refute_buggy_imprecise_pointer_subdiv :
  let a_val := 10 in
  let b_val := 0 in
  let buggy_res := cv_inject_int 0 in
  ~ gamma_cval buggy_res (CCInt (a_val - b_val)).
Proof.
  simpl. intros [H | []]. lia.
Qed.

Theorem fixed_imprecise_pointer_rejected :
  let occs := [mk_lval_occ 2 false false; mk_lval_occ 2 false false] in
  let v_int := CVMap [(base_null, ITop (inject_range (Some 0) (Some 10)))] in
  select_nonlinear_vars occs (fun id => if Z.eqb id 2 then Some v_int else None) = [].
Proof.
  reflexivity.
Qed.

(** ========================================================================= *)
(** 4. Structural Hazard: Float Splitting Dropping [-0.0] or [NaN]            *)
(** ========================================================================= *)

(** Naive float split of [[-1.0, +1.0]] that splits strictly below [-0.0] and
    at [+0.0], omitting [-0.0]. *)
Definition buggy_float_split_lo : FvalSpec.fval 53 1024 :=
  FItv (flt_neg_inf 53 1024)
       (flt_prev 53 1024 f64_prec_gt_1 f64_prec_lt_emax (flt_neg_zero 53 1024))
       false.

Definition buggy_float_split_hi : FvalSpec.fval 53 1024 :=
  FItv (flt_pos_zero 53 1024) (flt_pos_inf 53 1024) false.

Theorem refute_buggy_float_split_drop_neg_zero :
  FvalSpec.gamma (FItv (flt_neg_inf 53 1024) (flt_pos_inf 53 1024) false) (flt_neg_zero 53 1024) /\
  ~ FvalSpec.gamma buggy_float_split_lo (flt_neg_zero 53 1024) /\
  ~ FvalSpec.gamma buggy_float_split_hi (flt_neg_zero 53 1024).
Proof.
  repeat split.
  - apply flt_le_rank_iff; try lia. repeat split; try reflexivity.
    cbn [flt_neg_inf flt_neg_zero flt_inf flt_zero flt_rank].
    pose proof (flt_max_mag_ge_1 53 1024 f64_prec_gt_1 f64_prec_lt_emax). lia.
  - apply flt_le_rank_iff; try lia. repeat split; try reflexivity.
    cbn [flt_pos_inf flt_neg_zero flt_inf flt_zero flt_rank].
    pose proof (flt_max_mag_ge_1 53 1024 f64_prec_gt_1 f64_prec_lt_emax). lia.
  - unfold buggy_float_split_lo, FvalSpec.gamma.
    change (flt_is_nan 53 1024 (flt_neg_zero 53 1024)) with false.
    intros [_ Hhi].
    apply (proj1 (flt_le_rank_iff 53 1024 _ _ f64_prec_gt_1 f64_prec_lt_emax)) in Hhi.
    destruct Hhi as [_ [_ Hrk]].
    pose proof (flt_prev_rank 53 1024 f64_prec_gt_1 f64_prec_lt_emax (flt_neg_zero 53 1024) eq_refl) as [_ Hp].
    pose proof (flt_max_mag_ge_1 53 1024 f64_prec_gt_1 f64_prec_lt_emax).
    rewrite Hp in Hrk. cbn [flt_neg_zero flt_zero flt_rank] in Hrk. lia.
  - unfold buggy_float_split_hi, FvalSpec.gamma.
    change (flt_is_nan 53 1024 (flt_neg_zero 53 1024)) with false.
    intros [Hlo _].
    apply (proj1 (flt_le_rank_iff 53 1024 _ _ f64_prec_gt_1 f64_prec_lt_emax)) in Hlo.
    destruct Hlo as [_ [_ Hrk]].
    cbn [flt_pos_zero flt_neg_zero flt_zero flt_rank] in Hrk. lia.
Qed.

(** Exact partition at [-0.0] / [+0.0] (and separate [FNaN] branch) preserves
    both [-0.0] and [NaN], unlike the naive split above. *)
Theorem fixed_float_split_preserves_neg_zero_and_nan :
  let lo_part := FItv (flt_neg_inf 53 1024) (flt_neg_zero 53 1024) false in
  let hi_part := FItv (flt_pos_zero 53 1024) (flt_pos_inf 53 1024) false in
  FvalSpec.gamma lo_part (flt_neg_zero 53 1024) /\
  FvalSpec.gamma hi_part (flt_pos_zero 53 1024) /\
  FvalSpec.gamma (@FNaN 53 1024) (flt_nan 53 1024).
Proof.
  repeat split.
  - apply flt_le_rank_iff; try lia. repeat split; try reflexivity.
    cbn [flt_neg_inf flt_neg_zero flt_inf flt_zero flt_rank].
    pose proof (flt_max_mag_ge_1 53 1024 f64_prec_gt_1 f64_prec_lt_emax). lia.
  - apply flt_le_refl; try lia. reflexivity.
  - apply flt_le_refl; try lia. reflexivity.
  - apply flt_le_rank_iff; try lia. repeat split; try reflexivity.
    cbn [flt_pos_inf flt_pos_zero flt_inf flt_zero flt_rank].
    pose proof (flt_max_mag_ge_1 53 1024 f64_prec_gt_1 f64_prec_lt_emax). lia.
Qed.

(** ========================================================================= *)
(** 5. Invariant Hazard: Unbounded Non-Zero-Residue Congruence [bounds_int]   *)
(** ========================================================================= *)

(** Frama-C's [bounds_int] ([subdivided_evaluation.ml:201]) returns [Z.zero]
    for [Top(None, None, r, m)] even when [r <> 0]. For odd integers
    ([r = 1, m = 2]), [0] is not a member of the concretization! *)
Theorem refute_buggy_bounds_int_unbounded_congruence :
  let odd_itv := mk_itv None None 1 2 in
  IvalSpec.wf odd_itv /\ ~ IvalSpec.gamma odd_itv 0.
Proof.
  split.
  - unfold IvalSpec.wf; simpl. repeat split; try exact I; lia.
  - unfold IvalSpec.gamma; simpl. intros [_ [_ H]]. discriminate H.
Qed.
