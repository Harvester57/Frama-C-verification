(** * EvaParameters: Eva options, the [-eva-precision] meta-option, diagnostics

    Faithful model of [plugins/eva/src/parameters.ml] (35.0~~dev,
    438c6df4c2) and of the kernel warning options Eva reads
    ([src/kernel/plugin_entry_points/kernel.ml]):
    - Section 1: the kernel [-warn-*] options (there is no
      [-eva-warn-signed-overflow]: the arithmetic warnings are kernel
      options) and the alarm kinds they enable; Eva's correctness options
      ([-eva-warn-copy-indeterminate], [-eva-alloc-returns-null], ...);
    - Section 2: [-eva-precision n] (:1353-1449): the per-level table
      ([domains], [slevel_power], ...) and the [set] function (:1369-1392)
      with its [is_unchanged] heuristic, which treats an option whose
      current value equals the last value precision wrote as "not set by
      the user";
    - Section 3: consequences: precision binds no correctness option
      ([precision_disjoint_from_correctness]); precision >= 2 enables
      the equality domain ([precision_enables_equality_domain], the #198
      exposure); a later [-eva-precision] run overrides an explicit user
      value equal to the previous precision value (live: [-eva-precision 1
      -then -eva-slevel 10 -eva-precision 3] gives slevel 35, and
      [-eva-precision 0 -then -eva-domains cvalue -eva-precision 3] enables
      equality);
    - Section 4: diagnostics: the alarm message of [Invalid_shift (_, None)]
      (alarmset.ml:296-297) and the help of
      [-eva-equality-through-calls-function] (parameters.ml:210-211). *)

From Stdlib Require Import ZArith Bool List Lia.
From EvaGlueVerified Require Import EvaGlueTypes EvaAlarmset EvaEvalMonad EvaEqualityCoop.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: warning options and enabled alarms                             *)
(* ========================================================================= *)

Record warn_flags : Type := {
  w_signed_overflow : bool;      (** -warn-signed-overflow      (default on)  *)
  w_unsigned_overflow : bool;    (** -warn-unsigned-overflow    (default off) *)
  w_signed_downcast : bool;      (** -warn-signed-downcast      (default off) *)
  w_unsigned_downcast : bool;    (** -warn-unsigned-downcast    (default off) *)
  w_pointer_downcast : bool;     (** -warn-pointer-downcast     (default on)  *)
  w_left_shift_negative : bool;  (** -warn-left-shift-negative  (default on)  *)
  w_right_shift_negative : bool; (** -warn-right-shift-negative (default off) *)
  w_invalid_pointer : bool;      (** -warn-invalid-pointer      (default off) *)
  w_invalid_bool : bool;         (** -warn-invalid-bool         (default on)  *)
  w_special_float : Z            (** -warn-special-float: 0 none, 1 nan, 2 non-finite (default) *)
}.

Definition kernel_defaults : warn_flags := {|
  w_signed_overflow := true; w_unsigned_overflow := false; w_signed_downcast := false;
  w_unsigned_downcast := false; w_pointer_downcast := true; w_left_shift_negative := true;
  w_right_shift_negative := false; w_invalid_pointer := false; w_invalid_bool := true;
  w_special_float := 2 |}.

(** The alarm kinds a configuration allows Eva to emit (alarms that are
    always emitted, such as division by zero or invalid accesses, are
    [true] for every configuration). *)
Definition kind_enabled (w : warn_flags) (k : alarm_kind) : bool :=
  match k with
  | KSignedOverflow => w_signed_overflow w
  | KUnsignedOverflow => w_unsigned_overflow w
  | KSignedDowncast => w_signed_downcast w
  | KUnsignedDowncast => w_unsigned_downcast w
  | KPtrDowncast => w_pointer_downcast w
  | KInvalidPointer => w_invalid_pointer w
  | KInvalidBool => w_invalid_bool w
  | KSpecialFloat => negb (Z.eqb (w_special_float w) 0)
  | _ => true
  end.

Theorem defaults_enable_signed_overflow_not_unsigned :
  kind_enabled kernel_defaults KSignedOverflow = true /\
  kind_enabled kernel_defaults KUnsignedOverflow = false /\
  kind_enabled kernel_defaults KDangling = true /\ kind_enabled kernel_defaults KUninit = true.
Proof. repeat split. Qed.

(** Dangling and initialization alarms cannot be disabled by any warning
    option: only copy mode ([-eva-warn-copy-indeterminate=-f]) turns them
    into flags ([EvaEvalMonad.indeterminate_copy]). *)
Lemma deref_kinds_always_enabled : forall w,
  kind_enabled w KDangling = true /\ kind_enabled w KUninit = true.
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* Section 2: -eva-precision                                                 *)
(* ========================================================================= *)

(** Domain sets as characteristic records (the option is a string set). *)
Record domset : Type := {
  d_cvalue : bool; d_symlocs : bool; d_equality : bool; d_gauges : bool; d_octagon : bool }.

Definition domset_eqb (a b : domset) : bool :=
  Bool.eqb (d_cvalue a) (d_cvalue b) && Bool.eqb (d_symlocs a) (d_symlocs b) &&
  Bool.eqb (d_equality a) (d_equality b) && Bool.eqb (d_gauges a) (d_gauges b) &&
  Bool.eqb (d_octagon a) (d_octagon b).

Definition dom_cvalue_only : domset :=
  {| d_cvalue := true; d_symlocs := false; d_equality := false; d_gauges := false; d_octagon := false |}.

(** parameters.ml:1404-1410. *)
Definition precision_domains (n : Z) : domset := {|
  d_cvalue := true; d_symlocs := Z.leb 1 n; d_equality := Z.leb 2 n;
  d_gauges := Z.leb 3 n; d_octagon := Z.leb 5 n |}.

(** parameters.ml:1413 (index by precision level, 0 below 0). *)
Definition slevel_table : list Z := [0; 10; 20; 35; 60; 100; 160; 250; 500; 1000; 2000; 5000].

Definition table_get (t : list Z) (n : Z) : Z :=
  if Z.ltb n 0 then 0 else nth (Z.to_nat n) t 0.

(** Unified Eva option space: both the 13 tuning options bound by
    [-eva-precision] (parameters.ml:1420-1434) and the 7 correctness options
    (parameters.ml [parameters_correctness]) relevant to alarm emission. *)
Inductive eva_opt : Type :=
  | OMinLoopUnroll | OAutoLoopUnroll | OWideningDelay | OPathPartitioning | OSLevel
  | OILevel | OPLevel | OSubdivideNonLinear | ORmAssert | ODomains | OSplitReturn
  | OEqualityCallOpt | OOctagonCall
  | CWarnCopyIndeterminate | CAllocReturnsNull | CBuiltinsAuto | CUseSpec
  | CInitializedLocals | CUndefinedPointerComparisonPropagateAll | CWarnPointerArithmeticOutOfBounds.

(** Options bound by [-eva-precision] (parameters.ml:1420-1434). *)
Definition precision_bound_opts : list eva_opt :=
  [OMinLoopUnroll; OAutoLoopUnroll; OWideningDelay; OPathPartitioning; OSLevel; OILevel;
   OPLevel; OSubdivideNonLinear; ORmAssert; ODomains; OSplitReturn; OEqualityCallOpt; OOctagonCall].

(** Classification of options in [parameters.ml]: [true] for correctness
    options affecting alarm emission, [false] for precision/tuning options
    ([-eva-remove-redundant-alarms] ([ORmAssert]) only removes alarms
    implied by others). *)
Definition opt_is_correctness (o : eva_opt) : bool :=
  match o with
  | CWarnCopyIndeterminate | CAllocReturnsNull | CBuiltinsAuto | CUseSpec
  | CInitializedLocals | CUndefinedPointerComparisonPropagateAll
  | CWarnPointerArithmeticOutOfBounds => true
  | _ => false
  end.

Theorem precision_disjoint_from_correctness :
  (forall o, In o precision_bound_opts -> opt_is_correctness o = false) /\
  (forall o, opt_is_correctness o = true -> ~ In o precision_bound_opts).
Proof.
  assert (H : forall o, In o precision_bound_opts -> opt_is_correctness o = false).
  { intros o Hin. repeat (destruct Hin as [<-|Hin]; [reflexivity|]). contradiction. }
  split; [exact H|].
  intros o Hc Hin. rewrite (H o Hin) in Hc. discriminate.
Qed.

(** One option: current value, whether it is set (not default), and the
    [previous] reference of [set] (last value precision wrote). *)
Record opt (A : Type) : Type := { o_val : A; o_is_set : bool; o_prev : option A }.
Arguments o_val {A}. Arguments o_is_set {A}. Arguments o_prev {A}.

Definition user_set {A : Type} (v : A) (o : opt A) : opt A :=
  {| o_val := v; o_is_set := true; o_prev := o_prev o |}.

(** parameters.ml:1369-1392 ([~default:(n < 0)] clears the option). *)
Definition prec_set {A : Type} (eqb : A -> A -> bool) (dflt : A) (clear : bool) (t : A) (o : opt A)
  : opt A :=
  let unchanged := match o_prev o with Some p => eqb (o_val o) p | None => false end in
  let already := o_is_set o && negb unchanged in
  if already then o
  else if clear then {| o_val := dflt; o_is_set := false; o_prev := o_prev o |}
  else {| o_val := t; o_is_set := true; o_prev := Some t |}.

(** The verified variant: precision remembers whether the current value is
    its own write; any user write clears that ownership. *)
Record vopt (A : Type) : Type := { v_val : A; v_is_set : bool; v_owned : bool }.
Arguments v_val {A}. Arguments v_is_set {A}. Arguments v_owned {A}.

Definition vuser_set {A : Type} (v : A) (o : vopt A) : vopt A :=
  {| v_val := v; v_is_set := true; v_owned := false |}.

Definition vprec_set {A : Type} (dflt : A) (clear : bool) (t : A) (o : vopt A) : vopt A :=
  if v_is_set o && negb (v_owned o) then o
  else if clear then {| v_val := dflt; v_is_set := false; v_owned := false |}
  else {| v_val := t; v_is_set := true; v_owned := true |}.

(** Specification: a value the user set is never overwritten. *)
Definition user_value_kept {A : Type} (after : A) (v : A) : Prop := after = v.

Theorem vprec_set_keeps_user : forall A (dflt v t : A) clear (o : vopt A),
  v_val (vprec_set dflt clear t (vuser_set v o)) = v.
Proof. intros; reflexivity. Qed.

(** Upstream: for a non-negative precision (no clearing), the user's value
    survives exactly when it differs from the value precision wrote last. *)
Theorem prec_set_user_kept_iff : forall A eqb (dflt v t : A) (o : opt A),
  (forall x y, eqb x y = true <-> x = y) -> t <> v ->
  (o_val (prec_set eqb dflt false t (user_set v o)) = v <-> o_prev o <> Some v).
Proof.
  intros A eqb dflt v t o Heq Htv. unfold prec_set, user_set; simpl.
  destruct (o_prev o) as [p|]; simpl.
  - destruct (eqb v p) eqn:E; simpl.
    + apply Heq in E; subst p. split; [intros H; exfalso; apply Htv, H|intros H; exfalso; apply H; reflexivity].
    + split; [intros _ H; injection H as ->; rewrite (proj2 (Heq v v) eq_refl) in E; discriminate|reflexivity].
  - split; [intros _; discriminate|reflexivity].
Qed.

(** A run of [-eva-precision n] on the slevel and domains options. *)
Definition run_precision_slevel (n : Z) (o : opt Z) : opt Z :=
  prec_set Z.eqb 0 (Z.ltb n 0) (table_get slevel_table n) o.

Definition run_precision_domains (n : Z) (o : opt domset) : opt domset :=
  prec_set domset_eqb dom_cvalue_only (Z.ltb n 0) (precision_domains n) o.

Definition slevel_init : opt Z := {| o_val := 0; o_is_set := false; o_prev := None |}.
Definition domains_init : opt domset := {| o_val := dom_cvalue_only; o_is_set := false; o_prev := None |}.

(** Live: [-eva-precision 1 -then -eva-slevel 10 -eva-precision 3]. *)
Definition slevel_then_scenario : opt Z :=
  run_precision_slevel 3 (user_set 10 (run_precision_slevel 1 slevel_init)).

(** Live: [-eva-precision 0 -then -eva-domains cvalue -eva-precision 3]. *)
Definition domains_then_scenario : opt domset :=
  run_precision_domains 3 (user_set dom_cvalue_only (run_precision_domains 0 domains_init)).

Lemma slevel_then_value : o_val slevel_then_scenario = 35.
Proof. reflexivity. Qed.

Lemma domains_then_value : d_equality (o_val domains_then_scenario) = true.
Proof. reflexivity. Qed.

(** Same scenarios with the verified [set]. *)
Definition vrun_slevel (n : Z) (o : vopt Z) : vopt Z := vprec_set 0 (Z.ltb n 0) (table_get slevel_table n) o.
Definition vrun_domains (n : Z) (o : vopt domset) : vopt domset :=
  vprec_set dom_cvalue_only (Z.ltb n 0) (precision_domains n) o.

Definition vslevel_init : vopt Z := {| v_val := 0; v_is_set := false; v_owned := false |}.
Definition vdomains_init : vopt domset := {| v_val := dom_cvalue_only; v_is_set := false; v_owned := false |}.

Definition vslevel_then_scenario : vopt Z := vrun_slevel 3 (vuser_set 10 (vrun_slevel 1 vslevel_init)).
Definition vdomains_then_scenario : vopt domset :=
  vrun_domains 3 (vuser_set dom_cvalue_only (vrun_domains 0 vdomains_init)).

(* ========================================================================= *)
(* Section 3: precision and issue #198                                       *)
(* ========================================================================= *)

Theorem precision_enables_equality_domain : forall n, 2 <= n -> d_equality (precision_domains n) = true.
Proof. intros n H; unfold precision_domains; simpl; apply Z.leb_le; exact H. Qed.

Theorem precision_below_2_no_equality : forall n, n < 2 -> d_equality (precision_domains n) = false.
Proof. intros n H; unfold precision_domains; simpl; apply Z.leb_gt; exact H. Qed.

(** The equality domain's contribution to a read, as configured. *)
Definition coop_of (c : coop) (d : domset) : coop :=
  if d_equality d then c else fun _ _ => EvaAlarmset.all.

(** Soundness of the read of [q] in witness 1 of #198 for a domain set. *)
Definition free_read_sound (c : coop) (d : domset) : Prop := read_spec (coop_of c d) free_states free_eq 2.

Theorem fixed_coop_all_domains_sound : forall d, free_read_sound eq_coop_fixed d.
Proof.
  intros d. unfold free_read_sound, coop_of. destruct (d_equality d).
  - apply eq_coop_fixed_read_spec.
  - apply eq_coop_fixed_read_spec.
Qed.

Theorem upstream_coop_unsound_with_equality : forall d,
  d_equality d = true -> ~ free_read_sound eq_coop_upstream d.
Proof.
  intros d Hd. unfold free_read_sound, coop_of. rewrite Hd.
  destruct free_witness_facts as (H1 & _ & H3 & _).
  apply eq_coop_upstream_unsound; assumption.
Qed.

(* ========================================================================= *)
(* Section 4: diagnostics                                                    *)
(* ========================================================================= *)

Inductive shift_dir : Type := ShLeft | ShRight.

(** The operator word of the message of [Invalid_shift (_, None)] (invalid
    left operand): [Some d] names a direction, [None] stays neutral.
    alarmset.ml:296-297 always says "left shift", although the alarm is
    also generated for right shifts under [-warn-right-shift-negative]. *)
Definition lhs_shift_msg_upstream (_ : shift_dir) : option shift_dir := Some ShLeft.
Definition lhs_shift_msg_fixed (d : shift_dir) : option shift_dir := Some d.

Definition msg_describes (msg : shift_dir -> option shift_dir) (d : shift_dir) : Prop :=
  msg d = None \/ msg d = Some d.

(** Command-line options known to Eva relevant to equality propagation, and
    the options a help text refers to. *)
Inductive cli_opt : Type :=
  | OEqualityThroughCalls          (** -eva-equality-through-calls *)
  | OEqualityThroughCallsFunction  (** -eva-equality-through-calls-function *)
  | OEqualityCall.                 (** -eva-equality-call (removed name) *)

Definition registered (o : cli_opt) : bool :=
  match o with OEqualityCall => false | _ => true end.

(** parameters.ml:210-211: "Overrides -eva-equality-call." *)
Definition help_refers_upstream (o : cli_opt) : list cli_opt :=
  match o with OEqualityThroughCallsFunction => [OEqualityCall] | _ => [] end.

Definition help_refers_fixed (o : cli_opt) : list cli_opt :=
  match o with OEqualityThroughCallsFunction => [OEqualityThroughCalls] | _ => [] end.

Definition help_refs_registered (h : cli_opt -> list cli_opt) : Prop :=
  forall o r, In r (h o) -> registered r = true.
