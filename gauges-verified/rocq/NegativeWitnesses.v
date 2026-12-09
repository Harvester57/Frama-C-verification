(** * NegativeWitnesses: catalogue of the behaviours of Frama-C 34.0~beta
    [src/plugins/eva/domains/gauges/gauges_domain.ml] that the verified
    Gauges_core does not reproduce, or reproduces under a stated condition.

    Every entry has a stem.  Its theorems are named after the stem only:
    - [refute_<stem>[_<variant>]]: the faithful model of the upstream
      behaviour violates a specification predicate (statement of the form
      [~ spec upstream_operation], proved on a concrete, computed instance);
    - [fixed_<stem>[_<variant>]_satisfies_spec]: the positive counterpart,
      for every input.  For the entries of class [bug] and for
      [join_iterations_swap], [messy_join], [gauge_from_state_truncation]
      it is the verified operation of Gauges_core against the very same
      specification.  For the preconditions it is the same operation
      under the stated condition.  Two entries are NOT repairs of
      Gauges_core: in [bounds_delta_not_pointwise] the operation is
      unchanged and it is the specification that is weakened, and in
      [mul_ct_zero_imprecise] the function that meets the specification is
      defined in this file only (Gauges_core keeps the upstream one);
    - [companion_<stem>_<what>]: a concrete instance or a side fact.
    All the theorems of this file are closed under the global context.

    The classification of an entry is NOT part of the theorem names.  It is
    the [class] field of the machine-readable lines below, read by verify.sh
    (identifier of an entry: [<class>_<stem>]):
    - [bug]: a defect confirmed on live Frama-C by the differential probe
      (the [diff] field names its entry of [known_bugs] in
      gauges-verified/diff/diff_report.json, which must say
      [reproduced_live]);
    - [design]: a design assumption or a latent defect of the source that is
      proved at the level of the model only and was not shown reachable
      from a C program;
    - [precond]: a documented precondition (an [assert] of the source), with
      the total answer of the model;
    - [cand]: a rejected candidate.
    Reclassifying an entry is the edit of one line: no theorem, proof or
    [Print Assumptions] directive changes.  The [lines] field gives the
    lines of gauges_domain.ml; [diff] is an identifier of diff_report.json
    or [none].

    WITNESS stem=join_iterations_swap class=design lines=632-634 diff=cand_join_iterations_swap
    WITNESS stem=messy_join class=design lines=599-616,661-670,674,694,1272 diff=cand_messy_join_live
    WITNESS stem=pointer_narrow_cast class=bug lines=992-993,1031-1051 diff=bug_gauges_pointer_narrow_cast
    WITNESS stem=absolute_pointer_wrap class=bug lines=1011-1014,1035-1039 diff=bug_gauges_absolute_pointer_wrap
    WITNESS stem=gauge_from_state_truncation class=design lines=964-977 diff=none
    WITNESS stem=backward_loop_distinct_ids class=precond lines=913-921 diff=none
    WITNESS stem=bounds_delta_not_pointwise class=design lines=82-91 diff=none
    WITNESS stem=store_gauge_precise_coeff class=precond lines=1057-1075 diff=none
    WITNESS stem=empty_loop_stack class=precond lines=547-549,739-743 diff=none
    WITNESS stem=mul_ct_zero_imprecise class=design lines=115-120 diff=none

    The faithful upstream operations are those of the model
    ([g_join_upstream], [g_widen_upstream], [g_translate_exp_upstream],
    [g_assign_upstream], [g_gauge_from_state_upstream]) or small functions
    defined here from the cited lines. *)

From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec IvalLattice IvalArith.
From GaugesVerified Require Import GaugesTypes GaugesBounds GaugesLattice GaugesTransfer.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Specifications shared by several entries                                  *)
(** ========================================================================= *)

(** A join is sound when a successful result contains both operands. *)
Definition join_sound_spec (join : gstate -> gstate -> option gstate) : Prop :=
  forall s1 s2 s cs,
    wf_gstate s1 -> wf_gstate s2 -> join s1 s2 = Some s ->
    (gamma_gstate s1 cs -> gamma_gstate s cs) /\
    (gamma_gstate s2 cs -> gamma_gstate s cs).

(** The same for a widening at a loop head. *)
Definition widen_sound_spec (widen : loop_id -> gstate -> gstate -> option gstate) : Prop :=
  forall stmt s1 s2 s cs,
    wf_gstate s1 -> wf_gstate s2 -> widen stmt s1 s2 = Some s ->
    (gamma_gstate s1 cs -> gamma_gstate s cs) /\
    (gamma_gstate s2 cs -> gamma_gstate s cs).

(** A translation of expressions is sound on a class of configurations,
    states and expressions when the gauge it returns contains every value
    the expression can take in a concrete state of the abstract state. *)
Definition translate_sound_on (Pc : gconfig -> Prop) (Ps : gstate -> Prop)
    (Pe : gexp -> Prop) (tr : gconfig -> gstate -> gexp -> option gauge) : Prop :=
  forall cfg s cs e g c,
    Pc cfg -> Ps s -> Pe e ->
    cfg_wf cfg -> wf_gstate s -> gexp_wf e ->
    gamma_gstate s cs ->
    gexp_sem cfg (gc_env cs) e c ->
    tr cfg s e = Some g ->
    gamma_gauge (gc_lams cs) g c.

Lemma translate_exp_sound_on : forall Pc Ps Pe,
  translate_sound_on Pc Ps Pe g_translate_exp.
Proof.
  intros Pc Ps Pe cfg s cs e g c _ _ _ Hcfg Hwfs Hwfe Hg Hsem Ht.
  exact (g_translate_exp_sound cfg s cs e g c Hcfg Hwfs Hwfe Hg Hsem Ht).
Qed.

(** An assignment to a tracked variable is sound when the new abstract state
    contains the concrete state updated with any value of the expression. *)
Definition assign_var_sound_spec
    (assign : gconfig -> gstate -> gdest -> gexp -> gstate) : Prop :=
  forall cfg s cs b e c,
    cfg_wf cfg -> wf_gstate s -> gexp_wf e ->
    gamma_gstate s cs ->
    gexp_sem cfg (gc_env cs) e c ->
    gamma_gstate (assign cfg s (GDVar b) e)
      (mk_gcs (env_set (gc_env cs) b c) (gc_lams cs)).

Definition loop_ids (s : gstate) : list loop_id := map fst (gs_loops s).

(** ========================================================================= *)
(** Entry [join_iterations_swap] (gauges_domain.ml lines 632-634)             *)
(** ========================================================================= *)

(** In [join_iterations], the branch [| 1 ->] ("one more iteration in s1")
    reads [let coeffs, ct1, ct2 = join_consecutive_lambda n2 ct2 ct1]: the
    map computed from [ct2] is bound to [ct1] and conversely.  At the
    innermost level the swap is harmless, because [join_same_lambda] is
    symmetric.  When an outer loop takes that branch and the inner loop is
    precise on one side and generalised on the other, the inner level
    removes the slope from the wrong map: [join] and [widen], which starts
    with the same [join_iterations], lose concrete states of their second
    argument.  The faithful functions are [g_join_upstream] and
    [g_widen_upstream]; the verified [g_join] and [g_widen] put the two maps
    back in order.  The instance is [cex_s1], [cex_s2] of
    [GaugesLattice.v]: two nested loops and one integer variable. *)

Theorem refute_join_iterations_swap : ~ join_sound_spec g_join_upstream.
Proof.
  intro H.
  destruct (H cex_s1 cex_s2 cex_out cex_cs cex_s1_wf cex_s2_wf cex_join_upstream)
    as [_ K].
  exact (cex_out_not_gamma (K cex_s2_gamma)).
Qed.

Theorem refute_join_iterations_swap_widen : ~ widen_sound_spec g_widen_upstream.
Proof.
  intro H.
  destruct (H 10 cex_s1 cex_s2 cex_out cex_cs cex_s1_wf cex_s2_wf cex_widen_upstream)
    as [_ K].
  exact (cex_out_not_gamma (K cex_s2_gamma)).
Qed.

Theorem fixed_join_iterations_swap_satisfies_spec : join_sound_spec g_join.
Proof.
  intros s1 s2 s cs W1 W2 H. split.
  - exact (g_join_sound_l s1 s2 s cs W1 W2 H).
  - exact (g_join_sound_r s1 s2 s cs W1 W2 H).
Qed.

Theorem fixed_join_iterations_swap_widen_satisfies_spec : widen_sound_spec g_widen.
Proof.
  intros stmt s1 s2 s cs W1 W2 H. split.
  - exact (g_widen_sound_l stmt s1 s2 s cs W1 W2 H).
  - exact (g_widen_sound_r stmt s1 s2 s cs W1 W2 H).
Qed.

(** The computed instance: the upstream join returns [cex_out], which
    excludes the concrete state [cex_cs] of its second argument (variable
    equal to 110, inner counter 1, outer counter 0); the verified join
    keeps it. *)
Theorem companion_join_iterations_swap_instance :
  g_join_upstream cex_s1 cex_s2 = Some cex_out /\
  g_widen_upstream 10 cex_s1 cex_s2 = Some cex_out /\
  gamma_gstate cex_s2 cex_cs /\
  ~ gamma_gstate cex_out cex_cs /\
  exists s, g_join cex_s1 cex_s2 = Some s /\ gamma_gstate s cex_cs.
Proof.
  split; [exact cex_join_upstream |].
  split; [exact cex_widen_upstream |].
  split; [exact cex_s2_gamma |].
  split; [exact cex_out_not_gamma | exact cex_join_fixed].
Qed.

(** With a single loop the two versions agree on the same kind of input
    (one more iteration in the first argument): the swap alone changes
    nothing. *)
Definition swap_one_s1 : gstate :=
  mk_gs (Leaf 1 (mk_gv 0 (IvalSpec.inject_range (Some 3) (Some 4))))
        [(10, PreciseIteration 1)].

Definition swap_one_s2 : gstate :=
  mk_gs (Leaf 1 (mk_gv 0 (IvalSpec.inject_range (Some 0) (Some 0))))
        [(10, PreciseIteration 0)].

Theorem companion_join_iterations_swap_single_loop_instance :
  g_join_upstream swap_one_s1 swap_one_s2 = g_join swap_one_s1 swap_one_s2 /\
  g_join swap_one_s1 swap_one_s2 <> None.
Proof.
  split; [vm_compute; reflexivity | vm_compute; discriminate].
Qed.

(** ========================================================================= *)
(** Entry [messy_join] (lines 599-616, 661-670, 674, 694, 1272)               *)
(** ========================================================================= *)

(** [join_iterations] raises [MessyJoin] on two loop stacks of different
    depths or with different loops at the same depth.  [G.join] catches it
    and returns [empty], the state with no value and NO loop ([with
    MessyJoin -> empty], line 670); [G.widen] lets the exception escape
    (line 694); [G.is_included] calls [List.for_all2], which raises
    [Invalid_argument] on lists of different lengths (line 674); and
    [D.top = G.empty] carries the comment "must not be used, not neutral
    w.r.t. join" (line 1272).

    [empty] describes no concrete state inside a loop: the concretization
    asks for one counter per loop of the stack.  The model answers [None]
    for such a join or widening and [false] for the inclusion.  The
    function below is line 670 on top of the verified [g_join], so that the
    entry is independent of the previous one. *)
Definition join_messy_upstream (s1 s2 : gstate) : option gstate :=
  match g_join s1 s2 with
  | Some s => Some s
  | None => Some g_empty
  end.

(** One loop (statement 7) that has run twice, the variable 1 equal to 5. *)
Definition messy_s1 : gstate := mk_gs (Leaf 1 (gv_of_int 5)) [(7, PreciseIteration 2)].

Definition messy_cs : gcstate := mk_gcs (fun _ => (base_null, 5)) [2].

Lemma messy_s1_wf : wf_gstate messy_s1.
Proof.
  split.
  - split; [apply wf_some; constructor |].
    intros b v H. unfold messy_s1, am_find, pt_find in H. cbn [gs_mv pt_find_aux] in H.
    destruct (Z.eqb b 1); [| discriminate H].
    inversion H; subst. apply gt_gv_of_int_wf.
  - unfold messy_s1. cbn [gs_loops].
    constructor; [cbn [snd wf_iter_info]; lia | constructor].
Qed.

Lemma messy_s1_gamma : gamma_gstate messy_s1 messy_cs.
Proof.
  split.
  - unfold gamma_loops, messy_s1, messy_cs. cbn [gs_loops gc_lams].
    constructor; [| constructor].
    cbn [snd]. split; [lia | apply gb_singleton_sound].
  - intros b v H. unfold messy_s1, am_find, pt_find in H. cbn [gs_mv pt_find_aux] in H.
    destruct (Z.eqb b 1); [| discriminate H].
    inversion H; subst.
    exists 5, [0]. cbn [g_ct g_coeffs messy_cs gc_env gc_lams fst snd].
    split; [apply gt_gv_of_int_gamma |].
    split; [| reflexivity].
    unfold coeffs_of, messy_s1. cbn [gs_loops map snd coeff_of disp_ok hd tl].
    split; [apply in_scaled_zero | exact I].
Qed.

(** [empty] is outside the concretization of every state that has at least
    one loop: no concrete state belongs to both. *)
Theorem companion_messy_join_empty_outside_gamma : forall s cs,
  gs_loops s <> [] -> gamma_gstate s cs -> ~ gamma_gstate g_empty cs.
Proof.
  intros s cs Hne [HL _] [HE _].
  apply gamma_loops_length in HL. apply gamma_loops_length in HE.
  cbn [g_empty gs_loops length] in HE.
  destruct (gs_loops s) as [| sl q]; [contradiction Hne; reflexivity |].
  cbn [length] in HL. rewrite <- HE in HL. discriminate HL.
Qed.

Theorem refute_messy_join : ~ join_sound_spec join_messy_upstream.
Proof.
  intro H.
  assert (E : join_messy_upstream messy_s1 g_empty = Some g_empty)
    by (vm_compute; reflexivity).
  destruct (H messy_s1 g_empty g_empty messy_cs messy_s1_wf g_empty_wf E) as [K _].
  refine (companion_messy_join_empty_outside_gamma messy_s1 messy_cs _ messy_s1_gamma
            (K messy_s1_gamma)).
  unfold messy_s1. cbn [gs_loops]. discriminate.
Qed.

Theorem fixed_messy_join_satisfies_spec : join_sound_spec g_join.
Proof.
  exact fixed_join_iterations_swap_satisfies_spec.
Qed.

(** The honest answer: no join and no widening for two different loop
    stacks, and no exception. *)
Theorem fixed_messy_join_none_satisfies_spec : forall s1 s2,
  loop_ids s1 <> loop_ids s2 ->
  g_join s1 s2 = None /\ forall stmt, g_widen stmt s1 s2 = None.
Proof.
  intros s1 s2 Hne. unfold loop_ids in Hne. split.
  - destruct (g_join s1 s2) as [s |] eqn:E; [| reflexivity].
    destruct (g_join_ids s1 s2 s E) as [A B]. contradiction Hne. congruence.
  - intros stmt. destruct (g_widen stmt s1 s2) as [s |] eqn:E; [| reflexivity].
    destruct (g_widen_ids stmt s1 s2 s E) as [A B]. contradiction Hne. congruence.
Qed.

Lemma loops_is_included_length : forall l1 l2,
  loops_is_included l1 l2 = true -> length l1 = length l2.
Proof.
  induction l1 as [| [id1 i1] q1 IH]; intros [| [id2 i2] q2] H;
    unfold loops_is_included in H; cbn [loops_is_included_hc] in H; try discriminate H.
  - reflexivity.
  - apply andb_true_iff in H. destruct H as [_ H].
    cbn [length]. f_equal. apply IH. exact H.
Qed.

(** The inclusion test is total: [false] on stacks of different depths
    (upstream: [Invalid_argument "List.for_all2"]). *)
Theorem fixed_messy_join_is_included_satisfies_spec : forall s1 s2,
  length (gs_loops s1) <> length (gs_loops s2) -> g_is_included s1 s2 = false.
Proof.
  intros s1 s2 Hne. unfold g_is_included, g_is_included_hc.
  destruct (loops_is_included_hc gauges_hc_hooks_default (gs_loops s1) (gs_loops s2)) eqn:E.
  - contradiction Hne. apply loops_is_included_length. exact E.
  - apply andb_false_r.
Qed.

(** The instance: upstream forgets the loop, the model declines. *)
Theorem companion_messy_join_instance :
  join_messy_upstream messy_s1 g_empty = Some g_empty /\
  g_join messy_s1 g_empty = None /\
  g_widen 7 messy_s1 g_empty = None /\
  g_is_included messy_s1 g_empty = false /\
  gamma_gstate messy_s1 messy_cs /\
  ~ gamma_gstate g_empty messy_cs.
Proof.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [exact messy_s1_gamma |].
  refine (companion_messy_join_empty_outside_gamma messy_s1 messy_cs _ messy_s1_gamma).
  unfold messy_s1. cbn [gs_loops]. discriminate.
Qed.

(** The top of the model, [g_top], forgets every value and slope but keeps
    the loop stack (and is sound: [GaugesBounds.g_top_sound]). *)
Theorem companion_messy_join_top_keeps_stack : forall s,
  loop_ids (g_top s) = loop_ids s /\
  forall cs env, gamma_gstate s cs -> gamma_gstate (g_top s) (mk_gcs env (gc_lams cs)).
Proof.
  intros s. split.
  - unfold loop_ids. cbn [g_top gs_loops]. apply map_fst_map.
    intros [id [n | nb cs]]; reflexivity.
  - intros cs env H. exact (g_top_sound s cs env H).
Qed.

(** ========================================================================= *)
(** Entry [pointer_narrow_cast] (lines 992-993 and 1031-1051)                 *)
(** ========================================================================= *)

(** [fits_in_type ~is_cast:true typ g] keeps every gauge whose value is a
    pointer ([else g], "we consider pointers offsets never overflow", line
    1050), whatever the destination type of the cast.  A tracked pointer
    cast to an integer type narrower than a pointer therefore keeps the
    gauge of the pointer, while the value of the cast is an integer (the low
    bits of an address).  The verified [g_fits_in_type] refuses such a cast
    and the translation gives up.

    The instance is [gt_ce_cast_state], [gt_ce_cast_exp] of
    [GaugesTransfer.v]: the variable 1 holds the address of base 2 and is
    cast to an 8-bit integer.  The specification is restricted to the
    default configuration and to states without loops: the defect needs
    neither an option nor a loop. *)
Definition narrow_cast_spec (tr : gconfig -> gstate -> gexp -> option gauge) : Prop :=
  translate_sound_on (fun cfg => cfg = gconfig_default) (fun s => gs_loops s = [])
    (fun _ => True) tr.

Theorem refute_pointer_narrow_cast : ~ narrow_cast_spec g_translate_exp_upstream.
Proof.
  intro H.
  destruct g_translate_exp_upstream_cast_unsound
    as [Hc [Hs [He [Hg [Hsem [g [Ht Hn]]]]]]].
  apply Hn.
  exact (H gconfig_default gt_ce_cast_state gt_ce_cast_cs gt_ce_cast_exp g (base_null, 5)
           eq_refl eq_refl I Hc Hs He Hg Hsem Ht).
Qed.

Theorem fixed_pointer_narrow_cast_satisfies_spec : narrow_cast_spec g_translate_exp.
Proof.
  apply translate_exp_sound_on.
Qed.

(** On the instance the verified translation returns nothing, so the
    assignment forgets the destination. *)
Theorem companion_pointer_narrow_cast_instance :
  g_translate_exp gconfig_default gt_ce_cast_state gt_ce_cast_exp = None /\
  g_translate_exp_upstream gconfig_default gt_ce_cast_state gt_ce_cast_exp <> None.
Proof.
  split; [vm_compute; reflexivity | vm_compute; discriminate].
Qed.

(** The same defect seen from the assignment [e = (signed char) p] with [e]
    the variable 3: upstream stores the address of base 2 as the value of
    the 8-bit variable. *)
Theorem refute_pointer_narrow_cast_assign : ~ assign_var_sound_spec g_assign_upstream.
Proof.
  intro H.
  destruct g_translate_exp_upstream_cast_unsound
    as [Hc [Hs [He [Hg [Hsem _]]]]].
  pose proof (H gconfig_default gt_ce_cast_state gt_ce_cast_cs 3 gt_ce_cast_exp
                (base_null, 5) Hc Hs He Hg Hsem) as [_ Hv].
  assert (E : am_find 3 (gs_mv (g_assign_upstream gconfig_default gt_ce_cast_state
                                  (GDVar 3) gt_ce_cast_exp))
              = Some (mk_gv 2 (IvalSpec.inject_singleton 0)))
    by (vm_compute; reflexivity).
  destruct (Hv 3 _ E) as [c0 [ds [[Hb _] _]]].
  vm_compute in Hb. discriminate Hb.
Qed.

Theorem fixed_pointer_narrow_cast_assign_satisfies_spec : assign_var_sound_spec g_assign.
Proof.
  intros cfg s cs b e c Hcfg Hwfs Hwfe Hg Hsem.
  exact (g_assign_var_sound cfg s cs b e c Hcfg Hwfs Hwfe Hg Hsem).
Qed.

(** ========================================================================= *)
(** Entry [absolute_pointer_wrap] (lines 1011-1014 and 1035-1039)             *)
(** ========================================================================= *)

(** [fits_in_type] returns the gauge of an operation that is not a cast
    without any range check when the overflow alarm of the signedness of the
    type is on (lines 1036-1039).  A pointer type is classified as an
    unsigned integer range ([TSPtr ir]), so with [Kernel.UnsignedOverflow]
    the check is skipped for pointer arithmetic ([PlusPI], [MinusPI], lines
    1011-1014) too, although no alarm protects pointer arithmetic: the
    evaluator wraps an absolute address at the width of a pointer.  The
    verified [g_fits_in_type] never skips the check for a pointer type.

    The instance is [gt_ce_ptr_cfg], [gt_ce_ptr_state], [gt_ce_ptr_exp] of
    [GaugesTransfer.v]: [p - 1] with [p] the null pointer is [2^64 - 1], and
    the upstream gauge says [-1].  The specification is restricted to
    configurations with the unsigned-overflow alarm, states without loops
    and expressions without casts. *)
Fixpoint gexp_cast_free (e : gexp) : Prop :=
  match e with
  | GELeaf _ _ => True
  | GEVar _ _ _ => True
  | GECast _ _ _ => False
  | GENeg _ _ e1 => gexp_cast_free e1
  | GEBin _ _ _ e1 e2 => gexp_cast_free e1 /\ gexp_cast_free e2
  end.

Definition pointer_wrap_spec (tr : gconfig -> gstate -> gexp -> option gauge) : Prop :=
  translate_sound_on (fun cfg => cfg_unsigned_overflow cfg = true)
    (fun s => gs_loops s = []) gexp_cast_free tr.

Theorem refute_absolute_pointer_wrap : ~ pointer_wrap_spec g_translate_exp_upstream.
Proof.
  intro H.
  destruct g_translate_exp_upstream_ptr_arith_unsound
    as [Hc [Hs [He [Hg [Hsem [g [Ht Hn]]]]]]].
  apply Hn.
  exact (H gt_ce_ptr_cfg gt_ce_ptr_state gt_ce_ptr_cs gt_ce_ptr_exp g
           (base_null, 18446744073709551615)
           eq_refl eq_refl (conj I I) Hc Hs He Hg Hsem Ht).
Qed.

Theorem fixed_absolute_pointer_wrap_satisfies_spec : pointer_wrap_spec g_translate_exp.
Proof.
  apply translate_exp_sound_on.
Qed.

(** On the instance the verified translation returns nothing.  Without the
    unsigned-overflow alarm upstream checks the range and returns nothing
    either: the defect needs the option. *)
Theorem companion_absolute_pointer_wrap_instance :
  g_translate_exp gt_ce_ptr_cfg gt_ce_ptr_state gt_ce_ptr_exp = None /\
  g_translate_exp_upstream gt_ce_ptr_cfg gt_ce_ptr_state gt_ce_ptr_exp <> None /\
  g_translate_exp_upstream gconfig_default gt_ce_ptr_state gt_ce_ptr_exp = None.
Proof.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; discriminate | vm_compute; reflexivity].
Qed.

(** ========================================================================= *)
(** Entry [gauge_from_state_truncation] (lines 964-977)                       *)
(** ========================================================================= *)

(** [gauge_from_state] builds the list of the coefficients of a base loop by
    loop and stops at the first [MultipleIterations] loop whose map has no
    binding for the base ([with Not_found -> []], line 974): the
    coefficients of the outer loops are dropped, although a missing binding
    means a zero coefficient for THAT loop only.  This is unsound on a state
    where an inner loop has no binding and an outer loop has a non-zero
    coefficient.  Whether upstream can build such a state is not known: the
    companions show that the truncating and the total versions agree on
    dense states and that [store_gauge] produces a dense state for the base
    it stores.  The verified domain uses the total [g_extract_gauge].

    The instance is [gt_ce_trunc_state] of [GaugesTransfer.v].  The
    specification is restricted to the default configuration and to the
    read of one variable. *)
Definition gexp_is_var (e : gexp) : Prop :=
  match e with
  | GEVar _ _ _ => True
  | _ => False
  end.

Definition truncation_spec (tr : gconfig -> gstate -> gexp -> option gauge) : Prop :=
  translate_sound_on (fun cfg => cfg = gconfig_default) (fun _ => True) gexp_is_var tr.

Theorem refute_gauge_from_state_truncation : ~ truncation_spec g_translate_exp_upstream.
Proof.
  intro H.
  destruct g_translate_exp_upstream_truncation_unsound
    as [Hs [He [Hg [Hsem [g [Ht Hn]]]]]].
  apply Hn.
  assert (Hc : cfg_wf gconfig_default)
    by (unfold cfg_wf; cbn [cfg_ptr_bits gconfig_default]; lia).
  exact (H gconfig_default gt_ce_trunc_state gt_ce_trunc_cs gt_ce_trunc_exp g (base_null, 3)
           eq_refl I I Hc Hs He Hg Hsem Ht).
Qed.

Theorem fixed_gauge_from_state_truncation_satisfies_spec :
  truncation_spec g_translate_exp.
Proof.
  apply translate_exp_sound_on.
Qed.

(** On a dense state (every [MultipleIterations] loop binds the base) the
    truncating version is the total one, for the gauge and for the
    translation of a variable. *)
Theorem companion_gauge_from_state_truncation_dense : forall s b,
  gt_dense b (gs_loops s) ->
  g_gauge_from_state_upstream s b = g_extract_gauge s b /\
  forall cfg ty o,
    g_translate_exp_upstream cfg s (GEVar ty o b) = g_translate_exp cfg s (GEVar ty o b).
Proof.
  intros s b H.
  pose proof (g_gauge_from_state_upstream_dense s b H) as E.
  split; [exact E |].
  intros cfg ty o. unfold g_translate_exp_upstream, g_translate_exp.
  cbn [g_translate_gen]. rewrite E. reflexivity.
Qed.

Lemma store_coeffs_dense : forall b l cs l',
  wf_loops l ->
  g_store_coeffs b l cs = Some l' -> gt_dense b l'.
Proof.
  intros b. induction l as [| [sid ii] q IH]; intros cs l' Wl H;
    unfold g_store_coeffs in H; cbn [g_store_coeffs_hc] in H; cbv zeta in H.
  - inversion H; subst. constructor.
  - apply wf_loops_cons_inv in Wl. destruct Wl as [Wi Wq].
    destruct (g_store_coeffs_hc gauges_hc_hooks_default b q (tl cs)) as [q' |] eqn:Eq; [| discriminate H].
    destruct ii as [n | nb coeffs].
    + destruct (gb_equal (hd gb_zero cs) gb_zero); [| discriminate H].
      inversion H; subst. constructor; [exact I | exact (IH _ _ Wq Eq)].
    + inversion H; subst. constructor; [| exact (IH _ _ Wq Eq)].
      cbn [snd] in *. destruct Wi as [_ [Hpt _]].
      rewrite am_find_add_hc_same by (auto || exact Hpt). discriminate.
Qed.

(** [store_gauge] binds the base in every [MultipleIterations] loop. *)
Theorem companion_gauge_from_state_truncation_store_dense : forall b g s s',
  wf_gstate s -> g_store_gauge b g s = Some s' -> gt_dense b (gs_loops s').
Proof.
  intros b g s s' [_ Wl] H. unfold g_store_gauge, g_store_gauge_hc in H.
  destruct (g_store_coeffs_hc gauges_hc_hooks_default b (gs_loops s) (g_coeffs g)) as [l |] eqn:E;
    [| discriminate H].
  inversion H; subst. cbn [gs_loops]. exact (store_coeffs_dense b _ _ _ Wl E).
Qed.

(** ========================================================================= *)
(** Entry [backward_loop_distinct_ids] (lines 913-921)                        *)
(** ========================================================================= *)

(** [backward_loop] reduces the counter of the single loop with a non-zero
    coefficient for the base, and its local function [replace] finds that
    loop again by its identifier ([if stmt == stmt'], line 917).  With two
    loops of the stack sharing an identifier the bounds computed for one
    loop land on the other.  [g_backward_loop] is that function, and its
    soundness theorem has the precondition that the identifiers of the
    stack are pairwise distinct.  The companion shows that the operations
    of the domain keep the identifiers distinct, [g_enter_loop] under the
    condition that the loop entered is not already in the stack.  That
    this condition holds in the analysis (a loop is not entered again
    before it is left) is an assumption about the caller, not a theorem.

    The instance is [gt_ce_dup_state] of [GaugesTransfer.v]. *)
Definition backward_sound_on (P : gstate -> Prop)
    (bl : gstate -> base_id -> gval -> gbackward) : Prop :=
  forall s cs b v,
    P s -> wf_gstate s -> wf_gv v ->
    gamma_gstate s cs -> gamma_gv v (gc_env cs b) ->
    bl s b v <> GBBottom /\
    (forall s', bl s b v = GBReduced s' -> wf_gstate s' /\ gamma_gstate s' cs).

Theorem refute_backward_loop_distinct_ids :
  ~ backward_sound_on (fun _ => True) g_backward_loop.
Proof.
  intro H.
  destruct g_backward_loop_duplicate_ids_unsound as [Hw [Hg [Hv [s' [Hr Hn]]]]].
  destruct (H gt_ce_dup_state gt_ce_dup_cs 1 (gv_of_int 8) I Hw (gt_gv_of_int_wf 8) Hg Hv)
    as [_ K].
  exact (Hn (proj2 (K s' Hr))).
Qed.

Theorem fixed_backward_loop_distinct_ids_satisfies_spec :
  backward_sound_on (fun s => NoDup (loop_ids s)) g_backward_loop.
Proof.
  intros s cs b v Hnd Hw Hwv Hg Hv.
  exact (g_backward_loop_sound s cs b v Hw Hwv Hnd Hg Hv).
Qed.

(** Every operation keeps the identifiers pairwise distinct. *)
Theorem companion_backward_loop_distinct_ids_preserved :
  (forall l s, ~ In l (loop_ids s) -> NoDup (loop_ids s) ->
               NoDup (loop_ids (g_enter_loop l s))) /\
  (forall s s', g_inc s = Some s' -> NoDup (loop_ids s) -> NoDup (loop_ids s')) /\
  (forall l s s', g_leave_loop l s = Some s' -> NoDup (loop_ids s) ->
                  NoDup (loop_ids s') /\ ~ In l (loop_ids s')) /\
  (forall s1 s2 s, g_join s1 s2 = Some s -> NoDup (loop_ids s1) -> NoDup (loop_ids s)) /\
  (forall stmt s1 s2 s, g_widen stmt s1 s2 = Some s -> NoDup (loop_ids s1) ->
                        NoDup (loop_ids s)) /\
  (forall s1 s2, NoDup (loop_ids s1) -> NoDup (loop_ids (g_narrow s1 s2))) /\
  (forall bs s, NoDup (loop_ids s) -> NoDup (loop_ids (g_kill_bases bs s))) /\
  (forall cfg s d e, loop_ids (g_assign cfg s d e) = loop_ids s) /\
  (forall s b v s', g_assume s b v = Some s' -> loop_ids s' = loop_ids s).
Proof.
  split; [exact g_enter_loop_nodup |].
  split; [exact g_inc_nodup |].
  split; [exact g_leave_loop_nodup |].
  split; [exact g_join_nodup |].
  split; [exact g_widen_nodup |].
  split; [exact g_narrow_nodup |].
  split; [exact g_kill_bases_nodup |].
  split; [exact g_assign_loop_ids | exact g_assume_loop_ids].
Qed.

(** ========================================================================= *)
(** Entry [bounds_delta_not_pointwise] (lines 82-91)                          *)
(** ========================================================================= *)

(** [Bounds.delta i1 i2] subtracts the lower ends and the upper ends of its
    arguments and reorders the two results.  It is NOT the set of the
    differences [x - k] of a point of [i2] and a point of [i1].  What it
    guarantees, and what the slope inference of [join_consecutive_lambda]
    needs, is the existential reading: every point of [i2] is a point of
    [i1] plus a point of the result.  This is a design fact of the source,
    not a defect; the operation is the same on both sides and it is the
    specification that changes. *)
Definition delta_pointwise_spec (delta : gbounds -> gbounds -> gbounds) : Prop :=
  forall i1 i2 x k,
    wf_gb i1 -> gamma_gb i2 x -> gamma_gb i1 k -> gamma_gb (delta i1 i2) (x - k).

Definition delta_existential_spec (delta : gbounds -> gbounds -> gbounds) : Prop :=
  forall i1 i2 x,
    wf_gb i1 -> gamma_gb i2 x ->
    exists k, gamma_gb i1 k /\ gamma_gb (delta i1 i2) (x - k).

Theorem refute_bounds_delta_not_pointwise : ~ delta_pointwise_spec gb_delta.
Proof.
  intro H.
  destruct gb_delta_not_pointwise as [i1 [i2 [x [k [W [G2 [G1 Hn]]]]]]].
  exact (Hn (H i1 i2 x k W G2 G1)).
Qed.

Theorem fixed_bounds_delta_not_pointwise_satisfies_spec : delta_existential_spec gb_delta.
Proof.
  intros i1 i2 x W G. exact (gb_delta_sound i1 i2 x W G).
Qed.

(** The pointwise specification is the one of the interval difference; on
    [0 .. 1] and [0 .. 10] the delta is [0 .. 9] and the difference is
    [-1 .. 10]. *)
Theorem companion_bounds_delta_not_pointwise_difference :
  delta_pointwise_spec (fun i1 i2 => gb_add i2 (gb_neg i1)) /\
  gb_delta (mk_gb (Some 0) (Some 1)) (mk_gb (Some 0) (Some 10)) = mk_gb (Some 0) (Some 9) /\
  gb_add (mk_gb (Some 0) (Some 10)) (gb_neg (mk_gb (Some 0) (Some 1)))
    = mk_gb (Some (-1)) (Some 10).
Proof.
  split.
  - intros i1 i2 x k _ G2 G1.
    replace (x - k) with (x + - k) by lia.
    apply gb_add_sound; [exact G2 | apply gb_neg_sound; exact G1].
  - split; vm_compute; reflexivity.
Qed.

(** ========================================================================= *)
(** Entry [store_gauge_precise_coeff] (lines 1057-1075)                       *)
(** ========================================================================= *)

(** [store_gauge] asserts that the coefficient of the gauge facing a
    [PreciseIteration] loop is zero ([assert (Bounds.equal cb Bounds.zero)],
    line 1071).  The frozen [g_store_gauge] is the same function with
    [None] for the failed assertion.  The assertion can be violated by a
    well-formed gauge and a well-formed state; it cannot by a gauge that
    the translation of an expression returned for that state, and
    [g_assign] forgets the destination when the store fails, so it is total
    and sound in every case
    ([fixed_pointer_narrow_cast_assign_satisfies_spec]). *)
Definition store_total_on (P : gauge -> gstate -> Prop) : Prop :=
  forall b g s, P g s -> wf_gauge g -> wf_gstate s -> g_store_gauge b g s <> None.

Definition store_ce_gauge : gauge := mk_gauge (gv_of_int 0) [mk_gb (Some 1) (Some 1)].

Definition store_ce_state : gstate := mk_gs am_empty [(7, PreciseIteration 0)].

Theorem refute_store_gauge_precise_coeff : ~ store_total_on (fun _ _ => True).
Proof.
  intro H.
  assert (Wg : wf_gauge store_ce_gauge).
  { split; [apply gt_gv_of_int_wf |].
    unfold store_ce_gauge. cbn [g_coeffs].
    constructor; [unfold wf_gb; cbn [gb_lo gb_hi]; lia | constructor]. }
  assert (Ws : wf_gstate store_ce_state).
  { split.
    - apply am_wf_empty.
    - unfold store_ce_state. cbn [gs_loops].
      constructor; [cbn [snd wf_iter_info]; lia | constructor]. }
  apply (H 1 store_ce_gauge store_ce_state I Wg Ws).
  vm_compute. reflexivity.
Qed.

Theorem fixed_store_gauge_precise_coeff_satisfies_spec :
  store_total_on (fun g s => exists cfg e, g_translate_exp cfg s e = Some g).
Proof.
  intros b g s [cfg [e Ht]] _ _.
  exact (g_translate_exp_store_total cfg s e g b Ht).
Qed.

(** The instance, and two cases where the store cannot fail: a constant
    gauge, and the store behind an assignment. *)
Theorem companion_store_gauge_precise_coeff_instance :
  g_store_gauge 1 store_ce_gauge store_ce_state = None /\
  (forall b v s, g_store_gauge b (gauge_ct v) s <> None) /\
  (forall cfg s b e g,
     g_translate_exp cfg s e = Some g ->
     g_store_gauge b g s = Some (g_assign cfg s (GDVar b) e)).
Proof.
  split; [vm_compute; reflexivity |].
  split; [exact g_store_gauge_ct_total | exact g_assign_var_store].
Qed.

(** ========================================================================= *)
(** Entry [empty_loop_stack] (lines 547-549 and 739-743)                      *)
(** ========================================================================= *)

(** [inc] and [leave_loop] are [assert false] on a state without loop
    (lines 549 and 741), and [leave_loop] asserts that the innermost loop is
    the one being left (line 743).  The model answers [None] there.
    [g_inc] is defined on every state with at least one loop, and
    [g_leave_loop l] on every state whose innermost loop is [l]; a state
    that has a concrete state inside a loop has at least one loop. *)
Definition inc_total_on (P : gstate -> Prop) : Prop :=
  forall s, P s -> wf_gstate s -> g_inc s <> None.

Definition leave_total_on (P : loop_id -> gstate -> Prop) : Prop :=
  forall l s, P l s -> wf_gstate s -> g_leave_loop l s <> None.

Theorem refute_empty_loop_stack_inc : ~ inc_total_on (fun _ => True).
Proof.
  intro H. apply (H g_empty I g_empty_wf). reflexivity.
Qed.

Theorem refute_empty_loop_stack_leave : ~ leave_total_on (fun _ _ => True).
Proof.
  intro H. apply (H 7 g_empty I g_empty_wf). reflexivity.
Qed.

Theorem fixed_empty_loop_stack_inc_satisfies_spec :
  inc_total_on (fun s => gs_loops s <> []).
Proof.
  intros [mv l] Hne _. cbn [gs_loops] in Hne. unfold g_inc, g_inc_hc. cbn [gs_loops gs_mv].
  destruct l as [| [id [n | nb coeffs]] q]; [contradiction Hne; reflexivity | |];
    discriminate.
Qed.

Theorem fixed_empty_loop_stack_leave_satisfies_spec :
  leave_total_on (fun l s => exists q, loop_ids s = l :: q).
Proof.
  intros l [mv ls] [q E] _. unfold loop_ids in E. cbn [gs_loops] in E.
  unfold g_leave_loop, g_leave_loop_hc. cbn [gs_loops gs_mv].
  destruct ls as [| [id ii] r]; [discriminate E |].
  cbn [map fst] in E. injection E as E1 _. subst id.
  rewrite Z.eqb_refl. destruct ii as [n | nb coeffs]; discriminate.
Qed.

(** A state that describes a concrete state inside a loop has a loop, and
    the answers on the empty state. *)
Theorem companion_empty_loop_stack_in_loop :
  (forall s env lam lams, gamma_gstate s (mk_gcs env (lam :: lams)) -> gs_loops s <> []) /\
  g_inc g_empty = None /\
  (forall l, g_leave_loop l g_empty = None).
Proof.
  split.
  - intros s env lam lams [HL _] E. cbn [gc_lams] in HL. unfold gamma_loops in HL.
    rewrite E in HL. inversion HL.
  - split; [reflexivity | intros l; reflexivity].
Qed.

(** ========================================================================= *)
(** Entry [mul_ct_zero_imprecise] (lines 115-120)                             *)
(** ========================================================================= *)

(** [Bounds.mul_ct k (bmin, bmax)] exchanges the two ends when [k <= 0] and
    multiplies each finite end by [k].  With [k = 0] an infinite end stays
    infinite: the product of zero and [5 .. +oo] is [-oo .. 0] instead of
    [0 .. 0].  This is a loss of precision, not of soundness; the model
    keeps the upstream function ([gb_mul_ct], proved sound).  It is visible
    in [Bounds.mul], hence in the evaluation of a gauge: a coefficient
    [0 .. 1] with a number of iterations [3 .. +oo] gives the whole line
    instead of [0 .. +oo].  [gb_mul_ct_exact] is defined here only to show
    that the specification below can be met by a sound function; it is not
    an operation of Gauges_core. *)
Definition mul_ct_zero_spec (mul : Z -> gbounds -> gbounds) : Prop :=
  forall b, wf_gb b -> mul 0 b = gb_zero.

Definition gb_mul_ct_exact (k : Z) (b : gbounds) : gbounds :=
  if Z.eqb k 0 then gb_zero else gb_mul_ct k b.

Theorem refute_mul_ct_zero_imprecise : ~ mul_ct_zero_spec gb_mul_ct.
Proof.
  intro H.
  assert (W : wf_gb (mk_gb (Some 5) None)) by exact I.
  specialize (H _ W). vm_compute in H. discriminate H.
Qed.

Theorem fixed_mul_ct_zero_imprecise_satisfies_spec :
  mul_ct_zero_spec gb_mul_ct_exact /\
  (forall k b x, gamma_gb b x -> gamma_gb (gb_mul_ct_exact k b) (k * x)).
Proof.
  split.
  - intros b _. reflexivity.
  - intros k b x G. unfold gb_mul_ct_exact.
    destruct (Z.eqb_spec k 0) as [E | E].
    + subst k. rewrite Z.mul_0_l. exact gb_zero_sound.
    + apply gb_mul_ct_sound. exact G.
Qed.

(** The upstream result is still sound, and the two computed instances. *)
Theorem companion_mul_ct_zero_imprecise_instance :
  (forall b x, gamma_gb b x -> gamma_gb (gb_mul_ct 0 b) 0) /\
  gb_mul_ct 0 (mk_gb (Some 5) None) = mk_gb None (Some 0) /\
  gb_mul (mk_gb (Some 0) (Some 1)) (mk_gb (Some 3) None) = mk_gb None None.
Proof.
  split.
  - intros b x G. pose proof (gb_mul_ct_sound 0 b x G) as K.
    rewrite Z.mul_0_l in K. exact K.
  - split; vm_compute; reflexivity.
Qed.
