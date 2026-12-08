From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From SpecializedPluginsVerified Require Import
  SpBase SpAorai SpAoraiProof SpInstantiate SpAcslImporter
  SpInoutCallgraph SpLoopAnalysis SpNontermMisc.
Import ListNotations.
Open Scope Z_scope.

(** * NegativeWitnesses: Faithful Upstream Refutation & Verified Fix Pairs (SP-01 .. SP-36).

    For every confirmed live Frama-C 35.0~~dev defect in Stage 46 (#342 .. #377),
    provides a proved negation [refute_buggy_<stem>] of the soundness/safety
    specification for the faithful [_upstream] model and a universally quantified
    [fixed_<stem>_satisfies_spec] theorem for the verified implementation. *)

(** ** SP-01 (#342): Aorai swap_rel flips relation without swapping operands.
    WITNESS stem=aorai_swap_rel class=bug lines=plugins/aorai/src/logic_simplification.ml:184-226 diff=SP-01
*)

Theorem refute_buggy_aorai_swap_rel :
  ~ (forall s a1 a2,
       aorai_contradict_rel_upstream a1 a2 = true ->
       eval_rel_atom s a1 && eval_rel_atom s a2 = false).
Proof.
  intro H.
  specialize (H (fun _ => 0)
                (RLt, ATConst 0, ATConst 1)
                (RLe, ATConst 0, ATConst 1)).
  vm_compute in H. discriminate (H eq_refl).
Qed.

Theorem fixed_aorai_swap_rel_satisfies_spec :
  forall s a1 a2,
    aorai_contradict_rel a1 a2 = true ->
    eval_rel_atom s a1 && eval_rel_atom s a2 = false.
Proof.
  exact aorai_contradict_rel_sound.
Qed.

(** ** SP-02 (#343): Aorai simplifyClauses mistakes negativeClause for negation.
    WITNESS stem=aorai_simplify_clauses class=bug lines=plugins/aorai/src/logic_simplification.ml:248-270 diff=SP-02
*)

Theorem refute_buggy_aorai_simplify_clauses :
  ~ (forall ev s d,
       eval_aorai_dnf ev s (aorai_simplify_clauses_upstream d) =
       eval_aorai_dnf ev s d).
Proof.
  intro H.
  set (d := [[LitRel REq (ATVar 0) (ATConst 0); LitRel REq (ATVar 1) (ATConst 0)];
             [LitRel RNe (ATVar 0) (ATConst 0); LitRel RNe (ATVar 1) (ATConst 0)]]).
  set (s := fun x : loc => if Z.eqb x 0 then 0 else 1).
  specialize (H (EvCall 0 []) s d).
  vm_compute in H. discriminate H.
Qed.

Theorem fixed_aorai_simplify_clauses_satisfies_spec :
  forall ev s d,
    eval_aorai_dnf ev s (aorai_simplify_clauses d) =
    eval_aorai_dnf ev s d.
Proof.
  exact aorai_simplify_clauses_sound.
Qed.

(** ** SP-03 (#344): Aorai positiveCallOrRet inverts TCall subsumption.
    WITNESS stem=aorai_positive_call_ret class=bug lines=plugins/aorai/src/logic_simplification.ml:86-142 diff=SP-03
*)

Theorem refute_buggy_aorai_positive_call_ret :
  ~ (forall ev s cl,
       match aorai_positive_call_ret_upstream cl with
       | None => eval_aorai_clause ev s cl = false
       | Some cl' => eval_aorai_clause ev s cl' = eval_aorai_clause ev s cl
       end).
Proof.
  intro H.
  specialize (H (EvCall 1 []) (fun _ => 0) [LitCall 1 None; LitCall 1 (Some 10)]).
  vm_compute in H. discriminate H.
Qed.

Theorem fixed_aorai_positive_call_ret_satisfies_spec :
  forall ev s cl,
    match aorai_positive_call_ret cl with
    | None => eval_aorai_clause ev s cl = false
    | Some cl' => eval_aorai_clause ev s cl' = eval_aorai_clause ev s cl
    end.
Proof.
  exact aorai_positive_call_ret_sound.
Qed.

(** ** SP-04 (#345): Aorai isCrossableAtInit inverts inequalities/LNot and folds volatile/extern.
    WITNESS stem=aorai_init_eval class=bug lines=plugins/aorai/src/aorai_utils.ml diff=SP-04
*)

Theorem refute_buggy_aorai_init_eval :
  ~ (forall env main_kf bs s c,
       valid_init_store env s ->
       b3_refines (eval_aorai_cond (EvCall main_kf bs) s c)
                  (aorai_eval_rel_init_upstream env main_kf c)).
Proof.
  intro H.
  specialize (H (mkInitEnv false []) 1 [] (fun _ => 0)
                (ACRel RLt (ATConst 0) (ATConst 1))).
  assert (Hv : valid_init_store (mkInitEnv false []) (fun _ => 0)).
  { intros _ x info Hlu _ _. simpl in Hlu. discriminate. }
  specialize (H Hv). vm_compute in H. discriminate H.
Qed.

Theorem fixed_aorai_init_eval_satisfies_spec :
  forall env main_kf bs s c,
    valid_init_store env s ->
    b3_refines (eval_aorai_cond (EvCall main_kf bs) s c)
               (aorai_eval_rel_init env main_kf c).
Proof.
  exact aorai_init_eval_sound.
Qed.

(** ** SP-05 (#346): Aorai included_range inverts <= on Unbounded ranges.
    WITNESS stem=aorai_included_range class=bug lines=plugins/aorai/src/data_for_aorai.ml diff=SP-05
*)

Theorem refute_buggy_aorai_included_range :
  ~ (forall r1 r2 v,
       aorai_included_range_upstream r1 r2 = true ->
       in_aorai_range r1 v ->
       in_aorai_range r2 v).
Proof.
  intro H.
  specialize (H (RUnbounded 0) (RUnbounded 5) 0 eq_refl (Z.le_refl 0)).
  simpl in H. lia.
Qed.

Theorem fixed_aorai_included_range_satisfies_spec :
  forall r1 r2 v,
    aorai_included_range r1 r2 = true ->
    in_aorai_range r1 v ->
    in_aorai_range r2 v.
Proof.
  exact aorai_included_range_sound.
Qed.

(** ** SP-06 (#347): Aorai nested-loop exit composes only the innermost loop.
    WITNESS stem=aorai_nested_loop_exit class=bug lines=plugins/aorai/src/aorai_dataflow.ml diff=SP-06
*)

Theorem refute_buggy_aorai_nested_loop_exit :
  ~ (forall exited_loops cur s_entry s_inner s_cur,
       loop_chain_reach exited_loops s_entry s_inner ->
       In (s_inner, s_cur) cur ->
       In (s_entry, s_cur) (aorai_exit_loops_upstream exited_loops cur)).
Proof.
  intro H.
  specialize (H [[(1, 2)]; [(0, 1)]] [(2, 3)] 0 2 3).
  assert (Hch : loop_chain_reach [[(1, 2)]; [(0, 1)]] 0 2).
  { simpl. exists 1. split; [exists 0; split; [reflexivity | left; reflexivity] | left; reflexivity]. }
  specialize (H Hch (or_introl eq_refl)).
  simpl in H. destruct H as [Heq | []]. discriminate Heq.
Qed.

Theorem fixed_aorai_nested_loop_exit_satisfies_spec :
  forall exited_loops cur s_entry s_inner s_cur,
    loop_chain_reach exited_loops s_entry s_inner ->
    In (s_inner, s_cur) cur ->
    In (s_entry, s_cur) (aorai_exit_loops exited_loops cur).
Proof.
  exact aorai_exit_loops_sound.
Qed.

(** ** SP-07 (#348): Aorai post-state guard omits \old and loop invariant hardcodes Pre.
    WITNESS stem=aorai_post_and_loop_label class=bug lines=plugins/aorai/src/aorai_visitors.ml diff=SP-07
*)

Theorem refute_buggy_aorai_post_and_loop_label :
  ~ ((forall ev s_pre acts guard,
        eval_aorai_cond ev s_pre guard = true ->
        eval_post_guard ev s_pre (exec_aorai_actions s_pre acts)
                        (aorai_post_guard_upstream guard acts) = true) \/
     (forall s_pre s_loop_entry s_here lhs rhs off,
        s_here lhs = s_loop_entry rhs + off ->
        eval_loop_inv_eq s_pre s_loop_entry s_here
                         (mk_loop_inv_eq_upstream SpAorai.LblLoopEntry lhs rhs off) = true)).
Proof.
  intros [Hpost | Hlbl].
  - specialize (Hpost (EvCall 0 []) (fun _ => 0)
                      [mkAoraiAction 0 (ATConst 1)]
                      (ACRel REq (ATVar 0) (ATConst 0))).
    vm_compute in Hpost. discriminate (Hpost eq_refl).
  - specialize (Hlbl (fun _ => 0) (fun _ => 1) (fun _ => 1) 0 0 0 eq_refl).
    vm_compute in Hlbl. discriminate Hlbl.
Qed.

Theorem fixed_aorai_post_and_loop_label_satisfies_spec :
  forall ev s_pre s_loop_entry s_here acts guard lhs rhs off,
    (eval_aorai_cond ev s_pre guard = true ->
     eval_post_guard ev s_pre (exec_aorai_actions s_pre acts)
                     (aorai_post_guard guard acts) = true) /\
    (s_here lhs = s_loop_entry rhs + off ->
     eval_loop_inv_eq s_pre s_loop_entry s_here
                      (mk_loop_inv_eq SpAorai.LblLoopEntry lhs rhs off) = true).
Proof.
  intros ev s_pre s_loop_entry s_here acts guard lhs rhs off.
  split; [apply aorai_post_guard_sound | apply aorai_loop_inv_label_sound].
Qed.

(** ** SP-08 (#349): Aorai add_default_trans drops actions and yaparser parses sub right-assoc.
    WITNESS stem=aorai_other_and_sub_assoc class=bug lines=plugins/aorai/src/utils_parser.ml,plugins/aorai/src/yaparser.mly diff=SP-08
*)

Theorem refute_buggy_aorai_other_and_sub_assoc :
  ~ ((forall src dst gs acts,
        tr_actions (aorai_default_trans_upstream src dst gs acts) = acts) \/
     (forall s head ts,
        eval_aorai_term s (aorai_parse_sub_right_upstream head ts) =
        eval_aorai_term s head - fold_right (fun t r => eval_aorai_term s t + r) 0 ts)).
Proof.
  intros [Hact | Hsub].
  - specialize (Hact 0 1 [] [mkAoraiAction 0 (ATConst 1)]).
    simpl in Hact. discriminate Hact.
  - specialize (Hsub (fun _ => 0) (ATConst 10) [ATConst 3; ATConst 2]).
    vm_compute in Hsub. discriminate Hsub.
Qed.

Theorem fixed_aorai_other_and_sub_assoc_satisfies_spec :
  forall src dst gs acts ev s head ts,
    tr_actions (aorai_default_trans src dst gs acts) = acts /\
    (eval_aorai_cond ev s (tr_guard (aorai_default_trans src dst gs acts)) = true <->
     forall g, In g gs -> eval_aorai_cond ev s g = false) /\
    eval_aorai_term s (aorai_parse_sub_left head ts) =
    eval_aorai_term s head - fold_right (fun t r => eval_aorai_term s t + r) 0 ts.
Proof.
  intros src dst gs acts ev s head ts.
  destruct (aorai_default_trans_sound src dst gs acts ev s) as [H1 H2].
  split; [exact H1 | split; [exact H2 | apply aorai_parse_sub_left_eval]].
Qed.

(** ** SP-09 (#350): Aorai -aorai-spec-off rejects unconditionally and omits history assigns.
    WITNESS stem=aorai_spec_off_and_assigns class=bug lines=plugins/aorai/src/aorai_visitors.ml,plugins/aorai/src/utils_parser.ml diff=SP-09
*)

Theorem refute_buggy_aorai_spec_off_and_assigns :
  ~ ((forall A reach st ev s,
        z_mem st (aa_states A) = true ->
        sr_state (aorai_sync_step_upstream A true reach st ev s) =
        fst (aorai_auto_step A st ev s)) \/
     (forall A spec_off reach st ev s x,
        z_mem x (sr_assigns (aorai_sync_step_upstream A spec_off reach st ev s)) = false ->
        sr_store (aorai_sync_step_upstream A spec_off reach st ev s) x = s x)).
Proof.
  set (A := mkAoraiAutomaton [0; 1; 9] 9 100 [101] [] [mkAoraiTrans 0 1 ACTrue []]).
  intros [Hoff | Hasgn].
  - specialize (Hoff A [] 0 (EvCall 0 []) (fun _ => 0) eq_refl).
    vm_compute in Hoff. discriminate Hoff.
  - specialize (Hasgn A false [0] 0 (EvCall 0 []) (fun _ => 7) 101 eq_refl).
    vm_compute in Hasgn. discriminate Hasgn.
Qed.

Theorem fixed_aorai_spec_off_and_assigns_satisfies_spec :
  forall A spec_off reach st ev s,
    z_mem st (effective_reach A spec_off reach) = true ->
    let res := aorai_sync_step A spec_off reach st ev s in
    let '(st_ref, _) := aorai_auto_step A st ev s in
    sr_state res = st_ref /\
    (forall x, z_mem x (sr_assigns res) = false -> sr_store res x = s x).
Proof.
  intros A spec_off reach st ev s Hreach.
  pose proof (aorai_instrumentation_sound A spec_off reach st ev s Hreach) as Hs.
  destruct (aorai_auto_step A st ev s) as [st_ref s_ref].
  destruct Hs as [H1 [_ [_ [H4 _]]]].
  split; assumption.
Qed.

(** ** SP-10 (#351): Instantiate memmove postcondition omits \old on src.
    WITNESS stem=inst_memmove_old class=bug lines=plugins/instantiate/src/string/mem_utils.ml:61-93,plugins/instantiate/src/string/memmove.ml:16 diff=SP-10
*)

Theorem refute_buggy_inst_memmove_old :
  ~ (forall m_pre dst src elem_sz len,
       0 < elem_sz ->
       0 <= len ->
       len mod elem_sz = 0 ->
       inst_memmove_post_upstream (bmem_copy m_pre dst src len)
                                  dst src elem_sz (len / elem_sz) = true).
Proof.
  intro H.
  specialize (H sp10_mem_pre 1 0 1 2 ltac:(lia) ltac:(lia) eq_refl).
  vm_compute in H. discriminate H.
Qed.

Theorem fixed_inst_memmove_old_satisfies_spec :
  forall m_pre dst src elem_sz len,
    0 < elem_sz ->
    0 <= len ->
    len mod elem_sz = 0 ->
    inst_memmove_post m_pre (bmem_copy m_pre dst src len)
                      dst src elem_sz (len / elem_sz) = true.
Proof.
  intros m_pre dst src elem_sz len Hsz Hlen Hmod.
  exact (proj1 (instantiate_memmove_sound m_pre dst src elem_sz len Hsz Hlen Hmod)).
Qed.

(** ** SP-11 (#352): Instantiate memset omits aligned_end on char[N] and emits out-of-range 0xFF.
    WITNESS stem=inst_memset_align_and_bits class=bug lines=plugins/instantiate/src/string/memset.ml:23-126 diff=SP-11
*)

Theorem refute_buggy_inst_memset_align_and_bits :
  ~ ((forall t len,
        inst_memset_aligned_upstream t len = true ->
        inst_memset_assigns_bytes t len = len) \/
     (forall t byte_val v,
        inst_memset_byte_val_upstream t byte_val = Some v ->
        ct_val_in_domain t v = true)).
Proof.
  destruct sp11_memset_upstream_unsound_witnesses
    as [_ [Hal [Hcov [_ [_ [Hbv [Hdom _]]]]]]].
  intros [H1 | H2].
  - specialize (H1 (CTArray 1 (Some 4)) 6 Hal). rewrite Hcov in H1. discriminate H1.
  - specialize (H2 CTBool 255 255 Hbv). rewrite Hdom in H2. discriminate H2.
Qed.

Theorem fixed_inst_memset_align_and_bits_satisfies_spec :
  forall m dst val t len byte_val v,
    (inst_memset_aligned t len = true ->
     inst_memset_assigns_bytes t len = len /\
     (forall i, 0 <= i < len -> bmem_set m dst val len (dst + i) = val mod 256)) /\
    (inst_memset_byte_val t byte_val = Some v ->
     ct_val_in_domain t v = true).
Proof.
  intros m dst val t len byte_val v.
  destruct instantiate_memset_sound as [H1 H2].
  split.
  - intro Hal. destruct (H1 m dst val t len Hal) as [Hcov [Hin _]].
    rewrite Hcov in Hin. split; assumption.
  - apply H2.
Qed.

(** ** SP-12 (#353): Instantiate memcmp postcondition unsound on padding structs and floats.
    WITNESS stem=inst_memcmp_pad_float class=bug lines=plugins/instantiate/src/string/memcmp.ml:27-49 diff=SP-12
*)

Theorem refute_buggy_inst_memcmp_pad_float :
  ~ (forall t m1 m2 a1 a2 count,
       inst_memcmp_iff_upstream t = true ->
       0 <= count ->
       (bmem_cmp m1 m2 a1 a2 (Z.to_nat (count * ct_sizeof t)) = 0 <->
        forall j, 0 <= j < count ->
          ct_val_eq t m1 m2 (a1 + j * ct_sizeof t) (a2 + j * ct_sizeof t))).
Proof.
  intro H.
  destruct sp12_memcmp_upstream_unsound_witnesses as [_ [Hup [Hveq [Hcmp _]]]].
  specialize (H (CTStruct 8 true false) sp12_pad_m1 sp12_pad_m2 0 0 1 Hup ltac:(lia)).
  destruct H as [_ Hrl].
  assert (Hall : forall j, 0 <= j < 1 ->
    ct_val_eq (CTStruct 8 true false) sp12_pad_m1 sp12_pad_m2 (0 + j * 8) (0 + j * 8)).
  { intros j Hj. assert (j = 0) by lia. subst. exact Hveq. }
  specialize (Hrl Hall). vm_compute in Hrl. discriminate Hrl.
Qed.

Theorem fixed_inst_memcmp_pad_float_satisfies_spec :
  forall t m1 m2 a1 a2 count,
    inst_memcmp_iff_admissible t = true ->
    0 <= count ->
    (bmem_cmp m1 m2 a1 a2 (Z.to_nat (count * ct_sizeof t)) = 0 <->
     forall j, 0 <= j < count ->
       ct_val_eq t m1 m2 (a1 + j * ct_sizeof t) (a2 + j * ct_sizeof t)).
Proof.
  exact instantiate_memcmp_sound.
Qed.

(** ** SP-13 (#354): Instantiate calloc count and never_allocable conjunction bug.
    WITNESS stem=inst_calloc_and_allocable class=bug lines=plugins/instantiate/src/stdlib/calloc.ml,plugins/instantiate/src/stdlib/basic_alloc.ml:64 diff=SP-13
*)

Theorem refute_buggy_inst_calloc_and_allocable :
  ~ ((forall t num size cnt,
        inst_calloc_count_upstream t num size = Some cnt ->
        cnt * ct_sizeof t = num * size) \/
     (forall max_sz i,
        0 <= max_sz ->
        (i < 0 \/ max_sz < i) ->
        inst_never_allocable_upstream max_sz i = true)).
Proof.
  destruct sp13_calloc_and_allocable_upstream_unsound_witnesses
    as [_ [Hcal [_ [_ [Hnev _]]]]].
  intros [H1 | H2].
  - specialize (H1 CTInt 4 0 4 Hcal). simpl in H1. lia.
  - assert (Hout : -1 < 0 \/ 10 < -1) by lia.
    specialize (H2 10 (-1) ltac:(lia) Hout).
    rewrite (Hnev 10 (-1) ltac:(lia)) in H2. discriminate H2.
Qed.

Theorem fixed_inst_calloc_and_allocable_satisfies_spec :
  forall t num size cnt max_sz (is_allocable : Z -> Prop),
    (inst_calloc_count t num size = Some cnt ->
     cnt * ct_sizeof t = num * size /\ ct_is_union t = false) /\
    (0 <= max_sz ->
     (forall i, inst_never_allocable max_sz i = true -> ~ is_allocable i) ->
     forall i, is_allocable i -> 0 <= i <= max_sz).
Proof.
  intros t num size cnt max_sz is_allocable. split.
  - intro Hc. destruct (instantiate_calloc_sound t num size cnt (fun _ => 0) 0 Hc)
      as [_ [Hu [_ [Heq _]]]]. split; assumption.
  - apply instantiate_alloc_never_allocable_sound.
Qed.

(** ** SP-14 (#355): Instantiate hijacks user-defined stdlib functions and crashes on edge types.
    WITNESS stem=inst_user_hijack_and_types class=bug lines=plugins/instantiate/src/transform.ml,plugins/instantiate/src/basic_blocks.ml,plugins/instantiate/src/string/mem_utils.ml diff=SP-14
*)

Theorem refute_buggy_inst_user_hijack_and_types :
  ~ ((forall c, inst_can_specialize_upstream c = true -> sc_has_body c = false) \/
     (forall c, inst_can_specialize_upstream c = true ->
        exists t, sc_key_arg c = ArgValueOf t /\ 0 < ct_sizeof t /\ ct_has_fam t = false)).
Proof.
  destruct sp14_upstream_hijack_and_crash_witnesses
    as [_ [Huser [_ [Hempty _]]]].
  intros [H1 | H2].
  - specialize (H1 (mkSpCallee OpMemcpy true (ArgValueOf CTInt)) Huser).
    simpl in H1. discriminate H1.
  - destruct (H2 (mkSpCallee OpMemcpy false (ArgValueOf (CTStruct 0 false false))) Hempty)
      as [t [Harg [Hsz _]]].
    simpl in Harg. inversion Harg; subst. simpl in Hsz. lia.
Qed.

Theorem fixed_inst_user_hijack_and_types_satisfies_spec :
  forall c,
    inst_can_specialize c = true ->
    sc_has_body c = false /\
    exists t,
      sc_key_arg c = ArgValueOf t /\
      0 < ct_sizeof t /\
      ct_has_fam t = false /\
      t <> CTFun /\
      t <> CTVoid.
Proof.
  intros c Hc. split; [apply instantiate_no_user_hijack_sound; exact Hc |].
  destruct (instantiate_type_guard_total c Hc) as [t [H1 [_ [H3 [H4 [H5 [H6 _]]]]]]].
  exists t. repeat split; assumption.
Qed.

(** ** SP-15 (#356): ACSL-Importer unroll-loop-conditions breaks continue in for loops.
    WITNESS stem=acsl_unroll_for_continue class=bug lines=plugins/acsl-importer/src/transform.ml diff=SP-15
*)

Theorem refute_buggy_acsl_unroll_for_continue :
  ~ (forall fuel st s,
       stmt_inc_wf st = true ->
       eval_stmt fuel (acsl_unroll_for_upstream st) s = eval_stmt fuel st s).
Proof.
  intro H.
  destruct sp15_unroll_for_upstream_diverges_witness as [[s_end [Horig _]] Hdiv].
  specialize (H 15%nat sp15_for_loop (fun _ => 0) eq_refl).
  rewrite Hdiv, Horig in H. discriminate H.
Qed.

Theorem fixed_acsl_unroll_for_continue_satisfies_spec :
  forall fuel st s,
    stmt_inc_wf st = true ->
    eval_stmt fuel (acsl_unroll_for st) s = eval_stmt fuel st s.
Proof.
  exact acsl_importer_unroll_for_sound.
Qed.

(** ** SP-16 (#357): ACSL-Importer ignores \at(x, Pre/Init) and TU scoping.
    WITNESS stem=acsl_label_and_tu_scope class=bug lines=plugins/acsl-importer/src/paste.ml diff=SP-16
*)

Theorem refute_buggy_acsl_label_and_tu_scope :
  ~ (forall in_funspec gs fn lbl name vid,
       acsl_resolve_var_upstream in_funspec gs fn lbl name = Some vid ->
       valid_var_binding in_funspec gs fn lbl name vid).
Proof.
  intro H.
  destruct sp16_scope_upstream_unsound_witnesses as [_ [Hbug _]].
  specialize (H false [mkAcslGlobal 1 100 LinkExtern 10]
                (mkAcslFunEnv 1 [] [mkAcslLocal 100 20] [])
                SpAcslImporter.LblPre 100 20 Hbug).
  simpl in H. destruct H as [Hloc | Hglob].
  - destruct Hloc as [l [Hin _]]. exact Hin.
  - destruct Hglob as [_ [g [[Heq | []] [_ [Hvid _]]]]]. subst. simpl in Hvid. lia.
Qed.

Theorem fixed_acsl_label_and_tu_scope_satisfies_spec :
  forall in_funspec gs fn lbl name vid,
    acsl_resolve_var in_funspec gs fn lbl name = Some vid ->
    valid_var_binding in_funspec gs fn lbl name vid.
Proof.
  exact (proj1 acsl_importer_scope_sound).
Qed.

(** ** SP-17 (#358): ACSL-Importer crashes on funspec merge, hangs on cyclic include, drops call 0.
    WITNESS stem=acsl_funspec_and_include class=bug lines=plugins/acsl-importer/src/paste.ml,plugins/acsl-importer/src/import.ml,plugins/acsl-importer/src/transform.ml diff=SP-17
*)

Theorem refute_buggy_acsl_funspec_and_include :
  ~ ((forall e i, acsl_merge_funspec_upstream e i <> UpCrash) \/
     (forall g f, exists fuel rs, acsl_resolve_includes_upstream fuel g f = UpOk rs) \/
     (forall tbl mk targets, acsl_resolve_markup_upstream tbl mk = AcslOk targets -> targets <> [])).
Proof.
  destruct sp17_funspec_include_markup_upstream_witnesses
    as [_ [Hcrash [_ [_ [_ [Hcyc [_ [Hcall0 _]]]]]]]].
  intros [H1 | [H2 | H3]].
  - exact (H1 _ _ Hcrash).
  - destruct (H2 [(1, [1])] 1) as [fuel [rs Hres]].
    rewrite (Hcyc fuel) in Hres. discriminate Hres.
  - exact (H3 _ _ [] Hcall0 eq_refl).
Qed.

Theorem fixed_acsl_funspec_and_include_satisfies_spec :
  forall existing imported g f tbl mk,
    ((exists merged, acsl_merge_funspec existing imported = AcslOk merged) \/
     (exists err, acsl_merge_funspec existing imported = AcslErr err)) /\
    ((exists rs, acsl_resolve_includes g f = AcslOk rs /\ In f rs) \/
     (exists c, acsl_resolve_includes g f = AcslErr (ErrIncludeCycle c) /\ inc_path g c c)) /\
    (forall targets, acsl_resolve_markup tbl mk = AcslOk targets -> targets <> []).
Proof.
  intros existing imported g f tbl mk. repeat split.
  - destruct (acsl_importer_merge_total existing imported) as [[m [Hm _]] | [e He]];
      [left; exists m; exact Hm | right; exists e; exact He].
  - exact (acsl_importer_include_terminates g f).
  - intros targets Ht. exact (proj1 (acsl_importer_no_silent_drop tbl mk targets Ht)).
Qed.

(** ** SP-18 (#359): Inout non-terminating subcall subtracts over_outputs instead of under_outputs.
    WITNESS stem=inout_nonterm_subcall class=bug lines=plugins/inout/src/operational_inputs.ml:244-247,319-320 diff=SP-18
*)

Theorem refute_buggy_inout_nonterm_subcall :
  ~ (forall vol_z pad_z tr1 tr2 st sub_in,
       trace_vol_wf vol_z tr2 ->
       trace_terminates tr1 = true ->
       op_state_sound vol_z pad_z tr1 st ->
       z_subset (concrete_op_inputs vol_z pad_z tr2) sub_in = true ->
       z_subset (concrete_op_inputs vol_z pad_z (tr1 ++ tr2))
                (op_state_all_over_in (inout_nonterm_subcall_upstream st sub_in)) = true).
Proof.
  intro H.
  set (st := mkOpState [] [] [1] []).
  assert (Hwf : trace_vol_wf [] [EvRead 1; EvDiverge]).
  { intros b Hin. simpl in Hin. destruct Hin as [Heq | [Heq | []]]; discriminate Heq. }
  assert (Hsnd : op_state_sound [] [] [] st).
  { constructor; simpl; try reflexivity; intros _; reflexivity. }
  specialize (H [] [] [] [EvRead 1; EvDiverge] st [1] Hwf eq_refl Hsnd eq_refl).
  vm_compute in H. discriminate H.
Qed.

Theorem fixed_inout_nonterm_subcall_satisfies_spec :
  forall vol_z pad_z tr1 tr2 st sub_in,
    trace_vol_wf vol_z tr2 ->
    trace_terminates tr1 = true ->
    op_state_sound vol_z pad_z tr1 st ->
    z_subset (concrete_op_inputs vol_z pad_z tr2) sub_in = true ->
    z_subset (concrete_op_inputs vol_z pad_z (tr1 ++ tr2))
             (op_state_all_over_in (inout_nonterm_subcall st sub_in)) = true.
Proof.
  exact inout_nonterm_subcall_sound.
Qed.

(** ** SP-19 (#360): Inout CompoundInit discards folded reads and marks padding as sure output.
    WITNESS stem=inout_compound_init class=bug lines=plugins/inout/src/operational_inputs.ml:378-388,plugins/inout/src/cumulative_analysis.ml:18-22 diff=SP-19
*)

Theorem refute_buggy_inout_compound_init :
  ~ (forall vol_z pad_z fold_implicit full_zone inits acc,
       z_intersects acc.(os_under_out) vol_z = false ->
       z_intersects acc.(os_under_out) pad_z = false ->
       let res := inout_compound_init_upstream vol_z pad_z fold_implicit full_zone inits acc in
       z_subset (fold_init_fields vol_z pad_z inits acc).(os_over_in) res.(os_over_in) = true /\
       z_intersects res.(os_under_out) pad_z = false).
Proof.
  intro H.
  specialize (H [] [11] false [10; 11] [mkInitField [10] [99] true] op_state_init eq_refl eq_refl).
  vm_compute in H. destruct H as [H1 _]. discriminate H1.
Qed.

Theorem fixed_inout_compound_init_satisfies_spec :
  forall vol_z pad_z fold_implicit full_zone inits acc,
    z_intersects acc.(os_under_out) vol_z = false ->
    z_intersects acc.(os_under_out) pad_z = false ->
    let res := inout_compound_init vol_z pad_z fold_implicit full_zone inits acc in
    z_subset (fold_init_fields vol_z pad_z inits acc).(os_over_in) res.(os_over_in) = true /\
    z_intersects res.(os_under_out) vol_z = false /\
    z_intersects res.(os_under_out) pad_z = false.
Proof.
  exact inout_compound_init_sound.
Qed.

(** ** SP-20 (#361): Inout adds volatile writes to under_outputs, erasing subsequent reads.
    WITNESS stem=inout_volatile_sure_out class=bug lines=plugins/inout/src/operational_inputs.ml diff=SP-20
*)

Theorem refute_buggy_inout_volatile_sure_out :
  ~ (forall vol_z is_exact lv_zone lv_deps st v,
       z_intersects st.(os_under_out) vol_z = false ->
       z_mem v vol_z = true ->
       z_mem v (inout_add_read [v] (inout_add_out_upstream is_exact lv_zone lv_deps st)).(os_over_in) = true).
Proof.
  intro H.
  specialize (H [7] true [7] [] op_state_init 7 eq_refl eq_refl).
  vm_compute in H. discriminate H.
Qed.

Theorem fixed_inout_volatile_sure_out_satisfies_spec :
  forall vol_z pad_z is_exact lv_zone lv_deps st,
    z_intersects st.(os_under_out) vol_z = false ->
    let st1 := inout_add_out vol_z pad_z is_exact lv_zone lv_deps st in
    z_intersects st1.(os_under_out) vol_z = false /\
    (forall v, z_mem v vol_z = true ->
      z_mem v (inout_add_read [v] st1).(os_over_in) = true).
Proof.
  exact inout_volatile_sound.
Qed.

(** ** SP-21 (#362): Inout derefs ignores offsets/callees and inline Asm is mishandled.
    WITNESS stem=inout_derefs_and_asm class=bug lines=plugins/inout/src/derefs.ml,plugins/inout/src/outputs.ml,plugins/inout/src/operational_inputs.ml,plugins/inout/src/inputs.ml diff=SP-21
*)

Theorem refute_buggy_inout_derefs_and_asm :
  ~ ((forall env s b,
        z_mem b (concrete_derefs env s) = true <->
        z_mem b (inout_derefs_upstream s) = true) \/
     (forall a x,
        z_mem x a.(asm_outs) = true ->
        z_mem x a.(asm_ins) = false ->
        z_mem x (inout_asm_raw_inputs_upstream a) = false)).
Proof.
  intros [Hder | Hasm].
  - specialize (Hder [] (DSReadMem 0 4 4%nat) 4).
    vm_compute in Hder. destruct Hder as [Hlr _]. discriminate (Hlr eq_refl).
  - specialize (Hasm (mkAsmInstr [1] [] true) 1 eq_refl eq_refl).
    vm_compute in Hasm. discriminate Hasm.
Qed.

Theorem fixed_inout_derefs_and_asm_satisfies_spec :
  forall env s b vol_z pad_z tr1 a st,
    (z_mem b (concrete_derefs env s) = true <->
     z_mem b (inout_derefs env s) = true) /\
    (trace_terminates tr1 = true ->
     op_state_sound vol_z pad_z tr1 st ->
     op_state_sound vol_z pad_z (tr1 ++ asm_trace vol_z a) (inout_asm vol_z pad_z a st) /\
     (forall x, z_mem x a.(asm_outs) = true -> z_mem x a.(asm_ins) = false ->
       z_mem x (inout_asm_raw_inputs a) = false)).
Proof.
  intros env s b vol_z pad_z tr1 a st.
  split; [apply inout_derefs_sound | apply inout_asm_sound].
Qed.

(** ** SP-22 (#363): Callgraph Subgraph omits leaf roots and crashes on absent roots.
    WITNESS stem=cg_subgraph_and_roots class=bug lines=plugins/callgraph/src/subgraph.ml,plugins/callgraph/src/services.ml diff=SP-22
*)

Theorem refute_buggy_cg_subgraph_and_roots :
  ~ ((forall g roots sg r,
        dgraph_wf g ->
        cg_subgraph_upstream g roots = Some sg ->
        z_mem r roots = true ->
        z_mem r (dg_nodes g) = true ->
        z_mem r (dg_nodes sg) = true) \/
     (forall g roots,
        dgraph_wf g ->
        exists sr, cg_service_roots_upstream g roots = Some sr)).
Proof.
  intros [Hsub | Hsrv].
  - set (g_leaf := mkDGraph [1; 2] [(1, 2)]).
    assert (Hwf : dgraph_wf g_leaf).
    { intros u v Hin. simpl in Hin. destruct Hin as [Heq | []].
      inversion Heq; subst. split; reflexivity. }
    specialize (Hsub g_leaf [2] (mkDGraph [] []) 2 Hwf eq_refl eq_refl eq_refl).
    vm_compute in Hsub. discriminate Hsub.
  - set (g := mkDGraph [1] []).
    assert (Hwf : dgraph_wf g).
    { intros u v Hin. contradiction. }
    destruct (Hsrv g [2] Hwf) as [sr Hsr].
    vm_compute in Hsr. discriminate Hsr.
Qed.

Theorem fixed_cg_subgraph_and_roots_satisfies_spec :
  forall g roots,
    dgraph_wf g ->
    let sg := cg_subgraph g roots in
    let sr := cg_service_roots g roots in
    dgraph_wf sg /\
    (forall r, z_mem r roots = true -> z_mem r (dg_nodes g) = true ->
       z_mem r (dg_nodes sg) = true) /\
    z_subset sr (dg_nodes g) = true /\
    (forall r, z_mem r roots = true -> z_mem r (dg_nodes g) = true ->
       z_mem r sr = true).
Proof.
  intros g roots Hwf. cbv zeta.
  destruct (cg_subgraph_sound g roots Hwf) as [Hsg1 [Hsg2 _]].
  destruct (cg_service_roots_total g roots Hwf) as [Hsr1 [Hsr2 _]].
  repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

(** ** SP-23 (#364): Callgraph non-fixpoint pruning and Uses.nb_calls divides by 2.
    WITNESS stem=cg_pruning_and_nb_calls class=bug lines=plugins/callgraph/src/cg.ml,plugins/callgraph/src/uses.ml,plugins/callgraph/src/register.ml diff=SP-23
*)

Theorem refute_buggy_cg_pruning_and_nb_calls :
  ~ ((forall g entry v,
        dgraph_wf g ->
        z_mem v (dg_nodes (cg_prune_uncalled_upstream g entry)) = true ->
        SpInoutCallgraph.dg_path g entry v) \/
     (forall g, NoDup (dg_edges g) -> cg_nb_calls_upstream g = length (dg_edges g))).
Proof.
  intros [Hpr | Hnb].
  - set (g_dead := mkDGraph [0; 1; 2; 3; 4] [(1, 2); (3, 4); (4, 3)]).
    assert (Hwf : dgraph_wf g_dead).
    { intros u v Hin. simpl in Hin.
      destruct Hin as [Heq | [Heq | [Heq | []]]]; inversion Heq; subst; split; reflexivity. }
    specialize (Hpr g_dead 0 2 Hwf eq_refl).
    inversion Hpr as [| u w v Hstep _]; subst.
    simpl in Hstep. destruct Hstep as [Heq | [Heq | [Heq | []]]]; discriminate Heq.
  - set (g1 := mkDGraph [1; 2] [(1, 2)]).
    assert (Hnd : NoDup (dg_edges g1)).
    { constructor; [intro Hin; exact Hin | constructor]. }
    specialize (Hnb g1 Hnd). vm_compute in Hnb. discriminate Hnb.
Qed.

Theorem fixed_cg_pruning_and_nb_calls_satisfies_spec :
  forall g entry,
    (dgraph_wf g ->
     let pg := cg_prune_uncalled g entry in
     dgraph_wf pg /\
     (forall v, z_mem v (dg_nodes pg) = true <-> SpInoutCallgraph.dg_path g entry v)) /\
    (NoDup (dg_edges g) -> cg_nb_calls g = length (dg_edges g)).
Proof.
  intros g entry. split.
  - intro Hwf. destruct (cg_prune_uncalled_sound g entry Hwf) as [H1 [H2 _]].
    split; assumption.
  - destruct (cg_nb_calls_exact g) as [_ [_ [_ H4]]]. exact H4.
Qed.

(** ** SP-24 (#365): Loop_analysis Binary.not_cond drops equality boundary.
    WITNESS stem=loop_not_cond class=bug lines=plugins/loop_analysis/src/loop_analysis.ml diff=SP-24
*)

Theorem refute_buggy_loop_not_cond :
  ~ (forall r v1 v2,
       eval_rel (loop_not_cond_upstream r) v1 v2 = negb (eval_rel r v1 v2)).
Proof.
  intro H.
  specialize (H RLt 10 10). vm_compute in H. discriminate H.
Qed.

Theorem fixed_loop_not_cond_satisfies_spec :
  forall r v1 v2,
    eval_rel (loop_not_cond r) v1 v2 = negb (eval_rel r v1 v2).
Proof.
  exact loop_not_cond_exact.
Qed.

(** ** SP-25 (#366): Loop_analysis ignores Call/Asm/volatile updates and integer wraparound.
    WITNESS stem=loop_store_and_wraparound class=bug lines=plugins/loop_analysis/src/loop_analysis.ml diff=SP-25
*)

Theorem refute_buggy_loop_store_and_wraparound :
  ~ ((forall vi ins base off off' s s' v0,
        loop_store_transfer_upstream vi ins (ACAffine base off) = ACAffine base off' ->
        s vi.(vi_id) = v0 + off ->
        instr_step vi ins s s' ->
        s' vi.(vi_id) = v0 + off') \/
     (forall w signed cast_ty init inc n j,
        loop_no_wrap_check_upstream w signed cast_ty init inc n = true ->
        0 <= j <= n ->
        wrap_int w signed (init + j * inc) = init + j * inc)).
Proof.
  intros [Hst | Hwr].
  - set (vi := mkVarInfo 1 false false false).
    set (s := fun _ : loc => 0).
    set (s' := store_upd s 1 42).
    assert (Hstep : instr_step vi (LICall (Some 1) false) s s').
    { apply ISCall. intros x Hne _. unfold s', store_upd.
      destruct (Z.eqb x 1) eqn:E; [apply Z.eqb_eq in E; contradiction | reflexivity]. }
    specialize (Hst vi (LICall (Some 1) false) 1 0 0 s s' 0 eq_refl eq_refl Hstep).
    vm_compute in Hst. discriminate Hst.
  - specialize (Hwr W8 false None 0 1 300 256 eq_refl ltac:(lia)).
    vm_compute in Hwr. discriminate Hwr.
Qed.

Theorem fixed_loop_store_and_wraparound_satisfies_spec :
  forall vi ins base off off' s s' v0 w signed cast_ty init inc n j,
    (loop_store_transfer vi ins (ACAffine base off) = ACAffine base off' ->
     s vi.(vi_id) = v0 + off ->
     instr_step vi ins s s' ->
     s' vi.(vi_id) = v0 + off') /\
    (loop_no_wrap_check w signed cast_ty init inc n = true ->
     0 <= j <= n ->
     wrap_int w signed (init + j * inc) = init + j * inc).
Proof.
  intros vi ins base off off' s s' v0 w signed cast_ty init inc n j.
  destruct loop_store_and_wrap_sound as [H1 H2].
  split; [apply H1 | intros Hnw Hj; exact (proj1 (H2 w signed cast_ty init inc n j Hnw Hj))].
Qed.

(** ** SP-26 (#367): Loop_analysis wrong descending offset, Ne bypass, and do-while off-by-1.
    WITNESS stem=loop_bound_offset_and_dowhile class=bug lines=plugins/loop_analysis/src/loop_analysis.ml diff=SP-26
*)

Theorem refute_buggy_loop_bound_offset_and_dowhile :
  ~ (forall L from_eva_ne N k,
       loop_bound_compute_upstream L from_eva_ne = Some N ->
       loop_execs_at_least L k ->
       Z.of_nat k <= N).
Proof.
  intro H.
  set (L_dw := mkLoopSpec W32 true None 0 1 1 1 RLt true true).
  assert (Hex : loop_execs_at_least L_dw 1%nat).
  { unfold loop_execs_at_least. simpl. intros j Hj. lia. }
  specialize (H L_dw false 0 1%nat eq_refl Hex).
  simpl in H. lia.
Qed.

Theorem fixed_loop_bound_offset_and_dowhile_satisfies_spec :
  forall L N k,
    loop_bound_compute L = Some N ->
    loop_execs_at_least L k ->
    Z.of_nat k <= N.
Proof.
  exact verified_loop_bound_sound.
Qed.

(** ** SP-27 (#368): Loop_analysis region_analysis typo causes hang on unreachable loop.
    WITNESS stem=loop_region_unreach_hang class=bug lines=plugins/loop_analysis/src/region_analysis.ml:163 diff=SP-27
*)

Theorem refute_buggy_loop_region_unreach_hang :
  ~ (forall g tset is_back_edge rank max_rank n,
       region_dag_ranked g tset is_back_edge rank max_rank ->
       z_mem n tset = true ->
       exists fuel vis,
         region_compile_fuel (region_step_upstream g tset is_back_edge) fuel n = Some vis).
Proof.
  intro H.
  set (tset := [0; 1]).
  set (no_be := fun (_ _ : Z) => false).
  set (rk := fun u : Z => if Z.eqb u 0 then 0%nat else 1%nat).
  assert (Hdag : region_dag_ranked region_unreach_graph tset no_be rk 2%nat).
  { split.
    - intros u Hu. unfold tset in Hu. simpl in Hu.
      destruct (Z.eqb u 0) eqn:E0; unfold rk; rewrite E0; [lia |].
      destruct (Z.eqb u 1) eqn:E1; [lia | discriminate].
    - intros p u Hu Hp Hin _. simpl in Hin.
      destruct Hin as [Heq | [Heq | [Heq | [Heq | []]]]];
        inversion Heq; subst; unfold rk, tset in *; simpl in *; try discriminate; lia. }
  destruct (H region_unreach_graph tset no_be rk 2%nat 1 Hdag eq_refl) as [fuel [vis Hres]].
  destruct region_compile_preds_upstream_diverges as [Hdiv _].
  unfold tset, no_be in Hres.
  rewrite (Hdiv fuel) in Hres. discriminate Hres.
Qed.

Theorem fixed_loop_region_unreach_hang_satisfies_spec :
  forall g tset is_back_edge rank max_rank n fuel,
    region_dag_ranked g tset is_back_edge rank max_rank ->
    z_mem n tset = true ->
    (max_rank <= fuel)%nat ->
    exists vis,
      region_compile_fuel (region_compile_preds g tset is_back_edge) fuel n = Some vis /\
      z_mem n vis = true /\
      z_subset vis tset = true.
Proof.
  exact verified_region_terminates.
Qed.

(** ** SP-28 (#369): Nonterm misses goto cycles and -nonterm-dead-code silences return warnings.
    WITNESS stem=nonterm_goto_and_dead_code class=bug lines=plugins/nonterm/src/nonterm_run.ml:154-289 diff=SP-28
*)

Theorem refute_buggy_nonterm_goto_and_dead_code :
  ~ ((forall cfg dc n,
        In n (nt_nodes cfg) ->
        ntn_eva_before n = true ->
        (ntn_kind n = NTLoop \/ ntn_kind n = NTGoto) ->
        nt_is_closed_cycle cfg (ntn_id n) = true ->
        In (NTWarnCycle (ntn_id n)) (nonterm_analyze_upstream cfg dc)) \/
     (forall cfg w,
        In w (nonterm_analyze_upstream cfg false) ->
        In w (nonterm_analyze_upstream cfg true))).
Proof.
  destruct sp28_witness_goto_and_dead_code as [_ [_ Hempty]].
  intros [Hgoto | Hdc].
  - set (n1 := mkNTNode 1 NTGoto true false false false).
    specialize (Hgoto sp28_goto_cfg true n1
                      (or_intror (or_introl eq_refl)) eq_refl
                      (or_intror eq_refl) eq_refl).
    rewrite Hempty in Hgoto. exact Hgoto.
  - specialize (Hdc sp28_goto_cfg (NTWarnUnreachReturn 2)).
    assert (Hin : In (NTWarnUnreachReturn 2) (nonterm_analyze_upstream sp28_goto_cfg false)).
    { vm_compute. left. reflexivity. }
    specialize (Hdc Hin). rewrite Hempty in Hdc. exact Hdc.
Qed.

Theorem fixed_nonterm_goto_and_dead_code_satisfies_spec :
  forall cfg dc n w,
    (In n (nt_nodes cfg) ->
     ntn_eva_before n = true ->
     (ntn_kind n = NTLoop \/ ntn_kind n = NTGoto) ->
     nt_is_closed_cycle cfg (ntn_id n) = true ->
     In (NTWarnCycle (ntn_id n)) (nonterm_analyze cfg dc)) /\
    (In w (nonterm_analyze cfg false) ->
     In w (nonterm_analyze cfg true)).
Proof.
  intros cfg dc n w.
  destruct nonterm_sound as [_ [H2 [H3 _]]].
  split; [apply H2 | apply H3].
Qed.

(** ** SP-29 (#370): Nonterm ignores terminates \false/recursion, misclassifies UB and _Exit.
    WITNESS stem=nonterm_spec_rec_and_ub class=bug lines=plugins/nonterm/src/nonterm_run.ml:201-276 diff=SP-29
*)

Theorem refute_buggy_nonterm_spec_rec_and_ub :
  ~ (forall stf is_rec has_asgn is_ex aft ub,
       (ub = true -> nonterm_call_status_upstream stf is_rec has_asgn is_ex aft ub = NTCUbAlarm) /\
       (ub = false -> is_ex = true ->
          nonterm_call_status_upstream stf is_rec has_asgn is_ex aft ub = NTCExitIgnored) /\
       (ub = false -> is_ex = false -> (stf = true \/ is_rec = true) ->
          nonterm_call_status_upstream stf is_rec has_asgn is_ex aft ub = NTCNonTerm)).
Proof.
  intro H.
  destruct sp29_witness_spec_rec_ub_exit as [_ [Hstf _]].
  destruct (H true false true false false false) as [_ [_ Hnt]].
  specialize (Hnt eq_refl eq_refl (or_introl eq_refl)).
  rewrite Hstf in Hnt. discriminate Hnt.
Qed.

Theorem fixed_nonterm_spec_rec_and_ub_satisfies_spec :
  forall stf is_rec has_asgn is_ex aft ub,
    (ub = true -> nonterm_call_status stf is_rec has_asgn is_ex aft ub = NTCUbAlarm) /\
    (ub = false -> is_ex = true ->
       nonterm_call_status stf is_rec has_asgn is_ex aft ub = NTCExitIgnored) /\
    (ub = false -> is_ex = false -> (stf = true \/ is_rec = true) ->
       nonterm_call_status stf is_rec has_asgn is_ex aft ub = NTCNonTerm).
Proof.
  exact (proj2 (proj2 (proj2 nonterm_sound))).
Qed.

(** ** SP-30 (#371): Volatile L_PATH conflates p and *p and drops array indices.
    WITNESS stem=volatile_lpath_conflation class=bug lines=plugins/volatile/src/register.ml diff=SP-30
*)

Theorem refute_buggy_volatile_lpath_conflation :
  ~ (forall lv b, vol_match_lpath_upstream lv b = true -> lv = vb_path b).
Proof.
  intro H.
  destruct sp30_witness_lpath_conflation as [_ [Hbug _]].
  specialize (H (VPVar 1) sp30_bind_deref Hbug).
  simpl in H. discriminate H.
Qed.

Theorem fixed_volatile_lpath_conflation_satisfies_spec :
  forall is_write lv ty b,
    vol_match_lpath is_write lv ty b = true ->
    lv = vb_path b /\ vol_type_compat is_write ty (vb_type b) = true.
Proof.
  intros is_write lv ty b Hm.
  unfold vol_match_lpath in Hm.
  rewrite andb_true_iff, vpath_eqb_eq in Hm. exact Hm.
Qed.

(** ** SP-31 (#372): Volatile omits Local_init/const volatile and crashes on bitfields/stubs.
    WITNESS stem=volatile_init_const_and_stubs class=bug lines=plugins/volatile/src/register.ml diff=SP-31
*)

Theorem refute_buggy_volatile_init_const_and_stubs :
  ~ ((forall bs ins, vol_rewrite_instr_upstream bs ins <> VRCrash) \/
     (forall bs ins, vol_res_wf bs ins (vol_rewrite_instr_upstream bs ins))).
Proof.
  destruct sp31_witness_init_const_bitfield_stub
    as [_ [Hinit [_ [Hconst [_ [Hbf _]]]]]].
  intros [Hnc | Hwf].
  - exact (Hnc _ _ Hbf).
  - specialize (Hwf sp31_bindings (VISet (VPVar 1) sp30_ty_vol_int true 5)).
    rewrite Hbf in Hwf. exact (proj2 Hwf).
Qed.

Theorem fixed_volatile_init_const_and_stubs_satisfies_spec :
  forall bs ins,
    vol_rewrite_instr bs ins <> VRCrash /\
    vol_res_wf bs ins (vol_rewrite_instr bs ins).
Proof.
  intros bs ins.
  destruct volatile_hook_sound as [H1 [H2 _]].
  split; [apply H1 | apply H2].
Qed.

(** ** SP-32 (#373): Security_slicing omits address dependencies and InCtrl entry nodes.
    WITNESS stem=sec_addr_and_inctrl class=bug lines=plugins/security_slicing/src/components.ml diff=SP-32
*)

Theorem refute_buggy_sec_addr_and_inctrl :
  ~ (forall g node_sem sink s1 s2 k,
       ipdg_wf g ->
       ipdg_sem_sound g node_sem ->
       ipdg_status g <> PdgBottom ->
       z_mem sink (ipdg_nodes g) = true ->
       agree_on (sec_slice_upstream false g (z_singleton sink)) s1 s2 ->
       sec_eval_steps node_sem k s1 sink = sec_eval_steps node_sem k s2 sink).
Proof.
  intro H.
  set (sem := fun (u : stmt_id) (s : store) (prev : stmt_id -> Z) =>
                if Z.eqb u 2 then prev 1 else if Z.eqb u 3 then prev 2 else s u).
  set (s1 := fun x : loc => if Z.eqb x 1 then 10 else 0).
  set (s2 := fun x : loc => if Z.eqb x 1 then 20 else 0).
  assert (Hwf : ipdg_wf sp32_addr_ipdg).
  { intros e Hin. simpl in Hin.
    destruct Hin as [Heq | [Heq | []]]; subst; split; reflexivity. }
  assert (Hsem : ipdg_sem_sound sp32_addr_ipdg sem).
  { intros u sa sb p1 p2 _ Hs Hdep. unfold sem.
    destruct (Z.eqb u 2) eqn:E2.
    - apply Z.eqb_eq in E2. subst.
      exact (Hdep (mkIPdgEdge 1 2 EDAddr) (or_introl eq_refl) eq_refl).
    - destruct (Z.eqb u 3) eqn:E3.
      + apply Z.eqb_eq in E3. subst.
        exact (Hdep (mkIPdgEdge 2 3 EDData) (or_intror (or_introl eq_refl)) eq_refl).
      + exact Hs. }
  assert (Hag : agree_on (sec_slice_upstream false sp32_addr_ipdg (z_singleton 3)) s1 s2).
  { intros x Hx. vm_compute in Hx.
    destruct (Z.eqb x 1) eqn:E1; [apply Z.eqb_eq in E1; subst; discriminate |].
    unfold s1, s2. rewrite E1. reflexivity. }
  specialize (H sp32_addr_ipdg sem 3 s1 s2 2%nat Hwf Hsem ltac:(discriminate) eq_refl Hag).
  vm_compute in H. discriminate H.
Qed.

Theorem fixed_sec_addr_and_inctrl_satisfies_spec :
  forall g node_sem sink s1 s2 k,
    ipdg_wf g ->
    ipdg_sem_sound g node_sem ->
    ipdg_status g <> PdgBottom ->
    z_mem sink (ipdg_nodes g) = true ->
    agree_on (sec_slice_bwd g (z_singleton sink)) s1 s2 ->
    sec_eval_steps node_sem k s1 sink = sec_eval_steps node_sem k s2 sink.
Proof.
  exact security_slicing_noninterference.
Qed.

(** ** SP-33 (#374): Security_slicing crashes on Pdg.Api.Top and drops taint on Top.
    WITNESS stem=sec_pdg_top_and_cli class=bug lines=plugins/security_slicing/src/components.ml,plugins/security_slicing/src/security_slicing_parameters.ml diff=SP-33
*)

Theorem refute_buggy_sec_pdg_top_and_cli :
  ~ ((forall g is_impact seeds, sec_handle_top_upstream g is_impact seeds <> SecCrashTop) \/
     (forall g is_impact seeds,
        ipdg_status g = PdgTop ->
        sec_handle_top_upstream g is_impact seeds = SecSlice (ipdg_nodes g))).
Proof.
  destruct sp33_witness_pdg_top as [_ [Hcr [_ Hdrop]]].
  intros [H1 | H2].
  - exact (H1 sp33_top_ipdg true [1] Hcr).
  - specialize (H2 sp33_top_ipdg false [1] eq_refl).
    rewrite Hdrop in H2. simpl in H2. discriminate H2.
Qed.

Theorem fixed_sec_pdg_top_and_cli_satisfies_spec :
  forall g is_impact seeds,
    sec_handle_top g is_impact seeds <> SecCrashTop /\
    (ipdg_status g = PdgTop ->
     sec_handle_top g is_impact seeds = SecSlice (ipdg_nodes g)).
Proof.
  intros g is_impact seeds.
  destruct security_slicing_top_sound as [H1 [H2 _]].
  split; [apply H1 | apply H2].
Qed.

(** ** SP-34 (#375): Constant_propagation eliminates volatile reads and volatile dereferences.
    WITNESS stem=cp_volatile_fold class=bug lines=plugins/constant_propagation/src/api.ml diff=SP-34
*)

Theorem refute_buggy_cp_volatile_fold :
  ~ (forall s env_vol e eva_cand,
       cp_eva_sound s env_vol e false eva_cand ->
       cp_eval s env_vol (cp_fold_expr_upstream e eva_cand) = cp_eval s env_vol e).
Proof.
  intro H.
  set (s := fun _ : loc => 5).
  assert (Heva : cp_eva_sound s s sp34_vol_mul_zero false (Some (CPInt 0))).
  { intros _ v Hv. inversion Hv; subst. exists [CPEvVolRead 1]. reflexivity. }
  specialize (H s s sp34_vol_mul_zero (Some (CPInt 0)) Heva).
  vm_compute in H. discriminate H.
Qed.

Theorem fixed_cp_volatile_fold_satisfies_spec :
  forall s env_vol e has_ub_alarm eva_cand,
    cp_eva_sound s env_vol e has_ub_alarm eva_cand ->
    cp_eval s env_vol (cp_fold_verified e has_ub_alarm eva_cand) =
    cp_eval s env_vol e.
Proof.
  exact (proj1 constant_propagation_sound).
Qed.

(** ** SP-35 (#376): Constant_propagation truncates doubles to 12 digits and emits inf/-inf.
    WITNESS stem=cp_float_prec_and_inf class=bug lines=plugins/constant_propagation/src/api.ml diff=SP-35
*)

Theorem refute_buggy_cp_float_prec_and_inf :
  ~ ((forall b1 b2,
        cp_format_float_upstream b1 true = cp_format_float_upstream b2 true -> b1 = b2) \/
     (forall b, cp_format_float_upstream b false = None)).
Proof.
  destruct sp35_witness_float_prec_and_inf as [_ [Hcol [_ [Hinf _]]]].
  intros [Hinj | Hnf].
  - specialize (Hinj 6004799503160661 6004799503160662 Hcol). lia.
  - specialize (Hnf 0). rewrite Hinf in Hnf. discriminate Hnf.
Qed.

Theorem fixed_cp_float_prec_and_inf_satisfies_spec :
  forall b1 b2 b,
    (cp_format_float b1 true = cp_format_float b2 true -> b1 = b2) /\
    (exists lit, cp_format_float b true = Some lit /\
                 cp_parse_float lit = Some (CPFloatBits b true)) /\
    cp_format_float b false = None.
Proof.
  intros b1 b2 b.
  destruct constant_propagation_sound as [_ [Hrt [Hinj [Hnf _]]]].
  repeat match goal with |- _ /\ _ => split end; [apply Hinj | apply Hrt | apply Hnf].
Qed.

(** ** SP-36 (#377): Constant_propagation folds UB/heap values and crashes on ZST.
    WITNESS stem=cp_ub_heap_and_zst class=bug lines=plugins/constant_propagation/src/api.ml diff=SP-36
*)

Theorem refute_buggy_cp_ub_heap_and_zst :
  ~ ((forall scf cand, cp_guard_fold_upstream true scf cand = CPNoFold) \/
     (forall ub sz off, cp_guard_fold_upstream ub true (CPPtr true sz off) = CPNoFold) \/
     (forall ub scf cand, cp_guard_fold_upstream ub scf cand <> CPCrashDivZero)).
Proof.
  destruct sp36_witness_ub_heap_zst as [_ [Hub [_ [Hheap [_ Hzst]]]]].
  intros [H1 | [H2 | H3]].
  - specialize (H1 false (CPInt 10)). rewrite Hub in H1. discriminate H1.
  - specialize (H2 false 4 0). rewrite Hheap in H2. discriminate H2.
  - exact (H3 false false (CPPtr false 0 0) Hzst).
Qed.

Theorem fixed_cp_ub_heap_and_zst_satisfies_spec :
  forall ub sz off cand,
    cp_guard_fold true cand = CPNoFold /\
    cp_guard_fold ub (CPPtr true sz off) = CPNoFold /\
    cp_guard_fold ub cand <> CPCrashDivZero.
Proof.
  intros ub sz off cand.
  destruct constant_propagation_sound as [_ [_ [_ [_ [H1 [H2 [H3 _]]]]]]].
  repeat match goal with |- _ /\ _ => split end; [apply H1 | apply H2 | apply H3].
Qed.
