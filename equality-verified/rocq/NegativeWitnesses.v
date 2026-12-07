(** * NegativeWitnesses: catalogue of the behaviours of Frama-C 34.0~beta
    [src/plugins/eva/domains/equality/{equality.ml,equality_domain.ml}] that
    the verified Equality_core does not reproduce, or reproduces only under a
    stated precondition.

    Every entry has a stem.  Its theorems are named after the stem only:
    - [refute_<stem>]: the faithful model of the upstream (or unguarded)
      behaviour violates a specification predicate (statement of the form
      [~ spec op], proved on a concrete, computed instance);
    - [fixed_<stem>_satisfies_spec]: the positive counterpart, for every
      input, proved for the verified Equality_core operation;
    - [companion_<stem>_<what>]: a concrete instance or end-to-end consequence.
    All theorems in this file are [Closed under the global context].

    Machine-readable witness catalogue (read by verify.sh):

    WITNESS stem=stale_addrof_kill class=bug lines=equality.ml:248-252,hcexprs.ml:64-67,136-137 diff=live_addr_index_stale
    WITNESS stem=recursive_unscope_diff class=bug lines=equality_domain.ml:261-265,282-288,501-515 diff=live_rec_unscope_modified_zone
    WITNESS stem=union_partition_corrupt class=bug lines=equality.ml:320-330 diff=union_breaks_partition_invariant
    WITNESS stem=choose_empty_dep_only class=bug lines=equality.ml:359-360 diff=choose_returns_empty_and_crashes_mem
    WITNESS stem=float_signed_zero_eq class=precond lines=equality_domain.ml:298-302 diff=none
    WITNESS stem=volatile_non_equality class=precond lines=equality_domain.ml:386-400 diff=none
*)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From OffsetmapVerified Require Import IntIntervals.
From ModelVerified Require Import ModelTypes MemoryZone.
From EqualityVerified Require Import EqTypes EqPartition EqDomain EqApi.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Entry 1: [stale_addrof_kill] (Bug 1 -- equality.ml:248-252)               *)
(** ========================================================================= *)

(** Soundness specification for [KModified] zone invalidation: whenever every
    expression currently in [s] whose dependencies are disjoint from [z]
    preserves its evaluation between [st1] and [st2], every surviving
    equivalence class must hold in [st2]. *)
Definition kill_addrof_sound_spec
    (kill : kill_type -> zone -> eq_domain_state -> eq_domain_state) : Prop :=
  forall s z st1 st2,
    wf_eq_domain_state s ->
    wf_zone z ->
    (forall e, (exists c, In c (eds_eqs s) /\ In e c) ->
       zones_disjoint (expr_deps (eds_deps s) e) z ->
       eval_sym_expr st1 e = eval_sym_expr st2 e) ->
    gamma_eq_set (eds_eqs s) st1 ->
    gamma_eq_set (eds_eqs (kill KModified z s)) st2.

Theorem fixed_stale_addrof_kill_satisfies_spec :
  kill_addrof_sound_spec eqd_kill_zone.
Proof.
  intros s z st1 st2 [_ [Hwdm _]] Hwz Hframe Hgs1.
  simpl. unfold eqs_kill_zone.
  apply Forall_forall. intros c' Hc'.
  apply eqs_filter_exprs_in in Hc' as [c [Hcs Ef]].
  unfold gamma_eq_set in Hgs1. rewrite Forall_forall in Hgs1.
  intros e1 e2 He1 He2.
  apply (eq_filter_in _ c c' e1 Ef) in He1 as [He1c Hni1].
  apply (eq_filter_in _ c c' e2 Ef) in He2 as [He2c Hni2].
  apply negb_true_iff in Hni1, Hni2.
  assert (Hd1 : zones_disjoint (expr_deps (eds_deps s) e1) z)
    by exact (z_intersects_false_disj _ _ (expr_deps_wf _ e1 Hwdm) Hwz Hni1).
  assert (Hd2 : zones_disjoint (expr_deps (eds_deps s) e2) z)
    by exact (z_intersects_false_disj _ _ (expr_deps_wf _ e2 Hwdm) Hwz Hni2).
  rewrite <- (Hframe e1 (ex_intro _ c (conj Hcs He1c)) Hd1).
  rewrite <- (Hframe e2 (ex_intro _ c (conj Hcs He2c)) Hd2).
  exact (Hgs1 c Hcs e1 e2 He1c He2c).
Qed.

Definition w1_ptr : sym_expr := ELVar 1 TyPtr false.
Definition w1_p : sym_expr := ELVar 2 TyPtr false.
Definition w1_addr : sym_expr := EAddrOf (ELMem w1_ptr (TyInt 32 true) false).
Definition w1_z_ptr : zone := z_inject 1 IItvTop.
Definition w1_z_p : zone := z_inject 2 IItvTop.
Definition w1_dm : dep_map := dep_add w1_ptr w1_z_ptr (dep_add w1_p w1_z_p dep_empty).
Definition w1_state : eq_domain_state :=
  mk_eq_domain_state (eqs_unite w1_p w1_addr eqs_empty) w1_dm z_bottom.

Definition w1_st1 : cstate :=
  fun b ofs =>
    if (b =? 1) && (ofs =? 0) then Some (CVPtr 10 0)
    else if (b =? 2) && (ofs =? 0) then Some (CVPtr 10 0)
    else None.

Definition w1_st2 : cstate :=
  cstate_write w1_st1 1 0 (CVPtr 20 0).

Theorem refute_stale_addrof_kill :
  ~ kill_addrof_sound_spec eqd_kill_zone_upstream.
Proof.
  intro Hspec.
  assert (Hwz1 : wf_zone w1_z_ptr) by (apply z_inject_wf; [lia | exact I]).
  assert (Hwz2 : wf_zone w1_z_p) by (apply z_inject_wf; [lia | exact I]).
  assert (Hwfs : wf_eq_domain_state w1_state).
  { split; [exact (eqs_unite_wf w1_p w1_addr eqs_empty eqs_empty_wf) |].
    split; [apply dep_add_wf; [exact Hwz1 | apply dep_add_wf; [exact Hwz2 | exact dep_empty_wf]]
           | exact z_bottom_wf]. }
  assert (Hgs1 : gamma_eq_set (eds_eqs w1_state) w1_st1).
  { apply eqs_unite_sound; [exact eqs_empty_wf | reflexivity | exact (eqs_empty_sound w1_st1)]. }
  assert (Hframe : forall e,
    (exists c, In c (eds_eqs w1_state) /\ In e c) ->
    zones_disjoint (expr_deps (eds_deps w1_state) e) w1_z_ptr ->
    eval_sym_expr w1_st1 e = eval_sym_expr w1_st2 e).
  { intros e [c [Hcs Hec]] Hdisj.
    simpl in Hcs. destruct Hcs as [Hc | []]; subst c.
    simpl in Hec. destruct Hec as [He | [He | []]]; subst e.
    - reflexivity.
    - exfalso. apply (Hdisj 1 0).
      + simpl. exists IItvTop. split; [reflexivity | exact I].
      + apply z_inject_iff. split; [reflexivity | exact I]. }
  pose proof (Hspec w1_state w1_z_ptr w1_st1 w1_st2 Hwfs Hwz1 Hframe Hgs1) as Hbad.
  simpl in Hbad.
  inversion Hbad as [| ? ? Hc _]; subst.
  pose proof (Hc w1_p w1_addr (or_introl eq_refl) (or_intror (or_introl eq_refl))) as Heq.
  simpl in Heq. discriminate.
Qed.

(** ========================================================================= *)
(** Entry 2: [recursive_unscope_diff] (Bug 2 -- equality_domain.ml:261-265)   *)
(** ========================================================================= *)

(** Monotonicity specification for [leave_scope]: leaving the scope of a local
    variable must never shrink [eds_modified], otherwise a recursive call that
    mutates a caller's local of the same base loses the write in [finalize_call]. *)
Definition leave_scope_modified_mono_spec
    (leave : zone -> eq_domain_state -> eq_domain_state) : Prop :=
  forall z s b p,
    wf_eq_domain_state s ->
    wf_zone z ->
    gamma_zone (eds_modified s) b p ->
    gamma_zone (eds_modified (leave z s)) b p.

Theorem fixed_recursive_unscope_diff_satisfies_spec :
  leave_scope_modified_mono_spec eqd_leave_scope.
Proof.
  intros z s b p Hwfs Hwz Hg.
  exact (eqd_kill_zone_modified_mono KDeleted z s b p Hwfs Hwz Hg).
Qed.

Definition w2_z_x : zone := z_inject 1 (IItvList [(0, 31)]).
Definition w2_post_before_unscope : eq_domain_state :=
  mk_eq_domain_state eqs_empty dep_empty w2_z_x.

Theorem refute_recursive_unscope_diff :
  ~ leave_scope_modified_mono_spec eqd_leave_scope_upstream.
Proof.
  intro Hspec.
  assert (Hwzx : wf_zone w2_z_x).
  { apply z_inject_wf; [lia |]. split; [discriminate | simpl; split; [lia | exact I]]. }
  assert (Hwfs : wf_eq_domain_state w2_post_before_unscope).
  { split; [exact eqs_empty_wf | split; [exact dep_empty_wf | exact Hwzx]]. }
  assert (Hmem : gamma_zone (eds_modified w2_post_before_unscope) 1 0).
  { change (gamma_zone w2_z_x 1 0). apply z_inject_iff. split; [reflexivity | simpl; left; lia]. }
  pose proof (Hspec w2_z_x w2_post_before_unscope 1 0 Hwfs Hwzx Hmem) as Hbad.
  simpl in Hbad.
  exact (z_bottom_empty 1 0 Hbad).
Qed.

(** End-to-end consequence in [finalize_call CallISFormals]:
    caller [pre] has [x == y]; recursive call modifies [x] and runs
    [leave_scope z_x]; upstream [z_diff] erases [z_x] from [eds_modified],
    so [finalize_call] keeps the stale equality [x == y], whereas verified
    [eqd_leave_scope] + [eqd_finalize_call] kills it. *)
Definition w2_x : sym_expr := ELVar 1 (TyInt 32 true) false.
Definition w2_y : sym_expr := ELVar 2 (TyInt 32 true) false.
Definition w2_dm : dep_map := dep_add w2_x w2_z_x (dep_add w2_y (z_inject 2 (IItvList [(0, 31)])) dep_empty).
Definition w2_pre : eq_domain_state :=
  mk_eq_domain_state (eqs_unite w2_x w2_y eqs_empty) w2_dm z_bottom.

Theorem companion_recursive_unscope_diff_finalize_unsound :
  eqs_contains w2_x
    (eds_eqs (eqd_finalize_call_upstream CallISFormals w2_pre
                (eqd_leave_scope_upstream w2_z_x w2_post_before_unscope))) = true /\
  eqs_contains w2_x
    (eds_eqs (eqd_finalize_call CallISFormals w2_pre
                (eqd_leave_scope w2_z_x w2_post_before_unscope))) = false.
Proof.
  split; reflexivity.
Qed.

(** ========================================================================= *)
(** Entry 3: [union_partition_corrupt] (Bug 3 -- equality.ml:320-330)         *)
(** ========================================================================= *)

Definition eqs_union_wf_spec (u : eq_set -> eq_set -> eq_set) : Prop :=
  forall s1 s2, wf_eq_set s1 -> wf_eq_set s2 -> wf_eq_set (u s1 s2).

Theorem fixed_union_partition_corrupt_satisfies_spec :
  eqs_union_wf_spec eqs_union.
Proof. exact eqs_union_wf. Qed.

Definition w3_e0 : sym_expr := ELVar 0 (TyInt 32 true) false.
Definition w3_e1 : sym_expr := ELVar 1 (TyInt 32 true) false.
Definition w3_e2 : sym_expr := ELVar 2 (TyInt 32 true) false.
Definition w3_s1 : eq_set := eqs_unite w3_e1 w3_e2 eqs_empty.
Definition w3_s2 : eq_set := eqs_unite w3_e0 w3_e1 eqs_empty.

Theorem refute_union_partition_corrupt :
  ~ eqs_union_wf_spec eqs_union_upstream.
Proof.
  intro Hspec.
  assert (Hwf1 : wf_eq_set w3_s1) by exact (eqs_unite_wf w3_e1 w3_e2 eqs_empty eqs_empty_wf).
  assert (Hwf2 : wf_eq_set w3_s2) by exact (eqs_unite_wf w3_e0 w3_e1 eqs_empty eqs_empty_wf).
  pose proof (Hspec w3_s1 w3_s2 Hwf1 Hwf2) as [_ [Hpd _]].
  pose proof (Hpd 0%nat 1%nat [w3_e0; w3_e1; w3_e2] [w3_e0; w3_e1] w3_e0
                eq_refl eq_refl (or_introl eq_refl) (or_introl eq_refl)) as Heq.
  discriminate.
Qed.

(** ========================================================================= *)
(** Entry 4: [choose_empty_dep_only] (Bug 4 -- equality.ml:359-360)           *)
(** ========================================================================= *)

Definition eqs_choose_nontrivial_spec
    (ch : eq_domain_state -> option eq_class) : Prop :=
  forall s c,
    wf_eq_domain_state s ->
    ch s = Some c ->
    wf_eq_class c /\ (2 <= eq_cardinal c)%nat.

Theorem fixed_choose_empty_dep_only_satisfies_spec :
  eqs_choose_nontrivial_spec eqs_choose.
Proof. exact eqs_choose_wf. Qed.

Definition w4_a : sym_expr := ELVar 1 (TyInt 32 true) false.
Definition w4_b : sym_expr := ELVar 2 (TyInt 32 true) false.
Definition w4_ap1 : sym_expr := EBinOp BAdd w4_a (EConstInt 1 32 true) (TyInt 32 true).
Definition w4_state : eq_domain_state :=
  mk_eq_domain_state
    (eqs_unite w4_b w4_ap1 eqs_empty)
    (dep_add w4_a (z_inject 1 IItvTop) dep_empty)
    z_bottom.

Theorem refute_choose_empty_dep_only :
  ~ eqs_choose_nontrivial_spec eqs_choose_upstream.
Proof.
  intro Hspec.
  assert (Hwz : wf_zone (z_inject 1 IItvTop)) by (apply z_inject_wf; [lia | exact I]).
  assert (Hwfs : wf_eq_domain_state w4_state).
  { split; [exact (eqs_unite_wf w4_b w4_ap1 eqs_empty eqs_empty_wf) |].
    split; [apply dep_add_wf; [exact Hwz | exact dep_empty_wf] | exact z_bottom_wf]. }
  pose proof (Hspec w4_state [] Hwfs eq_refl) as [_ Hlen].
  simpl in Hlen. lia.
Qed.

(** ========================================================================= *)
(** Entry 5: [float_signed_zero_eq] (Precondition -- IEEE-754 +0.0 == -0.0)   *)
(** ========================================================================= *)

(** Unconditional C99 [==] does NOT imply bit-level [cval] equality because
    [+0.0 == -0.0] holds in IEEE-754 while their bit patterns differ. *)
Definition c99_eq_implies_bit_eq_spec : Prop :=
  forall v1 v2, cval_c99_eq v1 v2 = Some true -> v1 = v2.

Theorem refute_float_signed_zero_eq :
  ~ c99_eq_implies_bit_eq_spec.
Proof.
  intro Hspec.
  pose proof (Hspec (CVFloat 0 true) (CVFloat (ieee_neg_zero true) true) eq_refl) as Heq.
  inversion Heq.
Qed.

Theorem fixed_float_signed_zero_eq_satisfies_spec :
  forall e1 e2 nsz s st v1 v2,
    wf_eq_domain_state s ->
    gamma_eq_domain s st ->
    eval_sym_expr st e1 = Some v1 ->
    eval_sym_expr st e2 = Some v2 ->
    cval_has_ty v1 (expr_ty e1) ->
    cval_has_ty v2 (expr_ty e2) ->
    cval_c99_eq v1 v2 = Some true ->
    (nsz = true ->
     match v1, v2 with
     | CVFloat a d1, CVFloat b d2 =>
         ~ (ieee_is_zero a d1 = true /\ ieee_is_zero b d2 = true /\ a <> b)
     | _, _ => True
     end) ->
    gamma_eq_domain (eqd_assume_eq e1 e2 nsz s) st.
Proof. exact eqd_assume_eq_sound. Qed.

Theorem companion_float_signed_zero_eq_blocked_when_false : forall e1 e2 d s,
  expr_ty e1 = TyFloat d ->
  eqd_assume_eq e1 e2 false s = s.
Proof.
  intros e1 e2 d s Hty. unfold eqd_assume_eq.
  rewrite Hty. simpl. rewrite andb_false_r. reflexivity.
Qed.

(** ========================================================================= *)
(** Entry 6: [volatile_non_equality] (Precondition -- volatile lval/expr)     *)
(** ========================================================================= *)

(** Unguarded assignment model omitting the [expr_is_volatile] checks. *)
Definition eqd_assign_no_vol_guard (lv e : sym_expr) (write_zone : zone)
  (s : eq_domain_state) : eq_domain_state :=
  let s_killed := eqd_kill_zone KModified write_zone s in
  let dm := eds_deps s in
  if is_lval lv &&
     scalar_ty_eqb (expr_ty lv) (expr_ty e) &&
     negb (z_intersects (expr_deps dm e) write_zone) &&
     negb (z_intersects (lval_indirect_deps dm lv) write_zone)
  then
    mk_eq_domain_state
      (eqs_unite lv e (eds_eqs s_killed))
      (eds_deps s_killed)
      (eds_modified s_killed)
  else
    s_killed.

Definition assign_volatile_sound_spec
    (assign : sym_expr -> sym_expr -> zone -> eq_domain_state -> eq_domain_state) : Prop :=
  forall lv e wz s st1 st2,
    wf_eq_domain_state s ->
    wf_zone wz ->
    gamma_eq_set (eds_eqs s) st1 ->
    (forall x, (exists c, In c (eds_eqs s) /\ In x c) ->
       zones_disjoint (expr_deps (eds_deps s) x) wz ->
       eval_sym_expr st1 x = eval_sym_expr st2 x) ->
    (zones_disjoint (expr_deps (eds_deps s) e) wz ->
     eval_sym_expr st1 e = eval_sym_expr st2 e) ->
    (is_lval lv = true ->
     expr_is_volatile lv = false ->
     expr_is_volatile e = false ->
     scalar_ty_eqb (expr_ty lv) (expr_ty e) = true ->
     zones_disjoint (lval_indirect_deps (eds_deps s) lv) wz ->
     eval_sym_expr st2 lv = eval_sym_expr st1 e) ->
    gamma_eq_set (eds_eqs (assign lv e wz s)) st2.

Theorem fixed_volatile_non_equality_satisfies_spec :
  assign_volatile_sound_spec eqd_assign.
Proof.
  intros lv e wz s st1 st2 Hwfs Hwz Hgs1 Hframe Hframe_e Hassign.
  pose proof (eqd_kill_zone_wf KModified wz s Hwfs Hwz) as Hwfk.
  pose proof (fixed_stale_addrof_kill_satisfies_spec s wz st1 st2 Hwfs Hwz Hframe Hgs1) as Hgk.
  unfold eqd_assign.
  destruct (is_lval lv && negb (expr_is_volatile lv) && negb (expr_is_volatile e) &&
            scalar_ty_eqb (expr_ty lv) (expr_ty e) &&
            negb (z_intersects (expr_deps (eds_deps s) e) wz) &&
            negb (z_intersects (lval_indirect_deps (eds_deps s) lv) wz)) eqn:Ecan;
    [| exact Hgk].
  repeat (apply andb_true_iff in Ecan as [Ecan ?]).
  rename H into Hni_lv, H0 into Hni_e, H1 into Hty, H2 into Hve, H3 into Hvlv.
  apply negb_true_iff in Hvlv, Hve, Hni_e, Hni_lv.
  destruct Hwfs as [_ [Hwdm _]].
  assert (Hdisj_e : zones_disjoint (expr_deps (eds_deps s) e) wz)
    by exact (z_intersects_false_disj _ _ (expr_deps_wf _ e Hwdm) Hwz Hni_e).
  assert (Hdisj_lv : zones_disjoint (lval_indirect_deps (eds_deps s) lv) wz)
    by exact (z_intersects_false_disj _ _ (lval_indirect_deps_wf _ lv Hwdm) Hwz Hni_lv).
  assert (Hlv_eq : eval_sym_expr st2 lv = eval_sym_expr st2 e).
  { rewrite <- (Hframe_e Hdisj_e). exact (Hassign Ecan Hvlv Hve Hty Hdisj_lv). }
  destruct Hwfk as [Hwke _].
  exact (eqs_unite_sound lv e _ st2 Hwke Hlv_eq Hgk).
Qed.

Definition w6_vol : sym_expr := ELVar 1 (TyInt 32 true) true.
Definition w6_five : sym_expr := EConstInt 5 32 true.
Definition w6_z_vol : zone := z_inject 1 IItvTop.
Definition w6_st1 : cstate := fun _ _ => None.
Definition w6_st2 : cstate := cstate_write w6_st1 1 0 (CVInt 99 32 true).

Theorem refute_volatile_non_equality :
  ~ assign_volatile_sound_spec eqd_assign_no_vol_guard.
Proof.
  intro Hspec.
  assert (Hwz : wf_zone w6_z_vol) by (apply z_inject_wf; [lia | exact I]).
  pose proof (Hspec w6_vol w6_five w6_z_vol eqd_empty w6_st1 w6_st2
                eqd_empty_wf Hwz (eqs_empty_sound w6_st1)
                (fun _ H => match H with ex_intro _ _ (conj Hin _) => False_ind _ Hin end)
                (fun _ => eq_refl)
                (fun _ Hvol _ _ _ => ltac:(simpl in Hvol; discriminate))) as Hbad.
  simpl in Hbad.
  inversion Hbad as [| ? ? Hc _]; subst.
  pose proof (Hc w6_five w6_vol (or_introl eq_refl) (or_intror (or_introl eq_refl))) as Heq.
  simpl in Heq. discriminate.
Qed.
