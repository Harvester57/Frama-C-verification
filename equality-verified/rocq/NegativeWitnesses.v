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
    WITNESS stem=recursive_subst_finalize class=bug lines=equality_domain.ml:480-515 diff=dropin_181_rec_substitution
*)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From HptmapVerified Require Import HptTree HptTreeOps.
From OffsetmapVerified Require Import IntIntervals.
From ModelVerified Require Import ModelTypes MemoryZone.
From EqualityVerified Require Import EqTypes EqPartition EqDomain EqApi.

Import ListNotations.
Open Scope Z_scope.

Lemma eqs_unite_empty_find_inv : forall e1 e2 e c,
  eqs_find e (eqs_unite e1 e2 eqs_empty) = Some c ->
  e = e1 \/ e = e2.
Proof.
  intros e1 e2 e c Hf. unfold eqs_unite, eqs_unite_hc in Hf.
  destruct (eq_pair e1 e2) as [| c0] eqn:Ep.
  - unfold eqs_find, eqs_empty in Hf. rewrite pt_find_empty in Hf. discriminate.
  - unfold eqs_add_class_hc in Hf.
    pose proof (eq_pair_wf e1 e2 c0 Ep) as Hwfc0.
    destruct (eqs_collect_merged_spec c0 eqs_empty c0 eqs_empty_wf Hwfc0) as [Hwfm Hinm].
    destruct (eqs_put_class_hc_spec (fun t => t) _ _ eqs_empty (fun _ => eq_refl)
                (conj (proj1 eqs_empty_wf) (proj1 (proj2 eqs_empty_wf))) Hwfm (fun y H => H))
      as [_ Hfind'].
    rewrite Hfind' in Hf.
    destruct (existsb (sym_expr_eqb e) (eqs_collect_merged c0 eqs_empty c0)) eqn:Ex.
    + apply existsb_sym_expr_eqb_iff in Ex.
      apply Hinm in Ex as [Hinc0 | [y [cy [_ [Hfy _]]]]].
      * exact (proj1 (eq_pair_in e1 e2 c0 e Ep) Hinc0).
      * unfold eqs_find, eqs_empty in Hfy. rewrite pt_find_empty in Hfy. discriminate.
    + unfold eqs_find, eqs_empty in Hf. rewrite pt_find_empty in Hf. discriminate.
Qed.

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
    (forall e, (exists c, eqs_find e (eds_eqs s) = Some c) ->
       zones_disjoint (expr_deps (eds_deps s) e) z ->
       eval_sym_expr st1 e = eval_sym_expr st2 e) ->
    gamma_eq_set (eds_eqs s) st1 ->
    gamma_eq_set (eds_eqs (kill KModified z s)) st2.

Theorem fixed_stale_addrof_kill_satisfies_spec :
  kill_addrof_sound_spec eqd_kill_zone.
Proof.
  intros s z st1 st2 Hwfs Hwz Hframe Hgs1 e c' Hf e1 e2 He1 He2.
  destruct (eqd_kill_zone_hc_survive_spec eq_hc_default KModified z s eq_hc_default_wf Hwfs Hwz e c' Hf)
    as [[c [Hfc Hsub]] Hdisj].
  destruct Hwfs as [Hwfe _].
  pose proof (wf_eq_set_coherent _ e c e1 Hwfe Hfc (Hsub e1 He1)) as Hfe1.
  pose proof (wf_eq_set_coherent _ e c e2 Hwfe Hfc (Hsub e2 He2)) as Hfe2.
  rewrite <- (Hframe e1 (ex_intro _ c Hfe1) (Hdisj e1 He1)).
  rewrite <- (Hframe e2 (ex_intro _ c Hfe2) (Hdisj e2 He2)).
  exact (Hgs1 e c Hfc e1 e2 (Hsub e1 He1) (Hsub e2 He2)).
Qed.

Definition w1_ptr : sym_expr := ELVar 1 TyPtr false.
Definition w1_p : sym_expr := ELVar 2 TyPtr false.
Definition w1_addr : sym_expr := EAddrOf (ELMem w1_ptr (TyInt 32 true) false).
Definition w1_z_ptr : zone := z_inject 1 IItvTop.
Definition w1_z_p : zone := z_inject 2 IItvTop.
Definition w1_dm : dep_map := dep_add w1_ptr w1_z_ptr (dep_add w1_p w1_z_p dep_empty).
Definition w1_state : eq_domain_state :=
  state_make (eqs_unite w1_p w1_addr eqs_empty) w1_dm z_bottom.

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
  assert (Hwe1 : wf_eq_set (eqs_unite w1_p w1_addr eqs_empty))
    by exact (eqs_unite_wf w1_p w1_addr eqs_empty eqs_empty_wf).
  assert (Hwfs : wf_eq_domain_state w1_state).
  { split; [exact Hwe1 |].
    split; [apply dep_add_wf; [exact Hwz1 | apply dep_add_wf; [exact Hwz2 | exact dep_empty_wf]] |].
    split; [exact z_bottom_wf | exact (rev_build_hc_wf eq_hc_default _ _ eq_hc_default_wf Hwe1)]. }
  assert (Hgs1 : gamma_eq_set (eds_eqs w1_state) w1_st1).
  { apply eqs_unite_sound; [exact eqs_empty_wf | reflexivity | exact (eqs_empty_sound w1_st1)]. }
  assert (Hframe : forall e,
    (exists c, eqs_find e (eds_eqs w1_state) = Some c) ->
    zones_disjoint (expr_deps (eds_deps w1_state) e) w1_z_ptr ->
    eval_sym_expr w1_st1 e = eval_sym_expr w1_st2 e).
  { intros e [c Hfc] Hdisj.
    destruct (eqs_unite_empty_find_inv w1_p w1_addr e c Hfc) as [He | He]; subst e.
    - reflexivity.
    - exfalso. apply (Hdisj 1 0).
      + simpl. exists IItvTop. split; [reflexivity | exact I].
      + apply z_inject_iff. split; [reflexivity | exact I]. }
  pose proof (Hspec w1_state w1_z_ptr w1_st1 w1_st2 Hwfs Hwz1 Hframe Hgs1) as Hbad.
  assert (Hfind : eqs_find w1_p (eds_eqs (eqd_kill_zone_upstream KModified w1_z_ptr w1_state)) = Some [w1_p; w1_addr])
    by reflexivity.
  pose proof (Hbad w1_p [w1_p; w1_addr] Hfind w1_p w1_addr
                (or_introl eq_refl) (or_intror (or_introl eq_refl))) as Heq.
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
  state_make eqs_empty dep_empty w2_z_x.

Theorem refute_recursive_unscope_diff :
  ~ leave_scope_modified_mono_spec eqd_leave_scope_upstream.
Proof.
  intro Hspec.
  assert (Hwzx : wf_zone w2_z_x).
  { apply z_inject_wf; [lia |]. split; [discriminate | simpl; split; [lia | exact I]]. }
  assert (Hwfs : wf_eq_domain_state w2_post_before_unscope).
  { split; [exact eqs_empty_wf | split; [exact dep_empty_wf | split; [exact Hwzx | exact (rev_empty_wf _)]]]. }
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
  state_make (eqs_unite w2_x w2_y eqs_empty) w2_dm z_bottom.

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
  pose proof (Hspec w3_s1 w3_s2 Hwf1 Hwf2) as [_ [_ Hcoh]].
  assert (Hf1 : eqs_find w3_e1 (eqs_union_upstream w3_s1 w3_s2) = Some [w3_e0; w3_e1; w3_e2])
    by reflexivity.
  pose proof (Hcoh w3_e1 [w3_e0; w3_e1; w3_e2] Hf1 w3_e0 (or_introl eq_refl)) as Hf0.
  assert (Hf0_stale : eqs_find w3_e0 (eqs_union_upstream w3_s1 w3_s2) = Some [w3_e0; w3_e1])
    by reflexivity.
  rewrite Hf0_stale in Hf0. discriminate.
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
  state_make
    (eqs_unite w4_b w4_ap1 eqs_empty)
    (dep_add w4_a (z_inject 1 IItvTop) dep_empty)
    z_bottom.

Theorem refute_choose_empty_dep_only :
  ~ eqs_choose_nontrivial_spec eqs_choose_upstream.
Proof.
  intro Hspec.
  assert (Hwz : wf_zone (z_inject 1 IItvTop)) by (apply z_inject_wf; [lia | exact I]).
  assert (Hwe4 : wf_eq_set (eqs_unite w4_b w4_ap1 eqs_empty))
    by exact (eqs_unite_wf w4_b w4_ap1 eqs_empty eqs_empty_wf).
  assert (Hwfs : wf_eq_domain_state w4_state).
  { split; [exact Hwe4 |].
    split; [apply dep_add_wf; [exact Hwz | exact dep_empty_wf] |].
    split; [exact z_bottom_wf | exact (rev_build_hc_wf eq_hc_default _ _ eq_hc_default_wf Hwe4)]. }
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
  intros e1 e2 d s Hty. unfold eqd_assume_eq, eqd_assume_eq_hc.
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
    state_make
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
    (forall x, (exists c, eqs_find x (eds_eqs s) = Some c) ->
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
  unfold eqd_assign, eqd_assign_hc.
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
    by exact (z_intersects_false_disjoint _ _ (expr_deps_wf _ e Hwdm) Hwz Hni_e).
  assert (Hdisj_lv : zones_disjoint (lval_indirect_deps (eds_deps s) lv) wz)
    by exact (z_intersects_false_disjoint _ _ (lval_indirect_deps_wf _ lv Hwdm) Hwz Hni_lv).
  assert (Hlv_eq : eval_sym_expr st2 lv = eval_sym_expr st2 e).
  { rewrite <- (Hframe_e Hdisj_e). exact (Hassign Ecan Hvlv Hve Hty Hdisj_lv). }
  destruct Hwfk as [Hwke _].
  rewrite eqd_unite_state_hc_eqs.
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
  assert (Hempty_frame : forall x,
    (exists c, eqs_find x (eds_eqs eqd_empty) = Some c) ->
    zones_disjoint (expr_deps (eds_deps eqd_empty) x) w6_z_vol ->
    eval_sym_expr w6_st1 x = eval_sym_expr w6_st2 x).
  { intros x [c Hfc] _. unfold eqd_empty, eqs_find, eqs_empty in Hfc.
    simpl in Hfc. discriminate. }
  pose proof (Hspec w6_vol w6_five w6_z_vol eqd_empty w6_st1 w6_st2
                eqd_empty_wf Hwz (eqs_empty_sound w6_st1)
                Hempty_frame
                (fun _ => eq_refl)
                (fun _ Hvol _ _ _ => ltac:(simpl in Hvol; discriminate))) as Hbad.
  assert (Hfind : eqs_find w6_five (eds_eqs (eqd_assign_no_vol_guard w6_vol w6_five w6_z_vol eqd_empty)) = Some [w6_five; w6_vol])
    by reflexivity.
  pose proof (Hbad w6_five [w6_five; w6_vol] Hfind w6_five w6_vol
                (or_introl eq_refl) (or_intror (or_introl eq_refl))) as Heq.
  simpl in Heq. discriminate.
Qed.

(** ========================================================================= *)
(** Entry 7: [recursive_subst_finalize] (GH #181 -- equality_domain.ml:480)   *)
(** ========================================================================= *)

(** Soundness specification for recursive [finalize_call] with reverted
    substitution [subst] ([(copy, orig)] pairs) and [withdrawal]. *)
Definition finalize_recursive_call_sound_spec
    (fin : call_init_mode -> list (base_id * base_id) -> list base_id ->
           eq_domain_state -> eq_domain_state -> eq_domain_state) : Prop :=
  forall mode subst withdrawal pre post st_pre st_callee_in st_callee_out st_final,
    wf_eq_domain_state pre ->
    wf_eq_domain_state post ->
    gamma_eq_set (eds_eqs pre) st_pre ->
    gamma_eq_set (eds_eqs post) st_callee_out ->
    (forall e zw,
       (exists c, eqs_find e (eds_eqs pre) = Some c) ->
       zones_disjoint (expr_deps (eds_deps pre) e) zw ->
       cstate_agree_outside zw st_pre st_final ->
       eval_sym_expr st_pre e = eval_sym_expr st_final e) ->
    (forall e zw,
       (exists c, eqs_find e (eds_eqs post) = Some c) ->
       zones_disjoint (expr_deps (eds_deps post) e) zw ->
       cstate_agree_outside zw st_callee_out st_final ->
       eval_sym_expr st_callee_out e = eval_sym_expr st_final e) ->
    cstate_agree_outside (eds_modified post) st_callee_in st_callee_out ->
    Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
    Forall (fun w => 0 <= w) withdrawal ->
    (forall c o p, In (c, o) subst -> st_callee_in c p = st_pre o p) ->
    (forall b p,
       ~ In b (map fst subst) ->
       ~ In b (map snd subst) ->
       ~ In b withdrawal ->
       st_callee_in b p = st_pre b p) ->
    (forall c o p, In (c, o) subst -> st_final o p = st_callee_out c p) ->
    (forall w p, In w withdrawal -> ~ In w (map snd subst) -> st_final w p = st_pre w p) ->
    (forall b p,
       ~ In b (map fst subst) ->
       ~ In b (map snd subst) ->
       ~ In b withdrawal ->
       st_final b p = st_callee_out b p) ->
    gamma_eq_set (eds_eqs (fin mode subst withdrawal pre post)) st_final.

Theorem fixed_recursive_subst_finalize_satisfies_spec :
  finalize_recursive_call_sound_spec eqd_finalize_recursive_call.
Proof.
  intros mode subst withdrawal pre post st_pre st_callee_in st_callee_out st_final
    Hpre Hpost Hgpre Hgpost Hframe_pre Hframe_post Hcallee Hsub Hw
    Hin_sub Hin_oth Hout_sub Hout_w Hout_oth.
  unfold eqd_finalize_recursive_call, eqd_finalize_recursive_call_hc.
  set (prz := z_add_all_bits (map fst subst ++ map snd subst ++ withdrawal) z_bottom).
  set (mrev := z_add_all_bits (map fst subst) (z_revert_subst subst (eds_modified post))).
  pose proof (proj1 (proj2 (proj2 Hpost))) as Hqm.
  assert (Hwprz : wf_zone prz) by (apply z_add_all_bits_wf; exact z_bottom_wf).
  assert (Hwmrev0 : wf_zone (z_revert_subst subst (eds_modified post)))
    by (apply z_revert_subst_wf; exact Hqm).
  assert (Hwmrev : wf_zone mrev) by (apply z_add_all_bits_wf; exact Hwmrev0).
  assert (Hpost_agree : cstate_agree_outside prz st_callee_out st_final).
  { intros b p Hnprz. symmetry. apply Hout_oth; intro Hin.
    - apply in_map_iff in Hin as [[c o] [Hb Hin]]. simpl in Hb. subst c.
      rewrite Forall_forall in Hsub. destruct (Hsub (b, o) Hin) as [Hb0 _].
      apply Hnprz. apply z_add_all_bits_in; [exact z_bottom_wf | | exact Hb0].
      apply in_or_app. left. apply in_map_iff. exists (b, o). auto.
    - apply in_map_iff in Hin as [[c o] [Hb Hin]]. simpl in Hb. subst o.
      rewrite Forall_forall in Hsub. destruct (Hsub (c, b) Hin) as [_ Hb0].
      apply Hnprz. apply z_add_all_bits_in; [exact z_bottom_wf | | exact Hb0].
      apply in_or_app. right. apply in_or_app. left. apply in_map_iff. exists (c, b). auto.
    - rewrite Forall_forall in Hw. pose proof (Hw b Hin) as Hb0.
      apply Hnprz. apply z_add_all_bits_in; [exact z_bottom_wf | | exact Hb0].
      apply in_or_app. right. apply in_or_app. right. exact Hin. }
  assert (Hpre_agree : cstate_agree_outside mrev st_pre st_final).
  { intros b p Hnmrev.
    destruct (existsb (Z.eqb b) (map fst subst)) eqn:Efst.
    - exfalso. apply existsb_eqb_iff in Efst.
      apply in_map_iff in Efst as [[c o] [Hb Hin]]. simpl in Hb. subst c.
      rewrite Forall_forall in Hsub. destruct (Hsub (b, o) Hin) as [Hb0 _].
      apply Hnmrev. apply z_add_all_bits_in; [exact Hwmrev0 | | exact Hb0].
      apply in_map_iff. exists (b, o). auto.
    - destruct (existsb (Z.eqb b) (map snd subst)) eqn:Esnd.
      + apply existsb_eqb_iff in Esnd.
        apply in_map_iff in Esnd as [[c o] [Hb Hin]]. simpl in Hb. subst o.
        rewrite Forall_forall in Hsub. destruct (Hsub (c, b) Hin) as [_ Hb0].
        rewrite (Hout_sub c b p Hin), <- (Hin_sub c b p Hin).
        apply Hcallee. intro Hmod.
        apply Hnmrev. apply z_add_all_bits_mono; [exact Hwmrev0 |].
        exact (z_revert_subst_mapped subst (eds_modified post) c b p Hqm Hin Hb0 Hmod).
      + destruct (existsb (Z.eqb b) withdrawal) eqn:Ew.
        * apply existsb_eqb_iff in Ew. apply existsb_eqb_false in Esnd.
          symmetry. exact (Hout_w b p Ew Esnd).
        * apply existsb_eqb_false in Efst, Esnd, Ew.
          rewrite (Hout_oth b p Efst Esnd Ew), <- (Hin_oth b p Efst Esnd Ew).
          apply Hcallee. intro Hmod.
          apply Hnmrev. apply z_add_all_bits_mono; [exact Hwmrev0 |].
          exact (z_revert_subst_mono subst (eds_modified post) b p Hqm Hmod). }
  assert (Hkill_post : gamma_eq_set (eds_eqs (eqd_kill_zone_hc eq_hc_default KDeleted prz post)) st_final).
  { intros e c' Hf e1 e2 He1 He2.
    destruct (eqd_kill_zone_hc_survive_spec eq_hc_default KDeleted prz post eq_hc_default_wf Hpost Hwprz e c' Hf)
      as [[c [Hfc Hsubc]] Hdisj].
    destruct Hpost as [Hwfe _].
    pose proof (wf_eq_set_coherent _ e c e1 Hwfe Hfc (Hsubc e1 He1)) as Hfe1.
    pose proof (wf_eq_set_coherent _ e c e2 Hwfe Hfc (Hsubc e2 He2)) as Hfe2.
    rewrite <- (Hframe_post e1 prz (ex_intro _ c Hfe1) (Hdisj e1 He1) Hpost_agree).
    rewrite <- (Hframe_post e2 prz (ex_intro _ c Hfe2) (Hdisj e2 He2) Hpost_agree).
    exact (Hgpost e c Hfc e1 e2 (Hsubc e1 He1) (Hsubc e2 He2)). }
  assert (Hkill_pre : gamma_eq_set (eds_eqs (eqd_kill_zone_hc eq_hc_default KDeleted mrev pre)) st_final).
  { intros e c' Hf e1 e2 He1 He2.
    destruct (eqd_kill_zone_hc_survive_spec eq_hc_default KDeleted mrev pre eq_hc_default_wf Hpre Hwmrev e c' Hf)
      as [[c [Hfc Hsubc]] Hdisj].
    destruct Hpre as [Hwfe _].
    pose proof (wf_eq_set_coherent _ e c e1 Hwfe Hfc (Hsubc e1 He1)) as Hfe1.
    pose proof (wf_eq_set_coherent _ e c e2 Hwfe Hfc (Hsubc e2 He2)) as Hfe2.
    rewrite <- (Hframe_pre e1 mrev (ex_intro _ c Hfe1) (Hdisj e1 He1) Hpre_agree).
    rewrite <- (Hframe_pre e2 mrev (ex_intro _ c Hfe2) (Hdisj e2 He2) Hpre_agree).
    exact (Hgpre e c Hfc e1 e2 (Hsubc e1 He1) (Hsubc e2 He2)). }
  pose proof (proj1 (eqd_kill_zone_hc_wf eq_hc_default KDeleted prz post eq_hc_default_wf Hpost Hwprz)) as Hwf_kp.
  pose proof (proj1 (eqd_kill_zone_hc_wf eq_hc_default KDeleted mrev pre eq_hc_default_wf Hpre Hwmrev)) as Hwf_kr.
  destruct mode; simpl; [exact Hkill_post | |];
    unfold eqd_concat_hc; simpl eds_modified; simpl eds_eqs;
    (destruct (eqs_is_empty _);
     [destruct (eqs_is_empty _); simpl; [exact (eqs_empty_sound st_final) | exact Hkill_post]
     | simpl; exact (eqs_union_hc_sound eq_hc_default _ _ st_final eq_hc_default_wf Hwf_kr Hwf_kp Hkill_pre Hkill_post)]).
Qed.

(** Concrete witness for GH #181 ([new_rec_substitution.c]):
    - base 1 = formal [a] (address-taken, renamed to copy base 3)
    - base 2 = formal [b] (withdrawn, not modified)
    - caller [pre] has [{a = b}] with [a = 1, b = 1];
    - callee writes [*p = 99] into copy base 3, so [eds_modified post] has
      base 3 only;
    - on return [st_final] has [a = 99, b = 1];
    - upstream ignores [subst = [(3, 1)]] and preserves [{a = b}], unsoundly
      asserting [99 = 1]. *)
Definition w7_a : sym_expr := ELVar 1 (TyInt 32 true) false.
Definition w7_b : sym_expr := ELVar 2 (TyInt 32 true) false.
Definition w7_z_a : zone := z_inject 1 (IItvList [(0, 31)]).
Definition w7_z_b : zone := z_inject 2 (IItvList [(0, 31)]).
Definition w7_z_copy : zone := z_inject 3 (IItvList [(0, 31)]).
Definition w7_dm : dep_map := dep_add w7_a w7_z_a (dep_add w7_b w7_z_b dep_empty).
Definition w7_pre : eq_domain_state :=
  state_make (eqs_unite w7_a w7_b eqs_empty) w7_dm z_bottom.
Definition w7_post : eq_domain_state :=
  state_make eqs_empty dep_empty w7_z_copy.

Definition w7_st_pre : cstate :=
  fun b ofs =>
    if (b =? 1) && (ofs =? 0) then Some (CVInt 1 32 true)
    else if (b =? 2) && (ofs =? 0) then Some (CVInt 1 32 true)
    else None.

Definition w7_st_callee_in : cstate :=
  fun b ofs =>
    if (b =? 3) && (ofs =? 0) then Some (CVInt 1 32 true)
    else None.

Definition w7_st_callee_out : cstate :=
  fun b ofs =>
    if (b =? 3) && (ofs =? 0) then Some (CVInt 99 32 true)
    else None.

Definition w7_st_final : cstate :=
  fun b ofs =>
    if (b =? 1) && (ofs =? 0) then Some (CVInt 99 32 true)
    else if (b =? 2) && (ofs =? 0) then Some (CVInt 1 32 true)
    else None.

Theorem refute_recursive_subst_finalize :
  ~ finalize_recursive_call_sound_spec eqd_finalize_recursive_call_upstream.
Proof.
  intro Hspec.
  assert (Hwza : wf_zone w7_z_a).
  { apply z_inject_wf; [lia |]. split; [discriminate | simpl; split; [lia | exact I]]. }
  assert (Hwzb : wf_zone w7_z_b).
  { apply z_inject_wf; [lia |]. split; [discriminate | simpl; split; [lia | exact I]]. }
  assert (Hwzc : wf_zone w7_z_copy).
  { apply z_inject_wf; [lia |]. split; [discriminate | simpl; split; [lia | exact I]]. }
  assert (Hwe7 : wf_eq_set (eqs_unite w7_a w7_b eqs_empty))
    by exact (eqs_unite_wf w7_a w7_b eqs_empty eqs_empty_wf).
  assert (Hwf_pre : wf_eq_domain_state w7_pre).
  { split; [exact Hwe7 |].
    split; [apply dep_add_wf; [exact Hwza | apply dep_add_wf; [exact Hwzb | exact dep_empty_wf]] |].
    split; [exact z_bottom_wf | exact (rev_build_hc_wf eq_hc_default _ _ eq_hc_default_wf Hwe7)]. }
  assert (Hwf_post : wf_eq_domain_state w7_post).
  { split; [exact eqs_empty_wf | split; [exact dep_empty_wf | split; [exact Hwzc | exact (rev_empty_wf _)]]]. }
  assert (Hgs_pre : gamma_eq_set (eds_eqs w7_pre) w7_st_pre).
  { apply eqs_unite_sound; [exact eqs_empty_wf | reflexivity | exact (eqs_empty_sound w7_st_pre)]. }
  assert (Hframe_pre : forall e zw,
    (exists c, eqs_find e (eds_eqs w7_pre) = Some c) ->
    zones_disjoint (expr_deps (eds_deps w7_pre) e) zw ->
    cstate_agree_outside zw w7_st_pre w7_st_final ->
    eval_sym_expr w7_st_pre e = eval_sym_expr w7_st_final e).
  { intros e zw [c Hfc] Hdisj Hag.
    destruct (eqs_unite_empty_find_inv w7_a w7_b e c Hfc) as [He | He]; subst e.
    - simpl. apply Hag. intro Hz. apply (Hdisj 1 0); [| exact Hz].
      simpl. exists (IItvList [(0, 31)]). split; [reflexivity | simpl; left; lia].
    - reflexivity. }
  assert (Hframe_post : forall e zw,
    (exists c, eqs_find e (eds_eqs w7_post) = Some c) ->
    zones_disjoint (expr_deps (eds_deps w7_post) e) zw ->
    cstate_agree_outside zw w7_st_callee_out w7_st_final ->
    eval_sym_expr w7_st_callee_out e = eval_sym_expr w7_st_final e).
  { intros e zw [c Hfc]. unfold w7_post, state_make, eqs_find, eqs_empty in Hfc.
    simpl in Hfc. discriminate. }
  assert (Hcallee : cstate_agree_outside (eds_modified w7_post) w7_st_callee_in w7_st_callee_out).
  { intros b p Hn. unfold w7_st_callee_in, w7_st_callee_out.
    destruct (Z.eqb_spec b 3) as [Eb | Eb]; [destruct (Z.eqb_spec p 0) as [Ep | Ep] |];
      simpl; try reflexivity.
    subst b p. exfalso. apply Hn. simpl.
    exists (IItvList [(0, 31)]). split; [reflexivity | simpl; left; lia]. }
  assert (Hsub : Forall (fun p => 0 <= fst p /\ 0 <= snd p) [(3, 1)]).
  { constructor; [simpl; lia | constructor]. }
  assert (Hw : Forall (fun w => 0 <= w) [2]).
  { constructor; [lia | constructor]. }
  pose proof (Hspec CallISFormals [(3, 1)] [2] w7_pre w7_post
                w7_st_pre w7_st_callee_in w7_st_callee_out w7_st_final
                Hwf_pre Hwf_post Hgs_pre (eqs_empty_sound w7_st_callee_out)
                Hframe_pre Hframe_post Hcallee Hsub Hw) as Hbad.
  assert (Hrun : gamma_eq_set (eds_eqs (eqd_finalize_recursive_call_upstream CallISFormals [(3, 1)] [2] w7_pre w7_post)) w7_st_final).
  { apply Hbad.
    - intros c o p Hin. simpl in Hin. destruct Hin as [Heq | []]. inversion Heq; subst.
      unfold w7_st_callee_in, w7_st_pre. destruct (Z.eqb_spec p 0); reflexivity.
    - intros b p Hnf Hns Hnw. simpl in Hnf, Hns, Hnw.
      unfold w7_st_callee_in, w7_st_pre.
      destruct (Z.eqb_spec b 3); [exfalso; apply Hnf; left; congruence |].
      destruct (Z.eqb_spec b 1); [exfalso; apply Hns; left; congruence |].
      destruct (Z.eqb_spec b 2); [exfalso; apply Hnw; left; congruence |].
      reflexivity.
    - intros c o p Hin. simpl in Hin. destruct Hin as [Heq | []]. inversion Heq; subst.
      unfold w7_st_final, w7_st_callee_out. destruct (Z.eqb_spec p 0); reflexivity.
    - intros w p Hin _. simpl in Hin. destruct Hin as [Heq | []]; subst w.
      unfold w7_st_final, w7_st_pre. destruct (Z.eqb_spec p 0); reflexivity.
    - intros b p Hnf Hns Hnw. simpl in Hnf, Hns, Hnw.
      unfold w7_st_final, w7_st_callee_out.
      destruct (Z.eqb_spec b 3); [exfalso; apply Hnf; left; congruence |].
      destruct (Z.eqb_spec b 1); [exfalso; apply Hns; left; congruence |].
      destruct (Z.eqb_spec b 2); [exfalso; apply Hnw; left; congruence |].
      reflexivity. }
  assert (Hfind : eqs_find w7_a (eds_eqs (eqd_finalize_recursive_call_upstream CallISFormals [(3, 1)] [2] w7_pre w7_post)) = Some [w7_a; w7_b])
    by reflexivity.
  pose proof (Hrun w7_a [w7_a; w7_b] Hfind w7_a w7_b
                (or_introl eq_refl) (or_intror (or_introl eq_refl))) as Heq.
  simpl in Heq. discriminate.
Qed.

(** Companion witness: even when BOTH [a] and [b] are address-taken
    ([withdrawal = []], [subst = [(3, 1); (4, 2)]]), verified
    [eqd_finalize_recursive_call] kills [{a = b}] across all modes, whereas
    [eqd_finalize_recursive_call_upstream] preserves the stale class. *)
Theorem companion_recursive_subst_finalize_both_addr_taken :
  eqs_contains w7_a
    (eds_eqs (eqd_finalize_recursive_call_upstream CallISFormals [(3, 1); (4, 2)] [] w7_pre w7_post)) = true /\
  eqs_contains w7_a
    (eds_eqs (eqd_finalize_recursive_call CallISFormals [(3, 1); (4, 2)] [] w7_pre w7_post)) = false /\
  eqs_contains w7_a
    (eds_eqs (eqd_finalize_recursive_call CallISEmpty [(3, 1); (4, 2)] [] w7_pre w7_post)) = false.
Proof.
  repeat split; reflexivity.
Qed.
