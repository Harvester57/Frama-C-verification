(** * NegativeWitnesses: refutations of the Frama-C CIL transformation defects

    For every defect confirmed live on Frama-C 35.0~~dev (git 438c6df4c2)
    by [../diff/run_diff.sh] (class [bug]) this file proves a pair:
    - [refute_buggy_<stem>]: the faithful upstream model violates the
      specification (stated as a negation), on a concrete witness that
      mirrors the live reproducer of [../diff/live/bug_<stem>.c];
    - [fixed_<stem>_satisfies_spec]: the verified model satisfies it.

    Catalogue (one line per defect; parsed by verify.sh gate 6):

    WITNESS stem=cond_assign_tresult class=bug lines=src/kernel/internals/typing/cabs2cil.ml:6214,7342-7365,5472-5490 diff=bug_cond_assign_tresult
    WITNESS stem=bool_call_collapse class=bug lines=src/kernel/internals/typing/cabs2cil.ml:3366-3378,7105-7113 diff=bug_bool_call_collapse
    WITNESS stem=simplify_cfg_default class=bug lines=src/kernel/internals/typing/cfg.ml:547-551,559-590 diff=bug_simplify_cfg_default
    WITNESS stem=ulevel_residual_loopentry class=bug lines=src/kernel/internals/typing/unfold_loops.ml:259-272,645-648 diff=bug_ulevel_residual_loopentry
    WITNESS stem=inline_pre_label class=bug lines=src/kernel/services/ast_transformations/inline.ml:56-158 diff=bug_inline_pre_label
    WITNESS stem=special_float_negated_requires class=bug lines=src/kernel/services/ast_transformations/contract_special_float.ml:42-49,93-102 diff=bug_special_float_negated_requires
    WITNESS stem=special_float_merge_assigns class=bug lines=src/kernel/services/ast_transformations/contract_special_float.ml:80-88 diff=bug_special_float_merge_assigns
    WITNESS stem=ulevel_invariant_residual_only class=bug lines=src/kernel/internals/typing/unfold_loops.ml:603-609 diff=bug_ulevel_invariant_residual_only
    WITNESS stem=ulevel_copy_name_capture class=bug lines=src/kernel/internals/typing/unfold_loops.ml:87-100 diff=bug_ulevel_copy_name_capture
    WITNESS stem=ulevel_goto_loop_label class=bug lines=src/kernel/internals/typing/unfold_loops.ml:376,529-552,653-657 diff=bug_ulevel_goto_loop_label
    WITNESS stem=inline_requires_dropped class=bug lines=src/kernel/services/ast_transformations/inline.ml:113-116 diff=bug_inline_requires_dropped

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From CilTransformVerified Require Import CtTypes CtLang CtLower CtSwitch CtUnrollAnnot CtInline CtSpecialFloat.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Assignment lowering (cabs2cil.ml)                                          *)
(* ========================================================================= *)

Definition lower_spec (lowf : (ident -> ikind) -> (ikind -> ident) -> ident -> list cop -> rhs -> stmt) : Prop :=
  forall tenv oracle tmp r x st st',
    ~ is_tmp tmp x -> calls_wt tenv oracle tmp r ->
    asg_src tenv oracle x r st = Some st' ->
    exists n st'', exec tenv oracle n (lowf tenv tmp x [] r) st = Some (ONormal, st'') /\
                   st_mem st'' x 0 = st_mem st' x 0.

Lemma low_spec_ok : lower_spec low.
Proof.
  intros tenv oracle tmp r x st st' Nx W H.
  destruct (asg_sound tenv oracle tmp r x st st' Nx W H) as (n & s2 & X & _ & M).
  exists n, s2; split; auto.
Qed.

Definition tmp1000 (k : ikind) : ident := 1000.
Definition st0 : state := mkState (fun _ _ => 0) [].

Lemma not_tmp1 : ~ is_tmp tmp1000 1.
Proof. intros [k E]; unfold tmp1000 in E; discriminate. Qed.

(** [long long x; x = c ? -1 : 0u;] (#243). *)
Definition tenv_cond (y : ident) : ikind := if Z.eqb y 1 then KLong else KInt.
Definition rhs_cond : rhs := RCond (PConst 1 KInt) (RPure (PConst (-1) KInt)) (RPure (PConst 0 KUInt)).

Theorem fixed_cond_assign_tresult_satisfies_spec : lower_spec low.
Proof. exact low_spec_ok. Qed.

Theorem refute_buggy_cond_assign_tresult : ~ lower_spec low_up.
Proof.
  intro S.
  destruct (S tenv_cond (fun _ _ _ => 0) tmp1000 rhs_cond 1 st0
               (mkState (upd (fun _ _ => 0) 1 0 4294967295) []) not_tmp1 (conj I I) eq_refl)
    as (n & s2 & X & M).
  destruct n as [|[|n]]; simpl in X; try discriminate.
  change (wrap_s 32 1) with 1 in X; change (wrap_s 32 0) with 0 in X; change (wrap_s 32 (-1)) with (-1) in X.
  simpl in X; inversion X; subst; simpl in M. rewrite !upd_same in M. vm_compute in M. discriminate.
Qed.

Theorem companion_cond_assign_tresult_values :
  asg_src tenv_cond (fun _ _ _ => 0) 1 rhs_cond st0 = Some (mkState (upd (fun _ _ => 0) 1 0 4294967295) []) /\
  exec tenv_cond (fun _ _ _ => 0) 2 (low_up tenv_cond tmp1000 1 [] rhs_cond) st0 =
    Some (ONormal, mkState (upd (fun _ _ => 0) 1 0 (-1)) []).
Proof. split; reflexivity. Qed.

(** [_Bool b1; b1 = g();] with [unsigned char g(void) { return 2; }] (#244). *)
Definition tenv_bool (y : ident) : ikind := if Z.eqb y 1 then KBool else KUChar.
Definition rhs_bool : rhs := RCall 7 [] KUChar.

Theorem fixed_bool_call_collapse_satisfies_spec : lower_spec low.
Proof. exact low_spec_ok. Qed.

Theorem refute_buggy_bool_call_collapse : ~ lower_spec low_up.
Proof.
  intro S.
  assert (W : calls_wt tenv_bool (fun _ _ _ => 2) tmp1000 rhs_bool).
  { split; [reflexivity|intros; reflexivity]. }
  destruct (S tenv_bool (fun _ _ _ => 2) tmp1000 rhs_bool 1 st0
               (mkState (upd (fun _ _ => 0) 1 0 1) [(7, [])]) not_tmp1 W eq_refl)
    as (n & s2 & X & M).
  destruct n as [|n]; simpl in X; try discriminate.
  inversion X; subst; simpl in M. rewrite !upd_same in M. discriminate.
Qed.

Theorem companion_bool_call_collapse_values :
  collapse_up KBool KUChar = true /\ collapse_ok KBool KUChar = false.
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* -simplify-cfg switch dispatch (cfg.ml)                                    *)
(* ========================================================================= *)

Definition switch_spec (f : list (list slabel) -> Z -> option nat) : Prop :=
  forall items v, one_default items -> sw_spec items v (f items v).

Definition items_default : list (list slabel) := [[LCase 1; LDefault]; [LCase 2]].

Theorem fixed_simplify_cfg_default_satisfies_spec : switch_spec dispatch_fixed.
Proof. intros items v OD; apply dispatch_sound; exact OD. Qed.

Theorem refute_buggy_simplify_cfg_default : ~ switch_spec dispatch_upstream.
Proof.
  intro S.
  assert (OD : one_default items_default).
  { intros i j Li Lj Di Dj. destruct i as [|[|i]]; destruct j as [|[|j]]; simpl in *; auto;
      try discriminate; lia. }
  destruct (S items_default 2 OD) as [A _].
  destruct A as (i & E & Li & Ci).
  - exists 1%nat; split; [simpl; lia|reflexivity].
  - vm_compute in E; inversion E; subst; vm_compute in Ci; discriminate.
Qed.

Theorem companion_simplify_cfg_default_values :
  dispatch_upstream items_default 2 = Some 0%nat /\ dispatch_fixed items_default 2 = Some 1%nat.
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* -ulevel annotations, names and labels (unfold_loops.ml)                   *)
(* ========================================================================= *)

Definition loopentry_spec (entry : (nat -> Z) -> nat -> nat -> Z) : Prop :=
  forall P trace n len, CtUnrollAnnot.obligations entry P trace n len = original_obligations P trace len.

Definition ann_entry2 : ann := fun e c => (c <? 2) || (e =? 2).
Definition trace_id : nat -> Z := Z.of_nat.

Theorem fixed_ulevel_residual_loopentry_satisfies_spec : loopentry_spec entry_fixed.
Proof. intros P trace n len; apply loopentry_sound. Qed.

Theorem refute_buggy_ulevel_residual_loopentry : ~ loopentry_spec entry_upstream.
Proof. intro S; pose proof (S ann_entry2 trace_id 2%nat 10%nat) as E; vm_compute in E; discriminate. Qed.

Definition invariant_spec (f : (Z -> bool) -> (nat -> Z) -> nat -> nat -> bool) : Prop :=
  forall I trace n len, f I trace n len = true <-> inv_holds I trace len.

Theorem fixed_ulevel_invariant_residual_only_satisfies_spec : invariant_spec inv_obligations_fixed.
Proof. intros I trace n len; apply invariant_sound. Qed.

Theorem refute_buggy_ulevel_invariant_residual_only : ~ invariant_spec inv_obligations_upstream.
Proof.
  intro S. destruct (S (fun x => 2 <=? x) trace_id 2%nat 10%nat) as [A _].
  assert (H : inv_obligations_upstream (fun x => 2 <=? x) trace_id 2 10 = true) by reflexivity.
  pose proof (A H 0%nat ltac:(lia)) as Q; vm_compute in Q; discriminate.
Qed.

Definition copy_name_spec (f : list name -> Z -> Z -> name) : Prop :=
  forall scope base k, ~ In (f scope base k) scope.

Theorem fixed_ulevel_copy_name_capture_satisfies_spec : copy_name_spec copy_name_fixed.
Proof. intros scope base k; apply copy_name_fresh. Qed.

Theorem refute_buggy_ulevel_copy_name_capture : ~ copy_name_spec copy_name_upstream.
Proof. intro S; apply (S [(7, Some 4)] 7 4); left; reflexivity. Qed.

Definition retarget_spec (f : lab_state -> Z -> Z -> list Z -> lab_state) : Prop :=
  forall s lid bid copies,
    lid <> bid -> labels_of_id s lid <> [] ->
    (forall t, In t (ls_gotos s ++ copies) -> t <> bid /\ labels_of_id s t <> []) ->
    retarget_preserves s copies (f s lid bid copies).

Theorem fixed_ulevel_goto_loop_label_satisfies_spec : retarget_spec retarget_fixed.
Proof. intros s lid bid copies; apply retarget_labelled. Qed.

Theorem refute_buggy_ulevel_goto_loop_label : ~ retarget_spec retarget_upstream.
Proof.
  intro S.
  assert (H : retarget_preserves (mkLab [(1, [5])] []) [1] (retarget_upstream (mkLab [(1, [5])] []) 1 2 [1])).
  { apply S; [discriminate|simpl; discriminate|].
    intros t I; simpl in I; destruct I as [<-|[]]; split; [discriminate|simpl; discriminate]. }
  destruct H as [Hl _]. apply (Hl 1); [simpl; auto|reflexivity].
Qed.

(* ========================================================================= *)
(* -inline-calls (inline.ml)                                                 *)
(* ========================================================================= *)

Definition inline_spec (f : Z -> apred -> apred) : Prop :=
  forall p cpre site here L others, ~ In L (labs_p p) ->
    eval_p (caller_env cpre site here L others) (f L p) = eval_p (callee_env site here others) p.

(** [int g; void f(void) { assert \at(g, Pre) == 0; }] called with
    [g == 5] from a caller entered with [g == 0] (#247). *)
Definition pre_assert : apred := AEq (TAt 1 APre) (TConst 0).

Theorem fixed_inline_pre_label_satisfies_spec : inline_spec inline_fixed.
Proof. intros p cpre site here L others F; apply inline_pre_sound; exact F. Qed.

Theorem refute_buggy_inline_pre_label : ~ inline_spec inline_upstream.
Proof.
  intro S.
  pose proof (S pre_assert (fun _ => 0) (fun _ => 5) (fun _ => 6) 9 (fun _ _ => 0) ltac:(simpl; tauto)) as E.
  vm_compute in E; discriminate.
Qed.

Definition inline_req_spec (f : Z -> list apred -> list apred) : Prop :=
  forall reqs cpre site L others, (forall p, In p reqs -> ~ In L (labs_p p)) ->
    obligations (caller_env cpre site site L others) (f L reqs) =
    forallb (eval_p (callee_env site site others)) reqs.

(** [requires d != 0] of [dv] called as [dv(7, 0)] (#253). *)
Definition req_d : apred := ANot (AEq (TAt 2 AHere) (TConst 0)).

Theorem fixed_inline_requires_dropped_satisfies_spec : inline_req_spec inline_req_fixed.
Proof. intros reqs cpre site L others F; apply inline_requires_sound; exact F. Qed.

Theorem refute_buggy_inline_requires_dropped : ~ inline_req_spec inline_req_upstream.
Proof.
  intro S.
  pose proof (S [req_d] (fun _ => 0) (fun _ => 0) 9 (fun _ _ => 0)
                ltac:(intros p [<-|[]]; simpl; tauto)) as E.
  vm_compute in E; discriminate.
Qed.

(* ========================================================================= *)
(* Special-float contracts (contract_special_float.ml)                       *)
(* ========================================================================= *)

Definition sf_spec_all (f : ctr -> ctr) : Prop := forall c, wf_cd c -> sf_spec c (f c).

(** [behavior nan: assumes x < 0; requires x > -10; ensures \is_NaN(\result);
     behavior ok: assumes x >= 0;] called with [x = -20] (#248). *)
Definition bhv_nan : bhv := mkB (fun x => x <? 0) [fun x => -10 <? x] true None.
Definition bhv_ok : bhv := mkB (fun x => 0 <=? x) [] false None.
Definition ctr_req : ctr := mkC [] None [bhv_nan; bhv_ok] false.

Theorem fixed_special_float_negated_requires_satisfies_spec : sf_spec_all sf_fixed.
Proof. intros c W; apply sf_fixed_sound; exact W. Qed.

Theorem refute_buggy_special_float_negated_requires : ~ sf_spec_all sf_upstream.
Proof.
  intro S.
  assert (W : wf_cd ctr_req) by (intro H; discriminate).
  destruct (S ctr_req W) as [Hpre _].
  destruct (proj1 (Hpre (-20)) eq_refl) as [P _]; vm_compute in P; discriminate.
Qed.

(** [assigns \nothing; behavior nan: assumes x < 0; ensures \is_NaN(\result);
     behavior ok: assumes x >= 0; assigns g;] complete and disjoint (#249). *)
Definition bhv_ok_g : bhv := mkB (fun x => 0 <=? x) [] false (Some [3]).
Definition bhv_nan2 : bhv := mkB (fun x => x <? 0) [] true None.
Definition ctr_assigns : ctr := mkC [] (Some []) [bhv_nan2; bhv_ok_g] true.

Lemma wf_cd_ctr_assigns : wf_cd ctr_assigns.
Proof.
  intros _ x; split.
  - destruct (Z.ltb_spec x 0) as [Hx|Hx].
    + exists bhv_nan2; split; [left; reflexivity|simpl; apply Z.ltb_lt; exact Hx].
    + exists bhv_ok_g; split; [right; left; reflexivity|simpl; apply Z.leb_le; exact Hx].
  - intros b1 b2 I1 I2 S1 S2 A1.
    destruct I1 as [<-|[<-|[]]]; simpl in S1; try discriminate.
    destruct I2 as [<-|[<-|[]]]; simpl in S2; try discriminate.
    simpl in A1; apply Z.leb_le in A1; simpl; apply Z.ltb_ge; exact A1.
Qed.

Theorem fixed_special_float_merge_assigns_satisfies_spec : sf_spec_all sf_fixed.
Proof. intros c W; apply sf_fixed_sound; exact W. Qed.

Theorem refute_buggy_special_float_merge_assigns : ~ sf_spec_all sf_upstream.
Proof.
  intro S. destruct (S ctr_assigns wf_cd_ctr_assigns) as [_ Hal].
  pose proof (Hal 1 eq_refl 3 eq_refl) as Q; vm_compute in Q; discriminate.
Qed.
