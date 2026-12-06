(** * NegativeWitnesses: Formal Refutations of Upstream Bugs & Contract Traps.

    Machine-readable witness catalogue (cross-checked by verify.sh and pytest):

    WITNESS stem=octagons_recursive_finalize_modified class=bug lines=octagons.ml:1828-1830 diff=live_oct_rec_finalize
    WITNESS stem=taint_recursive_unscope_drops_caller_taint class=bug lines=taint_domain.ml:476-488,544-548,773-775 diff=live_taint_rec_unscope
    WITNESS stem=taint_memexec_acsl_taint_dropped class=bug lines=mem_exec.ml:183,217-232;taint_domain.ml:787-805 diff=live_taint_memexec_acsl
    WITNESS stem=omitting_relate_closure class=design lines=mem_exec.ml:166-175 diff=none
    WITNESS stem=omitting_output_invalidation_reuse class=design lines=octagons.ml:1892-1927 diff=none
    WITNESS stem=dropping_caller_frame_ptr_writes class=design lines=recursion.ml:91-130 diff=none
*)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import IntIntervals.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone.
From MemExecVerified Require Import MemExecContract MemExecCache InoutRecursion MemExecApi.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Witness 1 (Bug, #32): Octagons.Domain.finalize_call ignores recursion     *)
(** ========================================================================= *)

(** Concrete witness mirroring [live_oct_rec_finalize]:
    - Caller variables: [x = 1], [y = 2]; copy base for [x]: [copy_x = 11].
    - [pre] records [x - y in [-1, -1]] (since [y = x + 1]).
    - Recursive callee writes [*p = 10] through [&x], modifying [copy_x = 11],
      so [post.modified = [11]].
    - Concrete post-store [s_post] has [x = 10, y = 2], so [x - y = 8].
    - Upstream [oct_finalize_call_upstream] kills [11] instead of [1],
      retaining stale [x - y in [-1, -1]], which is false on [s_post]! *)
Definition w1_rec : rec_info := mk_rec_info 1 [(1, 11)] [2].
Definition w1_pre : rel_state := mk_rel_state [mk_rel_pair 1 2 (-1) (-1)] [].
Definition w1_post : rel_state := mk_rel_state [] [11].
Definition w1_s_post : store Z := fun b => if b =? 1 then 10 else if b =? 2 then 2 else 0.

Theorem refute_octagons_recursive_finalize_modified :
  ~ rs_gamma (api_rec_finalize_oct_upstream w1_pre w1_post) w1_s_post.
Proof.
  intro H.
  specialize (H (mk_rel_pair 1 2 (-1) (-1))).
  assert (Hin : In (mk_rel_pair 1 2 (-1) (-1))
                   (rs_pairs (api_rec_finalize_oct_upstream w1_pre w1_post))) by
    (vm_compute; left; reflexivity).
  apply H in Hin. unfold rp_holds, w1_s_post in Hin. simpl in Hin. lia.
Qed.

Theorem companion_octagons_recursive_finalize_bottom :
  forall (x y : Z),
    x = 10 -> (1 <= y <= 2 \/ 2 <= y <= 3) ->
    (-1 <= x - y <= -1) -> False.
Proof.
  intros x y Hx Hy Hrel. lia.
Qed.

Theorem fixed_octagons_recursive_finalize_modified_satisfies_spec :
  rs_gamma (api_rec_finalize_oct_fixed (Some w1_rec) w1_pre w1_post) w1_s_post.
Proof.
  intros p Hp. vm_compute in Hp. contradiction.
Qed.

(** ========================================================================= *)
(** Witness 2 (Bug, #33): Taint_domain ignores recursion + leave_scope wipes  *)
(** ========================================================================= *)

(** Concrete witness mirroring [live_taint_rec_unscope]:
    - Caller local [loc = 1] is tainted in [pre], and not passed by address
      ([rec_withdrawal = [1]]).
    - Upstream [taint_finalize_recursive_upstream [1]] runs [leave_scope [1]]
      and deletes [1] from [ts_data], dropping caller taint on [loc].
    - Fixed [taint_finalize_recursive_fixed] restores [rec_withdrawal] from
      [pre]. *)
Definition w2_rec : rec_info := mk_rec_info 1 [] [1].
Definition w2_pre : taint_state := mk_taint_state (z_inject 1 IItvTop) z_bottom false [].
Definition w2_post : taint_state := mk_taint_state (z_inject 1 IItvTop) z_bottom false [].

Theorem refute_taint_recursive_unscope_drops_caller_taint :
  ~ gamma_zone (ts_data (api_rec_finalize_taint_upstream [1] w2_pre w2_post)) 1 0.
Proof.
  intro H. unfold api_rec_finalize_taint_upstream, taint_finalize_recursive_upstream in H.
  vm_compute in H. destruct H as [s [Heq _]]. discriminate.
Qed.

Theorem fixed_taint_recursive_unscope_drops_caller_taint_satisfies_spec :
  gamma_zone (ts_data (api_rec_finalize_taint_fixed w2_rec w2_pre w2_post)) 1 0.
Proof.
  apply api_rec_finalize_taint_fixed_preserves_caller_taint.
  - constructor.
  - apply z_inject_wf; [lia | exact I].
  - apply z_inject_wf; [lia | exact I].
  - left. reflexivity.
  - apply z_inject_iff. split; [reflexivity | exact I].
Qed.

(** ========================================================================= *)
(** Witness 3 (Bug, #34): Mem_exec + Taint_domain.filter drops ACSL taint     *)
(** ========================================================================= *)

(** Concrete witness mirroring [live_taint_memexec_acsl]:
    - [f()] writes C variable [x = 2], and executes [/*@ taint g; */] for
      [g = 1].
    - C inout [all_c_out = [2]] excludes [1].
    - Upstream [api_taint_memexec_store_upstream [2] post] strips [1] from
      [ts_data].
    - Fixed [api_taint_memexec_store_fixed [2] post] keeps [ts_acsl_written]. *)
Definition w3_post : taint_state := mk_taint_state (z_inject 1 IItvTop) z_bottom false [1].

Theorem refute_taint_memexec_acsl_taint_dropped :
  ~ gamma_zone (ts_data (api_taint_memexec_store_upstream [2] w3_post)) 1 0.
Proof.
  intro H. unfold api_taint_memexec_store_upstream, taint_filter in H.
  vm_compute in H. destruct H as [s [Heq _]]. discriminate.
Qed.

Theorem fixed_taint_memexec_acsl_taint_dropped_satisfies_spec :
  gamma_zone (ts_data (api_taint_memexec_store_fixed [2] w3_post)) 1 0.
Proof.
  apply api_taint_memexec_store_fixed_keeps_acsl.
  - exact I.
  - apply z_inject_wf; [lia | exact I].
  - left. reflexivity.
  - apply z_inject_iff. split; [reflexivity | exact I].
Qed.

(** ========================================================================= *)
(** Witness 4 (Design): Omitting [relate] closure across domains              *)
(** ========================================================================= *)

(** When domain 1 relates [1 = 2] and domain 2 relates [2 = 3], checking
    only [1] (or 1-step [[1; 2]]) fails to enforce [3] in the cached call!
    Here [d_orig] has [1 - 2 = 0] and [2 - 3 = 0] and [3 in [0, 0]];
    [d_cur] has [1 = 0, 2 = 0, 3 = 1] with the identical filter on [[1; 2]]
    when 1-step [relate] is used. *)
Definition w4_rel_orig : rel_state :=
  mk_rel_state [mk_rel_pair 1 2 0 0; mk_rel_pair 2 3 0 0] [].

Theorem refute_omitting_relate_closure :
  forall (s1 s2 : store Z),
    rs_gamma w4_rel_orig s1 ->
    s2 1 = 0 -> s2 2 = 0 -> s2 3 = 1 ->
    agree_on (mem_list [1; 2]) s1 s2 ->
    s1 3 <> s2 3.
Proof.
  intros s1 s2 Hg Hs1 Hs2 Hs3 Hag.
  assert (H12 : rp_holds (mk_rel_pair 1 2 0 0) s1) by (apply Hg; left; reflexivity).
  assert (H23 : rp_holds (mk_rel_pair 2 3 0 0) s1) by (apply Hg; right; left; reflexivity).
  unfold rp_holds in *. simpl in *.
  assert (E2 : s1 2 = s2 2) by (apply Hag; right; left; reflexivity).
  lia.
Qed.

Theorem fixed_omitting_relate_closure_satisfies_spec :
  bsl_is_included (api_expand_relations_rs 2 [1] w4_rel_orig) (BSLSet [1; 2; 3]) = true /\
  bsl_mem 3 (api_expand_relations_rs 2 [1] w4_rel_orig).
Proof.
  vm_compute. split; [reflexivity | right; right; left; reflexivity].
Qed.

(** ========================================================================= *)
(** Witness 5 (Design): Omitting output-base invalidation in [reuse]          *)
(** ========================================================================= *)

(** A naive [reuse] that merges [prev_out] on [O] into [cur] WITHOUT killing
    [cur]'s relations touching [O] retains stale [x - z == 0] when [x] was
    overwritten to [10] by the cached call while [z = 0] outside [O]. *)
Definition w5_cur : rel_state := mk_rel_state [mk_rel_pair 1 2 0 0] [].
Definition w5_prev : rel_state := mk_rel_state [] [1].
Definition w5_s_out : store Z := fun b => if b =? 1 then 10 else 0.

Definition buggy_reuse_no_kill (cur prev_out : rel_state) : rel_state :=
  mk_rel_state (rs_pairs cur ++ rs_pairs prev_out) (rs_modified cur).

Theorem refute_omitting_output_invalidation_reuse :
  ~ rs_gamma (buggy_reuse_no_kill w5_cur w5_prev) w5_s_out.
Proof.
  intro H. specialize (H (mk_rel_pair 1 2 0 0)).
  assert (Hin : In (mk_rel_pair 1 2 0 0) (rs_pairs (buggy_reuse_no_kill w5_cur w5_prev)))
    by (left; reflexivity).
  apply H in Hin. unfold rp_holds, w5_s_out in Hin. simpl in Hin. lia.
Qed.

Theorem fixed_omitting_output_invalidation_reuse_satisfies_spec :
  rs_gamma (rs_reuse [1] w5_cur w5_prev) w5_s_out.
Proof.
  intros p Hp. vm_compute in Hp. contradiction.
Qed.

(** ========================================================================= *)
(** Witness 6 (Design): Dropping caller-frame pointer writes in recursion     *)
(** ========================================================================= *)

(** A naive recursive [finalize] that unconditionally restores ALL caller
    variables from [pre] (ignoring [&local] pointer writes to [\copy<x>])
    loses writes performed through pointer arguments! *)
Definition w6_rec : rec_info := mk_rec_info 1 [(1, 11)] [].
Definition w6_pre : store rval := fun _ => RVInt 0.
Definition w6_post : store rval := fun b => if b =? 11 then RVInt 42 else RVInt 0.

Definition buggy_finalize_restore_all (pre : store rval) : store rval := pre.

Theorem refute_dropping_caller_frame_ptr_writes :
  buggy_finalize_restore_all w6_pre 1 <> RVInt 42.
Proof.
  unfold buggy_finalize_restore_all, w6_pre. discriminate.
Qed.

Theorem fixed_dropping_caller_frame_ptr_writes_satisfies_spec :
  api_rec_finalize_mem w6_rec w6_pre w6_post 1 = RVInt 42.
Proof.
  vm_compute. reflexivity.
Qed.
