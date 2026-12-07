(** * NegativeWitnesses: formal refutations of confirmed Frama-C 34.0~beta
    [Taint_domain] soundness defects, paired with proofs that the verified
    [Taint_core] operations satisfy the very same specifications.

    WITNESS bug_taint_recursive_unscope_drops_caller_taint diff=bug_taint_recursive_unscope_drops_caller_taint
    WITNESS bug_taint_memexec_acsl_taint_dropped diff=bug_taint_memexec_acsl_taint_dropped
    WITNESS bug_taint_is_included_ignores_assume_stmts diff=bug_taint_is_included_ignores_assume_stmts
    WITNESS bug_taint_start_call_ignores_callee_fnptr diff=bug_taint_start_call_ignores_callee_fnptr
    WITNESS bug_taint_logic_assign_drops_control_and_lhs_taint diff=bug_taint_logic_assign_drops_control_and_lhs_taint
    WITNESS bug_taint_logic_assign_misclassifies_indirect_as_direct diff=bug_taint_logic_assign_misclassifies_indirect_as_direct
    WITNESS bug_taint_auto_taint_arg_only_first_byte diff=bug_taint_auto_taint_arg_only_first_byte
    WITNESS bug_taint_slevel_one_sided_branch_drops_taint diff=bug_taint_slevel_one_sided_branch_drops_taint

    Defects (all 8 confirmed live against Frama-C 34.0~beta):
      1. #33 [bug_taint_recursive_unscope_drops_caller_taint]
         (taint_domain.ml:476-488, 544-548, 773-775):
         [leave_scope] unconditionally removes [vars] on recursive exit,
         wiping taint from enclosing caller frames.
      2. #34 [bug_taint_memexec_acsl_taint_dropped]
         (mem_exec.ml:183, 217-232; taint_domain.ml:787-805):
         [Taint_domain.filter] restricts to C [Inout] bases and clears
         [assume_stmts], dropping ACSL taint on bases outside C [Inout].
      3. #43 [bug_taint_is_included_ignores_assume_stmts]
         (taint_domain.ml:232-235):
         [LatticeSingleTaint.is_included] compares only [locs_data] and
         [locs_control], ignoring [assume_stmts] and [tainted_call].
      4. #44 [bug_taint_start_call_ignores_callee_fnptr]
         (taint_domain.ml:476-488):
         [TransferSingleTaint.start_call] ignores whether the indirect callee
         function pointer is tainted when setting [tainted_call].
      5. #45 [bug_taint_logic_assign_drops_control_and_lhs_taint]
         (taint_domain.ml:708-731):
         [Domain.logic_assign_per_taint] ignores [is_in_tainted_scope] and
         LHS target address/index dependencies.
      6. #46 [bug_taint_logic_assign_misclassifies_indirect_as_direct]
         (taint_domain.ml:708-731):
         [Domain.logic_assign_per_taint] writes [loc_zone] only to [locs_data]
         even when the dependency was in [locs_control].
      7. #47 [bug_taint_auto_taint_arg_only_first_byte]
         (taint_domain.ml:506-513, 552-589):
         Under [-eva-taint-auto], [arg_to_zone] uses [sizeof_pointed] on a
         char pointer (8 bits), leaving bytes 1..N-1 of a char buffer untainted.
      8. #48 [bug_taint_slevel_one_sided_branch_drops_taint]
         (taint_domain.ml:417-436, 444-459):
         Under [-eva-slevel >= 2], keeping traces partitioned across a
         one-sided tainted branch post-dominator pops [assume_stmts] before
         joining, leaving [x] untainted after [if (secret) p = &y; *p = 42;]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone LmapBitwise.
From TaintVerified Require Import TaintTypes TaintState TaintDomain.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Common witness environment and concrete memory pairs                      *)
(** ========================================================================= *)

(** Witness environment:
    - base 0: NULL (invalid)
    - bases 1, 2, 3: 32-bit variables (bits 0..31)
    - base 4: 128-bit (16-byte) char buffer (bits 0..127)
    - all other bases: invalid. *)
Definition tenv (b : base_id) : base_info :=
  if b =? 0 then mk_base_info BKNull VInvalid false
  else if (b =? 1) || (b =? 2) || (b =? 3) then mk_base_info BKGlobal (VKnown 0 31) false
  else if b =? 4 then mk_base_info BKGlobal (VKnown 0 127) false
  else mk_base_info BKGlobal VInvalid false.

Definition z_var (b : base_id) : zone := z_inject b (IItvList [(0, 31)]).

Lemma z_var_wf : forall b, 0 <= b -> wf_zone (z_var b).
Proof.
  intros b Hb. apply z_inject_wf; [exact Hb |].
  split; [discriminate | simpl; split; [lia | exact I]].
Qed.

Lemma in_range_tenv_var : forall b p,
  (b = 1 \/ b = 2 \/ b = 3) -> 0 <= p < 32 -> in_range tenv b p.
Proof.
  intros b p [-> | [-> | ->]] Hp; exists 32; split; try reflexivity; lia.
Qed.

Lemma in_range_tenv_buf : forall p, 0 <= p < 128 -> in_range tenv 4 p.
Proof.
  intros p Hp. exists 128. split; [reflexivity | exact Hp].
Qed.

(** Concrete memory pair differing ONLY on base [target], bit 0:
    [m1 target 0 = 0], [m2 target 0 = 1], identical everywhere else. *)
Definition m_zero : base_id -> Z -> Z := fun _ _ => 0.
Definition m_diff_at (b0 p0 : Z) : base_id -> Z -> Z :=
  fun b p => if (b =? b0) && (p =? p0) then 1 else 0.

(** ========================================================================= *)
(** Defect 1 (#33): Recursive leave_scope drops caller local taint            *)
(** ========================================================================= *)

Definition w33_st : multi_taint_state :=
  MTMap [(ns_default, mk_single_taint (z_var 1) z_bottom ss_empty false)].

Theorem refute_buggy_taint_recursive_unscope_drops_caller_taint :
  ~ gamma_multi_rel tenv ns_default (mt_leave_scope_upstream [1] w33_st)
      m_zero (m_diff_at 1 0) false.
Proof.
  intros [Hmem _].
  assert (Heq : m_zero 1 0 = m_diff_at 1 0 1 0).
  { apply Hmem.
    - lia.
    - apply in_range_tenv_var; [left; reflexivity | lia].
    - simpl. intros (s & Hs & _). discriminate.
    - simpl. intros (s & Hs & _). discriminate. }
  unfold m_zero, m_diff_at in Heq. simpl in Heq. discriminate.
Qed.

Theorem fixed_taint_recursive_unscope_drops_caller_taint_satisfies_spec :
  gamma_multi_rel tenv ns_default (mt_leave_scope true [1] w33_st)
    m_zero (m_diff_at 1 0) false.
Proof.
  apply mt_leave_scope_recursive_sound.
  split; [| discriminate].
  intros b p Hb Hr Hnd _. unfold m_zero, m_diff_at.
  destruct (Z.eqb_spec b 1) as [Eb | Eb]; [destruct (Z.eqb_spec p 0) as [Ep | Ep] |];
    simpl; try reflexivity.
  subst b p. exfalso. apply Hnd.
  simpl. exists (IItvList [(0, 31)]). split; [reflexivity | simpl; left; lia].
Qed.

(** Companion witnesses for the remaining #33 recursion mechanisms:
    - address-taken caller local (copy base 3 written in callee, reverted to
      base 1 at finalize_call);
    - simultaneous swapped arguments [swap(n - 1, b, a)] where [a] (base 1)
      is tainted and [b] (base 2) is untainted;
    - withdrawn non-address-taken caller local (base 1 strongly untainted in
      callee, restored from [pre] at finalize_call). *)
Definition w33_swap_st : single_taint_state :=
  mk_single_taint (z_var 1) z_bottom ss_empty false.
Definition w33_swap_args : list (zone * deps) :=
  [(z_var 1, mk_deps (z_var 2) z_bottom);
   (z_var 2, mk_deps (z_var 1) z_bottom)].

Theorem refute_buggy_taint_recursive_args_swap_clobbers :
  ~ gamma_single_rel tenv
      (ts_start_call (fun _ _ => false) 1 z_bottom w33_swap_args w33_swap_st)
      m_zero (m_diff_at 2 0) false.
Proof.
  intros [Hmem _].
  assert (Heq : m_zero 2 0 = m_diff_at 2 0 2 0).
  { apply Hmem.
    - lia.
    - apply in_range_tenv_var; [right; left; reflexivity | lia].
    - simpl. intros (s & Hs & _). discriminate.
    - simpl. intros (s & Hs & _). discriminate. }
  unfold m_zero, m_diff_at in Heq. simpl in Heq. discriminate.
Qed.

Theorem fixed_taint_recursive_args_swap_sound :
  gamma_single_rel tenv
    (ts_start_recursive_call (fun _ _ => false) 1 z_bottom [(1, 3)] w33_swap_args w33_swap_st)
    m_zero (m_diff_at 2 0) false.
Proof.
  split; [| discriminate].
  intros b p Hb Hr Hnd _. unfold m_zero, m_diff_at.
  destruct (Z.eqb_spec b 2) as [Eb | Eb]; [destruct (Z.eqb_spec p 0) as [Ep | Ep] |];
    simpl; try reflexivity.
  subst b p. exfalso. apply Hnd.
  simpl. exists (IItvList [(0, 31)]). split; [reflexivity | simpl; left; lia].
Qed.

Theorem refute_buggy_taint_recursive_addr_taken_drops_copy :
  ~ gamma_single_rel tenv
      (ts_finalize_call ts_empty (mk_single_taint (z_var 3) z_bottom ss_empty false))
      m_zero (m_diff_at 1 0) false.
Proof.
  intros [Hmem _].
  assert (Heq : m_zero 1 0 = m_diff_at 1 0 1 0).
  { apply Hmem.
    - lia.
    - apply in_range_tenv_var; [left; reflexivity | lia].
    - simpl. intros (s & Hs & _). discriminate.
    - simpl. intros (s & Hs & _). discriminate. }
  unfold m_zero, m_diff_at in Heq. simpl in Heq. discriminate.
Qed.

Theorem fixed_taint_recursive_addr_taken_restores_copy :
  gamma_single_rel tenv
    (ts_finalize_recursive_call [(3, 1)] [2] ts_empty
       (mk_single_taint (z_var 3) z_bottom ss_empty false))
    m_zero (m_diff_at 1 0) false.
Proof.
  split; [| discriminate].
  intros b p Hb Hr Hnd _. unfold m_zero, m_diff_at.
  destruct (Z.eqb_spec b 1) as [Eb | Eb]; [destruct (Z.eqb_spec p 0) as [Ep | Ep] |];
    simpl; try reflexivity.
  subst b p. exfalso. apply Hnd.
  simpl. exists (IItvList [(0, 31)]). split; [reflexivity | simpl; left; lia].
Qed.

Theorem fixed_taint_recursive_withdrawal_restores_pre :
  gamma_single_rel tenv
    (ts_finalize_recursive_call [] [1]
       (mk_single_taint (z_var 1) z_bottom ss_empty false) ts_empty)
    m_zero (m_diff_at 1 0) false.
Proof.
  split; [| discriminate].
  intros b p Hb Hr Hnd _. unfold m_zero, m_diff_at.
  destruct (Z.eqb_spec b 1) as [Eb | Eb]; [destruct (Z.eqb_spec p 0) as [Ep | Ep] |];
    simpl; try reflexivity.
  subst b p. exfalso. apply Hnd.
  simpl. exists (IItvList [(0, 31)]). split; [reflexivity | simpl; left; lia].
Qed.

(** ========================================================================= *)
(** Defect 2 (#34): MemExec filter drops ACSL taint & assume_stmts            *)
(** ========================================================================= *)

Definition w34_st : single_taint_state :=
  mk_single_taint (z_var 1) z_bottom [10] false.

(** Filtering with C Inout bases = [2] (omitting ACSL-tainted base 1) and
    clearing [assume_stmts] loses the active control scope on [w34_st]. *)
Theorem refute_buggy_taint_memexec_acsl_taint_dropped :
  ~ gamma_single_rel tenv (ts_filter_upstream [2] w34_st) m_zero m_zero true.
Proof.
  intros [_ Hcd]. specialize (Hcd eq_refl). discriminate.
Qed.

Theorem fixed_taint_memexec_acsl_taint_dropped_satisfies_spec :
  gamma_single_rel tenv (ts_filter_memexec [2] w34_st) m_zero m_zero true.
Proof.
  split; [intros b p _ _ _ _; reflexivity | intros _; reflexivity].
Qed.

(** ========================================================================= *)
(** Defect 3 (#43): is_included ignores assume_stmts and tainted_call         *)
(** ========================================================================= *)

Definition w43_t1 : single_taint_state :=
  mk_single_taint z_bottom z_bottom [42] false.
Definition w43_t2 : single_taint_state :=
  mk_single_taint z_bottom z_bottom ss_empty false.

Theorem refute_buggy_taint_is_included_ignores_assume_stmts :
  ts_is_included_upstream w43_t1 w43_t2 = true /\
  gamma_single_rel tenv w43_t1 m_zero m_zero true /\
  ~ gamma_single_rel tenv w43_t2 m_zero m_zero true.
Proof.
  split; [reflexivity |].
  split.
  - split; [intros b p _ _ _ _; reflexivity | intros _; reflexivity].
  - intros [_ Hcd]. specialize (Hcd eq_refl). discriminate.
Qed.

Theorem fixed_taint_is_included_ignores_assume_stmts_satisfies_spec :
  ts_is_included w43_t1 w43_t2 = false /\
  (forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) cd,
     wf_single t1 -> wf_single t2 ->
     ts_is_included t1 t2 = true ->
     gamma_single_rel env t1 m1 m2 cd ->
     gamma_single_rel env t2 m1 m2 cd).
Proof.
  split; [reflexivity | exact ts_is_included_sound].
Qed.

(** ========================================================================= *)
(** Defect 4 (#44): start_call ignores tainted indirect callee fnptr          *)
(** ========================================================================= *)

Definition w44_st : single_taint_state :=
  mk_single_taint (z_var 1) z_bottom ss_empty false.
Definition postdom_none : stmt_id -> stmt_id -> bool := fun _ _ => false.

Theorem refute_buggy_taint_start_call_ignores_callee_fnptr :
  ts_tainted_call (ts_start_call_upstream postdom_none 1 [] w44_st) = false.
Proof. reflexivity. Qed.

Theorem fixed_taint_start_call_ignores_callee_fnptr_satisfies_spec :
  ts_tainted_call (ts_start_call postdom_none 1 (z_var 1) [] w44_st) = true.
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** Defect 5 (#45): logic_assign drops control-scope and LHS index taint      *)
(** ========================================================================= *)

Definition w45_pre : single_taint_state :=
  mk_single_taint (z_var 1) z_bottom [10] true.
Definition w45_cur : single_taint_state :=
  mk_single_taint (z_var 1) z_bottom [10] true.

(** Under a tainted call ([tainted_call = true]) or tainted LHS index ([z_var 1]),
    [assigns out \from clean] (base 2 from base 3) must taint base 2. *)
Theorem refute_buggy_taint_logic_assign_drops_control_and_lhs_taint :
  ~ gamma_single_rel tenv
      (ts_logic_assign_upstream [z_var 3] (z_var 2) w45_pre w45_cur)
      m_zero (m_diff_at 2 0) true.
Proof.
  intros [Hmem _].
  assert (Heq : m_zero 2 0 = m_diff_at 2 0 2 0).
  { apply Hmem.
    - lia.
    - apply in_range_tenv_var; [right; left; reflexivity | lia].
    - simpl. intros (s & Hs & _). discriminate.
    - simpl. intros (s & Hs & _). discriminate. }
  unfold m_zero, m_diff_at in Heq. simpl in Heq. discriminate.
Qed.

Theorem fixed_taint_logic_assign_drops_control_and_lhs_taint_satisfies_spec :
  gamma_single_rel tenv
    (ts_logic_assign [z_var 3] (z_var 1) (z_var 2) w45_pre w45_cur)
    m_zero (m_diff_at 2 0) true.
Proof.
  split; [| intros _; reflexivity].
  intros b p Hb Hr _ Hnc. unfold m_zero, m_diff_at.
  destruct (Z.eqb_spec b 2) as [Eb | Eb]; [destruct (Z.eqb_spec p 0) as [Ep | Ep] |];
    simpl; try reflexivity.
  subst b p. exfalso. apply Hnc.
  simpl. exists (IItvList [(0, 31)]). split; [reflexivity | simpl; left; lia].
Qed.

(** ========================================================================= *)
(** Defect 6 (#46): logic_assign misclassifies indirect taint as direct       *)
(** ========================================================================= *)

Definition w46_pre : single_taint_state :=
  mk_single_taint z_bottom (z_var 1) ss_empty false.
Definition w46_cur : single_taint_state :=
  mk_single_taint z_bottom (z_var 1) ss_empty false.

(** [assigns out \from mid] where [mid] (base 1) is ONLY indirectly tainted:
    upstream puts [out] (base 2) into [locs_data] and leaves [locs_control]
    empty for [out], so [out] is falsely reported as not indirectly tainted! *)
Theorem refute_buggy_taint_logic_assign_misclassifies_indirect_as_direct :
  z_intersects (ts_control (ts_logic_assign_upstream [z_var 1] (z_var 2) w46_pre w46_cur))
               (z_var 2) = false.
Proof. reflexivity. Qed.

Theorem fixed_taint_logic_assign_misclassifies_indirect_as_direct_satisfies_spec :
  z_intersects (ts_control (ts_logic_assign [z_var 1] z_bottom (z_var 2) w46_pre w46_cur))
               (z_var 2) = true /\
  z_intersects (ts_data (ts_logic_assign [z_var 1] z_bottom (z_var 2) w46_pre w46_cur))
               (z_var 2) = false.
Proof. split; reflexivity. Qed.

(** ========================================================================= *)
(** Defect 7 (#47): -eva-taint-auto taints only byte 0 of char * buffer       *)
(** ========================================================================= *)

(** Buffer base 4 has 16 bytes (bits 0..127); byte 1 starts at bit 8.
    Upstream [arg_to_zone] taints only bits [0..7], missing bit 8. *)
Theorem refute_buggy_taint_auto_taint_arg_only_first_byte :
  ~ gamma_single_rel tenv (ts_auto_taint_buf_upstream 4 ts_empty)
      m_zero (m_diff_at 4 8) false.
Proof.
  intros [Hmem _].
  assert (Heq : m_zero 4 8 = m_diff_at 4 8 4 8).
  { apply Hmem.
    - lia.
    - apply in_range_tenv_buf; lia.
    - simpl. intros (s & Hs & Hitv). inversion Hs; subst s. simpl in Hitv. lia.
    - simpl. intros (s & Hs & _). discriminate. }
  unfold m_zero, m_diff_at in Heq. simpl in Heq. discriminate.
Qed.

Theorem fixed_taint_auto_taint_arg_only_first_byte_satisfies_spec :
  gamma_single_rel tenv (ts_auto_taint_buf tenv 4 ts_empty)
    m_zero (m_diff_at 4 8) false.
Proof.
  split; [| discriminate].
  intros b p Hb Hr Hnd _. unfold m_zero, m_diff_at.
  destruct (Z.eqb_spec b 4) as [Eb | Eb]; [destruct (Z.eqb_spec p 8) as [Ep | Ep] |];
    simpl; try reflexivity.
  subst b p. exfalso. apply Hnd.
  eapply ts_auto_taint_buf_covers; [apply ts_empty_wf | lia | reflexivity | lia].
Qed.

(** ========================================================================= *)
(** Defect 8 (#48): -eva-slevel one-sided tainted branch drops taint on x     *)
(** ========================================================================= *)

(** Base 1 = pointer [p], base 2 = [x], base 3 = [y].
    After [if (secret) { p = &y; }]:
    - false trace [w48_st_f]: [p] untainted, active assume [10];
    - true trace [w48_st_t]: [p] control-tainted, active assume [10].
    At post-dominator statement [20] ([*p = 42]): [postdom 20 10 = true]. *)
Definition w48_postdom (cur s : stmt_id) : bool := (cur =? 20) && (s =? 10).
Definition w48_st_f : single_taint_state := mk_single_taint z_bottom z_bottom [10] false.
Definition w48_st_t : single_taint_state := mk_single_taint z_bottom (z_var 1) [10] false.
Definition w48_lv_f : lval_info := mk_lval_info (z_var 2) (z_var 1) true.
Definition w48_lv_t : lval_info := mk_lval_info (z_var 3) (z_var 1) true.
Definition w48_rhs : deps := mk_deps z_bottom z_bottom.

Theorem refute_buggy_taint_slevel_one_sided_branch_drops_taint :
  ~ gamma_single_rel tenv
      (ts_slevel_postdom_upstream w48_postdom 20 w48_lv_f w48_lv_t w48_rhs w48_st_f w48_st_t)
      (m_diff_at 2 0) m_zero false.
Proof.
  intros [Hmem _].
  assert (Heq : m_diff_at 2 0 2 0 = m_zero 2 0).
  { apply Hmem.
    - lia.
    - apply in_range_tenv_var; [right; left; reflexivity | lia].
    - simpl. intros (s & Hs & _). discriminate.
    - simpl. intros (s & Hs & _). discriminate. }
  unfold m_zero, m_diff_at in Heq. simpl in Heq. discriminate.
Qed.

Theorem fixed_taint_slevel_one_sided_branch_drops_taint_satisfies_spec :
  gamma_single_rel tenv
    (ts_slevel_postdom_fixed w48_postdom 20 w48_lv_f w48_lv_t w48_rhs w48_st_f w48_st_t)
    (m_diff_at 2 0) m_zero false.
Proof.
  split; [| discriminate].
  intros b p Hb Hr _ Hnc. unfold m_zero, m_diff_at.
  destruct (Z.eqb_spec b 2) as [Eb | Eb]; [destruct (Z.eqb_spec p 0) as [Ep | Ep] |];
    simpl; try reflexivity.
  subst b p. exfalso. apply Hnc.
  simpl. exists (IItvList [(0, 31)]). split; [reflexivity | simpl; left; lia].
Qed.
