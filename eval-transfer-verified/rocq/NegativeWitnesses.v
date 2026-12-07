(** * NegativeWitnesses: refutations of the upstream Frama-C 34.0~beta
    defects found by the live campaign, and design traps.

    Frama-C defect witnesses (one per [known_bugs] id of
    [../diff/diff_report.json]; GitHub issues #111, #112, #113):

    WITNESS bug_eq_bitfield_trunc diff=bug_eq_bitfield_trunc
    WITNESS bug_asm_written_formal diff=bug_asm_written_formal
    WITNESS bug_f2u128_overflow diff=bug_f2u128_overflow

    - [bug_eq_bitfield_trunc] ([domains/equality/equality_domain.ml]
      [assign_eq] lines 386-400, [reduce_further] lines 202-212, applied by
      [engine/evaluation.ml] [backward_eval] lines 1326-1337): after
      [s.u3 = x] on a 3-bit unsigned field, the equality domain records
      [s.u3 == x] although the stored value is [x mod 8], so the guard
      [s.u3 == 1] reduces [x] to [{1}] and drops [x = 9].
    - [bug_asm_written_formal] ([utils/backward_formals.ml]
      [written_formals] lines 27-48, [engine/transfer_stmt.ml]
      [gather_reduced_arguments] / [reduce_arguments] lines 337-374): a
      formal overwritten by an [asm] output is not in the written set, so
      the caller's actual is reduced by the formal's final value.  The
      witness runs the verified [TransferStmt.call] with that incomplete
      written set; the fixed theorem runs it with the complete one.
    - [bug_f2u128_overflow] ([engine/evaluation.ml] [truncate_float_bound]
      lines 727-745): [2^128] rounded to binary32 is [+inf] (Flocq
      [IEEE754.Binary]), whose integer conversion ([Z.of_float]) is
      undefined: the analysis crashes on [(unsigned __int128)f].

    Design traps (each is a closed theorem):
    - [trap_volatile_record_reduction]: recording a reduction on a volatile
      record (what [reduce_expr_recording] avoids, line 270) breaks the
      cache invariant: a later read of the volatile cell may hold any value.
    - [trap_narrow_cast_backward]: propagating the reduced value of a
      narrowing cast to its operand without the injectivity check of
      [BackwardEval.bwd] drops runs ([(unsigned char)x == 1] with
      [x = 257]).
    - [trap_unconverted_case]: matching a [switch] case label without the
      conversion of C99 6.8.4.2p5 drops the run of an unsigned controlling
      expression equal to [(unsigned)-1]. *)

From Stdlib Require Import ZArith List Bool Lia.
From Flocq Require Import IEEE754.Binary.
From Flocq Require IEEE754.BinarySingleNaN.
From IvalVerified Require IvalSpec IvalLattice IvalArith IvalBackward.
From EngineVerified Require EngineTypes.
From EvalTransferVerified Require Import ValuationTypes ForwardEval BackwardEval TransferStmt
  EvalTransferApi.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: bug_eq_bitfield_trunc                                          *)
(** ========================================================================= *)

(** The upstream rule: the guard value of the field is propagated to the
    right-hand side of the recorded equality. *)
Definition eqdom_upstream_reduce (w : Z) (sg : bool) (rhs : itv) (guard : Z)
  : IvalSpec.or_bottom itv :=
  IvalLattice.narrow rhs (singleton guard).

(** The fixed rule: the equality [field == rhs] holds only when the
    right-hand side fits in the field. *)
Definition eqdom_fixed_reduce (w : Z) (sg : bool) (rhs : itv) (guard : Z)
  : IvalSpec.or_bottom itv :=
  if IvalSpec.is_included rhs (range_itv (mk_ik w sg))
  then IvalLattice.narrow rhs (singleton guard)
  else IvalSpec.Value rhs.

Definition u3_field : lval := mk_lv (HVar 1) 0 (mk_ik 32 false) (Some 3).

Theorem refute_buggy_eq_bitfield_trunc :
  bf_trunc u3_field 9 = 1 /\
  IvalSpec.gamma (IvalSpec.inject_range (Some 0) (Some 15)) 9 /\
  exists t, eqdom_upstream_reduce 3 false (IvalSpec.inject_range (Some 0) (Some 15)) 1
              = IvalSpec.Value t /\ ~ IvalSpec.gamma t 9.
Proof.
  split; [vm_compute; reflexivity |].
  split; [apply IvalSpec.inject_range_sound; simpl; lia |].
  unfold eqdom_upstream_reduce.
  destruct (IvalLattice.narrow (IvalSpec.inject_range (Some 0) (Some 15)) (singleton 1)) as [|t] eqn:Hn.
  - exfalso.
    destruct (IvalLattice.narrow_sound (IvalSpec.inject_range (Some 0) (Some 15)) (singleton 1)
                (IvalSpec.inject_range_wf (Some 0) (Some 15) ltac:(simpl; lia)) (singleton_wf 1) 1
                ltac:(apply IvalSpec.inject_range_sound; simpl; lia) (singleton_sound 1))
      as [t [Ht _]].
    congruence.
  - exists t. split; [reflexivity |]. intros Hg.
    pose proof (IvalLattice.narrow_complete _ _ t
                  (IvalSpec.inject_range_wf (Some 0) (Some 15) ltac:(simpl; lia))
                  (singleton_wf 1) Hn 9 Hg) as [_ H]. apply singleton_inv in H. lia.
Qed.

Theorem fixed_eq_bitfield_trunc : forall w sg rhs guard x,
  1 <= w -> IvalSpec.wf rhs -> IvalSpec.gamma rhs x -> IvalSpec.z_cast w sg x = guard ->
  exists t, eqdom_fixed_reduce w sg rhs guard = IvalSpec.Value t /\ IvalSpec.gamma t x.
Proof.
  intros w sg rhs guard x Hw Wr Hx Hc. unfold eqdom_fixed_reduce.
  destruct (IvalSpec.is_included rhs (range_itv (mk_ik w sg))) eqn:Hinc.
  - assert (Hk : wf_ik (mk_ik w sg)) by (unfold wf_ik; simpl; lia).
    pose proof (IvalSpec.is_included_sound _ _ Wr (range_itv_wf _ Hk) Hinc x Hx) as Hr.
    apply range_itv_inv in Hr.
    assert (Hid : wrap (mk_ik w sg) x = x) by (apply wrap_id; assumption).
    unfold wrap in Hid. simpl in Hid. rewrite Hid in Hc. subst guard.
    apply IvalLattice.narrow_sound; [exact Wr | apply singleton_wf | exact Hx | apply singleton_sound].
  - exists rhs. auto.
Qed.

(** ========================================================================= *)
(** Section 2: bug_asm_written_formal                                         *)
(** ========================================================================= *)

(** Bases: 1 is the caller's [y], 2 the formal [a], 3 the return slot. *)
Definition asm_env : venv := [(1, mk_vi 1 false); (2, mk_vi 1 false); (3, mk_vi 1 false)].

Definition asm_pre : amem := et_state [(1, 0, et_cell_range 0 9)].

(** The concrete body: the [asm] statement sets the formal to [5]. *)
Definition asm_body (M M' : cmem) : Prop := M' = cstore M 2 0 (CInt 5).

Definition asm_summary (S : amem) : IvalSpec.or_bottom amem :=
  IvalSpec.Value (astore S 2 0 (et_cell_const 5)).

(** [written_formals] misses the [asm] output: empty written set. *)
Definition asm_callee_upstream : callee := mk_callee [2] 3 [] asm_summary.
(** The fixed written set contains the formal. *)
Definition asm_callee_fixed : callee := mk_callee [2] 3 [2] asm_summary.

Definition asm_args : list expr := [EVar 1 0 k_int].

Definition asm_M : cmem := fun b o => if Z.eqb b 1 && Z.eqb o 0 then CInt 0 else CUninit.

Lemma asm_pre_wf : wf_amem asm_pre.
Proof.
  apply et_state_wf. constructor; [| constructor]. simpl. unfold et_cell_range, wf_cell; simpl.
  apply IvalSpec.inject_range_wf. simpl. lia.
Qed.

Lemma asm_pre_gamma : gamma_mem asm_env asm_pre asm_M.
Proof.
  intros b o Hv Hvol. unfold asm_pre, et_state, asm_M. simpl. unfold astore.
  destruct (Z.eqb b 1 && Z.eqb o 0) eqn:H.
  - simpl. eexists; split; [reflexivity |]. apply IvalSpec.inject_range_sound. simpl. lia.
  - simpl. reflexivity.
Qed.

Lemma asm_run : ccall asm_env asm_body asm_M asm_callee_upstream asm_args None
                  (cstore (cbind asm_M [2] [0]) 2 0 (CInt 5)).
Proof.
  apply (CC_noret asm_env asm_body asm_M asm_callee_upstream asm_args [0]).
  - constructor; [| constructor]. apply CE_var. apply CR_init; reflexivity.
  - reflexivity.
Qed.

Lemma asm_upstream_result : forall S',
  fst (call asm_env asm_pre asm_callee_upstream asm_args None) = IvalSpec.Value S' ->
  et_mem_member S' 1 0 0 = false.
Proof.
  intros S'. lazy -[IvalLattice.narrow IvalSpec.mem].
  destruct (IvalLattice.narrow _ _) as [|t] eqn:Hn.
  - exfalso.
    destruct (IvalLattice.narrow_sound (IvalSpec.inject_range (Some 0) (Some 9)) (singleton 5)
                (IvalSpec.inject_range_wf (Some 0) (Some 9) ltac:(simpl; lia)) (singleton_wf 5) 5
                ltac:(apply IvalSpec.inject_range_sound; simpl; lia) (singleton_sound 5))
      as [t [Ht _]].
    assert (Hb : IvalLattice.narrow (IvalSpec.inject_range (Some 0) (Some 9)) (singleton 5)
                 = IvalSpec.Bottom) by exact Hn.
    congruence.
  - intros H. injection H as <-. lazy -[IvalLattice.narrow IvalSpec.mem].
    destruct (IvalSpec.mem 0 t) eqn:Hm; [| reflexivity]. exfalso.
    apply IvalSpec.mem_iff in Hm.
    assert (Wr : IvalSpec.wf (IvalSpec.inject_range (Some 0) (Some 9)))
      by (apply IvalSpec.inject_range_wf; simpl; lia).
    destruct (IvalLattice.narrow_complete _ (singleton 5) t Wr (singleton_wf 5) Hn 0 Hm) as [_ H5].
    apply singleton_inv in H5. lia.
Qed.

Theorem refute_buggy_asm_written_formal :
  wf_amem asm_pre /\ gamma_mem asm_env asm_pre asm_M /\
  ccall asm_env asm_body asm_M asm_callee_upstream asm_args None
        (cstore (cbind asm_M [2] [0]) 2 0 (CInt 5)) /\
  forall S', fst (call asm_env asm_pre asm_callee_upstream asm_args None) = IvalSpec.Value S' ->
             ~ gamma_mem asm_env S' (cstore (cbind asm_M [2] [0]) 2 0 (CInt 5)).
Proof.
  split; [exact asm_pre_wf |]. split; [exact asm_pre_gamma |]. split; [exact asm_run |].
  intros S' Hc HG. pose proof (asm_upstream_result S' Hc) as R.
  specialize (HG 1 0 eq_refl eq_refl). unfold cstore, cbind, asm_M in HG. simpl in HG.
  unfold et_mem_member in R. destruct HG as [t [Ht Hg]]. rewrite Ht in R.
  rewrite (mem_gamma 0 t Hg) in R. discriminate.
Qed.

Lemma asm_callee_fixed_sound : callee_sound asm_env asm_callee_fixed asm_body.
Proof.
  split.
  - intros S M M' HS HM Hb. unfold asm_body in Hb. subst M'.
    exists (astore S 2 0 (et_cell_const 5)). split; [reflexivity |]. split.
    + apply astore_wf; [exact HS | apply singleton_wf].
    + apply astore_sound; [exact HM |]. eexists; split; [reflexivity | apply singleton_sound].
  - intros M M' b o Hb Hn. unfold asm_body in Hb. subst M'. unfold cstore.
    destruct (Z.eqb_spec b 2) as [-> | Hne]; [exfalso; apply Hn; left; reflexivity | reflexivity].
Qed.

Theorem fixed_asm_written_formal : forall M M',
  gamma_mem asm_env asm_pre M ->
  ccall asm_env asm_body M asm_callee_fixed asm_args None M' ->
  exists S', fst (call asm_env asm_pre asm_callee_fixed asm_args None) = IvalSpec.Value S' /\
             gamma_mem asm_env S' M'.
Proof.
  intros M M' HM Hc.
  destruct (call_sound asm_env asm_pre M asm_callee_fixed asm_body asm_args None M'
              asm_pre_wf HM) as [S' [H [_ G]]].
  - split; [repeat constructor; simpl; tauto |].
    split; [reflexivity |].
    split; [intros x [<- | []]; split; reflexivity |].
    split; [reflexivity |]. split; [reflexivity |].
    constructor; [simpl; unfold wf_ik, k_int; simpl; lia | constructor].
  - exact asm_callee_fixed_sound.
  - intros lv H; discriminate.
  - exact Hc.
  - exists S'. auto.
Qed.

(** ========================================================================= *)
(** Section 3: bug_f2u128_overflow                                            *)
(** ========================================================================= *)

(** [Floating_point.round_if_single_precision (Z.to_float z)]: rounding to
    binary32, to nearest even. *)
Definition single_round (z : Z) : binary_float 24 128 :=
  binary_normalize 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE z 0 false.

(** [Z.of_float]: undefined ([None], an uncaught [Z.Overflow] upstream) on
    infinities and NaNs. *)
Definition z_of_float (f : binary_float 24 128) : option Z :=
  match f with
  | B754_zero _ _ _ => Some 0
  | B754_finite _ _ s m e _ =>
    let v := if Z.leb 0 e then Zpos m * 2 ^ e else Z.quot (Zpos m) (2 ^ (- e)) in
    Some (if s then - v else v)
  | _ => None
  end.

(** Upstream: the upper bound [2^128] of [unsigned __int128] is converted
    to float, rounded to single precision, and back to an integer. *)
Definition upstream_float_bound (ibound : Z) : option Z := z_of_float (single_round ibound).

(** Fixed: an infinite rounded bound is replaced by the largest finite
    binary32 value, [2^128 - 2^104]. *)
Definition fixed_float_bound (ibound : Z) : option Z :=
  let f := single_round ibound in
  if Binary.is_finite 24 128 f then z_of_float f
  else z_of_float (single_round (2 ^ 128 - 2 ^ 104)).

Theorem refute_buggy_f2u128_overflow :
  Binary.is_finite 24 128 (single_round (2 ^ 128)) = false /\ upstream_float_bound (2 ^ 128) = None.
Proof. split; vm_compute; reflexivity. Qed.

Theorem fixed_f2u128_overflow :
  fixed_float_bound (2 ^ 128) = Some (2 ^ 128 - 2 ^ 104) /\ 2 ^ 128 - 2 ^ 104 < 2 ^ 128 /\
  Binary.is_finite 24 128 (single_round (2 ^ 128 - 2 ^ 104)) = true.
Proof. split; [vm_compute; reflexivity |]. split; [lia | vm_compute; reflexivity]. Qed.

(** ========================================================================= *)
(** Section 4: design traps                                                   *)
(** ========================================================================= *)

Definition vol_env : venv := [(1, mk_vi 1 true)].
Definition vol_read : expr := EVar 1 0 k_int.
Definition vol_record : vrecord := mk_vr (range_itv k_int) Unreduced true [] Neither [1].
Definition vol_M : cmem := fun _ _ => CUninit.

Lemma vol_record_sound : rsound vol_env vol_M vol_read vol_record.
Proof.
  constructor; simpl.
  - apply range_itv_wf, k_int_wf.
  - intros z Hz. inversion Hz as [| ? ? ? ? Hr | | | | | | | | |]; subst.
    inversion Hr; subst; try discriminate. apply range_itv_sound; assumption.
  - intros a Ha. inversion Ha as [| ? ? ? ? Hr | | | | | | | | |]; subst.
    inversion Hr; subst; discriminate.
  - intros H; discriminate.
  - exists 1. apply CE_var. apply CR_volatile; try reflexivity. apply in_rangeb_spec; vm_compute; reflexivity.
  - split; [reflexivity | intros H; discriminate].
Qed.

Theorem trap_volatile_record_reduction :
  vsound vol_env vol_M [(vol_read, vol_record)] /\
  ~ vsound vol_env vol_M [(vol_read, reduce_record vol_record Backward (singleton 0))].
Proof.
  split.
  - intros e r [H | []]. inversion H; subst. exact vol_record_sound.
  - intros H. specialize (H _ _ (or_introl eq_refl)).
    assert (Hrun : ceval vol_env vol_M vol_read (RVal 1)).
    { apply CE_var. apply CR_volatile; try reflexivity. apply in_rangeb_spec; vm_compute; reflexivity. }
    pose proof (rs_value _ _ _ _ H 1 Hrun) as G. simpl in G.
    apply singleton_inv in G. lia.
Qed.

Definition u8 : ikind := mk_ik 8 false.

Theorem trap_narrow_cast_backward :
  ceval [(1, mk_vi 1 false)] (fun _ _ => CInt 257) (ECast u8 (EVar 1 0 k_int)) (RVal 1) /\
  ~ IvalSpec.gamma (singleton 1) 257.
Proof.
  split.
  - replace (RVal 1) with (RVal (wrap u8 257)) by (vm_compute; reflexivity). apply CE_cast. apply CE_var. apply CR_init; reflexivity.
  - intros H. apply singleton_inv in H. lia.
Qed.

Definition u32 : ikind := mk_ik 32 false.

(** With an [unsigned int] controlling expression equal to [UINT_MAX], C
    selects [case -1] (the label converts to [UINT_MAX]); the unconverted
    guard [x == -1] is false on that run, so an analyzer that selects the
    case with it drops the run, while the verified [case_guard] holds. *)
Theorem trap_unconverted_case :
  case_conv u32 (-1) = 4294967295 /\
  sem_binop (BCmp IvalSpec.Eq) k_int 4294967295 (-1) = RVal 0 /\
  ceval [(1, mk_vi 1 false)] (fun _ _ => CInt 4294967295)
        (case_guard (EVar 1 0 u32) (-1) IvalSpec.Eq) (RVal 1).
Proof.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  pose proof (case_guard_run [(1, mk_vi 1 false)] (fun _ _ => CInt 4294967295)
                (EVar 1 0 u32) (-1) IvalSpec.Eq 4294967295) as R.
  vm_compute in R. apply R. apply CE_var. apply CR_init; reflexivity.
Qed.
