(** * NegativeWitnesses: Formal refutation ([refute_buggy_*]) and verified-fix
    specification proofs ([fixed_*_satisfies_spec]) for all 10 newly confirmed
    live defects in Stage 50 ([EvaGap_core], GitHub issues #430--#439).

    WITNESS stem=base_alignof_abs class=bug lines=src/kernel/services/abstract_interp/base.ml:160-171 diff=bug_base_alignof_abs_bits
    WITNESS stem=final_empty_struct class=bug lines=src/kernel/services/abstract_interp/base.ml:303-322 diff=bug_final_empty_struct_nested_and_union
    WITNESS stem=convert_abs class=bug lines=src/kernel/services/abstract_interp/addresses.ml:377-401 diff=bug_convert_abs_adjacent_oob
    WITNESS stem=int_set class=bug lines=src/kernel/services/abstract_interp/int_set.ml:594-615,647-655 diff=bug_int_set_complement_under_unclamped
    WITNESS stem=mthread_trylock_and_join class=bug lines=plugins/eva/share/eva/mthread_pthread.c:50-53,66-72 diff=bug_mthread_trylock_and_join
    WITNESS stem=recursion_check_spec class=bug lines=plugins/eva/src/engine/recursion.ml:33-55 diff=bug_recursion_check_spec_skips_unknown_requires
    WITNESS stem=inout_domain class=bug lines=plugins/eva/src/domains/inout_domain.ml:163-178,256-259 diff=bug_inout_domain_volatile_and_overwrite
    WITNESS stem=simple_memory_remove class=bug lines=plugins/eva/src/domains/simple_memory.ml:144-147 diff=bug_simple_memory_remove_top_crash
    WITNESS stem=domain_mode class=bug lines=plugins/eva/src/domains/domain_mode.ml:20-29 diff=bug_domain_mode_missing_pretty_crash
    WITNESS stem=rational_of_string class=bug lines=src/lib/arithmetic/rational.ml:36-78 diff=bug_rational_of_string_hex_and_zero_exp

    All 22 theorems are strictly axiom-free (Closed under the global context). *)

From Stdlib Require Import ZArith QArith Bool List Lia.
From CvalueVerified Require CvalTypes.
From EvaGapVerified Require Import
  EvaGapPointerMem EvaGapMthreadExt EvaGapEngineDomains EvaGapFloatField.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** EG-1 (GitHub #430, Soundness, Area 1): Base.alignof on Absolute bases     *)
(** ========================================================================= *)

Definition base_alignof_abs_spec (f : Z -> Z) : Prop :=
  forall start_bits,
    0 < start_bits -> start_bits mod 8 = 0 ->
    let al := f start_bits in
    0 < al /\ (start_bits / 8) mod al = 0 /\ al <= start_bits / 8.

Theorem refute_buggy_base_alignof_abs_bits :
  ~ base_alignof_abs_spec buggy_base_alignof_abs.
Proof.
  intro Hspec.
  (* Concrete witness from live probe: 0x1001 = 4097 bytes = 32776 bits *)
  specialize (Hspec 32776 ltac:(lia) ltac:(reflexivity)).
  unfold buggy_base_alignof_abs in Hspec.
  cbv beta iota zeta in Hspec.
  destruct Hspec as [_ [_ Hle]]. vm_compute in Hle. exact (Hle eq_refl).
Qed.

Theorem fixed_base_alignof_abs_bytes_satisfies_spec :
  base_alignof_abs_spec fixed_base_alignof_abs.
Proof.
  intros start_bits Hpos Hmod8.
  pose proof (fixed_base_alignof_abs_sound start_bits Hpos Hmod8) as [H1 [H2 H3]].
  repeat split; lia.
Qed.

(** ========================================================================= *)
(** EG-2 (GitHub #431, Soundness, Area 1): Base.final_empty_struct            *)
(** ========================================================================= *)

Definition final_empty_struct_spec (f : ctype_shape -> bool) : Prop :=
  (forall f1 f2,
     final_empty_struct_exact f2 = true ->
     f (TStructShape (CTFCons f1 (CTFCons f2 CTFNil))) = true) /\
  (forall fs,
     0 < ctype_fields_max fs ->
     f (TUnionShape fs) = false).

Theorem refute_buggy_final_empty_struct_nested_and_union :
  ~ final_empty_struct_spec buggy_final_empty_struct /\
  buggy_final_empty_struct
    (TStructShape (CTFCons (TScalar 32)
      (CTFCons (TStructShape (CTFCons (TScalar 32) (CTFCons (TStructShape CTFNil) CTFNil)))
               CTFNil))) = false /\
  buggy_final_empty_struct
    (TUnionShape (CTFCons (TScalar 32) (CTFCons (TStructShape CTFNil) CTFNil))) = true.
Proof.
  split; [| split].
  - intros [Hnested _].
    specialize (Hnested (TScalar 32)
      (TStructShape (CTFCons (TScalar 32) (CTFCons (TStructShape CTFNil) CTFNil)))
      eq_refl).
    simpl in Hnested. discriminate.
  - reflexivity.
  - reflexivity.
Qed.

Theorem fixed_final_empty_struct_satisfies_spec :
  final_empty_struct_spec final_empty_struct_exact.
Proof.
  split.
  - exact fixed_final_empty_struct_nested_struct_true.
  - exact fixed_final_empty_struct_union_nonempty_false.
Qed.

(** ========================================================================= *)
(** EG-3 (GitHub #432, Soundness, Area 1): Bits.convert_absolute_addresses    *)
(** ========================================================================= *)

Definition convert_abs_spec (f : list abs_range -> Z -> list (CvalTypes.base_id * Z)) : Prop :=
  forall abs addr b ofs,
    In (b, ofs) (f abs addr) ->
    (exists r, In r abs /\ ar_start r <= addr < ar_start r + ar_size r) ->
    exists r, In r abs /\ ar_base r = b /\ ofs = addr - ar_start r /\ 0 <= ofs < ar_size r.

Theorem refute_buggy_convert_abs_adjacent_oob :
  ~ convert_abs_spec buggy_convert_abs_targets.
Proof.
  intro Hspec.
  (* Adjacent ranges 0x1000-0x100F (size 16) and 0x1010-0x101F (size 16),
     addr = 0x1010 = 4112: buggy maps to BOTH (1, 16) [OOB!] and (2, 0). *)
  set (r1 := mk_abs_range 1 4096 16).
  set (r2 := mk_abs_range 2 4112 16).
  specialize (Hspec [r1; r2] 4112 1 16).
  assert (Hin : In (1, 16) (buggy_convert_abs_targets [r1; r2] 4112)).
  { unfold buggy_convert_abs_targets, r1, r2. simpl. left; reflexivity. }
  assert (Hstrict : exists r, In r [r1; r2] /\ ar_start r <= 4112 < ar_start r + ar_size r).
  { exists r2; split; [right; left; reflexivity | unfold r2; simpl; lia]. }
  destruct (Hspec Hin Hstrict) as [r [[<- | [<- | []]] [Hb [Hofs Hlt]]]];
    unfold r1, r2 in *; simpl in *; lia.
Qed.

Theorem fixed_convert_abs_satisfies_spec :
  convert_abs_spec fixed_convert_abs_targets.
Proof.
  exact fixed_convert_abs_targets_strict_interior_sound.
Qed.

(** ========================================================================= *)
(** EG-4 (GitHub #433, Soundness, Area 1): Int_set.complement_under & scale   *)
(** ========================================================================= *)

Definition int_set_complement_under_spec
  (f : Z -> Z -> CvalTypes.int_set -> option (Z * Z)) : Prop :=
  forall mn mx s lo hi z,
    CvalTypes.sorted_strict s ->
    f mn mx s = Some (lo, hi) ->
    lo <= z <= hi ->
    mn <= z <= mx /\ ~ In z s.

Theorem refute_buggy_int_set_complement_under_unclamped :
  ~ int_set_complement_under_spec buggy_int_set_complement_under /\
  buggy_int_set_complement_under 0 10 [100] = Some (0, 99) /\
  buggy_int_set_complement_under 0 10 [-50] = Some (-49, 10).
Proof.
  split; [| split].
  - intro Hspec.
    specialize (Hspec 0 10 [100] 0 99 50 I eq_refl ltac:(lia)).
    lia.
  - reflexivity.
  - reflexivity.
Qed.

Theorem fixed_int_set_complement_under_satisfies_spec :
  int_set_complement_under_spec fixed_int_set_complement_under.
Proof.
  exact fixed_int_set_complement_under_sound.
Qed.

Definition int_set_scale_spec
  (f : Z -> CvalTypes.int_set -> CvalTypes.int_set) : Prop :=
  forall k s,
    CvalTypes.sorted_strict s ->
    CvalTypes.sorted_strict (f k s) /\
    (forall z, In z (f k s) <-> exists x, In x s /\ z = k * x).

Theorem refute_buggy_int_set_scale_zero_dup :
  ~ int_set_scale_spec buggy_int_set_scale /\
  buggy_int_set_scale 0 [1; 2] = [0; 0].
Proof.
  split.
  - intro Hspec.
    assert (Hs : CvalTypes.sorted_strict [1; 2]) by (simpl; lia).
    destruct (Hspec 0 [1; 2] Hs) as [Hsorted _].
    simpl in Hsorted. lia.
  - reflexivity.
Qed.

Theorem fixed_int_set_scale_satisfies_spec :
  int_set_scale_spec fixed_int_set_scale.
Proof.
  intros k s Hsort. split.
  - apply fixed_int_set_scale_sorted. exact Hsort.
  - intro z. apply fixed_int_set_scale_sound.
Qed.

(** ========================================================================= *)
(** EG-5 (GitHub #434, Soundness, Area 2): Mthread pthreads trylock & join    *)
(** ========================================================================= *)

Definition mthread_trylock_and_join_spec
  (try_fn : bool -> mutex_state -> list Z)
  (join_fn : CvalTypes.cval -> CvalTypes.cval -> CvalTypes.cval) : Prop :=
  (forall m, ms_valid m = true -> In 16 (try_fn true m)) /\
  (forall ret_val non_det b ofs,
     CvalTypes.gamma_cval ret_val (CvalTypes.CCPtr b ofs) ->
     CvalTypes.gamma_cval (join_fn ret_val non_det) (CvalTypes.CCPtr b ofs)).

Theorem refute_buggy_mthread_trylock_and_join :
  ~ mthread_trylock_and_join_spec
      (fun _ m => buggy_pthread_mutex_trylock m)
      buggy_pthread_join_ret.
Proof.
  intros [Htry _].
  specialize (Htry (mk_mutex_state (Some 1) true) eq_refl).
  simpl in Htry. destruct Htry as [H | []]; discriminate.
Qed.

Theorem fixed_mthread_trylock_and_join_satisfies_spec :
  mthread_trylock_and_join_spec
    fixed_pthread_mutex_trylock
    (fun ret_val _ => fixed_pthread_join_ret ret_val).
Proof.
  split.
  - intros m Hval.
    exact (proj2 (fixed_pthread_trylock_ebusy_reachable m Hval (or_intror I))).
  - intros ret_val _ b ofs Hgam.
    exact (fixed_pthread_join_ret_preserves_ptr ret_val b ofs Hgam).
Qed.

(** ========================================================================= *)
(** EG-6 (GitHub #435, Soundness, Area 2): Recursion.check_spec               *)
(** ========================================================================= *)

Definition recursion_check_spec_spec (f : bool -> rec_req_status -> rec_req_status) : Prop :=
  forall has_assigns prev,
    f has_assigns prev = ReqUnknown /\ f has_assigns prev <> ReqValid.

Theorem refute_buggy_recursion_check_spec_skips_unknown_requires :
  ~ recursion_check_spec_spec buggy_recursion_check_spec /\
  buggy_recursion_check_spec false ReqValid = ReqValid.
Proof.
  split.
  - intro Hspec.
    destruct (Hspec false ReqValid) as [Hunk _].
    simpl in Hunk. discriminate.
  - reflexivity.
Qed.

Theorem fixed_recursion_check_spec_satisfies_spec :
  recursion_check_spec_spec fixed_recursion_check_spec.
Proof.
  exact fixed_recursion_check_spec_never_valid.
Qed.

(** ========================================================================= *)
(** EG-7 (GitHub #436, Soundness, Area 2): Inout_domain volatile & overwrite  *)
(** ========================================================================= *)

Definition inout_domain_spec
  (assign_fn : bool -> bool -> Z -> inout_state -> inout_state)
  (overwrite_fn : CvalTypes.int_set -> CvalTypes.int_set -> inout_state -> inout_state) : Prop :=
  (forall exact loc st,
     io_under_out (assign_fn exact true loc st) = io_under_out st) /\
  (forall out_locs in_locs st x,
     wf_inout st ->
     In x in_locs ->
     In x (io_over_in (overwrite_fn out_locs in_locs st)) /\
     (~ In x (io_under_out st) ->
      In x (io_op_in (overwrite_fn out_locs in_locs st)))).

Theorem refute_buggy_inout_domain_volatile_and_overwrite :
  ~ inout_domain_spec buggy_inout_assign buggy_inout_overwrite.
Proof.
  intros [Hvol _].
  specialize (Hvol true 1 (mk_inout_state [] [] [] [])).
  simpl in Hvol. discriminate.
Qed.

Theorem fixed_inout_domain_satisfies_spec :
  inout_domain_spec fixed_inout_assign fixed_inout_overwrite.
Proof.
  split.
  - exact fixed_inout_assign_volatile_preserves_under.
  - exact fixed_inout_overwrite_captures_inputs.
Qed.

(** ========================================================================= *)
(** EG-8 (GitHub #437, Crash, Area 2): Simple_memory.Make_Memory.remove       *)
(** ========================================================================= *)

Definition simple_memory_remove_spec
  (f : sm_remove_target -> sm_map -> sm_remove_res) : Prop :=
  (forall tgt m, exists m', f tgt m = SMROk m') /\
  (forall m cm, gamma_sm sm_top cm /\ f SMRTop m = SMROk sm_top).

Theorem refute_buggy_simple_memory_remove_top_crash :
  ~ simple_memory_remove_spec buggy_sm_remove /\
  buggy_sm_remove SMRTop sm_top = SMRErrorTop.
Proof.
  split.
  - intros [Htot _].
    destruct (Htot SMRTop sm_top) as [m' Hm'].
    simpl in Hm'. discriminate.
  - reflexivity.
Qed.

Theorem fixed_simple_memory_remove_satisfies_spec :
  simple_memory_remove_spec fixed_sm_remove.
Proof.
  split.
  - exact fixed_sm_remove_never_crashes.
  - exact fixed_sm_remove_top_sound.
Qed.

(** ========================================================================= *)
(** EG-9 (GitHub #438, Crash, Area 2): Domain_mode.Mode.pretty                *)
(** ========================================================================= *)

Definition domain_mode_pretty_spec (f : domain_mode -> pretty_res) : Prop :=
  (forall m, f m <> PRAssertFailure) /\
  (forall fn, 0 <= fn ->
     f DMDisabled <> f DMEnabled /\
     f DMEnabled <> f (DMRestricted fn) /\
     f DMDisabled <> f (DMRestricted fn)).

Theorem refute_buggy_domain_mode_missing_pretty_crash :
  ~ domain_mode_pretty_spec buggy_domain_mode_pretty /\
  buggy_domain_mode_pretty (DMRestricted 0) = PRAssertFailure.
Proof.
  split.
  - intros [Htot _].
    exact (Htot (DMRestricted 0) eq_refl).
  - reflexivity.
Qed.

Theorem fixed_domain_mode_pretty_satisfies_spec :
  domain_mode_pretty_spec fixed_domain_mode_pretty.
Proof.
  split.
  - exact fixed_domain_mode_pretty_total.
  - exact fixed_domain_mode_pretty_distinct_modes.
Qed.

(** ========================================================================= *)
(** EG-10 (GitHub #439, Soundness, Area 4): Rational.of_string hex & 0e<huge> *)
(** ========================================================================= *)

Theorem refute_buggy_rational_of_string_hex_and_zero_exp :
  ~ (forall lit, rat_str_spec lit (buggy_rational_of_string lit)) /\
  ~ rat_str_spec (RSLHex false 24 (-3)) (buggy_rational_of_string (RSLHex false 24 (-3))) /\
  ~ rat_str_spec (RSLDecHugeExp false 0) (buggy_rational_of_string (RSLDecHugeExp false 0)).
Proof.
  split; [| split].
  - intro Hall. apply buggy_rational_of_string_hex_fails.
    exact (Hall (RSLHex false 24 (-3))).
  - exact buggy_rational_of_string_hex_fails.
  - exact buggy_rational_of_string_zero_huge_exp_fails.
Qed.

Theorem fixed_rational_of_string_satisfies_spec :
  forall lit, rat_str_spec lit (fixed_rational_of_string lit).
Proof.
  exact fixed_rational_of_string_sound.
Qed.
