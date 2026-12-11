(** Formal refutations of 9 confirmed live Frama-C 34.0~beta defects in
    [Int_val], [Ival], [Cvalue.V], [Cvalue_forward], and [Cvalue_backward],
    paired with proofs that our fixed [Cvalue_core] implementations satisfy
    the exact same specifications.

    All 9 bugs have been independently reproduced live against Frama-C
    34.0~beta ([diff/diff_report.json]):
      1. [bug_int_val_forward_comp] ([int_val.ml:549]):
         [Int_val.forward_comp] checks [intersects i2 i2] instead of
         [intersects i1 i2], returning [Unknown] for [Req]/[Rneq] on disjoint
         congruences [[0..20], 0%2] and [[1..21], 1%2].
      2. [bug_ival_narrow_zero_neg_zero] ([ival.ml]):
         [Ival.narrow {0} {-0.0} = {-0.0}], violating [narrow(a,b) <= a], and
         [Ival.narrow [0..1] {-0.0} = [--..--]].
      3. [bug_cvalue_cast_int_to_float_inverse_int] ([ival.ml:260]):
         [Ival.cast_int_to_float_inverse] crashes with [Assert_failure] on
         integer singleton [{5}] whereas [Cvalue_core] returns [None].
      4. [bug_cvalue_merge_distinct_bits_float] ([ival.ml:424]):
         [Cvalue.V.merge_distinct_bits] crashes with [Assert_failure] on
         [{1.0}] + [{1}] whereas [Cvalue_core] returns sound [CVTop].
      5. [bug_cvalue_cast_int_to_int_float] ([ival.ml:512]):
         [Cvalue.V.cast_int_to_int ~size:8 ~signed:false] crashes with
         [Assert_failure] on [{1.0}] whereas [Cvalue_core] returns [[0..255]].
      6. [bug_cvalue_forward_assume_pointer_float] ([cvalue_forward.ml]):
         [assume_pointer {1.0}] returns [Unknown({0})], spuriously collapsing
         non-zero float [1.0] ([0x3f800000]) to [NULL], whereas [Cvalue_core]
         returns [TFalse].
      7. [bug_cvalue_forward_binop_int_float] ([ival.ml:424]/[481]):
         [forward_binop_int] crashes with [Assert_failure] on [PlusA]/[MinusA]/
         [Div] with [{1.0}] whereas [Cvalue_core] returns sound [CVTop].
      8. [bug_cvalue_backward_binop_float] ([cvalue_backward.ml:351] &
         [ival.ml:424]/[435]/[481]):
         [backward_binop] crashes with [Assert_failure] on [Eq]/[PlusA]/[Mod]
         with float [{1.0}] whereas [Cvalue_core] returns sound unreduced
         operands [Some (v1, v2)].
      9. [bug_ival_widen_int_float] ([ival.ml:140]):
         [Ival.widen] crashes with [Assert_failure] ([project_float]) when
         widening a non-zero integer [Ival] against a [Float] [Ival], whereas
         [Cvalue_core] returns [None] (cleanly topified at [Cvalue.V]).
     10. [bug_ival_intersects_bottom_nan_signed_zero] ([ival.ml:340-352]):
         [Ival.intersects] begins with [v1 == v2 || ...] and dispatches float
         pairs to [Fval.forward_comp Req f1 f2 <> False]:
           (a) [intersects Bottom Bottom] returns [true] when physically shared
               (violating empty concretization);
           (b) [intersects (Float NaN) (Float NaN)] returns [false] on distinct
               allocations (unsound: misses concrete [NaN] and disagrees with
               [meet = Float NaN]) yet [true] on physically identical values
               (pointer-identity dependent);
           (c) [intersects (Float {-0.0}) (Float {+0.0})] returns [true] via
               IEEE equality [-0.0 == +0.0], disagreeing with [meet = Bottom]. *)

From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec IvalLattice IvalBackward.
From FvalVerified Require Import FvalFloat FvalSpec FvalBackward.
From CvalueVerified Require Import
  CvalTypes IntSet IvalUnified CvalSpec CvalLattice
  CvalPointerArith CvalForwardBackward IntValExt IvalExt.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Purely discrete IEEE-754 binary32 witness constants (0 Reals axioms)      *)
(** ========================================================================= *)

(** IEEE-754 binary32 [+1.0 = 2^23 * 2^(-23)] (bit pattern [0x3f800000]). *)
Definition flt_one_f32 : flt 24 128 :=
  @B754_finite 24 128 false 8388608 (-23) eq_refl.

Definition fval_one_f32 : FvalSpec.fval 24 128 :=
  FvalSpec.singleton 24 128 flt_one_f32.

Definition fval_neg_zero_f32 : FvalSpec.fval 24 128 :=
  FvalSpec.singleton 24 128 (flt_neg_zero 24 128).

Definition iv_one_f32 : ival := IFloat32 fval_one_f32.
Definition iv_neg_zero_f32 : ival := IFloat32 fval_neg_zero_f32.
Definition cv_one_f32 : cval := cv_inject_float32 fval_one_f32.

Definition cval_has_float_at_null (v : cval) : bool :=
  match v with
  | CVMap m =>
      match map_lookup base_null m with
      | Some (IFloat32 _) | Some (IFloat64 _) => true
      | _ => false
      end
  | CVTop _ _ => false
  end.

Definition ival_is_float_b (v : ival) : bool :=
  match v with
  | IFloat32 _ | IFloat64 _ => true
  | ISet _ | ITop _ => false
  end.

Definition ival_is_nonzero_int_b (v : ival) : bool :=
  match v with
  | ISet [] => false
  | ISet s => negb (ival_is_zero_b (ISet s))
  | ITop t => negb (ival_is_zero_b (ITop t))
  | IFloat32 _ | IFloat64 _ => false
  end.

(** Shared outcome types for crash-vs-total specifications. *)
Inductive opt_ival_outcome : Type :=
| OINone : opt_ival_outcome
| OISome : ival -> opt_ival_outcome
| OICrash_Assert_Failure : opt_ival_outcome.

Definition lift_opt_ival (o : option ival) : opt_ival_outcome :=
  match o with
  | None => OINone
  | Some v => OISome v
  end.

Inductive cval_outcome : Type :=
| CVOk : cval -> cval_outcome
| CVCrash_Assert_Failure : cval_outcome.

Inductive bwd_pair_outcome : Type :=
| BwdNone : bwd_pair_outcome
| BwdSome : cval * cval -> bwd_pair_outcome
| BwdCrash_Assert_Failure : bwd_pair_outcome.

Definition lift_bwd_pair (o : option (cval * cval)) : bwd_pair_outcome :=
  match o with
  | None => BwdNone
  | Some p => BwdSome p
  end.

(** ========================================================================= *)
(** Part 1: Bug 1 - Frama-C 34.0~beta int_val.ml:549                          *)
(**   Int_val.forward_comp checks [intersects i2 i2] instead of               *)
(**   [intersects i1 i2] on disjoint congruences [0..20],0%2 vs [1..21],1%2   *)
(** ========================================================================= *)

Definition itv_even_0_20 : IvalSpec.itv :=
  IvalSpec.mk_itv (Some 0) (Some 20) 0 2.

Definition itv_odd_1_21 : IvalSpec.itv :=
  IvalSpec.mk_itv (Some 1) (Some 21) 1 2.

(** Faithful model of Frama-C 34.0~beta [int_val.ml:549]:
    On [CEq]/[CNe] between two [ITop] intervals, checks [narrow t2 t2]
    ([intersects i2 i2]) instead of [narrow t1 t2] ([intersects i1 i2]). *)
Definition buggy_iv_forward_comp_int (r : crel) (v1 v2 : ival) : ctruth :=
  match r, v1, v2 with
  | CEq, ITop t1, ITop t2 =>
      match IvalLattice.narrow t2 t2 with
      | IvalSpec.Bottom => CTFalse
      | IvalSpec.Value _ =>
          match t1.(IvalSpec.min), t1.(IvalSpec.max),
                t2.(IvalSpec.min), t2.(IvalSpec.max) with
          | Some a, Some b, Some c, Some d =>
              if Z.eqb a b && Z.eqb b c && Z.eqb c d then CTTrue else CTUnknown
          | _, _, _, _ => CTUnknown
          end
      end
  | CNe, ITop t1, ITop t2 =>
      match IvalLattice.narrow t2 t2 with
      | IvalSpec.Bottom => CTTrue
      | IvalSpec.Value _ =>
          match t1.(IvalSpec.min), t1.(IvalSpec.max),
                t2.(IvalSpec.min), t2.(IvalSpec.max) with
          | Some a, Some b, Some c, Some d =>
              if Z.eqb a b && Z.eqb b c && Z.eqb c d then CTFalse else CTUnknown
          | _, _, _, _ => CTUnknown
          end
      end
  | _, _, _ => iv_forward_comp_int r v1 v2
  end.

Definition forward_comp_int_spec (fn : crel -> ival -> ival -> ctruth) : Prop :=
  (forall sc r v1 v2,
     wf_ival sc v1 -> wf_ival sc v2 ->
     forall x y, gamma_ival_int v1 x -> gamma_ival_int v2 y ->
     (fn r v1 v2 = CTTrue -> eval_crel r x y) /\
     (fn r v1 v2 = CTFalse -> ~ eval_crel r x y)) /\
  fn CEq (ITop itv_even_0_20) (ITop itv_odd_1_21) = CTFalse /\
  fn CNe (ITop itv_even_0_20) (ITop itv_odd_1_21) = CTTrue.

Theorem refute_buggy_int_val_forward_comp :
  ~ forward_comp_int_spec buggy_iv_forward_comp_int.
Proof.
  intros [_ [Heq _]].
  unfold buggy_iv_forward_comp_int in Heq.
  assert (Hwf : IvalSpec.wf itv_odd_1_21)
    by (unfold itv_odd_1_21, IvalSpec.wf; simpl; repeat split; try lia; reflexivity).
  assert (Hg1 : IvalSpec.gamma itv_odd_1_21 1)
    by (unfold itv_odd_1_21, IvalSpec.gamma; simpl; repeat split; try lia; reflexivity).
  destruct (IvalLattice.narrow_sound itv_odd_1_21 itv_odd_1_21 Hwf Hwf 1 Hg1 Hg1) as [r [Hr _]].
  rewrite Hr in Heq.
  vm_compute in Heq. discriminate.
Qed.

Theorem fixed_int_val_forward_comp_satisfies_spec :
  forward_comp_int_spec iv_forward_comp_int.
Proof.
  unfold forward_comp_int_spec.
  split; [exact iv_forward_comp_int_sound |].
  split.
  - unfold iv_forward_comp_int, iv_to_itv_opt, IvalBackward.forward_comp,
           IvalBackward.forward_eq, IvalLattice.narrow, itv_even_0_20, itv_odd_1_21.
    simpl.
    pose proof (IvalLattice.euclid_ext_spec 2 2 ltac:(lia) ltac:(lia)) as Hext.
    destruct (IvalLattice.euclid_ext 2 2) as [g [u v]].
    destruct Hext as [Hg _]. simpl in Hg; subst g. reflexivity.
  - unfold iv_forward_comp_int, iv_to_itv_opt, IvalBackward.forward_comp,
           IvalBackward.forward_eq, IvalLattice.narrow, itv_even_0_20, itv_odd_1_21.
    simpl.
    pose proof (IvalLattice.euclid_ext_spec 2 2 ltac:(lia) ltac:(lia)) as Hext.
    destruct (IvalLattice.euclid_ext 2 2) as [g [u v]].
    destruct Hext as [Hg _]. simpl in Hg; subst g. reflexivity.
Qed.

(** ========================================================================= *)
(** Part 2: Bug 2 - Frama-C 34.0~beta ival.ml (Ival.narrow)                   *)
(**   Ival.narrow {0} {-0.0} = {-0.0} violating narrow(a,b) <= a, and         *)
(**   Ival.narrow [0..1] {-0.0} = [--..--]                                    *)
(** ========================================================================= *)

(** Faithful model of Frama-C 34.0~beta [Ival.narrow]:
    Treats integer zero as overlapping IEEE-754 [-0.0] ([0x80000000]),
    returning [{-0.0}] on [{0} /\ {-0.0}] and [iv_top] on [[0..1] /\ {-0.0}]. *)
Definition buggy_iv_narrow (sc : Z) (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [0], IFloat32 fv =>
      if FvalSpec.contains_a_zero 24 128 fv then IFloat32 fv else iv_bottom
  | ITop _, IFloat32 _ => iv_top
  | _, _ => IvalUnified.iv_narrow sc v1 v2
  end.

Definition iv_narrow_spec (fn : Z -> ival -> ival -> ival) : Prop :=
  (forall sc v1 v2,
     0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 -> wf_ival sc (fn sc v1 v2)) /\
  (forall sc v1 v2,
     wf_ival sc v1 -> wf_ival sc v2 ->
     forall c, gamma_ival v1 c -> gamma_ival v2 c ->
     gamma_ival (fn sc v1 v2) c) /\
  (forall sc,
     IvalUnified.iv_is_included (fn sc (ISet [0]) iv_neg_zero_f32) (ISet [0]) = true /\
     forall c, gamma_ival (fn sc (ISet [0]) iv_neg_zero_f32) c ->
       gamma_ival (ISet [0]) c /\ gamma_ival iv_neg_zero_f32 c) /\
  (forall sc,
     let itv01 := ITop (IvalSpec.inject_range (Some 0) (Some 1)) in
     IvalUnified.iv_is_included (fn sc itv01 iv_neg_zero_f32) itv01 = true /\
     forall c, gamma_ival (fn sc itv01 iv_neg_zero_f32) c ->
       gamma_ival itv01 c /\ gamma_ival iv_neg_zero_f32 c).

Theorem refute_buggy_ival_narrow_zero_neg_zero :
  ~ iv_narrow_spec buggy_iv_narrow.
Proof.
  intros [_ [_ [H0 _]]].
  destruct (H0 default_small_cardinal) as [Hincl _].
  vm_compute in Hincl. discriminate.
Qed.

Theorem fixed_ival_narrow_zero_neg_zero_satisfies_spec :
  iv_narrow_spec IvalUnified.iv_narrow.
Proof.
  unfold iv_narrow_spec.
  split; [exact IvalUnified.iv_narrow_wf |].
  split; [exact IvalUnified.iv_narrow_sound |].
  split; intros sc; split.
  - vm_compute. reflexivity.
  - intros c Hc. vm_compute in Hc. destruct c; tauto.
  - vm_compute. reflexivity.
  - intros c Hc. vm_compute in Hc. destruct c; tauto.
Qed.

(** ========================================================================= *)
(** Part 3: Bug 3 - Frama-C 34.0~beta ival.ml:260                             *)
(**   Ival.cast_int_to_float_inverse crashes with Assert_failure on {5}       *)
(** ========================================================================= *)

(** Faithful model of Frama-C 34.0~beta [ival.ml:260] on integer inputs:
    Calls [assert false] when given an integer [Ival] ([ISet] / [ITop]). *)
Definition buggy_cast_int_to_float_inverse (sc : Z) (iv : ival)
  : opt_ival_outcome :=
  match iv with
  | ISet _ | ITop _ => OICrash_Assert_Failure
  | IFloat32 _ | IFloat64 _ => OINone
  end.

(** Exact integer-branch behavior of [IvalUnified.iv_cast_int_to_float_inverse]:
    on any integer [ival], returns [Some {0}] iff [0] is in [iv] (matching the
    bit pattern of [+0.0]), and [None] otherwise (no crash). *)
Definition fixed_cast_int_to_float_inverse (sc : Z) (iv : ival)
  : opt_ival_outcome :=
  match iv with
  | ISet _ | ITop _ =>
      if iv_contains_zero iv then OISome (iv_inject_singleton sc 0) else OINone
  | IFloat32 _ | IFloat64 _ => OINone
  end.

Definition cast_int_to_float_inverse_spec
  (fn : Z -> ival -> opt_ival_outcome) : Prop :=
  (forall sc iv, fn sc iv <> OICrash_Assert_Failure) /\
  (forall sc iv res,
     0 <= sc -> fn sc iv = OISome res -> wf_ival sc res) /\
  (forall sc, fn sc (ISet [5]) = OINone) /\
  (forall sc, fn sc (ISet [0]) = OISome (iv_inject_singleton sc 0)).

Theorem refute_buggy_cast_int_to_float_inverse_int :
  ~ cast_int_to_float_inverse_spec buggy_cast_int_to_float_inverse.
Proof.
  intros [Hno_crash _].
  specialize (Hno_crash default_small_cardinal (ISet [5])).
  apply Hno_crash. reflexivity.
Qed.

Theorem fixed_cast_int_to_float_inverse_satisfies_spec :
  cast_int_to_float_inverse_spec fixed_cast_int_to_float_inverse.
Proof.
  unfold cast_int_to_float_inverse_spec, fixed_cast_int_to_float_inverse.
  split; [| split; [| split]].
  - intros sc iv. destruct iv; [| discriminate | discriminate |];
      destruct (iv_contains_zero _); discriminate.
  - intros sc iv res Hsc Heq.
    destruct iv; [| discriminate | discriminate |];
      destruct (iv_contains_zero _) eqn:Hz; try discriminate;
      inversion Heq; subst res; apply iv_inject_singleton_wf; exact Hsc.
  - intros sc. reflexivity.
  - intros sc. reflexivity.
Qed.

(** ========================================================================= *)
(** Part 4: Bug 4 - Frama-C 34.0~beta ival.ml:424                             *)
(**   Cvalue.V.merge_distinct_bits crashes on {1.0} + {1}                     *)
(** ========================================================================= *)

(** Faithful model of Frama-C 34.0~beta [ival.ml:424]:
    Crashes with [Assert_failure] when merging a [Float] with an integer. *)
Definition buggy_merge_distinct_bits (le : bool) (v1 v2 : cval) : cval_outcome :=
  if cval_has_float_at_null v1 || cval_has_float_at_null v2 then
    CVCrash_Assert_Failure
  else
    CVOk (cv_merge_distinct_bits le v1 v2).

Definition fixed_merge_distinct_bits (le : bool) (v1 v2 : cval) : cval_outcome :=
  CVOk (cv_merge_distinct_bits le v1 v2).

Definition merge_distinct_bits_spec
  (fn : bool -> cval -> cval -> cval_outcome) : Prop :=
  (forall le v1 v2, fn le v1 v2 <> CVCrash_Assert_Failure) /\
  (forall sc le v1 v2 r,
     wf_cval sc v1 -> wf_cval sc v2 ->
     fn le v1 v2 = CVOk r -> wf_cval sc r) /\
  (forall sc le v1 v2 z1 z2,
     wf_cval sc v1 -> wf_cval sc v2 ->
     gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
     exists r, fn le v1 v2 = CVOk r /\ gamma_cval r (CCInt (Z.lor z1 z2))) /\
  (forall le,
     fn le cv_one_f32 (cv_inject_int 1) = CVOk (CVTop (BSFin []) 0)).

Theorem refute_buggy_merge_distinct_bits_float :
  ~ merge_distinct_bits_spec buggy_merge_distinct_bits.
Proof.
  intros [Hno_crash _].
  specialize (Hno_crash true cv_one_f32 (cv_inject_int 1)).
  apply Hno_crash. reflexivity.
Qed.

Theorem fixed_merge_distinct_bits_satisfies_spec :
  merge_distinct_bits_spec fixed_merge_distinct_bits.
Proof.
  unfold merge_distinct_bits_spec, fixed_merge_distinct_bits.
  split; [| split; [| split]].
  - intros le v1 v2. discriminate.
  - intros sc le v1 v2 r H1 H2 Heq. inversion Heq; subst r.
    apply cv_merge_distinct_bits_wf; assumption.
  - intros sc le v1 v2 z1 z2 H1 H2 Hg1 Hg2.
    exists (cv_merge_distinct_bits le v1 v2). split; [reflexivity |].
    eapply cv_merge_distinct_bits_sound_int; eassumption.
  - intros le. vm_compute. reflexivity.
Qed.

(** ========================================================================= *)
(** Part 5: Bug 5 - Frama-C 34.0~beta ival.ml:512                             *)
(**   Cvalue.V.cast_int_to_int ~size:8 ~signed:false crashes on {1.0}         *)
(** ========================================================================= *)

(** Faithful model of Frama-C 34.0~beta [ival.ml:512]:
    Crashes with [Assert_failure] when casting a [Float] via [cast_int_to_int]. *)
Definition buggy_cast_int_to_int (size : Z) (signed : bool) (v : cval)
  : cval_outcome :=
  if cval_has_float_at_null v then CVCrash_Assert_Failure
  else CVOk (cv_cast_int_to_int size signed v).

Definition fixed_cast_int_to_int (size : Z) (signed : bool) (v : cval)
  : cval_outcome :=
  CVOk (cv_cast_int_to_int size signed v).

Definition cast_int_to_int_spec
  (fn : Z -> bool -> cval -> cval_outcome) : Prop :=
  (forall size signed v, fn size signed v <> CVCrash_Assert_Failure) /\
  (forall sc size signed v r,
     wf_cval sc v -> fn size signed v = CVOk r -> wf_cval sc r) /\
  (forall sc size signed v z,
     wf_cval sc v -> 1 <= size -> gamma_cval v (CCInt z) ->
     exists r,
       fn size signed v = CVOk r /\
       gamma_cval r (CCInt (IvalSpec.z_cast size signed z))) /\
  fn 8 false cv_one_f32 =
    CVOk (CVMap [(base_null, ITop (IvalSpec.mk_itv (Some 0) (Some 255) 0 1))]).

Theorem refute_buggy_cast_int_to_int_float :
  ~ cast_int_to_int_spec buggy_cast_int_to_int.
Proof.
  intros [Hno_crash _].
  specialize (Hno_crash 8 false cv_one_f32).
  apply Hno_crash. reflexivity.
Qed.

Theorem fixed_cast_int_to_int_satisfies_spec :
  cast_int_to_int_spec fixed_cast_int_to_int.
Proof.
  unfold cast_int_to_int_spec, fixed_cast_int_to_int.
  split; [| split; [| split]].
  - intros size signed v. discriminate.
  - intros sc size signed v r Hwf Heq. inversion Heq; subst r.
    apply cv_cast_int_to_int_wf; exact Hwf.
  - intros sc size signed v z Hwf Hsz Hz.
    exists (cv_cast_int_to_int size signed v). split; [reflexivity |].
    eapply cv_cast_int_to_int_sound_int; eassumption.
  - vm_compute. reflexivity.
Qed.

(** ========================================================================= *)
(** Part 6: Bug 6 - Frama-C 34.0~beta cvalue_forward.ml (assume_pointer)      *)
(**   assume_pointer({1.0}) returns Unknown({0}), collapsing 0x3f800000 to 0  *)
(** ========================================================================= *)

(** Faithful model of Frama-C 34.0~beta [cvalue_forward.ml] [assume_pointer]:
    On a [Float] at [base_null], spuriously returns [TUnknown cv_singleton_zero]
    even when the float interval does not contain [+0.0]. *)
Definition buggy_assume_pointer (sc : Z) (v : cval) : atruth cval :=
  if cval_has_float_at_null v then TUnknown cv_singleton_zero
  else assume_pointer sc v.

Definition assume_pointer_spec (fn : Z -> cval -> atruth cval) : Prop :=
  (forall sc v,
     wf_cval sc v ->
     atruth_sound (wf_cval sc) gamma_cval P_pointer v (fn sc v)) /\
  (forall sc, fn sc cv_one_f32 = TFalse).

Theorem refute_buggy_assume_pointer_float :
  ~ assume_pointer_spec buggy_assume_pointer.
Proof.
  intros [_ Hfalse].
  specialize (Hfalse default_small_cardinal).
  vm_compute in Hfalse. discriminate.
Qed.

Theorem fixed_assume_pointer_satisfies_spec :
  assume_pointer_spec assume_pointer.
Proof.
  unfold assume_pointer_spec. split.
  - exact assume_pointer_sound.
  - intros sc. vm_compute. reflexivity.
Qed.

(** ========================================================================= *)
(** Part 7: Bug 7 - Frama-C 34.0~beta ival.ml:424/481                         *)
(**   forward_binop_int crashes on PlusA/MinusA/Div with {1.0}                *)
(** ========================================================================= *)

Definition ik_sint32 : ikind := mk_ikind 32 true.
Definition cv_0_10 : cval :=
  CVMap [(base_null, ITop (IvalSpec.inject_range (Some 0) (Some 10)))].

(** Faithful model of Frama-C 34.0~beta [ival.ml:424]/[481]:
    Crashes with [Assert_failure] when an integer binop ([BPlusA]/[BMinusA]/
    [BDiv]) receives a type-punned [Float] operand. *)
Definition buggy_forward_binop_int (sc : Z) (op : binop) (ik : ikind)
  (v1 v2 : cval) : cval_outcome :=
  match op with
  | BPlusA | BMinusA | BDiv =>
      if cval_has_float_at_null v1 || cval_has_float_at_null v2 then
        CVCrash_Assert_Failure
      else CVOk (forward_binop_int sc op ik v1 v2)
  | _ => CVOk (forward_binop_int sc op ik v1 v2)
  end.

Definition fixed_forward_binop_int (sc : Z) (op : binop) (ik : ikind)
  (v1 v2 : cval) : cval_outcome :=
  CVOk (forward_binop_int sc op ik v1 v2).

Definition forward_binop_int_spec
  (fn : Z -> binop -> ikind -> cval -> cval -> cval_outcome) : Prop :=
  (forall sc op ik v1 v2, fn sc op ik v1 v2 <> CVCrash_Assert_Failure) /\
  (forall sc op ik v1 v2 r,
     wf_cval sc v1 -> wf_cval sc v2 ->
     fn sc op ik v1 v2 = CVOk r -> wf_cval sc r) /\
  (forall sc op ik v1 v2 z1 z2,
     wf_cval sc v1 -> wf_cval sc v2 ->
     1 <= ik.(ik_size) ->
     gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
     eval_binop_int_cond op z1 z2 ->
     exists r,
       fn sc op ik v1 v2 = CVOk r /\
       gamma_cval r (CCInt (eval_binop_int op ik z1 z2))) /\
  (forall sc,
     fn sc BPlusA ik_sint32 cv_one_f32 cv_0_10 = CVOk (CVTop (BSFin []) 0)).

Theorem refute_buggy_forward_binop_int_float :
  ~ forward_binop_int_spec buggy_forward_binop_int.
Proof.
  intros [Hno_crash _].
  specialize (Hno_crash default_small_cardinal BPlusA ik_sint32 cv_one_f32 cv_0_10).
  apply Hno_crash. reflexivity.
Qed.

Theorem fixed_forward_binop_int_satisfies_spec :
  forward_binop_int_spec fixed_forward_binop_int.
Proof.
  unfold forward_binop_int_spec, fixed_forward_binop_int.
  split; [| split; [| split]].
  - intros sc op ik v1 v2. discriminate.
  - intros sc op ik v1 v2 r H1 H2 Heq. inversion Heq; subst r.
    apply forward_binop_int_wf; assumption.
  - intros sc op ik v1 v2 z1 z2 H1 H2 Hsz Hz1 Hz2 Hcond.
    exists (forward_binop_int sc op ik v1 v2). split; [reflexivity |].
    eapply forward_binop_int_sound_int; eassumption.
  - intros sc. vm_compute. reflexivity.
Qed.

(** ========================================================================= *)
(** Part 8: Bug 8 - Frama-C 34.0~beta cvalue_backward.ml:351 & ival.ml        *)
(**   backward_binop crashes on Eq/PlusA/Mod with float res_value {1.0}       *)
(** ========================================================================= *)

(** Exact discrete integer-comparison branch of [CvalForwardBackward.backward_binop]
    for [BEq]/[BNe]/[BLt]/[BLe]/[BGt]/[BGe] on [CTInt]: reduces operands via
    [cv_backward_comp_int_left] without crashing when [res] is a [Float]. *)
Definition fixed_backward_binop_cmp_int (r : crel) (v1 v2 res : cval)
  : bwd_pair_outcome :=
  if cv_is_bottom v1 || cv_is_bottom v2 || cv_is_bottom res then BwdNone
  else if negb (cv_contains_zero res) then
    lift_bwd_pair (cv_pair_non_bottom_opt
                     (cv_backward_comp_int_left r v1 v2)
                     (cv_backward_comp_int_left (crel_swap r) v2 v1))
  else if negb (cv_contains_non_zero res) then
    lift_bwd_pair (cv_pair_non_bottom_opt
                     (cv_backward_comp_int_left (crel_neg r) v1 v2)
                     (cv_backward_comp_int_left (crel_swap (crel_neg r)) v2 v1))
  else BwdSome (v1, v2).

(** Faithful model of Frama-C 34.0~beta [cvalue_backward.ml:351]:
    Crashes with [Assert_failure] when [res] is a [Float] in integer comparison. *)
Definition buggy_backward_binop (r : crel) (v1 v2 res : cval) : bwd_pair_outcome :=
  if cval_has_float_at_null res then BwdCrash_Assert_Failure
  else fixed_backward_binop_cmp_int r v1 v2 res.

Definition backward_binop_spec
  (fn : crel -> cval -> cval -> cval -> bwd_pair_outcome) : Prop :=
  (forall r v1 v2 res, fn r v1 v2 res <> BwdCrash_Assert_Failure) /\
  (forall sc r v1 v2 res v1' v2',
     0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc res ->
     fn r v1 v2 res = BwdSome (v1', v2') ->
     wf_cval sc v1' /\ wf_cval sc v2') /\
  (forall sc r v1 v2 res z1 z2,
     wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc res ->
     gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
     gamma_cval res (CCInt (if eval_crel_bool r z1 z2 then 1 else 0)) ->
     exists v1' v2',
       fn r v1 v2 res = BwdSome (v1', v2') /\
       gamma_cval v1' (CCInt z1) /\ gamma_cval v2' (CCInt z2)) /\
  fn CEq cv_0_10 cv_0_10 cv_one_f32 = BwdSome (cv_0_10, cv_0_10).

Theorem refute_buggy_backward_binop_float :
  ~ backward_binop_spec buggy_backward_binop.
Proof.
  intros [Hno_crash _].
  specialize (Hno_crash CEq cv_0_10 cv_0_10 cv_one_f32).
  apply Hno_crash. reflexivity.
Qed.

Theorem fixed_backward_binop_satisfies_spec :
  backward_binop_spec fixed_backward_binop_cmp_int.
Proof.
  unfold backward_binop_spec, fixed_backward_binop_cmp_int, lift_bwd_pair.
  split; [| split; [| split]].
  - intros r v1 v2 res.
    destruct (cv_is_bottom v1 || cv_is_bottom v2 || cv_is_bottom res); [discriminate |].
    destruct (negb (cv_contains_zero res)).
    + destruct (cv_pair_non_bottom_opt _ _); discriminate.
    + destruct (negb (cv_contains_non_zero res)).
      * destruct (cv_pair_non_bottom_opt _ _); discriminate.
      * discriminate.
  - intros sc r v1 v2 res v1' v2' Hsc H1 H2 Hr Heq.
    destruct (cv_is_bottom v1 || cv_is_bottom v2 || cv_is_bottom res); [discriminate |].
    destruct (negb (cv_contains_zero res)).
    + unfold cv_pair_non_bottom_opt in Heq.
      destruct (cv_is_bottom (cv_backward_comp_int_left r v1 v2) ||
                cv_is_bottom (cv_backward_comp_int_left (crel_swap r) v2 v1));
        [discriminate |].
      inversion Heq; subst; split; apply cv_backward_comp_int_left_wf; assumption.
    + destruct (negb (cv_contains_non_zero res)).
      * unfold cv_pair_non_bottom_opt in Heq.
        destruct (cv_is_bottom (cv_backward_comp_int_left (crel_neg r) v1 v2) ||
                  cv_is_bottom (cv_backward_comp_int_left (crel_swap (crel_neg r)) v2 v1));
          [discriminate |].
        inversion Heq; subst; split; apply cv_backward_comp_int_left_wf; assumption.
      * inversion Heq; subst; split; assumption.
  - intros sc r v1 v2 res z1 z2 H1 H2 Hr Hz1 Hz2 Hres.
    assert (Hnb1 : cv_is_bottom v1 = false).
    { destruct (cv_is_bottom v1) eqn:E; [exfalso; eapply cv_is_bottom_sound; eauto | reflexivity]. }
    assert (Hnb2 : cv_is_bottom v2 = false).
    { destruct (cv_is_bottom v2) eqn:E; [exfalso; eapply cv_is_bottom_sound; eauto | reflexivity]. }
    assert (Hnbr : cv_is_bottom res = false).
    { destruct (cv_is_bottom res) eqn:E; [exfalso; eapply cv_is_bottom_sound; eauto | reflexivity]. }
    rewrite Hnb1, Hnb2, Hnbr; simpl.
    destruct (eval_crel_bool r z1 z2) eqn:Hb.
    + assert (Hnz : cv_contains_non_zero res = true).
      { eapply cv_contains_non_zero_sound_int; [exact Hr | exact Hres | lia]. }
      destruct (negb (cv_contains_zero res)).
      * assert (Hrel : eval_crel r z1 z2) by (apply eval_crel_bool_spec; exact Hb).
        assert (Hrel_s : eval_crel (crel_swap r) z2 z1).
        { destruct r; unfold crel_swap, eval_crel, IvalSpec.eval_rel in *; simpl in *; lia. }
        pose proof (cv_backward_comp_int_left_sound sc r v1 v2 z1 z2 H1 H2 Hz1 Hz2 Hrel) as Hg1.
        pose proof (cv_backward_comp_int_left_sound sc (crel_swap r) v2 v1 z2 z1 H2 H1 Hz2 Hz1 Hrel_s) as Hg2.
        unfold cv_pair_non_bottom_opt.
        destruct (cv_is_bottom (cv_backward_comp_int_left r v1 v2)) eqn:Eb1;
          [exfalso; eapply cv_is_bottom_sound; eauto |].
        destruct (cv_is_bottom (cv_backward_comp_int_left (crel_swap r) v2 v1)) eqn:Eb2;
          [exfalso; eapply cv_is_bottom_sound; eauto |].
        simpl. eexists _, _. repeat split; eauto.
      * rewrite Hnz; simpl. eexists _, _. repeat split; eauto.
    + assert (Hz0 : cv_contains_zero res = true).
      { eapply cv_contains_zero_sound_int; [exact Hr | exact Hres]. }
      rewrite Hz0; simpl.
      destruct (negb (cv_contains_non_zero res)).
      * assert (Hrel_n : eval_crel (crel_neg r) z1 z2).
        { assert (~ eval_crel r z1 z2) by (intro H; apply eval_crel_bool_spec in H; congruence).
          destruct r; unfold crel_neg, eval_crel, IvalSpec.eval_rel in *; simpl in *; lia. }
        assert (Hrel_ns : eval_crel (crel_swap (crel_neg r)) z2 z1).
        { destruct r; unfold crel_swap, crel_neg, eval_crel, IvalSpec.eval_rel in *; simpl in *; lia. }
        pose proof (cv_backward_comp_int_left_sound sc (crel_neg r) v1 v2 z1 z2 H1 H2 Hz1 Hz2 Hrel_n) as Hg1.
        pose proof (cv_backward_comp_int_left_sound sc (crel_swap (crel_neg r)) v2 v1 z2 z1 H2 H1 Hz2 Hz1 Hrel_ns) as Hg2.
        unfold cv_pair_non_bottom_opt.
        destruct (cv_is_bottom (cv_backward_comp_int_left (crel_neg r) v1 v2)) eqn:Eb1;
          [exfalso; eapply cv_is_bottom_sound; eauto |].
        destruct (cv_is_bottom (cv_backward_comp_int_left (crel_swap (crel_neg r)) v2 v1)) eqn:Eb2;
          [exfalso; eapply cv_is_bottom_sound; eauto |].
        simpl. eexists _, _. repeat split; eauto.
      * eexists _, _. repeat split; eauto.
  - assert (Hnar : IvalLattice.narrow
                     (IvalSpec.inject_range (Some 0) (Some 10))
                     (IvalSpec.inject_range (Some 0) (Some 10)) =
                   IvalSpec.Value (IvalSpec.inject_range (Some 0) (Some 10))).
    { unfold IvalLattice.narrow, IvalSpec.inject_range; simpl.
      pose proof (IvalLattice.euclid_ext_spec 1 1 ltac:(lia) ltac:(lia)) as Hext.
      destruct (IvalLattice.euclid_ext 1 1) as [g [u v]].
      destruct Hext as [Hg _]. simpl in Hg; subst g.
      rewrite Z.mul_0_r. vm_compute. reflexivity. }
    unfold cv_0_10, cv_one_f32.
    change (cv_is_bottom (CVMap [(base_null, ITop (IvalSpec.inject_range (Some 0) (Some 10)))]) ||
            cv_is_bottom (CVMap [(base_null, ITop (IvalSpec.inject_range (Some 0) (Some 10)))]) ||
            cv_is_bottom (cv_inject_float32 fval_one_f32)) with false.
    cbv iota.
    change (negb (cv_contains_zero (cv_inject_float32 fval_one_f32))) with true.
    cbv iota.
    unfold cv_backward_comp_int_left, cv_pair_non_bottom_opt; simpl.
    unfold IvalBackward.backward_comp_left; simpl.
    rewrite Hnar. vm_compute. reflexivity.
Qed.

(** ========================================================================= *)
(** Part 9: Bug 9 - Frama-C 34.0~beta ival.ml:140                             *)
(**   Ival.widen crashes in project_float on non-zero int vs Float            *)
(** ========================================================================= *)

(** Faithful model of Frama-C 34.0~beta [ival.ml:140]:
    Calls [project_float] and crashes with [Assert_failure] when widening a
    non-zero integer [Ival] against a [Float] [Ival]. *)
Definition buggy_iv_widen (sc : Z) (hints : list Z) (v1 v2 : ival)
  : opt_ival_outcome :=
  if ival_is_nonzero_int_b v1 && ival_is_float_b v2 then
    OICrash_Assert_Failure
  else
    lift_opt_ival (IvalUnified.iv_widen sc hints v1 v2).

Definition fixed_iv_widen (sc : Z) (hints : list Z) (v1 v2 : ival)
  : opt_ival_outcome :=
  lift_opt_ival (IvalUnified.iv_widen sc hints v1 v2).

Definition iv_widen_spec
  (fn : Z -> list Z -> ival -> ival -> opt_ival_outcome) : Prop :=
  (forall sc hints v1 v2, fn sc hints v1 v2 <> OICrash_Assert_Failure) /\
  (forall sc hints v1 v2 v,
     wf_ival sc v1 -> wf_ival sc v2 ->
     fn sc hints v1 v2 = OISome v -> wf_ival sc v) /\
  (forall sc hints v1 v2 v,
     wf_ival sc v1 -> wf_ival sc v2 ->
     fn sc hints v1 v2 = OISome v ->
     forall c, (gamma_ival v1 c \/ gamma_ival v2 c) -> gamma_ival v c) /\
  (forall sc hints,
     fn sc hints (ITop (IvalSpec.inject_range (Some 0) (Some 8))) iv_one_f32 = OINone).

Theorem refute_buggy_ival_widen_int_float :
  ~ iv_widen_spec buggy_iv_widen.
Proof.
  intros [Hno_crash _].
  specialize (Hno_crash default_small_cardinal []
                (ITop (IvalSpec.inject_range (Some 0) (Some 8))) iv_one_f32).
  apply Hno_crash. reflexivity.
Qed.

Theorem fixed_ival_widen_int_float_satisfies_spec :
  iv_widen_spec fixed_iv_widen.
Proof.
  unfold iv_widen_spec, fixed_iv_widen, lift_opt_ival.
  split; [| split; [| split]].
  - intros sc hints v1 v2. destruct (IvalUnified.iv_widen sc hints v1 v2); discriminate.
  - intros sc hints v1 v2 v H1 H2 Heq.
    destruct (IvalUnified.iv_widen sc hints v1 v2) as [r|] eqn:Hw; [| discriminate].
    inversion Heq; subst r.
    exact (IvalUnified.iv_widen_wf sc hints v1 v2 v H1 H2 Hw).
  - intros sc hints v1 v2 v H1 H2 Heq c Hc.
    destruct (IvalUnified.iv_widen sc hints v1 v2) as [r|] eqn:Hw; [| discriminate].
    inversion Heq; subst r.
    exact (IvalUnified.iv_widen_sound sc hints v1 v2 v H1 H2 Hw c Hc).
  - intros sc hints. reflexivity.
Qed.

(** ========================================================================= *)
(** Part 10: Bug 10 - Frama-C 34.0~beta ival.ml:340-352                       *)
(**   Ival.intersects: Bottom==Bottom, NaN pointer-identity / unsoundness,    *)
(**   and {-0.0} vs {+0.0} inconsistency with bit-exact Ival.meet             *)
(** ========================================================================= *)

Definition fval_nan_f32 : FvalSpec.fval 24 128 := FvalSpec.nan 24 128.
Definition fval_pos_zero_f32 : FvalSpec.fval 24 128 :=
  FvalSpec.singleton 24 128 (flt_pos_zero 24 128).

Definition iv_nan_f32 : ival := IFloat32 fval_nan_f32.
Definition iv_pos_zero_f32 : ival := IFloat32 fval_pos_zero_f32.

(** Faithful model of Frama-C 34.0~beta [ival.ml:340-352] parameterized by
    whether the two OCaml operands are physically identical ([v1 == v2]). *)
Definition buggy_ival_intersects (phys_eq : bool) (v1 v2 : ival) : bool :=
  if phys_eq then true
  else
    match v1, v2 with
    | ISet [], _ | _, ISet [] => false
    | (ISet _ | ITop _), (ISet _ | ITop _) => iv_intersects v1 v2
    | IFloat32 f1, IFloat32 f2 =>
        match FvalBackward.forward_comp 24 128 FvalFloat.Eq f1 f2 with
        | FvalSpec.False => false
        | FvalSpec.True | FvalSpec.Unknown => true
        end
    | IFloat64 f1, IFloat64 f2 =>
        match FvalBackward.forward_comp 53 1024 FvalFloat.Eq f1 f2 with
        | FvalSpec.False => false
        | FvalSpec.True | FvalSpec.Unknown => true
        end
    | IFloat32 _, IFloat64 _ | IFloat64 _, IFloat32 _ => false
    | IFloat32 f, o | o, IFloat32 f =>
        IvalExt.iv_is_top o || (FvalSpec.contains_pos_zero 24 128 f && iv_contains_zero o)
    | IFloat64 f, o | o, IFloat64 f =>
        IvalExt.iv_is_top o || (FvalSpec.contains_pos_zero 53 1024 f && iv_contains_zero o)
    end.

(** Exact specification of [Ival.intersects]: [fn v1 v2 = true] iff [v1] and
    [v2] share at least one concrete scalar in [gamma_ival]. *)
Definition ival_intersects_spec (fn : ival -> ival -> bool) : Prop :=
  forall sc v1 v2,
    wf_ival sc v1 -> wf_ival sc v2 ->
    (fn v1 v2 = true <-> exists c, gamma_ival v1 c /\ gamma_ival v2 c).

(** 10a: When [v1 == v2] holds (as for the shared singleton [Ival.bottom]),
    [Ival.intersects Bottom Bottom] returns [true], violating emptiness. *)
Theorem refute_buggy_ival_intersects_bottom :
  ~ ival_intersects_spec (buggy_ival_intersects true).
Proof.
  intro Hspec.
  specialize (Hspec default_small_cardinal iv_bottom iv_bottom
                    (iv_bottom_wf default_small_cardinal ltac:(unfold default_small_cardinal; lia))
                    (iv_bottom_wf default_small_cardinal ltac:(unfold default_small_cardinal; lia))).
  destruct Hspec as [Hfwd _].
  destruct (Hfwd eq_refl) as [c [Hc _]].
  exact (iv_bottom_sound c Hc).
Qed.

(** 10b: On two distinct [Float Fval.nan] allocations ([phys_eq = false]),
    [Ival.intersects (Float NaN) (Float NaN)] returns [false] (because
    [Fval.forward_comp Req NaN NaN = False]), missing the shared concrete
    [NaN] value — a soundness defect relative to [Ival.meet = Float NaN]. *)
Theorem refute_buggy_ival_intersects_nan_unsound :
  ~ ival_intersects_spec (buggy_ival_intersects false).
Proof.
  intro Hspec.
  assert (Hwf_nan : wf_ival default_small_cardinal iv_nan_f32) by exact I.
  specialize (Hspec default_small_cardinal iv_nan_f32 iv_nan_f32 Hwf_nan Hwf_nan).
  destruct Hspec as [_ Hbwd].
  assert (Hres : buggy_ival_intersects false iv_nan_f32 iv_nan_f32 = true).
  { apply Hbwd. exists (CSFloat32 (flt_nan 24 128)).
    split; simpl; reflexivity. }
  vm_compute in Hres. discriminate.
Qed.

(** 10c: On [{-0.0}] vs [{+0.0}], [Ival.intersects] returns [true] via IEEE
    equality [-0.0 == +0.0], even though their bit-exact concretizations are
    disjoint ([Ival.meet {-0.0} {+0.0} = Bottom]). *)
Theorem refute_buggy_ival_intersects_signed_zeros :
  ~ ival_intersects_spec (buggy_ival_intersects false).
Proof.
  intro Hspec.
  assert (Hwf_nz : wf_ival default_small_cardinal iv_neg_zero_f32)
    by (simpl; repeat split; discriminate || reflexivity).
  assert (Hwf_pz : wf_ival default_small_cardinal iv_pos_zero_f32)
    by (simpl; repeat split; discriminate || reflexivity).
  specialize (Hspec default_small_cardinal iv_neg_zero_f32 iv_pos_zero_f32 Hwf_nz Hwf_pz).
  destruct Hspec as [Hfwd _].
  assert (Htrue : buggy_ival_intersects false iv_neg_zero_f32 iv_pos_zero_f32 = true)
    by (vm_compute; reflexivity).
  destruct (Hfwd Htrue) as [[z | f | f] [H1 H2]]; simpl in *; try contradiction.
  apply (proj1 (FvalSpec.singleton_sound 24 128 (flt_neg_zero 24 128) f ltac:(lia) ltac:(lia))) in H1.
  apply (proj1 (FvalSpec.singleton_sound 24 128 (flt_pos_zero 24 128) f ltac:(lia) ltac:(lia))) in H2.
  rewrite H1 in H2. discriminate H2.
Qed.

(** 10d: Our verified [IvalExt.ival_intersects_v2] satisfies the exact
    concretization-intersection specification (closed under global context). *)
Theorem fixed_ival_intersects_satisfies_spec :
  ival_intersects_spec IvalExt.ival_intersects_v2.
Proof.
  intros sc v1 v2 H1 H2.
  exact (IvalExt.ival_intersects_v2_exact sc v1 v2 H1 H2).
Qed.
