(** * NegativeWitnesses: refutations of the live Frama-C ACSL typing defects

    For every defect confirmed live on Frama-C 35.0~~dev (Bromine, commit
    438c6df4c2) by [../diff/run_diff.sh], this file proves a pair:
    - [refute_buggy_<stem>]: the faithful model of the upstream rule
      violates its specification (stated as a negation);
    - [fixed_<stem>_satisfies_spec]: the corrected rule satisfies it.
    [companion_<stem>_*] theorems give the concrete C-level facts behind a
    witness.

    Catalogue (one line per defect; parsed by verify.sh gate 6):

    WITNESS stem=numeric_coerce_inexact_literal class=bug lines=src/kernel/services/ast_queries/logic_utils.ml:259-262,src/kernel/services/ast_queries/logic_utils.ml:327-329 diff=bug_numeric_coerce_inexact_literal
    WITNESS stem=pxor_true class=bug lines=src/kernel/services/ast_queries/logic_const.ml:271-281 diff=bug_pxor_true
    WITNESS stem=constfold_div_mod_euclid class=bug lines=src/kernel/services/ast_queries/logic_utils.ml:2529-2533 diff=bug_constfold_div_mod_euclid
    WITNESS stem=same_behavior_allocation class=bug lines=src/kernel/services/ast_queries/logic_utils.ml:1219-1224,src/kernel/services/ast_queries/logic_utils.ml:2194-2226 diff=bug_same_behavior_allocation
    WITNESS stem=numeric_coerce_bool_cast class=bug lines=src/kernel/services/ast_queries/logic_utils.ml:329-332,src/kernel/services/ast_queries/logic_typing.ml:586-587 diff=bug_numeric_coerce_bool_cast
    WITNESS stem=inductive_positivity_ite_xor class=bug lines=src/kernel/services/ast_queries/logic_typing.ml:4494-4514,src/kernel/services/ast_queries/logic_typing.ml:4566-4569 diff=bug_inductive_positivity_ite_xor
    WITNESS stem=ptr_minus_incompatible class=bug lines=src/kernel/services/ast_queries/logic_typing.ml:2925-2928 diff=bug_ptr_minus_incompatible
    WITNESS stem=implicit_int_sign class=design lines=src/kernel/services/ast_queries/logic_typing.ml:1497-1502 diff=none

    The last entry is a design assumption, not filed: the implicit
    conversion of a logic argument from [int] to [unsigned long] is
    accepted by the size rule and changes the value of negative
    arguments (the elaborated term carries the explicit cast, so WP is
    sound with respect to the elaborated term).

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith QArith Bool List Lia.
From compcert.lib Require Import Integers Floats.
From AcslTypingVerified Require Import
  AcslTypes AcslLogicConst AcslFold AcslCoerce AcslSpec AcslInductive AcslTyping.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* #236: numeric_coerce strips (double)0.1 to the exact real 0.1           *)
(* ========================================================================= *)

Definition coerce_spec (f : ltarget -> cterm -> cterm) : Prop :=
  forall lt t, (denote (f lt t) == denote t)%Q.

(** The C literal [0.1] of type double. *)
Definition lit_01 : lreal := c_literal FDouble 1 (-1).

Theorem refute_buggy_numeric_coerce_inexact_literal :
  ~ coerce_spec numeric_coerce_upstream.
Proof.
  intros H. specialize (H ToReal (CTCastF FDouble lit_01)).
  apply Qeq_bool_iff in H. vm_compute in H. discriminate.
Qed.

Theorem fixed_numeric_coerce_inexact_literal_satisfies_spec :
  coerce_spec numeric_coerce.
Proof. intros lt t. apply numeric_coerce_preserves. Qed.

(** The C comparison [x != 0.1] with [x = 0.1] is false (CompCert
    [Float.cmp], C99 6.5.9), while the coerced logic comparison
    [\real(x) != 0.1] compares the double with 1/10 and is true. *)
Theorem companion_numeric_coerce_inexact_literal_c_compare :
  let d := Float.from_parsed 10 1 (-1) in
  Float.cmp Cne d d = false /\
  q_of_double d = Some (r_nearest lit_01) /\
  Qeq_bool (r_nearest lit_01) (lit_denote lit_01) = false.
Proof. vm_compute. auto. Qed.

(* ========================================================================= *)
(* #240: numeric_coerce erases the logic cast (_Bool)2                     *)
(* ========================================================================= *)

Theorem refute_buggy_numeric_coerce_bool_cast :
  ~ coerce_spec numeric_coerce_upstream.
Proof.
  intros H. specialize (H ToInteger (CTCastI IBool 2)).
  apply Qeq_bool_iff in H. vm_compute in H. discriminate.
Qed.

Theorem fixed_numeric_coerce_bool_cast_satisfies_spec :
  forall k v, (denote (numeric_coerce ToInteger (CTCastI k v)) == inject_Z (wrap k v))%Q.
Proof. intros k v. apply (numeric_coerce_preserves ToInteger (CTCastI k v)). Qed.

Theorem companion_numeric_coerce_bool_cast_value :
  wrap IBool 2 = 1 /\ denote (numeric_coerce_upstream ToInteger (CTCastI IBool 2)) = inject_Z 2.
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* #237: pxor (\true, q) = \true                                           *)
(* ========================================================================= *)

Definition xor_spec (f : pred -> pred -> pred) : Prop :=
  forall e p q, peval e p <> None -> peval e q <> None ->
    (holds e (f p q) <-> holds e (PXor p q)).

Theorem refute_buggy_pxor_true : ~ xor_spec pxor_upstream.
Proof.
  intros H.
  assert (Hiff := H (fun _ => 0) PT (PRel REq (TV 0) (TV 0))
                    ltac:(discriminate) ltac:(discriminate)).
  simpl in Hiff. destruct Hiff as [Hf _].
  destruct (Hf I) as [[_ N] | [N _]]; [apply N; reflexivity | apply N; exact I].
Qed.

Theorem fixed_pxor_true_satisfies_spec : xor_spec pxor.
Proof. intros e p q. apply pxor_sound. Qed.

(* ========================================================================= *)
(* #238: constFoldBinOpToInt: Euclidean / and %, Division_by_zero          *)
(* ========================================================================= *)

Definition fold_spec_upstream : Prop :=
  forall t z e, fold_upstream t = FVal (Some z) -> fsem e t = z.

Theorem refute_buggy_constfold_div_mod_euclid_div : ~ fold_spec_upstream.
Proof.
  intros H. specialize (H (FBin FDiv (FK (-7)) (FK 2)) (-4) (fun _ => 0) eq_refl).
  vm_compute in H. discriminate.
Qed.

Theorem refute_buggy_constfold_div_mod_euclid_mod : ~ fold_spec_upstream.
Proof.
  intros H. specialize (H (FBin FMod (FK (-7)) (FK 2)) 1 (fun _ => 0) eq_refl).
  vm_compute in H. discriminate.
Qed.

Theorem refute_buggy_constfold_div_mod_euclid_crash :
  ~ (forall t, fold_upstream t <> FCrash).
Proof. intros H. exact (H (FBin FDiv (FK 1) (FK 0)) eq_refl). Qed.

Theorem fixed_constfold_div_mod_euclid_satisfies_spec :
  forall t z e, fold t = Some z -> fsem e t = z.
Proof. exact fold_sound. Qed.

(* ========================================================================= *)
(* #239: is_same_behavior ignores b_allocation                             *)
(* ========================================================================= *)

Definition merge_spec (m : behavior -> behavior -> behavior * bool) : Prop :=
  forall old fresh r, m old fresh = (r, false) ->
    forall c, has_clause old c \/ has_clause fresh c -> has_clause r c.

Definition beh_old : behavior := mk_behavior 0 [] [1%nat] [] (Writes []) AllocAny.
Definition beh_frees : behavior := mk_behavior 0 [] [1%nat] [] (Writes []) (Alloc [7%nat] []).

Theorem refute_buggy_same_behavior_allocation : ~ merge_spec merge_behavior_upstream.
Proof.
  intros H. specialize (H beh_old beh_frees beh_old eq_refl (KFrees 7%nat)).
  simpl in H. destruct H. right. left. reflexivity.
Qed.

Theorem fixed_same_behavior_allocation_satisfies_spec : merge_spec merge_behavior.
Proof. exact merge_complete. Qed.

(* ========================================================================= *)
(* #241: positivity check of inductive definitions                          *)
(* ========================================================================= *)

Definition has_fixpoint (cases : list concl) : Prop :=
  exists P : pset, forall y, P y <-> step cases P y.

Definition positivity_spec (check : list concl -> bool) : Prop :=
  forall cases, check cases = true -> has_fixpoint cases.

(** [case c: \forall integer x; P(0) ? P(1) : P(0);] *)
Definition ind_concl_if : list concl := [CIf (HP (AK 0)) (CP (AK 1)) (CP (AK 0))].
(** [case c: \forall integer y; (P(y) ? \false : \true) ==> P(y);] *)
Definition ind_prem_if : list concl := [CImp (HIf (HP (AX 0)) HFalse HTrue) (CP (AX 0))].
(** Stands for the live case [case c: \forall integer y; (P(y) ^^ Q(y)) ==> P(y);]
    with an abstract [Q] true everywhere; it is written [P(y) ^^ \true] in
    the model (in Frama-C that literal form is itself rewritten by pxor,
    #237). *)
Definition ind_prem_xor : list concl := [CImp (HXor (HP (AX 0)) HTrue) (CP (AX 0))].

Lemma no_fixpoint_neg : forall cases y,
  (forall P : pset, step cases P y <-> ~ P y) -> ~ has_fixpoint cases.
Proof.
  intros cases y H [P HP]. specialize (HP y). rewrite H in HP. tauto.
Qed.

Theorem refute_buggy_inductive_positivity_ite_xor_concl :
  ~ positivity_spec check_def_upstream.
Proof.
  intros H. apply (no_fixpoint_neg ind_concl_if 0); [| apply H; reflexivity].
  intros P. unfold step. split.
  - intros [c [x [[<- | []] D]]]. simpl in D.
    destruct D as [[_ E] | [N _]]; [discriminate | exact N].
  - intros N. exists (CIf (HP (AK 0)) (CP (AK 1)) (CP (AK 0))), 0.
    split; [left; reflexivity|]. simpl. right. split; [exact N | reflexivity].
Qed.

Theorem refute_buggy_inductive_positivity_ite_xor_premise_if :
  ~ positivity_spec check_def_upstream.
Proof.
  intros H. apply (no_fixpoint_neg ind_prem_if 0); [| apply H; reflexivity].
  intros P. unfold step. split.
  - intros [c [x [[<- | []] D]]]. simpl in D.
    destruct D as [[H1 _] E]. rewrite E. exact H1.
  - intros N. exists (CImp (HIf (HP (AX 0)) HFalse HTrue) (CP (AX 0))), 0.
    split; [left; reflexivity|]. simpl. split; [|reflexivity].
    split; [intros Hp; apply N; exact Hp | intros _; exact I].
Qed.

Theorem refute_buggy_inductive_positivity_ite_xor_premise_xor :
  ~ positivity_spec check_def_upstream.
Proof.
  intros H. apply (no_fixpoint_neg ind_prem_xor 0); [| apply H; reflexivity].
  intros P. unfold step. split.
  - intros [c [x [[<- | []] D]]]. simpl in D.
    destruct D as [[[_ F] | [N _]] E]; [exfalso; apply F; exact I|].
    rewrite E. exact N.
  - intros N. exists (CImp (HXor (HP (AX 0)) HTrue) (CP (AX 0))), 0.
    split; [left; reflexivity|]. simpl. split; [|reflexivity].
    right. split; [exact N | exact I].
Qed.

Theorem fixed_inductive_positivity_ite_xor_satisfies_spec : positivity_spec check_def.
Proof.
  intros cases H. destruct (check_def_has_lfp cases H) as [P [HP _]]. exists P. exact HP.
Qed.

(** The corrected checker rejects the three witnesses. *)
Theorem fixed_inductive_positivity_ite_xor_rejects_witnesses_satisfies_spec :
  check_def ind_concl_if = false /\ check_def ind_prem_if = false /\
  check_def ind_prem_xor = false.
Proof. repeat split; reflexivity. Qed.

(* ========================================================================= *)
(* #242: pointer subtraction between incompatible pointee types            *)
(* ========================================================================= *)

Definition ptr_sub_spec (f : ctype -> ctype -> option ltype) : Prop :=
  forall t1 t2 ty, f t1 t2 = Some ty ->
    exists u, pointee t1 = Some u /\ pointee t2 = Some u.

Theorem refute_buggy_ptr_minus_incompatible : ~ ptr_sub_spec type_ptr_sub_upstream.
Proof.
  intros H.
  destruct (H (CPtr (CInt IInt)) (CPtr (CInt IChar)) LInteger eq_refl)
    as [u [E1 E2]].
  simpl in E1, E2. congruence.
Qed.

Theorem fixed_ptr_minus_incompatible_satisfies_spec : ptr_sub_spec type_ptr_sub.
Proof.
  intros t1 t2 ty H. exact (proj2 (type_ptr_sub_compatible t1 t2 ty H)).
Qed.

(* ========================================================================= *)
(* Design: implicit int -> unsigned long conversion                         *)
(* ========================================================================= *)

Definition implicit_spec (f : ctype -> ctype -> bool) : Prop :=
  forall t1 t2 v, f t1 t2 = true -> c_in_range t1 v = true -> c_in_range t2 v = true.

Theorem refute_buggy_implicit_int_sign : ~ implicit_spec implicit_int_upstream.
Proof.
  intros H. specialize (H (CInt IInt) (CInt IULong) (-1) eq_refl eq_refl).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_implicit_int_sign_satisfies_spec : implicit_spec implicit_int.
Proof. intros t1 t2 v. apply implicit_ok_preserves. Qed.

(* ========================================================================= *)
(* #57 / #240: Cil.truncateInteger64 on _Bool wraps 256 -> 0 instead of 1    *)
(* ========================================================================= *)

Definition truncate_bool_spec (f : bool -> bool -> Z -> Z -> Z * bool) : Prop :=
  forall signed bits v,
    0 < bits ->
    fits_in_width true signed bits (fst (f true signed bits v)) = true /\
    (v <> 0 -> fst (f true signed bits v) = 1).

Theorem refute_buggy_numeric_coerce_bool_cast_truncate_256 :
  ~ truncate_bool_spec truncate_int_width_upstream.
Proof.
  intros H. destruct (H false 8 256 ltac:(lia)) as [_ Hnz].
  specialize (Hnz ltac:(lia)). vm_compute in Hnz. discriminate.
Qed.

Theorem fixed_numeric_coerce_bool_cast_truncate_satisfies_spec :
  truncate_bool_spec truncate_int_width.
Proof.
  intros signed bits v Hbits. split.
  - apply truncate_int_width_in_range. exact Hbits.
  - apply truncate_int_width_bool_nonzero.
Qed.
