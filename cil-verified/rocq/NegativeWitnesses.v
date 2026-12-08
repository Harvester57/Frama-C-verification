(** * NegativeWitnesses: refutations of the live Frama-C CIL defects

    For every defect confirmed live on Frama-C 35.0~~dev (Bromine, commit
    438c6df4c2) by [../diff/run_diff.sh], this file proves a pair:
    - [refute_buggy_<stem>]: the faithful upstream model violates the
      specification (stated as a negation);
    - [fixed_<stem>_satisfies_spec]: the verified model satisfies it;
    and, where useful, [companion_<stem>_*] theorems on the concrete witness.

    Catalogue (one line per defect; parsed by verify.sh gate 6):

    WITNESS stem=constfold_overflow_wrap class=bug lines=services/ast_queries/cil.ml:3690-3693,services/ast_queries/cil.ml:3847-3853,services/ast_queries/cil.ml:3862-3880,services/ast_queries/cil.ml:3891-3893,services/ast_queries/cil.ml:2499 diff=bug_constfold_overflow_wrap
    WITNESS stem=constfold_absorb_ub class=bug lines=services/ast_queries/cil.ml:3854-3861,services/ast_queries/cil.ml:3881-3884,services/ast_queries/cil.ml:3894-3897,services/ast_queries/cil.ml:3904-3907 diff=bug_constfold_absorb_ub
    WITNESS stem=constfold_int_to_float_double_round class=bug lines=services/ast_queries/cil.ml:3766-3773 diff=bug_constfold_int_to_float_double_round
    WITNESS stem=hexfloat_single_double_round class=bug lines=lib/floating_point/typed_float.ml:424-437,internals/typing/cabs2cil.ml:5756-5760 diff=bug_hexfloat_single_double_round
    WITNESS stem=const_subst_zero_fallback class=bug lines=internals/typing/substitute_const_globals.ml:66-95,internals/typing/substitute_const_globals.ml:15-22 diff=bug_const_subst_zero_fallback
    WITNESS stem=const_subst_volatile class=bug lines=internals/typing/substitute_const_globals.ml:45-58 diff=bug_const_subst_volatile
    WITNESS stem=desig_brace_reinit_stale class=bug lines=internals/typing/cabs2cil.ml:8200-8222,internals/typing/cabs2cil.ml:8262-8278,internals/typing/cabs2cil.ml:2810-2928 diff=bug_desig_brace_reinit_stale
    WITNESS stem=union_multi_designator_rejected class=bug lines=internals/typing/cabs2cil.ml:3084-3105 diff=bug_union_multi_designator_rejected
    WITNESS stem=sizeof_vla_call_rejected class=bug lines=internals/typing/cabs2cil.ml:7062-7071 diff=bug_sizeof_vla_call_rejected

    Paths are relative to [src/kernel/] except [lib/floating_point/],
    relative to [src/].  Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Floats.
From CilVerified Require Import CilTypes CilConstFold CilFloatFold CilInit.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Folded overflow / [MIN / -1] truncated by [kinteger64] (soundness)      *)
(* ========================================================================= *)

(** A folder is sound on constant operands when folding preserves the
    strict C99 meaning (value, or undefined behavior). *)
Definition const_operands_spec (F : expr -> expr) : Prop :=
  forall rho op a b ko k,
    eval x86_64 rho (F (EBin op (EConst a ko) (EConst b ko) ko k)) =
    eval x86_64 rho (EBin op (EConst a ko) (EConst b ko) ko k).

Theorem refute_buggy_constfold_overflow_wrap : ~ const_operands_spec (const_fold_upstream x86_64).
Proof.
  intro H. specialize (H (fun _ => 0) OAdd 2147483647 1 IInt IInt). vm_compute in H. discriminate.
Qed.

Theorem fixed_constfold_overflow_wrap_satisfies_spec : const_operands_spec (const_fold x86_64).
Proof. intros rho op a b ko k. apply const_fold_sound, x86_64_wf. Qed.

(** The four live shapes: [INT_MAX + 1], [INT_MIN / -1], [INT_MIN % -1],
    [1 << 31] and [-INT_MIN]: undefined in C99, folded by upstream to
    [INT_MIN], [INT_MIN], [0], [INT_MIN], [INT_MIN]; never folded by the
    verified folder. *)
Theorem companion_constfold_overflow_wrap_shapes :
  let rho := fun _ : nat => 0 in
  let add := EBin OAdd (EConst 2147483647 IInt) (EConst 1 IInt) IInt IInt in
  let dv := EBin ODiv (EConst (-2147483648) IInt) (EConst (-1) IInt) IInt IInt in
  let md := EBin OMod (EConst (-2147483648) IInt) (EConst (-1) IInt) IInt IInt in
  let sh := EBin OShl (EConst 1 IInt) (EConst 31 IInt) IInt IInt in
  let ng := EUn ONeg (EConst (-2147483648) IInt) IInt in
  eval x86_64 rho add = None /\ const_fold_upstream x86_64 add = EConst (-2147483648) IInt /\
  eval x86_64 rho dv = None /\ const_fold_upstream x86_64 dv = EConst (-2147483648) IInt /\
  eval x86_64 rho md = None /\ const_fold_upstream x86_64 md = EConst 0 IInt /\
  eval x86_64 rho sh = None /\ const_fold_upstream x86_64 sh = EConst (-2147483648) IInt /\
  eval x86_64 rho ng = None /\ const_fold_upstream x86_64 ng = EConst (-2147483648) IInt /\
  const_fold x86_64 add = add /\ const_fold x86_64 dv = dv /\ const_fold x86_64 md = md /\
  const_fold x86_64 sh = sh /\ const_fold x86_64 ng = ng.
Proof. vm_compute. repeat split. Qed.

(* ========================================================================= *)
(* 2. Absorbing rules drop an operand with undefined behavior (soundness)     *)
(* ========================================================================= *)

Definition absorb_spec (F : expr -> expr) : Prop :=
  forall rho op e, eval x86_64 rho (F (EBin op (EConst 0 IInt) e IInt IInt)) =
                   eval x86_64 rho (EBin op (EConst 0 IInt) e IInt IInt).

Definition x_div_0 : expr := EBin ODiv (EVar 0 IInt) (EConst 0 IInt) IInt IInt.

Theorem refute_buggy_constfold_absorb_ub : ~ absorb_spec (const_fold_upstream x86_64).
Proof.
  intro H. specialize (H (fun _ => 0) OMul x_div_0). vm_compute in H. discriminate.
Qed.

Theorem fixed_constfold_absorb_ub_satisfies_spec : absorb_spec (const_fold x86_64).
Proof. intros rho op e. apply const_fold_sound, x86_64_wf. Qed.

(** [0 << (y - 1)] with [y == 0], [0 & (x / 0)]: folded to [0] by upstream. *)
Theorem companion_constfold_absorb_ub_shapes :
  let rho := fun _ : nat => 0 in
  let shl := EBin OShl (EConst 0 IInt) (EBin OSub (EVar 0 IInt) (EConst 1 IInt) IInt IInt) IInt IInt in
  let band := EBin OBAnd (EConst 0 IInt) x_div_0 IInt IInt in
  eval x86_64 rho shl = None /\ const_fold_upstream x86_64 shl = EConst 0 IInt /\
  eval x86_64 rho band = None /\ const_fold_upstream x86_64 band = EConst 0 IInt /\
  const_fold x86_64 (EBin OMul (EConst 0 IInt) (EVar 3 IInt) IInt IInt) = EConst 0 IInt.
Proof. vm_compute. repeat split. Qed.

(* ========================================================================= *)
(* 3. Integer to [float] folded with two roundings (soundness)                *)
(* ========================================================================= *)

(** C99 6.3.1.4p2 / [Cop.sem_cast]: one rounding of the integer value. *)
Definition long_to_single_spec (F : Z -> float32) : Prop :=
  forall n, F n = Float32.of_long (Int64.repr n).

Theorem refute_buggy_constfold_int_to_float_double_round :
  ~ long_to_single_spec fold_long_to_single_upstream.
Proof.
  intro H. pose proof (H dr_witness) as E.
  pose proof long_to_single_witness as [_ [W1 W2]].
  unfold fold_long_to_single in W1. rewrite <- E in W1. rewrite W1 in W2. discriminate.
Qed.

Theorem fixed_constfold_int_to_float_double_round_satisfies_spec :
  long_to_single_spec fold_long_to_single.
Proof. intros n. reflexivity. Qed.

(* ========================================================================= *)
(* 4. Hexadecimal [float] literal rounded through [binary64] (soundness)      *)
(* ========================================================================= *)

(** C99 6.4.4.2p3: the literal is the representable value nearest to the
    exact one ([Float32.from_parsed] = Flocq's correctly rounded parse). *)
Definition hex_single_spec (P : positive -> Z -> float32) : Prop :=
  forall m e, P m e = Float32.from_parsed 2 m e.

Theorem refute_buggy_hexfloat_single_double_round : ~ hex_single_spec parse_hex_single_upstream.
Proof.
  intro H. pose proof (H hex_witness_m hex_witness_e) as E.
  pose proof hex_single_witness as [_ [W1 W2]].
  unfold parse_hex_single in W1. rewrite <- E in W1. rewrite W1 in W2. discriminate.
Qed.

Theorem fixed_hexfloat_single_double_round_satisfies_spec : hex_single_spec parse_hex_single.
Proof. intros m e. reflexivity. Qed.

(* ========================================================================= *)
(* 5. [const] substitution falls back to [0] (soundness, [-constfold])        *)
(* ========================================================================= *)

Definition subst_spec_nonvolatile (S : list cglobal -> rexp -> rexp) : Prop :=
  forall gs vol rho e, Forall (fun g => cg_volatile g = false) gs ->
    eval_r gs vol rho (S gs e) = eval_r gs vol rho e.

Definition gs_tab_nv : list cglobal := [mk_cglobal true false [10; 20; 30]].

Theorem refute_buggy_const_subst_zero_fallback : ~ subst_spec_nonvolatile subst_upstream.
Proof.
  intro H. specialize (H gs_tab_nv (fun _ => 0) (fun _ => 1) (RRead 0 (RVar 0))
                         ltac:(repeat constructor)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_const_subst_zero_fallback_satisfies_spec : subst_spec_nonvolatile subst.
Proof. intros gs vol rho e _. apply subst_sound. Qed.

(** Out of bounds: [tab[5]] is undefined, upstream substitutes [0]. *)
Theorem companion_const_subst_zero_fallback_oob :
  eval_r gs_tab_nv (fun _ => 0) (fun _ => 0) (RRead 0 (RConst 5)) = None /\
  subst_upstream gs_tab_nv (RRead 0 (RConst 5)) = RConst 0 /\
  subst gs_tab_nv (RRead 0 (RConst 5)) = RRead 0 (RConst 5).
Proof. repeat split. Qed.

(* ========================================================================= *)
(* 6. [const volatile] globals substituted (soundness, [-constfold])          *)
(* ========================================================================= *)

Definition subst_spec (S : list cglobal -> rexp -> rexp) : Prop :=
  forall gs vol rho e, eval_r gs vol rho (S gs e) = eval_r gs vol rho e.

Definition gs_hw : list cglobal := [mk_cglobal true true [5]].

Theorem refute_buggy_const_subst_volatile : ~ subst_spec subst_upstream.
Proof.
  intro H. specialize (H gs_hw (fun _ => 7) (fun _ => 0) (RRead 0 (RConst 0))).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_const_subst_volatile_satisfies_spec : subst_spec subst.
Proof. intros gs vol rho e. apply subst_sound. Qed.

(* ========================================================================= *)
(* 7. Brace re-initialization keeps stale sub-initializers (soundness)        *)
(* ========================================================================= *)

(** C11 6.7.9p19 as implemented by gcc and clang: after a brace initializer
    for the member [b] of [struct I { int a; int b[3]; }], [b] holds
    exactly what that brace list gives, whatever came before. *)
Definition reinit_spec (E : otype -> list (list nat * init) -> option oval) : Prop :=
  forall pre inner v v',
    E t_I (pre ++ [([1]%nat, IBrace inner)]) = Some v ->
    E t_I [([1]%nat, IBrace inner)] = Some v' ->
    get_at t_I v [1]%nat = get_at t_I v' [1]%nat.

Theorem refute_buggy_desig_brace_reinit_stale : ~ reinit_spec initialize_upstream.
Proof.
  intro H.
  specialize (H [([1; 1]%nat, IExpr 5)] [([0]%nat, IExpr 7)] (v_I 0 7 5 0) (v_I 0 7 0 0)
                eq_refl eq_refl).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_desig_brace_reinit_stale_satisfies_spec : reinit_spec initialize.
Proof.
  intros pre inner v v' H H'. unfold initialize in H, H'. rewrite elab_brace_go in H, H'.
  rewrite go_items_app in H.
  destruct (go_items true false t_I (if true then zero t_I else zero t_I) pre) as [acc|] eqn:G;
    [|discriminate].
  rewrite go_items_single in H, H'.
  unfold t_I in *.
  destruct acc as [z|vs|act u]; [discriminate| |discriminate].
  change (zero (OStruct [OScalar; OArr 3 OScalar]))
    with (VAgg [VScalar 0; VAgg [VScalar 0; VScalar 0; VScalar 0]]) in H'.
  apply set_struct_step in H as [ti [old [nw [Ti [F1 G1]]]]].
  apply set_struct_step in H' as [ti' [old' [nw' [Ti' [F2 G2]]]]].
  simpl in Ti, Ti'. inversion Ti; inversion Ti'; subst.
  rewrite (elab_brace_independent false _ old old' inner) in F1.
  rewrite F1 in F2. inversion F2; subst. rewrite G1, G2. reflexivity.
Qed.

Theorem companion_desig_brace_reinit_stale_values :
  initialize t_I items_I = Some (v_I 0 7 0 0) /\ initialize_upstream t_I items_I = Some (v_I 0 7 5 0).
Proof. exact desig_reinit_example. Qed.

(* ========================================================================= *)
(* 8. Second designated union member rejected (front-end defect)              *)
(* ========================================================================= *)

Definition union_spec (E : otype -> list (list nat * init) -> option oval) : Prop :=
  forall i j z1 z2, (i < 2)%nat -> (j < 2)%nat ->
    E t_U [([i], IExpr z1); ([j], IExpr z2)] = Some (VUnion (Some j) (VScalar z2)).

Theorem refute_buggy_union_multi_designator_rejected : ~ union_spec initialize_upstream.
Proof.
  intro H. specialize (H 1%nat 0%nat 1 9 ltac:(lia) ltac:(lia)). vm_compute in H. discriminate.
Qed.

Theorem fixed_union_multi_designator_rejected_satisfies_spec : union_spec initialize.
Proof.
  intros i j z1 z2 Hi Hj.
  destruct i as [|[|i]]; [| |lia]; destruct j as [|[|j]]; try lia; reflexivity.
Qed.

(* ========================================================================= *)
(* 9. [sizeof] of a VLA type with a call in its size rejected (front-end)     *)
(* ========================================================================= *)

Definition sizeof_spec (S : Z -> bool -> bool -> Z -> option (Z * nat)) : Prop :=
  forall elem has_call n, S elem true has_call n = Some (elem * n, 1%nat).

Definition sizeof_array_calls (elem : Z) (vla _has_call : bool) (n : Z) : option (Z * nat) :=
  sizeof_array elem vla n.

Theorem refute_buggy_sizeof_vla_call_rejected : ~ sizeof_spec sizeof_array_upstream.
Proof. intro H. specialize (H 4 true 3). vm_compute in H. discriminate. Qed.

Theorem fixed_sizeof_vla_call_rejected_satisfies_spec : sizeof_spec sizeof_array_calls.
Proof. intros elem hc n. reflexivity. Qed.
