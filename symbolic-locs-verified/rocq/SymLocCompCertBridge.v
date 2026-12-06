(** * SymLocCompCertBridge: soundness of SymbolicLocs_core lookups and
    transfer functions against the CompCert Clight semantics.

    This file imports the upstream CompCert 3.18 development directly
    ([compcert.lib.{Integers,Floats}], [compcert.common.{Values,Memory}],
    [compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}]); nothing of
    CompCert is mirrored or re-declared.

    A Clight-level symbolic-location state binds Clight expressions to
    abstract values of the verified Cvalue_core ([CvalTypes.cval]).  Its
    concretization requires every key to evaluate ([Clight.eval_expr]) to a
    [Values.val] that belongs to the bound abstract value.

    - Section 1: [Values.val] to concrete-value bridge.
    - Section 2: determinism of Clight evaluation and the [Mem.store] frame.
    - Section 3: Clight-level states, lookup soundness.
    - Section 4: statements over terminating [ClightBigstep.exec_stmt]:
      [Sskip], [Sbreak], [Scontinue], [Sset], [Sassign], [Ssequence],
      [Sifthenelse], [Sloop].
    - Section 5: worked Clight examples.

    The generic CompCert lemmas of Section 2 and the big-step induction of
    Section 4 follow the proofs of the sibling stage [equality-verified]
    (which this stage does not depend on). *)

From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.Binary IEEE754.Bits.
From compcert.lib Require Import Coqlib Maps Integers Floats.
From compcert.common Require Import AST Values Memory Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice.
From SymbolicLocsVerified Require SymLocTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Value bridge ([Values.val] to [CvalTypes.cval_conc])           *)
(** ========================================================================= *)

(** The concrete value of the verified model denoted by a CompCert value
    of C type [ty].  Integers are read with the signedness of [ty]; a
    pointer [Vptr b ofs] is the address of base [Zpos b] at byte offset
    [Ptrofs.unsigned ofs]. *)
Definition conc_of_val (ty : type) (v : val) : option CvalTypes.cval_conc :=
  match v, ty with
  | Vint i, Tint _ Signed _ => Some (CvalTypes.CCInt (Int.signed i))
  | Vint i, Tint _ Unsigned _ => Some (CvalTypes.CCInt (Int.unsigned i))
  | Vlong l, Tlong Signed _ => Some (CvalTypes.CCInt (Int64.signed l))
  | Vlong l, Tlong Unsigned _ => Some (CvalTypes.CCInt (Int64.unsigned l))
  | Vfloat f, Tfloat F64 _ => Some (CvalTypes.CCFloat64 (B2BSN 53 1024 f))
  | Vsingle f, Tfloat F32 _ => Some (CvalTypes.CCFloat32 (B2BSN 24 128 f))
  | Vptr b ofs, Tpointer _ _ => Some (CvalTypes.CCPtr (Zpos b) (Ptrofs.unsigned ofs))
  | _, _ => None
  end.

(** [v], of type [ty], belongs to the abstract value [av]. *)
Definition val_in_aval (ty : type) (v : val) (av : CvalTypes.cval) : Prop :=
  exists c, conc_of_val ty v = Some c /\ CvalTypes.gamma_cval av c.

Theorem conc_of_val_int_signed : forall i sz a,
  conc_of_val (Tint sz Signed a) (Vint i) = Some (CvalTypes.CCInt (Int.signed i)).
Proof. reflexivity. Qed.

Theorem conc_of_val_ptr : forall b ofs t a,
  conc_of_val (Tpointer t a) (Vptr b ofs) =
  Some (CvalTypes.CCPtr (Zpos b) (Ptrofs.unsigned ofs)).
Proof. reflexivity. Qed.

(** Pointer bases are never the null base. *)
Theorem conc_of_val_ptr_base_positive : forall ty v b ofs,
  conc_of_val ty v = Some (CvalTypes.CCPtr b ofs) -> 0 < b.
Proof.
  intros ty v b ofs H.
  destruct v, ty; simpl in H; try discriminate;
    try (destruct s; discriminate); try (destruct f0; discriminate);
    try (destruct f; discriminate).
  inversion H. lia.
Qed.

(** IEEE-754 signed zeros stay distinct through the bridge, in both
    formats. *)
Theorem conc_of_val_float_signed_zeros_distinct : forall a,
  conc_of_val (Tfloat F64 a) (Vfloat (B754_zero 53 1024 false)) <>
  conc_of_val (Tfloat F64 a) (Vfloat (B754_zero 53 1024 true)).
Proof. intros a H. simpl in H. inversion H. Qed.

Theorem conc_of_val_single_signed_zeros_distinct : forall a,
  conc_of_val (Tfloat F32 a) (Vsingle (B754_zero 24 128 false)) <>
  conc_of_val (Tfloat F32 a) (Vsingle (B754_zero 24 128 true)).
Proof. intros a H. simpl in H. inversion H. Qed.

(** An integer read through an unsigned type differs from the signed
    reading of the same bits (width and signedness are part of the key's
    value). *)
Theorem conc_of_val_signedness_matters :
  conc_of_val (Tint I32 Signed noattr) (Vint Int.mone) <>
  conc_of_val (Tint I32 Unsigned noattr) (Vint Int.mone).
Proof. intro H. vm_compute in H. discriminate. Qed.

(** Abstract join over-approximates membership. *)
Theorem val_in_aval_join_l : forall sc ty v av1 av2,
  CvalTypes.wf_cval sc av1 -> CvalTypes.wf_cval sc av2 ->
  val_in_aval ty v av1 -> val_in_aval ty v (CvalLattice.cv_join sc av1 av2).
Proof.
  intros sc ty v av1 av2 H1 H2 [c [Hc Hg]]. exists c. split; [exact Hc |].
  apply CvalLattice.cv_join_sound; [exact H1 | exact H2 | left; exact Hg].
Qed.

Theorem val_in_aval_join_r : forall sc ty v av1 av2,
  CvalTypes.wf_cval sc av1 -> CvalTypes.wf_cval sc av2 ->
  val_in_aval ty v av2 -> val_in_aval ty v (CvalLattice.cv_join sc av1 av2).
Proof.
  intros sc ty v av1 av2 H1 H2 [c [Hc Hg]]. exists c. split; [exact Hc |].
  apply CvalLattice.cv_join_sound; [exact H1 | exact H2 | right; exact Hg].
Qed.

(** ========================================================================= *)
(** Section 2: Determinism and the [Mem.store] frame                          *)
(** ========================================================================= *)

(** Determinism of [Clight.eval_expr] and [Clight.eval_lvalue]. *)
Lemma deref_loc_det : forall ty m b ofs bf v1 v2,
  deref_loc ty m b ofs bf v1 ->
  deref_loc ty m b ofs bf v2 ->
  v1 = v2.
Proof.
  intros ty m b ofs bf v1 v2 H1 H2.
  inversion H1; inversion H2; subst; try congruence.
  match goal with
  | Ha : load_bitfield _ _ _ _ _ _ _ v1, Hb : load_bitfield _ _ _ _ _ _ _ v2 |- _ =>
      inversion Ha; inversion Hb; subst; congruence
  end.
Qed.

Lemma eval_expr_lvalue_det : forall ge e le m,
  (forall a v1, eval_expr ge e le m a v1 ->
     forall v2, eval_expr ge e le m a v2 -> v1 = v2) /\
  (forall a b1 o1 bf1, eval_lvalue ge e le m a b1 o1 bf1 ->
     forall b2 o2 bf2, eval_lvalue ge e le m a b2 o2 bf2 ->
     b1 = b2 /\ o1 = o2 /\ bf1 = bf2).
Proof.
  intros ge e le m.
  apply eval_expr_lvalue_ind.
  - intros i ty v2 H2. inversion H2; subst; [reflexivity | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros f ty v2 H2. inversion H2; subst; [reflexivity | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros f ty v2 H2. inversion H2; subst; [reflexivity | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros i ty v2 H2. inversion H2; subst; [reflexivity | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros id ty v Hle v2 H2. inversion H2; subst; [congruence | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros a ty loc ofs Hlv IH v2 H2.
    inversion H2 as [ | | | | | a' ty' loc' ofs' Hlv' | | | | | | a' loc' ofs' bf' v' Hlv' ]; subst;
      [| inversion Hlv'].
    destruct (IH _ _ _ Hlv') as [Hb [Ho _]]. subst. reflexivity.
  - intros op a ty v1 v Hev IH Hop v2 H2.
    inversion H2 as [ | | | | | | op' a' ty' v1' v' Hev' Hop' | | | | | a' loc' ofs' bf' v' Hlv' ]; subst;
      [| inversion Hlv'].
    pose proof (IH _ Hev') as Hv1. subst. congruence.
  - intros op a1 a2 ty v1 v2 v Hev1 IH1 Hev2 IH2 Hop v' H'.
    inversion H' as [ | | | | | | | op' a1' a2' ty' v1' v2' v'' Hev1' Hev2' Hop' | | | | a' loc' ofs' bf' v'' Hlv' ]; subst;
      [| inversion Hlv'].
    pose proof (IH1 _ Hev1') as Hv1. pose proof (IH2 _ Hev2') as Hv2. subst. congruence.
  - intros a ty v1 v Hev IH Hc v2 H2.
    inversion H2 as [ | | | | | | | | a' ty' v1' v' Hev' Hc' | | | a' loc' ofs' bf' v' Hlv' ]; subst;
      [| inversion Hlv'].
    pose proof (IH _ Hev') as Hv1. subst. congruence.
  - intros ty1 ty v2 H2. inversion H2; subst; [reflexivity | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros ty1 ty v2 H2. inversion H2; subst; [reflexivity | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros a loc ofs bf v Hlv IH Hd v2 H2.
    inversion H2 as [ | | | | | | | | | | | a' loc' ofs' bf' v' Hlv' Hd' ]; subst;
      try (inversion Hlv; fail).
    destruct (IH _ _ _ Hlv') as [Hb [Ho Hbf]]. subst.
    eapply deref_loc_det; eassumption.
  - intros id l ty He b2 o2 bf2 H2. inversion H2; subst; [repeat split; congruence | congruence].
  - intros id l ty He Hg b2 o2 bf2 H2. inversion H2; subst; [congruence | repeat split; congruence].
  - intros a ty l ofs Hev IH b2 o2 bf2 H2.
    inversion H2 as [ | | a' ty' l' ofs' Hev' | | ]; subst.
    pose proof (IH _ Hev') as Hv. inversion Hv; subst. repeat split.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo b2 o2 bf2 H2.
    inversion H2 as [ | | | a' i' ty' l' ofs' id' co' att' delta' bf' Hev' Hty' Hco' Hfo' | a' i' ty' l' ofs' id' co' att' delta' bf' Hev' Hty' ]; subst;
      try congruence.
    pose proof (IH _ Hev') as Hv. inversion Hv; subst.
    assert (id' = id) by congruence. subst id'.
    assert (co' = co) by congruence. subst co'.
    rewrite Hfo in Hfo'. inversion Hfo'; subst. repeat split.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo b2 o2 bf2 H2.
    inversion H2 as [ | | | a' i' ty' l' ofs' id' co' att' delta' bf' Hev' Hty' | a' i' ty' l' ofs' id' co' att' delta' bf' Hev' Hty' Hco' Hfo' ]; subst;
      try congruence.
    pose proof (IH _ Hev') as Hv. inversion Hv; subst.
    assert (id' = id) by congruence. subst id'.
    assert (co' = co) by congruence. subst co'.
    rewrite Hfo in Hfo'. inversion Hfo'; subst. repeat split.
Qed.

Theorem eval_expr_det : forall ge e le m a v1 v2,
  eval_expr ge e le m a v1 ->
  eval_expr ge e le m a v2 ->
  v1 = v2.
Proof.
  intros ge e le m a v1 v2 H1 H2.
  exact (proj1 (eval_expr_lvalue_det ge e le m) a v1 H1 v2 H2).
Qed.

Theorem eval_lvalue_det : forall ge e le m a b1 o1 bf1 b2 o2 bf2,
  eval_lvalue ge e le m a b1 o1 bf1 ->
  eval_lvalue ge e le m a b2 o2 bf2 ->
  b1 = b2 /\ o1 = o2 /\ bf1 = bf2.
Proof.
  intros ge e le m a b1 o1 bf1 b2 o2 bf2 H1 H2.
  exact (proj2 (eval_expr_lvalue_det ge e le m) a b1 o1 bf1 H1 b2 o2 bf2 H2).
Qed.

(** [Mem.store] preserves permissions, hence [Mem.valid_pointer],
    [Mem.weak_valid_pointer], and all [Cop] operations. *)
Lemma valid_pointer_store_eq : forall chunk m b ofs v m' b' ofs',
  Mem.store chunk m b ofs v = Some m' ->
  Mem.valid_pointer m' b' ofs' = Mem.valid_pointer m b' ofs'.
Proof.
  intros chunk m b ofs v m' b' ofs' Hst.
  destruct (Mem.valid_pointer m' b' ofs') eqn:E1;
  destruct (Mem.valid_pointer m b' ofs') eqn:E2; try reflexivity.
  - apply Mem.valid_pointer_nonempty_perm in E1.
    pose proof (Mem.perm_store_2 _ _ _ _ _ _ Hst _ _ _ _ E1) as Hp.
    apply Mem.valid_pointer_nonempty_perm in Hp. congruence.
  - apply Mem.valid_pointer_nonempty_perm in E2.
    pose proof (Mem.perm_store_1 _ _ _ _ _ _ Hst _ _ _ _ E2) as Hp.
    apply Mem.valid_pointer_nonempty_perm in Hp. congruence.
Qed.

Lemma weak_valid_pointer_store_eq : forall chunk m b ofs v m' b' ofs',
  Mem.store chunk m b ofs v = Some m' ->
  Mem.weak_valid_pointer m' b' ofs' = Mem.weak_valid_pointer m b' ofs'.
Proof.
  intros chunk m b ofs v m' b' ofs' Hst.
  unfold Mem.weak_valid_pointer.
  rewrite !(valid_pointer_store_eq _ _ _ _ _ _ _ _ Hst).
  reflexivity.
Qed.

Lemma cmplu_bool_ext : forall (vp1 vp2 : block -> Z -> bool) c v1 v2,
  (forall b ofs, vp1 b ofs = vp2 b ofs) ->
  Val.cmplu_bool vp1 c v1 v2 = Val.cmplu_bool vp2 c v1 v2.
Proof.
  intros vp1 vp2 c v1 v2 Hext.
  destruct v1, v2; simpl; try reflexivity;
    repeat rewrite Hext; reflexivity.
Qed.

Lemma cmpu_bool_ext : forall (vp1 vp2 : block -> Z -> bool) c v1 v2,
  (forall b ofs, vp1 b ofs = vp2 b ofs) ->
  Val.cmpu_bool vp1 c v1 v2 = Val.cmpu_bool vp2 c v1 v2.
Proof.
  intros vp1 vp2 c v1 v2 Hext.
  destruct v1, v2; simpl; try reflexivity;
    repeat rewrite Hext; reflexivity.
Qed.

Lemma sem_cast_store_eq : forall chunk m b ofs v m' x t1 t2,
  Mem.store chunk m b ofs v = Some m' ->
  Cop.sem_cast x t1 t2 m' = Cop.sem_cast x t1 t2 m.
Proof.
  intros chunk m b ofs v m' x t1 t2 Hst.
  unfold Cop.sem_cast.
  destruct (classify_cast t1 t2); destruct x; try reflexivity;
    rewrite (weak_valid_pointer_store_eq _ _ _ _ _ _ _ _ Hst); reflexivity.
Qed.

Lemma bool_val_store_eq : forall chunk m b ofs v m' x ty,
  Mem.store chunk m b ofs v = Some m' ->
  Cop.bool_val x ty m' = Cop.bool_val x ty m.
Proof.
  intros chunk m b ofs v m' x ty Hst.
  unfold Cop.bool_val.
  destruct (classify_bool ty); destruct x; try reflexivity;
    rewrite (weak_valid_pointer_store_eq _ _ _ _ _ _ _ _ Hst); reflexivity.
Qed.

Lemma sem_unary_operation_store_eq : forall chunk m b ofs v m' op x ty,
  Mem.store chunk m b ofs v = Some m' ->
  Cop.sem_unary_operation op x ty m' = Cop.sem_unary_operation op x ty m.
Proof.
  intros chunk m b ofs v m' op x ty Hst.
  destruct op; simpl; try reflexivity.
  unfold Cop.sem_notbool. rewrite (bool_val_store_eq _ _ _ _ _ _ _ _ Hst). reflexivity.
Qed.

Lemma sem_binarith_store_eq : forall chunk m b ofs v m'
    sem_int sem_long sem_float sem_single v1 t1 v2 t2,
  Mem.store chunk m b ofs v = Some m' ->
  Cop.sem_binarith sem_int sem_long sem_float sem_single v1 t1 v2 t2 m' =
  Cop.sem_binarith sem_int sem_long sem_float sem_single v1 t1 v2 t2 m.
Proof.
  intros chunk m b ofs v m' si sl sf ss v1 t1 v2 t2 Hst.
  unfold Cop.sem_binarith.
  rewrite !(sem_cast_store_eq _ _ _ _ _ _ _ _ _ Hst).
  reflexivity.
Qed.

Lemma cmp_ptr_store_eq : forall chunk m b ofs v m' c v1 v2,
  Mem.store chunk m b ofs v = Some m' ->
  Cop.cmp_ptr m' c v1 v2 = Cop.cmp_ptr m c v1 v2.
Proof.
  intros chunk m b ofs v m' c v1 v2 Hst.
  unfold Cop.cmp_ptr.
  destruct Archi.ptr64.
  - rewrite (cmplu_bool_ext (Mem.valid_pointer m') (Mem.valid_pointer m) c v1 v2
               (fun b' ofs' => valid_pointer_store_eq _ _ _ _ _ _ b' ofs' Hst)). reflexivity.
  - rewrite (cmpu_bool_ext (Mem.valid_pointer m') (Mem.valid_pointer m) c v1 v2
               (fun b' ofs' => valid_pointer_store_eq _ _ _ _ _ _ b' ofs' Hst)). reflexivity.
Qed.

Lemma sem_binary_operation_store_eq : forall chunk m b ofs v m' ge op v1 t1 v2 t2,
  Mem.store chunk m b ofs v = Some m' ->
  Cop.sem_binary_operation ge op v1 t1 v2 t2 m' =
  Cop.sem_binary_operation ge op v1 t1 v2 t2 m.
Proof.
  intros chunk m b ofs v m' ge op v1 t1 v2 t2 Hst.
  destruct op; simpl;
    try (unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod,
                Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr,
                Cop.sem_cmp;
         repeat match goal with
         | |- context [Cop.sem_binarith _ _ _ _ _ _ _ _ m'] =>
             rewrite (sem_binarith_store_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hst)
         | |- context [Cop.cmp_ptr m'] =>
             rewrite (cmp_ptr_store_eq _ _ _ _ _ _ _ _ _ Hst)
         | |- match ?x with _ => _ end = match ?x with _ => _ end => destruct x
         end; reflexivity).
Qed.

(** Memory cell disjointness and [Mem.load] / [Mem.store] frame separation. *)
Definition cell_disjoint (b1 : block) (ofs1 len1 : Z)
    (b2 : block) (ofs2 len2 : Z) : Prop :=
  b1 <> b2 \/ ofs1 + len1 <= ofs2 \/ ofs2 + len2 <= ofs1.

Theorem mem_load_store_disjoint : forall chunk m b ofs v m' chunk' b' ofs',
  Mem.store chunk m b ofs v = Some m' ->
  cell_disjoint b' ofs' (size_chunk chunk') b ofs (size_chunk chunk) ->
  Mem.load chunk' m' b' ofs' = Mem.load chunk' m b' ofs'.
Proof.
  intros chunk m b ofs v m' chunk' b' ofs' Hst Hdisj.
  eapply Mem.load_store_other; eassumption.
Qed.

(** Footprint disjointness of a Clight expression (and lvalue) from a written
    memory cell [(bw, ofsw, lenw)] in state [(ge, e, le, m)]. *)
Inductive expr_disjoint_cell (ge : genv) (e : env) (le : temp_env) (m : mem)
    (bw : block) (ofsw lenw : Z) : expr -> Prop :=
| edc_const_int : forall i ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Econst_int i ty)
| edc_const_float : forall f ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Econst_float f ty)
| edc_const_single : forall f ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Econst_single f ty)
| edc_const_long : forall i ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Econst_long i ty)
| edc_tempvar : forall id ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Etempvar id ty)
| edc_sizeof : forall ty1 ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Esizeof ty1 ty)
| edc_alignof : forall ty1 ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Ealignof ty1 ty)
| edc_addrof : forall a ty,
    lval_disjoint_cell ge e le m bw ofsw lenw a ->
    expr_disjoint_cell ge e le m bw ofsw lenw (Eaddrof a ty)
| edc_unop : forall op a ty,
    expr_disjoint_cell ge e le m bw ofsw lenw a ->
    expr_disjoint_cell ge e le m bw ofsw lenw (Eunop op a ty)
| edc_binop : forall op a1 a2 ty,
    expr_disjoint_cell ge e le m bw ofsw lenw a1 ->
    expr_disjoint_cell ge e le m bw ofsw lenw a2 ->
    expr_disjoint_cell ge e le m bw ofsw lenw (Ebinop op a1 a2 ty)
| edc_cast : forall a ty,
    expr_disjoint_cell ge e le m bw ofsw lenw a ->
    expr_disjoint_cell ge e le m bw ofsw lenw (Ecast a ty)
| edc_lvalue_by_value : forall a chunk,
    access_mode (typeof a) = By_value chunk ->
    lval_disjoint_cell ge e le m bw ofsw lenw a ->
    (forall b ofs bf,
       eval_lvalue ge e le m a b ofs bf ->
       bf = Full /\ cell_disjoint b (Ptrofs.unsigned ofs) (size_chunk chunk) bw ofsw lenw) ->
    expr_disjoint_cell ge e le m bw ofsw lenw a
| edc_lvalue_by_ref : forall a,
    (access_mode (typeof a) = By_reference \/ access_mode (typeof a) = By_copy) ->
    lval_disjoint_cell ge e le m bw ofsw lenw a ->
    (forall b ofs bf, eval_lvalue ge e le m a b ofs bf -> bf = Full) ->
    expr_disjoint_cell ge e le m bw ofsw lenw a
with lval_disjoint_cell (ge : genv) (e : env) (le : temp_env) (m : mem)
    (bw : block) (ofsw lenw : Z) : expr -> Prop :=
| ldc_var : forall id ty,
    lval_disjoint_cell ge e le m bw ofsw lenw (Evar id ty)
| ldc_deref : forall a ty,
    expr_disjoint_cell ge e le m bw ofsw lenw a ->
    lval_disjoint_cell ge e le m bw ofsw lenw (Ederef a ty)
| ldc_field : forall a i ty,
    expr_disjoint_cell ge e le m bw ofsw lenw a ->
    lval_disjoint_cell ge e le m bw ofsw lenw (Efield a i ty).

(** Forward preservation: [Mem.store] preserves [eval_expr] and [eval_lvalue]
    on any expression/lvalue disjoint from the written cell. *)
Lemma eval_expr_lvalue_store_preserve : forall ge e le m chunk bw ofsw vw m',
  Mem.store chunk m bw ofsw vw = Some m' ->
  (forall a v, eval_expr ge e le m a v ->
     expr_disjoint_cell ge e le m bw ofsw (size_chunk chunk) a ->
     eval_expr ge e le m' a v) /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf ->
     lval_disjoint_cell ge e le m bw ofsw (size_chunk chunk) a ->
     eval_lvalue ge e le m' a b ofs bf).
Proof.
  intros ge e le m chunk bw ofsw vw m' Hst.
  apply eval_expr_lvalue_ind.
  - intros; constructor.
  - intros; constructor.
  - intros; constructor.
  - intros; constructor.
  - intros id ty v Hle _; constructor; exact Hle.
  - intros a ty loc ofs Hlv IH Hd.
    inversion Hd as [ | | | | | | | a' ty' Hdlv | | | | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    constructor. apply IH. exact Hdlv.
  - intros op a ty v1 v Hev IH Hop Hd.
    inversion Hd as [ | | | | | | | | op' a' ty' Hda | | | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    econstructor.
    + apply IH. exact Hda.
    + rewrite (sem_unary_operation_store_eq _ _ _ _ _ _ _ _ _ Hst). exact Hop.
  - intros op a1 a2 ty v1 v2 v Hev1 IH1 Hev2 IH2 Hop Hd.
    inversion Hd as [ | | | | | | | | | op' a1' a2' ty' Hda1 Hda2 | | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    econstructor.
    + apply IH1. exact Hda1.
    + apply IH2. exact Hda2.
    + rewrite (sem_binary_operation_store_eq _ _ _ _ _ _ _ _ _ _ _ _ Hst). exact Hop.
  - intros a ty v1 v Hev IH Hc Hd.
    inversion Hd as [ | | | | | | | | | | a' ty' Hda | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    econstructor.
    + apply IH. exact Hda.
    + rewrite (sem_cast_store_eq _ _ _ _ _ _ _ _ _ Hst). exact Hc.
  - intros; constructor.
  - intros; constructor.
  - intros a loc ofs bf v Hlv IH Hderef Hd.
    inversion Hd as [ | | | | | | | | | | | a' ch' Hmode Hdlv Hdisj_all | a' Hmode Hdlv Hbf_all ]; subst;
      try (inversion Hlv; fail).
    + destruct (Hdisj_all _ _ _ Hlv) as [Hbf Hdisj]. subst bf.
      eapply eval_Elvalue; [apply IH; exact Hdlv |].
      inversion Hderef as [ch'' v'' Hmode'' Hld | | | ]; subst; try congruence.
      eapply deref_loc_value; [exact Hmode'' |].
      unfold Mem.loadv in *.
      assert (ch'' = ch') by congruence. subst ch''.
      rewrite (mem_load_store_disjoint _ _ _ _ _ _ _ _ _ Hst Hdisj). exact Hld.
    + pose proof (Hbf_all _ _ _ Hlv) as Hbf. subst bf.
      eapply eval_Elvalue; [apply IH; exact Hdlv |].
      destruct Hmode as [Href | Hcopy];
        inversion Hderef; subst; try congruence.
      * apply deref_loc_reference. assumption.
      * apply deref_loc_copy. assumption.
  - intros id l ty He _. eapply eval_Evar_local. exact He.
  - intros id l ty He Hg _. eapply eval_Evar_global; eassumption.
  - intros a ty l ofs Hev IH Hd.
    inversion Hd as [ | a' ty' Hda | ]; subst.
    constructor. apply IH. exact Hda.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo Hd.
    inversion Hd as [ | | a' i' ty' Hda ]; subst.
    eapply eval_Efield_struct; eauto.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo Hd.
    inversion Hd as [ | | a' i' ty' Hda ]; subst.
    eapply eval_Efield_union; eauto.
Qed.

(** Backward reflection: if an expression/lvalue disjoint from the written
    cell evaluates in [m'], it already evaluated to the same value in [m]. *)
Lemma eval_expr_lvalue_store_reflect : forall ge e le m chunk bw ofsw vw m',
  Mem.store chunk m bw ofsw vw = Some m' ->
  (forall a v, eval_expr ge e le m' a v ->
     expr_disjoint_cell ge e le m bw ofsw (size_chunk chunk) a ->
     eval_expr ge e le m a v) /\
  (forall a b ofs bf, eval_lvalue ge e le m' a b ofs bf ->
     lval_disjoint_cell ge e le m bw ofsw (size_chunk chunk) a ->
     eval_lvalue ge e le m a b ofs bf).
Proof.
  intros ge e le m chunk bw ofsw vw m' Hst.
  apply eval_expr_lvalue_ind.
  - intros; constructor.
  - intros; constructor.
  - intros; constructor.
  - intros; constructor.
  - intros id ty v Hle _; constructor; exact Hle.
  - intros a ty loc ofs Hlv IH Hd.
    inversion Hd as [ | | | | | | | a' ty' Hdlv | | | | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    constructor. apply IH. exact Hdlv.
  - intros op a ty v1 v Hev IH Hop Hd.
    inversion Hd as [ | | | | | | | | op' a' ty' Hda | | | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    econstructor.
    + apply IH. exact Hda.
    + rewrite <- (sem_unary_operation_store_eq _ _ _ _ _ _ _ _ _ Hst). exact Hop.
  - intros op a1 a2 ty v1 v2 v Hev1 IH1 Hev2 IH2 Hop Hd.
    inversion Hd as [ | | | | | | | | | op' a1' a2' ty' Hda1 Hda2 | | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    econstructor.
    + apply IH1. exact Hda1.
    + apply IH2. exact Hda2.
    + rewrite <- (sem_binary_operation_store_eq _ _ _ _ _ _ _ _ _ _ _ _ Hst). exact Hop.
  - intros a ty v1 v Hev IH Hc Hd.
    inversion Hd as [ | | | | | | | | | | a' ty' Hda | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    econstructor.
    + apply IH. exact Hda.
    + rewrite <- (sem_cast_store_eq _ _ _ _ _ _ _ _ _ Hst). exact Hc.
  - intros; constructor.
  - intros; constructor.
  - intros a loc ofs bf v Hlv IH Hderef Hd.
    inversion Hd as [ | | | | | | | | | | | a' ch' Hmode Hdlv Hdisj_all | a' Hmode Hdlv Hbf_all ]; subst;
      try (inversion Hlv; fail).
    + pose proof (IH Hdlv) as Hlv_m.
      destruct (Hdisj_all _ _ _ Hlv_m) as [Hbf Hdisj]. subst bf.
      eapply eval_Elvalue; [exact Hlv_m |].
      inversion Hderef as [ch'' v'' Hmode'' Hld | | | ]; subst; try congruence.
      eapply deref_loc_value; [exact Hmode'' |].
      unfold Mem.loadv in *.
      assert (ch'' = ch') by congruence. subst ch''.
      rewrite <- (mem_load_store_disjoint _ _ _ _ _ _ _ _ _ Hst Hdisj). exact Hld.
    + pose proof (IH Hdlv) as Hlv_m.
      pose proof (Hbf_all _ _ _ Hlv_m) as Hbf. subst bf.
      eapply eval_Elvalue; [exact Hlv_m |].
      destruct Hmode as [Href | Hcopy];
        inversion Hderef; subst; try congruence.
      * apply deref_loc_reference. assumption.
      * apply deref_loc_copy. assumption.
  - intros id l ty He _. eapply eval_Evar_local. exact He.
  - intros id l ty He Hg _. eapply eval_Evar_global; eassumption.
  - intros a ty l ofs Hev IH Hd.
    inversion Hd as [ | a' ty' Hda | ]; subst.
    constructor. apply IH. exact Hda.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo Hd.
    inversion Hd as [ | | a' i' ty' Hda ]; subst.
    eapply eval_Efield_struct; eauto.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo Hd.
    inversion Hd as [ | | a' i' ty' Hda ]; subst.
    eapply eval_Efield_union; eauto.
Qed.

Theorem eval_expr_store_iff : forall ge e le m chunk bw ofsw vw m' a v,
  Mem.store chunk m bw ofsw vw = Some m' ->
  expr_disjoint_cell ge e le m bw ofsw (size_chunk chunk) a ->
  (eval_expr ge e le m' a v <-> eval_expr ge e le m a v).
Proof.
  intros ge e le m chunk bw ofsw vw m' a v Hst Hdisj.
  split; intro H.
  - exact (proj1 (eval_expr_lvalue_store_reflect ge e le m chunk bw ofsw vw m' Hst) a v H Hdisj).
  - exact (proj1 (eval_expr_lvalue_store_preserve ge e le m chunk bw ofsw vw m' Hst) a v H Hdisj).
Qed.

(** [Val.load_result] is the identity on full-width scalar values of the
    matching memory chunk. *)
Lemma load_result_id_int32 : forall i, Val.load_result Mint32 (Vint i) = Vint i.
Proof. reflexivity. Qed.

Lemma load_result_id_int64 : forall l, Val.load_result Mint64 (Vlong l) = Vlong l.
Proof. reflexivity. Qed.

Lemma load_result_id_float64 : forall f, Val.load_result Mfloat64 (Vfloat f) = Vfloat f.
Proof. reflexivity. Qed.

Lemma load_result_id_float32 : forall f, Val.load_result Mfloat32 (Vsingle f) = Vsingle f.
Proof. reflexivity. Qed.

Lemma load_result_id_ptr : forall b ofs,
  Archi.ptr64 = true ->
  Val.load_result Mptr (Vptr b ofs) = Vptr b ofs.
Proof.
  intros b ofs H64. unfold Mptr. rewrite H64. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: Clight-level symbolic-location states                          *)
(** ========================================================================= *)

Definition clight_sl_state : Type := list (expr * CvalTypes.cval).

Definition clight_binding_holds (ge : genv) (e : env) (le : temp_env) (m : mem)
    (kv : expr * CvalTypes.cval) : Prop :=
  exists v, eval_expr ge e le m (fst kv) v /\ val_in_aval (typeof (fst kv)) v (snd kv).

(** Concretization: every key evaluates, to a value of its abstract value. *)
Definition clight_gamma (ge : genv) (e : env) (le : temp_env) (m : mem)
    (s : clight_sl_state) : Prop :=
  Forall (clight_binding_holds ge e le m) s.

(** Lookup soundness ([extract_lval] / [extract_expr]): any Clight
    evaluation of a bound key yields a value of the bound abstract value. *)
Theorem bridge_lookup_sound : forall ge e le m s a av v,
  clight_gamma ge e le m s ->
  In (a, av) s ->
  eval_expr ge e le m a v ->
  val_in_aval (typeof a) v av.
Proof.
  intros ge e le m s a av v Hg Hin Hev.
  unfold clight_gamma in Hg. rewrite Forall_forall in Hg.
  destruct (Hg _ Hin) as [v' [Hev' Hv']]. simpl in Hev', Hv'.
  rewrite (eval_expr_det ge e le m a v v' Hev Hev'). exact Hv'.
Qed.

(** A bound key evaluates without error (the lookup reports no alarm). *)
Theorem bridge_lookup_evaluates : forall ge e le m s a av,
  clight_gamma ge e le m s ->
  In (a, av) s ->
  exists v, eval_expr ge e le m a v /\ val_in_aval (typeof a) v av.
Proof.
  intros ge e le m s a av Hg Hin.
  unfold clight_gamma in Hg. rewrite Forall_forall in Hg.
  exact (Hg _ Hin).
Qed.

(** A pointer read through a bound key is never the null base. *)
Theorem bridge_lookup_pointer_base : forall ge e le m s a av b ofs,
  clight_gamma ge e le m s ->
  In (a, av) s ->
  eval_expr ge e le m a (Vptr b ofs) ->
  exists c, conc_of_val (typeof a) (Vptr b ofs) = Some c /\ CvalTypes.gamma_cval av c.
Proof.
  intros ge e le m s a av b ofs Hg Hin Hev.
  exact (bridge_lookup_sound ge e le m s a av (Vptr b ofs) Hg Hin Hev).
Qed.

Definition clight_filter (p : expr -> bool) (s : clight_sl_state) : clight_sl_state :=
  filter (fun kv => p (fst kv)) s.

Lemma clight_gamma_incl : forall ge e le m s1 s2,
  (forall kv, In kv s2 -> In kv s1) ->
  clight_gamma ge e le m s1 -> clight_gamma ge e le m s2.
Proof.
  intros ge e le m s1 s2 Hincl Hg. unfold clight_gamma in *.
  rewrite Forall_forall in *. intros kv Hin. exact (Hg kv (Hincl kv Hin)).
Qed.

Lemma clight_gamma_filter : forall ge e le m p s,
  clight_gamma ge e le m s -> clight_gamma ge e le m (clight_filter p s).
Proof.
  intros ge e le m p s. apply clight_gamma_incl.
  intros kv Hin. unfold clight_filter in Hin. apply filter_In in Hin. exact (proj1 Hin).
Qed.

Lemma clight_gamma_cons : forall ge e le m a av s v,
  eval_expr ge e le m a v -> val_in_aval (typeof a) v av ->
  clight_gamma ge e le m s ->
  clight_gamma ge e le m ((a, av) :: s).
Proof.
  intros ge e le m a av s v Hev Hv Hg. constructor; [| exact Hg].
  exists v. split; assumption.
Qed.

(** Join of two states: the keys bound in both, with joined values
    ([Memory.join] keeps the intersection of the keys). *)
Fixpoint clight_find (eqb : expr -> expr -> bool) (a : expr) (s : clight_sl_state)
    : option CvalTypes.cval :=
  match s with
  | [] => None
  | (a', av) :: r => if eqb a a' then Some av else clight_find eqb a r
  end.

Definition clight_join (eqb : expr -> expr -> bool) (sc : Z)
    (s1 s2 : clight_sl_state) : clight_sl_state :=
  flat_map (fun kv =>
    match clight_find eqb (fst kv) s2 with
    | Some av2 => [(fst kv, CvalLattice.cv_join sc (snd kv) av2)]
    | None => []
    end) s1.

Lemma clight_find_In : forall eqb a s av,
  (forall x y, eqb x y = true -> x = y) ->
  clight_find eqb a s = Some av -> In (a, av) s.
Proof.
  intros eqb a s av Heq. induction s as [| [a' av'] r IH]; simpl; intro H.
  - discriminate.
  - destruct (eqb a a') eqn:E.
    + apply Heq in E. subst a'. inversion H. left. reflexivity.
    + right. exact (IH H).
Qed.

Definition clight_wf (sc : Z) (s : clight_sl_state) : Prop :=
  forall a av, In (a, av) s -> CvalTypes.wf_cval sc av.

Theorem clight_join_sound_l : forall ge e le m eqb sc s1 s2,
  (forall x y, eqb x y = true -> x = y) ->
  clight_wf sc s1 -> clight_wf sc s2 ->
  clight_gamma ge e le m s1 ->
  clight_gamma ge e le m (clight_join eqb sc s1 s2).
Proof.
  intros ge e le m eqb sc s1 s2 Heq Hw1 Hw2 Hg.
  unfold clight_gamma in *. rewrite Forall_forall in *.
  intros kv Hin. unfold clight_join in Hin. apply in_flat_map in Hin.
  destruct Hin as [[a av1] [Hin1 Hin]]. simpl in Hin.
  destruct (clight_find eqb a s2) as [av2 |] eqn:E2; [| contradiction].
  destruct Hin as [<- | []].
  destruct (Hg _ Hin1) as [v [Hev Hv]]. exists v. split; [exact Hev |]. simpl in *.
  apply (val_in_aval_join_l sc);
    [exact (Hw1 _ _ Hin1) | exact (Hw2 _ _ (clight_find_In eqb a s2 av2 Heq E2)) | exact Hv].
Qed.

Theorem clight_join_sound_r : forall ge e le m eqb sc s1 s2,
  (forall x y, eqb x y = true -> x = y) ->
  clight_wf sc s1 -> clight_wf sc s2 ->
  clight_gamma ge e le m s2 ->
  clight_gamma ge e le m (clight_join eqb sc s1 s2).
Proof.
  intros ge e le m eqb sc s1 s2 Heq Hw1 Hw2 Hg.
  unfold clight_gamma in *. rewrite Forall_forall in *.
  intros kv Hin. unfold clight_join in Hin. apply in_flat_map in Hin.
  destruct Hin as [[a av1] [Hin1 Hin]]. simpl in Hin.
  destruct (clight_find eqb a s2) as [av2 |] eqn:E2; [| contradiction].
  destruct Hin as [<- | []].
  pose proof (clight_find_In eqb a s2 av2 Heq E2) as Hin2.
  destruct (Hg _ Hin2) as [v [Hev Hv]]. exists v. split; [exact Hev |]. simpl in *.
  apply (val_in_aval_join_r sc); [exact (Hw1 _ _ Hin1) | exact (Hw2 _ _ Hin2) | exact Hv].
Qed.

(** Syntactic check whether temporary [id] occurs in a Clight expression. *)
Fixpoint temp_in_expr (id : ident) (a : expr) : bool :=
  match a with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _
  | Evar _ _ | Esizeof _ _ | Ealignof _ _ => false
  | Etempvar id' _ => Pos.eqb id id'
  | Ederef a1 _ | Eaddrof a1 _ | Eunop _ a1 _ | Ecast a1 _ | Efield a1 _ _ =>
      temp_in_expr id a1
  | Ebinop _ a1 a2 _ => temp_in_expr id a1 || temp_in_expr id a2
  end.

Lemma eval_expr_lvalue_set_temp_other : forall ge e le m id v,
  (forall a w, eval_expr ge e le m a w ->
     temp_in_expr id a = false ->
     eval_expr ge e (PTree.set id v le) m a w) /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf ->
     temp_in_expr id a = false ->
     eval_lvalue ge e (PTree.set id v le) m a b ofs bf).
Proof.
  intros ge e le m id v.
  apply eval_expr_lvalue_ind; intros; simpl in *; try (constructor; fail).
  - constructor. rewrite PTree.gso; [exact H |].
    intro Heq. subst id0. rewrite Pos.eqb_refl in H0. discriminate.
  - constructor. apply H0. exact H1.
  - econstructor; [apply H0; exact H2 | exact H1].
  - apply orb_false_iff in H4 as [H4a H4b].
    econstructor; [apply H0; exact H4a | apply H2; exact H4b | exact H3].
  - econstructor; [apply H0; exact H2 | exact H1].
  - eapply eval_Elvalue; [apply H0; exact H2 | exact H1].
  - eapply eval_Evar_local. exact H.
  - eapply eval_Evar_global; eassumption.
  - constructor. apply H0. exact H1.
  - eapply eval_Efield_struct; eauto.
  - eapply eval_Efield_union; eauto.
Qed.

Lemma eval_expr_lvalue_set_temp_other_inv : forall ge e le m id v,
  (forall a w, eval_expr ge e (PTree.set id v le) m a w ->
     temp_in_expr id a = false ->
     eval_expr ge e le m a w) /\
  (forall a b ofs bf, eval_lvalue ge e (PTree.set id v le) m a b ofs bf ->
     temp_in_expr id a = false ->
     eval_lvalue ge e le m a b ofs bf).
Proof.
  intros ge e le m id v.
  apply eval_expr_lvalue_ind; intros; simpl in *; try (constructor; fail).
  - constructor. rewrite PTree.gso in H; [exact H |].
    intro Heq. subst id0. rewrite Pos.eqb_refl in H0. discriminate.
  - constructor. apply H0. exact H1.
  - econstructor; [apply H0; exact H2 | exact H1].
  - apply orb_false_iff in H4 as [H4a H4b].
    econstructor; [apply H0; exact H4a | apply H2; exact H4b | exact H3].
  - econstructor; [apply H0; exact H2 | exact H1].
  - eapply eval_Elvalue; [apply H0; exact H2 | exact H1].
  - eapply eval_Evar_local. exact H.
  - eapply eval_Evar_global; eassumption.
  - constructor. apply H0. exact H1.
  - eapply eval_Efield_struct; eauto.
  - eapply eval_Efield_union; eauto.
Qed.

Theorem eval_expr_set_temp_iff : forall ge e le m id v a w,
  temp_in_expr id a = false ->
  (eval_expr ge e (PTree.set id v le) m a w <-> eval_expr ge e le m a w).
Proof.
  intros ge e le m id v a w Hnot. split; intro H.
  - exact (proj1 (eval_expr_lvalue_set_temp_other_inv ge e le m id v) a w H Hnot).
  - exact (proj1 (eval_expr_lvalue_set_temp_other ge e le m id v) a w H Hnot).
Qed.

Definition clight_kill_temp (id : ident) (s : clight_sl_state) : clight_sl_state :=
  clight_filter (fun a => negb (temp_in_expr id a)) s.

Lemma clight_gamma_kill_temp : forall ge e le m id v s,
  clight_gamma ge e le m s ->
  clight_gamma ge e (PTree.set id v le) m (clight_kill_temp id s).
Proof.
  intros ge e le m id v s Hg. unfold clight_gamma in *. rewrite Forall_forall in *.
  intros kv Hin. unfold clight_kill_temp, clight_filter in Hin.
  apply filter_In in Hin. destruct Hin as [Hin Hn]. apply negb_true_iff in Hn.
  destruct (Hg kv Hin) as [w [Hev Hw]]. exists w. split; [| exact Hw].
  apply (eval_expr_set_temp_iff ge e le m id v (fst kv) w Hn). exact Hev.
Qed.

(** ========================================================================= *)
(** Section 4: Statements ([ClightBigstep.exec_stmt])                         *)
(** ========================================================================= *)

(** Big-step outcome concretization and Hoare-style statement soundness. *)
Definition clight_out_gamma (ge : genv) (e : env)
    (post_norm post_cont post_brk : clight_sl_state)
    (le : temp_env) (m : mem) (out : outcome) : Prop :=
  match out with
  | Out_normal => clight_gamma ge e le m post_norm
  | Out_continue => clight_gamma ge e le m post_cont
  | Out_break => clight_gamma ge e le m post_brk
  | Out_return _ => True
  end.

Definition clight_stmt_sound
    (fe : genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop)
    (ge : genv) (e : env) (s : statement)
    (pre post_norm post_cont post_brk : clight_sl_state) : Prop :=
  forall le m t le' m' out,
    clight_gamma ge e le m pre ->
    exec_stmt fe ge e le m s t le' m' out ->
    clight_out_gamma ge e post_norm post_cont post_brk le' m' out.

(** *** [Sskip] soundness *)
Theorem bridge_stmt_sskip : forall fe ge e pre scont sbrk,
  clight_stmt_sound fe ge e Sskip pre pre scont sbrk.
Proof.
  intros fe ge e pre scont sbrk le m t le' m' out Hpre Hex.
  inversion Hex; subst. exact Hpre.
Qed.

(** *** [Sbreak] and [Scontinue] soundness *)
Theorem bridge_stmt_sbreak : forall fe ge e pre snorm scont,
  clight_stmt_sound fe ge e Sbreak pre snorm scont pre.
Proof.
  intros fe ge e pre snorm scont le m t le' m' out Hpre Hex.
  inversion Hex; subst. exact Hpre.
Qed.

Theorem bridge_stmt_scontinue : forall fe ge e pre snorm sbrk,
  clight_stmt_sound fe ge e Scontinue pre snorm pre sbrk.
Proof.
  intros fe ge e pre snorm sbrk le m t le' m' out Hpre Hex.
  inversion Hex; subst. exact Hpre.
Qed.

(** *** [Sset]: the keys that mention the temporary are removed; the
    temporary is bound to an abstract value of the right-hand side. *)
Definition clight_sset_post (id : ident) (ty : type) (av : CvalTypes.cval)
    (pre : clight_sl_state) : clight_sl_state :=
  (Etempvar id ty, av) :: clight_kill_temp id pre.

Theorem bridge_stmt_sset : forall fe ge e id ty rhs av pre scont sbrk,
  (forall le m v,
     clight_gamma ge e le m pre -> eval_expr ge e le m rhs v -> val_in_aval ty v av) ->
  clight_stmt_sound fe ge e (Sset id rhs) pre (clight_sset_post id ty av pre) scont sbrk.
Proof.
  intros fe ge e id ty rhs av pre scont sbrk Hrhs le m t le' m' out Hpre Hex.
  inversion Hex as [ | | e0 le0 m0 id0 a0 v0 Hev | | | | | | | | | | | | | ]; subst.
  simpl. unfold clight_sset_post.
  apply (clight_gamma_cons ge e (PTree.set id v0 le) m' (Etempvar id ty) av _ v0).
  - constructor. apply PTree.gss.
  - exact (Hrhs le m' v0 Hpre Hev).
  - apply clight_gamma_kill_temp. exact Hpre.
Qed.

(** [Sset] that only invalidates. *)
Theorem bridge_stmt_sset_kill : forall fe ge e id rhs pre scont sbrk,
  clight_stmt_sound fe ge e (Sset id rhs) pre (clight_kill_temp id pre) scont sbrk.
Proof.
  intros fe ge e id rhs pre scont sbrk le m t le' m' out Hpre Hex.
  inversion Hex as [ | | e0 le0 m0 id0 a0 v0 Hev | | | | | | | | | | | | | ]; subst.
  simpl. apply clight_gamma_kill_temp. exact Hpre.
Qed.

(** *** [Sassign] with the [Mem.store] frame.
    The keys of [kept] are bindings of [pre] whose evaluation does not read
    the written cell.  They are preserved by the store. *)
Theorem bridge_sassign_frame : forall fe ge e le m lv rhs t le' m' out
    loc ofs chunk pre kept,
  clight_gamma ge e le m pre ->
  exec_stmt fe ge e le m (Sassign lv rhs) t le' m' out ->
  eval_lvalue ge e le m lv loc ofs Full ->
  access_mode (typeof lv) = By_value chunk ->
  (forall kv, In kv kept ->
     In kv pre /\
     expr_disjoint_cell ge e le m loc (Ptrofs.unsigned ofs) (size_chunk chunk) (fst kv)) ->
  le' = le /\ out = Out_normal /\
  (exists v2 v,
     eval_expr ge e le m rhs v2 /\
     Cop.sem_cast v2 (typeof rhs) (typeof lv) m = Some v /\
     Mem.store chunk m loc (Ptrofs.unsigned ofs) v = Some m' /\
     Ptrofs.unsigned ofs + size_chunk chunk <= Ptrofs.modulus) /\
  clight_gamma ge e le' m' kept.
Proof.
  intros fe ge e le m lv rhs t le' m' out loc ofs chunk pre kept Hpre Hex Hlv Hmode Hkept.
  inversion Hex as [ | e0 le0 m0 a1 a2 loc0 ofs0 bf0 v20 v0 m'0
                       Hlv0 Hrhs0 Hcast0 Hass0 | | | | | | | | | | | | | | ]; subst.
  destruct (eval_lvalue_det ge e le' m lv loc ofs Full loc0 ofs0 bf0 Hlv Hlv0)
    as [Hloc [Hofs Hbf]]. subst loc0 ofs0 bf0.
  inversion Hass0 as [v_s chunk_s m'_s Hmode_s Hstv | | ]; subst; [| congruence].
  assert (chunk_s = chunk) by congruence. subst chunk_s.
  unfold Mem.storev in Hstv. simpl in Hstv.
  destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus) as [Hmod | Hmod];
    [| discriminate].
  split; [reflexivity |]. split; [reflexivity |].
  split; [exists v20, v0; split; [exact Hrhs0 | split; [exact Hcast0 | split; [exact Hstv | exact Hmod]]] |].
  unfold clight_gamma in *. rewrite Forall_forall in *.
  intros kv Hin. destruct (Hkept kv Hin) as [Hinpre Hd].
  destruct (Hpre kv Hinpre) as [w [Hev Hw]]. exists w. split; [| exact Hw].
  apply (eval_expr_store_iff ge e le' m chunk loc (Ptrofs.unsigned ofs) v0 m' (fst kv) w Hstv Hd).
  exact Hev.
Qed.

(** After [lv = rhs], the key [lv] is bound to an abstract value of the
    stored value, provided the address of [lv] does not depend on the
    written cell (the guard of [add_lv]) and the stored value is neither
    converted by the assignment nor truncated by the load. *)
Theorem bridge_stmt_sassign : forall fe ge e le m lv rhs t le' m' out
    loc ofs chunk v2 av pre kept,
  clight_gamma ge e le m pre ->
  exec_stmt fe ge e le m (Sassign lv rhs) t le' m' out ->
  eval_lvalue ge e le m lv loc ofs Full ->
  eval_expr ge e le m rhs v2 ->
  access_mode (typeof lv) = By_value chunk ->
  (forall kv, In kv kept ->
     In kv pre /\
     expr_disjoint_cell ge e le m loc (Ptrofs.unsigned ofs) (size_chunk chunk) (fst kv)) ->
  lval_disjoint_cell ge e le m loc (Ptrofs.unsigned ofs) (size_chunk chunk) lv ->
  Cop.sem_cast v2 (typeof rhs) (typeof lv) m = Some v2 ->
  Val.load_result chunk v2 = v2 ->
  val_in_aval (typeof lv) v2 av ->
  le' = le /\ out = Out_normal /\
  clight_gamma ge e le' m' ((lv, av) :: kept).
Proof.
  intros fe ge e le m lv rhs t le' m' out loc ofs chunk v2 av pre kept
         Hpre Hex Hlv Hrhs Hmode Hkept Hdlv Hcast Hlr Hav.
  destruct (bridge_sassign_frame fe ge e le m lv rhs t le' m' out loc ofs chunk pre kept
              Hpre Hex Hlv Hmode Hkept) as (Hle & Hout & (w2 & w & Hw2 & Hwc & Hst & Hmod) & Hk).
  subst le' out.
  pose proof (eval_expr_det ge e le m rhs v2 w2 Hrhs Hw2) as E. subst w2.
  assert (w = v2) by congruence. subst w.
  split; [reflexivity |]. split; [reflexivity |].
  apply (clight_gamma_cons ge e le m' lv av kept v2); [| exact Hav | exact Hk].
  eapply eval_Elvalue.
  - exact (proj2 (eval_expr_lvalue_store_preserve ge e le m chunk loc
                    (Ptrofs.unsigned ofs) v2 m' Hst) lv loc ofs Full Hlv Hdlv).
  - eapply deref_loc_value; [exact Hmode |].
    unfold Mem.loadv. simpl.
    destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus); [| lia].
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hst).
    rewrite Hlr. reflexivity.
Qed.

(** *** [Ssequence] soundness *)
Theorem bridge_stmt_ssequence : forall fe ge e s1 s2 pre mid post_norm post_cont post_brk,
  clight_stmt_sound fe ge e s1 pre mid post_cont post_brk ->
  clight_stmt_sound fe ge e s2 mid post_norm post_cont post_brk ->
  clight_stmt_sound fe ge e (Ssequence s1 s2) pre post_norm post_cont post_brk.
Proof.
  intros fe ge e s1 s2 pre mid post_norm post_cont post_brk Hs1 Hs2
         le m t le' m' out Hpre Hex.
  inversion Hex as [ | | | | | ? ? ? ? ? t1 le1 m1 t2 le2 m2 out2 Hs1_ex Hs2_ex | ? ? ? ? ? t1 le1 m1 out1 Hs1_ex Hne | | | | | | | | | ]; subst.
  - pose proof (Hs1 _ _ _ _ _ _ Hpre Hs1_ex) as Hmid. simpl in Hmid.
    exact (Hs2 _ _ _ _ _ _ Hmid Hs2_ex).
  - pose proof (Hs1 _ _ _ _ _ _ Hpre Hs1_ex) as Ho.
    destruct out; try contradiction; exact Ho.
Qed.

(** *** [Sifthenelse] soundness (general and specialized to [Oeq] guards) *)
Theorem bridge_stmt_sifthenelse : forall fe ge e cond s1 s2 pre pre_t pre_f
    post_norm post_cont post_brk,
  (forall le m v b,
     clight_gamma ge e le m pre ->
     eval_expr ge e le m cond v ->
     Cop.bool_val v (typeof cond) m = Some b ->
     clight_gamma ge e le m (if b then pre_t else pre_f)) ->
  clight_stmt_sound fe ge e s1 pre_t post_norm post_cont post_brk ->
  clight_stmt_sound fe ge e s2 pre_f post_norm post_cont post_brk ->
  clight_stmt_sound fe ge e (Sifthenelse cond s1 s2) pre post_norm post_cont post_brk.
Proof.
  intros fe ge e cond s1 s2 pre pre_t pre_f post_norm post_cont post_brk
         Hguard Hs1 Hs2 le m t le' m' out Hpre Hex.
  inversion Hex as [ | | | | | | | ? ? ? ? ? ? v1 b ? ? ? ? Hevc Hbool Hbr | | | | | | | | ]; subst.
  pose proof (Hguard le m v1 b Hpre Hevc Hbool) as Hbr_g.
  destruct b.
  - exact (Hs1 _ _ _ _ _ _ Hbr_g Hbr).
  - exact (Hs2 _ _ _ _ _ _ Hbr_g Hbr).
Qed.

(** *** [Sloop] inductive invariant preservation *)
Lemma bridge_sloop_ind : forall fe ge e s1 s2 inv mid sbrk,
  clight_stmt_sound fe ge e s1 inv mid mid sbrk ->
  clight_stmt_sound fe ge e s2 mid inv inv sbrk ->
  forall le m t le' m' out,
    exec_stmt fe ge e le m (Sloop s1 s2) t le' m' out ->
    clight_gamma ge e le m inv ->
    clight_out_gamma ge e sbrk inv inv le' m' out.
Proof.
  intros fe ge e s1 s2 inv mid sbrk Hs1 Hs2 le m t le' m' out Hex.
  remember (Sloop s1 s2) as stmt eqn:Hstmt.
  induction Hex; intros Hinv; try discriminate.
  - inversion Hstmt; subst s0 s3.
    pose proof (Hs1 _ _ _ _ _ _ Hinv Hex) as Ho1.
    inversion H; subst; exact Ho1.
  - inversion Hstmt; subst s0 s3.
    pose proof (Hs1 _ _ _ _ _ _ Hinv Hex1) as Ho1.
    assert (Hmid : clight_gamma ge e le1 m1 mid).
    { inversion H; subst; exact Ho1. }
    pose proof (Hs2 _ _ _ _ _ _ Hmid Hex2) as Ho2.
    inversion H0; subst; exact Ho2.
  - inversion Hstmt; subst s0 s3.
    pose proof (Hs1 _ _ _ _ _ _ Hinv Hex1) as Ho1.
    assert (Hmid : clight_gamma ge e le1 m1 mid).
    { inversion H; subst; exact Ho1. }
    pose proof (Hs2 _ _ _ _ _ _ Hmid Hex2) as Ho2. simpl in Ho2.
    exact (IHHex3 Hs1 Hs2 eq_refl Ho2).
Qed.

Lemma sloop_out_normal_or_return : forall fe ge e le m s1 s2 t le' m' out,
  exec_stmt fe ge e le m (Sloop s1 s2) t le' m' out ->
  out = Out_normal \/ exists ov, out = Out_return ov.
Proof.
  intros fe ge e le m s1 s2 t le' m' out Hex.
  remember (Sloop s1 s2) as stmt eqn:Hstmt.
  induction Hex; try discriminate.
  - inversion H; subst; [left; reflexivity | right; eexists; reflexivity].
  - inversion H0; subst; [left; reflexivity | right; eexists; reflexivity].
  - exact (IHHex3 Hstmt).
Qed.

Theorem bridge_stmt_sloop : forall fe ge e s1 s2 inv mid sbrk scont' sbrk',
  clight_stmt_sound fe ge e s1 inv mid mid sbrk ->
  clight_stmt_sound fe ge e s2 mid inv inv sbrk ->
  clight_stmt_sound fe ge e (Sloop s1 s2) inv sbrk scont' sbrk'.
Proof.
  intros fe ge e s1 s2 inv mid sbrk scont' sbrk' Hs1 Hs2 le m t le' m' out Hinv Hex.
  pose proof (bridge_sloop_ind fe ge e s1 s2 inv mid sbrk Hs1 Hs2 le m t le' m' out Hex Hinv) as Ho.
  destruct (sloop_out_normal_or_return _ _ _ _ _ _ _ _ _ _ _ Hex) as [Ho_eq | [ov Ho_eq]];
    subst out.
  - exact Ho.
  - exact I.
Qed.

(** ========================================================================= *)
(** Section 5: Worked Clight examples                                         *)
(** ========================================================================= *)

Definition ex_ty : type := Tint I32 Signed noattr.
Definition ex_av (z : Z) : CvalTypes.cval := CvalSpec.cv_inject_int z.

Lemma ex_const_in_av : forall z,
  Int.min_signed <= z <= Int.max_signed ->
  val_in_aval ex_ty (Vint (Int.repr z)) (ex_av z).
Proof.
  intros z Hz. exists (CvalTypes.CCInt z). split.
  - simpl. rewrite (Int.signed_repr z Hz). reflexivity.
  - simpl. left. reflexivity.
Qed.

Lemma ex_eval_const_inv : forall ge e le m i v,
  eval_expr ge e le m (Econst_int i ex_ty) v -> v = Vint i.
Proof.
  intros ge e le m i v H. inversion H; subst; [reflexivity |].
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
Qed.

(** Example 1 (temporaries):
<<
    x = 7;
    y = x;
    // { x -> {7}, y -> {7} }
>> *)
Definition ex1_x : ident := 1%positive.
Definition ex1_y : ident := 2%positive.

Definition ex1_prog : statement :=
  Ssequence (Sset ex1_x (Econst_int (Int.repr 7) ex_ty))
            (Sset ex1_y (Etempvar ex1_x ex_ty)).

Definition ex1_mid : clight_sl_state := clight_sset_post ex1_x ex_ty (ex_av 7) [].
Definition ex1_post : clight_sl_state := clight_sset_post ex1_y ex_ty (ex_av 7) ex1_mid.

Theorem bridge_example1_stmt_sound : forall fe ge e scont sbrk,
  clight_stmt_sound fe ge e ex1_prog [] ex1_post scont sbrk.
Proof.
  intros fe ge e scont sbrk. unfold ex1_prog.
  apply (bridge_stmt_ssequence fe ge e _ _ [] ex1_mid ex1_post scont sbrk).
  - apply bridge_stmt_sset. intros le m v _ Hev.
    rewrite (ex_eval_const_inv ge e le m _ v Hev).
    apply ex_const_in_av. vm_compute. split; discriminate.
  - apply bridge_stmt_sset. intros le m v Hg Hev.
    apply (bridge_lookup_sound ge e le m ex1_mid (Etempvar ex1_x ex_ty) (ex_av 7) v Hg);
      [left; reflexivity | exact Hev].
Qed.

Theorem bridge_example1_constant_propagation : forall fe ge e le m t le' m',
  exec_stmt fe ge e le m ex1_prog t le' m' Out_normal ->
  exists v, le' ! ex1_y = Some v /\ val_in_aval ex_ty v (ex_av 7).
Proof.
  intros fe ge e le m t le' m' Hex.
  pose proof (bridge_example1_stmt_sound fe ge e [] [] le m t le' m' Out_normal
                (Forall_nil _) Hex) as Hpost.
  simpl in Hpost.
  destruct (bridge_lookup_evaluates ge e le' m' ex1_post (Etempvar ex1_y ex_ty) (ex_av 7)
              Hpost (or_introl eq_refl)) as [v [Hev Hv]].
  exists v. split; [| exact Hv].
  inversion Hev; subst; [assumption |].
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
Qed.

(** Example 2 (memory, [Mem.store] frame):
<<
    // { a -> {3} }      a and b are distinct local variables
    b = 7;
    // { b -> {7}, a -> {3} }
>> *)
Definition ex2_a : ident := 10%positive.
Definition ex2_b : ident := 11%positive.

Definition ex2_prog : statement :=
  Sassign (Evar ex2_b ex_ty) (Econst_int (Int.repr 7) ex_ty).

Theorem bridge_example2_memory_sassign : forall fe ge e le m t le' m' out ba bb,
  e ! ex2_a = Some (ba, ex_ty) ->
  e ! ex2_b = Some (bb, ex_ty) ->
  ba <> bb ->
  clight_gamma ge e le m [(Evar ex2_a ex_ty, ex_av 3)] ->
  exec_stmt fe ge e le m ex2_prog t le' m' out ->
  le' = le /\ out = Out_normal /\
  clight_gamma ge e le' m' [(Evar ex2_b ex_ty, ex_av 7); (Evar ex2_a ex_ty, ex_av 3)].
Proof.
  intros fe ge e le m t le' m' out ba bb Ha Hb Hneq Hpre Hex.
  assert (Hlv_b : eval_lvalue ge e le m (Evar ex2_b ex_ty) bb Ptrofs.zero Full).
  { eapply eval_Evar_local. exact Hb. }
  assert (Hdisj_a : expr_disjoint_cell ge e le m bb (Ptrofs.unsigned Ptrofs.zero)
                      (size_chunk Mint32) (Evar ex2_a ex_ty)).
  { eapply edc_lvalue_by_value with (chunk := Mint32).
    - reflexivity.
    - constructor.
    - intros b0 ofs0 bf0 Hlv_a.
      inversion Hlv_a; subst; try congruence.
      assert (b0 = ba) by congruence. subst b0.
      split; [reflexivity | left; exact Hneq]. }
  apply (bridge_stmt_sassign fe ge e le m
           (Evar ex2_b ex_ty) (Econst_int (Int.repr 7) ex_ty)
           t le' m' out bb Ptrofs.zero Mint32 (Vint (Int.repr 7)) (ex_av 7)
           [(Evar ex2_a ex_ty, ex_av 3)] [(Evar ex2_a ex_ty, ex_av 3)]);
    try assumption; try reflexivity.
  - constructor.
  - intros kv Hin. split; [exact Hin |].
    destruct Hin as [<- | []]. exact Hdisj_a.
  - constructor.
  - apply ex_const_in_av. vm_compute. split; discriminate.
Qed.

(** Example 3 (loop): the binding of the memory key [a] is an invariant of
<<
    while (1) { if (c) ; else break; x = 7; }
>> *)
Definition ex3_c : ident := 20%positive.
Definition ex3_x : ident := 21%positive.

Definition ex3_body : statement :=
  Ssequence (Sifthenelse (Etempvar ex3_c ex_ty) Sskip Sbreak)
            (Sset ex3_x (Econst_int (Int.repr 7) ex_ty)).

Definition ex3_prog : statement := Sloop ex3_body Sskip.

Definition ex3_inv : clight_sl_state := [(Evar ex2_a ex_ty, ex_av 3)].

Theorem bridge_example3_loop_invariant : forall fe ge e scont sbrk,
  clight_stmt_sound fe ge e ex3_prog ex3_inv ex3_inv scont sbrk.
Proof.
  intros fe ge e scont sbrk. unfold ex3_prog.
  apply (bridge_stmt_sloop fe ge e ex3_body Sskip ex3_inv ex3_inv ex3_inv scont sbrk).
  - unfold ex3_body.
    apply (bridge_stmt_ssequence fe ge e _ _ ex3_inv ex3_inv ex3_inv ex3_inv ex3_inv).
    + apply (bridge_stmt_sifthenelse fe ge e _ _ _ ex3_inv ex3_inv ex3_inv).
      * intros le m v b Hg _ _. destruct b; exact Hg.
      * apply bridge_stmt_sskip.
      * apply bridge_stmt_sbreak.
    + exact (bridge_stmt_sset_kill fe ge e ex3_x _ ex3_inv ex3_inv ex3_inv).
  - apply bridge_stmt_sskip.
Qed.

Theorem bridge_example3_lookup_after_loop : forall fe ge e le m t le' m' v,
  clight_gamma ge e le m ex3_inv ->
  exec_stmt fe ge e le m ex3_prog t le' m' Out_normal ->
  eval_expr ge e le' m' (Evar ex2_a ex_ty) v ->
  val_in_aval ex_ty v (ex_av 3).
Proof.
  intros fe ge e le m t le' m' v Hpre Hex Hev.
  pose proof (bridge_example3_loop_invariant fe ge e [] [] le m t le' m' Out_normal
                Hpre Hex) as Hpost.
  simpl in Hpost.
  exact (bridge_lookup_sound ge e le' m' ex3_inv (Evar ex2_a ex_ty) (ex_av 3) v
           Hpost (or_introl eq_refl) Hev).
Qed.
