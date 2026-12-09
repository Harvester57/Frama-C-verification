From Stdlib Require Import ZArith Reals Lra Lia Bool List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptSet HptPredicates.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalArith.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Core types, canonical pairs, scalar values, diamonds, and octagon states  *)
(** mirroring Frama-C 34.0~beta [src/plugins/eva/domains/octagons.ml].        *)
(** ========================================================================= *)

Definition var_id : Type := Z.
Definition zone_id : Type := Z.

Definition prec64 : Z := prec_of Double.
Definition emax64 : Z := emax_of Double.

Lemma prec64_gt_1 : 1 < prec64.
Proof. unfold prec64. apply prec_of_gt_1. Qed.

Lemma prec64_lt_emax64 : prec64 < emax64.
Proof. unfold prec64, emax64. apply prec_of_lt_emax. Qed.

Definition flt64 : Type := FvalFloat.flt prec64 emax64.
Definition fval64 : Type := FvalSpec.fval prec64 emax64.

(** Variable kind: integer or IEEE-754 floating-point. *)
Inductive var_kind : Type :=
| VKInt : var_kind
| VKFloat : var_kind.

Definition var_kind_eqb (k1 k2 : var_kind) : bool :=
  match k1, k2 with
  | VKInt, VKInt => true
  | VKFloat, VKFloat => true
  | _, _ => false
  end.

Lemma var_kind_eqb_eq : forall k1 k2, var_kind_eqb k1 k2 = true <-> k1 = k2.
Proof.
  intros [] []; simpl; split; intro H; try reflexivity; try discriminate.
Qed.

(** Octagonal operation: X + Y or X - Y. *)
Inductive operation : Type :=
| OpAdd : operation
| OpSub : operation.

Definition operation_eqb (o1 o2 : operation) : bool :=
  match o1, o2 with
  | OpAdd, OpAdd => true
  | OpSub, OpSub => true
  | _, _ => false
  end.

(** Comparison operators for guards and forward evaluation. *)
Inductive oct_rel_op : Type :=
| RLt : oct_rel_op
| RLe : oct_rel_op
| RGt : oct_rel_op
| RGe : oct_rel_op
| REq : oct_rel_op
| RNe : oct_rel_op.

Definition invert_rel_op (op : oct_rel_op) : oct_rel_op :=
  match op with
  | RLt => RGe
  | RLe => RGt
  | RGt => RLe
  | RGe => RLt
  | REq => RNe
  | RNe => REq
  end.

Definition eval_rel_op_Z (op : oct_rel_op) (x y : Z) : Prop :=
  match op with
  | RLt => x < y
  | RLe => x <= y
  | RGt => x > y
  | RGe => x >= y
  | REq => x = y
  | RNe => x <> y
  end.

Definition eval_rel_op_R (op : oct_rel_op) (x y : R) : Prop :=
  match op with
  | RLt => (x < y)%R
  | RLe => (x <= y)%R
  | RGt => (x > y)%R
  | RGe => (x >= y)%R
  | REq => x = y
  | RNe => x <> y
  end.

(** Three-valued truth for forward comparison evaluation. *)
Inductive oct_truth : Type :=
| OTrue : oct_truth
| OFalse : oct_truth
| OUnknown : oct_truth.

(** Dedicated bottom-lifted result type (avoids ambiguity with Ival/Fval). *)
Inductive oct_result (A : Type) : Type :=
| OBot : oct_result A
| OVal : A -> oct_result A.

Arguments OBot {A}.
Arguments OVal {A} _.

(** ========================================================================= *)
(** Canonical ordered variable pairs (x, y) with x < y                        *)
(** ========================================================================= *)

Record var_pair : Type := mk_pair {
  vp_fst : var_id;
  vp_snd : var_id;
}.

Definition wf_pair (p : var_pair) : Prop :=
  p.(vp_fst) < p.(vp_snd).

(** Create a canonical pair and return [swap = true] iff [y < x].
    Returns [None] when [x = y]. *)
Definition make_pair (x y : var_id) : option (var_pair * bool) :=
  if Z.ltb x y then Some (mk_pair x y, false)
  else if Z.ltb y x then Some (mk_pair y x, true)
  else None.

Lemma make_pair_wf : forall x y p sw,
  make_pair x y = Some (p, sw) -> wf_pair p.
Proof.
  intros x y p sw H.
  unfold make_pair in H.
  destruct (Z.ltb_spec x y) as [Hlt | Hge].
  - inversion H; subst; exact Hlt.
  - destruct (Z.ltb_spec y x) as [Hgt | Heq]; [| discriminate].
    inversion H; subst; exact Hgt.
Qed.

Lemma make_pair_spec : forall x y p sw,
  make_pair x y = Some (p, sw) ->
  (sw = false /\ p = mk_pair x y /\ x < y) \/
  (sw = true /\ p = mk_pair y x /\ y < x).
Proof.
  intros x y p sw H.
  unfold make_pair in H.
  destruct (Z.ltb_spec x y) as [Hlt | Hge].
  - inversion H; subst. left; repeat split; assumption.
  - destruct (Z.ltb_spec y x) as [Hgt | Heq]; [| discriminate].
    inversion H; subst. right; repeat split; assumption.
Qed.

Lemma make_pair_none_iff : forall x y,
  make_pair x y = None <-> x = y.
Proof.
  intros x y. unfold make_pair.
  destruct (Z.ltb_spec x y), (Z.ltb_spec y x); split; intro Heq; try discriminate; try reflexivity; lia.
Qed.

Definition pair_eqb (p1 p2 : var_pair) : bool :=
  Z.eqb p1.(vp_fst) p2.(vp_fst) && Z.eqb p1.(vp_snd) p2.(vp_snd).

Definition pair_lt (p1 p2 : var_pair) : Prop :=
  p1.(vp_fst) < p2.(vp_fst) \/
  (p1.(vp_fst) = p2.(vp_fst) /\ p1.(vp_snd) < p2.(vp_snd)).

Definition pair_ltb (p1 p2 : var_pair) : bool :=
  Z.ltb p1.(vp_fst) p2.(vp_fst) ||
  (Z.eqb p1.(vp_fst) p2.(vp_fst) && Z.ltb p1.(vp_snd) p2.(vp_snd)).

Definition pair_compare (p1 p2 : var_pair) : comparison :=
  match Z.compare p1.(vp_fst) p2.(vp_fst) with
  | Datatypes.Eq => Z.compare p1.(vp_snd) p2.(vp_snd)
  | c => c
  end.

Lemma pair_eqb_eq : forall p1 p2, pair_eqb p1 p2 = true <-> p1 = p2.
Proof.
  intros [x1 y1] [x2 y2]. unfold pair_eqb; simpl.
  rewrite andb_true_iff, !Z.eqb_eq.
  split; [intros [-> ->]; reflexivity | intro H; inversion H; auto].
Qed.

Lemma pair_ltb_iff : forall p1 p2, pair_ltb p1 p2 = true <-> pair_lt p1 p2.
Proof.
  intros [x1 y1] [x2 y2]. unfold pair_ltb, pair_lt; simpl.
  rewrite orb_true_iff, andb_true_iff, !Z.ltb_lt, Z.eqb_eq. tauto.
Qed.

Lemma pair_lt_irrefl : forall p, ~ pair_lt p p.
Proof.
  intros [x y] [H | [_ H]]; lia.
Qed.

Lemma pair_lt_trans : forall p1 p2 p3,
  pair_lt p1 p2 -> pair_lt p2 p3 -> pair_lt p1 p3.
Proof.
  intros [x1 y1] [x2 y2] [x3 y3] H12 H23.
  unfold pair_lt in *; simpl in *; lia.
Qed.

Lemma pair_lt_asym : forall p1 p2, pair_lt p1 p2 -> ~ pair_lt p2 p1.
Proof.
  intros p1 p2 H1 H2. exact (pair_lt_irrefl p1 (pair_lt_trans p1 p2 p1 H1 H2)).
Qed.

Lemma pair_compare_eq : forall p1 p2, pair_compare p1 p2 = Datatypes.Eq <-> p1 = p2.
Proof.
  intros [x1 y1] [x2 y2]. unfold pair_compare; simpl.
  destruct (Z.compare_spec x1 x2); destruct (Z.compare_spec y1 y2);
    split; intro Hc; try discriminate; try reflexivity;
    try (inversion Hc; lia); try (subst; reflexivity).
Qed.

Lemma pair_compare_lt : forall p1 p2, pair_compare p1 p2 = Datatypes.Lt <-> pair_lt p1 p2.
Proof.
  intros [x1 y1] [x2 y2]. unfold pair_compare, pair_lt; simpl.
  destruct (Z.compare_spec x1 x2); destruct (Z.compare_spec y1 y2);
    split; intro Hc; try discriminate; try reflexivity; intuition lia.
Qed.

Lemma pair_compare_gt : forall p1 p2, pair_compare p1 p2 = Datatypes.Gt <-> pair_lt p2 p1.
Proof.
  intros [x1 y1] [x2 y2]. unfold pair_compare, pair_lt; simpl.
  destruct (Z.compare_spec x1 x2); destruct (Z.compare_spec y1 y2);
    split; intro Hc; try discriminate; try reflexivity; intuition lia.
Qed.

(** ========================================================================= *)
(** Abstract scalar values ([oct_val]) over [Ival_core] and [Fval_core]       *)
(** ========================================================================= *)

Inductive oct_val : Type :=
| OVInt : IvalSpec.itv -> oct_val
| OVFloat : fval64 -> oct_val.

Definition ov_kind (v : oct_val) : var_kind :=
  match v with
  | OVInt _ => VKInt
  | OVFloat _ => VKFloat
  end.

Definition itv_is_top (t : IvalSpec.itv) : bool :=
  match t.(min), t.(max) with
  | None, None => Z.eqb t.(rem) 0 && Z.eqb t.(modu) 1
  | _, _ => false
  end.

Definition fval_is_top (fv : fval64) : bool :=
  match fv with
  | FNaN => false
  | FItv lo hi hn =>
      hn &&
      flt_eqb prec64 emax64 lo (flt_neg_inf prec64 emax64) &&
      flt_eqb prec64 emax64 hi (flt_pos_inf prec64 emax64)
  end.

Definition ov_top (k : var_kind) : oct_val :=
  match k with
  | VKInt => OVInt IvalSpec.top
  | VKFloat => OVFloat (FvalSpec.top prec64 emax64)
  end.

Definition ov_is_top (v : oct_val) : bool :=
  match v with
  | OVInt t => itv_is_top t
  | OVFloat fv => fval_is_top fv
  end.

Definition wf_oct_val (v : oct_val) : Prop :=
  match v with
  | OVInt t => IvalSpec.wf t
  | OVFloat fv => FvalSpec.wf fv
  end.

Lemma itv_is_top_spec : forall t,
  itv_is_top t = true <-> t = IvalSpec.top.
Proof.
  intros [mn mx r m]. unfold itv_is_top, IvalSpec.top; simpl.
  destruct mn, mx; split; intro H; try discriminate; try (inversion H; subst; reflexivity).
  rewrite andb_true_iff, !Z.eqb_eq in H. destruct H as [-> ->]. reflexivity.
Qed.

Lemma ov_top_wf : forall k, wf_oct_val (ov_top k).
Proof.
  intros []; simpl.
  - apply IvalSpec.top_wf.
  - apply FvalSpec.top_wf; [exact prec64_gt_1 | exact prec64_lt_emax64].
Qed.

Lemma ov_top_kind : forall k, ov_kind (ov_top k) = k.
Proof. intros []; reflexivity. Qed.

Lemma ov_is_top_top : forall k, ov_is_top (ov_top k) = true.
Proof.
  intros []; reflexivity.
Qed.

(** ========================================================================= *)
(** Concrete values, real-valued float concretization, and diamonds           *)
(** ========================================================================= *)

Inductive cval : Type :=
| CVInt : Z -> cval
| CVFloat : flt64 -> cval.

Definition cval_kind (c : cval) : var_kind :=
  match c with
  | CVInt _ => VKInt
  | CVFloat _ => VKFloat
  end.

Definition flt_le_R (x : flt64) (r : R) : Prop :=
  match x with
  | B754_infinity true => Logic.True
  | B754_infinity false => Logic.False
  | B754_nan => Logic.False
  | _ => (B2R x <= r)%R
  end.

Definition R_le_flt (r : R) (x : flt64) : Prop :=
  match x with
  | B754_infinity false => Logic.True
  | B754_infinity true => Logic.False
  | B754_nan => Logic.False
  | _ => (r <= B2R x)%R
  end.

Definition gamma_fval_real (fv : fval64) (r : R) : Prop :=
  match fv with
  | FNaN => Logic.False
  | FItv lo hi _ => flt_le_R lo r /\ R_le_flt r hi
  end.

Definition gamma_oct_val (v : oct_val) (c : cval) : Prop :=
  match v, c with
  | OVInt t, CVInt x => IvalSpec.gamma t x
  | OVFloat fv, CVFloat x => FvalSpec.gamma fv x
  | _, _ => Logic.False
  end.

Definition gamma_float_rel (fv : fval64) (op : operation) (fx fy : flt64) : Prop :=
  if flt_is_finite prec64 emax64 fx && flt_is_finite prec64 emax64 fy then
    let r := match op with
             | OpAdd => (B2R fx + B2R fy)%R
             | OpSub => (B2R fx - B2R fy)%R
             end in
    gamma_fval_real fv r
  else
    fval_is_top fv = true.

Definition gamma_oct_val_rel (v : oct_val) (op : operation) (c1 c2 : cval) : Prop :=
  match v, c1, c2 with
  | OVInt t, CVInt x, CVInt y =>
      IvalSpec.gamma t (match op with OpAdd => x + y | OpSub => x - y end)
  | OVFloat fv, CVFloat fx, CVFloat fy =>
      gamma_float_rel fv op fx fy
  | _, _, _ => Logic.False
  end.

(** Diamond relation on a canonical pair (X, Y): [d_add] bounds X+Y, [d_sub] bounds X-Y. *)
Record diamond : Type := mk_diamond {
  d_add : oct_val;
  d_sub : oct_val;
}.

Definition diamond_kind (d : diamond) : var_kind :=
  ov_kind d.(d_add).

Definition wf_diamond (d : diamond) : Prop :=
  ov_kind d.(d_add) = ov_kind d.(d_sub) /\
  wf_oct_val d.(d_add) /\
  wf_oct_val d.(d_sub).

Definition gamma_diamond (d : diamond) (c1 c2 : cval) : Prop :=
  gamma_oct_val_rel d.(d_add) OpAdd c1 c2 /\
  gamma_oct_val_rel d.(d_sub) OpSub c1 c2.

(** ========================================================================= *)
(** Exact decidable structural equalities (discrete, zero axioms)             *)
(** ========================================================================= *)

Definition opt_Z_eqb (a b : option Z) : bool :=
  match a, b with
  | None, None => true
  | Some x, Some y => Z.eqb x y
  | _, _ => false
  end.

Lemma opt_Z_eqb_eq : forall a b, opt_Z_eqb a b = true <-> a = b.
Proof.
  intros [x|] [y|]; simpl; split; intro H; try reflexivity; try discriminate.
  - apply Z.eqb_eq in H. congruence.
  - inversion H; subst. apply Z.eqb_refl.
Qed.

Definition itv_eqb (t1 t2 : IvalSpec.itv) : bool :=
  opt_Z_eqb t1.(IvalSpec.min) t2.(IvalSpec.min) &&
  opt_Z_eqb t1.(IvalSpec.max) t2.(IvalSpec.max) &&
  Z.eqb t1.(IvalSpec.rem) t2.(IvalSpec.rem) &&
  Z.eqb t1.(IvalSpec.modu) t2.(IvalSpec.modu).

Lemma itv_eqb_eq : forall t1 t2, itv_eqb t1 t2 = true <-> t1 = t2.
Proof.
  intros [mn1 mx1 r1 m1] [mn2 mx2 r2 m2]. unfold itv_eqb; simpl.
  rewrite !andb_true_iff, !opt_Z_eqb_eq, !Z.eqb_eq.
  split.
  - intros [[[-> ->] ->] ->]. reflexivity.
  - intro H; inversion H; auto.
Qed.

Definition fval_eqb (f1 f2 : fval64) : bool :=
  match f1, f2 with
  | FNaN, FNaN => true
  | FItv lo1 hi1 n1, FItv lo2 hi2 n2 =>
      flt_eqb prec64 emax64 lo1 lo2 &&
      flt_eqb prec64 emax64 hi1 hi2 &&
      Bool.eqb n1 n2
  | _, _ => false
  end.

Lemma fval_eqb_eq : forall f1 f2, fval_eqb f1 f2 = true <-> f1 = f2.
Proof.
  intros [| lo1 hi1 n1] [| lo2 hi2 n2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - rewrite !andb_true_iff, !flt_eqb_eq, Bool.eqb_true_iff in H
      by (exact prec64_gt_1 || exact prec64_lt_emax64).
    destruct H as [[-> ->] ->]. reflexivity.
  - inversion H; subst.
    rewrite !andb_true_iff, !flt_eqb_eq, Bool.eqb_true_iff
      by (exact prec64_gt_1 || exact prec64_lt_emax64).
    auto.
Qed.

Definition ov_eqb (v1 v2 : oct_val) : bool :=
  match v1, v2 with
  | OVInt t1, OVInt t2 => itv_eqb t1 t2
  | OVFloat f1, OVFloat f2 => fval_eqb f1 f2
  | _, _ => false
  end.

Lemma ov_eqb_eq : forall v1 v2, ov_eqb v1 v2 = true <-> v1 = v2.
Proof.
  intros [t1 | f1] [t2 | f2]; simpl; split; intro H; try discriminate.
  - apply itv_eqb_eq in H. congruence.
  - inversion H; subst. apply itv_eqb_eq; reflexivity.
  - apply fval_eqb_eq in H. congruence.
  - inversion H; subst. apply fval_eqb_eq; reflexivity.
Qed.

Lemma ov_eqb_refl : forall v, ov_eqb v v = true.
Proof. intro v. apply ov_eqb_eq. reflexivity. Qed.

Definition diamond_eqb (d1 d2 : diamond) : bool :=
  ov_eqb d1.(d_add) d2.(d_add) && ov_eqb d1.(d_sub) d2.(d_sub).

Lemma diamond_eqb_eq : forall d1 d2, diamond_eqb d1 d2 = true <-> d1 = d2.
Proof.
  intros [a1 s1] [a2 s2]. unfold diamond_eqb; simpl.
  rewrite andb_true_iff, !ov_eqb_eq.
  split; [intros [-> ->]; reflexivity | intro H; inversion H; auto].
Qed.

Lemma diamond_eqb_refl : forall d, diamond_eqb d d = true.
Proof. intro d. apply diamond_eqb_eq. reflexivity. Qed.

(** ========================================================================= *)
(** Bit-level memory zones ([oct_mzone]) and variable dependencies ([oct_vdep]) *)
(** ========================================================================= *)

(** A finite sorted list of inclusive bit ranges [(lo, hi)] with [lo <= hi],
    or [None] representing all bits of a base ([Int_Intervals.top]). *)
Definition bit_ranges : Type := option (list (Z * Z)).

Fixpoint bit_list_eqb (l1 l2 : list (Z * Z)) : bool :=
  match l1, l2 with
  | [], [] => true
  | (a1, b1) :: t1, (a2, b2) :: t2 =>
      Z.eqb a1 a2 && Z.eqb b1 b2 && bit_list_eqb t1 t2
  | _, _ => false
  end.

Lemma bit_list_eqb_eq : forall l1 l2, bit_list_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [| [a1 b1] t1 IH]; intros [| [a2 b2] t2]; simpl;
    split; intro H; try reflexivity; try discriminate.
  - rewrite !andb_true_iff, !Z.eqb_eq, IH in H.
    destruct H as [[-> ->] ->]. reflexivity.
  - inversion H; subst. rewrite !andb_true_iff, !Z.eqb_eq, IH. auto.
Qed.

Definition bit_ranges_eqb (br1 br2 : bit_ranges) : bool :=
  match br1, br2 with
  | None, None => true
  | Some l1, Some l2 => bit_list_eqb l1 l2
  | _, _ => false
  end.

Lemma bit_ranges_eqb_eq : forall br1 br2, bit_ranges_eqb br1 br2 = true <-> br1 = br2.
Proof.
  intros [l1|] [l2|]; simpl; split; intro H; try reflexivity; try discriminate.
  - apply bit_list_eqb_eq in H. congruence.
  - inversion H; subst. apply bit_list_eqb_eq; reflexivity.
Qed.

Lemma bit_ranges_eqb_refl : forall br, bit_ranges_eqb br br = true.
Proof. intro br. apply bit_ranges_eqb_eq. reflexivity. Qed.

Definition omz_map : Type := ptree bit_ranges.

Inductive oct_mzone : Type :=
| OMZTop : oct_mzone
| OMZMap : omz_map -> oct_mzone.

Record oct_vdep : Type := mk_oct_vdep {
  vd_var : var_id;
  vd_data : oct_mzone;
  vd_indirect : oct_mzone;
}.

Definition omz_eqb_fast
    (fast_eq_omz : omz_map -> omz_map -> bool)
    (val_eq_br : bit_ranges -> bit_ranges -> bool)
    (z1 z2 : oct_mzone) : bool :=
  match z1, z2 with
  | OMZTop, OMZTop => true
  | OMZMap m1, OMZMap m2 => pt_equal fast_eq_omz val_eq_br bit_ranges_eqb m1 m2
  | _, _ => false
  end.

Definition omz_eqb (z1 z2 : oct_mzone) : bool :=
  omz_eqb_fast (fun _ _ => false) (fun _ _ => false) z1 z2.

Lemma omz_eqb_fast_eq : forall fast_eq_omz val_eq_br z1 z2,
  (forall a b, fast_eq_omz a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall a b, val_eq_br a b = true -> a = b) ->
  (match z1 with OMZTop => Logic.True | OMZMap m => wf_ptree m end) ->
  (match z2 with OMZTop => Logic.True | OMZMap m => wf_ptree m end) ->
  omz_eqb_fast fast_eq_omz val_eq_br z1 z2 = true <-> z1 = z2.
Proof.
  intros feq vfeq [| m1] [| m2] Hfeq Hvfeq Hw1 Hw2; simpl; split; intro H;
    try reflexivity; try discriminate.
  - rewrite (pt_equal_iff feq vfeq bit_ranges_eqb Hfeq Hvfeq bit_ranges_eqb_eq m1 m2 Hw1 Hw2) in H.
    congruence.
  - inversion H; subst.
    rewrite (pt_equal_iff feq vfeq bit_ranges_eqb Hfeq Hvfeq bit_ranges_eqb_eq m2 m2 Hw2 Hw2).
    reflexivity.
Qed.

Definition vdep_eqb_fast
    (fast_eq_omz : omz_map -> omz_map -> bool)
    (val_eq_br : bit_ranges -> bit_ranges -> bool)
    (d1 d2 : oct_vdep) : bool :=
  Z.eqb d1.(vd_var) d2.(vd_var) &&
  omz_eqb_fast fast_eq_omz val_eq_br d1.(vd_data) d2.(vd_data) &&
  omz_eqb_fast fast_eq_omz val_eq_br d1.(vd_indirect) d2.(vd_indirect).

Definition vdep_eqb (d1 d2 : oct_vdep) : bool :=
  vdep_eqb_fast (fun _ _ => false) (fun _ _ => false) d1 d2.

(** ========================================================================= *)
(** HptmapVerified-backed Octagon state representation and hash-consing hooks *)
(** ========================================================================= *)

Definition oct_row : Type := ptree diamond.
Definition oct_map : Type := ptree oct_row.
Definition itv_map : Type := ptree oct_val.
Definition rel_map : Type := ptree pset.
Definition dep_map : Type := ptree pset.
Definition vdep_map : Type := ptree oct_vdep.
Definition rev_map : Type := ptree pset.

Record oct_entry : Type := mk_oct_entry {
  oe_pair : var_pair;
  oe_diamond : diamond;
}.

Record itv_entry : Type := mk_itv_entry {
  ie_var : var_id;
  ie_val : oct_val;
}.

Record oct_state : Type := mk_oct_state {
  os_octs : oct_map;
  os_itvs : itv_map;
  os_rels : rel_map;
  os_deps : dep_map;
}.

(** Parametric hash-consing and O(1) physical-equality hooks for all Patricia
    maps in [Octagons_core].  The pure default [oct_hc_default] sets every
    [intern] to [id] and every [fast_eq] to [fun _ _ => false].  In OCaml,
    the adapter supplies weak hash-consing [intern] functions and unconditional
    [(==)] for every [fast_eq] / [val_eq] hook. *)
Record oct_hc_hooks : Type := mk_oct_hc_hooks {
  hc_intern_row : oct_row -> oct_row;
  hc_fast_eq_row : oct_row -> oct_row -> bool;
  hc_val_eq_diam : diamond -> diamond -> bool;
  hc_intern_oct : oct_map -> oct_map;
  hc_fast_eq_oct : oct_map -> oct_map -> bool;
  hc_intern_itv : itv_map -> itv_map;
  hc_fast_eq_itv : itv_map -> itv_map -> bool;
  hc_val_eq_ov : oct_val -> oct_val -> bool;
  hc_intern_pset : pset -> pset;
  hc_fast_eq_pset : pset -> pset -> bool;
  hc_intern_pmap : ptree pset -> ptree pset;
  hc_fast_eq_pmap : ptree pset -> ptree pset -> bool;
  hc_intern_omz : omz_map -> omz_map;
  hc_fast_eq_omz : omz_map -> omz_map -> bool;
  hc_val_eq_br : bit_ranges -> bit_ranges -> bool;
  hc_intern_vdep : vdep_map -> vdep_map;
  hc_fast_eq_vdep : vdep_map -> vdep_map -> bool;
  hc_val_eq_vdep : oct_vdep -> oct_vdep -> bool;
}.

Definition oct_hc_default : oct_hc_hooks :=
  mk_oct_hc_hooks
    (fun x => x) (fun _ _ => false) (fun _ _ => false)
    (fun x => x) (fun _ _ => false)
    (fun x => x) (fun _ _ => false) (fun _ _ => false)
    (fun x => x) (fun _ _ => false)
    (fun x => x) (fun _ _ => false)
    (fun x => x) (fun _ _ => false) (fun _ _ => false)
    (fun x => x) (fun _ _ => false) (fun _ _ => false).

Definition wf_oct_hc_hooks (h : oct_hc_hooks) : Prop :=
  (forall x, h.(hc_intern_row) x = x) /\
  (forall a b, h.(hc_fast_eq_row) a b = true -> forall k, pt_find k a = pt_find k b) /\
  (forall a b, h.(hc_val_eq_diam) a b = true -> a = b) /\
  (forall x, h.(hc_intern_oct) x = x) /\
  (forall a b, h.(hc_fast_eq_oct) a b = true -> forall k, pt_find k a = pt_find k b) /\
  (forall x, h.(hc_intern_itv) x = x) /\
  (forall a b, h.(hc_fast_eq_itv) a b = true -> forall k, pt_find k a = pt_find k b) /\
  (forall a b, h.(hc_val_eq_ov) a b = true -> a = b) /\
  (forall x, h.(hc_intern_pset) x = x) /\
  (forall a b, h.(hc_fast_eq_pset) a b = true -> forall k, pt_find k a = pt_find k b) /\
  (forall x, h.(hc_intern_pmap) x = x) /\
  (forall a b, h.(hc_fast_eq_pmap) a b = true -> forall k, pt_find k a = pt_find k b) /\
  (forall x, h.(hc_intern_omz) x = x) /\
  (forall a b, h.(hc_fast_eq_omz) a b = true -> forall k, pt_find k a = pt_find k b) /\
  (forall a b, h.(hc_val_eq_br) a b = true -> a = b) /\
  (forall x, h.(hc_intern_vdep) x = x) /\
  (forall a b, h.(hc_fast_eq_vdep) a b = true -> forall k, pt_find k a = pt_find k b) /\
  (forall a b, h.(hc_val_eq_vdep) a b = true -> a = b).

Lemma oct_hc_default_wf : wf_oct_hc_hooks oct_hc_default.
Proof.
  unfold wf_oct_hc_hooks, oct_hc_default; simpl.
  repeat split; intros; try reflexivity; discriminate.
Qed.

(** Pure functional lookups on Patricia-backed [oct_state]. *)

Definition oct_find (p : var_pair) (st : oct_state) : option diamond :=
  match pt_find p.(vp_fst) st.(os_octs) with
  | None => None
  | Some row => pt_find p.(vp_snd) row
  end.

Definition itv_find (v : var_id) (st : oct_state) : option oct_val :=
  pt_find v st.(os_itvs).

Definition rel_find_set (v : var_id) (st : oct_state) : pset :=
  match pt_find v st.(os_rels) with
  | None => ps_empty
  | Some s => s
  end.

Definition rel_find (v : var_id) (st : oct_state) : list var_id :=
  ps_elements (rel_find_set v st).

Definition dep_find_set (v : var_id) (st : oct_state) : pset :=
  match pt_find v st.(os_deps) with
  | None => ps_empty
  | Some s => s
  end.

Definition dep_find (v : var_id) (st : oct_state) : list zone_id :=
  ps_elements (dep_find_set v st).

Definition oct_entries (st : oct_state) : list oct_entry :=
  flat_map (fun xr =>
    map (fun yd => mk_oct_entry (mk_pair (fst xr) (fst yd)) (snd yd))
        (pt_to_list (snd xr)))
    (pt_to_list st.(os_octs)).

Definition itv_entries (st : oct_state) : list itv_entry :=
  map (fun kv => mk_itv_entry (fst kv) (snd kv)) (pt_to_list st.(os_itvs)).

(** ========================================================================= *)
(** Well-formedness and concretization of [oct_state]                         *)
(** ========================================================================= *)

Definition wf_oct (st : oct_state) : Prop :=
  wf_ptree st.(os_octs) /\
  (forall x row, pt_find x st.(os_octs) = Some row ->
    wf_ptree row /\
    row <> Empty /\
    (forall y d, pt_find y row = Some d ->
      x < y /\
      wf_diamond d /\
      ps_mem y (rel_find_set x st) = true /\
      ps_mem x (rel_find_set y st) = true)) /\
  wf_ptree st.(os_itvs) /\
  (forall v ov, pt_find v st.(os_itvs) = Some ov -> wf_oct_val ov) /\
  wf_ptree st.(os_rels) /\
  (forall v s, pt_find v st.(os_rels) = Some s -> wf_pset s) /\
  wf_ptree st.(os_deps) /\
  (forall v s, pt_find v st.(os_deps) = Some s -> wf_pset s).

Lemma wf_oct_find_inv : forall st p d,
  wf_oct st ->
  oct_find p st = Some d ->
  wf_pair p /\
  wf_diamond d /\
  ps_mem p.(vp_snd) (rel_find_set p.(vp_fst) st) = true /\
  ps_mem p.(vp_fst) (rel_find_set p.(vp_snd) st) = true.
Proof.
  intros st [x y] d (_ & Ho & _) Hf.
  unfold oct_find in Hf; simpl in *.
  destruct (pt_find x st.(os_octs)) as [row|] eqn:Ex; [| discriminate].
  destruct (Ho x row Ex) as (_ & _ & Hrow).
  exact (Hrow y d Hf).
Qed.

Lemma wf_oct_itv_inv : forall st v ov,
  wf_oct st ->
  itv_find v st = Some ov ->
  wf_oct_val ov.
Proof.
  intros st v ov (_ & _ & _ & Hi & _) Hf. exact (Hi v ov Hf).
Qed.

Lemma wf_oct_rel_find_set_wf : forall st v,
  wf_oct st -> wf_pset (rel_find_set v st).
Proof.
  intros st v (_ & _ & _ & _ & _ & Hr & _).
  unfold rel_find_set. destruct (pt_find v st.(os_rels)) as [s|] eqn:E.
  - exact (Hr v s E).
  - constructor.
Qed.

Lemma wf_oct_dep_find_set_wf : forall st v,
  wf_oct st -> wf_pset (dep_find_set v st).
Proof.
  intros st v (_ & _ & _ & _ & _ & _ & _ & Hd).
  unfold dep_find_set. destruct (pt_find v st.(os_deps)) as [s|] eqn:E.
  - exact (Hd v s E).
  - constructor.
Qed.

Lemma oct_entries_In_iff : forall st p d,
  wf_oct st ->
  In (mk_oct_entry p d) (oct_entries st) <-> oct_find p st = Some d.
Proof.
  intros st [x y] d [Hwo [Ho _]].
  unfold oct_entries, oct_find; cbn [vp_fst vp_snd].
  rewrite in_flat_map. split.
  - intros [[x0 row] [Hinx Hiny]]. cbn [fst snd] in Hiny.
    rewrite pt_to_list_In_iff in Hinx by exact Hwo.
    apply in_map_iff in Hiny as [[y0 d0] [Heq Hiny']].
    cbn [fst snd] in Heq. inversion Heq; subst.
    destruct (Ho x row Hinx) as [Hwr _].
    rewrite pt_to_list_In_iff in Hiny' by exact Hwr.
    unfold oct_row, oct_map in *. rewrite Hinx. exact Hiny'.
  - intro Hf. destruct (pt_find x st.(os_octs)) as [row|] eqn:Ex; [| discriminate].
    destruct (Ho x row Ex) as [Hwr _].
    exists (x, row). split.
    + rewrite pt_to_list_In_iff by exact Hwo. exact Ex.
    + cbn [fst snd]. apply in_map_iff. exists (y, d). split; [reflexivity |].
      rewrite pt_to_list_In_iff by exact Hwr. exact Hf.
Qed.

Lemma itv_entries_In_iff : forall st v ov,
  wf_oct st ->
  In (mk_itv_entry v ov) (itv_entries st) <-> itv_find v st = Some ov.
Proof.
  intros st v ov (_ & _ & Hwi & _).
  unfold itv_entries, itv_find.
  rewrite in_map_iff. split.
  - intros [[v0 ov0] [Heq Hin]]. inversion Heq; subst v0 ov0.
    rewrite pt_to_list_In_iff in Hin by exact Hwi. exact Hin.
  - intro Hf. exists (v, ov). split; [reflexivity |].
    rewrite pt_to_list_In_iff by exact Hwi. exact Hf.
Qed.

(** Predicate stating that an octagon state contains only integer relations and intervals. *)
Definition int_only_oct (st : oct_state) : Prop :=
  (forall p d, oct_find p st = Some d -> diamond_kind d = VKInt) /\
  (forall v ov, itv_find v st = Some ov -> ov_kind ov = VKInt).

(** Concrete store mapping variable IDs to concrete values. *)
Definition env : Type := var_id -> cval.

Definition gamma_oct (st : oct_state) (e : env) : Prop :=
  (forall p d, oct_find p st = Some d ->
    gamma_diamond d (e p.(vp_fst)) (e p.(vp_snd))) /\
  (forall v ov, itv_find v st = Some ov ->
    gamma_oct_val ov (e v)).
