From Stdlib Require Import ZArith Reals Lra Lia Bool List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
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
(** Sorted association lists and Octagon state representation                 *)
(** ========================================================================= *)

Record oct_entry : Type := mk_oct_entry {
  oe_pair : var_pair;
  oe_diamond : diamond;
}.

Record itv_entry : Type := mk_itv_entry {
  ie_var : var_id;
  ie_val : oct_val;
}.

Record rel_entry : Type := mk_rel_entry {
  re_var : var_id;
  re_adj : list var_id;
}.

Record dep_entry : Type := mk_dep_entry {
  de_var : var_id;
  de_zones : list zone_id;
}.

Record oct_state : Type := mk_oct_state {
  os_octs : list oct_entry;
  os_itvs : list itv_entry;
  os_rels : list rel_entry;
  os_deps : list dep_entry;
}.

(** Strict sortedness predicates. *)

Fixpoint z_sorted (l : list Z) : Prop :=
  match l with
  | [] => Logic.True
  | x :: xs =>
      match xs with
      | [] => Logic.True
      | y :: _ => x < y /\ z_sorted xs
      end
  end.

Fixpoint oct_entries_sorted (l : list oct_entry) : Prop :=
  match l with
  | [] => Logic.True
  | e :: es =>
      match es with
      | [] => Logic.True
      | e2 :: _ => pair_lt e.(oe_pair) e2.(oe_pair) /\ oct_entries_sorted es
      end
  end.

Fixpoint itv_entries_sorted (l : list itv_entry) : Prop :=
  match l with
  | [] => Logic.True
  | e :: es =>
      match es with
      | [] => Logic.True
      | e2 :: _ => e.(ie_var) < e2.(ie_var) /\ itv_entries_sorted es
      end
  end.

Fixpoint rel_entries_sorted (l : list rel_entry) : Prop :=
  match l with
  | [] => Logic.True
  | e :: es =>
      match es with
      | [] => Logic.True
      | e2 :: _ => e.(re_var) < e2.(re_var) /\ rel_entries_sorted es
      end
  end.

Fixpoint dep_entries_sorted (l : list dep_entry) : Prop :=
  match l with
  | [] => Logic.True
  | e :: es =>
      match es with
      | [] => Logic.True
      | e2 :: _ => e.(de_var) < e2.(de_var) /\ dep_entries_sorted es
      end
  end.

(** Pure functional lookups on sorted association lists. *)

Fixpoint z_mem (x : Z) (l : list Z) : bool :=
  match l with
  | [] => false
  | y :: ys =>
      match Z.compare x y with
      | Datatypes.Eq => true
      | Datatypes.Lt => false
      | Datatypes.Gt => z_mem x ys
      end
  end.

Fixpoint oct_find_aux (p : var_pair) (l : list oct_entry) : option diamond :=
  match l with
  | [] => None
  | e :: es =>
      match pair_compare p e.(oe_pair) with
      | Datatypes.Eq => Some e.(oe_diamond)
      | Datatypes.Lt => None
      | Datatypes.Gt => oct_find_aux p es
      end
  end.

Definition oct_find (p : var_pair) (st : oct_state) : option diamond :=
  oct_find_aux p st.(os_octs).

Fixpoint itv_find_aux (v : var_id) (l : list itv_entry) : option oct_val :=
  match l with
  | [] => None
  | e :: es =>
      match Z.compare v e.(ie_var) with
      | Datatypes.Eq => Some e.(ie_val)
      | Datatypes.Lt => None
      | Datatypes.Gt => itv_find_aux v es
      end
  end.

Definition itv_find (v : var_id) (st : oct_state) : option oct_val :=
  itv_find_aux v st.(os_itvs).

Fixpoint rel_find_aux (v : var_id) (l : list rel_entry) : list var_id :=
  match l with
  | [] => []
  | e :: es =>
      match Z.compare v e.(re_var) with
      | Datatypes.Eq => e.(re_adj)
      | Datatypes.Lt => []
      | Datatypes.Gt => rel_find_aux v es
      end
  end.

Definition rel_find (v : var_id) (st : oct_state) : list var_id :=
  rel_find_aux v st.(os_rels).

Fixpoint dep_find_aux (v : var_id) (l : list dep_entry) : list zone_id :=
  match l with
  | [] => []
  | e :: es =>
      match Z.compare v e.(de_var) with
      | Datatypes.Eq => e.(de_zones)
      | Datatypes.Lt => []
      | Datatypes.Gt => dep_find_aux v es
      end
  end.

Definition dep_find (v : var_id) (st : oct_state) : list zone_id :=
  dep_find_aux v st.(os_deps).

(** Lookup specification lemmas. *)

Lemma oct_find_aux_In : forall p l d,
  oct_find_aux p l = Some d -> In (mk_oct_entry p d) l.
Proof.
  intros p l. induction l as [| [p0 d0] es IH]; intros d H; simpl in *; [discriminate |].
  destruct (pair_compare p p0) eqn:Hc.
  - apply pair_compare_eq in Hc. inversion H; subst. left; reflexivity.
  - discriminate.
  - right. apply IH. exact H.
Qed.

Lemma itv_find_aux_In : forall v l ov,
  itv_find_aux v l = Some ov -> In (mk_itv_entry v ov) l.
Proof.
  intros v l. induction l as [| [v0 ov0] es IH]; intros ov H; simpl in *; [discriminate |].
  destruct (Z.compare_spec v v0); try discriminate.
  - inversion H; subst. left; reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma oct_entries_sorted_lt_all : forall e es,
  oct_entries_sorted (e :: es) ->
  forall e', In e' es -> pair_lt e.(oe_pair) e'.(oe_pair).
Proof.
  intros e es. revert e.
  induction es as [| e1 es' IH]; intros e Hs e' Hin; [contradiction |].
  simpl in Hs. destruct Hs as [Hlt Hs1].
  destruct Hin as [<- | Hin'].
  - exact Hlt.
  - eapply pair_lt_trans; [exact Hlt | apply (IH e1 Hs1 e' Hin')].
Qed.

Lemma itv_entries_sorted_lt_all : forall e es,
  itv_entries_sorted (e :: es) ->
  forall e', In e' es -> e.(ie_var) < e'.(ie_var).
Proof.
  intros e es. revert e.
  induction es as [| e1 es' IH]; intros e Hs e' Hin; [contradiction |].
  simpl in Hs. destruct Hs as [Hlt Hs1].
  destruct Hin as [<- | Hin'].
  - exact Hlt.
  - pose proof (IH e1 Hs1 e' Hin'). lia.
Qed.

Lemma oct_find_aux_complete : forall p d l,
  oct_entries_sorted l ->
  In (mk_oct_entry p d) l ->
  oct_find_aux p l = Some d.
Proof.
  intros p d l. induction l as [| [p0 d0] es IH]; intros Hs Hin; [contradiction |].
  simpl in *. destruct Hin as [Heq | Hin'].
  - inversion Heq; subst.
    rewrite (proj2 (pair_compare_eq p p) eq_refl). reflexivity.
  - assert (Hlt : pair_lt p0 p).
    { pose proof (oct_entries_sorted_lt_all (mk_oct_entry p0 d0) es Hs (mk_oct_entry p d) Hin').
      exact H. }
    rewrite (proj2 (pair_compare_gt p p0) Hlt).
    apply IH; [destruct es; [exact I | destruct Hs; assumption] | exact Hin'].
Qed.

Lemma itv_find_aux_complete : forall v ov l,
  itv_entries_sorted l ->
  In (mk_itv_entry v ov) l ->
  itv_find_aux v l = Some ov.
Proof.
  intros v ov l. induction l as [| [v0 ov0] es IH]; intros Hs Hin; [contradiction |].
  simpl in *. destruct Hin as [Heq | Hin'].
  - inversion Heq; subst. rewrite Z.compare_refl. reflexivity.
  - assert (Hlt : v0 < v).
    { pose proof (itv_entries_sorted_lt_all (mk_itv_entry v0 ov0) es Hs (mk_itv_entry v ov) Hin').
      exact H. }
    destruct (Z.compare_spec v v0); try lia.
    apply IH; [destruct es; [exact I | destruct Hs; assumption] | exact Hin'].
Qed.

(** ========================================================================= *)
(** Well-formedness and concretization of [oct_state]                         *)
(** ========================================================================= *)

Definition wf_oct (st : oct_state) : Prop :=
  oct_entries_sorted st.(os_octs) /\
  Forall (fun e =>
    wf_pair e.(oe_pair) /\
    wf_diamond e.(oe_diamond) /\
    z_mem e.(oe_pair).(vp_snd) (rel_find e.(oe_pair).(vp_fst) st) = true /\
    z_mem e.(oe_pair).(vp_fst) (rel_find e.(oe_pair).(vp_snd) st) = true) st.(os_octs) /\
  itv_entries_sorted st.(os_itvs) /\
  Forall (fun e => wf_oct_val e.(ie_val)) st.(os_itvs) /\
  rel_entries_sorted st.(os_rels) /\
  Forall (fun e => z_sorted e.(re_adj)) st.(os_rels) /\
  dep_entries_sorted st.(os_deps) /\
  Forall (fun e => z_sorted e.(de_zones)) st.(os_deps).

(** Predicate stating that an octagon state contains only integer relations and intervals. *)
Definition int_only_oct (st : oct_state) : Prop :=
  Forall (fun e => diamond_kind e.(oe_diamond) = VKInt) st.(os_octs) /\
  Forall (fun e => ov_kind e.(ie_val) = VKInt) st.(os_itvs).

(** Concrete store mapping variable IDs to concrete values. *)
Definition env : Type := var_id -> cval.

Definition gamma_oct (st : oct_state) (e : env) : Prop :=
  (forall p d, oct_find p st = Some d ->
    gamma_diamond d (e p.(vp_fst)) (e p.(vp_snd))) /\
  (forall v ov, itv_find v st = Some ov ->
    gamma_oct_val ov (e v)).

Lemma gamma_oct_iff_Forall : forall st e,
  wf_oct st ->
  gamma_oct st e <->
  (Forall (fun oe => gamma_diamond oe.(oe_diamond) (e oe.(oe_pair).(vp_fst)) (e oe.(oe_pair).(vp_snd))) st.(os_octs) /\
   Forall (fun ie => gamma_oct_val ie.(ie_val) (e ie.(ie_var))) st.(os_itvs)).
Proof.
  intros st e Hwf.
  destruct Hwf as [Hos [_ [His _]]].
  unfold gamma_oct, oct_find, itv_find.
  split.
  - intros [Ho Hi]. split.
    + rewrite Forall_forall. intros [p d] Hin.
      apply Ho. apply oct_find_aux_complete; assumption.
    + rewrite Forall_forall. intros [v ov] Hin.
      apply Hi. apply itv_find_aux_complete; assumption.
  - intros [Ho Hi]. rewrite Forall_forall in Ho, Hi. split.
    + intros p d Hf. apply oct_find_aux_In in Hf. exact (Ho _ Hf).
    + intros v ov Hf. apply itv_find_aux_In in Hf. exact (Hi _ Hf).
Qed.
