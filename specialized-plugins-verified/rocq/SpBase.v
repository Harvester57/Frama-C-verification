From Stdlib Require Import ZArith List Bool Lia PeanoNat.
Import ListNotations.
Open Scope Z_scope.

(** * SpBase: Shared foundations for Stage 46 (SpecializedPlugins_core).

    Provides the common Rocq 9.2 definitions and closed lemmas shared across
    all 10 verified Frama-C plugins:
    - Identifiers ([loc], [stmt_id], [fun_id], [state_id], [bhv_id], [tu_id])
    - Finite [zone] set algebra and reflection lemmas
    - Relational [store], volatile-aware reads, and byte-addressed memory [bmem]
    - Comparison relations ([rel_op]) with exact symmetry and negation laws
    - Kleene three-valued logic ([bool3])
    - Expression IR with pointer/address dependencies and non-interference
    - Finite directed graphs ([dgraph]) and fuel-bounded reachability. *)

Definition loc := Z.
Definition zone := list loc.
Definition stmt_id := Z.
Definition fun_id := Z.
Definition state_id := Z.
Definition bhv_id := Z.
Definition tu_id := Z.

(** ** Finite zone operations *)

Fixpoint z_mem (x : loc) (z : zone) : bool :=
  match z with
  | [] => false
  | y :: tl => Z.eqb x y || z_mem x tl
  end.

Definition z_add (x : loc) (z : zone) : zone :=
  if z_mem x z then z else x :: z.

Fixpoint z_union (z1 z2 : zone) : zone :=
  match z1 with
  | [] => z2
  | x :: tl => z_add x (z_union tl z2)
  end.

Fixpoint z_inter (z1 z2 : zone) : zone :=
  match z1 with
  | [] => []
  | x :: tl =>
      if z_mem x z2 then z_add x (z_inter tl z2) else z_inter tl z2
  end.

Fixpoint z_diff (z1 z2 : zone) : zone :=
  match z1 with
  | [] => []
  | x :: tl =>
      if z_mem x z2 then z_diff tl z2 else z_add x (z_diff tl z2)
  end.

Fixpoint z_subset (z1 z2 : zone) : bool :=
  match z1 with
  | [] => true
  | x :: tl => z_mem x z2 && z_subset tl z2
  end.

Fixpoint z_intersects (z1 z2 : zone) : bool :=
  match z1 with
  | [] => false
  | x :: tl => z_mem x z2 || z_intersects tl z2
  end.

Definition z_eqb (z1 z2 : zone) : bool :=
  z_subset z1 z2 && z_subset z2 z1.

Definition z_empty : zone := [].
Definition z_singleton (x : loc) : zone := [x].

Fixpoint z_range (base : loc) (len : nat) : zone :=
  match len with
  | O => []
  | S n => base :: z_range (base + 1) n
  end.

Fixpoint z_dedup (z : zone) : zone :=
  match z with
  | [] => []
  | x :: tl => z_add x (z_dedup tl)
  end.

(** ** Zone membership reflection and algebra *)

Lemma z_mem_iff : forall x z, z_mem x z = true <-> In x z.
Proof.
  intros x z. induction z as [| y tl IH]; simpl.
  - split; intro H; [discriminate | contradiction].
  - rewrite orb_true_iff, Z.eqb_eq, IH.
    split; intros [H | H];
      [left; symmetry; exact H | right; exact H |
       left; symmetry; exact H | right; exact H].
Qed.

Lemma z_mem_false_iff : forall x z, z_mem x z = false <-> ~ In x z.
Proof.
  intros x z. rewrite <- z_mem_iff.
  destruct (z_mem x z); split; intro H; try congruence; try contradiction.
Qed.

Lemma z_mem_add : forall x y z,
  z_mem x (z_add y z) = Z.eqb x y || z_mem x z.
Proof.
  intros x y z. unfold z_add. destruct (z_mem y z) eqn:Hy.
  - destruct (Z.eqb x y) eqn:Hxy; simpl; [| reflexivity].
    apply Z.eqb_eq in Hxy. subst. exact Hy.
  - simpl. reflexivity.
Qed.

Lemma z_mem_union : forall x z1 z2,
  z_mem x (z_union z1 z2) = z_mem x z1 || z_mem x z2.
Proof.
  intros x z1 z2. induction z1 as [| y tl IH]; simpl.
  - reflexivity.
  - rewrite z_mem_add, IH, orb_assoc. reflexivity.
Qed.

Lemma z_mem_inter : forall x z1 z2,
  z_mem x (z_inter z1 z2) = z_mem x z1 && z_mem x z2.
Proof.
  intros x z1 z2. induction z1 as [| y tl IH]; simpl.
  - reflexivity.
  - destruct (z_mem y z2) eqn:Hy.
    + rewrite z_mem_add, IH.
      destruct (Z.eqb x y) eqn:Hxy; simpl.
      * apply Z.eqb_eq in Hxy. subst. rewrite Hy. reflexivity.
      * reflexivity.
    + rewrite IH.
      destruct (Z.eqb x y) eqn:Hxy; simpl.
      * apply Z.eqb_eq in Hxy. subst. rewrite Hy, andb_false_r. reflexivity.
      * reflexivity.
Qed.

Lemma z_mem_diff : forall x z1 z2,
  z_mem x (z_diff z1 z2) = z_mem x z1 && negb (z_mem x z2).
Proof.
  intros x z1 z2. induction z1 as [| y tl IH]; simpl.
  - reflexivity.
  - destruct (z_mem y z2) eqn:Hy.
    + rewrite IH.
      destruct (Z.eqb x y) eqn:Hxy; simpl.
      * apply Z.eqb_eq in Hxy. subst. rewrite Hy. simpl.
        rewrite andb_false_r. reflexivity.
      * reflexivity.
    + rewrite z_mem_add, IH.
      destruct (Z.eqb x y) eqn:Hxy; simpl.
      * apply Z.eqb_eq in Hxy. subst. rewrite Hy. reflexivity.
      * reflexivity.
Qed.

Lemma z_mem_dedup : forall x z, z_mem x (z_dedup z) = z_mem x z.
Proof.
  intros x z. induction z as [| y tl IH]; simpl.
  - reflexivity.
  - rewrite z_mem_add, IH. reflexivity.
Qed.

Lemma z_subset_spec : forall z1 z2,
  z_subset z1 z2 = true <-> (forall x, z_mem x z1 = true -> z_mem x z2 = true).
Proof.
  intros z1 z2. induction z1 as [| y tl IH]; simpl.
  - split; [intros _ x Hx; discriminate | intros _; reflexivity].
  - rewrite andb_true_iff, IH. split.
    + intros [Hy Htl] x Hx. rewrite orb_true_iff in Hx.
      destruct Hx as [Hxy | Hx].
      * apply Z.eqb_eq in Hxy. subst. exact Hy.
      * apply Htl. exact Hx.
    + intro H. split.
      * apply H. rewrite Z.eqb_refl. reflexivity.
      * intros x Hx. apply H. rewrite Hx, orb_true_r. reflexivity.
Qed.

Lemma z_intersects_spec : forall z1 z2,
  z_intersects z1 z2 = true <-> (exists x, z_mem x z1 = true /\ z_mem x z2 = true).
Proof.
  intros z1 z2. induction z1 as [| y tl IH]; simpl.
  - split; [intro H; discriminate | intros [x [Hx _]]; discriminate].
  - rewrite orb_true_iff, IH. split.
    + intros [Hy | [x [Hx1 Hx2]]].
      * exists y. rewrite Z.eqb_refl. split; [reflexivity | exact Hy].
      * exists x. rewrite Hx1, orb_true_r. split; [reflexivity | exact Hx2].
    + intros [x [Hx1 Hx2]]. rewrite orb_true_iff in Hx1.
      destruct Hx1 as [Hxy | Hx1].
      * left. apply Z.eqb_eq in Hxy. subst. exact Hx2.
      * right. exists x. split; assumption.
Qed.

Lemma z_mem_range : forall x base len,
  z_mem x (z_range base len) = true <-> base <= x < base + Z.of_nat len.
Proof.
  intros x base len. revert base. induction len as [| n IH]; intro base; simpl.
  - split; [intro H; discriminate | lia].
  - rewrite orb_true_iff, Z.eqb_eq, IH. lia.
Qed.

Lemma z_subset_refl : forall z, z_subset z z = true.
Proof. intro z. rewrite z_subset_spec. intros x Hx. exact Hx. Qed.

Lemma z_subset_trans : forall z1 z2 z3,
  z_subset z1 z2 = true -> z_subset z2 z3 = true -> z_subset z1 z3 = true.
Proof.
  intros z1 z2 z3 H12 H23. rewrite z_subset_spec in *.
  intros x Hx. apply H23, H12, Hx.
Qed.

Lemma z_subset_union_l : forall z1 z2, z_subset z1 (z_union z1 z2) = true.
Proof.
  intros z1 z2. rewrite z_subset_spec. intros x Hx.
  rewrite z_mem_union, Hx. reflexivity.
Qed.

Lemma z_subset_union_r : forall z1 z2, z_subset z2 (z_union z1 z2) = true.
Proof.
  intros z1 z2. rewrite z_subset_spec. intros x Hx.
  rewrite z_mem_union, Hx, orb_true_r. reflexivity.
Qed.

Lemma z_subset_union_lub : forall z1 z2 z3,
  z_subset z1 z3 = true -> z_subset z2 z3 = true -> z_subset (z_union z1 z2) z3 = true.
Proof.
  intros z1 z2 z3 H1 H2. rewrite z_subset_spec in *.
  intros x Hx. rewrite z_mem_union, orb_true_iff in Hx.
  destruct Hx; auto.
Qed.

Lemma z_subset_inter_l : forall z1 z2, z_subset (z_inter z1 z2) z1 = true.
Proof.
  intros z1 z2. rewrite z_subset_spec. intros x Hx.
  rewrite z_mem_inter, andb_true_iff in Hx. exact (proj1 Hx).
Qed.

Lemma z_subset_inter_r : forall z1 z2, z_subset (z_inter z1 z2) z2 = true.
Proof.
  intros z1 z2. rewrite z_subset_spec. intros x Hx.
  rewrite z_mem_inter, andb_true_iff in Hx. exact (proj2 Hx).
Qed.

(** ** Relational stores and byte-addressed memory *)

Definition store := loc -> Z.

Definition store_upd (s : store) (x : loc) (v : Z) : store :=
  fun y => if Z.eqb y x then v else s y.

Definition agree_on (z : zone) (s1 s2 : store) : Prop :=
  forall x, z_mem x z = true -> s1 x = s2 x.

Lemma agree_on_refl : forall z s, agree_on z s s.
Proof. intros z s x _. reflexivity. Qed.

Lemma agree_on_sym : forall z s1 s2, agree_on z s1 s2 -> agree_on z s2 s1.
Proof. intros z s1 s2 H x Hx. symmetry. apply H. exact Hx. Qed.

Lemma agree_on_trans : forall z s1 s2 s3,
  agree_on z s1 s2 -> agree_on z s2 s3 -> agree_on z s1 s3.
Proof.
  intros z s1 s2 s3 H12 H23 x Hx.
  etransitivity; [apply H12 | apply H23]; exact Hx.
Qed.

Lemma agree_on_subset : forall z1 z2 s1 s2,
  z_subset z1 z2 = true -> agree_on z2 s1 s2 -> agree_on z1 s1 s2.
Proof.
  intros z1 z2 s1 s2 Hsub Hag x Hx. apply Hag.
  rewrite z_subset_spec in Hsub. apply Hsub. exact Hx.
Qed.

Lemma agree_on_union_l : forall z1 z2 s1 s2,
  agree_on (z_union z1 z2) s1 s2 -> agree_on z1 s1 s2.
Proof.
  intros z1 z2 s1 s2 H. eapply agree_on_subset; [apply z_subset_union_l | exact H].
Qed.

Lemma agree_on_union_r : forall z1 z2 s1 s2,
  agree_on (z_union z1 z2) s1 s2 -> agree_on z2 s1 s2.
Proof.
  intros z1 z2 s1 s2 H. eapply agree_on_subset; [apply z_subset_union_r | exact H].
Qed.

Lemma agree_on_union_intro : forall z1 z2 s1 s2,
  agree_on z1 s1 s2 -> agree_on z2 s1 s2 -> agree_on (z_union z1 z2) s1 s2.
Proof.
  intros z1 z2 s1 s2 H1 H2 x Hx. rewrite z_mem_union, orb_true_iff in Hx.
  destruct Hx; [apply H1 | apply H2]; assumption.
Qed.

Lemma store_upd_eq : forall s x v, store_upd s x v x = v.
Proof. intros s x v. unfold store_upd. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma store_upd_neq : forall s x y v, y <> x -> store_upd s x v y = s y.
Proof.
  intros s x y v Hne. unfold store_upd.
  destruct (Z.eqb y x) eqn:Heq; [apply Z.eqb_eq in Heq; contradiction | reflexivity].
Qed.

(** Byte-addressed memory model (0..255 bytes per address) for C memory ops. *)
Definition bmem := Z -> Z.

Definition bmem_upd (m : bmem) (a v : Z) : bmem :=
  fun x => if Z.eqb x a then (v mod 256) else m x.

Definition bmem_copy (m : bmem) (dst src len : Z) : bmem :=
  fun a =>
    if (dst <=? a) && (a <? dst + len)
    then m (src + (a - dst))
    else m a.

Definition bmem_set (m : bmem) (dst val len : Z) : bmem :=
  fun a =>
    if (dst <=? a) && (a <? dst + len)
    then (val mod 256)
    else m a.

Theorem bmem_copy_in_range : forall m dst src len i,
  0 <= i < len ->
  bmem_copy m dst src len (dst + i) = m (src + i).
Proof.
  intros m dst src len i Hi. unfold bmem_copy.
  assert (H1 : (dst <=? dst + i) = true) by (apply Z.leb_le; lia).
  assert (H2 : (dst + i <? dst + len) = true) by (apply Z.ltb_lt; lia).
  rewrite H1, H2. simpl. f_equal. lia.
Qed.

Theorem bmem_copy_outside : forall m dst src len a,
  (a < dst \/ dst + len <= a) ->
  bmem_copy m dst src len a = m a.
Proof.
  intros m dst src len a Hout. unfold bmem_copy.
  destruct Hout as [Hlt | Hge].
  - assert (H1 : (dst <=? a) = false) by (apply Z.leb_gt; lia).
    rewrite H1. reflexivity.
  - assert (H2 : (a <? dst + len) = false) by (apply Z.ltb_ge; lia).
    rewrite H2, andb_false_r. reflexivity.
Qed.

Theorem bmem_set_in_range : forall m dst val len i,
  0 <= i < len ->
  bmem_set m dst val len (dst + i) = val mod 256.
Proof.
  intros m dst val len i Hi. unfold bmem_set.
  assert (H1 : (dst <=? dst + i) = true) by (apply Z.leb_le; lia).
  assert (H2 : (dst + i <? dst + len) = true) by (apply Z.ltb_lt; lia).
  rewrite H1, H2. reflexivity.
Qed.

Theorem bmem_set_outside : forall m dst val len a,
  (a < dst \/ dst + len <= a) ->
  bmem_set m dst val len a = m a.
Proof.
  intros m dst val len a Hout. unfold bmem_set.
  destruct Hout as [Hlt | Hge].
  - assert (H1 : (dst <=? a) = false) by (apply Z.leb_gt; lia).
    rewrite H1. reflexivity.
  - assert (H2 : (a <? dst + len) = false) by (apply Z.ltb_ge; lia).
    rewrite H2, andb_false_r. reflexivity.
Qed.

(** ** Comparison relations with exact symmetry and negation *)

Inductive rel_op : Type :=
  | RLt
  | RLe
  | RGt
  | RGe
  | REq
  | RNe.

Definition rel_op_eqb (r1 r2 : rel_op) : bool :=
  match r1, r2 with
  | RLt, RLt | RLe, RLe | RGt, RGt | RGe, RGe | REq, REq | RNe, RNe => true
  | _, _ => false
  end.

Definition eval_rel (r : rel_op) (v1 v2 : Z) : bool :=
  match r with
  | RLt => Z.ltb v1 v2
  | RLe => Z.leb v1 v2
  | RGt => Z.ltb v2 v1
  | RGe => Z.leb v2 v1
  | REq => Z.eqb v1 v2
  | RNe => negb (Z.eqb v1 v2)
  end.

Definition sym_rel (r : rel_op) : rel_op :=
  match r with
  | RLt => RGt
  | RLe => RGe
  | RGt => RLt
  | RGe => RLe
  | REq => REq
  | RNe => RNe
  end.

Definition neg_rel (r : rel_op) : rel_op :=
  match r with
  | RLt => RGe
  | RLe => RGt
  | RGt => RLe
  | RGe => RLt
  | REq => RNe
  | RNe => REq
  end.

Theorem eval_rel_sym : forall r v1 v2,
  eval_rel (sym_rel r) v2 v1 = eval_rel r v1 v2.
Proof.
  intros [] v1 v2; simpl; try reflexivity.
  - apply Z.eqb_sym.
  - rewrite Z.eqb_sym. reflexivity.
Qed.

Theorem eval_rel_neg : forall r v1 v2,
  eval_rel (neg_rel r) v1 v2 = negb (eval_rel r v1 v2).
Proof.
  intros [] v1 v2; simpl.
  - destruct (Z.leb v2 v1) eqn:H1, (Z.ltb v1 v2) eqn:H2;
      try reflexivity;
      [apply Z.leb_le in H1; apply Z.ltb_lt in H2; lia |
       apply Z.leb_gt in H1; apply Z.ltb_ge in H2; lia].
  - destruct (Z.ltb v2 v1) eqn:H1, (Z.leb v1 v2) eqn:H2;
      try reflexivity;
      [apply Z.ltb_lt in H1; apply Z.leb_le in H2; lia |
       apply Z.ltb_ge in H1; apply Z.leb_gt in H2; lia].
  - destruct (Z.leb v1 v2) eqn:H1, (Z.ltb v2 v1) eqn:H2;
      try reflexivity;
      [apply Z.leb_le in H1; apply Z.ltb_lt in H2; lia |
       apply Z.leb_gt in H1; apply Z.ltb_ge in H2; lia].
  - destruct (Z.ltb v1 v2) eqn:H1, (Z.leb v2 v1) eqn:H2;
      try reflexivity;
      [apply Z.ltb_lt in H1; apply Z.leb_le in H2; lia |
       apply Z.ltb_ge in H1; apply Z.leb_gt in H2; lia].
  - reflexivity.
  - rewrite negb_involutive. reflexivity.
Qed.

(** ** Kleene three-valued logic (shared by Aorai and analyses) *)

Inductive bool3 : Type :=
  | B3True
  | B3False
  | B3Undef.

Definition b3_of_bool (b : bool) : bool3 :=
  if b then B3True else B3False.

Definition b3_not (v : bool3) : bool3 :=
  match v with
  | B3True => B3False
  | B3False => B3True
  | B3Undef => B3Undef
  end.

Definition b3_and (v1 v2 : bool3) : bool3 :=
  match v1, v2 with
  | B3False, _ | _, B3False => B3False
  | B3True, B3True => B3True
  | _, _ => B3Undef
  end.

Definition b3_or (v1 v2 : bool3) : bool3 :=
  match v1, v2 with
  | B3True, _ | _, B3True => B3True
  | B3False, B3False => B3False
  | _, _ => B3Undef
  end.

Definition b3_refines (b : bool) (v : bool3) : Prop :=
  match v with
  | B3True => b = true
  | B3False => b = false
  | B3Undef => True
  end.

Theorem b3_not_sound : forall b v,
  b3_refines b v -> b3_refines (negb b) (b3_not v).
Proof.
  intros b [] H; simpl in *; subst; reflexivity || exact I.
Qed.

Theorem b3_and_sound : forall b1 b2 v1 v2,
  b3_refines b1 v1 -> b3_refines b2 v2 -> b3_refines (b1 && b2) (b3_and v1 v2).
Proof.
  intros b1 b2 [] [] H1 H2; simpl in *; subst;
    try reflexivity; try exact I; rewrite andb_false_r; reflexivity.
Qed.

Theorem b3_or_sound : forall b1 b2 v1 v2,
  b3_refines b1 v1 -> b3_refines b2 v2 -> b3_refines (b1 || b2) (b3_or v1 v2).
Proof.
  intros b1 b2 [] [] H1 H2; simpl in *; subst;
    try reflexivity; try exact I; rewrite orb_true_r; reflexivity.
Qed.

(** ** Core expression IR with volatile reads and address dependencies *)

Inductive binop : Type :=
  | BAdd
  | BSub
  | BMul
  | BEq
  | BLt.

Inductive expr : Type :=
  | EConst (n : Z)
  | EVar (x : loc)
  | ELoad (addr : expr) (pts : zone)
  | EBinop (op : binop) (e1 e2 : expr).

Definition eval_binop (op : binop) (v1 v2 : Z) : Z :=
  match op with
  | BAdd => v1 + v2
  | BSub => v1 - v2
  | BMul => v1 * v2
  | BEq => if Z.eqb v1 v2 then 1 else 0
  | BLt => if Z.ltb v1 v2 then 1 else 0
  end.

Definition read_loc (is_vol : loc -> bool) (env_vol : store) (s : store) (x : loc) : Z :=
  if is_vol x then env_vol x else s x.

Fixpoint eval_expr (is_vol : loc -> bool) (env_vol : store) (s : store) (e : expr) : Z :=
  match e with
  | EConst n => n
  | EVar x => read_loc is_vol env_vol s x
  | ELoad addr _ =>
      let a := eval_expr is_vol env_vol s addr in
      read_loc is_vol env_vol s a
  | EBinop op e1 e2 =>
      eval_binop op (eval_expr is_vol env_vol s e1) (eval_expr is_vol env_vol s e2)
  end.

Fixpoint expr_pts_sound (is_vol : loc -> bool) (env_vol : store) (s : store) (e : expr) : Prop :=
  match e with
  | EConst _ => True
  | EVar _ => True
  | ELoad addr pts =>
      expr_pts_sound is_vol env_vol s addr /\
      z_mem (eval_expr is_vol env_vol s addr) pts = true
  | EBinop _ e1 e2 =>
      expr_pts_sound is_vol env_vol s e1 /\ expr_pts_sound is_vol env_vol s e2
  end.

Fixpoint expr_direct_deps (e : expr) : zone :=
  match e with
  | EConst _ => z_empty
  | EVar x => z_singleton x
  | ELoad _ pts => pts
  | EBinop _ e1 e2 => z_union (expr_direct_deps e1) (expr_direct_deps e2)
  end.

Fixpoint expr_addr_deps (e : expr) : zone :=
  match e with
  | EConst _ => z_empty
  | EVar _ => z_empty
  | ELoad addr _ => z_union (expr_direct_deps addr) (expr_addr_deps addr)
  | EBinop _ e1 e2 => z_union (expr_addr_deps e1) (expr_addr_deps e2)
  end.

Definition expr_all_deps (e : expr) : zone :=
  z_union (expr_direct_deps e) (expr_addr_deps e).

Theorem eval_expr_noninterference :
  forall is_vol env1 env2 s1 s2 e,
    expr_pts_sound is_vol env1 s1 e ->
    agree_on (expr_all_deps e) s1 s2 ->
    agree_on (expr_all_deps e) env1 env2 ->
    eval_expr is_vol env1 s1 e = eval_expr is_vol env2 s2 e.
Proof.
  intros is_vol env1 env2 s1 s2 e.
  induction e as [n | x | addr IH pts | op e1 IH1 e2 IH2];
    intros Hpts Hs Henv; simpl in *.
  - reflexivity.
  - unfold read_loc. destruct (is_vol x).
    + apply Henv. unfold expr_all_deps. simpl. rewrite Z.eqb_refl. reflexivity.
    + apply Hs. unfold expr_all_deps. simpl. rewrite Z.eqb_refl. reflexivity.
  - destruct Hpts as [Hpts_addr Hmem].
    assert (Haddr_eq : eval_expr is_vol env1 s1 addr = eval_expr is_vol env2 s2 addr).
    { apply IH; [exact Hpts_addr | | ].
      - eapply agree_on_subset; [| exact Hs].
        unfold expr_all_deps. simpl. apply z_subset_union_r.
      - eapply agree_on_subset; [| exact Henv].
        unfold expr_all_deps. simpl. apply z_subset_union_r. }
    rewrite <- Haddr_eq. unfold read_loc.
    destruct (is_vol (eval_expr is_vol env1 s1 addr)).
    + apply Henv. unfold expr_all_deps. simpl.
      rewrite z_mem_union, Hmem. reflexivity.
    + apply Hs. unfold expr_all_deps. simpl.
      rewrite z_mem_union, Hmem. reflexivity.
  - destruct Hpts as [Hp1 Hp2].
    f_equal.
    + apply IH1; [exact Hp1 | | ].
      * eapply agree_on_subset; [| exact Hs].
        unfold expr_all_deps. simpl.
        apply z_subset_union_lub;
          [eapply z_subset_trans; [apply z_subset_union_l | apply z_subset_union_l] |
           eapply z_subset_trans; [apply z_subset_union_l | apply z_subset_union_r]].
      * eapply agree_on_subset; [| exact Henv].
        unfold expr_all_deps. simpl.
        apply z_subset_union_lub;
          [eapply z_subset_trans; [apply z_subset_union_l | apply z_subset_union_l] |
           eapply z_subset_trans; [apply z_subset_union_l | apply z_subset_union_r]].
    + apply IH2; [exact Hp2 | | ].
      * eapply agree_on_subset; [| exact Hs].
        unfold expr_all_deps. simpl.
        apply z_subset_union_lub;
          [eapply z_subset_trans; [apply z_subset_union_r | apply z_subset_union_l] |
           eapply z_subset_trans; [apply z_subset_union_r | apply z_subset_union_r]].
      * eapply agree_on_subset; [| exact Henv].
        unfold expr_all_deps. simpl.
        apply z_subset_union_lub;
          [eapply z_subset_trans; [apply z_subset_union_r | apply z_subset_union_l] |
           eapply z_subset_trans; [apply z_subset_union_r | apply z_subset_union_r]].
Qed.

(** ** Finite directed graphs and fuel-bounded reachability *)

Record dgraph : Type := mkDGraph {
  dg_nodes : zone;
  dg_edges : list (Z * Z);
}.

Definition dg_succs (g : dgraph) (u : Z) : zone :=
  fold_right
    (fun e acc => if Z.eqb (fst e) u then z_add (snd e) acc else acc)
    [] (dg_edges g).

Definition dg_preds (g : dgraph) (v : Z) : zone :=
  fold_right
    (fun e acc => if Z.eqb (snd e) v then z_add (fst e) acc else acc)
    [] (dg_edges g).

Fixpoint dg_step (g : dgraph) (front : zone) : zone :=
  match front with
  | [] => []
  | u :: tl => z_union (dg_succs g u) (dg_step g tl)
  end.

Fixpoint dg_reach_fuel (fuel : nat) (g : dgraph) (vis : zone) : zone :=
  match fuel with
  | O => vis
  | S n => dg_reach_fuel n g (z_union vis (dg_step g vis))
  end.

Definition dg_reach (g : dgraph) (roots : zone) : zone :=
  dg_reach_fuel (length (dg_nodes g)) g (z_inter roots (dg_nodes g)).

Lemma dg_succs_mem : forall g u v,
  z_mem v (dg_succs g u) = true <-> In (u, v) (dg_edges g).
Proof.
  intros [ns es] u v. unfold dg_succs. simpl.
  induction es as [| [a b] tl IH]; simpl.
  - split; [intro H; discriminate | contradiction].
  - destruct (Z.eqb a u) eqn:Hau.
    + apply Z.eqb_eq in Hau. subst.
      rewrite z_mem_add, orb_true_iff, Z.eqb_eq, IH.
      split.
      * intros [Heq | Hin]; [left; subst; reflexivity | right; exact Hin].
      * intros [Heq | Hin]; [left; inversion Heq; reflexivity | right; exact Hin].
    + rewrite IH. split; [intro Hin; right; exact Hin |].
      intros [Heq | Hin]; [inversion Heq; subst; rewrite Z.eqb_refl in Hau; discriminate | exact Hin].
Qed.

Lemma dg_step_mem : forall g front v,
  z_mem v (dg_step g front) = true <->
  exists u, z_mem u front = true /\ In (u, v) (dg_edges g).
Proof.
  intros g front v. induction front as [| a tl IH]; simpl.
  - split; [intro H; discriminate | intros [u [Hu _]]; discriminate].
  - rewrite z_mem_union, orb_true_iff, dg_succs_mem, IH.
    split.
    + intros [He | [u [Hu Hin]]].
      * exists a. rewrite Z.eqb_refl. split; [reflexivity | exact He].
      * exists u. rewrite Hu, orb_true_r. split; [reflexivity | exact Hin].
    + intros [u [Hu Hin]]. rewrite orb_true_iff in Hu.
      destruct Hu as [Hua | Hu].
      * left. apply Z.eqb_eq in Hua. subst. exact Hin.
      * right. exists u. split; assumption.
Qed.

Lemma dg_reach_fuel_subset_init : forall fuel g vis,
  z_subset vis (dg_reach_fuel fuel g vis) = true.
Proof.
  induction fuel as [| n IH]; intros g vis; simpl.
  - apply z_subset_refl.
  - eapply z_subset_trans; [apply z_subset_union_l | apply IH].
Qed.

Theorem dg_reach_contains_roots : forall g roots r,
  z_mem r roots = true ->
  z_mem r (dg_nodes g) = true ->
  z_mem r (dg_reach g roots) = true.
Proof.
  intros g roots r Hr Hn. unfold dg_reach.
  pose proof (dg_reach_fuel_subset_init (length (dg_nodes g)) g (z_inter roots (dg_nodes g))) as Hsub.
  rewrite z_subset_spec in Hsub. apply Hsub.
  rewrite z_mem_inter, Hr, Hn. reflexivity.
Qed.
