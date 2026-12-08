From Stdlib Require Import ZArith List Bool Lia PeanoNat.
Import ListNotations.
Open Scope Z_scope.

(** * FpsBase: Common locations, finite zones, relational stores, and core IR.

    Provides the shared foundation for Stage 43 (FromPdgSlicing_core):
    - [loc] (Z-indexed memory locations) and finite [zone] algebra
    - Relational stores, volatile-location oracle streams, and state agreement
    - Structured imperative IR with indirect loads/stores, partial array
      initializers, loops, function calls, ACSL assertions, and inline asm. *)

Definition loc := Z.
Definition zone := list loc.
Definition stmt_id := Z.
Definition fun_id := Z.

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

(** ** Zone membership reflection lemmas *)

Lemma z_mem_iff : forall x z, z_mem x z = true <-> In x z.
Proof.
  intros x z. induction z as [| y tl IH]; simpl.
  - split; intro H; [discriminate | contradiction].
  - rewrite orb_true_iff, Z.eqb_eq, IH.
    split; intros [H | H]; [left; symmetry; exact H | right; exact H | left; symmetry; exact H | right; exact H].
Qed.

Lemma z_mem_false_iff : forall x z, z_mem x z = false <-> ~ In x z.
Proof.
  intros x z. rewrite <- z_mem_iff. destruct (z_mem x z); split; intro H; try congruence; try contradiction.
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
      * apply Z.eqb_eq in Hxy. subst. rewrite Hy. simpl. rewrite andb_false_r. reflexivity.
      * reflexivity.
    + rewrite z_mem_add, IH.
      destruct (Z.eqb x y) eqn:Hxy; simpl.
      * apply Z.eqb_eq in Hxy. subst. rewrite Hy. reflexivity.
      * reflexivity.
Qed.

Lemma z_subset_spec : forall z1 z2,
  z_subset z1 z2 = true <-> (forall x, z_mem x z1 = true -> z_mem x z2 = true).
Proof.
  intros z1 z2. induction z1 as [| y tl IH]; simpl.
  - split.
    + intros _ x Hx. discriminate.
    + intros _. reflexivity.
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
    + intros [x [Hx1 Hx2]]. rewrite orb_true_iff in Hx1. destruct Hx1 as [Hxy | Hx1].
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
Proof.
  intro z. rewrite z_subset_spec. intros x Hx. exact Hx.
Qed.

Lemma z_subset_trans : forall z1 z2 z3,
  z_subset z1 z2 = true -> z_subset z2 z3 = true -> z_subset z1 z3 = true.
Proof.
  intros z1 z2 z3 H12 H23. rewrite z_subset_spec in *.
  intros x Hx. apply H23, H12, Hx.
Qed.

Lemma z_subset_union_l : forall z1 z2, z_subset z1 (z_union z1 z2) = true.
Proof.
  intros z1 z2. rewrite z_subset_spec. intros x Hx. rewrite z_mem_union, Hx. reflexivity.
Qed.

Lemma z_subset_union_r : forall z1 z2, z_subset z2 (z_union z1 z2) = true.
Proof.
  intros z1 z2. rewrite z_subset_spec. intros x Hx. rewrite z_mem_union, Hx, orb_true_r. reflexivity.
Qed.

Lemma z_subset_union_lub : forall z1 z2 z3,
  z_subset z1 z3 = true -> z_subset z2 z3 = true -> z_subset (z_union z1 z2) z3 = true.
Proof.
  intros z1 z2 z3 H1 H2. rewrite z_subset_spec in *.
  intros x Hx. rewrite z_mem_union, orb_true_iff in Hx. destruct Hx; auto.
Qed.

(** ** Relational stores and state agreement *)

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
Proof. intros z s1 s2 s3 H12 H23 x Hx. etransitivity; [apply H12 | apply H23]; exact Hx. Qed.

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

(** ** Core expression language with direct and indirect (pointer/array) reads *)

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

(** Volatile-aware store read: non-volatile reads return [s x]; volatile reads
    return an external environment value [env_vol x], independent of prior writes. *)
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

(** Sound over-approximation predicate for [ELoad addr pts] annotations:
    the evaluated address is always contained in [pts]. *)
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
  induction e as [n | x | addr IH pts | op e1 IH1 e2 IH2]; intros Hpts Hs Henv; simpl in *.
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
    + apply Henv. unfold expr_all_deps. simpl. rewrite z_mem_union, Hmem. reflexivity.
    + apply Hs. unfold expr_all_deps. simpl. rewrite z_mem_union, Hmem. reflexivity.
  - destruct Hpts as [Hp1 Hp2].
    assert (Hsub1 : z_subset (expr_all_deps e1) (expr_all_deps (EBinop op e1 e2)) = true).
    { unfold expr_all_deps. simpl. rewrite z_subset_spec. intros x Hx.
      rewrite z_mem_union, orb_true_iff in *.
      destruct Hx as [Hx | Hx].
      - left. rewrite z_mem_union, Hx. reflexivity.
      - right. rewrite z_mem_union, Hx. reflexivity. }
    assert (Hsub2 : z_subset (expr_all_deps e2) (expr_all_deps (EBinop op e1 e2)) = true).
    { unfold expr_all_deps. simpl. rewrite z_subset_spec. intros x Hx.
      rewrite z_mem_union, orb_true_iff in *.
      destruct Hx as [Hx | Hx].
      - left. rewrite z_mem_union, Hx, orb_true_r. reflexivity.
      - right. rewrite z_mem_union, Hx, orb_true_r. reflexivity. }
    rewrite (IH1 Hp1 (agree_on_subset _ _ _ _ Hsub1 Hs) (agree_on_subset _ _ _ _ Hsub1 Henv)).
    rewrite (IH2 Hp2 (agree_on_subset _ _ _ _ Hsub2 Hs) (agree_on_subset _ _ _ _ Hsub2 Henv)).
    reflexivity.
Qed.

(** ** Core imperative statement language *)

Inductive stmt : Type :=
  | SSkip
  | SAssign (x : loc) (e : expr)
  | SStore (addr : expr) (e : expr) (targets : zone)
  | SArrayInit (base : loc) (len : nat) (inits : list (nat * expr))
  | SSeq (s1 s2 : stmt)
  | SIf (cond : expr) (s1 s2 : stmt)
  | SWhile (cond : expr) (body : stmt)
  | SAsm (outs : zone) (delta : Z).

Fixpoint store_zero_range (s : store) (base : loc) (len : nat) : store :=
  match len with
  | O => s
  | S n => store_zero_range (store_upd s base 0) (base + 1) n
  end.

Fixpoint exec_array_inits
    (is_vol : loc -> bool) (env_vol : store) (base : loc)
    (inits : list (nat * expr)) (s : store) : store :=
  match inits with
  | [] => s
  | (idx, e) :: tl =>
      let v := eval_expr is_vol env_vol s e in
      exec_array_inits is_vol env_vol base tl (store_upd s (base + Z.of_nat idx) v)
  end.

Fixpoint exec_asm_outs (outs : zone) (delta : Z) (s : store) : store :=
  match outs with
  | [] => s
  | x :: tl => exec_asm_outs tl delta (store_upd s x (s x + delta))
  end.

Fixpoint exec_stmt
    (fuel : nat) (is_vol : loc -> bool) (env_vol : store)
    (s : store) (st : stmt) : option store :=
  match fuel with
  | O => None
  | S fuel' =>
      match st with
      | SSkip => Some s
      | SAssign x e =>
          Some (store_upd s x (eval_expr is_vol env_vol s e))
      | SStore addr e _ =>
          let a := eval_expr is_vol env_vol s addr in
          let v := eval_expr is_vol env_vol s e in
          Some (store_upd s a v)
      | SArrayInit base len inits =>
          let s0 := store_zero_range s base len in
          Some (exec_array_inits is_vol env_vol base inits s0)
      | SSeq s1 s2 =>
          match exec_stmt fuel' is_vol env_vol s s1 with
          | None => None
          | Some s' => exec_stmt fuel' is_vol env_vol s' s2
          end
      | SIf cond s1 s2 =>
          if Z.eqb (eval_expr is_vol env_vol s cond) 0
          then exec_stmt fuel' is_vol env_vol s s2
          else exec_stmt fuel' is_vol env_vol s s1
      | SWhile cond body =>
          if Z.eqb (eval_expr is_vol env_vol s cond) 0
          then Some s
          else
            match exec_stmt fuel' is_vol env_vol s body with
            | None => None
            | Some s' => exec_stmt fuel' is_vol env_vol s' (SWhile cond body)
            end
      | SAsm outs delta =>
          Some (exec_asm_outs outs delta s)
      end
  end.

Lemma store_zero_range_outside : forall base len s x,
  z_mem x (z_range base len) = false ->
  store_zero_range s base len x = s x.
Proof.
  intros base len. revert base. induction len as [| n IH]; intros base s x Hout; simpl in *.
  - reflexivity.
  - rewrite orb_false_iff, Z.eqb_neq in Hout. destruct Hout as [Hne Hrest].
    rewrite IH; [| exact Hrest]. apply store_upd_neq. exact Hne.
Qed.

Lemma store_zero_range_inside : forall base len s x,
  z_mem x (z_range base len) = true ->
  store_zero_range s base len x = 0.
Proof.
  intros base len. revert base. induction len as [| n IH]; intros base s x Hin; simpl in *.
  - discriminate.
  - rewrite orb_true_iff, Z.eqb_eq in Hin. destruct Hin as [Heq | Hrest].
    + subst x. rewrite store_zero_range_outside.
      * apply store_upd_eq.
      * apply z_mem_false_iff. rewrite <- z_mem_iff, z_mem_range. lia.
    + apply IH. exact Hrest.
Qed.

Lemma exec_asm_outs_outside : forall outs delta s x,
  z_mem x outs = false ->
  exec_asm_outs outs delta s x = s x.
Proof.
  induction outs as [| y tl IH]; intros delta s x Hout; simpl in *.
  - reflexivity.
  - rewrite orb_false_iff, Z.eqb_neq in Hout. destruct Hout as [Hne Hrest].
    rewrite IH; [| exact Hrest]. apply store_upd_neq. exact Hne.
Qed.
