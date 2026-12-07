(** * EvaAutomata: formal model of [plugins/eva/src/ast/eva_automata.ml].

    Verifies:
    - WTO vertex priority ([LoopHead] strictly preferred over ordinary
      statements and internal vertices, fixing the upstream priority tie
      at [eva_automata.ml:177-184]);
    - Bourdoncle WTO index nesting ([is_wto_head], [is_back_edge],
      [wto_index_diff] entry/exit characterization);
    - Safe total [loop_stmt] returning [option Z] (replacing unguarded
      [Option.get] at [eva_automata.ml:349]);
    - CFG step reachability and [Enter]/[Leave] block scope balance. *)

From Stdlib Require Import ZArith List Bool Lia.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Vertices, WTO indices, and transitions                         *)
(** ========================================================================= *)

Inductive vertex_info : Type :=
| VLoopHead (loop_sid : Z)
| VNoneInfo.

Record vertex : Type := mk_vertex {
  v_key : Z;
  v_start_of : option Z;
  v_info : vertex_info;
  v_wto_index : list Z; (* enclosing WTO head keys, innermost first *)
}.

Definition vertex_eqb (v1 v2 : vertex) : bool :=
  Z.eqb (v_key v1) (v_key v2).

(** Upstream priority ([eva_automata.ml:177-184]): ties [LoopHead] (1) with
    ordinary statements ([Some _] -> 1). *)
Definition wto_priority_upstream (v : vertex) : Z :=
  match v_info v with
  | VLoopHead _ => 1
  | VNoneInfo =>
    match v_start_of v with
    | Some _ => 1
    | None => 0
    end
  end.

(** Verified priority: [LoopHead] (2) > ordinary statement (1) > internal (0). *)
Definition wto_priority (v : vertex) : Z :=
  match v_info v with
  | VLoopHead _ => 2
  | VNoneInfo =>
    match v_start_of v with
    | Some _ => 1
    | None => 0
    end
  end.

Definition wto_pref (v1 v2 : vertex) : Z :=
  wto_priority v1 - wto_priority v2.

Theorem wto_priority_loop_head_strict : forall v_loop v_stmt,
  (exists sid, v_info v_loop = VLoopHead sid) ->
  v_info v_stmt = VNoneInfo ->
  0 < wto_pref v_loop v_stmt.
Proof.
  intros v_loop v_stmt [sid Hl] Hs.
  unfold wto_pref, wto_priority.
  rewrite Hl, Hs.
  destruct (v_start_of v_stmt); lia.
Qed.

Theorem wto_priority_bounds : forall v,
  0 <= wto_priority v <= 2.
Proof.
  intros [k st inf idx]; unfold wto_priority; simpl.
  destruct inf; [lia | destruct st; lia].
Qed.

(** Safe [loop_stmt]: returns [option Z] rather than raising on [None]. *)
Definition loop_stmt (head : vertex) : option Z :=
  match v_info head with
  | VLoopHead sid => Some sid
  | VNoneInfo => v_start_of head
  end.

Theorem loop_stmt_on_loop_head : forall v sid,
  v_info v = VLoopHead sid ->
  loop_stmt v = Some sid.
Proof.
  intros v sid H. unfold loop_stmt. rewrite H. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: Bourdoncle WTO head, back-edge, and index difference           *)
(** ========================================================================= *)

Definition is_wto_head (v : vertex) : bool :=
  match v_wto_index v with
  | h :: _ => Z.eqb h (v_key v)
  | [] => false
  end.

Definition is_back_edge (src dst : vertex) : bool :=
  is_wto_head dst && existsb (Z.eqb (v_key dst)) (v_wto_index src).

Theorem is_back_edge_iff_head_in_index : forall src dst,
  is_back_edge src dst = true <->
  is_wto_head dst = true /\ In (v_key dst) (v_wto_index src).
Proof.
  intros src dst. unfold is_back_edge.
  rewrite Bool.andb_true_iff, existsb_exists.
  split.
  - intros [Hh [x [Hin Heq]]]. apply Z.eqb_eq in Heq; subst; auto.
  - intros [Hh Hin]. split; [exact Hh | exists (v_key dst); split; [exact Hin | apply Z.eqb_refl]].
Qed.

(** Strip common prefix of two outermost-first lists to compute [(left, entered)]. *)
Fixpoint strip_common_prefix (l1 l2 : list Z) : list Z * list Z :=
  match l1, l2 with
  | x :: xs, y :: ys =>
    if Z.eqb x y then strip_common_prefix xs ys
    else (l1, l2)
  | _, _ => (l1, l2)
  end.

(** [wto_index_diff v1 v2]: returns [(left, entered)] where [left] lists
    exited components innermost-first and [entered] lists entered components
    outermost-first (matching [eva_automata.ml:320-335]). *)
Definition wto_index_diff (v1 v2 : vertex) : list Z * list Z :=
  let '(left_outer, entered_outer) :=
    strip_common_prefix (rev (v_wto_index v1)) (rev (v_wto_index v2)) in
  (rev left_outer, entered_outer).

Lemma strip_common_prefix_refl : forall l,
  strip_common_prefix l l = ([], []).
Proof.
  induction l as [|x xs IH]; simpl; [reflexivity |].
  rewrite Z.eqb_refl. exact IH.
Qed.

Theorem wto_index_diff_self_empty : forall v,
  wto_index_diff v v = ([], []).
Proof.
  intros v. unfold wto_index_diff.
  rewrite strip_common_prefix_refl. reflexivity.
Qed.

Lemma strip_common_prefix_head_ne : forall l1 l2 a xs b ys,
  strip_common_prefix l1 l2 = (a :: xs, b :: ys) ->
  a <> b.
Proof.
  induction l1 as [|x r1 IH]; intros [|y r2] a xs b ys H; simpl in H;
    try discriminate.
  destruct (Z.eqb_spec x y).
  - eapply IH; exact H.
  - inversion H; subst; exact n.
Qed.

Theorem wto_index_diff_enter_child : forall v1 v2 h,
  v_wto_index v2 = h :: v_wto_index v1 ->
  wto_index_diff v1 v2 = ([], [h]).
Proof.
  intros v1 v2 h Hidx.
  unfold wto_index_diff. rewrite Hidx. simpl.
  assert (Hgen : forall p q, strip_common_prefix p (p ++ q) = ([], q)).
  { induction p as [|x xs IH]; intros q; simpl; [reflexivity |].
    rewrite Z.eqb_refl. exact (IH q). }
  rewrite Hgen. reflexivity.
Qed.

Theorem wto_index_diff_leave_parent : forall v1 v2 h,
  v_wto_index v1 = h :: v_wto_index v2 ->
  wto_index_diff v1 v2 = ([h], []).
Proof.
  intros v1 v2 h Hidx.
  unfold wto_index_diff. rewrite Hidx. simpl.
  assert (Hgen : forall p q, strip_common_prefix (p ++ q) p = (q, [])).
  { induction p as [|x xs IH]; intros q; simpl.
    - destruct q; reflexivity.
    - rewrite Z.eqb_refl. exact (IH q). }
  rewrite Hgen. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: CFG transitions, reachability, and block-scope balance         *)
(** ========================================================================= *)

Inductive transition : Type :=
| TSkip
| TGuard (cond_id : Z) (pos : bool)
| TAssign (lhs : Z) (rhs : Z)
| TCall (callee_id : Z)
| TEnter (bid : Z)
| TLeave (bid : Z).

Record edge : Type := mk_edge {
  e_src : Z;
  e_dst : Z;
  e_trans : transition;
}.

Inductive cfg_reach (edges : list edge) : Z -> Z -> Prop :=
| ReachRefl : forall v, cfg_reach edges v v
| ReachStep : forall v1 v2 v3 tr,
    In (mk_edge v1 v2 tr) edges ->
    cfg_reach edges v2 v3 ->
    cfg_reach edges v1 v3.

Theorem cfg_reach_trans : forall edges v1 v2 v3,
  cfg_reach edges v1 v2 ->
  cfg_reach edges v2 v3 ->
  cfg_reach edges v1 v3.
Proof.
  intros edges v1 v2 v3 H12 H23.
  induction H12 as [v | a b c tr Hin _ IH].
  - exact H23.
  - eapply ReachStep; [exact Hin | exact (IH H23)].
Qed.

(** Scope-stack transition semantics for [Enter]/[Leave] block edges. *)
Definition step_scope (stk : list Z) (tr : transition) : option (list Z) :=
  match tr with
  | TEnter b => Some (b :: stk)
  | TLeave b =>
    match stk with
    | top :: rest => if Z.eqb top b then Some rest else None
    | [] => None
    end
  | _ => Some stk
  end.

Fixpoint run_scope (stk : list Z) (trs : list transition) : option (list Z) :=
  match trs with
  | [] => Some stk
  | tr :: rest =>
    match step_scope stk tr with
    | Some stk' => run_scope stk' rest
    | None => None
    end
  end.

Theorem scope_enter_leave_roundtrip : forall stk b,
  run_scope stk [TEnter b; TLeave b] = Some stk.
Proof.
  intros stk b; simpl; rewrite Z.eqb_refl; reflexivity.
Qed.

Theorem run_scope_app : forall trs1 trs2 stk stk1,
  run_scope stk trs1 = Some stk1 ->
  run_scope stk (trs1 ++ trs2) = run_scope stk1 trs2.
Proof.
  induction trs1 as [|tr rest IH]; intros trs2 stk stk1 H; simpl in *.
  - inversion H; subst; reflexivity.
  - destruct (step_scope stk tr) as [stk' |] eqn:Es; [| discriminate].
    eapply IH; exact H.
Qed.
