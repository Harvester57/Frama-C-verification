(** * EvaGapGlueReplacements: Pure, value-delegated Rocq replacements for all 24
    Section 3B audited structural OCaml glue fixes in [eva_ext_patch/TCB_AUDIT.md].

    Covers all 24 issues:
    - BuiltinsMem (2): #49, #55
    - Partitioning (4): #68, #69, #70, #71
    - Traces (7): #72, #73, #74, #75, #77, #78, #79
    - LogicEval (5): #83, #87, #88, #90, #94
    - Mthread (5): #95, #96, #100, #101, #103
    - LogicEvalExt (1): #124

    Every issue provides a pure, value-delegated Rocq decision/transfer function
    [glue_fix_<N>] and API entry point [api_glue_fix_<N>] with concrete behavioral
    soundness theorems, zero [unit -> bool] probes, and zero custom axioms
    (Closed under the global context). *)

From Stdlib Require Import ZArith Bool List Lia PeanoNat.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Shared pure list / pair helpers                                           *)
(** ========================================================================= *)

Definition zpair_eqb (a b : Z * Z) : bool :=
  Z.eqb (fst a) (fst b) && Z.eqb (snd a) (snd b).

Lemma zpair_eqb_spec : forall a b,
  zpair_eqb a b = true <-> a = b.
Proof.
  intros [a1 a2] [b1 b2]. unfold zpair_eqb; simpl.
  rewrite andb_true_iff, !Z.eqb_eq.
  split; [intros [-> ->]; reflexivity | intro H; inversion H; auto].
Qed.

Fixpoint zpair_mem (x : Z * Z) (l : list (Z * Z)) : bool :=
  match l with
  | [] => false
  | y :: tl => if zpair_eqb x y then true else zpair_mem x tl
  end.

Lemma zpair_mem_iff : forall x l,
  zpair_mem x l = true <-> In x l.
Proof.
  intros x l. induction l as [| y tl IH]; simpl.
  - split; [discriminate | intros []].
  - destruct (zpair_eqb x y) eqn:Heq.
    + apply zpair_eqb_spec in Heq; subst.
      split; [intros _; left; reflexivity | intros _; reflexivity].
    + rewrite IH. split; [intros Hin; right; exact Hin |].
      intros [-> | Hin]; [| exact Hin].
      pose proof (proj2 (zpair_eqb_spec x x) eq_refl) as Hr. congruence.
Qed.

Fixpoint z_assoc_lookup (k : Z) (m : list (Z * Z)) : option Z :=
  match m with
  | [] => None
  | (k', v) :: tl => if Z.eqb k k' then Some v else z_assoc_lookup k tl
  end.

Fixpoint z_max_list (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: tl => Z.max x (z_max_list tl)
  end.

Lemma z_max_list_ge : forall l x,
  In x l -> x <= z_max_list l.
Proof.
  induction l as [| a tl IH]; intros x Hin; simpl in *; [contradiction |].
  destruct Hin as [<- | Htl]; [lia | specialize (IH x Htl); lia].
Qed.

(** ========================================================================= *)
(** BuiltinsMem Structural Fixes: #49, #55                                    *)
(** ========================================================================= *)

(** Issue #49 (builtins_memory.ml, frama_c_memset_imprecise):
    Guard post-write tail return with reachability of the in-bounds state
    instead of discarding reachable state when out-of-bounds sub-ranges collapse
    to bottom. *)
Definition glue_fix_49 (in_bounds_state oob_tail_state : option Z) : option Z :=
  match in_bounds_state, oob_tail_state with
  | None, _ => None
  | Some s, None => Some s
  | Some s, Some t => Some (Z.lor s t)
  end.

Definition api_glue_fix_49 := glue_fix_49.

Theorem glue_fix_49_preserves_reachable : forall s oob,
  exists res, glue_fix_49 (Some s) oob = Some res.
Proof.
  intros s [t |]; simpl; eexists; reflexivity.
Qed.

Theorem glue_fix_49_bottom_stays_bottom : forall oob,
  glue_fix_49 None oob = None.
Proof.
  intro oob; reflexivity.
Qed.

(** Issue #55 (builtins_malloc.ml, realloc_imprecise_weakest):
    Copy existing source bases into the fresh imprecise allocation whenever
    [src_bases] is non-empty instead of leaving the fresh base uninitialized. *)
Definition glue_fix_55 (src_bases fresh_init : list Z) : list Z :=
  match src_bases with
  | [] => fresh_init
  | _ :: _ => src_bases ++ fresh_init
  end.

Definition api_glue_fix_55 := glue_fix_55.

Theorem glue_fix_55_preserves_src_bases : forall src fresh b,
  In b src -> In b (glue_fix_55 src fresh).
Proof.
  intros [| s tl] fresh b Hin; simpl in *; [contradiction |].
  destruct Hin as [<- | Htl]; [left; reflexivity | right; apply in_or_app; left; exact Htl].
Qed.

Theorem glue_fix_55_preserves_fresh : forall src fresh b,
  In b fresh -> In b (glue_fix_55 src fresh).
Proof.
  intros [| s tl] fresh b Hin; simpl in *; [exact Hin |].
  right. apply in_or_app. right; exact Hin.
Qed.

(** ========================================================================= *)
(** Partitioning Structural Fixes: #68, #69, #70, #71                         *)
(** ========================================================================= *)

(** Issue #68 (trace_partitioning.ml reset_store, iterator.ml iterate_element):
    Clear [store_index] in lockstep with [store_partition] on hierarchical reset,
    and skip resetting a sub-component when [has_incoming = false]. *)
Definition glue_fix_68 (has_incoming : bool) (part_size idx_size : Z) : Z * Z :=
  if has_incoming then (0, 0) else (part_size, idx_size).

Definition api_glue_fix_68 := glue_fix_68.

Theorem glue_fix_68_reset_clears_index : forall p i,
  glue_fix_68 true p i = (0, 0).
Proof.
  intros p i; reflexivity.
Qed.

Theorem glue_fix_68_no_incoming_preserves : forall p i,
  glue_fix_68 false p i = (p, i).
Proof.
  intros p i; reflexivity.
Qed.

Theorem glue_fix_68_preserves_index_bound : forall has_in p i,
  0 <= i <= p ->
  let res := glue_fix_68 has_in p i in
  0 <= snd res <= fst res.
Proof.
  intros [] p i H; simpl; lia.
Qed.

(** Issue #69 (partitioning_parameters.ml, flow_actions_v):
    Preserve rationing on Skip annotations placed at WTO loop heads so loop
    widening cannot be bypassed. *)
Definition glue_fix_69 (is_skip_annot has_loop_annot is_wto_head : bool) : bool :=
  if is_skip_annot then has_loop_annot || is_wto_head
  else has_loop_annot || is_wto_head.

Definition api_glue_fix_69 := glue_fix_69.

Theorem glue_fix_69_wto_head_always_rationed : forall is_skip has_annot,
  glue_fix_69 is_skip has_annot true = true.
Proof.
  intros [] []; reflexivity.
Qed.

Theorem glue_fix_69_loop_annot_always_rationed : forall is_skip is_head,
  glue_fix_69 is_skip true is_head = true.
Proof.
  intros [] []; reflexivity.
Qed.

Inductive vertex_rationing_mode : Type :=
| VRMReturnSplit
| VRMStmtRation
| VRMNoRation.

Definition glue_fix_69_v2
  (is_return_point has_stmt is_skip_annot is_wto_head : bool)
  : bool * vertex_rationing_mode :=
  if has_stmt then
    if glue_fix_69 is_skip_annot (negb is_skip_annot) is_wto_head
    then (true, VRMStmtRation)
    else (false, VRMNoRation)
  else if is_return_point then (true, VRMReturnSplit)
  else (false, VRMNoRation).

Definition api_glue_fix_69_v2 := glue_fix_69_v2.

Theorem glue_fix_69_v2_return_split : forall is_skip is_head,
  glue_fix_69_v2 true false is_skip is_head = (true, VRMReturnSplit).
Proof.
  intros [] []; reflexivity.
Qed.

Theorem glue_fix_69_v2_wto_head_stmt_ration : forall is_ret is_skip,
  glue_fix_69_v2 is_ret true is_skip true = (true, VRMStmtRation).
Proof.
  intros [] []; reflexivity.
Qed.

Theorem glue_fix_69_v2_non_skip_stmt_ration : forall is_ret is_head,
  glue_fix_69_v2 is_ret true false is_head = (true, VRMStmtRation).
Proof.
  intros [] []; reflexivity.
Qed.

Theorem glue_fix_69_v2_skip_non_head_no_ration : forall is_ret,
  glue_fix_69_v2 is_ret true true false = (false, VRMNoRation).
Proof.
  intros []; reflexivity.
Qed.

(** Issue #70 (partitioning_parameters.ml, find_next_branches):
    Track visited [(stmt_sid, label_id)] keys during CFG traversal so cyclic
    goto loops terminate without diverging. *)
Definition glue_fix_70 (visited : list (Z * Z)) (key : Z * Z)
  : bool * list (Z * Z) :=
  if zpair_mem key visited then (false, visited)
  else (true, key :: visited).

Definition api_glue_fix_70 := glue_fix_70.

Theorem glue_fix_70_stops_cycle : forall visited key,
  In key visited ->
  glue_fix_70 visited key = (false, visited).
Proof.
  intros visited key Hin. unfold glue_fix_70.
  rewrite (proj2 (zpair_mem_iff key visited) Hin). reflexivity.
Qed.

Theorem glue_fix_70_records_fresh : forall visited key,
  ~ In key visited ->
  glue_fix_70 visited key = (true, key :: visited) /\
  NoDup visited -> NoDup (snd (glue_fix_70 visited key)).
Proof.
  intros visited key Hnin [_ Hnd]. unfold glue_fix_70.
  destruct (zpair_mem key visited) eqn:Hm.
  - apply zpair_mem_iff in Hm; contradiction.
  - simpl. constructor; assumption.
Qed.

Theorem glue_fix_70_fresh_returns_true : forall visited key,
  ~ In key visited ->
  glue_fix_70 visited key = (true, key :: visited).
Proof.
  intros visited key Hnin. unfold glue_fix_70.
  destruct (zpair_mem key visited) eqn:Hm; [| reflexivity].
  apply zpair_mem_iff in Hm; contradiction.
Qed.

(** Issue #71 (widen_hints_ext.ml, widen_hint_terms_of_terms):
    Drop non-C ACSL widen hints ([None]) cleanly instead of raising uncaught
    [Logic_to_c.No_conversion]. *)
Fixpoint glue_fix_71 (hints : list (option Z)) : list Z :=
  match hints with
  | [] => []
  | None :: tl => glue_fix_71 tl
  | Some h :: tl => h :: glue_fix_71 tl
  end.

Definition api_glue_fix_71 := glue_fix_71.

Theorem glue_fix_71_iff : forall hints h,
  In h (glue_fix_71 hints) <-> In (Some h) hints.
Proof.
  intros hints h. induction hints as [| [x |] tl IH]; simpl.
  - split; [intros [] | intros []].
  - rewrite IH. split; intros [Heq | Hin].
    + left; congruence.
    + right; exact Hin.
    + left; congruence.
    + right; exact Hin.
  - rewrite IH. split; [intros Hin; right; exact Hin | intros [Habs | Hin]; [discriminate | exact Hin]].
Qed.

(** ========================================================================= *)
(** Traces Structural Fixes: #72, #73, #74, #75, #77, #78, #79                *)
(** ========================================================================= *)

(** Issue #72 (traces_domain.ml, Loops.is_included):
    Check inclusion across ALL outgoing edges rather than returning early on the
    first matching branch. *)
Definition glue_fix_72 (out_l out_r : list (Z * Z)) : bool :=
  forallb (fun e => zpair_mem e out_r) out_l.

Definition api_glue_fix_72 := glue_fix_72.

Theorem glue_fix_72_sound : forall out_l out_r,
  glue_fix_72 out_l out_r = true <-> (forall e, In e out_l -> In e out_r).
Proof.
  intros out_l out_r. unfold glue_fix_72. rewrite forallb_forall.
  split; intros H e He; apply zpair_mem_iff; apply H; exact He.
Qed.

(** Issue #73 (traces_domain.ml, Traces.is_included):
    Explicitly handle [Top] on RHS ([_, Top -> true]) and LHS ([Top, non-Top -> false]). *)
Definition glue_fix_73 (l_is_top r_is_top body_incl : bool) : bool :=
  if r_is_top then true
  else if l_is_top then false
  else body_incl.

Definition api_glue_fix_73 := glue_fix_73.

Theorem glue_fix_73_top_rhs : forall l_top body_incl,
  glue_fix_73 l_top true body_incl = true.
Proof.
  intros [] []; reflexivity.
Qed.

Theorem glue_fix_73_top_lhs_non_top_rhs : forall body_incl,
  glue_fix_73 true false body_incl = false.
Proof.
  intro body_incl; reflexivity.
Qed.

(** Issue #74 (traces_domain.ml, Loops.is_included & join_loops):
    Require epsilon path for [UnrollLoop <= OpenLoop], and preserve the unrolled
    loop entry bridge when joining [OpenLoop] and [UnrollLoop]. *)
Definition glue_fix_74_incl (has_eps_path body_incl : bool) : bool :=
  has_eps_path && body_incl.

Definition glue_fix_74_join (open_edges unroll_edges entry_bridge : list (Z * Z))
  : list (Z * Z) :=
  entry_bridge ++ open_edges ++ unroll_edges.

Definition glue_fix_74 := glue_fix_74_incl.
Definition api_glue_fix_74 := glue_fix_74_incl.
Definition api_glue_fix_74_join := glue_fix_74_join.

Theorem glue_fix_74_incl_requires_eps : forall body_incl,
  glue_fix_74_incl false body_incl = false.
Proof.
  intro b; reflexivity.
Qed.

Theorem glue_fix_74_join_preserves_all : forall open_e unroll_e bridge e,
  (In e open_e \/ In e unroll_e \/ In e bridge) ->
  In e (glue_fix_74_join open_e unroll_e bridge).
Proof.
  intros open_e unroll_e bridge e [H | [H | H]]; unfold glue_fix_74_join;
    rewrite !in_app_iff; auto.
Qed.

(** Issue #75 (traces_domain.ml, Traces.join):
    Merge distinct trace origins [(orig1, orig2)] by introducing a fresh common
    root node connected to both origins instead of raising [Self.fatal]. *)
Definition glue_fix_75 (orig1 orig2 next_id : Z) : Z * list (Z * Z) :=
  if Z.eqb orig1 orig2 then (orig1, [])
  else
    let fresh := Z.max next_id (Z.max orig1 orig2 + 1) in
    (fresh, [(fresh, orig1); (fresh, orig2)]).

Definition api_glue_fix_75 := glue_fix_75.

Theorem glue_fix_75_distinct_origins_fresh : forall o1 o2 nxt,
  o1 <> o2 ->
  let res := glue_fix_75 o1 o2 nxt in
  let r := fst res in
  r <> o1 /\ r <> o2 /\ nxt <= r /\
  In (r, o1) (snd res) /\ In (r, o2) (snd res).
Proof.
  intros o1 o2 nxt Hneq. unfold glue_fix_75.
  destruct (Z.eqb_spec o1 o2); [contradiction |].
  simpl. repeat split; try lia; [left; reflexivity | right; left; reflexivity].
Qed.

Theorem glue_fix_75_same_origin_noop : forall o nxt,
  glue_fix_75 o o nxt = (o, []).
Proof.
  intros o nxt. unfold glue_fix_75. rewrite Z.eqb_refl. reflexivity.
Qed.

(** Issue #77 (traces_domain.ml, D.start_call):
    Allocate fresh per-formal temporary IDs for recursive calls so caller
    formal bindings are never shadowed. *)
Fixpoint alloc_temps_from (base : Z) (formals : list Z) : list (Z * Z) :=
  match formals with
  | [] => []
  | f :: tl => (f, base) :: alloc_temps_from (base + 1) tl
  end.

Definition glue_fix_77 (caller_formals : list Z) (fresh_base : Z) : list (Z * Z) :=
  let start := Z.max fresh_base (z_max_list caller_formals + 1) in
  alloc_temps_from start caller_formals.

Definition api_glue_fix_77 := glue_fix_77.

Lemma alloc_temps_from_ge : forall base formals f t,
  In (f, t) (alloc_temps_from base formals) -> base <= t.
Proof.
  intros base formals. revert base.
  induction formals as [| x tl IH]; intros base f t Hin; simpl in *; [contradiction |].
  destruct Hin as [Heq | Htl].
  - inversion Heq; lia.
  - specialize (IH (base + 1) f t Htl). lia.
Qed.

Lemma alloc_temps_from_nodup_temps : forall base formals,
  NoDup (map snd (alloc_temps_from base formals)).
Proof.
  intros base formals. revert base.
  induction formals as [| x tl IH]; intros base; simpl.
  - constructor.
  - constructor.
    + intro Hin. apply in_map_iff in Hin.
      destruct Hin as [[f t] [Heq Hmem]]. simpl in Heq; subst t.
      pose proof (alloc_temps_from_ge (base + 1) tl f base Hmem). lia.
    + apply IH.
Qed.

Theorem glue_fix_77_temps_disjoint_from_formals : forall formals fresh_base f t f0,
  In (f, t) (glue_fix_77 formals fresh_base) ->
  In f0 formals ->
  t <> f0.
Proof.
  intros formals fresh_base f t f0 Hin Hf0. unfold glue_fix_77 in Hin.
  pose proof (alloc_temps_from_ge _ _ _ _ Hin) as Hge.
  pose proof (z_max_list_ge formals f0 Hf0) as Hmax.
  lia.
Qed.

Theorem glue_fix_77_temps_pairwise_distinct : forall formals fresh_base,
  NoDup (map snd (glue_fix_77 formals fresh_base)).
Proof.
  intros formals fresh_base. unfold glue_fix_77.
  apply alloc_temps_from_nodup_temps.
Qed.

(** Issue #78 (traces_domain.ml, Traces.copy_edges):
    Seed the copied-node map with [(start_node, copied_start)] before edge
    traversal so empty-exit loops never raise [Not_found]. *)
Definition glue_fix_78 (start_node copied_start : Z) (existing_map : list (Z * Z))
  : list (Z * Z) :=
  (start_node, copied_start) :: existing_map.

Definition api_glue_fix_78 := glue_fix_78.

Theorem glue_fix_78_start_always_bound : forall s cs m,
  z_assoc_lookup s (glue_fix_78 s cs m) = Some cs.
Proof.
  intros s cs m. unfold glue_fix_78; simpl. rewrite Z.eqb_refl. reflexivity.
Qed.

(** Issue #79 (traces_domain.ml, widen/enter_loop/incr_loop_counter/leave_loop):
    Preserve [Top] soundly across all loop-state transfer operations and
    escalate stack underflow to [Top] instead of aborting.
    [op_kind]: 0 = widen, 1 = enter_loop, 2 = incr_loop_counter, 3 = leave_loop. *)
Definition glue_fix_79 (is_top : bool) (op_kind depth : Z) : bool * Z :=
  if is_top then (true, depth)
  else if Z.eqb op_kind 1 then (false, depth + 1)
  else if Z.eqb op_kind 3 then
    if 0 <? depth then (false, depth - 1) else (true, 0)
  else (false, depth).

Definition api_glue_fix_79 := glue_fix_79.

Theorem glue_fix_79_top_preserved : forall op depth,
  fst (glue_fix_79 true op depth) = true.
Proof.
  intros op depth; reflexivity.
Qed.

Theorem glue_fix_79_leave_underflow_sound_top : forall depth,
  depth <= 0 ->
  glue_fix_79 false 3 depth = (true, 0).
Proof.
  intros depth Hle. unfold glue_fix_79. simpl.
  assert (H : (0 <? depth) = false) by (apply Z.ltb_ge; exact Hle).
  rewrite H. reflexivity.
Qed.

(** ========================================================================= *)
(** LogicEval Structural Fixes: #83, #87, #88, #90, #94                       *)
(** ========================================================================= *)

(** Issue #83 (eval_terms.ml, reduce_by_predicate on [false, Pexists]):
    Do not reduce [false, Pexists] by inverting inner polarity into an unsound
    positive reduction. *)
Definition glue_fix_83 (positive is_exists : bool) : bool :=
  negb (negb positive && is_exists).

Definition api_glue_fix_83 := glue_fix_83.

Theorem glue_fix_83_nexists_no_reduce :
  glue_fix_83 false true = false.
Proof.
  reflexivity.
Qed.

Theorem glue_fix_83_positive_exists_allowed :
  glue_fix_83 true true = true.
Proof.
  reflexivity.
Qed.

(** Issue #87 (eval_terms.ml, is_noop_cast & pass_logic_cast):
    Exclude [_Bool] target types from [is_noop_cast] and normalize nonzero
    integers to [{0, 1}]. *)
Definition glue_fix_87 (target_is_bool same_signed same_width : bool) : bool :=
  negb target_is_bool && same_signed && same_width.

Definition glue_fix_87_norm_bool (v : Z) : Z :=
  if Z.eqb v 0 then 0 else 1.

Definition api_glue_fix_87 := glue_fix_87.
Definition api_glue_fix_87_norm_bool := glue_fix_87_norm_bool.

Theorem glue_fix_87_bool_never_noop : forall same_s same_w,
  glue_fix_87 true same_s same_w = false.
Proof.
  intros [] []; reflexivity.
Qed.

Theorem glue_fix_87_norm_bool_range : forall v,
  glue_fix_87_norm_bool v = 0 \/ glue_fix_87_norm_bool v = 1.
Proof.
  intro v. unfold glue_fix_87_norm_bool.
  destruct (Z.eqb v 0); [left | right]; reflexivity.
Qed.

Theorem glue_fix_87_norm_bool_nonzero : forall v,
  v <> 0 -> glue_fix_87_norm_bool v = 1.
Proof.
  intros v Hnz. unfold glue_fix_87_norm_bool.
  destruct (Z.eqb_spec v 0); [contradiction | reflexivity].
Qed.

Inductive logic_scalar_kind : Type :=
| LSKInt (bits : Z) (signed is_bool : bool)
| LSKFloat (rank : Z)
| LSKPtr
| LSKLInt
| LSKLReal
| LSKOther.

Definition glue_fix_87_v2 (allow_ptr : bool) (src dst : logic_scalar_kind) : bool :=
  match src, dst with
  | LSKInt b1 s1 is_b1, LSKInt b2 s2 is_b2 =>
      if is_b2 && negb is_b1 then false
      else
        match s1, s2 with
        | true, true | false, false => b1 <=? b2
        | true, false => false
        | false, true => b1 <? b2
        end
  | LSKInt _ _ _, LSKLInt => true
  | LSKLInt, LSKLInt => true
  | LSKFloat r1, LSKFloat r2 => r1 <=? r2
  | LSKFloat _, LSKLReal => true
  | LSKLReal, LSKLReal => true
  | LSKPtr, LSKPtr => allow_ptr
  | _, _ => false
  end.

Definition api_glue_fix_87_v2 := glue_fix_87_v2.

Theorem bool_never_noop : forall allow_ptr b1 s1 b2 s2,
  glue_fix_87_v2 allow_ptr (LSKInt b1 s1 false) (LSKInt b2 s2 true) = false.
Proof.
  intros allow_ptr b1 s1 b2 s2. reflexivity.
Qed.

Theorem int_range_sound : forall allow_ptr b1 s1 ib1 b2 s2,
  glue_fix_87_v2 allow_ptr (LSKInt b1 s1 ib1) (LSKInt b2 s2 false) = true <->
  (match s1, s2 with
   | true, true | false, false => b1 <= b2
   | true, false => False
   | false, true => b1 < b2
   end).
Proof.
  intros allow_ptr b1 [] ib1 b2 []; simpl;
    try rewrite Z.leb_le; try rewrite Z.ltb_lt;
    try (split; [discriminate | intros []]); reflexivity.
Qed.

Theorem float_rank_iff : forall allow_ptr r1 r2,
  glue_fix_87_v2 allow_ptr (LSKFloat r1) (LSKFloat r2) = true <-> r1 <= r2.
Proof.
  intros allow_ptr r1 r2. simpl. apply Z.leb_le.
Qed.

Theorem logic_supertypes : forall allow_ptr b s ib r,
  glue_fix_87_v2 allow_ptr (LSKInt b s ib) LSKLInt = true /\
  glue_fix_87_v2 allow_ptr (LSKFloat r) LSKLReal = true /\
  glue_fix_87_v2 allow_ptr (LSKInt b s ib) LSKLReal = false.
Proof.
  intros allow_ptr b s ib r. repeat split; reflexivity.
Qed.

Theorem ptr_gated : forall allow_ptr,
  glue_fix_87_v2 allow_ptr LSKPtr LSKPtr = allow_ptr.
Proof.
  intro allow_ptr; reflexivity.
Qed.

Inductive bool_cast_input : Type :=
| BCISet (zs : list Z)
| BCIAbstract (has_zero has_nonzero : bool).

Definition glue_fix_87_norm_bool_v2 (inp : bool_cast_input) : list Z :=
  match inp with
  | BCISet zs => map glue_fix_87_norm_bool zs
  | BCIAbstract has_zero has_nonzero =>
      (if has_zero then [glue_fix_87_norm_bool 0] else []) ++
      (if has_nonzero then [glue_fix_87_norm_bool 1] else [])
  end.

Definition api_glue_fix_87_norm_bool_v2 := glue_fix_87_norm_bool_v2.

Theorem glue_fix_87_norm_bool_v2_range : forall inp b,
  In b (glue_fix_87_norm_bool_v2 inp) -> b = 0 \/ b = 1.
Proof.
  intros [zs | [] []] b Hin; simpl in Hin;
    try (apply in_map_iff in Hin; destruct Hin as [z [<- _]]; apply glue_fix_87_norm_bool_range);
    simpl in Hin; intuition.
Qed.

Theorem glue_fix_87_norm_bool_v2_set_sound : forall zs z,
  In z zs ->
  In (glue_fix_87_norm_bool z) (glue_fix_87_norm_bool_v2 (BCISet zs)).
Proof.
  intros zs z Hin. simpl. apply in_map. exact Hin.
Qed.

Theorem glue_fix_87_norm_bool_v2_abstract_sound : forall hz hnz,
  (hz = true <-> In 0 (glue_fix_87_norm_bool_v2 (BCIAbstract hz hnz))) /\
  (hnz = true <-> In 1 (glue_fix_87_norm_bool_v2 (BCIAbstract hz hnz))).
Proof.
  intros [] []; simpl; split; split; intros; try reflexivity; try discriminate;
    intuition discriminate.
Qed.

(** Issue #88 (eval_terms.ml, Tblock_length):
    Use unbounded mathematical [Linteger] ([is_ctype = false]) rather than
    [Ctype] for [\block_length]. *)
Definition glue_fix_88 (is_block_length fallback_is_ctype : bool) : bool :=
  if is_block_length then false else fallback_is_ctype.

Definition api_glue_fix_88 := glue_fix_88.

Theorem glue_fix_88_block_length_is_linteger : forall fallback,
  glue_fix_88 true fallback = false.
Proof.
  intro f; reflexivity.
Qed.

(** Issue #90 (eval_terms.ml, eval_term_as_exact_locs on TCast to Lreal):
    Forbid narrowing integer logic variables directly through [Lreal] casts. *)
Definition glue_fix_90 (src_is_int dst_is_real : bool) : bool :=
  negb (src_is_int && dst_is_real).

Definition api_glue_fix_90 := glue_fix_90.

Theorem glue_fix_90_blocks_int_to_real_narrow :
  glue_fix_90 true true = false.
Proof.
  reflexivity.
Qed.

(** Issue #94 (eval_terms.ml, Tcomprehension):
    Return [(eunder_is_bottom = true, may_be_empty = true)] for comprehension
    sets whose predicate may filter out all elements. *)
Definition glue_fix_94 (has_filter_pred base_under_nonempty : bool) : bool * bool :=
  if has_filter_pred then (true, true)
  else (negb base_under_nonempty, negb base_under_nonempty).

Definition api_glue_fix_94 := glue_fix_94.

Theorem glue_fix_94_comprehension_sound : forall base_nonempty,
  glue_fix_94 true base_nonempty = (true, true).
Proof.
  intro b; reflexivity.
Qed.

(** ========================================================================= *)
(** Mthread Structural Fixes: #95, #96, #100, #101, #103                      *)
(** ========================================================================= *)

(** Issue #95 (mt_register.ml, Make.update):
    Perform weak join ([Z.lor]) with the existing abstract register bitset when
    updating weak or multi-target bases instead of strong overwrite. *)
Definition glue_fix_95 (is_weak : bool) (target_count old_bits new_bits : Z) : Z :=
  if is_weak || (1 <? target_count) then Z.lor old_bits new_bits
  else new_bits.

Definition api_glue_fix_95 := glue_fix_95.

Theorem glue_fix_95_weak_preserves_old_bits : forall is_weak cnt old_b new_b k,
  (is_weak = true \/ 1 < cnt) ->
  Z.testbit old_b k = true ->
  Z.testbit (glue_fix_95 is_weak cnt old_b new_b) k = true.
Proof.
  intros is_weak cnt old_b new_b k Hcond Hbit. unfold glue_fix_95.
  assert (Htr : (is_weak || (1 <? cnt)) = true).
  { destruct Hcond as [-> | Hgt]; [reflexivity |].
    rewrite orb_true_iff. right. apply Z.ltb_lt. exact Hgt. }
  rewrite Htr, Z.lor_spec, Hbit. reflexivity.
Qed.

Theorem glue_fix_95_preserves_new_bits : forall is_weak cnt old_b new_b k,
  Z.testbit new_b k = true ->
  Z.testbit (glue_fix_95 is_weak cnt old_b new_b) k = true.
Proof.
  intros is_weak cnt old_b new_b k Hbit. unfold glue_fix_95.
  destruct (is_weak || (1 <? cnt)); [rewrite Z.lor_spec, Hbit, orb_true_r; reflexivity | exact Hbit].
Qed.

(** Issue #96 (mt_domain.ml finalize_call, mt_analysis_hooks.ml aux_mutex):
    Weaken mutex state to [MaybeLocked = 3] (bit 0 = Locked, bit 1 = Unlocked)
    upon unlock error or imprecise mutex target instead of keeping strongly
    locked ([1]). *)
Definition glue_fix_96 (unlock_error imprecise_target : bool) (cur_state : Z) : Z :=
  if unlock_error || imprecise_target then 3
  else 2.

Definition api_glue_fix_96 := glue_fix_96.

Theorem glue_fix_96_error_or_imprecise_is_top : forall err imp cur,
  (err = true \/ imp = true) ->
  glue_fix_96 err imp cur = 3 /\
  Z.testbit (glue_fix_96 err imp cur) 0 = true /\
  Z.testbit (glue_fix_96 err imp cur) 1 = true.
Proof.
  intros err imp cur [-> | ->]; unfold glue_fix_96;
    [simpl | destruct err; simpl]; repeat split; reflexivity.
Qed.

(** Issue #100 (eva_ext_mthread.ml keep_shared_base, interferences.ml, mt_shared_vars):
    Keep address-taken local stack bases in shared-memory interference tracking
    whenever the base is neither null, nor a function, nor read-only. *)
Definition glue_fix_100 (is_null is_function is_read_only is_local_stack : bool) : bool :=
  negb (is_null || is_function || is_read_only).

Definition api_glue_fix_100 := glue_fix_100.

Theorem glue_fix_100_keeps_writable_local_stack :
  glue_fix_100 false false false true = true.
Proof.
  reflexivity.
Qed.

Theorem glue_fix_100_excludes_null_fn_ro : forall is_loc,
  glue_fix_100 true false false is_loc = false /\
  glue_fix_100 false true false is_loc = false /\
  glue_fix_100 false false true is_loc = false.
Proof.
  intro is_loc; repeat split; reflexivity.
Qed.

(** Issue #101 (engine_sig.ml, interferences.ml, transfer_stmt.ml):
    Inject concurrent interferences across ALL active Eva domains (not only
    Cvalue) at mutex unlock and synchronization points. *)
Definition glue_fix_101 (active_domains : list Z) (is_sync_point : bool) : list Z :=
  if is_sync_point then active_domains else [].

Definition api_glue_fix_101 := glue_fix_101.

Theorem glue_fix_101_sync_injects_every_domain : forall doms d,
  In d doms -> In d (glue_fix_101 doms true).
Proof.
  intros doms d Hin; exact Hin.
Qed.

(** Issue #103 (mt_analysis_hooks.ml, hook_thread_creation/start_suspend):
    Propagate thread creation/start/suspend effects across EVERY possible target
    thread when the thread-ID expression evaluates to an imprecise set. *)
Definition glue_fix_103 (candidate_tids existing_affected : list Z) : list Z :=
  candidate_tids ++ existing_affected.

Definition api_glue_fix_103 := glue_fix_103.

Theorem glue_fix_103_all_candidates_affected : forall cands prev tid,
  In tid cands -> In tid (glue_fix_103 cands prev).
Proof.
  intros cands prev tid Hin. unfold glue_fix_103. apply in_or_app. left; exact Hin.
Qed.

Theorem glue_fix_103_preserves_existing : forall cands prev tid,
  In tid prev -> In tid (glue_fix_103 cands prev).
Proof.
  intros cands prev tid Hin. unfold glue_fix_103. apply in_or_app. right; exact Hin.
Qed.

(** ========================================================================= *)
(** LogicEvalExt Structural Fix: #124                                         *)
(** ========================================================================= *)

(** Issue #124 (transfer_logic.ml, emit_postcond_status):
    Do not emit unconditional Valid ([2]) for [use-spec] postconditions when
    callee behavior assumptions are unverified ([assumes_verified = false]);
    emit ValidUnderHyps ([1]) instead (or Unknown [0] if clause does not hold). *)
Definition glue_fix_124 (is_use_spec assumes_verified clause_holds : bool) : Z :=
  if negb clause_holds then 0
  else if is_use_spec && negb assumes_verified then 1
  else 2.

Definition api_glue_fix_124 := glue_fix_124.

Theorem glue_fix_124_unverified_use_spec_not_unconditional : forall holds,
  glue_fix_124 true false holds <> 2.
Proof.
  intros []; simpl; discriminate.
Qed.

Theorem glue_fix_124_unverified_use_spec_has_hyps :
  glue_fix_124 true false true = 1.
Proof.
  reflexivity.
Qed.

Theorem glue_fix_124_verified_use_spec_valid :
  glue_fix_124 true true true = 2.
Proof.
  reflexivity.
Qed.

Inductive postcond_kf_kind : Type :=
| PKLeaf
| PKBody
| PKBuiltin
| PKUseSpec.

Definition glue_fix_124_v2 (k : postcond_kf_kind) (assumes_verified clause_holds : bool) : Z :=
  match k with
  | PKLeaf | PKBuiltin => 0
  | PKBody => if clause_holds then 2 else 0
  | PKUseSpec => glue_fix_124 true assumes_verified clause_holds
  end.

Definition api_glue_fix_124_v2 := glue_fix_124_v2.

Theorem leaf_builtin_never_valid : forall av ch,
  glue_fix_124_v2 PKLeaf av ch <> 2 /\
  glue_fix_124_v2 PKBuiltin av ch <> 2.
Proof.
  intros av ch. simpl. split; discriminate.
Qed.

Theorem unverified_use_spec_not_unconditional : forall ch,
  glue_fix_124_v2 PKUseSpec false ch <> 2.
Proof.
  intros []; simpl; discriminate.
Qed.

Theorem verified_use_spec_valid :
  glue_fix_124_v2 PKUseSpec true true = 2.
Proof.
  reflexivity.
Qed.

Theorem body_valid_iff : forall av ch,
  glue_fix_124_v2 PKBody av ch = 2 <-> ch = true.
Proof.
  intros av []; simpl; split; intro H; try reflexivity; discriminate.
Qed.
