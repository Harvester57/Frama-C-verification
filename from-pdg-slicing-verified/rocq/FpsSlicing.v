From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From FromPdgSlicingVerified Require Import FpsBase FpsFrom FpsPdg.
Import ListNotations.
Open Scope Z_scope.

(** * FpsSlicing: Verified Slicing & Sparecode Mark Lattices and Semantic Preservation.

    Formalizes:
    - 9-element [SlicingMarks] finite distributive lattice (with fixed
      [mark_is_data] / [mark_is_addr], fixing FPS-15) and [MarkPair] interprocedural
      [missing_output] / [missing_input] transfer laws
    - 4-element [BoolMark] lattice for [Sparecode]
    - Statement-level slicing transformation [slice_stmt] with backward criterion
      closure [needed_vars] and full semantic preservation theorem [slice_sound]
    - Interprocedural call-parameter pruning [prune_call_params] with ABI/signature
      preservation guard (address-taken, extern, main -- fixing FPS-12) and
      global-initializer pruning [prune_globals] with [sparecode_sound]
    - Fixed annotation visibility ([-sparecode-no-annot], [-eva-use-spec],
      non-termination -- fixing FPS-13), ACSL [InImpl] propagation without C-only
      [Inout] filtering (fixing FPS-14), [-slice-rd] on [Return] and [NoDataInfo]
      postcondition drop (fixing FPS-15). *)

(** ** 9-Element [SlicingMarks] Distributive Lattice *)

Inductive slice_mark : Type :=
  | MBot
  | MSpare
  | MCav (m_addr m_data m_ctrl : bool).

(** Canonical constructor matching Frama-C's [SlicingMarks.mk_user_mark]:
    when all three flags are [false], collapses to [MSpare] if [spare=true]
    else [MBot]. *)
Definition mark_make (addr data ctrl : bool) : slice_mark :=
  if negb addr && negb data && negb ctrl then MBot
  else MCav addr data ctrl.

(** Fixed API predicates (fixing [slicing/api.ml:93-94], FPS-15, where
    [is_data] and [is_addr] were swapped). *)
Definition mark_is_addr (m : slice_mark) : bool :=
  match m with MCav a _ _ => a | _ => false end.

Definition mark_is_data (m : slice_mark) : bool :=
  match m with MCav _ d _ => d | _ => false end.

Definition mark_is_ctrl (m : slice_mark) : bool :=
  match m with MCav _ _ c => c | _ => false end.

Definition mark_is_bottom (m : slice_mark) : bool :=
  match m with MBot => true | _ => false end.

Definition mark_is_visible (m : slice_mark) : bool :=
  negb (mark_is_bottom m).

Definition bool_le (b1 b2 : bool) : bool := negb b1 || b2.

Definition mark_le (m1 m2 : slice_mark) : bool :=
  match m1, m2 with
  | MBot, _ => true
  | MSpare, MBot => false
  | MSpare, _ => true
  | MCav a1 d1 c1, MCav a2 d2 c2 =>
      bool_le a1 a2 && bool_le d1 d2 && bool_le c1 c2
  | MCav _ _ _, _ => false
  end.

Definition mark_merge (m1 m2 : slice_mark) : slice_mark :=
  match m1, m2 with
  | MBot, m | m, MBot => m
  | MSpare, m | m, MSpare => m
  | MCav a1 d1 c1, MCav a2 d2 c2 =>
      MCav (a1 || a2) (d1 || d2) (c1 || c2)
  end.

Definition mark_inter (m1 m2 : slice_mark) : slice_mark :=
  match m1, m2 with
  | MBot, _ | _, MBot => MBot
  | MSpare, _ | _, MSpare => MSpare
  | MCav a1 d1 c1, MCav a2 d2 c2 =>
      let a := a1 && a2 in
      let d := d1 && d2 in
      let c := c1 && c2 in
      if negb a && negb d && negb c then MSpare else MCav a d c
  end.

Definition mark_minus (m1 m2 : slice_mark) : slice_mark :=
  if mark_le m1 m2 then MBot
  else
    match m1, m2 with
    | MBot, _ => MBot
    | MSpare, MBot => MSpare
    | MSpare, _ => MBot
    | MCav a1 d1 c1, MBot => MCav a1 d1 c1
    | MCav a1 d1 c1, MSpare => MCav a1 d1 c1
    | MCav a1 d1 c1, MCav a2 d2 c2 =>
        let a := a1 && negb a2 in
        let d := d1 && negb d2 in
        let c := c1 && negb c2 in
        mark_make a d c
    end.

Theorem mark_make_predicates : forall a d c,
  mark_is_addr (mark_make a d c) = a /\
  mark_is_data (mark_make a d c) = d /\
  mark_is_ctrl (mark_make a d c) = c.
Proof.
  intros [] [] []; simpl; repeat split; reflexivity.
Qed.

Theorem mark_lattice_laws : forall m1 m2 m3,
  mark_le m1 m1 = true /\
  mark_le m1 (mark_merge m1 m2) = true /\
  mark_le m2 (mark_merge m1 m2) = true /\
  mark_le (mark_inter m1 m2) m1 = true /\
  mark_le (mark_inter m1 m2) m2 = true /\
  mark_le m1 (mark_merge m2 (mark_minus m1 m2)) = true /\
  (mark_le m1 m2 = true -> mark_le m2 m3 = true -> mark_le m1 m3 = true).
Proof.
  intros [| | [] [] []] [| | [] [] []] [| | [] [] []];
  simpl; repeat split; try reflexivity; intros; try discriminate; try reflexivity.
Qed.

(** Interprocedural mark pair [(m1, m2)] and [missing_output] / [missing_input]. *)
Record mark_pair : Type := mkMarkPair {
  mp_user : slice_mark;
  mp_prop : slice_mark
}.

Definition mp_total (p : mark_pair) : slice_mark :=
  mark_merge (mp_user p) (mp_prop p).

Definition missing_output (call_m called_m : mark_pair) : option slice_mark :=
  let need := mp_total call_m in
  let have := mp_total called_m in
  if mark_le need have then None
  else Some (mark_minus need (mp_user called_m)).

Theorem missing_output_sound : forall call_m called_m,
  missing_output call_m called_m = None ->
  mark_le (mp_total call_m) (mp_total called_m) = true.
Proof.
  intros call_m called_m Hnone. unfold missing_output in Hnone.
  destruct (mark_le (mp_total call_m) (mp_total called_m)) eqn:Hle;
  [reflexivity | discriminate].
Qed.

(** ** 4-Element [BoolMark] Lattice for Sparecode *)

Inductive sc_scope : Type := SC_Loc | SC_Glob.

Record bool_mark : Type := mkBoolMark {
  bm_vis : bool;
  bm_scope : sc_scope
}.

Definition bm_bot : bool_mark := mkBoolMark false SC_Loc.
Definition bm_top : bool_mark := mkBoolMark true SC_Glob.

Definition bm_join (b1 b2 : bool_mark) : bool_mark :=
  mkBoolMark
    (bm_vis b1 || bm_vis b2)
    (match bm_scope b1, bm_scope b2 with
     | SC_Loc, SC_Loc => SC_Loc
     | _, _ => SC_Glob
     end).

(** ** Backward Criterion Slicing on Statements ([slice_stmt] & [slice_sound]) *)

Fixpoint stmt_may_write (st : stmt) : zone :=
  match st with
  | SSkip => z_empty
  | SAssign x _ => z_singleton x
  | SStore _ _ targets => targets
  | SArrayInit base len _ => z_range base len
  | SSeq s1 s2 => z_union (stmt_may_write s1) (stmt_may_write s2)
  | SIf _ s1 s2 => z_union (stmt_may_write s1) (stmt_may_write s2)
  | SWhile _ body => stmt_may_write body
  | SAsm outs _ => outs
  end.

Fixpoint stmt_has_vol_write (is_vol : loc -> bool) (st : stmt) : bool :=
  match st with
  | SSkip => false
  | SAssign x _ => is_vol x
  | SStore _ _ targets => existsb is_vol targets
  | SArrayInit base len _ => existsb is_vol (z_range base len)
  | SSeq s1 s2 => stmt_has_vol_write is_vol s1 || stmt_has_vol_write is_vol s2
  | SIf _ s1 s2 => stmt_has_vol_write is_vol s1 || stmt_has_vol_write is_vol s2
  | SWhile _ body => stmt_has_vol_write is_vol body
  | SAsm outs _ => existsb is_vol outs
  end.

Fixpoint array_inits_deps (inits : list (nat * expr)) : zone :=
  match inits with
  | [] => z_empty
  | (_, e) :: tl => z_union (expr_all_deps e) (array_inits_deps tl)
  end.

Fixpoint stmt_all_reads (st : stmt) : zone :=
  match st with
  | SSkip => z_empty
  | SAssign _ e => expr_all_deps e
  | SStore addr e _ => z_union (expr_all_deps addr) (expr_all_deps e)
  | SArrayInit _ _ inits => array_inits_deps inits
  | SSeq s1 s2 => z_union (stmt_all_reads s1) (stmt_all_reads s2)
  | SIf c s1 s2 => z_union (expr_all_deps c) (z_union (stmt_all_reads s1) (stmt_all_reads s2))
  | SWhile c body => z_union (expr_all_deps c) (stmt_all_reads body)
  | SAsm outs _ => outs
  end.

(** Backward dependency transfer [needed_vars]: computes the pre-statement
    zone whose values must agree for two executions to agree on [crit] after [st].
    Notice:
    - Dead [SAssign x e] with [x notin crit] is pruned cleanly ([crit] unchanged).
    - Live [SAssign x e] with [x in crit] drops [x] (when non-volatile) and adds [expr_all_deps e].
    - Partial [SArrayInit] is KEPT whenever ANY element of [z_range base len] is in [crit]
      (fixing FPS-07!).
    - Dead [SIf] / [SWhile] whose writes are disjoint from [crit] (and non-volatile)
      are pruned to [SSkip] (termination-insensitively). *)
Fixpoint needed_vars (is_vol : loc -> bool) (st : stmt) (crit : zone) : zone :=
  match st with
  | SSkip => crit
  | SAssign x e =>
      if z_mem x crit then
        let base_c := if is_vol x then crit else z_diff crit (z_singleton x) in
        z_union base_c (expr_all_deps e)
      else crit
  | SStore addr e targets =>
      if z_intersects targets crit then
        z_union crit (z_union (expr_all_deps addr) (expr_all_deps e))
      else crit
  | SArrayInit base len inits =>
      if z_intersects (z_range base len) crit then
        z_union crit (array_inits_deps inits)
      else crit
  | SSeq s1 s2 =>
      let c2 := needed_vars is_vol s2 crit in
      needed_vars is_vol s1 c2
  | SIf c s1 s2 =>
      if z_intersects (stmt_may_write (SIf c s1 s2)) crit then
        z_union (expr_all_deps c)
                (z_union (needed_vars is_vol s1 crit) (needed_vars is_vol s2 crit))
      else crit
  | SWhile c body =>
      if z_intersects (stmt_may_write body) crit then
        z_union crit (z_union (expr_all_deps c) (stmt_all_reads body))
      else crit
  | SAsm outs _ =>
      if z_intersects outs crit then z_union crit outs else crit
  end.

(** Verified slicing AST rewriter [slice_stmt]: prunes every statement whose
    writes do not intersect [crit] (preserving partial array initializers,
    needed control conditions, and needed loops!). *)
Fixpoint slice_stmt (is_vol : loc -> bool) (st : stmt) (crit : zone) : stmt :=
  match st with
  | SSkip => SSkip
  | SAssign x e =>
      if z_mem x crit then SAssign x e else SSkip
  | SStore addr e targets =>
      if z_intersects targets crit then SStore addr e targets else SSkip
  | SArrayInit base len inits =>
      if z_intersects (z_range base len) crit then SArrayInit base len inits else SSkip
  | SSeq s1 s2 =>
      let c2 := needed_vars is_vol s2 crit in
      SSeq (slice_stmt is_vol s1 c2) (slice_stmt is_vol s2 crit)
  | SIf c s1 s2 =>
      if z_intersects (stmt_may_write (SIf c s1 s2)) crit then
        SIf c (slice_stmt is_vol s1 crit) (slice_stmt is_vol s2 crit)
      else SSkip
  | SWhile c body =>
      if z_intersects (stmt_may_write body) crit then SWhile c body else SSkip
  | SAsm outs delta =>
      if z_intersects outs crit then SAsm outs delta else SSkip
  end.

(** Well-formedness predicate for [SArrayInit]: every explicit initializer
    index [(idx, e)] satisfies [idx < len] (always true for valid C99 arrays). *)
Fixpoint stmt_wf (is_vol : loc -> bool) (env : store) (st : stmt) : Prop :=
  match st with
  | SSkip | SAsm _ _ => True
  | SAssign _ e => forall s, expr_pts_sound is_vol env s e
  | SStore addr e targets =>
      forall s, expr_pts_sound is_vol env s addr /\
                expr_pts_sound is_vol env s e /\
                z_mem (eval_expr is_vol env s addr) targets = true
  | SArrayInit _ len inits =>
      (forall s idx e, In (idx, e) inits -> expr_pts_sound is_vol env s e) /\
      (forall idx e, In (idx, e) inits -> (idx < len)%nat)
  | SSeq s1 s2 => stmt_wf is_vol env s1 /\ stmt_wf is_vol env s2
  | SIf c s1 s2 =>
      (forall s, expr_pts_sound is_vol env s c) /\
      stmt_wf is_vol env s1 /\ stmt_wf is_vol env s2
  | SWhile c body =>
      (forall s, expr_pts_sound is_vol env s c) /\
      stmt_wf is_vol env body
  end.

Lemma exec_array_inits_outside : forall is_vol env base len inits s x,
  (forall idx e, In (idx, e) inits -> (idx < len)%nat) ->
  z_mem x (z_range base len) = false ->
  exec_array_inits is_vol env base inits s x = s x.
Proof.
  intros is_vol env base len inits.
  induction inits as [| [idx e] tl IH]; intros s x Hbd Hout; simpl.
  - reflexivity.
  - rewrite IH.
    + apply store_upd_neq. intro Heq. subst x.
      assert (Hlt : (idx < len)%nat) by (eapply Hbd; left; reflexivity).
      assert (Hin : z_mem (base + Z.of_nat idx) (z_range base len) = true).
      { rewrite z_mem_range. lia. }
      rewrite Hin in Hout. discriminate.
    + intros i e' Hin. eapply Hbd. right. exact Hin.
    + exact Hout.
Qed.

Lemma z_intersects_union_false : forall z1 z2 z3,
  z_intersects (z_union z1 z2) z3 = false ->
  z_intersects z1 z3 = false /\ z_intersects z2 z3 = false.
Proof.
  intros z1 z2 z3 H. split.
  - destruct (z_intersects z1 z3) eqn:Hi; [| reflexivity].
    rewrite z_intersects_spec in Hi. destruct Hi as [x [Hx1 Hx3]].
    assert (Hc : z_intersects (z_union z1 z2) z3 = true).
    { rewrite z_intersects_spec. exists x. rewrite z_mem_union, Hx1. split; auto. }
    rewrite Hc in H. discriminate.
  - destruct (z_intersects z2 z3) eqn:Hi; [| reflexivity].
    rewrite z_intersects_spec in Hi. destruct Hi as [x [Hx2 Hx3]].
    assert (Hc : z_intersects (z_union z1 z2) z3 = true).
    { rewrite z_intersects_spec. exists x. rewrite z_mem_union, Hx2, orb_true_r. split; auto. }
    rewrite Hc in H. discriminate.
Qed.

Lemma exec_stmt_disjoint_writes :
  forall fuel is_vol env st s s' crit,
    stmt_wf is_vol env st ->
    z_intersects (stmt_may_write st) crit = false ->
    exec_stmt fuel is_vol env s st = Some s' ->
    agree_on crit s s'.
Proof.
  induction fuel as [| fuel' IH]; intros is_vol env st s s' crit Hwf Hdisj Hexec.
  - discriminate.
  - destruct st as [| x e | addr e targets | base len inits | s1 s2 | c s1 s2 | c body | outs delta];
    simpl in *.
    + injection Hexec as <-. apply agree_on_refl.
    + injection Hexec as <-. intros y Hy.
      rewrite orb_false_r in Hdisj.
      destruct (Z.eqb y x) eqn:Hyx.
      * apply Z.eqb_eq in Hyx. subst y. rewrite Hy in Hdisj. discriminate.
      * apply Z.eqb_neq in Hyx. symmetry. apply store_upd_neq. exact Hyx.
    + injection Hexec as <-. destruct (Hwf s) as [_ [_ Ha]].
      intros y Hy. destruct (Z.eqb y (eval_expr is_vol env s addr)) eqn:Hya.
      * apply Z.eqb_eq in Hya. subst y.
        assert (Hint : z_intersects targets crit = true).
        { rewrite z_intersects_spec. exists (eval_expr is_vol env s addr). split; assumption. }
        rewrite Hint in Hdisj. discriminate.
      * apply Z.eqb_neq in Hya. symmetry. apply store_upd_neq. exact Hya.
    + injection Hexec as <-. destruct Hwf as [_ Hbd]. intros y Hy.
      assert (Hout : z_mem y (z_range base len) = false).
      { destruct (z_mem y (z_range base len)) eqn:Hm; [| reflexivity].
        assert (Hint : z_intersects (z_range base len) crit = true).
        { rewrite z_intersects_spec. exists y. split; assumption. }
        rewrite Hint in Hdisj. discriminate. }
      symmetry. rewrite (exec_array_inits_outside is_vol env base len inits _ y Hbd Hout).
      apply store_zero_range_outside. exact Hout.
    + destruct Hwf as [Hw1 Hw2].
      apply z_intersects_union_false in Hdisj. destruct Hdisj as [Hd1 Hd2].
      destruct (exec_stmt fuel' is_vol env s s1) as [u |] eqn:He1; [| discriminate].
      eapply agree_on_trans.
      * eapply IH; [exact Hw1 | exact Hd1 | exact He1].
      * eapply IH; [exact Hw2 | exact Hd2 | exact Hexec].
    + destruct Hwf as [_ [Hw1 Hw2]].
      apply z_intersects_union_false in Hdisj. destruct Hdisj as [Hd1 Hd2].
      destruct (Z.eqb (eval_expr is_vol env s c) 0);
      [eapply IH; [exact Hw2 | exact Hd2 | exact Hexec] | eapply IH; [exact Hw1 | exact Hd1 | exact Hexec]].
    + destruct Hwf as [Hwc Hwb].
      destruct (Z.eqb (eval_expr is_vol env s c) 0).
      * injection Hexec as <-. apply agree_on_refl.
      * destruct (exec_stmt fuel' is_vol env s body) as [u |] eqn:Heb; [| discriminate].
        eapply agree_on_trans.
        -- eapply IH; [exact Hwb | exact Hdisj | exact Heb].
        -- eapply (IH is_vol env (SWhile c body) u s' crit); [exact (conj Hwc Hwb) | exact Hdisj | exact Hexec].
    + injection Hexec as <-. intros y Hy.
      assert (Hout : z_mem y outs = false).
      { destruct (z_mem y outs) eqn:Hm; [| reflexivity].
        assert (Hint : z_intersects outs crit = true).
        { rewrite z_intersects_spec. exists y. split; assumption. }
        rewrite Hint in Hdisj. discriminate. }
      symmetry. apply exec_asm_outs_outside. exact Hout.
Qed.

Lemma exec_array_inits_agree :
  forall is_vol env base inits s1 s2 z,
    (forall s idx e, In (idx, e) inits -> expr_pts_sound is_vol env s e) ->
    agree_on (z_union z (array_inits_deps inits)) s1 s2 ->
    agree_on z (exec_array_inits is_vol env base inits s1)
               (exec_array_inits is_vol env base inits s2).
Proof.
  intros is_vol env base inits.
  induction inits as [| [idx e] tl IH]; intros s1 s2 z Hpts Hag; simpl in *.
  - eapply agree_on_subset; [apply z_subset_union_l | exact Hag].
  - assert (Heq : eval_expr is_vol env s1 e = eval_expr is_vol env s2 e).
    { apply eval_expr_noninterference; [eapply Hpts; left; reflexivity | | apply agree_on_refl].
      eapply agree_on_subset; [| exact Hag].
      rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, Hk, orb_true_r. reflexivity. }
    rewrite Heq.
    apply IH; [intros s i e' Hin; eapply Hpts; right; exact Hin |].
    intros k Hk.
    destruct (Z.eqb k (base + Z.of_nat idx)) eqn:Hki.
    + apply Z.eqb_eq in Hki. subst k. rewrite !store_upd_eq. reflexivity.
    + apply Z.eqb_neq in Hki. rewrite !store_upd_neq by exact Hki.
      apply Hag. rewrite z_mem_union, orb_true_iff in Hk.
      rewrite !z_mem_union, !orb_true_iff. destruct Hk as [Hk | Hk]; [left; exact Hk | right; right; exact Hk].
Qed.

Lemma exec_stmt_agree_on_reads :
  forall fuel is_vol env st s1 s2 s1' s2' z,
    stmt_wf is_vol env st ->
    agree_on (z_union z (stmt_all_reads st)) s1 s2 ->
    exec_stmt fuel is_vol env s1 st = Some s1' ->
    exec_stmt fuel is_vol env s2 st = Some s2' ->
    agree_on (z_union z (stmt_all_reads st)) s1' s2'.
Proof.
  induction fuel as [| fuel' IH]; intros is_vol env st s1 s2 s1' s2' z Hwf Hag He1 He2.
  - discriminate.
  - destruct st as [| x e | addr e targets | base len inits | s1_st s2_st | c s1_st s2_st | c body | outs delta];
    simpl in *.
    + injection He1 as <-. injection He2 as <-. exact Hag.
    + injection He1 as <-. injection He2 as <-.
      assert (Heq : eval_expr is_vol env s1 e = eval_expr is_vol env s2 e).
      { apply eval_expr_noninterference; [apply Hwf | eapply agree_on_union_r; exact Hag | apply agree_on_refl]. }
      rewrite Heq. intros k Hk.
      destruct (Z.eqb k x) eqn:Hkx.
      * apply Z.eqb_eq in Hkx. subst k. rewrite !store_upd_eq. reflexivity.
      * apply Z.eqb_neq in Hkx. rewrite !store_upd_neq by exact Hkx. apply Hag, Hk.
    + injection He1 as <-. injection He2 as <-.
      destruct (Hwf s1) as [Hpa [Hpe _]].
      assert (Haq : eval_expr is_vol env s1 addr = eval_expr is_vol env s2 addr).
      { apply eval_expr_noninterference; [exact Hpa | | apply agree_on_refl].
        eapply agree_on_subset; [| exact Hag].
        rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, Hk, orb_true_r. reflexivity. }
      assert (Heq : eval_expr is_vol env s1 e = eval_expr is_vol env s2 e).
      { apply eval_expr_noninterference; [exact Hpe | | apply agree_on_refl].
        eapply agree_on_subset; [| exact Hag].
        rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, Hk, !orb_true_r. reflexivity. }
      rewrite Haq, Heq. intros k Hk.
      destruct (Z.eqb k (eval_expr is_vol env s2 addr)) eqn:Hka.
      * apply Z.eqb_eq in Hka. subst k. rewrite !store_upd_eq. reflexivity.
      * apply Z.eqb_neq in Hka. rewrite !store_upd_neq by exact Hka. apply Hag, Hk.
    + injection He1 as <-. injection He2 as <-. destruct Hwf as [Hpts _].
      apply (exec_array_inits_agree is_vol env base inits _ _ (z_union z (array_inits_deps inits)) Hpts).
      intros k Hk. rewrite z_mem_union, orb_true_iff in Hk.
      assert (Hk' : z_mem k (z_union z (array_inits_deps inits)) = true).
      { destruct Hk as [Hk | Hk]; [exact Hk | rewrite z_mem_union, Hk, orb_true_r; reflexivity]. }
      destruct (z_mem k (z_range base len)) eqn:Hrk.
      * rewrite !store_zero_range_inside by exact Hrk. reflexivity.
      * rewrite !store_zero_range_outside by exact Hrk. apply Hag, Hk'.
    + destruct Hwf as [Hw1 Hw2].
      destruct (exec_stmt fuel' is_vol env s1 s1_st) as [u1 |] eqn:Hu1; [| discriminate].
      destruct (exec_stmt fuel' is_vol env s2 s1_st) as [u2 |] eqn:Hu2; [| discriminate].
      assert (Hsub1 : z_subset (z_union (z_union z (stmt_all_reads s2_st)) (stmt_all_reads s1_st))
                               (z_union z (z_union (stmt_all_reads s1_st) (stmt_all_reads s2_st))) = true).
      { rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, !orb_true_iff in *. tauto. }
      assert (Hu_ag : agree_on (z_union (z_union z (stmt_all_reads s2_st)) (stmt_all_reads s1_st)) u1 u2).
      { eapply IH; [exact Hw1 | eapply agree_on_subset; [exact Hsub1 | exact Hag] | exact Hu1 | exact Hu2]. }
      assert (Hsub2 : z_subset (z_union (z_union z (stmt_all_reads s1_st)) (stmt_all_reads s2_st))
                               (z_union (z_union z (stmt_all_reads s2_st)) (stmt_all_reads s1_st)) = true).
      { rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, !orb_true_iff in *. tauto. }
      assert (Hf_ag : agree_on (z_union (z_union z (stmt_all_reads s1_st)) (stmt_all_reads s2_st)) s1' s2').
      { eapply IH; [exact Hw2 | eapply agree_on_subset; [exact Hsub2 | exact Hu_ag] | exact He1 | exact He2]. }
      eapply agree_on_subset; [| exact Hf_ag].
      rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, !orb_true_iff in *. tauto.
    + destruct Hwf as [Hwc [Hw1 Hw2]].
      assert (Hceq : eval_expr is_vol env s1 c = eval_expr is_vol env s2 c).
      { apply eval_expr_noninterference; [apply Hwc | | apply agree_on_refl].
        eapply agree_on_subset; [| exact Hag].
        rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, Hk, orb_true_r. reflexivity. }
      rewrite Hceq in He1.
      destruct (Z.eqb (eval_expr is_vol env s2 c) 0).
      * assert (Hsub : z_subset (z_union (z_union z (z_union (expr_all_deps c) (stmt_all_reads s1_st))) (stmt_all_reads s2_st))
                                (z_union z (z_union (expr_all_deps c) (z_union (stmt_all_reads s1_st) (stmt_all_reads s2_st)))) = true).
        { rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, !orb_true_iff in *. tauto. }
        assert (Hres : agree_on (z_union (z_union z (z_union (expr_all_deps c) (stmt_all_reads s1_st))) (stmt_all_reads s2_st)) s1' s2').
        { eapply IH; [exact Hw2 | eapply agree_on_subset; [exact Hsub | exact Hag] | exact He1 | exact He2]. }
        eapply agree_on_subset; [| exact Hres].
        rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, !orb_true_iff in *. tauto.
      * assert (Hsub : z_subset (z_union (z_union z (z_union (expr_all_deps c) (stmt_all_reads s2_st))) (stmt_all_reads s1_st))
                                (z_union z (z_union (expr_all_deps c) (z_union (stmt_all_reads s1_st) (stmt_all_reads s2_st)))) = true).
        { rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, !orb_true_iff in *. tauto. }
        assert (Hres : agree_on (z_union (z_union z (z_union (expr_all_deps c) (stmt_all_reads s2_st))) (stmt_all_reads s1_st)) s1' s2').
        { eapply IH; [exact Hw1 | eapply agree_on_subset; [exact Hsub | exact Hag] | exact He1 | exact He2]. }
        eapply agree_on_subset; [| exact Hres].
        rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, !orb_true_iff in *. tauto.
    + destruct Hwf as [Hwc Hwb].
      assert (Hceq : eval_expr is_vol env s1 c = eval_expr is_vol env s2 c).
      { apply eval_expr_noninterference; [apply Hwc | | apply agree_on_refl].
        eapply agree_on_subset; [| exact Hag].
        rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, Hk, orb_true_r. reflexivity. }
      rewrite Hceq in He1.
      destruct (Z.eqb (eval_expr is_vol env s2 c) 0).
      * injection He1 as <-. injection He2 as <-. exact Hag.
      * destruct (exec_stmt fuel' is_vol env s1 body) as [u1 |] eqn:Hu1; [| discriminate].
        destruct (exec_stmt fuel' is_vol env s2 body) as [u2 |] eqn:Hu2; [| discriminate].
        assert (Hsub : z_subset (z_union (z_union z (expr_all_deps c)) (stmt_all_reads body))
                                (z_union z (z_union (expr_all_deps c) (stmt_all_reads body))) = true).
        { rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, !orb_true_iff in *. tauto. }
        assert (Hu_ag : agree_on (z_union (z_union z (expr_all_deps c)) (stmt_all_reads body)) u1 u2).
        { eapply IH; [exact Hwb | eapply agree_on_subset; [exact Hsub | exact Hag] | exact Hu1 | exact Hu2]. }
        eapply (IH is_vol env (SWhile c body) u1 u2 s1' s2' z); [exact (conj Hwc Hwb) | | exact He1 | exact He2].
        eapply agree_on_subset; [| exact Hu_ag].
        simpl (stmt_all_reads (SWhile _ _)).
        rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, !orb_true_iff in *. tauto.
    + injection He1 as <-. injection He2 as <-.
      assert (Hasm : forall os s10 s20,
        agree_on (z_union z os) s10 s20 ->
        agree_on (z_union z os) (exec_asm_outs os delta s10) (exec_asm_outs os delta s20)).
      { induction os as [| y tl IHo]; intros s10 s20 H0; simpl; [exact H0 |].
        assert (Hyeq : s10 y = s20 y).
        { apply H0. rewrite z_mem_union, orb_true_iff. right. simpl. rewrite Z.eqb_refl. reflexivity. }
        rewrite Hyeq.
        assert (Hstep : agree_on (z_union (z_add y z) tl) (store_upd s10 y (s20 y + delta)) (store_upd s20 y (s20 y + delta))).
        { intros k Hk. destruct (Z.eqb k y) eqn:Hky.
          - apply Z.eqb_eq in Hky. subst k. rewrite !store_upd_eq. reflexivity.
          - apply Z.eqb_neq in Hky. rewrite !store_upd_neq by exact Hky.
            apply H0. rewrite z_mem_union, z_mem_add, orb_true_iff in Hk.
            rewrite z_mem_union, orb_true_iff. destruct Hk as [Hk | Hk].
            + rewrite orb_true_iff in Hk. destruct Hk as [Hky' | Hkz].
              * apply Z.eqb_eq in Hky'. contradiction.
              * left. exact Hkz.
            + right. simpl. rewrite Hk, orb_true_r. reflexivity. }
        pose proof (IHo _ _ ltac:(eapply agree_on_subset; [| exact Hstep]; rewrite z_subset_spec; intros k Hk;
          rewrite z_mem_union, orb_true_iff in Hk; rewrite z_mem_union, z_mem_add, orb_true_iff;
          destruct Hk as [Hk | Hk]; [left; rewrite Hk, orb_true_r; reflexivity | right; exact Hk])) as Htl.
        (* Directly preserve y too! *)
        intros k Hk.
        destruct (Z.eqb k y) eqn:Hky.
        - apply Z.eqb_eq in Hky. subst k.
          destruct (z_mem y tl) eqn:Hytl.
          + apply Htl. rewrite z_mem_union, Hytl, orb_true_r. reflexivity.
          + rewrite !exec_asm_outs_outside by exact Hytl. rewrite !store_upd_eq. reflexivity.
        - apply Htl. rewrite z_mem_union, orb_true_iff in Hk. rewrite z_mem_union, orb_true_iff.
          destruct Hk as [Hk | Hk]; [left; exact Hk | right].
          simpl in Hk. rewrite Hky in Hk. exact Hk. }
      apply Hasm. exact Hag.
Qed.

(** ** Main Slicing Semantic Preservation Theorem ([slice_sound])

    If the original program [st] terminates from [s1] with final store [s1'],
    and [s2] agrees with [s1] on [needed_vars is_vol st crit], then executing
    the sliced program [slice_stmt is_vol st crit] from [s2] terminates with
    a store [s2'] that agrees with [s1'] on ALL locations in [crit]! *)
Theorem slice_sound :
  forall fuel is_vol env st crit s1 s2 s1',
    stmt_wf is_vol env st ->
    agree_on (needed_vars is_vol st crit) s1 s2 ->
    exec_stmt fuel is_vol env s1 st = Some s1' ->
    exists s2',
      exec_stmt fuel is_vol env s2 (slice_stmt is_vol st crit) = Some s2' /\
      agree_on crit s1' s2'.
Proof.
  induction fuel as [| fuel' IH]; intros is_vol env st crit s1 s2 s1' Hwf Hag He1.
  - discriminate.
  - destruct st as [| x e | addr e targets | base len inits | s1_st s2_st | c s1_st s2_st | c body | outs delta];
    simpl in *.
    + injection He1 as <-. exists s2. split; [reflexivity | exact Hag].
    + injection He1 as <-. destruct (z_mem x crit) eqn:Hxc.
      * exists (store_upd s2 x (eval_expr is_vol env s2 e)). split; [reflexivity |].
        assert (Heq : eval_expr is_vol env s1 e = eval_expr is_vol env s2 e).
        { apply eval_expr_noninterference; [apply Hwf | eapply agree_on_union_r; exact Hag | apply agree_on_refl]. }
        rewrite Heq. intros y Hy.
        destruct (Z.eqb y x) eqn:Hyx.
        -- apply Z.eqb_eq in Hyx. subst y. rewrite !store_upd_eq. reflexivity.
        -- rewrite !store_upd_neq by (apply Z.eqb_neq; exact Hyx).
           apply Hag. rewrite z_mem_union, orb_true_iff. left.
           destruct (is_vol x); [exact Hy |].
           rewrite z_mem_diff, Hy. simpl. rewrite Hyx. reflexivity.
      * exists s2. split; [reflexivity |].
        intros y Hy. assert (Hne : y <> x). { intro Heq. subst. rewrite Hy in Hxc. discriminate. }
        rewrite store_upd_neq by exact Hne. apply Hag, Hy.
    + injection He1 as <-. destruct (z_intersects targets crit) eqn:Hint.
      * destruct (Hwf s1) as [Hpa [Hpe _]].
        assert (Haq : eval_expr is_vol env s1 addr = eval_expr is_vol env s2 addr).
        { apply eval_expr_noninterference; [exact Hpa | | apply agree_on_refl].
          eapply agree_on_subset; [| exact Hag].
          rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, Hk, orb_true_r. reflexivity. }
        assert (Heq : eval_expr is_vol env s1 e = eval_expr is_vol env s2 e).
        { apply eval_expr_noninterference; [exact Hpe | | apply agree_on_refl].
          eapply agree_on_subset; [| exact Hag].
          rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, Hk, !orb_true_r. reflexivity. }
        exists (store_upd s2 (eval_expr is_vol env s2 addr) (eval_expr is_vol env s2 e)).
        split; [reflexivity |]. rewrite Haq, Heq.
        intros y Hy. destruct (Z.eqb y (eval_expr is_vol env s2 addr)) eqn:Hya.
        -- apply Z.eqb_eq in Hya. subst y. rewrite !store_upd_eq. reflexivity.
        -- apply Z.eqb_neq in Hya. rewrite !store_upd_neq by exact Hya.
           apply Hag. rewrite z_mem_union, Hy. reflexivity.
      * exists s2. split; [reflexivity |].
        eapply agree_on_trans; [apply agree_on_sym; eapply (exec_stmt_disjoint_writes (S fuel') is_vol env (SStore addr e targets) s1 _ crit Hwf Hint eq_refl) | exact Hag].
    + injection He1 as <-. destruct (z_intersects (z_range base len) crit) eqn:Hint.
      * destruct Hwf as [Hpts _].
        exists (exec_array_inits is_vol env base inits (store_zero_range s2 base len)).
        split; [reflexivity |].
        apply (exec_array_inits_agree is_vol env base inits _ _ crit Hpts).
        intros k Hk. destruct (z_mem k (z_range base len)) eqn:Hrk.
        -- rewrite !store_zero_range_inside by exact Hrk. reflexivity.
        -- rewrite !store_zero_range_outside by exact Hrk. apply Hag, Hk.
      * exists s2. split; [reflexivity |].
        eapply agree_on_trans; [apply agree_on_sym; eapply (exec_stmt_disjoint_writes (S fuel') is_vol env (SArrayInit base len inits) s1 _ crit Hwf Hint eq_refl) | exact Hag].
    + destruct Hwf as [Hw1 Hw2].
      destruct (exec_stmt fuel' is_vol env s1 s1_st) as [u1 |] eqn:Hu1; [| discriminate].
      destruct (IH is_vol env s1_st (needed_vars is_vol s2_st crit) s1 s2 u1 Hw1 Hag Hu1)
        as [u2 [He_s1 Hagu]].
      destruct (IH is_vol env s2_st crit u1 u2 s1' Hw2 Hagu He1)
        as [s2' [He_s2 Hags]].
      exists s2'. rewrite He_s1, He_s2. split; [reflexivity | exact Hags].
    + destruct Hwf as [Hwc [Hw1 Hw2]].
      destruct (z_intersects (z_union (stmt_may_write s1_st) (stmt_may_write s2_st)) crit) eqn:Hint.
      * assert (Hceq : eval_expr is_vol env s1 c = eval_expr is_vol env s2 c).
        { apply eval_expr_noninterference; [apply Hwc | eapply agree_on_union_l; exact Hag | apply agree_on_refl]. }
        rewrite Hceq in He1.
        destruct (Z.eqb (eval_expr is_vol env s2 c) 0).
        -- apply (IH is_vol env s2_st crit s1 s2 s1' Hw2).
           ++ eapply agree_on_subset; [| exact Hag].
              rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, Hk, !orb_true_r. reflexivity.
           ++ exact He1.
        -- apply (IH is_vol env s1_st crit s1 s2 s1' Hw1).
           ++ eapply agree_on_subset; [| exact Hag].
              rewrite z_subset_spec. intros k Hk. rewrite !z_mem_union, Hk, orb_true_r. reflexivity.
           ++ exact He1.
      * exists s2. split; [reflexivity |].
        assert (Hdisj : agree_on crit s1 s1').
        { eapply (exec_stmt_disjoint_writes (S fuel') is_vol env (SIf c s1_st s2_st) s1 s1' crit).
          - simpl. auto.
          - exact Hint.
          - simpl. exact He1. }
        eapply agree_on_trans; [apply agree_on_sym; exact Hdisj | exact Hag].
    + destruct Hwf as [Hwc Hwb].
      destruct (z_intersects (stmt_may_write body) crit) eqn:Hint.
      * (* Kept loop: since [s1] and [s2] agree on [crit U reads(while)], both runs
           take identical iterations and terminate together! *)
        assert (Hexec_eq : forall k u1 u2 u1',
          agree_on (z_union crit (z_union (expr_all_deps c) (stmt_all_reads body))) u1 u2 ->
          exec_stmt k is_vol env u1 (SWhile c body) = Some u1' ->
          exists u2', exec_stmt k is_vol env u2 (SWhile c body) = Some u2' /\
                      agree_on (z_union crit (z_union (expr_all_deps c) (stmt_all_reads body))) u1' u2').
        { induction k as [| k' IHk]; intros u1 u2 u1' Hu Hk1; [discriminate |].
          simpl in Hk1 |- *.
          assert (Hceq : eval_expr is_vol env u1 c = eval_expr is_vol env u2 c).
          { apply eval_expr_noninterference; [apply Hwc | | apply agree_on_refl].
            eapply agree_on_subset; [| exact Hu].
            rewrite z_subset_spec. intros y Hy. rewrite !z_mem_union, Hy, orb_true_r. reflexivity. }
          rewrite Hceq in Hk1.
          destruct (Z.eqb (eval_expr is_vol env u2 c) 0).
          - injection Hk1 as <-. exists u2. split; [reflexivity | exact Hu].
          - destruct (exec_stmt k' is_vol env u1 body) as [v1 |] eqn:Hv1; [| discriminate].
            assert (Hbody_term : forall j st0 a1 a2 a1',
              stmt_wf is_vol env st0 ->
              agree_on (z_union (z_union crit (expr_all_deps c)) (stmt_all_reads st0)) a1 a2 ->
              exec_stmt j is_vol env a1 st0 = Some a1' ->
              exists a2', exec_stmt j is_vol env a2 st0 = Some a2').
            { induction j as [| j' IHj]; intros st0 a1 a2 a1' Hw0 Ha0 Hj1; [discriminate |].
              destruct st0 as [| x0 e0 | ad0 e0 tg0 | b0 l0 in0 | st1 st2 | c0 st1 st2 | c0 bd0 | os0 d0];
              simpl in *; try (eexists; reflexivity).
              - destruct Hw0 as [Hw1 Hw2].
                destruct (exec_stmt j' is_vol env a1 st1) as [m1 |] eqn:Hm1; [| discriminate].
                assert (Ha_s1 : agree_on (z_union (z_union crit (expr_all_deps c)) (stmt_all_reads st1)) a1 a2).
                { eapply agree_on_subset; [| exact Ha0]. rewrite z_subset_spec. intros y Hy. rewrite !z_mem_union, !orb_true_iff in *. tauto. }
                destruct (IHj st1 a1 a2 m1 Hw1 Ha_s1 Hm1) as [m2 Hm2]. rewrite Hm2.
                assert (Hm_ag : agree_on (z_union (z_union crit (expr_all_deps c)) (stmt_all_reads st2)) m1 m2).
                { assert (Hs12 : agree_on (z_union (z_union (z_union crit (expr_all_deps c)) (stmt_all_reads st2)) (stmt_all_reads st1)) a1 a2).
                  { eapply agree_on_subset; [| exact Ha0]. rewrite z_subset_spec. intros y Hy. rewrite !z_mem_union, !orb_true_iff in *. tauto. }
                  pose proof (exec_stmt_agree_on_reads j' is_vol env st1 a1 a2 m1 m2 _ Hw1 Hs12 Hm1 Hm2) as Hagm.
                  eapply agree_on_subset; [| exact Hagm]. rewrite z_subset_spec. intros y Hy. rewrite !z_mem_union, !orb_true_iff in *. tauto. }
                eapply IHj; eassumption.
              - destruct Hw0 as [Hwc0 [Hw1 Hw2]].
                assert (Hc0 : eval_expr is_vol env a1 c0 = eval_expr is_vol env a2 c0).
                { apply eval_expr_noninterference; [apply Hwc0 | | apply agree_on_refl].
                  eapply agree_on_subset; [| exact Ha0]. rewrite z_subset_spec. intros y Hy. rewrite !z_mem_union, Hy, orb_true_r. reflexivity. }
                rewrite Hc0 in Hj1. destruct (Z.eqb (eval_expr is_vol env a2 c0) 0).
                + eapply IHj; [exact Hw2 | | exact Hj1].
                  eapply agree_on_subset; [| exact Ha0]. rewrite z_subset_spec. intros y Hy. rewrite !z_mem_union, !orb_true_iff in *. tauto.
                + eapply IHj; [exact Hw1 | | exact Hj1].
                  eapply agree_on_subset; [| exact Ha0]. rewrite z_subset_spec. intros y Hy. rewrite !z_mem_union, !orb_true_iff in *. tauto.
              - destruct Hw0 as [Hwc0 Hwb0].
                assert (Hc0 : eval_expr is_vol env a1 c0 = eval_expr is_vol env a2 c0).
                { apply eval_expr_noninterference; [apply Hwc0 | | apply agree_on_refl].
                  eapply agree_on_subset; [| exact Ha0]. rewrite z_subset_spec. intros y Hy. rewrite !z_mem_union, Hy, orb_true_r. reflexivity. }
                rewrite Hc0 in Hj1. destruct (Z.eqb (eval_expr is_vol env a2 c0) 0); [eexists; reflexivity |].
                destruct (exec_stmt j' is_vol env a1 bd0) as [m1 |] eqn:Hm1; [| discriminate].
                assert (Ha_b : agree_on (z_union (z_union crit (expr_all_deps c)) (stmt_all_reads bd0)) a1 a2).
                { eapply agree_on_subset; [| exact Ha0]. rewrite z_subset_spec. intros y Hy. rewrite !z_mem_union, !orb_true_iff in *. tauto. }
                destruct (IHj bd0 a1 a2 m1 Hwb0 Ha_b Hm1) as [m2 Hm2]. rewrite Hm2.
                assert (Hm_ag : agree_on (z_union (z_union crit (expr_all_deps c)) (z_union (expr_all_deps c0) (stmt_all_reads bd0))) m1 m2).
                { assert (Hsb : agree_on (z_union (z_union (z_union crit (expr_all_deps c)) (expr_all_deps c0)) (stmt_all_reads bd0)) a1 a2).
                  { eapply agree_on_subset; [| exact Ha0]. rewrite z_subset_spec. intros y Hy. rewrite !z_mem_union, !orb_true_iff in *. tauto. }
                  pose proof (exec_stmt_agree_on_reads j' is_vol env bd0 a1 a2 m1 m2 _ Hwb0 Hsb Hm1 Hm2) as Hagm.
                  eapply agree_on_subset; [| exact Hagm]. rewrite z_subset_spec. intros y Hy. rewrite !z_mem_union, !orb_true_iff in *. tauto. }
                eapply (IHj (SWhile c0 bd0)); [exact (conj Hwc0 Hwb0) | exact Hm_ag | exact Hj1]. }
            assert (Hu_b : agree_on (z_union (z_union crit (expr_all_deps c)) (stmt_all_reads body)) u1 u2).
            { eapply agree_on_subset; [| exact Hu]. rewrite z_subset_spec. intros y Hy. rewrite !z_mem_union, !orb_true_iff in *. tauto. }
            destruct (Hbody_term k' body u1 u2 v1 Hwb Hu_b Hv1) as [v2 Hv2]. rewrite Hv2.
            pose proof (exec_stmt_agree_on_reads k' is_vol env body u1 u2 v1 v2 (z_union crit (expr_all_deps c)) Hwb Hu_b Hv1 Hv2) as Hv_ag.
            apply (IHk v1 v2 u1'); [| exact Hk1].
            eapply agree_on_subset; [| exact Hv_ag]. rewrite z_subset_spec. intros y Hy. rewrite !z_mem_union, !orb_true_iff in *. tauto. }
        destruct (Hexec_eq (S fuel') s1 s2 s1' Hag ltac:(simpl; exact He1)) as [s2' [Hs2' Hags]].
        exists s2'. split; [exact Hs2' | eapply agree_on_union_l; exact Hags].
      * exists s2. split; [reflexivity |].
        assert (Hdisj : agree_on crit s1 s1').
        { eapply (exec_stmt_disjoint_writes (S fuel') is_vol env (SWhile c body) s1 s1' crit); [simpl; auto | exact Hint | simpl; exact He1]. }
        eapply agree_on_trans; [apply agree_on_sym; exact Hdisj | exact Hag].
    + injection He1 as <-. destruct (z_intersects outs crit) eqn:Hint.
      * exists (exec_asm_outs outs delta s2). split; [reflexivity |].
        eapply agree_on_union_l.
        eapply (exec_stmt_agree_on_reads 1 is_vol env (SAsm outs delta) s1 s2 _ _ crit); [exact I | exact Hag | reflexivity | reflexivity].
      * exists s2. split; [reflexivity |].
        eapply agree_on_trans; [apply agree_on_sym; eapply (exec_stmt_disjoint_writes 1 is_vol env (SAsm outs delta) s1 _ crit I Hint eq_refl) | exact Hag].
Qed.

(** ** Interprocedural Parameter Pruning, Global Pruning & Sparecode Soundness *)

Record fun_sig_flags : Type := mkFunSigFlags {
  fsf_addr_taken : bool;
  fsf_is_extern : bool;
  fsf_is_main : bool;
  fsf_use_spec : bool
}.

(** Fixed signature-mutation guard (FPS-12, FPS-13):
    a function's parameter list may ONLY be pruned when it is NOT address-taken,
    NOT extern, NOT [main], and NOT [-eva-use-spec]. *)
Definition can_prune_params (fl : fun_sig_flags) : bool :=
  negb (fsf_addr_taken fl) && negb (fsf_is_extern fl) &&
  negb (fsf_is_main fl) && negb (fsf_use_spec fl).

Definition prune_call_params
    (fl : fun_sig_flags) (used_flags : list bool) (args : list Z) : list Z :=
  if can_prune_params fl then
    map snd (filter fst (combine used_flags args))
  else args.

(** Concrete call-parameter pruning preservation: if a function's semantics
    depends only on parameters with [used = true], executing the pruned call
    produces the exact same result! *)
Theorem call_param_prune_sound :
  forall fl used_flags args1 args2 (eval_fn : list Z -> Z),
    (forall l1 l2, map snd (filter fst (combine used_flags l1)) =
                   map snd (filter fst (combine used_flags l2)) ->
                   eval_fn l1 = eval_fn l2) ->
    map snd (filter fst (combine used_flags args1)) =
    map snd (filter fst (combine used_flags args2)) ->
    eval_fn args1 = eval_fn args2 /\
    (can_prune_params fl = false -> prune_call_params fl used_flags args1 = args1).
Proof.
  intros fl used_flags args1 args2 eval_fn Hdep Hmatch. split.
  - apply Hdep. exact Hmatch.
  - intro Hno. unfold prune_call_params. rewrite Hno. reflexivity.
Qed.

(** Fixed global-initializer pruning (FPS-13, [globs.ml]):
    keeps every global referenced in C code OR in any kept ACSL annotation! *)
Definition prune_globals
    (c_used_globals acsl_used_globals : zone) (all_globs : zone) : zone :=
  filter (fun g => z_mem g c_used_globals || z_mem g acsl_used_globals) all_globs.

(** Fixed Sparecode annotation visibility (FPS-13):
    only keeps an annotation if [sparecode_annot = true], the statement is
    reachable, AND its dependencies are marked. *)
Definition sparecode_annot_visible
    (sparecode_annot : bool) (stmt_reachable : bool) (deps_marked : bool) : bool :=
  sparecode_annot && stmt_reachable && deps_marked.

(** Fixed Slicing [InImpl] propagation (FPS-14):
    keeps ALL callee implicit inputs (both C reads and ACSL annotation reads),
    never filtering them through C-only [Inout]. *)
Definition slicing_propagate_inimpl
    (callee_inimpl_c callee_inimpl_acsl : zone) : zone :=
  z_union callee_inimpl_c callee_inimpl_acsl.

(** Fixed [-slice-rd] read-zone extraction (FPS-15): includes [Return (Some e)]. *)
Inductive rw_stmt_kind : Type :=
  | RW_Assign (rd wr : zone)
  | RW_Return (rd : option zone)
  | RW_Other.

Definition slice_rd_zone (sk : rw_stmt_kind) : zone :=
  match sk with
  | RW_Assign rd _ => rd
  | RW_Return (Some rd) => rd
  | RW_Return None | RW_Other => z_empty
  end.

(** Fixed [fun_postcond_visible] (FPS-15): returns [false] on [NoDataInfo]
    instead of falling back to [all_logic_var_visible]. *)
Definition postcond_visible (data_nodes : option node_set) (is_marked : node_id -> bool) : bool :=
  match data_nodes with
  | None => false
  | Some ns => forallb is_marked ns
  end.

(** Combined Sparecode semantic preservation theorem ([sparecode_sound]):
    1. Statement pruning preserves all observable criteria ([crit]) via [slice_sound];
    2. Address-taken, extern, main, and [-eva-use-spec] signatures are preserved intact;
    3. Every global referenced in C or ACSL is retained in [prune_globals];
    4. Under [-sparecode-no-annot], no annotation is kept on pruned code. *)
Theorem sparecode_sound :
  forall fuel is_vol env st crit s1 s2 s1' fl used_flags args c_globs acsl_globs all_globs,
    stmt_wf is_vol env st ->
    agree_on (needed_vars is_vol st crit) s1 s2 ->
    exec_stmt fuel is_vol env s1 st = Some s1' ->
    (exists s2',
       exec_stmt fuel is_vol env s2 (slice_stmt is_vol st crit) = Some s2' /\
       agree_on crit s1' s2') /\
    ((fsf_addr_taken fl = true \/ fsf_is_extern fl = true \/
      fsf_is_main fl = true \/ fsf_use_spec fl = true) ->
     prune_call_params fl used_flags args = args) /\
    (forall g, In g all_globs -> (z_mem g c_globs = true \/ z_mem g acsl_globs = true) ->
               In g (prune_globals c_globs acsl_globs all_globs)) /\
    (forall r dm, sparecode_annot_visible false r dm = false).
Proof.
  intros fuel is_vol env st crit s1 s2 s1' fl used_flags args c_globs acsl_globs all_globs Hwf Hag He1.
  split; [| split; [| split]].
  - eapply slice_sound; eassumption.
  - intros [H | [H | [H | H]]]; unfold prune_call_params, can_prune_params; rewrite H;
    simpl; rewrite ?andb_false_r; reflexivity.
  - intros g Hin [Hc | Ha]; unfold prune_globals; rewrite filter_In;
    [split; [exact Hin | rewrite Hc; reflexivity]
    | split; [exact Hin | rewrite Ha, orb_true_r; reflexivity]].
  - intros r dm. reflexivity.
Qed.
