From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From FromPdgSlicingVerified Require Import
  FpsBase FpsFrom FpsFromProof FpsPdg FpsSlicing FpsImpactScope.
Import ListNotations.
Open Scope Z_scope.

(** * NegativeWitnesses: Faithful Upstream Models & Refutation/Fix Pairs (FPS-01 .. FPS-20).

    Models the exact buggy Frama-C 35.0~~dev (commit 438c6df4c2) behavior for
    every confirmed live defect (#311 .. #330) alongside a proved negation
    [refute_buggy_*] of the soundness/safety specification and a proved
    [fixed_*_satisfies_spec] theorem. *)

Definition no_vol (_ : loc) : bool := false.

(** ** FPS-01 (#311): From local array CompoundInit overwrites explicit initializers
       with [Deps.bottom] ([from_compute.ml:420-436]).
    WITNESS stem=from_array_compound_init class=bug lines=plugins/from/src/from_compute.ml:420-436 diff=FPS-01
*)

Definition fm_array_init_upstream
    (is_vol : loc -> bool) (ctrl : zone) (base : loc) (len : nat)
    (inits : list (nat * expr)) (fm : from_mem) : from_mem :=
  let fm1 := fm_fold_array_inits is_vol ctrl base inits fm in
  match fm1 with
  | FM_Map m => FM_Map (assoc_zero_range is_vol ctrl m base len)
  | _ => fm1
  end.

Theorem refute_buggy_from_array_compound_init :
  ~ (forall base len inits m_bug s1 s2 t1' t2' out,
       fm_array_init_upstream no_vol z_empty base len inits fm_empty = FM_Map m_bug ->
       exec_stmt 5 no_vol s1 s1 (SArrayInit base len inits) = Some t1' ->
       exec_stmt 5 no_vol s2 s2 (SArrayInit base len inits) = Some t2' ->
       agree_on (fm_dep_zone no_vol m_bug out) s1 s2 ->
       t1' out = t2' out).
Proof.
  intro Hspec.
  set (x := 1 : loc).
  set (a0 := 10 : loc).
  set (inits := [(0%nat, EVar x); (1%nat, EConst 0)]).
  set (s1 := fun l : loc => if Z.eqb l x then 5 else 0).
  set (s2 := fun l : loc => if Z.eqb l x then 9 else 0).
  destruct (fm_array_init_upstream no_vol z_empty a0 2%nat inits fm_empty) as [| | m_bug] eqn:Hfm;
    try (simpl in Hfm; discriminate).
  destruct (exec_stmt 5 no_vol s1 s1 (SArrayInit a0 2%nat inits)) as [t1' |] eqn:He1;
    try (simpl in He1; discriminate).
  destruct (exec_stmt 5 no_vol s2 s2 (SArrayInit a0 2%nat inits)) as [t2' |] eqn:He2;
    try (simpl in He2; discriminate).
  assert (Heq : t1' a0 = t2' a0).
  { eapply Hspec; [exact Hfm | exact He1 | exact He2 |].
    simpl in Hfm. injection Hfm as <-. intros k Hk. simpl in Hk. discriminate. }
  simpl in He1, He2. injection He1 as <-. injection He2 as <-.
  simpl in Heq. discriminate Heq.
Qed.

Theorem fixed_from_array_compound_init_satisfies_spec :
  forall efuel afuel is_vol s1 s2 env1 env2 base len inits t1' t2' m out,
    stmt_pts_ok is_vol env1 (SArrayInit base len inits) ->
    stmt_pts_ok is_vol env2 (SArrayInit base len inits) ->
    exec_stmt efuel is_vol env1 s1 (SArrayInit base len inits) = Some t1' ->
    exec_stmt efuel is_vol env2 s2 (SArrayInit base len inits) = Some t2' ->
    from_stmt_clean afuel is_vol z_empty (SArrayInit base len inits) fm_empty = FM_Map m ->
    agree_on (fm_dep_zone is_vol m out) s1 s2 ->
    agree_on (fm_dep_zone is_vol m out) env1 env2 ->
    t1' out = t2' out.
Proof.
  intros efuel afuel is_vol s1 s2 env1 env2 base len inits t1' t2' m out
    Hp1 Hp2 He1 He2 Hfm Hs Henv.
  eapply (from_sound efuel afuel is_vol s1 s2 env1 env2 (SArrayInit base len inits) t1' t2' m); eassumption.
Qed.

(** ** FPS-02 (#312): From prototype [assigns] clobbers overlapping clauses
       via sequential strong updates ([from_compute.ml:63-78, 103-123]).
    WITNESS stem=from_proto_overlap class=bug lines=plugins/from/src/from_compute.ml:63-78,103-123 diff=FPS-02
*)

Fixpoint fm_from_prototype_upstream_fold (clauses : list assigns_clause) (m : fm_assoc) : fm_assoc :=
  match clauses with
  | [] => m
  | c :: tl =>
      let d := deps_direct (ac_from c) in
      let m1 := assoc_bind_zone no_vol false m (ac_over c) d in
      let sure := z_diff (ac_under c) (ac_from c) in
      let m2 := assoc_bind_zone no_vol true m1 sure d in
      fm_from_prototype_upstream_fold tl m2
  end.

Definition fm_from_prototype_upstream (clauses : list assigns_clause) : from_mem :=
  FM_Map (fm_from_prototype_upstream_fold (rev clauses) []).

Theorem refute_buggy_from_proto_overlap :
  ~ (forall clauses m_bug c x a,
       fm_from_prototype_upstream clauses = FM_Map m_bug ->
       In c clauses ->
       z_mem x (ac_over c) = true ->
       z_mem a (ac_from c) = true ->
       z_mem a (fm_dep_zone no_vol m_bug x) = true).
Proof.
  intro Hspec.
  set (x := 1 : loc). set (y := 2 : loc). set (a := 3 : loc). set (b := 4 : loc).
  set (c1 := mkAssignsClause [x] [x] [b]).
  set (c2 := mkAssignsClause [x; y] [] [a]).
  set (cs := [c1; c2]).
  destruct (fm_from_prototype_upstream cs) eqn:Hfm; try (simpl in Hfm; discriminate).
  specialize (Hspec cs m c2 x a Hfm ltac:(right; left; reflexivity) eq_refl eq_refl).
  simpl in Hfm. injection Hfm as <-. simpl in Hspec. discriminate.
Qed.

Lemma proto_all_targets_in : forall clauses c x,
  In c clauses ->
  z_mem x (ac_over c) = true ->
  z_mem x (proto_all_targets clauses) = true.
Proof.
  induction clauses as [| c0 tl IH]; intros c x Hin Hx; [contradiction |].
  simpl. rewrite z_mem_union. destruct Hin as [-> | Hin].
  - rewrite Hx. reflexivity.
  - rewrite (IH c x Hin Hx), orb_true_r. reflexivity.
Qed.

Lemma proto_collect_deps_in : forall clauses c x a,
  In c clauses ->
  z_mem x (ac_over c) = true ->
  z_mem a (ac_from c) = true ->
  z_mem a (deps_to_zone (proto_collect_deps clauses x)) = true.
Proof.
  induction clauses as [| c0 tl IH]; intros c x a Hin Hx Ha; [contradiction |].
  simpl. destruct Hin as [-> | Hin].
  - rewrite Hx, z_mem_deps_to_zone_join.
    unfold deps_to_zone, deps_direct. simpl. rewrite z_mem_union, Ha. reflexivity.
  - destruct (z_mem x (ac_over c0)).
    + rewrite z_mem_deps_to_zone_join, (IH c x a Hin Hx Ha), orb_true_r. reflexivity.
    + exact (IH c x a Hin Hx Ha).
Qed.

Theorem fixed_from_proto_overlap_satisfies_spec :
  forall is_vol clauses m_fix c x a,
    fm_from_prototype is_vol clauses = FM_Map m_fix ->
    In c clauses ->
    z_mem x (ac_over c) = true ->
    z_mem a (ac_from c) = true ->
    z_mem a (fm_dep_zone is_vol m_fix x) = true.
Proof.
  intros is_vol clauses m_fix c x a Hfm Hin Hx Ha.
  unfold fm_from_prototype in Hfm. cbv zeta in Hfm. injection Hfm as <-.
  apply fm_dep_zone_contains_dou.
  set (f := fun y : loc =>
    let d := proto_collect_deps clauses y in
    if proto_sure_overwrite clauses y && negb (is_vol y) && negb (z_mem y (d_data d))
    then AssignedFrom d else MaybeAssignedFrom d).
  assert (Hmap :
    map (fun x0 : loc =>
      let d := proto_collect_deps clauses x0 in
      if proto_sure_overwrite clauses x0 && negb (is_vol x0) && negb (z_mem x0 (d_data d))
      then (x0, AssignedFrom d) else (x0, MaybeAssignedFrom d)) (proto_all_targets clauses) =
    map (fun k : loc => (k, f k)) (proto_all_targets clauses)).
  { apply map_ext. intro y. unfold f.
    destruct (proto_sure_overwrite clauses y && negb (is_vol y) &&
              negb (z_mem y (d_data (proto_collect_deps clauses y)))); reflexivity. }
  cbv zeta in Hmap. rewrite Hmap.
  rewrite (assoc_find_map_keys f) by (eapply proto_all_targets_in; eassumption).
  unfold f.
  pose proof (proto_collect_deps_in clauses c x a Hin Hx Ha) as Hcol.
  destruct (proto_sure_overwrite clauses x && negb (is_vol x) &&
            negb (z_mem x (d_data (proto_collect_deps clauses x)))).
  - exact Hcol.
  - unfold dou_zone_for, dou_deps_for. rewrite z_mem_deps_to_zone_join, Hcol. reflexivity.
Qed.

(** ** FPS-03 (#313): Functionwise [-deps] returns empty/bottom on recursive
       call, dropping dependencies ([from_compute.ml:551-553, 602-606]).
    WITNESS stem=from_recursion class=bug lines=plugins/from/src/from_compute.ml:551-553,602-606 diff=FPS-03
*)

Definition from_recursive_summary_upstream (in_cycle : bool) (body_sum : fun_summary) : fun_summary :=
  if in_cycle then mkFunSummary fm_empty deps_bot else body_sum.

Theorem refute_buggy_from_recursion_empty :
  ~ (forall body_sum y,
       z_mem y (deps_to_zone (fs_ret body_sum)) = true ->
       z_mem y (deps_to_zone (fs_ret (from_recursive_summary_upstream true body_sum))) = true).
Proof.
  intro Hspec.
  specialize (Hspec (mkFunSummary FM_Top (deps_direct [2])) 2 eq_refl).
  simpl in Hspec. discriminate.
Qed.

Theorem fixed_from_recursion_satisfies_spec :
  forall body_sum,
    fs_mem (from_recursive_summary true body_sum) = FM_Top /\
    fs_ret (from_recursive_summary true body_sum) = fs_ret body_sum.
Proof.
  intro body_sum. split; reflexivity.
Qed.

(** ** FPS-04 (#314): Strong updates ignore [volatile] qualification
       ([from_compute.ml:293-305], [pdg/build.ml:590-612]).
    WITNESS stem=volatile class=bug lines=plugins/from/src/from_compute.ml:293-305 diff=FPS-04
*)

Definition fm_bind_upstream (exact : bool) (fm : from_mem) (x : loc) (d : deps) : from_mem :=
  match fm with
  | FM_Map m =>
      if exact then FM_Map (assoc_set m x (AssignedFrom d))
      else FM_Map (assoc_set m x (dou_join (assoc_find m x) (MaybeAssignedFrom d)))
  | _ => fm
  end.

Theorem refute_buggy_volatile_strong_update :
  ~ (forall is_vol x m_bug,
       is_vol x = true ->
       fm_bind_upstream true fm_empty x deps_bot = FM_Map m_bug ->
       z_mem x (dou_zone_for x (assoc_find m_bug x)) = true).
Proof.
  intro Hspec.
  specialize (Hspec (fun l => Z.eqb l 1) 1 [(1, AssignedFrom deps_bot)] eq_refl eq_refl).
  simpl in Hspec. discriminate.
Qed.

Theorem fixed_volatile_update_satisfies_spec :
  forall is_vol exact fm x d m_fix,
    is_vol x = true ->
    fm_bind is_vol exact fm [x] d = FM_Map m_fix ->
    z_mem x (dou_zone_for x (assoc_find m_fix x)) = true /\
    z_mem x (fm_dep_zone is_vol m_fix x) = true.
Proof.
  intros is_vol exact fm x d m_fix Hvol Hbind.
  destruct fm as [| | m]; try (simpl in Hbind; discriminate).
  simpl in Hbind. injection Hbind as <-.
  unfold assoc_bind_one. rewrite Hvol, andb_false_r.
  rewrite assoc_find_set_eq.
  split.
  - rewrite dou_zone_for_join.
    unfold dou_zone_for, dou_deps_for.
    rewrite z_mem_deps_to_zone_join.
    unfold deps_to_zone, deps_direct. simpl.
    rewrite z_mem_union. simpl. rewrite Z.eqb_refl, orb_true_r, orb_true_r. reflexivity.
  - apply fm_dep_zone_vol_contains_self. exact Hvol.
Qed.

(** ** FPS-05 (#315): [-calldeps] merges indirect calls per callsite (leaking
       dead callee formals) & checks global reachability ([callwise.ml:74-113]).
    WITNESS stem=callwise class=bug lines=plugins/from/src/callwise.ml:74-113 diff=FPS-05
*)

Definition callwise_indirect_merge_upstream
    (callees : list (list (loc * deps) * deps)) : deps :=
  let joined := fold_right (fun p acc => deps_join (snd p) acc) deps_bot callees in
  fold_right (fun p acc => deps_join (substitute_formals_deps (fst p) joined) acc) deps_bot callees.

Definition callwise_return_summary_upstream
    (global_ret_reachable : bool) (_call_ret_reachable : bool)
    (fm : from_mem) (ret_d : deps) : fun_summary :=
  if global_ret_reachable then mkFunSummary fm ret_d
  else mkFunSummary FM_Bottom deps_bot.

Theorem refute_buggy_callwise_indirect_nonterm :
  ~ ((forall p1 q2 a b,
        p1 <> q2 -> p1 <> a -> p1 <> b -> q2 <> a -> q2 <> b ->
        let callees := [([(p1, deps_direct [a])], deps_direct [p1]);
                        ([(q2, deps_direct [b])], deps_direct [q2])] in
        z_mem p1 (deps_to_zone (callwise_indirect_merge_upstream callees)) = false) \/
     (forall global_r fm ret_d,
        fs_mem (callwise_return_summary_upstream global_r false fm ret_d) = FM_Bottom)).
Proof.
  intros [Hleak | Hret].
  - specialize (Hleak 101 102 1 2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
    simpl in Hleak. discriminate.
  - specialize (Hret true fm_empty deps_bot). simpl in Hret. discriminate.
Qed.

Theorem fixed_callwise_satisfies_spec :
  (forall callees f_loc,
     (forall binds ret_d, In (binds, ret_d) callees ->
        (forall x da, In (x, da) binds -> z_mem f_loc (deps_to_zone da) = false) /\
        (z_mem f_loc (deps_to_zone ret_d) = true ->
         exists da, In (f_loc, da) binds)) ->
     z_mem f_loc (deps_to_zone (callwise_indirect_merge callees)) = false) /\
  (forall fm ret_d,
     fs_mem (callwise_return_summary false fm ret_d) = FM_Bottom).
Proof.
  split; [exact callwise_indirect_no_formal_leak | exact callwise_nonterm_is_bottom].
Qed.

(** ** FPS-06 (#316): Asymmetric [PdgPostdom.preds] on nested loops drops [if(cond)]
       ctrl-dpd, causing [-slice-return] to miscompile [f(1,1,1)] ([ctrlDpds.ml:218-227]).
    WITNESS stem=pdg_nested_loop_postdom class=bug lines=plugins/pdg/src/ctrlDpds.ml:207-227 diff=FPS-06
*)

Definition cfg_preds_upstream (is_loop : node_id -> bool) (back_edges : node_id -> node_set)
    (g : cfg) (v : node_id) : node_set :=
  if is_loop v then back_edges v else cfg_preds g v.

Theorem refute_buggy_pdg_nested_loop_postdom :
  ~ (forall is_loop back_edges g u v,
       In v (cfg_succs g u) ->
       In u (cfg_preds_upstream is_loop back_edges g v)).
Proof.
  intro Hspec.
  set (n_if := 1 : node_id). set (n_inner := 2 : node_id).
  set (n_else := 3 : node_id). set (n_ret := 4 : node_id).
  set (g := mkCfg [n_if; n_inner; n_else; n_ret] n_ret
                  [(n_if, n_inner); (n_if, n_else); (n_inner, n_inner);
                   (n_inner, n_ret); (n_else, n_ret)]).
  set (is_loop := fun u => Z.eqb u n_inner).
  set (back_edges := fun u => if Z.eqb u n_inner then [n_inner] else []).
  specialize (Hspec is_loop back_edges g n_if n_inner ltac:(left; reflexivity)).
  simpl in Hspec. destruct Hspec as [Hc | []]; discriminate.
Qed.

Theorem fixed_pdg_nested_loop_postdom_satisfies_spec :
  (forall g u v, In v (cfg_succs g u) <-> In u (cfg_preds g v)) /\
  (forall g pm a w q,
     In w (cfg_succs g a) ->
     z_mem q (pdom_get pm (cfg_nodes g) w) = true ->
     z_mem q (pdom_get pm (cfg_nodes g) a) = false ->
     z_mem q (ctrl_dpd_of g pm a) = true).
Proof.
  split; [exact cfg_succs_preds_sym | exact pdg_ctrl_sound].
Qed.

(** ** FPS-07 (#317): PDG [process_init] ignores implicit zero-initializers in
       partial array [CompoundInit] ([pdg/build.ml:836-843]).
    WITNESS stem=pdg_partial_array_init class=bug lines=plugins/pdg/src/build.ml:836-843 diff=FPS-07
*)

Fixpoint pdg_init_upstream
    (is_vol : loc -> bool) (w : node_id) (base : loc)
    (explicit_indices : list nat) (st : pdg_state) : pdg_state :=
  match explicit_indices with
  | [] => st
  | idx :: tl =>
      pdg_init_upstream is_vol w base tl
        (pdg_state_write_one is_vol true w (base + Z.of_nat idx) st)
  end.

Theorem refute_buggy_pdg_partial_array_init :
  ~ (forall w base idx len m_bug u_bug,
       (idx < len)%nat ->
       pdg_init_upstream no_vol w base [0%nat] (PS_State [] []) = PS_State m_bug u_bug ->
       z_mem w (li_find m_bug (base + Z.of_nat idx)) = true).
Proof.
  intro Hspec.
  specialize (Hspec 5 10 1%nat 2%nat [(10, [5])] [10] ltac:(lia) eq_refl).
  simpl in Hspec. discriminate.
Qed.

Theorem fixed_pdg_partial_array_init_satisfies_spec :
  forall is_vol w base len m u x,
    z_mem x (z_range base len) = true ->
    exists m' u',
      pdg_state_write_range is_vol w base len (PS_State m u) = PS_State m' u' /\
      z_mem w (li_find m' x) = true.
Proof. exact pdg_partial_array_init_covers_all. Qed.

(** ** FPS-08 (#318): Indirect-call [CallCtrl] drops [func_dpds] and [VarDecl]
       ([pdg/build.ml:680-688]).
    WITNESS stem=pdg_indirect_call_ctrl class=bug lines=plugins/pdg/src/build.ml:680-688 diff=FPS-08
*)

Definition pdg_build_call_ctrl_edges_upstream
    (_call_ctrl : node_id) (_func_dpds : node_set) (_func_decl : node_set) : list pdg_edge :=
  [].

Theorem refute_buggy_pdg_indirect_call_ctrl :
  ~ (forall call_ctrl f_dpd f_decl,
       exists e, In e (pdg_build_call_ctrl_edges_upstream call_ctrl [f_dpd] [f_decl]) /\
                 pe_src e = f_decl).
Proof.
  intro Hspec.
  destruct (Hspec 10 7 4) as [e [Hin _]]. exact Hin.
Qed.

Theorem fixed_pdg_indirect_call_ctrl_satisfies_spec :
  forall call_ctrl func_dpds func_decl n,
    (In n func_dpds \/ In n func_decl) ->
    exists e,
      In e (pdg_build_call_ctrl_edges call_ctrl func_dpds func_decl) /\
      pe_src e = n /\ pe_dst e = call_ctrl.
Proof. exact pdg_data_addr_sound. Qed.

(** ** FPS-09 (#319): Spec-only [finalize_pdg] resolves [\result] in post-[assigns]
       [new_state] instead of pre-state ([pdg/build.ml:571-576]).
    WITNESS stem=pdg_spec_ret class=bug lines=plugins/pdg/src/build.ml:545-579 diff=FPS-09
*)

Definition pdg_spec_ret_deps_upstream (_pre_state post_state : pdg_state) (ret_zone : zone) : node_set * zone :=
  match post_state with
  | PS_State m u =>
      let nodes := fold_right (fun x acc => z_union (li_find m x) acc) z_empty ret_zone in
      let undef := z_diff ret_zone u in
      (nodes, undef)
  | _ => ([], ret_zone)
  end.

Theorem refute_buggy_pdg_spec_ret_poststate :
  ~ (forall g n_out,
       let pre_st := PS_State [] [] in
       let post_st := pdg_state_write_one no_vol true n_out g pre_st in
       z_mem g (snd (pdg_spec_ret_deps_upstream pre_st post_st [g])) = true).
Proof.
  intro Hspec.
  specialize (Hspec 1 4). simpl in Hspec. discriminate.
Qed.

Theorem fixed_pdg_spec_ret_satisfies_spec :
  forall m_pre u_pre post_st g,
    z_mem g u_pre = false ->
    z_mem g (snd (pdg_spec_ret_deps (PS_State m_pre u_pre) post_st [g])) = true.
Proof. exact pdg_spec_ret_uses_pre_state. Qed.

(** ** FPS-10 (#320): [Sets.find_location_nodes_at_stmt ~before:false] reads entry
       [stmt.succs] on [Block], missing writes inside the block ([pdg/sets.ml:128-137]).
    WITNESS stem=pdg_block_after_state class=bug lines=plugins/pdg/src/sets.ml:128-137 diff=FPS-10
*)

Definition pdg_nodes_at_stmt_upstream
    (_before : bool) (pre_state : pdg_state) (_exit_states : list pdg_state) (x : loc) : node_set :=
  match pre_state with PS_State m _ => li_find m x | _ => [] end.

Theorem refute_buggy_pdg_block_after_state :
  ~ (forall pre_st exit_st m_ex u_ex x w,
       exit_st = PS_State m_ex u_ex ->
       z_mem w (li_find m_ex x) = true ->
       z_mem w (pdg_nodes_at_stmt_upstream false pre_st [exit_st] x) = true).
Proof.
  intro Hspec.
  specialize (Hspec (PS_State [(1, [2])] [1]) (PS_State [(1, [5])] [1])
                    [(1, [5])] [1] 1 5 eq_refl eq_refl).
  simpl in Hspec. discriminate.
Qed.

Theorem fixed_pdg_block_after_state_satisfies_spec :
  forall pre_st m_exit u_exit x w,
    z_mem w (li_find m_exit x) = true ->
    z_mem w (pdg_nodes_at_stmt false pre_st [PS_State m_exit u_exit] x) = true.
Proof. exact pdg_block_after_sees_body_write. Qed.

(** ** FPS-11 (#321): [PdgIndex.Signature.merge] crashes ([None]) when
       [implicit_inputs <> []] ([pdg/pdg_types/pdgIndex.ml:246-256]).
    WITNESS stem=pdg_signature_merge class=bug lines=plugins/pdg/src/pdg_types/pdgIndex.ml:246-256 diff=FPS-11
*)

Definition pdg_sig_merge_upstream {A : Type} (comb : A -> A -> A)
    (s1 s2 : pdg_sig A) : option (pdg_sig A) :=
  match ps_implicit_inputs A s1, ps_implicit_inputs A s2 with
  | [], [] => Some (pdg_sig_merge comb s1 s2)
  | _, _ => None
  end.

Theorem refute_buggy_pdg_signature_merge :
  ~ (forall s1 s2 : pdg_sig bool, pdg_sig_merge_upstream orb s1 s2 <> None).
Proof.
  intro Hspec.
  apply (Hspec (mkPdgSig bool [] [] [([1], true)]) (mkPdgSig bool [] [] [])).
  reflexivity.
Qed.

Theorem fixed_pdg_signature_merge_satisfies_spec :
  forall (A : Type) (comb : A -> A -> A) (s1 s2 : pdg_sig A) z a,
    In (z, a) (ps_implicit_inputs A s1) ->
    exists z' a',
      In (z', a') (ps_implicit_inputs A (pdg_sig_merge comb s1 s2)) /\
      z_eqb z' z = true.
Proof. exact pdg_sig_merge_preserves_implicit. Qed.

(** ** FPS-12 (#322): Sparecode mutates signatures of address-taken, extern,
       and [main] functions ([sparecode/transform.ml:34-36, 119-148]).
    WITNESS stem=sparecode_sig class=bug lines=plugins/sparecode/src/transform.ml:34-36,119-148 diff=FPS-12
*)

Definition prune_call_params_upstream
    (_fl : fun_sig_flags) (used_flags : list bool) (args : list Z) : list Z :=
  map snd (filter fst (combine used_flags args)).

Theorem refute_buggy_sparecode_sig_mutation :
  ~ (forall fl used_flags args,
       can_prune_params fl = false ->
       prune_call_params_upstream fl used_flags args = args).
Proof.
  intro Hspec.
  specialize (Hspec (mkFunSigFlags true false false false) [true; false] [10; 20] eq_refl).
  simpl in Hspec. discriminate.
Qed.

Theorem fixed_sparecode_sig_preservation_satisfies_spec :
  forall fl used_flags args,
    can_prune_params fl = false ->
    prune_call_params fl used_flags args = args.
Proof.
  intros fl used_flags args Hno. unfold prune_call_params. rewrite Hno. reflexivity.
Qed.

(** ** FPS-13 (#323): Sparecode ignores [-sparecode-no-annot], [-eva-use-spec],
       and deletes non-terminating [while(1)] ([sparecode/transform.ml:69-76, 136-148]).
    WITNESS stem=sparecode class=bug lines=plugins/sparecode/src/transform.ml:69-76,136-148 diff=FPS-13
*)

Definition sparecode_annot_visible_upstream
    (_sparecode_annot : bool) (stmt_reachable : bool) (_deps_marked : bool) : bool :=
  stmt_reachable.

Theorem refute_buggy_sparecode_annot_spec_nonterm :
  ~ (forall r dm, sparecode_annot_visible_upstream false r dm = false).
Proof.
  intro Hspec.
  specialize (Hspec true false). simpl in Hspec. discriminate.
Qed.

Theorem fixed_sparecode_preservation_satisfies_spec :
  forall r dm, sparecode_annot_visible false r dm = false /\
               sparecode_annot_visible true r false = false.
Proof. intros [] []; split; reflexivity. Qed.

(** ** FPS-14 (#324): Slicing [apply_change_call] filters [InImpl] via C-only
       [Inout], dropping ACSL-only globals ([slicing/fct_slice.ml:410-419, 1293-1305]).
    WITNESS stem=slicing class=bug lines=plugins/slicing/src/fct_slice.ml:410-419,1293-1305 diff=FPS-14
*)

Definition slicing_propagate_inimpl_upstream
    (callee_inimpl_c _callee_inimpl_acsl : zone) : zone :=
  callee_inimpl_c.

Theorem refute_buggy_slicing_acsl_inimpl :
  ~ (forall c_in acsl_in g,
       z_mem g acsl_in = true ->
       z_mem g (slicing_propagate_inimpl_upstream c_in acsl_in) = true).
Proof.
  intro Hspec.
  specialize (Hspec [] [1] 1 eq_refl). simpl in Hspec. discriminate.
Qed.

Theorem fixed_slicing_inimpl_satisfies_spec :
  forall c_in acsl_in g,
    z_mem g acsl_in = true ->
    z_mem g (slicing_propagate_inimpl c_in acsl_in) = true.
Proof.
  intros c_in acsl_in g Hg. unfold slicing_propagate_inimpl.
  rewrite z_mem_union, Hg, orb_true_r. reflexivity.
Qed.

(** ** FPS-15 (#325): Slicing [-slice-rd] misses [Return], [fun_postcond_visible]
       keeps false [\forall] on [NoDataInfo], and [Mark.is_data]/[is_addr] swapped
       ([slicingCmds.ml:91-115], [slicingTransform.ml:262-318], [api.ml:93-94]).
    WITNESS stem=slicing_rd_postcond_api class=bug lines=plugins/slicing/src/slicingCmds.ml:91-115,slicingTransform.ml:262-318,api.ml:93-94 diff=FPS-15
*)

Definition slice_rd_zone_upstream (sk : rw_stmt_kind) : zone :=
  match sk with
  | RW_Assign rd _ => rd
  | RW_Return _ | RW_Other => z_empty
  end.

Definition postcond_visible_upstream (data_nodes : option node_set) (is_marked : node_id -> bool) : bool :=
  match data_nodes with
  | None => true
  | Some ns => forallb is_marked ns
  end.

Definition mark_is_data_upstream (m : slice_mark) : bool := mark_is_addr m.
Definition mark_is_addr_upstream (m : slice_mark) : bool := mark_is_data m.

Theorem refute_buggy_slicing_rd_postcond_api :
  ~ ((forall x, z_mem x (slice_rd_zone_upstream (RW_Return (Some [x]))) = true) \/
     (forall is_m, postcond_visible_upstream None is_m = false) \/
     (forall a d c, mark_is_data_upstream (mark_make a d c) = d /\
                    mark_is_addr_upstream (mark_make a d c) = a)).
Proof.
  intros [Hrd | [Hpc | Hmk]].
  - specialize (Hrd 1). simpl in Hrd. discriminate.
  - specialize (Hpc (fun _ => false)). simpl in Hpc. discriminate.
  - destruct (Hmk false true false) as [Hd _]. simpl in Hd. discriminate.
Qed.

Theorem fixed_slicing_rd_postcond_api_satisfies_spec :
  forall x is_m a d c,
    z_mem x (slice_rd_zone (RW_Return (Some [x]))) = true /\
    postcond_visible None is_m = false /\
    mark_is_data (mark_make a d c) = d /\
    mark_is_addr (mark_make a d c) = a.
Proof.
  intros x is_m a d c.
  destruct (mark_make_predicates a d c) as [Ha [Hd _]].
  split; [simpl; rewrite Z.eqb_refl; reflexivity
        | split; [reflexivity
        | split; [exact Hd | exact Ha]]].
Qed.

(** ** FPS-16 (#326): Impact [filter] unconditionally drops callee [InCtrl]
       ([impact/compute_impact.ml:168-172, 310-339]).
    WITNESS stem=impact_callee_ctrl class=bug lines=plugins/impact/src/compute_impact.ml:168-172,310-339 diff=FPS-16
*)

Definition impact_filter_upstream (k : impact_node_kind) (z : zone) : bool :=
  match z with
  | [] => false
  | _ :: _ =>
      match k with
      | INK_InCtrl _ => false
      | _ => true
      end
  end.

Theorem refute_buggy_impact_callee_ctrl :
  ~ (forall fid z, z <> [] -> impact_filter_upstream (INK_InCtrl fid) z = true).
Proof.
  intro Hspec.
  specialize (Hspec 2 [1] ltac:(discriminate)). simpl in Hspec. discriminate.
Qed.

Theorem fixed_impact_callee_ctrl_satisfies_spec :
  forall fid z, z <> [] -> impact_filter (INK_InCtrl fid) z = true.
Proof. exact impact_enters_callee_ctrl. Qed.

(** ** FPS-17 (#327): Impact misses downward [InImpl] without [SigCallKey] and
       filters [InImpl] by [over_inputs_if_termination] ([compute_impact.ml:294-366],
       [pdg_aux.ml:153-168]).
    WITNESS stem=impact_implicit_down class=bug lines=plugins/impact/src/compute_impact.ml:294-366,pdg_aux.ml:153-168 diff=FPS-17
*)

Definition impact_downward_inimpl_upstream
    (has_impacted_call_key : bool) (imp_z : zone) (over_inputs_if_term : zone) : zone :=
  if has_impacted_call_key then z_inter imp_z over_inputs_if_term else z_empty.

Theorem refute_buggy_impact_implicit_down :
  ~ (forall has_key imp_z over_in g,
       z_mem g imp_z = true ->
       z_mem g over_in = true ->
       z_mem g (impact_downward_inimpl_upstream has_key imp_z over_in) = true).
Proof.
  intro Hspec.
  specialize (Hspec false [1] [1] 1 eq_refl eq_refl). simpl in Hspec. discriminate.
Qed.

Theorem fixed_impact_implicit_down_satisfies_spec :
  forall imp_z over_in g,
    z_mem g imp_z = true -> z_mem g over_in = true ->
    z_mem g (impact_downward_inimpl imp_z over_in) = true.
Proof. exact impact_downward_inimpl_sound. Qed.

(** ** FPS-18 (#328): Impact [add_to_do_aux] overwrites [cur.zone] instead of
       joining, and [all_call_out_nodes] crashes ([None]) on non-terminating
       callee ([compute_impact.ml:202-215], [pdg_aux.ml:180-198]).
    WITNESS stem=impact_zone class=bug lines=plugins/impact/src/compute_impact.ml:202-215,pdg_aux.ml:180-198 diff=FPS-18
*)

Definition impact_add_todo_upstream (tm : todo_map) (n : node_id) (init : bool) (z : zone) : todo_map :=
  todo_set tm n (mkTodoEntry init z).

Definition impact_call_out_upstream (callee_last_state : option pdg_state) (out_z : zone) : option node_set :=
  match callee_last_state with
  | None => None
  | Some _ => Some (impact_call_out_safe callee_last_state out_z)
  end.

Theorem refute_buggy_impact_zone_overwrite :
  ~ ((forall tm n init z1 z2 x,
        z_mem x z1 = true ->
        let tm1 := impact_add_todo_upstream tm n init z1 in
        let tm2 := impact_add_todo_upstream tm1 n init z2 in
        exists e, todo_find tm2 n = Some e /\ z_mem x (te_zone e) = true) \/
     (forall st z, impact_call_out_upstream st z <> None)).
Proof.
  intros [Hz | Hco].
  - destruct (Hz [] 20 false [1] [2] 1 eq_refl) as [e [Hf Hm]].
    simpl in Hf. injection Hf as <-. simpl in Hm. discriminate.
  - apply (Hco None [1]). reflexivity.
Qed.

Theorem fixed_impact_zone_join_satisfies_spec :
  (forall tm n i1 i2 z1 z2 x,
     todo_find tm n = Some (mkTodoEntry i1 z1) ->
     (z_mem x z1 = true \/ z_mem x z2 = true) ->
     exists e',
       todo_find (impact_add_todo tm n i2 z2) n = Some e' /\
       z_mem x (te_zone e') = true /\ te_init e' = i1 && i2) /\
  (forall out_z, impact_call_out_safe None out_z = []).
Proof.
  split; [exact impact_add_todo_preserves_zones | exact impact_call_out_nonterm_safe].
Qed.

(** ** FPS-19 (#329): Scope [Datascope] ([-eva-remove-redundant-alarms]) ignores
       [AAssert] behavior guards and inline [Asm] outputs, proving FALSE
       assertions Valid ([scope/datascope.ml:112, 467-485]).
    WITNESS stem=datascope_rm_asserts class=bug lines=plugins/scope/src/datascope.ml:112,467-485 diff=FPS-19
*)

Fixpoint ds_stmt_modifies_upstream (st : stmt) (z : zone) : bool :=
  match st with
  | SAsm _ _ => false
  | SSeq s1 s2 => ds_stmt_modifies_upstream s1 z || ds_stmt_modifies_upstream s2 z
  | SIf _ s1 s2 => ds_stmt_modifies_upstream s1 z || ds_stmt_modifies_upstream s2 z
  | SWhile _ body => ds_stmt_modifies_upstream body z
  | _ => z_intersects (stmt_may_write st) z
  end.

Definition datascope_can_prove_assert_upstream
    (is_vol : loc -> bool) (mid : stmt)
    (_beh_src : option Z) (loc_src val_src : Z)
    (_beh_dst : option Z) (loc_dst val_dst : Z) : bool :=
  Z.eqb loc_src loc_dst &&
  Z.eqb val_src val_dst &&
  negb (is_vol loc_src) &&
  negb (ds_stmt_modifies_upstream mid (z_singleton loc_src)).

Theorem refute_buggy_datascope_rm_asserts :
  ~ ((forall beh_src l1 v1 beh_dst l2 v2 (beh_active : Z -> Prop) s s',
        datascope_can_prove_assert_upstream no_vol SSkip beh_src l1 v1 beh_dst l2 v2 = true ->
        exec_stmt 2 no_vol s s SSkip = Some s' ->
        (match beh_src with None => True | Some b => beh_active b end -> s l1 = v1) ->
        (match beh_dst with None => True | Some b => beh_active b end -> s' l2 = v2)) \/
     (forall mid l1 v1 l2 v2 s s',
        datascope_can_prove_assert_upstream no_vol mid None l1 v1 None l2 v2 = true ->
        exec_stmt 2 no_vol s s mid = Some s' ->
        s l1 = v1 ->
        s' l2 = v2)).
Proof.
  intros [Hbeh | Hasm].
  - set (s0 := fun _ : loc => 0 : Z).
    assert (Heq : s0 1 = 5).
    { exact (Hbeh (Some 1) 1 5 None 1 5 (fun _ => False) s0 s0
                  eq_refl eq_refl (fun Hf => False_ind _ Hf) I). }
    simpl in Heq. discriminate Heq.
  - set (x := 1 : loc).
    set (s_asm := fun _ : loc => 1 : Z).
    destruct (exec_stmt 2 no_vol s_asm s_asm (SAsm [x] (-2))) as [s' |] eqn:He;
      try (simpl in He; discriminate).
    assert (Heq : s' x = 1).
    { exact (Hasm (SAsm [x] (-2)) x 1 x 1 s_asm s' eq_refl He eq_refl). }
    simpl in He. injection He as <-. simpl in Heq. discriminate Heq.
Qed.

Theorem fixed_datascope_rm_asserts_satisfies_spec :
  forall fuel is_vol env mid beh_src l1 v1 beh_dst l2 v2 (beh_active : Z -> Prop) s s',
    stmt_wf is_vol env mid ->
    datascope_can_prove_assert is_vol mid beh_src l1 v1 beh_dst l2 v2 = true ->
    exec_stmt fuel is_vol env s mid = Some s' ->
    (match beh_src with None => True | Some b => beh_active b end -> s l1 = v1) ->
    (match beh_dst with None => True | Some b => beh_active b end -> s' l2 = v2).
Proof. exact datascope_rm_asserts_sound. Qed.

(** ** FPS-20 (#330): Scope [BackwardScope] swallows [Modif] on non-[Instr],
       [Zones] drops defs in [CompoundInit]/calls/loops & hangs on loop swap,
       and [Defs] diverges on recursion ([datascope.ml:193,220-222],
       [zones.ml:135-139,201-202,222], [defs.ml:48-124]).
    WITNESS stem=scope_bw_zones_defs class=bug lines=plugins/scope/src/datascope.ml:193-222,zones.ml:135-222,defs.ml:48-124 diff=FPS-20
*)

Definition ds_bw_transfer_upstream (is_instr : bool) (modif : bool) (st : ds_state) : ds_state :=
  if is_instr then ds_transfer modif st else st.

Fixpoint zones_compound_init_bw_upstream
    (base : loc) (orig_data : zone) (inits : list (nat * expr)) (acc : zone) : zone :=
  match inits with
  | [] => acc
  | (idx, e) :: tl =>
      let elem := base + Z.of_nat idx in
      let next := if z_mem elem orig_data
                  then z_union (z_diff orig_data (z_singleton elem)) (expr_all_deps e)
                  else orig_data in
      zones_compound_init_bw_upstream base orig_data tl next
  end.

Definition zones_process_one_call_upstream
    (data : zone) (ret_dst : option loc) (ret_dpds : zone)
    (apply_froms_mem : zone -> zone) : zone :=
  let d1 :=
    match ret_dst with
    | None => data
    | Some lv => if z_mem lv data then z_union (z_diff data (z_singleton lv)) ret_dpds else data
    end in
  apply_froms_mem d1.

Definition zones_combine_upstream (old new_ : zone) : option zone :=
  if z_eqb new_ old then None else Some new_.

Theorem refute_buggy_scope_bw_zones_defs :
  ~ ((forall is_instr,
        ds_join (ds_bw_transfer_upstream true true (ds_bw_transfer_upstream is_instr false DS_Start))
                (ds_bw_transfer_upstream is_instr false DS_Start) = DS_Modif) \/
     (forall x a0,
        z_mem x (zones_compound_init_bw_upstream a0 [a0] [(0%nat, EVar x); (1%nat, EConst 0)] [a0]) = true) \/
     (forall g r,
        z_mem g (zones_process_one_call_upstream [r] (Some r) [g] (fun z => z_diff z [g])) = true) \/
     (forall old new_ res,
        zones_combine_upstream old new_ = Some res -> z_subset old res = true)).
Proof.
  intros [Hbw | [Hci | [Hcl | Hcb]]].
  - specialize (Hbw false). simpl in Hbw. discriminate.
  - specialize (Hci 1 10). simpl in Hci. discriminate.
  - specialize (Hcl 2 3). simpl in Hcl. discriminate.
  - specialize (Hcb [1] [2] [2] eq_refl). simpl in Hcb. discriminate.
Qed.

Theorem fixed_scope_bw_zones_defs_satisfies_spec :
  (forall modif_ret modif_branch,
     let after_ret := ds_transfer modif_ret DS_Start in
     let after_if := ds_join (ds_transfer modif_branch after_ret) after_ret in
     modif_branch = true -> after_if = DS_Modif) /\
  (forall base e0 e1 data ret_dst ret_dpds apply_mem old new_,
     (forall x,
        z_mem x (expr_all_deps e0) = true ->
        z_mem x (zones_compound_init_bw base [(0%nat, e0); (1%nat, e1)] [base]) = true) /\
     (forall g lv,
        ret_dst = Some lv ->
        z_mem lv data = true ->
        z_mem g ret_dpds = true ->
        z_mem g (zones_process_one_call data ret_dst ret_dpds apply_mem) = true) /\
     (forall z' x,
        zones_combine_stmt_data old new_ = Some z' ->
        z_mem x old = true \/ z_mem x new_ = true ->
        z_mem x z' = true)) /\
  (forall cg fuel visited f z d_here undef_here,
     cgd_intra_defs cg f z = (d_here, undef_here) ->
     z_mem f visited = false ->
     forall w,
       z_mem w d_here = true ->
       z_mem w (fst (defs_ascend_callers cg (S fuel) visited f z)) = true).
Proof.
  split; [exact bw_scope_no_modif_swallow | split; [exact zones_sound | exact defs_sound]].
Qed.
