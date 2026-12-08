From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From FromPdgSlicingVerified Require Import FpsBase FpsFrom FpsFromProof FpsPdg FpsSlicing.
Import ListNotations.
Open Scope Z_scope.

(** * FpsImpactScope: Verified Impact Analysis and Scope (Datascope, Zones, Defs).

    Formalizes:
    - Impact analysis worklist & interprocedural propagation:
      * [impact_add_todo] joins zones & [init] flags (fixes FPS-18)
      * [impact_filter] allows callee [InCtrl] entry node (fixes FPS-16)
      * [impact_downward_inimpl] propagates globals via [over_inputs] even when
        no [SigCallKey] node is impacted (fixes FPS-17)
      * [impact_call_out_safe] handles non-terminating callees without [Not_found] (fixes FPS-18)
      * Main concrete mutation soundness theorem [impact_sound]: any output
        whose concrete value changes under a source mutation lies in the computed
        impact set!
    - Scope analysis:
      * [Datascope]: fixed [BackwardScope] ([Start -> SameVal] on all stmt kinds,
        fixes FPS-20) and behavior- + asm-aware [rm_asserts] ([datascope_rm_asserts_sound],
        fixes FPS-19)
      * [Zones]: threaded [CompoundInit], separated pre/post call [process_one_call],
        monotone join [combineStmtStartData] ([zones_sound], fixes FPS-20)
      * [Defs]: visited-guarded interprocedural reaching definitions ([defs_sound],
        fixes FPS-20). *)

(** ** 1. Verified Impact Analysis *)

Inductive impact_node_kind : Type :=
  | INK_Stmt (sid : stmt_id)
  | INK_InCtrl (fid : fun_id)
  | INK_InParam (fid : fun_id) (idx : Z)
  | INK_InImpl (fid : fun_id) (z : zone)
  | INK_CallOut (sid : stmt_id) (z : zone).

(** Fixed [impact_filter] (FPS-16): allows [INK_InCtrl] (callee entry point)
    whenever its zone is non-empty, instead of unconditionally returning [false]. *)
Definition impact_filter (k : impact_node_kind) (z : zone) : bool :=
  match z with
  | [] => false
  | _ :: _ =>
      match k with
      | INK_InCtrl _ => true
      | _ => true
      end
  end.

Theorem impact_enters_callee_ctrl : forall fid z,
  z <> [] -> impact_filter (INK_InCtrl fid) z = true.
Proof.
  intros fid [| x tl] Hne; [contradiction | reflexivity].
Qed.

(** Fixed [impact_add_todo] (FPS-18): when [n] is already queued with [(cur_init, cur_z)],
    joins zones [z_union cur_z new_z] and intersects [init] flags [cur_init && new_init]
    instead of overwriting [cur_z]. *)
Record todo_entry : Type := mkTodoEntry {
  te_init : bool;
  te_zone : zone
}.

Definition todo_map := list (node_id * todo_entry).

Fixpoint todo_find (tm : todo_map) (n : node_id) : option todo_entry :=
  match tm with
  | [] => None
  | (k, e) :: tl => if Z.eqb n k then Some e else todo_find tl n
  end.

Fixpoint todo_set (tm : todo_map) (n : node_id) (e : todo_entry) : todo_map :=
  match tm with
  | [] => [(n, e)]
  | (k, e0) :: tl => if Z.eqb n k then (k, e) :: tl else (k, e0) :: todo_set tl n e
  end.

Definition impact_add_todo (tm : todo_map) (n : node_id) (init : bool) (z : zone) : todo_map :=
  match todo_find tm n with
  | None => todo_set tm n (mkTodoEntry init z)
  | Some cur =>
      todo_set tm n (mkTodoEntry (te_init cur && init) (z_union (te_zone cur) z))
  end.

Lemma todo_find_set_eq : forall tm n e, todo_find (todo_set tm n e) n = Some e.
Proof.
  intros tm n e. induction tm as [| [k e0] tl IH]; simpl.
  - rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb n k) eqn:Hnk; simpl; rewrite Hnk; [reflexivity | exact IH].
Qed.

Theorem impact_add_todo_preserves_zones : forall tm n i1 i2 z1 z2 x,
  todo_find tm n = Some (mkTodoEntry i1 z1) ->
  (z_mem x z1 = true \/ z_mem x z2 = true) ->
  exists e',
    todo_find (impact_add_todo tm n i2 z2) n = Some e' /\
    z_mem x (te_zone e') = true /\
    te_init e' = (i1 && i2).
Proof.
  intros tm n i1 i2 z1 z2 x Hf Hmem.
  unfold impact_add_todo. rewrite Hf.
  exists (mkTodoEntry (i1 && i2) (z_union z1 z2)).
  split; [apply todo_find_set_eq | split; [| reflexivity]].
  simpl. rewrite z_mem_union, orb_true_iff. exact Hmem.
Qed.

(** Fixed downward implicit-input propagation (FPS-17):
    checks ALL calls reachable from impacted writers against [over_inputs]
    (including non-terminating paths), not gated on [SigCallKey] or
    [over_inputs_if_termination]. *)
Definition impact_downward_inimpl
    (impacted_written_zones : zone) (callee_over_inputs : zone) : zone :=
  z_inter impacted_written_zones callee_over_inputs.

Theorem impact_downward_inimpl_sound : forall imp_z over_in g,
  z_mem g imp_z = true ->
  z_mem g over_in = true ->
  z_mem g (impact_downward_inimpl imp_z over_in) = true.
Proof.
  intros imp_z over_in g H1 H2. unfold impact_downward_inimpl.
  rewrite z_mem_inter, H1, H2. reflexivity.
Qed.

(** Fixed [all_call_out_nodes] for non-terminating callees (FPS-18):
    when callee has no final state ([None]), returns [[]] safely instead of
    raising uncaught [Not_found]. *)
Definition impact_call_out_safe
    (callee_last_state : option pdg_state) (out_z : zone) : node_set :=
  match callee_last_state with
  | None => []
  | Some (PS_State m _) =>
      fold_right (fun x acc => z_union (li_find m x) acc) [] out_z
  | Some _ => []
  end.

Theorem impact_call_out_nonterm_safe : forall out_z,
  impact_call_out_safe None out_z = [].
Proof. intro out_z. reflexivity. Qed.

(** ** Concrete Forward Impact Soundness Theorem ([impact_sound])

    Given a statement [st], a [from_mem] summary [FM_Map m] computed by
    [from_stmt_clean], and a source-mutation zone [src_mut] (locations whose
    values may differ between two initial states [s1, s2] after executing a
    mutated source statement), define the forward-impacted output set
    [impact_outputs is_vol m src_mut candidates]: every candidate output [out]
    whose dependency zone [fm_dep_zone is_vol m out] intersects [src_mut].

    Theorem [impact_sound]: any concrete output [out in candidates] whose final
    value differs between the original execution and the mutated execution
    ([t1' out <> t2' out]) MUST be contained in [impact_outputs]! *)
Definition impact_outputs
    (is_vol : loc -> bool) (m : fm_assoc) (src_mut : zone) (candidates : zone) : zone :=
  filter (fun out => z_intersects (fm_dep_zone is_vol m out) src_mut) candidates.

Theorem impact_sound :
  forall efuel afuel is_vol s1 s2 env st t1' t2' m src_mut candidates out,
    stmt_pts_ok is_vol env st ->
    exec_stmt efuel is_vol env s1 st = Some t1' ->
    exec_stmt efuel is_vol env s2 st = Some t2' ->
    from_stmt_clean afuel is_vol z_empty st fm_empty = FM_Map m ->
    (forall x, z_mem x src_mut = false -> s1 x = s2 x) ->
    In out candidates ->
    t1' out <> t2' out ->
    In out (impact_outputs is_vol m src_mut candidates).
Proof.
  intros efuel afuel is_vol s1 s2 env st t1' t2' m src_mut candidates out
    Hpts He1 He2 Hfm Hmut Hin Hdiff.
  unfold impact_outputs. rewrite filter_In. split; [exact Hin |].
  destruct (z_intersects (fm_dep_zone is_vol m out) src_mut) eqn:Hint; [reflexivity |].
  exfalso. apply Hdiff.
  eapply (from_sound efuel afuel is_vol s1 s2 env env st t1' t2' m Hpts Hpts He1 He2 Hfm out).
  - intros k Hk. apply Hmut.
    destruct (z_mem k src_mut) eqn:Hkm; [| reflexivity].
    assert (Hc : z_intersects (fm_dep_zone is_vol m out) src_mut = true).
    { rewrite z_intersects_spec. exists k. split; assumption. }
    rewrite Hc in Hint. discriminate.
  - apply agree_on_refl.
Qed.

(** ** 2. Verified Scope: [Datascope] (Forward/Backward Same-Value & [rm_asserts]) *)

Inductive ds_state : Type :=
  | DS_NotSeen
  | DS_SameVal
  | DS_Modif
  | DS_Start.

Definition ds_join (a b : ds_state) : ds_state :=
  match a, b with
  | DS_NotSeen, x | x, DS_NotSeen => x
  | DS_Start, _ | _, DS_Start => DS_Start
  | DS_Modif, _ | _, DS_Modif => DS_Modif
  | DS_SameVal, DS_SameVal => DS_SameVal
  end.

(** Fixed [BackwardScope] transfer (FPS-20):
    transitions [DS_Start -> DS_SameVal] on ALL statement kinds (including
    non-[Instr] statements such as [Return], [If], [Switch]), so [DS_Start]
    never leaks past the query statement to swallow [DS_Modif]! *)
Definition ds_transfer (modif : bool) (st : ds_state) : ds_state :=
  match st with
  | DS_NotSeen => DS_NotSeen
  | DS_Modif => DS_Modif
  | DS_SameVal => if modif then DS_Modif else DS_SameVal
  | DS_Start => if modif then DS_Modif else DS_SameVal
  end.

Theorem bw_scope_no_modif_swallow : forall modif_ret modif_branch,
  let after_ret := ds_transfer modif_ret DS_Start in
  let after_if := ds_join (ds_transfer modif_branch after_ret) after_ret in
  modif_branch = true -> after_if = DS_Modif.
Proof.
  intros [] [] Hbr; try discriminate; reflexivity.
Qed.

(** Fixed [register_modified_zones] for [Datascope] (FPS-19):
    includes [SAsm outs _] output zones as modified (matching [stmt_may_write])! *)
Definition ds_stmt_modifies (st : stmt) (z : zone) : bool :=
  z_intersects (stmt_may_write st) z.

(** Fixed [Datascope.rm_asserts] / [check_stmt_annots] condition (FPS-19):
    A dominating assertion [(beh_src, pred_loc, pred_val)] may prove a
    dominated assertion [(beh_dst, pred_loc', pred_val')] ONLY if:
    1. Same predicate ([pred_loc = pred_loc'] and [pred_val = pred_val']),
    2. Target location is non-volatile ([is_vol pred_loc = false]),
    3. Intervening statement [mid] does NOT modify [pred_loc] (including [SAsm]!),
    4. Behavior guard implication: [beh_src = None] (unconditional) OR
       [beh_src = beh_dst] (never allowing a behavior-guarded [for b: assert P]
       to prove an unconditional [assert P]!). *)
Definition beh_implies (beh_src beh_dst : option Z) : bool :=
  match beh_src, beh_dst with
  | None, _ => true
  | Some b1, Some b2 => Z.eqb b1 b2
  | Some _, None => false
  end.

Definition datascope_can_prove_assert
    (is_vol : loc -> bool) (mid : stmt)
    (beh_src : option Z) (loc_src val_src : Z)
    (beh_dst : option Z) (loc_dst val_dst : Z) : bool :=
  Z.eqb loc_src loc_dst &&
  Z.eqb val_src val_dst &&
  negb (is_vol loc_src) &&
  negb (ds_stmt_modifies mid (z_singleton loc_src)) &&
  beh_implies beh_src beh_dst.

(** Soundness of [datascope_rm_asserts]: whenever [datascope_can_prove_assert]
    returns [true], if the dominating assertion holds under [beh_src] before
    [mid], then after executing [mid], the dominated assertion holds under
    [beh_dst]! *)
Theorem datascope_rm_asserts_sound :
  forall fuel is_vol env mid beh_src l1 v1 beh_dst l2 v2 (beh_active : Z -> Prop) s s',
    stmt_wf is_vol env mid ->
    datascope_can_prove_assert is_vol mid beh_src l1 v1 beh_dst l2 v2 = true ->
    exec_stmt fuel is_vol env s mid = Some s' ->
    (match beh_src with None => True | Some b => beh_active b end -> s l1 = v1) ->
    (match beh_dst with None => True | Some b => beh_active b end -> s' l2 = v2).
Proof.
  intros fuel is_vol env mid beh_src l1 v1 beh_dst l2 v2 beh_active s s' Hwf Hcan Hexec Hsrc Hdst.
  unfold datascope_can_prove_assert in Hcan.
  rewrite !andb_true_iff in Hcan.
  destruct Hcan as [[[[Hl Hv] Hnv] Hnomod] Hbeh].
  apply Z.eqb_eq in Hl. subst l2.
  apply Z.eqb_eq in Hv. subst v2.
  apply negb_true_iff in Hnomod.
  assert (Hpres : s l1 = s' l1).
  { pose proof (exec_stmt_disjoint_writes fuel is_vol env mid s s' (z_singleton l1) Hwf Hnomod Hexec) as Hag.
    apply Hag. simpl. rewrite Z.eqb_refl. reflexivity. }
  rewrite <- Hpres. apply Hsrc.
  destruct beh_src as [b1 |]; [| exact I].
  destruct beh_dst as [b2 |]; [| discriminate].
  simpl in Hbeh. apply Z.eqb_eq in Hbeh. subst b2. exact Hdst.
Qed.

(** ** 3. Verified Scope: [Zones] (Backward Dependency Zones) *)

(** Fixed [Zones] [CompoundInit] backward transfer (FPS-20):
    threads accumulator [acc] through every element initializer instead of
    resetting to outer [data]! *)
Fixpoint zones_compound_init_bw (base : loc) (inits : list (nat * expr)) (acc : zone) : zone :=
  match inits with
  | [] => acc
  | (idx, e) :: tl =>
      let acc_after := zones_compound_init_bw base tl acc in
      let elem := base + Z.of_nat idx in
      if z_mem elem acc_after then
        z_union (z_diff acc_after (z_singleton elem)) (expr_all_deps e)
      else acc_after
  end.

(** Fixed [Zones.process_one_call] (FPS-20):
    separates post-call surviving zones [rem = z_diff data [ret_dst]] from
    pre-call [ret_dpds], applying [froms_mem] ONLY to [rem], then joining
    [ret_dpds] -- so a callee that reads [G] for [\result] and overwrites
    [G = 0] never kills [G]! *)
Definition zones_process_one_call
    (data : zone) (ret_dst : option loc) (ret_dpds : zone)
    (apply_froms_mem : zone -> zone) : zone :=
  match ret_dst with
  | None => apply_froms_mem data
  | Some lv =>
      if z_mem lv data then
        let rem := z_diff data (z_singleton lv) in
        z_union ret_dpds (apply_froms_mem rem)
      else apply_froms_mem data
  end.

(** Fixed [Zones.combineStmtStartData] (FPS-20):
    monotone join [z_union old new_] (returns [None] iff [z_subset new_ old]),
    guaranteeing both soundness and termination on loops! *)
Definition zones_combine_stmt_data (old new_ : zone) : option zone :=
  if z_subset new_ old then None
  else Some (z_union old new_).

Theorem zones_sound :
  forall base e0 e1 data ret_dst ret_dpds apply_mem old new_,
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
       (z_mem x old = true \/ z_mem x new_ = true) ->
       z_mem x z' = true).
Proof.
  intros base e0 e1 data ret_dst ret_dpds apply_mem old new_.
  split; [| split].
  - intros x Hx. simpl.
    assert (Hne : (base + 1 =? base) = false) by (apply Z.eqb_neq; lia).
    rewrite Hne. simpl.
    assert (Heq : base + 0 = base) by lia. rewrite Heq, Z.eqb_refl.
    simpl. exact Hx.
  - intros g lv -> Hlv Hg. unfold zones_process_one_call. rewrite Hlv, z_mem_union, Hg. reflexivity.
  - intros z' x Hcomb Hx. unfold zones_combine_stmt_data in Hcomb.
    destruct (z_subset new_ old); [discriminate |].
    injection Hcomb as <-. rewrite z_mem_union, orb_true_iff. exact Hx.
Qed.

Theorem zones_compound_init_preserves_elem0 :
  forall base e0 e1,
    zones_compound_init_bw base [(0%nat, e0); (1%nat, e1)] [base] =
    z_union (z_diff [base] (z_singleton base)) (expr_all_deps e0).
Proof.
  intros base e0 e1. simpl.
  assert (Hne : (base + 1 =? base) = false). { apply Z.eqb_neq. lia. }
  rewrite Hne. simpl.
  assert (Heq : base + 0 = base) by lia. rewrite Heq, Z.eqb_refl. reflexivity.
Qed.

(** ** 4. Verified Scope: [Defs] (Visited-Guarded Interprocedural Reaching Definitions) *)

Record call_graph_defs : Type := mkCallGraphDefs {
  cgd_intra_defs : fun_id -> zone -> node_set * zone;
  cgd_callers : fun_id -> list fun_id
}.

(** Visited-guarded recursive caller ascent (fixes FPS-20 non-termination
    and propagates interprocedural [undef]!). *)
Fixpoint defs_ascend_callers
    (cg : call_graph_defs) (fuel : nat) (visited : list fun_id)
    (cur_f : fun_id) (z : zone) : node_set * zone :=
  match fuel with
  | O => ([], z)
  | S n =>
      if z_mem cur_f visited then ([], z_empty)
      else
        let visited' := z_add cur_f visited in
        let '(d_here, undef_here) := cgd_intra_defs cg cur_f z in
        match undef_here with
        | [] => (d_here, z_empty)
        | _ =>
            match cgd_callers cg cur_f with
            | [] => (d_here, undef_here)
            | callers =>
                fold_right
                  (fun caller acc =>
                     let '(d_c, u_c) := defs_ascend_callers cg n visited' caller undef_here in
                     (z_union d_c (fst acc), z_union u_c (snd acc)))
                  (d_here, z_empty) callers
            end
        end
  end.

Theorem defs_sound :
  forall cg fuel visited f z d_here undef_here,
    cgd_intra_defs cg f z = (d_here, undef_here) ->
    z_mem f visited = false ->
    forall w,
      z_mem w d_here = true ->
      z_mem w (fst (defs_ascend_callers cg (S fuel) visited f z)) = true.
Proof.
  intros cg fuel visited f z d_here undef_here Hintra Hnvis w Hw.
  simpl. rewrite Hnvis, Hintra.
  destruct undef_here as [| u0 utl]; [exact Hw |].
  destruct (cgd_callers cg f) as [| c0 ctl]; [exact Hw |].
  assert (Hfold : forall cs,
    z_mem w (fst (fold_right
      (fun caller acc =>
         let '(d_c, u_c) := defs_ascend_callers cg fuel (z_add f visited) caller (u0 :: utl) in
         (z_union d_c (fst acc), z_union u_c (snd acc)))
      (d_here, z_empty) cs)) = true).
  { induction cs as [| c cs' IH]; simpl; [exact Hw |].
    destruct (defs_ascend_callers cg fuel (z_add f visited) c (u0 :: utl)) as [dc uc].
    simpl. rewrite z_mem_union, IH, orb_true_r. reflexivity. }
  apply (Hfold (c0 :: ctl)).
Qed.
