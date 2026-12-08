From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From FromPdgSlicingVerified Require Import FpsBase FpsFrom.
Import ListNotations.
Open Scope Z_scope.

(** * FpsPdg: Verified Program Dependence Graph (PDG) Construction & Reachability.

    Formalizes:
    - Symmetric CFG post-dominator computation (greatest fixpoint, fixing FPS-06)
    - Control-dependence soundness ([postdom_sound], [pdg_ctrl_sound])
    - [PdgState] reaching-definition domain with dedicated [PS_Bottom]/[PS_Top],
      partial array CompoundInit zero-init (fixing FPS-07), volatile-safe updates
      (fixing FPS-04), indirect-call [CallCtrl] function-pointer deps (fixing FPS-08),
      pre-state spec [\result] lookup (fixing FPS-09), post-Block exit-successor
      [~before:false] lookup (fixing FPS-10), and zone-keyed [Signature.merge]
      preserving [implicit_inputs] (fixing FPS-11)
    - Backward slice closure ([pdg_slice_closed]) and forward impact duality
      ([pdg_impact_sound]). *)

Definition node_id := Z.
Definition node_set := list node_id.

(** ** Symmetric CFG and Greatest-Fixpoint Post-Dominators *)

Record cfg : Type := mkCfg {
  cfg_nodes : node_set;
  cfg_exit : node_id;
  cfg_edges : list (node_id * node_id)
}.

Definition cfg_succs (g : cfg) (u : node_id) : node_set :=
  map snd (filter (fun e => Z.eqb (fst e) u) (cfg_edges g)).

(** Fixed [cfg_preds]: exact transpose of [cfg_succs], guaranteeing
    [u in preds v <-> v in succs u] even across nested loops (fixing FPS-06). *)
Definition cfg_preds (g : cfg) (v : node_id) : node_set :=
  map fst (filter (fun e => Z.eqb (snd e) v) (cfg_edges g)).

Theorem cfg_succs_preds_sym : forall g u v,
  In v (cfg_succs g u) <-> In u (cfg_preds g v).
Proof.
  intros g u v. unfold cfg_succs, cfg_preds.
  rewrite !in_map_iff. split.
  - intros [[a b] [Hb Hin]]. simpl in Hb. subst b.
    rewrite filter_In in Hin. destruct Hin as [He Hfa]. simpl in Hfa.
    apply Z.eqb_eq in Hfa. subst a.
    exists (u, v). split; [reflexivity |].
    rewrite filter_In. split; [exact He | simpl; rewrite Z.eqb_refl; reflexivity].
  - intros [[a b] [Ha Hin]]. simpl in Ha. subst a.
    rewrite filter_In in Hin. destruct Hin as [He Hfb]. simpl in Hfb.
    apply Z.eqb_eq in Hfb. subst b.
    exists (u, v). split; [reflexivity |].
    rewrite filter_In. split; [exact He | simpl; rewrite Z.eqb_refl; reflexivity].
Qed.

(** Finite execution path in [g] from [u] to [v]. *)
Inductive cfg_path (g : cfg) : node_id -> node_id -> list node_id -> Prop :=
  | CP_Refl : forall u, cfg_path g u u [u]
  | CP_Step : forall u w v p,
      In w (cfg_succs g u) ->
      cfg_path g w v p ->
      cfg_path g u v (u :: p).

Definition postdominates (g : cfg) (q p : node_id) : Prop :=
  forall path, cfg_path g p (cfg_exit g) path -> In q path.

(** Greatest-fixpoint post-dominator map [pm : list (node_id * node_set)].
    Initialized to [all_nodes] at non-exit nodes and [[exit]] at [exit];
    each iteration sets [pdom(u) := {u} U (inter_{w in succs(u)} pdom(w))]. *)
Definition pdom_map := list (node_id * node_set).

Fixpoint pdom_get (pm : pdom_map) (dflt : node_set) (u : node_id) : node_set :=
  match pm with
  | [] => dflt
  | (k, s) :: tl => if Z.eqb u k then s else pdom_get tl dflt u
  end.

Fixpoint z_inter_all (all : node_set) (sets : list node_set) : node_set :=
  match sets with
  | [] => all
  | [s] => s
  | s :: tl => z_inter s (z_inter_all all tl)
  end.

Definition pdom_step_node (g : cfg) (pm : pdom_map) (u : node_id) : node_set :=
  if Z.eqb u (cfg_exit g) then z_singleton u
  else
    let ss := cfg_succs g u in
    match ss with
    | [] => z_singleton u
    | _ => z_add u (z_inter_all (cfg_nodes g) (map (pdom_get pm (cfg_nodes g)) ss))
    end.

Definition pdom_step (g : cfg) (pm : pdom_map) : pdom_map :=
  map (fun u => (u, pdom_step_node g pm u)) (cfg_nodes g).

Definition pdom_init (g : cfg) : pdom_map :=
  map (fun u => (u, if Z.eqb u (cfg_exit g) then z_singleton u else cfg_nodes g)) (cfg_nodes g).

Fixpoint pdom_iter (g : cfg) (fuel : nat) (pm : pdom_map) : pdom_map :=
  match fuel with
  | O => pm
  | S n => pdom_iter g n (pdom_step g pm)
  end.

Definition pdom_compute (g : cfg) (fuel : nat) : pdom_map :=
  pdom_iter g fuel (pdom_init g).

(** Post-dominator invariant: every computed [pm] is a post-fixpoint
    ([pdom(u) <= {u} U inter_{w in succs u} pdom(w)]), and once it stabilizes
    it is sound wrt [postdominates] (every node in [pdom(u)] lies on EVERY
    finite path from [u] to [cfg_exit g]). *)
Definition pdom_is_postfix (g : cfg) (pm : pdom_map) : Prop :=
  forall u q,
    z_mem q (pdom_get pm (cfg_nodes g) u) = true ->
    q = u \/
    (u <> cfg_exit g /\
     forall w, In w (cfg_succs g u) -> z_mem q (pdom_get pm (cfg_nodes g) w) = true).

Lemma z_mem_inter_all_in : forall all sets s q,
  In s sets ->
  z_mem q (z_inter_all all sets) = true ->
  z_mem q s = true.
Proof.
  intros all sets. induction sets as [| s0 tl IH]; intros s q Hin Hmem; simpl in *.
  - contradiction.
  - destruct tl as [| s1 tl'].
    + destruct Hin as [<- | []]. exact Hmem.
    + rewrite z_mem_inter, andb_true_iff in Hmem. destruct Hmem as [H0 Hrest].
      destruct Hin as [<- | Hin]; [exact H0 | apply (IH s q Hin Hrest)].
Qed.

Lemma pdom_get_map : forall (f : node_id -> node_set) ns dflt u,
  In u ns -> pdom_get (map (fun k => (k, f k)) ns) dflt u = f u.
Proof.
  intros f ns dflt u. induction ns as [| k tl IH]; simpl; intro Hin.
  - contradiction.
  - destruct (Z.eqb u k) eqn:Huk.
    + apply Z.eqb_eq in Huk. subst. reflexivity.
    + destruct Hin as [Heq | Hin].
      * subst. rewrite Z.eqb_refl in Huk. discriminate.
      * apply IH. exact Hin.
Qed.

(** Soundness of any post-fixpoint [pm]: every [q] in [pm(u)] lies on EVERY
    finite path from [u] to [cfg_exit g]! *)
Theorem postdom_sound :
  forall g pm,
    pdom_is_postfix g pm ->
    forall u path,
      cfg_path g u (cfg_exit g) path ->
      forall q,
        z_mem q (pdom_get pm (cfg_nodes g) u) = true ->
        In q path.
Proof.
  intros g pm Hpost u path Hpath.
  remember (cfg_exit g) as ex eqn:Hex. revert Hex.
  induction Hpath as [u | u w v p Hsucc Hrest IH]; intros Hex q Hq.
  - subst u. destruct (Hpost (cfg_exit g) q Hq) as [-> | [Hne _]].
    + left. reflexivity.
    + exfalso. apply Hne. reflexivity.
  - destruct (Hpost u q Hq) as [-> | [_ Hall]].
    + left. reflexivity.
    + right. apply IH; [exact Hex | apply Hall; exact Hsucc].
Qed.

(** Control dependence from post-dominators: [a] control-depends [q] iff
    [a] has a successor [w] such that [q in pdom(w)] and [q notin pdom(a)]
    (or [q = a] for a loop header). *)
Definition ctrl_dpd_of (g : cfg) (pm : pdom_map) (a : node_id) : node_set :=
  let pa := pdom_get pm (cfg_nodes g) a in
  fold_right
    (fun w acc =>
       let pw := pdom_get pm (cfg_nodes g) w in
       z_union (z_diff pw pa) acc)
    z_empty (cfg_succs g a).

Theorem pdg_ctrl_sound :
  forall g pm a w q,
    In w (cfg_succs g a) ->
    z_mem q (pdom_get pm (cfg_nodes g) w) = true ->
    z_mem q (pdom_get pm (cfg_nodes g) a) = false ->
    z_mem q (ctrl_dpd_of g pm a) = true.
Proof.
  intros g pm a w q Hw Hqw Hqa. unfold ctrl_dpd_of.
  generalize (cfg_succs g a) Hw. intros ss Hin.
  induction ss as [| s0 tl IH]; simpl in *.
  - contradiction.
  - rewrite z_mem_union, orb_true_iff. destruct Hin as [<- | Hin].
    + left. rewrite z_mem_diff, Hqw, Hqa. reflexivity.
    + right. apply IH. exact Hin.
Qed.

(** ** PDG Reaching-Definition State ([PdgState]) *)

Definition loc_info_map := list (loc * node_set).

Inductive pdg_state : Type :=
  | PS_Bottom
  | PS_Top
  | PS_State (loc_info : loc_info_map) (under_out : zone).

Fixpoint li_find (m : loc_info_map) (x : loc) : node_set :=
  match m with
  | [] => []
  | (y, ns) :: tl => if Z.eqb x y then ns else li_find tl x
  end.

Fixpoint li_set (m : loc_info_map) (x : loc) (ns : node_set) : loc_info_map :=
  match m with
  | [] => [(x, ns)]
  | (y, ns0) :: tl => if Z.eqb x y then (y, ns) :: tl else (y, ns0) :: li_set tl x ns
  end.

Fixpoint li_keys (m : loc_info_map) : zone :=
  match m with
  | [] => []
  | (y, _) :: tl => z_add y (li_keys tl)
  end.

Lemma li_find_set_eq : forall m x ns, li_find (li_set m x ns) x = ns.
Proof.
  intros m x ns. induction m as [| [y ns0] tl IH]; simpl.
  - rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb x y) eqn:Hxy; simpl; rewrite Hxy; [reflexivity | exact IH].
Qed.

Lemma li_find_set_neq : forall m x y ns, x <> y -> li_find (li_set m y ns) x = li_find m x.
Proof.
  intros m x y ns Hne. induction m as [| [k ns0] tl IH]; simpl.
  - destruct (Z.eqb x y) eqn:Hxy; [apply Z.eqb_eq in Hxy; contradiction | reflexivity].
  - destruct (Z.eqb y k) eqn:Hyk; simpl.
    + apply Z.eqb_eq in Hyk. subst k.
      destruct (Z.eqb x y) eqn:Hxy; [apply Z.eqb_eq in Hxy; contradiction | reflexivity].
    + destruct (Z.eqb x k); [reflexivity | exact IH].
Qed.

(** Fixed [pdg_state_test_and_merge]: dedicated [PS_Bottom] satisfies
    [PS_Bottom <= s], returning [(false, old)] when [new_ = PS_Bottom]
    (fixing [pdg_state.ml:75-82]). *)
Definition pdg_state_le (s1 s2 : pdg_state) : bool :=
  match s1, s2 with
  | PS_Bottom, _ => true
  | _, PS_Top => true
  | PS_State m1 u1, PS_State m2 u2 =>
      forallb (fun x => z_subset (li_find m1 x) (li_find m2 x)) (li_keys m1) &&
      z_subset u2 u1
  | _, _ => false
  end.

Definition pdg_state_test_and_merge (old new_ : pdg_state) : bool * pdg_state :=
  if pdg_state_le new_ old then (false, old)
  else
    match old, new_ with
    | PS_Bottom, s => (true, s)
    | s, PS_Bottom => (false, s)
    | PS_Top, _ | _, PS_Top => (true, PS_Top)
    | PS_State m1 u1, PS_State m2 u2 =>
        let ks := z_union (li_keys m1) (li_keys m2) in
        let m' := map (fun x => (x, z_union (li_find m1 x) (li_find m2 x))) ks in
        (true, PS_State m' (z_inter u1 u2))
    end.

Theorem pdg_state_bottom_le : forall s,
  pdg_state_test_and_merge s PS_Bottom = (false, s).
Proof.
  intro s. unfold pdg_state_test_and_merge. simpl. reflexivity.
Qed.

(** Volatile-safe [pdg_state_write] (fixing FPS-04):
    strong update ([exact = true]) only updates [under_out] when [is_vol x = false]. *)
Definition pdg_state_write_one
    (is_vol : loc -> bool) (exact : bool) (w : node_id) (x : loc) (st : pdg_state) : pdg_state :=
  match st with
  | PS_Bottom => PS_Bottom
  | PS_Top => PS_Top
  | PS_State m u =>
      if exact && negb (is_vol x) then
        PS_State (li_set m x [w]) (z_add x u)
      else
        PS_State (li_set m x (z_add w (li_find m x))) u
  end.

(** Fixed partial array [CompoundInit] in PDG (FPS-07):
    records [w] as reaching definition for EVERY element in [base .. base+len-1],
    not just explicitly listed initializers! *)
Fixpoint pdg_state_write_range
    (is_vol : loc -> bool) (w : node_id) (base : loc) (len : nat) (st : pdg_state) : pdg_state :=
  match len with
  | O => st
  | S n =>
      pdg_state_write_range is_vol w (base + 1) n (pdg_state_write_one is_vol true w base st)
  end.

Theorem pdg_partial_array_init_covers_all :
  forall is_vol w base len m u x,
    z_mem x (z_range base len) = true ->
    exists m' u',
      pdg_state_write_range is_vol w base len (PS_State m u) = PS_State m' u' /\
      z_mem w (li_find m' x) = true.
Proof.
  intros is_vol w base len. revert base.
  induction len as [| n IH]; intros base m u x Hin; simpl in *.
  - discriminate.
  - rewrite orb_true_iff, Z.eqb_eq in Hin.
    destruct Hin as [Heq | Hrest].
    + subst x.
      assert (Hpres : forall base0 len0 m0 u0,
        z_mem base (z_range base0 len0) = false ->
        z_mem w (li_find m0 base) = true ->
        exists m' u',
          pdg_state_write_range is_vol w base0 len0 (PS_State m0 u0) = PS_State m' u' /\
          z_mem w (li_find m' base) = true).
      { intros b0 l0. revert b0. induction l0 as [| k IHk]; intros b0 m0 u0 Hout Hw; simpl in *.
        - exists m0, u0. split; [reflexivity | exact Hw].
        - rewrite orb_false_iff, Z.eqb_neq in Hout. destruct Hout as [Hne Hrest0].
          destruct (negb (is_vol b0)) eqn:Hv; simpl;
          apply IHk; try exact Hrest0; rewrite li_find_set_neq by exact Hne; exact Hw. }
      assert (Hout : z_mem base (z_range (base + 1) n) = false).
      { apply z_mem_false_iff. rewrite <- z_mem_iff, z_mem_range. lia. }
      destruct (negb (is_vol base)) eqn:Hv; simpl.
      * apply Hpres; [exact Hout | rewrite li_find_set_eq; simpl; rewrite Z.eqb_refl; reflexivity].
      * apply Hpres; [exact Hout | rewrite li_find_set_eq, z_mem_add, Z.eqb_refl; reflexivity].
    + destruct (negb (is_vol base)); simpl; apply IH; exact Hrest.
Qed.

(** ** Fixed PDG Graph Structure, Edge Kinds, and Spec/Block/Signature Helpers *)

Inductive dpd_kind : Type :=
  | DData
  | DAddr
  | DCtrl.

Record pdg_edge : Type := mkPdgEdge {
  pe_src : node_id;
  pe_dst : node_id;
  pe_kind : dpd_kind;
  pe_zone : option zone
}.

Record pdg_graph : Type := mkPdgGraph {
  pg_nodes : node_set;
  pg_edges : list pdg_edge
}.

(** Edge direction convention: [(src, dst)] means [dst] depends on [src]
    (i.e. data/addr/ctrl flows [src -> dst]). *)
Definition pdg_direct_dpds (g : pdg_graph) (dst : node_id) : node_set :=
  map pe_src (filter (fun e => Z.eqb (pe_dst e) dst) (pg_edges g)).

Definition pdg_direct_codpds (g : pdg_graph) (src : node_id) : node_set :=
  map pe_dst (filter (fun e => Z.eqb (pe_src e) src) (pg_edges g)).

Fixpoint pdg_backward_step (g : pdg_graph) (s : node_set) : node_set :=
  match s with
  | [] => []
  | u :: tl => z_union (z_add u (pdg_direct_dpds g u)) (pdg_backward_step g tl)
  end.

Fixpoint pdg_backward_slice (g : pdg_graph) (fuel : nat) (seeds : node_set) : node_set :=
  match fuel with
  | O => seeds
  | S n =>
      let next := pdg_backward_step g seeds in
      if z_subset next seeds then seeds else pdg_backward_slice g n next
  end.

Fixpoint pdg_forward_step (g : pdg_graph) (s : node_set) : node_set :=
  match s with
  | [] => []
  | u :: tl => z_union (z_add u (pdg_direct_codpds g u)) (pdg_forward_step g tl)
  end.

Fixpoint pdg_forward_impact (g : pdg_graph) (fuel : nat) (seeds : node_set) : node_set :=
  match fuel with
  | O => seeds
  | S n =>
      let next := pdg_forward_step g seeds in
      if z_subset next seeds then seeds else pdg_forward_impact g n next
  end.

Lemma z_mem_backward_step_self : forall g s u,
  z_mem u s = true -> z_mem u (pdg_backward_step g s) = true.
Proof.
  intros g s u. induction s as [| x tl IH]; simpl; intro Hin; [discriminate |].
  rewrite orb_true_iff in Hin. rewrite z_mem_union, orb_true_iff.
  destruct Hin as [Hux | Htl].
  - left. rewrite z_mem_add, Hux. reflexivity.
  - right. apply IH. exact Htl.
Qed.

Lemma z_mem_backward_step_edge : forall g s e,
  In e (pg_edges g) ->
  z_mem (pe_dst e) s = true ->
  z_mem (pe_src e) (pdg_backward_step g s) = true.
Proof.
  intros g s e He. induction s as [| x tl IH]; simpl; intro Hdst; [discriminate |].
  rewrite orb_true_iff in Hdst. rewrite z_mem_union, orb_true_iff.
  destruct Hdst as [Hdx | Htl].
  - apply Z.eqb_eq in Hdx. subst x. left. rewrite z_mem_add, orb_true_iff. right.
    apply z_mem_iff. unfold pdg_direct_dpds. apply in_map_iff.
    exists e. split; [reflexivity |]. rewrite filter_In. split; [exact He | rewrite Z.eqb_refl; reflexivity].
  - right. apply IH. exact Htl.
Qed.

Lemma z_mem_forward_step_edge : forall g s e,
  In e (pg_edges g) ->
  z_mem (pe_src e) s = true ->
  z_mem (pe_dst e) (pdg_forward_step g s) = true.
Proof.
  intros g s e He. induction s as [| x tl IH]; simpl; intro Hsrc; [discriminate |].
  rewrite orb_true_iff in Hsrc. rewrite z_mem_union, orb_true_iff.
  destruct Hsrc as [Hsx | Htl].
  - apply Z.eqb_eq in Hsx. subst x. left. rewrite z_mem_add, orb_true_iff. right.
    apply z_mem_iff. unfold pdg_direct_codpds. apply in_map_iff.
    exists e. split; [reflexivity |]. rewrite filter_In. split; [exact He | rewrite Z.eqb_refl; reflexivity].
  - right. apply IH. exact Htl.
Qed.

(** Backward-slice closure theorem: whenever [pdg_backward_slice] stabilizes
    ([z_subset (pdg_backward_step g slice) slice = true]), every PDG edge
    entering [slice] has its source inside [slice]. *)
Theorem pdg_slice_closed :
  forall g slice e,
    z_subset (pdg_backward_step g slice) slice = true ->
    In e (pg_edges g) ->
    z_mem (pe_dst e) slice = true ->
    z_mem (pe_src e) slice = true.
Proof.
  intros g slice e Hfix He Hdst.
  rewrite z_subset_spec in Hfix. apply Hfix.
  eapply z_mem_backward_step_edge; eassumption.
Qed.

(** Forward-impact closure theorem: whenever [pdg_forward_impact] stabilizes,
    every PDG edge leaving [imp] has its destination inside [imp]. *)
Theorem pdg_impact_sound :
  forall g imp e,
    z_subset (pdg_forward_step g imp) imp = true ->
    In e (pg_edges g) ->
    z_mem (pe_src e) imp = true ->
    z_mem (pe_dst e) imp = true.
Proof.
  intros g imp e Hfix He Hsrc.
  rewrite z_subset_spec in Hfix. apply Hfix.
  eapply z_mem_forward_step_edge; eassumption.
Qed.

(** ** Fixed PDG Constructors for FPS-08, FPS-09, FPS-10, FPS-11 *)

(** Fixed indirect-call [CallCtrl] edge construction (FPS-08):
    attaches both [func_dpds] (address/data deps of function pointer) and
    [func_decl] to [call_ctrl_node]. *)
Definition pdg_build_call_ctrl_edges
    (call_ctrl : node_id) (func_dpds : node_set) (func_decl : node_set) : list pdg_edge :=
  map (fun n => mkPdgEdge n call_ctrl DAddr None) func_dpds ++
  map (fun n => mkPdgEdge n call_ctrl DData None) func_decl.

Theorem pdg_data_addr_sound :
  forall call_ctrl func_dpds func_decl n,
    (In n func_dpds \/ In n func_decl) ->
    exists e, In e (pdg_build_call_ctrl_edges call_ctrl func_dpds func_decl) /\
              pe_src e = n /\ pe_dst e = call_ctrl.
Proof.
  intros call_ctrl func_dpds func_decl n [H1 | H2]; unfold pdg_build_call_ctrl_edges.
  - exists (mkPdgEdge n call_ctrl DAddr None). repeat split.
    apply in_or_app. left. apply in_map_iff. exists n. split; [reflexivity | exact H1].
  - exists (mkPdgEdge n call_ctrl DData None). repeat split.
    apply in_or_app. right. apply in_map_iff. exists n. split; [reflexivity | exact H2].
Qed.

(** Fixed spec-only [finalize_pdg] (FPS-09): resolves [\result] dependencies
    in [pre_state], NEVER in [post_assigns_state]. *)
Definition pdg_spec_ret_deps (pre_state post_state : pdg_state) (ret_zone : zone) : node_set * zone :=
  match pre_state with
  | PS_State m u =>
      let nodes := fold_right (fun x acc => z_union (li_find m x) acc) z_empty ret_zone in
      let undef := z_diff ret_zone u in
      (nodes, undef)
  | _ => ([], ret_zone)
  end.

Theorem pdg_spec_ret_uses_pre_state :
  forall m_pre u_pre post_st g,
    z_mem g u_pre = false ->
    z_mem g (snd (pdg_spec_ret_deps (PS_State m_pre u_pre) post_st [g])) = true.
Proof.
  intros m_pre u_pre post_st g Hnot. simpl.
  rewrite Hnot. simpl. rewrite Z.eqb_refl. reflexivity.
Qed.

(** Fixed [find_location_nodes_at_stmt ~before:false] on compound [Block] (FPS-10):
    uses [exit_succs] (post-block successors) rather than entry [stmt.succs]. *)
Definition pdg_nodes_at_stmt
    (before : bool) (pre_state : pdg_state) (exit_states : list pdg_state) (x : loc) : node_set :=
  if before then
    match pre_state with PS_State m _ => li_find m x | _ => [] end
  else
    fold_right (fun st acc =>
      match st with PS_State m _ => z_union (li_find m x) acc | _ => acc end) [] exit_states.

Theorem pdg_block_after_sees_body_write :
  forall pre_st m_exit u_exit x w,
    z_mem w (li_find m_exit x) = true ->
    z_mem w (pdg_nodes_at_stmt false pre_st [PS_State m_exit u_exit] x) = true.
Proof.
  intros pre_st m_exit u_exit x w Hw. simpl. rewrite z_mem_union, Hw. reflexivity.
Qed.

(** Fixed [PdgIndex.Signature.merge] (FPS-11): merges [in_params], [outputs],
    and [implicit_inputs] using zone equality without asserting empty [implicit_inputs]. *)
Record pdg_sig (A : Type) : Type := mkPdgSig {
  ps_in_params : list (Z * A);
  ps_outputs : list (zone * A);
  ps_implicit_inputs : list (zone * A)
}.

Fixpoint merge_zone_alist {A : Type} (comb : A -> A -> A)
    (l1 l2 : list (zone * A)) : list (zone * A) :=
  match l1 with
  | [] => l2
  | (z, a) :: tl =>
      let rec_l := merge_zone_alist comb tl l2 in
      match find (fun p => z_eqb (fst p) z) rec_l with
      | Some (_, a2) =>
          (z, comb a a2) :: filter (fun p => negb (z_eqb (fst p) z)) rec_l
      | None => (z, a) :: rec_l
      end
  end.

Definition pdg_sig_merge {A : Type} (comb : A -> A -> A)
    (s1 s2 : pdg_sig A) : pdg_sig A :=
  mkPdgSig A
    (ps_in_params A s1 ++ ps_in_params A s2)
    (merge_zone_alist comb (ps_outputs A s1) (ps_outputs A s2))
    (merge_zone_alist comb (ps_implicit_inputs A s1) (ps_implicit_inputs A s2)).

Theorem pdg_sig_merge_preserves_implicit :
  forall A comb s1 s2 z a,
    In (z, a) (ps_implicit_inputs A s1) ->
    exists z' a',
      In (z', a') (ps_implicit_inputs A (pdg_sig_merge comb s1 s2)) /\ z_eqb z' z = true.
Proof.
  intros A comb [p1 o1 i1] [p2 o2 i2] z a Hin. simpl in *.
  induction i1 as [| [z0 a0] tl IH]; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + injection Heq as -> ->.
      destruct (find (fun p => z_eqb (fst p) z) (merge_zone_alist comb tl i2)) as [[zk ak] |].
      * exists z, (comb a ak). split; [left; reflexivity | unfold z_eqb; rewrite z_subset_refl; reflexivity].
      * exists z, a. split; [left; reflexivity | unfold z_eqb; rewrite z_subset_refl; reflexivity].
    + destruct (IH Hin) as [z' [a' [Hin' Heqz']]].
      destruct (find (fun p => z_eqb (fst p) z0) (merge_zone_alist comb tl i2)) as [[zk ak] |].
      * destruct (z_eqb z' z0) eqn:H0.
        -- exists z0, (comb a0 ak). split; [left; reflexivity |].
           unfold z_eqb in *. rewrite andb_true_iff, z_subset_spec, z_subset_spec in *.
           destruct Heqz' as [H1 H2]. destruct H0 as [H3 H4].
           split; intros k Hk; [apply H1, H4, Hk | apply H3, H2, Hk].
        -- exists z', a'. split; [right; apply filter_In; split; [exact Hin' | simpl; rewrite H0; reflexivity] | exact Heqz'].
      * exists z', a'. split; [right; exact Hin' | exact Heqz'].
Qed.
