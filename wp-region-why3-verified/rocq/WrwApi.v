(** * WrwApi: the extracted interface of WpRegionWhy3_core

    Total, first-order entry points over the models (association lists
    instead of functions), pairing every verified operation with its
    faithful [_upstream] counterpart for all 16 confirmed defects
    (#282-#297). The differential harness ([../diff]) drives them. *)

From Stdlib Require Import ZArith Lia Bool List.
From WpRegionWhy3Verified Require Import
  WrwWhy3Int WrwWhy3Mem WrwWhy3Coll WrwPointsTo WrwRegion WrwAlias NegativeWitnesses.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* cint / cdiv / cbits                                                       *)
(* ------------------------------------------------------------------------- *)

Definition api_to_uint (w x : Z) : Z := to_uintw w x.
Definition api_to_sint (w x : Z) : Z := to_sintw w x.
Definition api_cdiv (x y : Z) : Z := cdiv x y.
Definition api_cmod (x y : Z) : Z := cmod x y.
Definition api_land (x y : Z) : Z := land x y.
Definition api_lor (x y : Z) : Z := lor x y.
Definition api_lxor (x y : Z) : Z := lxor x y.
Definition api_lnot (x : Z) : Z := lnot x.
Definition api_lsl (x n : Z) : Z := lsl x n.
Definition api_lsr (x n : Z) : Z := lsr x n.
Definition api_bit_test (x k : Z) : bool := Z.testbit x k.

(* ------------------------------------------------------------------------- *)
(* memaddr / membytes / MemVal (#282, #289)                                  *)
(* ------------------------------------------------------------------------- *)

Definition api_separated (b1 o1 l1 b2 o2 l2 : Z) : bool := separatedb (mkaddr b1 o1) l1 (mkaddr b2 o2) l2.
Definition api_included (b1 o1 l1 b2 o2 l2 : Z) : bool := includedb (mkaddr b1 o1) l1 (mkaddr b2 o2) l2.
Definition api_sep_memval_upstream (b1 o1 l1 b2 o2 l2 : Z) : bool :=
  sep_memval_upstream (mkaddr b1 o1) l1 (mkaddr b2 o2) l2.
Definition api_sep_memval_range_upstream (b1 o1 l1 b2 o2 l2 : Z) : bool :=
  sep_memval_range_upstream (mkaddr b1 o1) l1 (mkaddr b2 o2) l2.
Definition api_memval_init (inited : list (Z * Z)) (b o : Z) : bool :=
  memval_init_fixed inited (mkaddr b o).
Definition api_memval_init_upstream (inited : list (Z * Z)) (b o : Z) : bool :=
  memval_init_upstream inited (mkaddr b o).
Definition api_memval_valid_base (v : base_validity) (ofs len : Z) : bool :=
  valid_base_offset vset_of_validity_fixed v ofs len.
Definition api_memval_valid_base_upstream (v : base_validity) (ofs len : Z) : bool :=
  valid_base_offset vset_of_validity_upstream v ofs len.
Definition api_valid_rw (sizes : list (Z * Z)) (b o n : Z) : bool :=
  valid_rwb (fun k => match find (fun e => Z.eqb (fst e) k) sizes with Some e => snd e | None => 0 end)
            (mkaddr b o) n.

Definition api_decode (l : list Z) : Z := decode_le l.
Definition api_encode (n : nat) (v : Z) : list Z := encode_le n v.
Definition api_decode_be (l : list Z) : Z := decode_le (rev l).

(** Memories as association lists [((base, offset), byte)], default 0. *)
Definition mem_of_list (l : list ((Z * Z) * Z)) : memory :=
  fun b o => match find (fun e => Z.eqb (fst (fst e)) b && Z.eqb (snd (fst e)) o) l with
             | Some e => snd e | None => 0 end.

Definition api_memcpy_read (mt ms : list ((Z * Z) * Z)) (tb to sb so size b o : Z) : Z :=
  memcpy_fixed (mem_of_list mt) (mkaddr tb to) (mem_of_list ms) (mkaddr sb so) size b o.
Definition api_memcpy_read_upstream (mt ms : list ((Z * Z) * Z)) (tb to sb so size b o : Z) : Z :=
  memcpy_upstream (mem_of_list mt) (mkaddr tb to) (mem_of_list ms) (mkaddr sb so) size b o.

Definition api_vrepeat (xs : list Z) (n : Z) : list Z := vrepeat Z xs n.
Definition api_vnth (l : list Z) (n : Z) : Z := vnth Z 0 l n.

(* ------------------------------------------------------------------------- *)
(* Region sub-object graph (#283)                                            *)
(* ------------------------------------------------------------------------- *)

(** A graph as [(node, (parents, depth))]. *)
Definition graph_of_list (l : list (nat * (list nat * nat))) : rgraph :=
  mkrgraph (fun n => match find (fun e => Nat.eqb (fst e) n) l with Some e => fst (snd e) | None => [] end)
           (fun n => match find (fun e => Nat.eqb (fst e) n) l with Some e => snd (snd e) | None => 0%nat end).

Definition api_region_included (g : list (nat * (list nat * nat))) (s t : nat) : bool :=
  included_fixed (graph_of_list g) s t.
Definition api_region_included_upstream (g : list (nat * (list nat * nat))) (s t : nat) : bool :=
  included_upstream (graph_of_list g) s t.
Definition api_region_separated (g : list (nat * (list nat * nat))) (s t : nat) : bool :=
  separated_r included_fixed (graph_of_list g) s t.
Definition api_region_separated_upstream (g : list (nat * (list nat * nat))) (s t : nat) : bool :=
  separated_r included_upstream (graph_of_list g) s t.

(* ------------------------------------------------------------------------- *)
(* Points-to core, Region entry/contract/bytecopy, Alias (#284-#288, #293-7) *)
(* ------------------------------------------------------------------------- *)

(** Concrete run from the null state; the pointer target of a cell. *)
Definition api_exec_target (p : list stmt) (c : cell) : option cell :=
  match exec st_zero p c with VPtr d => Some d | VInt _ => None end.

(** Verified may-alias query: [Some b] when the solver's solution is
    validated, [None] otherwise (never an unvalidated answer). *)
Definition api_may_alias (ncells : nat) (p : list stmt) (a b : cell) : option bool :=
  match solve ncells p with Some s => Some (may_alias s a b) | None => None end.

(** Upstream-style Alias solving: aggregate copies, byte copies and round
    trips dropped. *)
Fixpoint drop_upstream (p : list stmt) : list stmt :=
  match p with
  | [] => []
  | SCopy _ _ :: tl => drop_upstream tl
  | SByteCopy _ _ :: tl => drop_upstream tl
  | SAssign _ (ERoundTrip _) :: tl => drop_upstream tl
  | SStore _ (ERoundTrip _) :: tl => drop_upstream tl
  | t :: tl => t :: drop_upstream tl
  end.

Definition api_may_alias_upstream (ncells : nat) (p : list stmt) (a b : cell) : option bool :=
  match solve ncells (drop_upstream p) with Some s => Some (may_alias s a b) | None => None end.

(** Region analysis with entry bindings (formals #284, globals #285),
    round trips (#286), and byte copies (#287). *)
Definition api_region_may_alias (ncells : nat) (inits : list (cell * pexp)) (body : list stmt) (a b : cell) : option bool :=
  match solve ncells (init_stmts inits ++ body) with Some s => Some (may_alias s a b) | None => None end.

Definition api_region_may_alias_upstream (ncells : nat) (_ : list (cell * pexp)) (body : list stmt) (a b : cell) : option bool :=
  match solve ncells (drop_region_upstream body) with Some s => Some (may_alias s a b) | None => None end.

(** Callee [\from \nothing] contract abstraction (#288). *)
Definition api_contract_may_alias (ncells : nat) (assigned : cell) (taken : list cell) (body : list stmt) (a b : cell) : option bool :=
  match solve ncells (abs_fixed assigned taken ++ body) with Some s => Some (may_alias s a b) | None => None end.

Definition api_contract_may_alias_upstream (ncells : nat) (assigned : cell) (taken : list cell) (body : list stmt) (a b : cell) : option bool :=
  match solve ncells (abs_upstream assigned taken ++ body) with Some s => Some (may_alias s a b) | None => None end.

Definition api_check (ncells : nat) (p : list stmt) : bool :=
  match solve ncells p with Some _ => true | None => false end.

(** Alias lvalue vertex abstraction (#294 unions, #297 first-member cast). *)
Definition env_of_list (tys : list (nat * ctype)) : nat -> ctype :=
  fun b => match find (fun e => Nat.eqb (fst e) b) tys with Some e => snd e | None => TPrim 8 end.

Definition api_alias_lval_vertex (tys : list (nat * ctype)) (lv : lval) : option (nat * nat) :=
  vertex_of_lval_fixed (env_of_list tys) lv.

Definition api_alias_lval_vertex_upstream (tys : list (nat * ctype)) (lv : lval) : option (nat * list nat) :=
  vertex_of_lval_upstream (env_of_list tys) lv.

(** Alias global summary instantiation (#295). *)
Definition map_of_list (m : list (nat * nat)) : nat -> nat :=
  fun x => match find (fun e => Nat.eqb (fst e) x) m with Some e => snd e | None => x end.

Definition api_alias_inst_summary (globals : list nat) (sv cv : list (nat * nat)) (v : nat) : nat :=
  inst_fixed_on globals (map_of_list sv) (map_of_list cv) v.

Definition api_alias_inst_summary_upstream (_ : list nat) (sv cv : list (nat * nat)) (v : nat) : nat :=
  inst_upstream (map_of_list sv) (map_of_list cv) v.

(** Alias loop fixpoint full labeled-graph inclusion test (#296). *)
Definition api_alias_incl (s s' : alias_graph) : bool :=
  graph_incl s s'.

Definition api_alias_incl_upstream (vars : list nat) (maxd : nat) (s s' : list ((nat * nat) * nat)) : bool :=
  incl_upstream vars maxd (astate_of_list s) (astate_of_list s').

(* ------------------------------------------------------------------------- *)
(* Crash models (#290, #291, #292)                                           *)
(* ------------------------------------------------------------------------- *)

Definition api_region_node (i : rinput) : option rlayout := region_node_fixed i.
Definition api_region_node_upstream (i : rinput) : option rlayout := region_node_upstream i.
Definition api_obj_path (o : robj) (p : list rstep) : option robj := obj_of_path_fixed o p.
Definition api_obj_path_upstream (o : robj) (p : list rstep) : option robj := obj_of_path_upstream o p.
Definition api_bind_targets (n : nat) (ar : list nat) : option (list nat) := bind_targets_fixed n ar.
Definition api_bind_targets_upstream (n : nat) (ar : list nat) : option (list nat) := bind_targets_upstream n ar.
Definition api_alias_fsucc (edges : list (edge_label * nat)) (f : nat) : option (option nat) :=
  fsucc_opt_fixed edges f.
Definition api_alias_fsucc_upstream (edges : list (edge_label * nat)) (f : nat) : option (option nat) :=
  fsucc_opt_upstream edges f.
Definition api_alias_lhost_mem (fallback : nat) (e : mem_exp) : option nat :=
  lhost_mem_fixed fallback e.
Definition api_alias_lhost_mem_upstream (fallback : nat) (e : mem_exp) : option nat :=
  lhost_mem_upstream fallback e.

(* ------------------------------------------------------------------------- *)
(* Specifications of the API                                                 *)
(* ------------------------------------------------------------------------- *)

Theorem api_may_alias_sound : forall ncells p a b x,
  api_may_alias ncells p a b = Some false ->
  ~ (exec st_zero p a = VPtr x /\ exec st_zero p b = VPtr x).
Proof.
  intros ncells p a b x H [Ha Hb]. unfold api_may_alias in H.
  destruct (solve ncells p) as [s|] eqn:E; [|discriminate]. injection H as H.
  pose proof (alias_fixed_sound s p st_zero a b x (solve_sound ncells p s E)
                (fun c d Hc => ltac:(discriminate Hc)) Ha Hb). congruence.
Qed.

Theorem api_region_may_alias_sound : forall ncells inits body a b x,
  api_region_may_alias ncells inits body a b = Some false ->
  ~ (exec (init_state inits) body a = VPtr x /\ exec (init_state inits) body b = VPtr x).
Proof.
  intros ncells inits body a b x H [Ha Hb]. unfold api_region_may_alias in H.
  destruct (solve ncells (init_stmts inits ++ body)) as [s|] eqn:E; [|discriminate]. injection H as H.
  pose proof (solve_sound ncells (init_stmts inits ++ body) s E) as Hs.
  assert (Hneq : pt s (rg s a) <> pt s (rg s b)).
  { unfold may_alias in H. intro Eq. rewrite Eq, Nat.eqb_refl in H. discriminate. }
  exact (region_fixed_sound s inits body a b x x Hs Ha Hb Hneq eq_refl).
Qed.

Theorem api_contract_may_alias_sound : forall ncells assigned taken d body a b x,
  In d taken ->
  api_contract_may_alias ncells assigned taken body a b = Some false ->
  ~ (exec st_zero (SAssign assigned (EAddr d) :: body) a = VPtr x /\
     exec st_zero (SAssign assigned (EAddr d) :: body) b = VPtr x).
Proof.
  intros ncells assigned taken d body a b x Hd H [Ha Hb]. unfold api_contract_may_alias in H.
  destruct (solve ncells (abs_fixed assigned taken ++ body)) as [s|] eqn:E; [|discriminate]. injection H as H.
  pose proof (solve_sound ncells (abs_fixed assigned taken ++ body) s E) as Hs.
  unfold sat in Hs. apply Forall_app in Hs as [Habs Hbody].
  pose proof (contract_fixed_sound s assigned taken d Habs Hd) as Hcall.
  inversion Hcall as [|? ? Hc _]; subst.
  assert (Hprog : sat s (SAssign assigned (EAddr d) :: body)) by (constructor; assumption).
  pose proof (alias_fixed_sound s _ st_zero a b x Hprog (fun c m Hcm => ltac:(discriminate Hcm)) Ha Hb).
  congruence.
Qed.

Theorem api_region_separated_sound : forall g s t, rg_wf (graph_of_list g) ->
  api_region_separated g s t = true -> ~ reach (graph_of_list g) s t /\ ~ reach (graph_of_list g) t s.
Proof. intros g s t Hw H. apply separated_fixed_sound; assumption. Qed.

Theorem api_memcpy_read_spec : forall mt ms tb to sb so size i, 0 <= size ->
  api_memcpy_read mt ms tb to sb so size tb i =
    if (to <=? i) && (i <? to + size) then mem_of_list ms sb (so + (i - to)) else mem_of_list mt tb i.
Proof.
  intros. unfold api_memcpy_read. apply (memcpy_fixed_spec (mem_of_list mt) (mkaddr tb to)
    (mem_of_list ms) (mkaddr sb so) size i). assumption.
Qed.

Theorem api_codec_spec : forall n v, 0 <= v < 256 ^ Z.of_nat n -> api_decode (api_encode n v) = v.
Proof. intros n v H. apply (membytes_codec_roundtrip n v []), H. Qed.

Theorem api_alias_lval_vertex_sound : forall tys l1 l2 c,
  lval_cell (env_of_list tys) l1 = Some c ->
  lval_cell (env_of_list tys) l2 = Some c ->
  exists v, api_alias_lval_vertex tys l1 = Some v /\ api_alias_lval_vertex tys l2 = Some v.
Proof.
  intros tys l1 l2 c H1 H2. apply (proj1 (vertex_of_lval_fixed_spec (env_of_list tys)) l1 l2 c H1 H2).
Qed.

Theorem api_alias_inst_summary_sound : forall globals sv cv g,
  In g globals ->
  (forall g1 g2, In g1 globals -> In g2 globals -> map_of_list sv g1 = map_of_list sv g2 -> g1 = g2) ->
  api_alias_inst_summary globals sv cv (map_of_list sv g) = map_of_list cv g.
Proof.
  intros globals sv cv g Hin Hinj. apply inst_fixed_on_spec; assumption.
Qed.

Theorem api_alias_incl_sound : forall s s',
  api_alias_incl s s' = true ->
  exists phi, is_graph_hom s s' phi.
Proof.
  intros s s' H. apply graph_incl_sound. exact H.
Qed.

Theorem api_alias_incl_complete : forall s s',
  (exists phi, is_graph_hom s s' phi) ->
  api_alias_incl s s' = true.
Proof.
  intros s s' H. apply graph_incl_complete. exact H.
Qed.

Theorem api_alias_incl_preserves_paths : forall s s' var1 v1 p1 var2 v2 p2 u,
  api_alias_incl s s' = true ->
  In (var1, v1) (ag_varmap s) ->
  In (var2, v2) (ag_varmap s) ->
  follow_path s v1 p1 = Some u ->
  follow_path s v2 p2 = Some u ->
  exists v1' v2' u',
    assoc_nat var1 (ag_varmap s') = Some v1' /\
    assoc_nat var2 (ag_varmap s') = Some v2' /\
    follow_path s' v1' p1 = Some u' /\
    follow_path s' v2' p2 = Some u'.
Proof.
  intros s s' var1 v1 p1 var2 v2 p2 u. apply graph_incl_preserves_paths.
Qed.
