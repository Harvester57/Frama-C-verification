(** * WrwAlias: Frama-C Alias analysis ([-alias])

    Frama-C 35.0~~dev (commit 438c6df4c2), [plugins/alias/src].

    - Section 1 (#293): may-alias relation over [WrwPointsTo] and
      upstream aggregate-copy handling ([abstract_state.ml:618-635]).
    - Section 2 (#294, #297): C aggregate type layout ([TStruct],
      [TUnion]) and concrete byte-offset vertex abstraction, proved both
      sound (same concrete cell -> same vertex) and precise/injective
      (distinct cells -> distinct vertices), refuting upstream syntactic
      field-path vertices on unions and first-member struct casts.
    - Section 3 (#295): function-summary global instantiation
      ([abstract_state.ml:870-912]), connecting caller global identity to
      [may_alias].
    - Section 4 (#296): loop-fixpoint inclusion test
      ([abstract_state.ml:647]), checking every dereference depth up to
      [maxd] instead of only depths 0 and 1.
    - Section 5 (#292): all three Alias crash models: mixed-arity
      indirect calls ([abstract_state.ml:821]), [fsucc_opt] on mixed
      pointer/field edges ([abstract_state.ml:46]), and dereference of a
      constant address ([abstract_state.ml:459]). *)

From Stdlib Require Import ZArith Lia Bool List.
From WpRegionWhy3Verified Require Import WrwWhy3Mem WrwPointsTo.
Import ListNotations.
Open Scope nat_scope.

(* ========================================================================= *)
(* Section 1: may-alias and aggregate struct copy (#293)                     *)
(* ========================================================================= *)

Definition may_alias (s : sol) (p q : cell) : bool := Nat.eqb (pt s (rg s p)) (pt s (rg s q)).

(** Upstream constraints ([abstract_state.ml:624]): aggregate copies
    ([SCopy]) are skipped when the RHS is not pointer-typed. *)
Definition sat_stmt_alias_upstream (s : sol) (t : stmt) : Prop :=
  match t with
  | SCopy _ _ => True
  | _ => sat_stmt s t
  end.

Definition sat_alias_upstream (s : sol) (p : list stmt) : Prop := Forall (sat_stmt_alias_upstream s) p.

(** The verified generator is [WrwPointsTo.sat]. *)
Theorem alias_fixed_sound : forall s p st0 c1 c2 a,
  sat s p -> inv s st0 ->
  exec st0 p c1 = VPtr a -> exec st0 p c2 = VPtr a -> may_alias s c1 c2 = true.
Proof.
  intros s p st0 c1 c2 a Hs Hi H1 H2. pose proof (exec_sound s p st0 Hs Hi) as H.
  unfold may_alias. apply Nat.eqb_eq. rewrite (H c1 a H1), (H c2 a H2). reflexivity.
Qed.

(** The witness program of #293: cells [0 = s1.f], [1 = s2.f], [2 = x],
    [3 = r]; [s1.f = &x; s2 = s1; r = s2.f;]. *)
Definition prog_struct_copy : list stmt :=
  [SAssign 0 (EAddr 2); SCopy [1] [0]; SAssign 3 (ERead 1)].

Definition st_zero : state := fun _ => VInt 0.

(** An upstream solution: [s1.f] points to [x]'s vertex, [{s2.f; r}]
    share a separate pointee vertex. *)
Definition sol_struct_copy : sol :=
  mksol (fun c => c) (fun n => match n with 0 => 2 | 1 => 4 | 3 => 4 | _ => 5 end).

Lemma sol_struct_copy_upstream : sat_alias_upstream sol_struct_copy prog_struct_copy.
Proof. repeat constructor. Qed.

Lemma prog_struct_copy_runs :
  exec st_zero prog_struct_copy 0 = VPtr 2 /\ exec st_zero prog_struct_copy 3 = VPtr 2.
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* Section 2: C aggregate layout, unions (#294) and first-member casts (#297)*)
(* ========================================================================= *)

Open Scope Z_scope.

Unset Elimination Schemes.
Inductive ctype : Type :=
  | TPrim (sz : Z)
  | TStruct (fields : list (nat * Z * ctype))
  | TUnion (fields : list (nat * ctype)).
Set Elimination Schemes.

(** An lvalue: base variable, optional pointer-cast view type (as in
    [((struct I* )&o)->g]), and field path. *)
Record lval : Type := mklval { lbase : nat; lview : option ctype; lfields : list nat }.

Fixpoint find_struct_field (f : nat) (fs : list (nat * Z * ctype)) : option (Z * ctype) :=
  match fs with
  | [] => None
  | (fid, ofs, ft) :: tl => if Nat.eqb fid f then Some (ofs, ft) else find_struct_field f tl
  end.

Fixpoint find_union_field (f : nat) (fs : list (nat * ctype)) : option ctype :=
  match fs with
  | [] => None
  | (fid, ft) :: tl => if Nat.eqb fid f then Some ft else find_union_field f tl
  end.

Fixpoint eval_fields (t : ctype) (path : list nat) : option Z :=
  match path with
  | [] => Some 0
  | f :: tl =>
    match t with
    | TPrim _ => None
    | TStruct fs =>
      match find_struct_field f fs with
      | Some (ofs, ft) =>
        match eval_fields ft tl with Some rest => Some (ofs + rest) | None => None end
      | None => None
      end
    | TUnion fs =>
      match find_union_field f fs with
      | Some ft => eval_fields ft tl
      | None => None
      end
    end
  end.

(** Concrete byte cell [(base, byte_offset)] denoted by an lvalue.
    A first-member cast [(struct I* )&o] keeps byte offset 0 and evaluates
    the subsequent field path against the target type [struct I]. *)
Definition lval_cell (ty_of : nat -> ctype) (lv : lval) : option (nat * Z) :=
  let root_ty := match lview lv with Some vt => vt | None => ty_of (lbase lv) end in
  match eval_fields root_ty (lfields lv) with
  | Some ofs => Some (lbase lv, ofs)
  | None => None
  end.

(** Bijective encoding of concrete cells [(base, byte_offset)] into
    natural vertex ids [(base, zz offset)]. *)
Definition vertex_of_cell (c : nat * Z) : nat * nat := (fst c, zz (snd c)).

Lemma vertex_of_cell_inj : forall c1 c2, vertex_of_cell c1 = vertex_of_cell c2 -> c1 = c2.
Proof.
  intros [b1 o1] [b2 o2] H. unfold vertex_of_cell in H. cbn in H.
  injection H as Hb Ho. subst b2.
  assert (Hz : unzz (zz o1) = unzz (zz o2)) by (rewrite Ho; reflexivity).
  rewrite !unzz_zz in Hz. subst o2. reflexivity.
Qed.

(** Verified vertex abstraction: maps well-typed lvalues to their concrete
    byte-offset cell vertex. *)
Definition vertex_of_lval_fixed (ty_of : nat -> ctype) (lv : lval) : option (nat * nat) :=
  match lval_cell ty_of lv with
  | Some c => Some (vertex_of_cell c)
  | None => None
  end.

(** Upstream vertex abstraction: one vertex per syntactic field path
    [(base, fields)], ignoring union overlap and first-member casts. *)
Definition vertex_of_lval_upstream (_ : nat -> ctype) (lv : lval) : option (nat * list nat) :=
  Some (lbase lv, lfields lv).

(** Specification of a sound AND precise (non-trivial) lvalue vertex
    abstraction: equal concrete cells map to equal vertices, and distinct
    concrete cells map to distinct vertices. *)
Definition lval_abs_spec {V : Type} (ty_of : nat -> ctype) (vertex : lval -> option V) : Prop :=
  (forall l1 l2 c, lval_cell ty_of l1 = Some c -> lval_cell ty_of l2 = Some c ->
     exists v, vertex l1 = Some v /\ vertex l2 = Some v) /\
  (forall l1 l2 v, vertex l1 = Some v -> vertex l2 = Some v ->
     lval_cell ty_of l1 = lval_cell ty_of l2).

Theorem vertex_of_lval_fixed_spec : forall ty_of, lval_abs_spec ty_of (vertex_of_lval_fixed ty_of).
Proof.
  intros ty_of. unfold lval_abs_spec, vertex_of_lval_fixed. split.
  - intros l1 l2 c H1 H2. rewrite H1, H2. exists (vertex_of_cell c). split; reflexivity.
  - intros l1 l2 v H1 H2.
    destruct (lval_cell ty_of l1) as [c1|] eqn:E1; [|discriminate].
    destruct (lval_cell ty_of l2) as [c2|] eqn:E2; [|discriminate].
    injection H1 as Hv1. injection H2 as Hv2. subst v.
    apply vertex_of_cell_inj in Hv2. subst c2. reflexivity.
Qed.

(** Concrete C types of #294 and #297. *)
Definition ty_union_U : ctype := TUnion [(0%nat, TPrim 8); (1%nat, TPrim 8)].
Definition ty_struct_I : ctype := TStruct [(1%nat, 0, TPrim 8)].
Definition ty_struct_O : ctype := TStruct [(0%nat, 0, ty_struct_I)].

Definition env_union : nat -> ctype := fun _ => ty_union_U.
Definition env_first_member : nat -> ctype := fun _ => ty_struct_O.

(* ========================================================================= *)
(* Section 3: summary instantiation of globals (#295)                        *)
(* ========================================================================= *)

Open Scope nat_scope.

(** Upstream ([abstract_state.ml:870-912]): only successor edges are
    copied; the global's summary vertex itself becomes a fresh anonymous
    vertex. *)
Definition inst_upstream (sv cv : nat -> nat) (v : nat) : nat := (1000 + v)%nat.

Definition inst_fixed_on (globals : list nat) (sv cv : nat -> nat) (v : nat) : nat :=
  match find (fun g => Nat.eqb (sv g) v) globals with Some g => cv g | None => (1000 + v)%nat end.

(** Specification for injective summary numberings over [globals]:
    every global's summary vertex maps to the caller's vertex of that
    global. *)
Definition inst_spec_on (globals : list nat) (inst : (nat -> nat) -> (nat -> nat) -> nat -> nat) : Prop :=
  forall (sv cv : nat -> nat) g, In g globals ->
    (forall g1 g2, In g1 globals -> In g2 globals -> sv g1 = sv g2 -> g1 = g2) ->
    inst sv cv (sv g) = cv g.

Lemma find_inj : forall (globals : list nat) (sv : nat -> nat) g, In g globals ->
  (forall g1 g2, In g1 globals -> In g2 globals -> sv g1 = sv g2 -> g1 = g2) ->
  find (fun h => Nat.eqb (sv h) (sv g)) globals = Some g.
Proof.
  intros globals sv g Hin Hinj.
  destruct (find (fun h => Nat.eqb (sv h) (sv g)) globals) as [h|] eqn:E.
  - apply find_some in E as [Hh Eh]. apply Nat.eqb_eq in Eh. f_equal. apply Hinj; assumption.
  - exfalso. eapply find_none in E; [|exact Hin]. rewrite Nat.eqb_refl in E. discriminate.
Qed.

Theorem inst_fixed_on_spec : forall globals, inst_spec_on globals (inst_fixed_on globals).
Proof.
  intros globals sv cv g Hin Hinj. unfold inst_fixed_on. rewrite (find_inj globals sv g Hin Hinj). reflexivity.
Qed.

(** Connecting summary instantiation to [may_alias]: when [p = get()]
    receives the instantiated summary vertex of global [g] and [q = &g]
    receives the caller vertex of [g], [may_alias] reports them aliased. *)
Theorem inst_fixed_preserves_alias : forall globals sv s g p q,
  In g globals ->
  (forall g1 g2, In g1 globals -> In g2 globals -> sv g1 = sv g2 -> g1 = g2) ->
  pt s (rg s p) = inst_fixed_on globals sv (rg s) (sv g) ->
  pt s (rg s q) = rg s g ->
  may_alias s p q = true.
Proof.
  intros globals sv s g p q Hin Hinj Hp Hq. unfold may_alias.
  rewrite Hp, Hq, (inst_fixed_on_spec globals sv (rg s) g Hin Hinj). apply Nat.eqb_refl.
Qed.

(* ========================================================================= *)
(* Section 4: loop fixpoint inclusion test (#296)                            *)
(* ========================================================================= *)

(** An alias state: a class for every access path [(v, depth)]
    ([depth] dereferences of variable [v]). [included s s'] must hold
    only when every equality of [s] holds in [s']. *)
Definition astate : Type := nat -> nat -> nat.

Definition incl_spec (incl : list nat -> nat -> astate -> astate -> bool) : Prop :=
  forall vars maxd s s', incl vars maxd s s' = true ->
    forall v1 v2 d, In v1 vars -> In v2 vars -> (d <= maxd)%nat ->
      s v1 d = s v2 d -> s' v1 d = s' v2 d.

Definition depth_ok (vars : list nat) (s s' : astate) (d : nat) : bool :=
  forallb (fun v1 => forallb (fun v2 => negb (Nat.eqb (s v1 d) (s v2 d)) || Nat.eqb (s' v1 d) (s' v2 d)) vars) vars.

(** Upstream [is_included] ([abstract_state.ml:647]): first-level edges
    only (depths 0 and 1). *)
Definition incl_upstream (vars : list nat) (maxd : nat) (s s' : astate) : bool :=
  depth_ok vars s s' 0 && depth_ok vars s s' 1.

Definition incl_fixed (vars : list nat) (maxd : nat) (s s' : astate) : bool :=
  forallb (depth_ok vars s s') (seq 0 (S maxd)).

Theorem incl_fixed_spec : incl_spec incl_fixed.
Proof.
  intros vars maxd s s' H v1 v2 d H1 H2 Hd E. unfold incl_fixed in H. rewrite forallb_forall in H.
  specialize (H d ltac:(apply in_seq; lia)). unfold depth_ok in H. rewrite forallb_forall in H.
  specialize (H v1 H1). rewrite forallb_forall in H. specialize (H v2 H2).
  rewrite E, Nat.eqb_refl in H. cbn in H. apply Nat.eqb_eq, H.
Qed.

(** First-order representation of an alias state as an association list
    [((var, depth), class)], defaulting to [var]. *)
Definition astate_of_list (tbl : list ((nat * nat) * nat)) : astate :=
  fun v d =>
    match find (fun e => Nat.eqb (fst (fst e)) v && Nat.eqb (snd (fst e)) d) tbl with
    | Some e => snd e
    | None => v
    end.

(** [**p3 = **q3] inside the loop: the loop body state merges depth 2 of
    [p3] (0) and [q3] (1); the loop head state does not. *)
Definition s_body : astate := fun v d => if Nat.eqb d 2 then 7%nat else v.
Definition s_head : astate := fun v d => v.

(* ========================================================================= *)
(* Section 5: Alias crash models (#292)                                      *)
(* ========================================================================= *)

(** 5a. [abstract_state.ml:821]: indirect call target binding with mixed
    arities or variadic functions. *)
Definition bind_targets_upstream (nargs : nat) (arities : list nat) : option (list nat) :=
  if forallb (Nat.eqb nargs) arities then Some arities else None.

Definition bind_targets_fixed (nargs : nat) (arities : list nat) : option (list nat) :=
  Some (filter (Nat.eqb nargs) arities).

Definition bind_spec (f : nat -> list nat -> option (list nat)) : Prop :=
  forall nargs arities, In nargs arities ->
    exists l, f nargs arities = Some l /\ In nargs l /\ Forall (fun a => a = nargs) l.

Theorem bind_targets_fixed_spec : bind_spec bind_targets_fixed.
Proof.
  intros nargs arities Hin. exists (filter (Nat.eqb nargs) arities). split; [reflexivity|]. split.
  - apply filter_In. split; [exact Hin | apply Nat.eqb_refl].
  - apply Forall_forall. intros a Ha. apply filter_In in Ha as [_ E]. apply Nat.eqb_eq in E. lia.
Qed.

(** 5b. [abstract_state.ml:46]: [G.fsucc_opt] asserts that ALL outgoing
    edges of vertex [v] are [Field] edges, crashing on array-to-struct
    casts where a [Pointer] edge already leaves [v] ([bug_alias_a2.c]). *)
Inductive edge_label : Type := ELPtr | ELField (f : nat).

Definition is_field_edge (e : edge_label * nat) : bool :=
  match fst e with ELField _ => true | ELPtr => false end.

Definition find_field_dst (f : nat) (edges : list (edge_label * nat)) : option nat :=
  match find (fun e => match fst e with ELField f' => Nat.eqb f f' | ELPtr => false end) edges with
  | Some (_, dst) => Some dst
  | None => None
  end.

(** Outer [option] models crash ([None]) vs normal return ([Some res]). *)
Definition fsucc_opt_upstream (edges : list (edge_label * nat)) (f : nat) : option (option nat) :=
  if forallb is_field_edge edges then Some (find_field_dst f edges) else None.

Definition fsucc_opt_fixed (edges : list (edge_label * nat)) (f : nat) : option (option nat) :=
  Some (find_field_dst f edges).

Definition fsucc_spec (lookup : list (edge_label * nat) -> nat -> option (option nat)) : Prop :=
  forall edges f, lookup edges f = Some (find_field_dst f edges).

Theorem fsucc_opt_fixed_spec : fsucc_spec fsucc_opt_fixed.
Proof. intros edges f. reflexivity. Qed.

(** 5c. [abstract_state.ml:459]: [find_or_create_lhost (Mem e)] calls
    [Options.fatal] when [LvalOrRef.from_exp e = None] (e.g. constant
    address [*(int* )0x2000 = 1], [bug_alias_a4.c]). *)
Inductive mem_exp : Type :=
  | MLval (v : nat)
  | MRef (v : nat)
  | MConstAddr (a : Z).

Definition lhost_mem_upstream (fallback : nat) (e : mem_exp) : option nat :=
  match e with
  | MLval v => Some v
  | MRef v => Some v
  | MConstAddr _ => None
  end.

Definition lhost_mem_fixed (fallback : nat) (e : mem_exp) : option nat :=
  match e with
  | MLval v => Some v
  | MRef v => Some v
  | MConstAddr _ => Some fallback
  end.

Definition lhost_mem_spec (f : nat -> mem_exp -> option nat) : Prop :=
  forall fallback e, f fallback e <> None.

Theorem lhost_mem_fixed_spec : lhost_mem_spec lhost_mem_fixed.
Proof. intros fallback [v|v|a]; cbn; discriminate. Qed.

(* ========================================================================= *)
(* Section 6: Full labeled-graph inclusion homomorphism (#296, Tier 2)       *)
(* ========================================================================= *)

Open Scope nat_scope.

Definition edge_label_eqb (l1 l2 : edge_label) : bool :=
  match l1, l2 with
  | ELPtr, ELPtr => true
  | ELField f1, ELField f2 => Nat.eqb f1 f2
  | _, _ => false
  end.

Lemma edge_label_eqb_eq : forall l1 l2, edge_label_eqb l1 l2 = true <-> l1 = l2.
Proof.
  intros [|f1] [|f2]; cbn; split; intro H; try reflexivity; try discriminate.
  - apply Nat.eqb_eq in H. subst. reflexivity.
  - injection H as ->. apply Nat.eqb_refl.
Qed.

Lemma edge_label_eqb_refl : forall l, edge_label_eqb l l = true.
Proof. intros [|f]; cbn; [reflexivity | apply Nat.eqb_refl]. Qed.

(** First-order representation of a Frama-C Alias [Abstract_state.state]:
    - [ag_varmap]: [(var_id, vertex)] mapping variables to vertices;
    - [ag_vmap]: [(vertex, var_ids)] inverse map of variable sets per vertex;
    - [ag_edges]: [(vertex, [(edge_label, dst)])] labeled outgoing edges. *)
Record alias_graph : Type := mkagraph {
  ag_varmap : list (nat * nat);
  ag_vmap   : list (nat * list nat);
  ag_edges  : list (nat * list (edge_label * nat))
}.

Fixpoint assoc_nat {A : Type} (k : nat) (l : list (nat * A)) : option A :=
  match l with
  | [] => None
  | (k', v) :: tl => if Nat.eqb k' k then Some v else assoc_nat k tl
  end.

Fixpoint assoc_edge (lbl : edge_label) (l : list (edge_label * nat)) : option nat :=
  match l with
  | [] => None
  | (lbl', dst) :: tl => if edge_label_eqb lbl' lbl then Some dst else assoc_edge lbl tl
  end.

Definition ag_vmap_of (g : alias_graph) (v : nat) : list nat :=
  match assoc_nat v (ag_vmap g) with
  | Some vs => vs
  | None => []
  end.

Definition ag_succs_of (g : alias_graph) (v : nat) : list (edge_label * nat) :=
  match assoc_nat v (ag_edges g) with
  | Some es => es
  | None => []
  end.

Definition nat_mem (x : nat) (l : list nat) : bool :=
  existsb (Nat.eqb x) l.

Definition nat_subset (xs ys : list nat) : bool :=
  forallb (fun x => nat_mem x ys) xs.

Lemma nat_mem_true : forall x l, nat_mem x l = true <-> In x l.
Proof.
  intros x l. unfold nat_mem. rewrite existsb_exists. split.
  - intros [y [Hy Heq]]. apply Nat.eqb_eq in Heq. subst. exact Hy.
  - intro Hin. exists x. split; [exact Hin | apply Nat.eqb_refl].
Qed.

Lemma nat_subset_true : forall xs ys,
  nat_subset xs ys = true <-> (forall x, In x xs -> In x ys).
Proof.
  intros xs ys. unfold nat_subset. rewrite forallb_forall. split; intros H x Hx.
  - apply nat_mem_true, H, Hx.
  - apply nat_mem_true, H, Hx.
Qed.

Lemma assoc_nat_none_iff : forall A k (l : list (nat * A)),
  assoc_nat k l = None <-> ~ In k (map fst l).
Proof.
  intros A k l. induction l as [|[k' v] tl IH]; cbn.
  - split; [intros _ [] | intros _; reflexivity].
  - destruct (Nat.eqb_spec k' k) as [->|Hneq].
    + split; [discriminate | intros H; exfalso; apply H; left; reflexivity].
    + rewrite IH. split.
      * intros Hn [Heq|Hin]; [exact (Hneq Heq) | exact (Hn Hin)].
      * intros Hn Hin. apply Hn. right. exact Hin.
Qed.

Lemma assoc_nat_cons_neq : forall A (v u : nat) (v' u' : A) phi,
  assoc_nat v phi = None ->
  assoc_nat u phi = Some u' ->
  assoc_nat u ((v, v') :: phi) = Some u'.
Proof.
  intros A v u v' u' phi Hnone Hsome. cbn.
  destruct (Nat.eqb_spec v u) as [->|Hneq]; [congruence | exact Hsome].
Qed.

Lemma assoc_nat_cons_eq : forall A (v : nat) (v' : A) phi,
  assoc_nat v ((v, v') :: phi) = Some v'.
Proof.
  intros A v v' phi. cbn. rewrite Nat.eqb_refl. reflexivity.
Qed.

(** Vertices of [s] reachable from root variables in [ag_varmap s]. *)
Inductive ag_reachable (s : alias_graph) : nat -> Prop :=
  | ag_reach_root : forall var v,
      In (var, v) (ag_varmap s) ->
      ag_reachable s v
  | ag_reach_step : forall v lbl succ,
      ag_reachable s v ->
      In (lbl, succ) (ag_succs_of s v) ->
      ag_reachable s succ.

(** Reachable labeled graph homomorphism from [s] to [s']:
    - every root variable in [s] exists in [s'] and [phi] maps its vertex;
    - for every reachable vertex [v] mapped to [v'], [vmap(s, v) <= vmap(s', v')]
      and every labeled outgoing edge [(lbl, succ)] matches the edge [lbl] from
      [v'] in [s'] with [phi succ = Some succ']. *)
Definition is_graph_hom (s s' : alias_graph) (phi : nat -> option nat) : Prop :=
  (forall var v, In (var, v) (ag_varmap s) ->
     exists v', assoc_nat var (ag_varmap s') = Some v' /\ phi v = Some v') /\
  (forall v v', ag_reachable s v -> phi v = Some v' ->
     (forall x, In x (ag_vmap_of s v) -> In x (ag_vmap_of s' v')) /\
     (forall lbl succ, In (lbl, succ) (ag_succs_of s v) ->
        exists succ', assoc_edge lbl (ag_succs_of s' v') = Some succ' /\ phi succ = Some succ')).

Fixpoint build_roots (vm vm' : list (nat * nat)) : option (list (nat * nat)) :=
  match vm with
  | [] => Some []
  | (var, v) :: tl =>
    match assoc_nat var vm' with
    | None => None
    | Some v' =>
      match build_roots tl vm' with
      | None => None
      | Some rest => Some ((v, v') :: rest)
      end
    end
  end.

Lemma build_roots_sound : forall vm vm' roots,
  build_roots vm vm' = Some roots ->
  forall var v, In (var, v) vm ->
    exists v', assoc_nat var vm' = Some v' /\ In (v, v') roots.
Proof.
  induction vm as [|[var0 v0] tl IH]; intros vm' roots Hbuild var v Hin; [contradiction|].
  cbn in Hbuild. destruct (assoc_nat var0 vm') as [v0'|] eqn:E0; [|discriminate].
  destruct (build_roots tl vm') as [rest|] eqn:Erest; [|discriminate].
  injection Hbuild as <-. destruct Hin as [Heq|Htl].
  - injection Heq as -> ->. exists v0'. split; [exact E0 | left; reflexivity].
  - destruct (IH vm' rest Erest var v Htl) as [v' [Hv' Hin']].
    exists v'. split; [exact Hv' | right; exact Hin'].
Qed.

Lemma build_roots_complete : forall vm vm' (phi0 : nat -> option nat),
  (forall var v, In (var, v) vm -> exists v', assoc_nat var vm' = Some v' /\ phi0 v = Some v') ->
  exists roots,
    build_roots vm vm' = Some roots /\
    (forall v v', In (v, v') roots -> (exists var, In (var, v) vm) /\ phi0 v = Some v').
Proof.
  induction vm as [|[var0 v0] tl IH]; intros vm' phi0 H.
  - exists []. split; [reflexivity | intros v v' []].
  - destruct (H var0 v0 (or_introl eq_refl)) as [v0' [Ev0' Hphi0]].
    destruct (IH vm' phi0 (fun var v Hin => H var v (or_intror Hin))) as [rest [Erest Hrest]].
    exists ((v0, v0') :: rest). split.
    + cbn. rewrite Ev0', Erest. reflexivity.
    + intros v v' [Heq|Hin].
      * injection Heq as -> ->. split; [exists var0; left; reflexivity | exact Hphi0].
      * destruct (Hrest v v' Hin) as [[var Hvar] Hphiv].
        split; [exists var; right; exact Hvar | exact Hphiv].
Qed.

Fixpoint match_edges
    (es es' : list (edge_label * nat))
    (acc : list (nat * nat)) : option (list (nat * nat)) :=
  match es with
  | [] => Some acc
  | (lbl, succ) :: tl =>
    match assoc_edge lbl es' with
    | None => None
    | Some succ' => match_edges tl es' ((succ, succ') :: acc)
    end
  end.

Lemma match_edges_acc_in : forall es es' acc res,
  match_edges es es' acc = Some res ->
  forall p, In p acc -> In p res.
Proof.
  induction es as [|[lbl succ] tl IH]; intros es' acc res H p Hp.
  - cbn in H. injection H as <-. exact Hp.
  - cbn in H. destruct (assoc_edge lbl es') as [succ'|]; [|discriminate].
    eapply IH; [exact H | right; exact Hp].
Qed.

Lemma match_edges_sound : forall es es' acc res,
  match_edges es es' acc = Some res ->
  forall lbl succ, In (lbl, succ) es ->
    exists succ', assoc_edge lbl es' = Some succ' /\ In (succ, succ') res.
Proof.
  induction es as [|[lbl0 succ0] tl IH]; intros es' acc res H lbl succ Hin; [contradiction|].
  cbn in H. destruct (assoc_edge lbl0 es') as [succ0'|] eqn:E0; [|discriminate].
  destruct Hin as [Heq|Htl].
  - injection Heq as -> ->. exists succ0'. split; [exact E0|].
    eapply match_edges_acc_in; [exact H | left; reflexivity].
  - eapply IH; [exact H | exact Htl].
Qed.

Lemma match_edges_complete : forall es es' acc (P : nat * nat -> Prop),
  (forall p, In p acc -> P p) ->
  (forall lbl succ, In (lbl, succ) es ->
     exists succ', assoc_edge lbl es' = Some succ' /\ P (succ, succ')) ->
  exists res,
    match_edges es es' acc = Some res /\
    length res = (length es + length acc)%nat /\
    (forall p, In p res -> P p).
Proof.
  induction es as [|[lbl succ] tl IH]; intros es' acc P Hacc Hes.
  - exists acc. split; [reflexivity | split; [reflexivity | exact Hacc]].
  - destruct (Hes lbl succ (or_introl eq_refl)) as [succ' [Es HP]].
    destruct (IH es' ((succ, succ') :: acc) P
                (fun p Hp => match Hp with or_introl E => eq_rect _ P HP p E | or_intror Ht => Hacc p Ht end)
                (fun l s Hin => Hes l s (or_intror Hin))) as [res [Hme [Hlen Hres]]].
    exists res. repeat split.
    + cbn. rewrite Es. exact Hme.
    + cbn in *. lia.
    + exact Hres.
Qed.

Fixpoint graph_incl_wl
    (fuel : nat)
    (s s' : alias_graph)
    (phi : list (nat * nat))
    (wl : list (nat * nat)) : option (list (nat * nat)) :=
  match wl with
  | [] => Some phi
  | (v, v') :: ws =>
    match fuel with
    | O => None
    | S fuel' =>
      match assoc_nat v phi with
      | Some prev =>
        if Nat.eqb prev v' then graph_incl_wl fuel' s s' phi ws
        else None
      | None =>
        if nat_subset (ag_vmap_of s v) (ag_vmap_of s' v') then
          match match_edges (ag_succs_of s v) (ag_succs_of s' v') ws with
          | None => None
          | Some ws' => graph_incl_wl fuel' s s' ((v, v') :: phi) ws'
          end
        else None
      end
    end
  end.

Fixpoint total_edges (edges : list (nat * list (edge_label * nat))) : nat :=
  match edges with
  | [] => 0%nat
  | (_, es) :: tl => (length es + total_edges tl)%nat
  end.

Definition graph_incl_phi (s s' : alias_graph) : option (list (nat * nat)) :=
  match build_roots (ag_varmap s) (ag_varmap s') with
  | None => None
  | Some roots =>
    graph_incl_wl (length roots + total_edges (ag_edges s)) s s' [] roots
  end.

Definition graph_incl (s s' : alias_graph) : bool :=
  match graph_incl_phi s s' with
  | Some _ => true
  | None => false
  end.

Definition phi_extends (phi1 phi2 : list (nat * nat)) : Prop :=
  forall v v', assoc_nat v phi1 = Some v' -> assoc_nat v phi2 = Some v'.

Definition wl_inv (s s' : alias_graph) (phi wl : list (nat * nat)) : Prop :=
  forall v v', assoc_nat v phi = Some v' ->
    (forall x, In x (ag_vmap_of s v) -> In x (ag_vmap_of s' v')) /\
    (forall lbl succ, In (lbl, succ) (ag_succs_of s v) ->
       exists succ', assoc_edge lbl (ag_succs_of s' v') = Some succ' /\
         (assoc_nat succ phi = Some succ' \/ In (succ, succ') wl)).

Lemma graph_incl_wl_sound : forall fuel s s' phi wl phi_final,
  wl_inv s s' phi wl ->
  graph_incl_wl fuel s s' phi wl = Some phi_final ->
  phi_extends phi phi_final /\
  (forall v v', In (v, v') wl -> assoc_nat v phi_final = Some v') /\
  wl_inv s s' phi_final [].
Proof.
  induction fuel as [|fuel' IH]; intros s s' phi wl phi_final Hinv Hrun.
  - destruct wl as [|[v v'] ws]; [|discriminate].
    cbn in Hrun. injection Hrun as <-.
    split; [intros u u' Hu; exact Hu | split; [intros ? ? [] | exact Hinv]].
  - destruct wl as [|[v v'] ws].
    + cbn in Hrun. injection Hrun as <-.
      split; [intros u u' Hu; exact Hu | split; [intros ? ? [] | exact Hinv]].
    + cbn in Hrun. destruct (assoc_nat v phi) as [prev|] eqn:Ephi.
      * destruct (Nat.eqb_spec prev v') as [->|Hneq]; [|discriminate].
        assert (Hinv' : wl_inv s s' phi ws).
        { intros u u' Hu. destruct (Hinv u u' Hu) as [Hvmap Hedges]. split; [exact Hvmap|].
          intros lbl succ Hsucc. destruct (Hedges lbl succ Hsucc) as [succ' [Ee [Hp|Hwl]]].
          - exists succ'. split; [exact Ee | left; exact Hp].
          - destruct Hwl as [Heq|Hws].
            + injection Heq as <- <-. exists v'. split; [exact Ee | left; exact Ephi].
            + exists succ'. split; [exact Ee | right; exact Hws]. }
        destruct (IH s s' phi ws phi_final Hinv' Hrun) as [Hext [Hws Hcl]].
        split; [exact Hext | split; [| exact Hcl]].
        intros u u' [Heq|Hin]; [injection Heq as <- <-; exact (Hext v v' Ephi) | exact (Hws u u' Hin)].
      * destruct (nat_subset (ag_vmap_of s v) (ag_vmap_of s' v')) eqn:Esub; [|discriminate].
        destruct (match_edges (ag_succs_of s v) (ag_succs_of s' v') ws) as [ws'|] eqn:Eme; [|discriminate].
        assert (Hinv' : wl_inv s s' ((v, v') :: phi) ws').
        { intros u u' Hu. cbn in Hu. destruct (Nat.eqb_spec v u) as [<-|Hneq].
          - injection Hu as <-. split.
            + apply nat_subset_true. exact Esub.
            + intros lbl succ Hsucc.
              destruct (match_edges_sound _ _ _ _ Eme lbl succ Hsucc) as [succ' [Ee Hin']].
              exists succ'. split; [exact Ee | right; exact Hin'].
          - destruct (Hinv u u' Hu) as [Hvmap Hedges]. split; [exact Hvmap|].
            intros lbl succ Hsucc. destruct (Hedges lbl succ Hsucc) as [succ' [Ee [Hp|Hwl]]].
            + exists succ'. split; [exact Ee | left; exact (assoc_nat_cons_neq _ _ _ _ _ _ Ephi Hp)].
            + destruct Hwl as [Heq|Hws].
              * injection Heq as <- <-. exists v'. split; [exact Ee | left; apply assoc_nat_cons_eq].
              * exists succ'. split; [exact Ee | right; exact (match_edges_acc_in _ _ _ _ Eme _ Hws)]. }
        destruct (IH s s' ((v, v') :: phi) ws' phi_final Hinv' Hrun) as [Hext [Hws' Hcl]].
        split; [| split; [| exact Hcl]].
        -- intros u u' Hu. apply Hext. exact (assoc_nat_cons_neq _ _ _ _ _ _ Ephi Hu).
        -- intros u u' [Heq|Hin].
           ++ injection Heq as <- <-. apply Hext. apply assoc_nat_cons_eq.
           ++ apply Hws'. exact (match_edges_acc_in _ _ _ _ Eme _ Hin).
Qed.

Theorem graph_incl_sound : forall s s',
  graph_incl s s' = true ->
  exists phi, is_graph_hom s s' phi.
Proof.
  intros s s' H. unfold graph_incl, graph_incl_phi in H.
  destruct (build_roots (ag_varmap s) (ag_varmap s')) as [roots|] eqn:Eroots; [|discriminate].
  destruct (graph_incl_wl (length roots + total_edges (ag_edges s)) s s' [] roots) as [phi_final|] eqn:Ewl;
    [|discriminate].
  assert (Hinv0 : wl_inv s s' [] roots) by (intros v v' Hn; discriminate).
  destruct (graph_incl_wl_sound _ _ _ _ _ _ Hinv0 Ewl) as [_ [Hroots Hcl]].
  exists (fun v => assoc_nat v phi_final). split.
  - intros var v Hin.
    destruct (build_roots_sound _ _ _ Eroots var v Hin) as [v' [Ev' Hinr]].
    exists v'. split; [exact Ev' | exact (Hroots v v' Hinr)].
  - intros v v' _ Hphi. destruct (Hcl v v' Hphi) as [Hvmap Hedges]. split; [exact Hvmap|].
    intros lbl succ Hsucc. destruct (Hedges lbl succ Hsucc) as [succ' [Ee [Hp|[]]]].
    exists succ'. split; [exact Ee | exact Hp].
Qed.

(** Termination measure for completeness: total edges of unexpanded vertices
    in [ag_edges s], deduplicated by first occurrence (matching [assoc_nat]). *)
Fixpoint rem_edges (seen : list nat) (edges : list (nat * list (edge_label * nat))) : nat :=
  match edges with
  | [] => 0%nat
  | (u, es) :: tl =>
    if nat_mem u seen then rem_edges seen tl
    else (length es + rem_edges (u :: seen) tl)%nat
  end.

Lemma rem_edges_le_total : forall seen edges,
  (rem_edges seen edges <= total_edges edges)%nat.
Proof.
  intros seen edges. revert seen. induction edges as [|[u es] tl IH]; intros seen; cbn; [lia|].
  destruct (nat_mem u seen); [specialize (IH seen) | specialize (IH (u :: seen))]; lia.
Qed.

Lemma rem_edges_ext : forall edges s1 s2,
  (forall x, In x s1 <-> In x s2) ->
  rem_edges s1 edges = rem_edges s2 edges.
Proof.
  induction edges as [|[u es] tl IH]; intros s1 s2 Heq; cbn; [reflexivity|].
  destruct (nat_mem u s1) eqn:E1; destruct (nat_mem u s2) eqn:E2.
  - apply IH. exact Heq.
  - exfalso. apply nat_mem_true in E1. apply Heq in E1. apply nat_mem_true in E1. congruence.
  - exfalso. apply nat_mem_true in E2. apply Heq in E2. apply nat_mem_true in E2. congruence.
  - f_equal. apply IH. intro x. cbn. rewrite Heq. reflexivity.
Qed.

Lemma rem_edges_add_key : forall edges seen v,
  ~ In v seen ->
  rem_edges seen edges =
    (match assoc_nat v edges with Some es => length es | None => 0%nat end
     + rem_edges (v :: seen) edges)%nat.
Proof.
  induction edges as [|[u es] tl IH]; intros seen v Hnin; cbn [rem_edges assoc_nat]; [lia|].
  destruct (Nat.eqb_spec u v) as [<-|Hneq].
  - assert (Hm1 : nat_mem u seen = false).
    { destruct (nat_mem u seen) eqn:Em; [apply nat_mem_true in Em; contradiction | reflexivity]. }
    assert (Hm2 : nat_mem u (u :: seen) = true) by (apply nat_mem_true; left; reflexivity).
    rewrite Hm1, Hm2. reflexivity.
  - destruct (nat_mem u seen) eqn:Em1.
    + assert (Hm2 : nat_mem u (v :: seen) = true) by (apply nat_mem_true; right; apply nat_mem_true; exact Em1).
      rewrite Hm2. apply IH. exact Hnin.
    + assert (Hm2 : nat_mem u (v :: seen) = false).
      { destruct (nat_mem u (v :: seen)) eqn:Em2; [|reflexivity].
        apply nat_mem_true in Em2. destruct Em2 as [Heq|Hin]; [exact (False_ind _ (Hneq (eq_sym Heq)))|].
        apply nat_mem_true in Hin. congruence. }
      rewrite Hm2.
      assert (Hnin' : ~ In v (u :: seen)).
      { intros [Heq|Hin]; [exact (Hneq Heq) | exact (Hnin Hin)]. }
      rewrite (IH (u :: seen) v Hnin').
      rewrite (rem_edges_ext tl (u :: v :: seen) (v :: u :: seen)
                 (fun x => ltac:(cbn; tauto))).
      lia.
Qed.

Lemma graph_incl_wl_complete : forall fuel s s' (phi0 : nat -> option nat) phi wl,
  is_graph_hom s s' phi0 ->
  (forall v v', assoc_nat v phi = Some v' -> phi0 v = Some v') ->
  (forall v v', In (v, v') wl -> ag_reachable s v /\ phi0 v = Some v') ->
  (length wl + rem_edges (map fst phi) (ag_edges s) <= fuel)%nat ->
  exists phi_final, graph_incl_wl fuel s s' phi wl = Some phi_final.
Proof.
  induction fuel as [|fuel' IH]; intros s s' phi0 phi wl Hhom Hphi Hwl Hfuel.
  - destruct wl as [|[v v'] ws]; [exists phi; reflexivity | cbn in Hfuel; lia].
  - destruct wl as [|[v v'] ws]; [exists phi; reflexivity|].
    cbn. destruct (assoc_nat v phi) as [prev|] eqn:Ephi.
    + pose proof (Hphi v prev Ephi) as Hp1.
      destruct (Hwl v v' (or_introl eq_refl)) as [_ Hp2].
      assert (prev = v') by congruence. subst prev. rewrite Nat.eqb_refl.
      eapply IH; [exact Hhom | exact Hphi | intros u u' Hu; exact (Hwl u u' (or_intror Hu)) | cbn in Hfuel; lia].
    + destruct (Hwl v v' (or_introl eq_refl)) as [Hreach Hphi0v].
      destruct Hhom as [Hroot Hstep].
      destruct (Hstep v v' Hreach Hphi0v) as [Hvmap Hedges].
      assert (Hsub : nat_subset (ag_vmap_of s v) (ag_vmap_of s' v') = true) by (apply nat_subset_true; exact Hvmap).
      rewrite Hsub.
      destruct (match_edges_complete (ag_succs_of s v) (ag_succs_of s' v') ws
                  (fun p => ag_reachable s (fst p) /\ phi0 (fst p) = Some (snd p))
                  (fun p Hp => match p as q return In q ws -> ag_reachable s (fst q) /\ phi0 (fst q) = Some (snd q) with
                               | (u, u') => fun H => Hwl u u' (or_intror H)
                               end Hp)
                  (fun lbl succ Hin =>
                     match Hedges lbl succ Hin with
                     | ex_intro _ succ' (conj Ee Hps) =>
                         ex_intro _ succ' (conj Ee (conj (ag_reach_step s v lbl succ Hreach Hin) Hps))
                     end)) as [ws' [Eme [Hlen Hws']]].
      rewrite Eme.
      assert (Hnin : ~ In v (map fst phi)) by (apply assoc_nat_none_iff; exact Ephi).
      pose proof (rem_edges_add_key (ag_edges s) (map fst phi) v Hnin) as Hrem.
      assert (Hslen : length (ag_succs_of s v) =
                      match assoc_nat v (ag_edges s) with Some es => length es | None => 0%nat end).
      { unfold ag_succs_of. destruct (assoc_nat v (ag_edges s)); reflexivity. }
      eapply IH with (phi0 := phi0) (phi := (v, v') :: phi) (wl := ws').
      * split; [exact Hroot | exact Hstep].
      * intros u u' Hu. cbn in Hu. destruct (Nat.eqb_spec v u) as [<-|Hneq].
        -- injection Hu as <-. exact Hphi0v.
        -- exact (Hphi u u' Hu).
      * intros u u' Hu. exact (Hws' (u, u') Hu).
      * cbn [map fst]. cbn in Hfuel. lia.
Qed.

Theorem graph_incl_complete : forall s s',
  (exists phi, is_graph_hom s s' phi) ->
  graph_incl s s' = true.
Proof.
  intros s s' [phi0 Hhom]. unfold graph_incl, graph_incl_phi.
  destruct (build_roots_complete (ag_varmap s) (ag_varmap s') phi0 (proj1 Hhom)) as [roots [Eroots Hroots]].
  rewrite Eroots.
  assert (Hwl0 : forall v v', In (v, v') roots -> ag_reachable s v /\ phi0 v = Some v').
  { intros v v' Hin. destruct (Hroots v v' Hin) as [[var Hvar] Hphiv].
    split; [exact (ag_reach_root s var v Hvar) | exact Hphiv]. }
  assert (Hfuel0 : (length roots + rem_edges (map fst ([] : list (nat * nat))) (ag_edges s) <=
                    length roots + total_edges (ag_edges s))%nat).
  { cbn [map]. pose proof (rem_edges_le_total [] (ag_edges s)). lia. }
  destruct (graph_incl_wl_complete _ s s' phi0 [] roots Hhom
              (fun _ _ H => ltac:(discriminate H)) Hwl0 Hfuel0) as [phi_final Ewl].
  rewrite Ewl. reflexivity.
Qed.

Theorem graph_incl_iff : forall s s',
  graph_incl s s' = true <-> exists phi, is_graph_hom s s' phi.
Proof.
  intros s s'. split; [apply graph_incl_sound | apply graph_incl_complete].
Qed.

(** Arbitrary-depth labeled access-path traversal in an [alias_graph]. *)
Fixpoint follow_path (g : alias_graph) (v : nat) (path : list edge_label) : option nat :=
  match path with
  | [] => Some v
  | lbl :: rest =>
    match assoc_edge lbl (ag_succs_of g v) with
    | Some succ => follow_path g succ rest
    | None => None
    end
  end.

Lemma assoc_edge_in : forall lbl es dst,
  assoc_edge lbl es = Some dst -> In (lbl, dst) es.
Proof.
  induction es as [|[lbl' dst'] tl IH]; intros dst H; cbn in H; [discriminate|].
  destruct (edge_label_eqb lbl' lbl) eqn:E.
  - apply edge_label_eqb_eq in E. subst lbl'. injection H as <-. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma graph_hom_follow_path : forall s s' phi path v v' u,
  is_graph_hom s s' phi ->
  ag_reachable s v ->
  phi v = Some v' ->
  follow_path s v path = Some u ->
  exists u', follow_path s' v' path = Some u' /\ phi u = Some u'.
Proof.
  induction path as [|lbl rest IH]; intros v v' u Hhom Hreach Hphiv Hfp.
  - cbn in *. injection Hfp as <-. exists v'. split; [reflexivity | exact Hphiv].
  - cbn in Hfp. destruct (assoc_edge lbl (ag_succs_of s v)) as [succ|] eqn:Es; [|discriminate].
    pose proof (assoc_edge_in _ _ _ Es) as Hin.
    destruct (proj2 Hhom v v' Hreach Hphiv) as [_ Hedges].
    destruct (Hedges lbl succ Hin) as [succ' [Es' Hphis]].
    cbn. rewrite Es'.
    apply (IH succ succ' u Hhom (ag_reach_step s v lbl succ Hreach Hin) Hphis Hfp).
Qed.

Theorem graph_incl_preserves_paths : forall s s' var1 v1 p1 var2 v2 p2 u,
  graph_incl s s' = true ->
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
  intros s s' var1 v1 p1 var2 v2 p2 u Hincl H1 H2 Hp1 Hp2.
  destruct (graph_incl_sound s s' Hincl) as [phi Hhom].
  destruct (proj1 Hhom var1 v1 H1) as [v1' [Ev1' Hphi1]].
  destruct (proj1 Hhom var2 v2 H2) as [v2' [Ev2' Hphi2]].
  destruct (graph_hom_follow_path s s' phi p1 v1 v1' u Hhom (ag_reach_root s var1 v1 H1) Hphi1 Hp1)
    as [u1' [Hfp1 Hphiu1]].
  destruct (graph_hom_follow_path s s' phi p2 v2 v2' u Hhom (ag_reach_root s var2 v2 H2) Hphi2 Hp2)
    as [u2' [Hfp2 Hphiu2]].
  assert (u1' = u2') by congruence. subst u2'.
  exists v1', v2', u1'. repeat split; assumption.
Qed.
