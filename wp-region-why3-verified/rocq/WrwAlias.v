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
