(** * NegativeWitnesses: refutations of the live Region / Alias / WP-memory defects

    For every defect confirmed live on Frama-C 35.0~~dev (Bromine, commit
    438c6df4c2) by [../diff/run_diff.sh], this file proves a pair:
    - [refute_buggy_<stem>]: the faithful model of the upstream rule
      violates its specification (stated as a negation);
    - [fixed_<stem>_satisfies_spec]: the verified rule satisfies it.
    The general theorems behind the fixed side are
    [WrwPointsTo.exec_sound], [WrwRegion.included_fixed_spec],
    [WrwRegion.region_fixed_sound] and [WrwWhy3Mem.memcpy_fixed_spec].

    Catalogue (one line per defect; parsed by verify.sh gate 6):

    WITNESS stem=membytes_memcpy_length class=bug lines=plugins/wp/share/why3/frama_c_wp/membytes_le.mlw:1538-1552,plugins/wp/share/why3/frama_c_wp/membytes_be.mlw:1538-1552,plugins/wp/src/MemLoader.ml:526-545 diff=bug_membytes_memcpy_length
    WITNESS stem=region_field_included class=bug lines=plugins/region/src/memory.ml:690-714,plugins/region/src/memory.ml:662 diff=bug_region_field_included
    WITNESS stem=region_formals_separated class=bug lines=plugins/region/src/code.ml:264,plugins/wp/src/MemRegion.ml:430 diff=bug_region_formals_separated
    WITNESS stem=region_global_init class=bug lines=plugins/region/src/code.ml,plugins/region/src/analysis.ml diff=bug_region_global_init
    WITNESS stem=region_uintptr_roundtrip class=bug lines=plugins/region/src/code.ml:73,plugins/region/src/code.ml:28 diff=bug_region_uintptr_roundtrip
    WITNESS stem=region_bytecopy_pointer class=bug lines=plugins/region/src/annot.ml:107 diff=bug_region_bytecopy_pointer
    WITNESS stem=wp_from_nothing class=bug lines=plugins/region/src/annot.ml:55 diff=bug_wp_from_nothing
    WITNESS stem=memval_may_must class=bug lines=plugins/wp/src/MemVal.ml:637,plugins/wp/src/MemVal.ml:641,plugins/wp/src/MemVal.ml:540 diff=bug_memval_may_must
    WITNESS stem=region_crashes class=bug lines=plugins/region/src/guards.ml:58,plugins/region/src/ranges.ml:34,plugins/region/src/fields.ml diff=bug_region_crashes
    WITNESS stem=zeroalias_array_crash class=bug lines=plugins/wp/src/MemZeroAlias.ml:73 diff=bug_zeroalias_array_crash
    WITNESS stem=alias_crashes class=bug lines=plugins/alias/src/abstract_state.ml:821,plugins/alias/src/abstract_state.ml:46,plugins/alias/src/abstract_state.ml:459 diff=bug_alias_crashes
    WITNESS stem=alias_struct_copy class=bug lines=plugins/alias/src/abstract_state.ml:618-635 diff=bug_alias_struct_copy
    WITNESS stem=alias_union_fields class=bug lines=plugins/alias/src/abstract_state.ml diff=bug_alias_union_fields
    WITNESS stem=alias_global_summary class=bug lines=plugins/alias/src/abstract_state.ml:870-912 diff=bug_alias_global_summary
    WITNESS stem=alias_loop_fixpoint class=bug lines=plugins/alias/src/abstract_state.ml:647 diff=bug_alias_loop_fixpoint
    WITNESS stem=alias_first_member_cast class=bug lines=plugins/alias/src/simplified.ml,plugins/alias/src/abstract_state.ml diff=bug_alias_first_member_cast
    WITNESS stem=float_codec_lemmas class=design lines=plugins/wp/src/MemBytes.ml:443-493 diff=none
    WITNESS stem=addr_int_pigeonhole class=design lines=plugins/wp/share/why3/frama_c_wp/memaddr.mlw:133-146,plugins/wp/src/MemBytes.ml:885-895 diff=none
    WITNESS stem=literals_signed_char class=cand lines=plugins/wp/src/Cstring.ml:54-58,plugins/wp/src/MemBytes.ml:745-761 diff=none

    The [design] entries are inconsistencies of admitted lemmas proved on
    the model but not shown reachable by the provers live; the [cand]
    entry is a rejected candidate (WP keeps the literal and the signed
    read apart live).

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Lia Bool List.
From WpRegionWhy3Verified Require Import WrwWhy3Int WrwWhy3Mem WrwPointsTo WrwRegion WrwAlias.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* #282: membytes memcpy length                                              *)
(* ========================================================================= *)

Theorem fixed_membytes_memcpy_length_satisfies_spec : memcpy_spec memcpy_fixed.
Proof. exact memcpy_fixed_spec. Qed.

(** [assigns t[2..3]]: target and source at offset 2, size 2; the upstream
    copy is empty. *)
Theorem refute_buggy_membytes_memcpy_length : ~ memcpy_spec memcpy_upstream.
Proof.
  intros H. specialize (H (fun _ _ => 0) (mkaddr 1 2) (fun _ _ => 7) (mkaddr 1 2) 2 2 ltac:(lia)).
  cbv in H. discriminate.
Qed.

(** The admitted framing lemma [read_uint8_copy_sep] is false with the
    shipped [memcpy] (S1 witness: [ac = {c,-1}], [size = 1]). *)
Theorem refute_buggy_membytes_memcpy_length_copy_sep : ~ copy_sep_lemma memcpy_upstream.
Proof.
  intros H. specialize (H (fun _ _ => 5) (fun _ _ => 7) 1 (mkaddr 1 1) (mkaddr 1 0) (mkaddr 2 (-1))).
  assert (Hs : separated (mkaddr 1 1) 1 (mkaddr 1 0) 1) by (unfold separated; cbn; lia).
  specialize (H Hs). cbv in H. discriminate.
Qed.

Theorem fixed_membytes_memcpy_length_copy_sep_satisfies_spec : copy_sep_lemma memcpy_fixed.
Proof. exact memcpy_fixed_copy_sep. Qed.

(* ========================================================================= *)
(* #283: region included / separated depth pruning                           *)
(* ========================================================================= *)

Definition separated_spec (incl : rgraph -> nat -> nat -> bool) : Prop :=
  forall g r1 r2, rg_wf g -> separated_r incl g r1 r2 = true -> ~ reach g r1 r2 /\ ~ reach g r2 r1.

Theorem fixed_region_field_included_satisfies_spec : separated_spec included_fixed.
Proof. intros g r1 r2 Hw H. apply separated_fixed_sound; assumption. Qed.

Theorem refute_buggy_region_field_included : ~ separated_spec included_upstream.
Proof.
  intros H. destruct (H g_field 1%nat 0%nat g_field_wf separated_upstream_g_field) as [H1 _].
  apply H1, g_field_reach.
Qed.

(* ========================================================================= *)
(* Entry bindings: #284 (formals) and #285 (global initializers)             *)
(* ========================================================================= *)

(** An analysis of a function body with entry bindings (formal :=
    actual, or global := initializer). Specification: every run from the
    bindings keeps separated pointee regions disjoint. *)
Definition entry_spec (an : list (cell * pexp) -> list stmt -> sol -> Prop) : Prop :=
  forall inits body s, an inits body s ->
  forall p q a b, exec (init_state inits) body p = VPtr a -> exec (init_state inits) body q = VPtr b ->
    pt s (rg s p) <> pt s (rg s q) -> a <> b.

(** A cell [x] and the target of [p] in different regions are distinct. *)
Definition entry_cell_spec (an : list (cell * pexp) -> list stmt -> sol -> Prop) : Prop :=
  forall inits body s, an inits body s ->
  forall p x a, exec (init_state inits) body p = VPtr a -> pt s (rg s p) <> rg s x -> a <> x.

Definition an_upstream (inits : list (cell * pexp)) (body : list stmt) (s : sol) : Prop :=
  region_sat_upstream s inits body.
Definition an_fixed (inits : list (cell * pexp)) (body : list stmt) (s : sol) : Prop :=
  region_sat_fixed s inits body.

Theorem fixed_region_formals_separated_satisfies_spec : entry_spec an_fixed.
Proof.
  intros inits body s Hs p q a b Ha Hb Hn. exact (region_fixed_sound s inits body p q a b Hs Ha Hb Hn).
Qed.

(** [f(&x, &x)]: formals [p = 0], [q = 1], [x = 2]; body [*p = 1; *q = 2]. *)
Definition sol_distinct : sol := mksol (fun c => c) (fun n => (n + 10)%nat).

Theorem refute_buggy_region_formals_separated : ~ entry_spec an_upstream.
Proof.
  intros H. apply (H [(0%nat, EAddr 2%nat); (1%nat, EAddr 2%nat)] [SStore 0%nat (EInt 1); SStore 1%nat (EInt 2)]
                     sol_distinct) with (p := 0%nat) (q := 1%nat) (a := 2%nat) (b := 2%nat); try reflexivity.
  - repeat constructor.
  - cbn. discriminate.
Qed.

Theorem fixed_region_global_init_satisfies_spec : entry_cell_spec an_fixed.
Proof. intros inits body s Hs p x a Ha Hn. exact (region_fixed_sound_cell s inits body p x a Hs Ha Hn). Qed.

(** [int x; int *g = &x;] then [x = 0; *g = 1;]: [g = 0], [x = 1]. *)
Theorem refute_buggy_region_global_init : ~ entry_cell_spec an_upstream.
Proof.
  intros H. apply (H [(0%nat, EAddr 1%nat)] [SAssign 1%nat (EInt 0); SStore 0%nat (EInt 1)] sol_distinct)
    with (p := 0%nat) (x := 1%nat) (a := 1%nat); try reflexivity.
  - repeat constructor.
  - cbn. discriminate.
Qed.

(* ========================================================================= *)
(* Constraint generators: #286, #287, #293                                   *)
(* ========================================================================= *)

Definition gen_spec (gen : sol -> list stmt -> Prop) : Prop :=
  forall s p st0, gen s p -> inv s st0 -> inv s (exec st0 p).

Theorem fixed_region_uintptr_roundtrip_satisfies_spec : gen_spec sat.
Proof. intros s p st0 Hs Hi. apply exec_sound; assumption. Qed.

(** [a = (uintptr_t)&x; q = (int * )a;]: [x = 0], [a = 1], [q = 2]. *)
Theorem refute_buggy_region_uintptr_roundtrip : ~ gen_spec sat_upstream.
Proof.
  intros H. specialize (H sol_distinct [SAssign 1%nat (ERoundTrip (EAddr 0%nat)); SAssign 2%nat (ERoundTrip (ERead 1%nat))]
                         st_zero ltac:(repeat constructor)).
  assert (Hi : inv sol_distinct st_zero) by (intros c d E; discriminate).
  specialize (H Hi 2%nat 0%nat eq_refl). cbn in H. discriminate.
Qed.

Theorem fixed_region_bytecopy_pointer_satisfies_spec : gen_spec sat.
Proof. exact fixed_region_uintptr_roundtrip_satisfies_spec. Qed.

(** [a = &x; b = &y;] then the byte-wise copy of [a] into [b]:
    [x = 0], [y = 1], [a = 2], [b = 3]. *)
Definition sol_bytecopy : sol :=
  mksol (fun c => c) (fun n => match n with 2 => 0 | 3 => 1 | _ => 9 end)%nat.

Theorem refute_buggy_region_bytecopy_pointer : ~ gen_spec sat_alias_upstream.
Proof.
  intros H. specialize (H sol_bytecopy [SAssign 2%nat (EAddr 0%nat); SAssign 3%nat (EAddr 1%nat); SCopy [3%nat] [2%nat]]
                         st_zero ltac:(repeat constructor)).
  assert (Hi : inv sol_bytecopy st_zero) by (intros c d E; discriminate).
  specialize (H Hi 3%nat 0%nat eq_refl). cbn in H. discriminate.
Qed.

Theorem fixed_alias_struct_copy_satisfies_spec : gen_spec sat.
Proof. exact fixed_region_uintptr_roundtrip_satisfies_spec. Qed.

Theorem refute_buggy_alias_struct_copy : ~ gen_spec sat_alias_upstream.
Proof.
  intros H. specialize (H sol_struct_copy prog_struct_copy st_zero sol_struct_copy_upstream).
  assert (Hi : inv sol_struct_copy st_zero) by (intros c d E; discriminate).
  specialize (H Hi 3%nat 2%nat eq_refl). cbn in H. discriminate.
Qed.

(* ========================================================================= *)
(* #288: \from \nothing callee contracts                                     *)
(* ========================================================================= *)

(** A callee contract [assigns c \from \nothing] is implemented by any
    [c = &d] with [d] address-taken. The abstraction of the call is sound
    when its constraints imply those of every implementation. *)
Definition contract_spec (abs : cell -> list cell -> list stmt) : Prop :=
  forall s c taken d, sat s (abs c taken) -> In d taken -> sat s [SAssign c (EAddr d)].

Definition abs_upstream (c : cell) (taken : list cell) : list stmt := [].
Definition abs_fixed (c : cell) (taken : list cell) : list stmt := map (fun d => SAssign c (EAddr d)) taken.

Theorem fixed_wp_from_nothing_satisfies_spec : contract_spec abs_fixed.
Proof.
  intros s c taken d Hs Hd. unfold sat, abs_fixed in *. rewrite Forall_forall in Hs.
  constructor; [|constructor]. apply Hs. apply in_map_iff. exists d. split; [reflexivity | exact Hd].
Qed.

(** [init()] sets [gp = &x]: [gp = 0], [x = 1]. *)
Theorem refute_buggy_wp_from_nothing : ~ contract_spec abs_upstream.
Proof.
  intros H. specialize (H sol_distinct 0%nat [1%nat] 1%nat (Forall_nil _) (or_introl eq_refl)).
  inversion H as [|x l Hx _]. cbn in Hx. discriminate.
Qed.

(* ========================================================================= *)
(* #289: MemVal separated                                                    *)
(* ========================================================================= *)

Definition sep_spec (sep : addr -> Z -> addr -> Z -> bool) : Prop :=
  forall p lp q lq, lp > 0 -> lq > 0 -> (sep p lp q lq = true <-> separated p lp q lq).

(** [MemVal.ml:637]: [base1 = base2 /\ disjoint]. *)
Definition sep_memval_upstream (p : addr) (lp : Z) (q : addr) (lq : Z) : bool :=
  Z.eqb (base p) (base q) && ((offset q + lq <=? offset p) || (offset p + lp <=? offset q)).

Theorem fixed_memval_may_must_satisfies_spec : sep_spec separatedb.
Proof. intros p lp q lq _ _. apply separatedb_spec. Qed.

Theorem refute_buggy_memval_may_must : ~ sep_spec sep_memval_upstream.
Proof.
  intros H. specialize (H (mkaddr 1 0) 4 (mkaddr 2 0) 4 ltac:(lia) ltac:(lia)).
  assert (Hs : separated (mkaddr 1 0) 4 (mkaddr 2 0) 4) by (unfold separated; cbn; lia).
  apply H in Hs. discriminate.
Qed.

(* ========================================================================= *)
(* Crashes: #290, #291, #292                                                 *)
(* ========================================================================= *)

(** Region node construction for the inputs of the crash reproducers:
    [None] is an uncaught exception. *)
Inductive rinput : Type :=
  | RIntToPtr                 (** [*(int* )0x4000 = 1] under [-region] *)
  | RField (off len : Z)      (** a field range; a flexible array member has [len = 0] *)
  | RIncompleteArray          (** [extern int t[];] *)
  | RPlain.

Definition total_spec (f : rinput -> option nat) : Prop := forall i, f i <> None.

Definition region_node_upstream (i : rinput) : option nat :=
  match i with
  | RIntToPtr => None                                     (* Option.get None *)
  | RField _ len => if len <=? 0 then None else Some 1%nat (* Ranges.singleton *)
  | RIncompleteArray => None                              (* SizeOfError *)
  | RPlain => Some 0%nat
  end.

Definition region_node_fixed (i : rinput) : option nat :=
  match i with
  | RIntToPtr => Some 2%nat
  | RField _ len => if len <=? 0 then Some 3%nat else Some 1%nat
  | RIncompleteArray => Some 3%nat
  | RPlain => Some 0%nat
  end.

Theorem fixed_region_crashes_satisfies_spec : total_spec region_node_fixed.
Proof. intros [| off len | |]; cbn; try discriminate. destruct (len <=? 0); discriminate. Qed.

Theorem refute_buggy_region_crashes : ~ total_spec region_node_upstream.
Proof. intros H. apply (H RIntToPtr). reflexivity. Qed.

(** ZeroAlias region paths: [S] (dereference) and [I] (index). [p[0]]
    is [*(p + 0)], path [[S; I]] on an [int] pointee. *)
Inductive rstep : Type := RS | RI.
Inductive robj : Type := OInt | OArray (elt : robj) | OPtr (pointee : robj).

Fixpoint obj_of_path_upstream (o : robj) (path : list rstep) : option robj :=
  match path with
  | [] => Some o
  | RS :: tl => match o with OPtr t => obj_of_path_upstream t tl | _ => None end
  | RI :: tl => match o with OArray t => obj_of_path_upstream t tl | _ => None end
  end.

(** Fixed: an index step on a non-array is pointer arithmetic on the
    current object (offset 0 in the witness). *)
Fixpoint obj_of_path_fixed (o : robj) (path : list rstep) : option robj :=
  match path with
  | [] => Some o
  | RS :: tl => match o with OPtr t => obj_of_path_fixed t tl | _ => None end
  | RI :: tl => match o with OArray t => obj_of_path_fixed t tl | _ => obj_of_path_fixed o tl end
  end.

(** Well-typed paths: every [S] step is applied to a pointer. *)
Fixpoint well_typed (o : robj) (path : list rstep) : Prop :=
  match path with
  | [] => True
  | RS :: tl => match o with OPtr t => well_typed t tl | _ => False end
  | RI :: tl => match o with OArray t => well_typed t tl | _ => well_typed o tl end
  end.

Definition zpath_spec (f : robj -> list rstep -> option robj) : Prop :=
  forall o path, well_typed o path -> f o path <> None.

Theorem fixed_zeroalias_array_crash_satisfies_spec : zpath_spec obj_of_path_fixed.
Proof.
  intros o path. revert o. induction path as [|[] tl IH]; intros o H; cbn in *; [discriminate| |].
  - destruct o; try contradiction. apply IH, H.
  - destruct o; apply IH; exact H.
Qed.

Theorem refute_buggy_zeroalias_array_crash : ~ zpath_spec obj_of_path_upstream.
Proof. intros H. apply (H (OPtr OInt) [RS; RI] I). reflexivity. Qed.

(** Alias: an indirect call binds the actual arguments to the formals
    of every target; upstream asserts equal arity for every target. *)
Definition bind_targets_upstream (nargs : nat) (arities : list nat) : option (list nat) :=
  if forallb (Nat.eqb nargs) arities then Some arities else None.

Definition bind_targets_fixed (nargs : nat) (arities : list nat) : option (list nat) :=
  Some (filter (Nat.eqb nargs) arities).

(** A valid call: at least the called target has the right arity. *)
Definition bind_spec (f : nat -> list nat -> option (list nat)) : Prop :=
  forall nargs arities, In nargs arities ->
    exists l, f nargs arities = Some l /\ In nargs l /\ Forall (fun a => a = nargs) l.

Theorem fixed_alias_crashes_satisfies_spec : bind_spec bind_targets_fixed.
Proof.
  intros nargs arities Hin. exists (filter (Nat.eqb nargs) arities). split; [reflexivity|]. split.
  - apply filter_In. split; [exact Hin | apply Nat.eqb_refl].
  - apply Forall_forall. intros a Ha. apply filter_In in Ha as [_ E]. apply Nat.eqb_eq in E. lia.
Qed.

(** [f1] (arity 1) and [f2] (arity 2) unified into one vertex: [f1(&x)]. *)
Theorem refute_buggy_alias_crashes : ~ bind_spec bind_targets_upstream.
Proof.
  intros H. destruct (H 1%nat [1%nat; 2%nat] (or_introl eq_refl)) as [l [E _]]. discriminate.
Qed.

(* ========================================================================= *)
(* Alias abstraction of lvalues: #294 (unions), #297 (first member)          *)
(* ========================================================================= *)

(** An lvalue: a base variable and a field path. Concretely, every
    member of a union and the first member of a struct start at the same
    byte: the concrete cell is (base, byte offset). *)
Record lval : Type := mklval { lbase : nat; lfields : list nat }.

(** The vertex of an lvalue must depend only on the concrete cell it
    denotes. *)
Definition abs_spec (cellof : lval -> nat * Z) (vertex : lval -> nat * list nat) : Prop :=
  forall l1 l2, cellof l1 = cellof l2 -> vertex l1 = vertex l2.

(** Upstream: one vertex per syntactic field path. *)
Definition vertex_upstream (l : lval) : nat * list nat := (lbase l, lfields l).

(** Verified: the vertex is the concrete cell, encoded. *)
Definition vertex_fixed (cellof : lval -> nat * Z) (l : lval) : nat * list nat :=
  (fst (cellof l), [Z.to_nat (snd (cellof l)); if snd (cellof l) <? 0 then 1%nat else 0%nat]).

Theorem fixed_alias_union_fields_satisfies_spec : forall cellof, abs_spec cellof (vertex_fixed cellof).
Proof. intros cellof l1 l2 E. unfold vertex_fixed. rewrite E. reflexivity. Qed.

(** [union U { int *p; int *q; } u;]: [u.p] (field 0) and [u.q] (field 1)
    are both at byte 0 of [u] (variable 0). *)
Definition cell_union (l : lval) : nat * Z := (lbase l, 0).

Theorem refute_buggy_alias_union_fields : ~ abs_spec cell_union vertex_upstream.
Proof.
  intros H. specialize (H (mklval 0 [0%nat]) (mklval 0 [1%nat]) eq_refl). discriminate.
Qed.

Theorem fixed_alias_first_member_cast_satisfies_spec : forall cellof, abs_spec cellof (vertex_fixed cellof).
Proof. exact fixed_alias_union_fields_satisfies_spec. Qed.

(** [struct O { struct I in; } o;] and [((struct I* )&o)->g]: path [[g]]
    and [o.in.g] path [[in; g]] both denote byte 0 of [o]. *)
Definition cell_first_member (l : lval) : nat * Z := (lbase l, 0).

Theorem refute_buggy_alias_first_member_cast : ~ abs_spec cell_first_member vertex_upstream.
Proof.
  intros H. specialize (H (mklval 0 [1%nat]) (mklval 0 [0%nat; 1%nat]) eq_refl). discriminate.
Qed.

(* ========================================================================= *)
(* #295: summary instantiation of globals                                    *)
(* ========================================================================= *)

(** A summary vertex holding global [g] must be instantiated to the
    caller's vertex of [g]. *)
Definition inst_spec (inst : (nat -> nat) -> (nat -> nat) -> nat -> nat) : Prop :=
  forall (sv cv : nat -> nat) g, inst sv cv (sv g) = cv g.

(** Upstream: only successor edges are copied; the vertex itself is a
    fresh anonymous vertex. *)
Definition inst_upstream (sv cv : nat -> nat) (v : nat) : nat := (1000 + v)%nat.
Definition inst_fixed_on (globals : list nat) (sv cv : nat -> nat) (v : nat) : nat :=
  match find (fun g => Nat.eqb (sv g) v) globals with Some g => cv g | None => (1000 + v)%nat end.

(** For injective summary numberings over the globals in scope. *)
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

Theorem fixed_alias_global_summary_satisfies_spec : forall globals, inst_spec_on globals (inst_fixed_on globals).
Proof.
  intros globals sv cv g Hin Hinj. unfold inst_fixed_on. rewrite (find_inj globals sv g Hin Hinj). reflexivity.
Qed.

(** [int g; int *get(void) { return &g; }]: one global. *)
Theorem refute_buggy_alias_global_summary : ~ inst_spec_on [0%nat] inst_upstream.
Proof.
  intros H. specialize (H (fun x => x) (fun x => x) 0%nat (or_introl eq_refl)).
  assert (Hinj : forall g1 g2, In g1 [0%nat] -> In g2 [0%nat] -> g1 = g2 -> g1 = g2) by auto.
  specialize (H Hinj). discriminate.
Qed.

(* ========================================================================= *)
(* #296: loop fixpoint inclusion test                                        *)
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

(** Upstream [is_included]: first-level edges only. *)
Definition incl_upstream (vars : list nat) (maxd : nat) (s s' : astate) : bool :=
  depth_ok vars s s' 0 && depth_ok vars s s' 1.

Definition incl_fixed (vars : list nat) (maxd : nat) (s s' : astate) : bool :=
  forallb (depth_ok vars s s') (seq 0 (S maxd)).

Theorem fixed_alias_loop_fixpoint_satisfies_spec : incl_spec incl_fixed.
Proof.
  intros vars maxd s s' H v1 v2 d H1 H2 Hd E. unfold incl_fixed in H. rewrite forallb_forall in H.
  specialize (H d ltac:(apply in_seq; lia)). unfold depth_ok in H. rewrite forallb_forall in H.
  specialize (H v1 H1). rewrite forallb_forall in H. specialize (H v2 H2).
  rewrite E, Nat.eqb_refl in H. cbn in H. apply Nat.eqb_eq, H.
Qed.

(** [**p3 = **q3] inside the loop: the loop body state merges depth 2 of
    [p3] (0) and [q3] (1); the loop head state does not. *)
Definition s_body : astate := fun v d => if Nat.eqb d 2 then 7%nat else v.
Definition s_head : astate := fun v d => v.

Theorem refute_buggy_alias_loop_fixpoint : ~ incl_spec incl_upstream.
Proof.
  intros H. specialize (H [0%nat; 1%nat] 2%nat s_body s_head eq_refl 0%nat 1%nat 2%nat
                          (or_introl eq_refl) (or_intror (or_introl eq_refl)) (le_n 2) eq_refl).
  discriminate.
Qed.

(* ========================================================================= *)
(* design: float codec lemmas generated by MemBytes.ml                       *)
(* ========================================================================= *)

(** [encode_decode_<ft>: forall i:int. i = encode (decode i)] together
    with [encode_bounds_<ft>: 0 <= encode f < 2^32] has no model. *)
Definition codec_lemmas (encode : Z -> Z) (decode : Z -> Z) : Prop :=
  (forall i, i = encode (decode i)) /\ (forall f, 0 <= encode f < 2 ^ 32).

Theorem refute_buggy_float_codec_lemmas : ~ (exists encode decode, codec_lemmas encode decode).
Proof.
  intros [encode [decode [H1 H2]]]. specialize (H1 (-1)). specialize (H2 (decode (-1))). lia.
Qed.

(** The guarded form ([0 <= i < 2^32]) is satisfiable over an integer
    carrier; over SMT-LIB [Float32], where every NaN is one value, an
    injection of [2^32] codes still does not exist (TCB_AUDIT.md). *)
Theorem fixed_float_codec_lemmas_satisfies_spec :
  exists encode decode : Z -> Z,
    (forall i, 0 <= i < 2 ^ 32 -> i = encode (decode i)) /\ (forall f, 0 <= encode f < 2 ^ 32).
Proof.
  exists (fun f => f mod 2 ^ 32), (fun i => i). split.
  - intros i Hi. rewrite Z.mod_small by lia. reflexivity.
  - intros f. apply Z.mod_pos_bound. lia.
Qed.

(* ========================================================================= *)
(* design: addr_of_int_bijection vs pointers_int_range                       *)
(* ========================================================================= *)

Theorem refute_buggy_addr_int_pigeonhole :
  ~ (exists (int_of : addr -> Z) (addr_of : Z -> addr),
       (forall p, statically_allocated (base p) -> addr_of (int_of p) = p) /\
       (forall a, 0 <= int_of a < 2 ^ 64)).
Proof. intros [i [a [H1 H2]]]. exact (memaddr_machine_range_inconsistent i a H1 H2). Qed.

(** Without the Machine-model range lemma, the memaddr axioms and the
    unproved [valid_pointers_are_statically_allocated] have a model. *)
Theorem fixed_addr_int_pigeonhole_satisfies_spec :
  forall p, statically_allocated (base p) -> addr_of_int (int_of_addr p) = p.
Proof. apply memaddr_axioms_model. Qed.

(* ========================================================================= *)
(* cand: string literal contents vs signed char                              *)
(* ========================================================================= *)

(** [Lit[i] = 255] for ["\xff"] and [read_sint8] in [[-128, 127]] would
    be inconsistent, but WP keeps them apart live (S4: [c == 255]
    Unknown, [c == -1] Valid). On the model: the signed read of byte 255
    is -1. *)
Theorem companion_literals_signed_char_read : to_sintw 8 255 = -1.
Proof. reflexivity. Qed.
