(** * NegativeWitnesses: refutations of the live Region / Alias / WP-memory defects

    For every defect confirmed live on Frama-C 35.0~~dev (Bromine, commit
    438c6df4c2) by [../diff/run_diff.sh], this file proves at least one
    [refute_buggy_<stem>] / [fixed_<stem>_satisfies_spec] pair (and
    additional pairs for every sub-defect of multi-part issues #289,
    #290, and #292):
    - [refute_buggy_<stem>*]: the faithful model of the upstream rule
      violates its specification (stated as a negation);
    - [fixed_<stem>*_satisfies_spec]: the verified rule satisfies it.
    The general theorems behind the fixed side are
    [WrwPointsTo.exec_sound], [WrwRegion.included_fixed_spec],
    [WrwRegion.region_fixed_sound], [WrwAlias.vertex_of_lval_fixed_spec],
    [WrwAlias.inst_fixed_preserves_alias], [WrwAlias.incl_fixed_spec],
    and [WrwWhy3Mem.memcpy_fixed_spec].

    Catalogue (one line per defect; parsed by verify.sh gate 6):

    WITNESS stem=membytes_memcpy_length class=bug lines=plugins/wp/share/why3/frama_c_wp/membytes_le.mlw:1538-1552,plugins/wp/share/why3/frama_c_wp/membytes_be.mlw:1538-1552,plugins/wp/src/MemLoader.ml:526-545 diff=bug_membytes_memcpy_length
    WITNESS stem=region_field_included class=bug lines=plugins/region/src/memory.ml:690-714,plugins/region/src/memory.ml:662 diff=bug_region_field_included
    WITNESS stem=region_formals_separated class=bug lines=plugins/region/src/code.ml:264,plugins/wp/src/MemRegion.ml:430 diff=bug_region_formals_separated
    WITNESS stem=region_global_init class=bug lines=plugins/region/src/code.ml,plugins/region/src/analysis.ml diff=bug_region_global_init
    WITNESS stem=region_uintptr_roundtrip class=bug lines=plugins/region/src/code.ml:73,plugins/region/src/code.ml:28 diff=bug_region_uintptr_roundtrip
    WITNESS stem=region_bytecopy_pointer class=bug lines=plugins/region/src/annot.ml:107 diff=bug_region_bytecopy_pointer
    WITNESS stem=wp_from_nothing class=bug lines=plugins/region/src/annot.ml:55 diff=bug_wp_from_nothing
    WITNESS stem=memval_may_must class=bug lines=plugins/wp/src/MemVal.ml:637,plugins/wp/src/MemVal.ml:621,plugins/wp/src/MemVal.ml:641,plugins/wp/src/MemVal.ml:540 diff=bug_memval_may_must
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
From WpRegionWhy3Verified Require Import WrwWhy3Int WrwWhy3Mem WrwWhy3Coll WrwPointsTo WrwRegion WrwAlias.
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
    shipped [memcpy] (witness: [ac = {c,-1}], [size = 1]). *)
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
(* Constraint generators: #286, #287 (Region) and #293 (Alias)               *)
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

(** [a = &x; b = &y;] then byte-wise copy [SByteCopy b a] ([annot.ml:107]
    skips [add_points_to] on arithmetic types): [x = 0], [y = 1],
    [a = 2], [b = 3]. Refutes Region's [sat_upstream], not Alias. *)
Definition sol_bytecopy : sol :=
  mksol (fun c => c) (fun n => match n with 2 => 0 | 3 => 1 | _ => 9 end)%nat.

Theorem refute_buggy_region_bytecopy_pointer : ~ gen_spec sat_upstream.
Proof.
  intros H. specialize (H sol_bytecopy [SAssign 2%nat (EAddr 0%nat); SAssign 3%nat (EAddr 1%nat); SByteCopy 3%nat 2%nat]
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

Theorem fixed_wp_from_nothing_satisfies_spec : contract_spec abs_fixed.
Proof. exact contract_fixed_sound. Qed.

(** [init()] sets [gp = &x]: [gp = 0], [x = 1]. *)
Theorem refute_buggy_wp_from_nothing : ~ contract_spec abs_upstream.
Proof.
  intros H. specialize (H sol_distinct 0%nat [1%nat] 1%nat (Forall_nil _) (or_introl eq_refl)).
  inversion H as [|x l Hx _]. cbn in Hx. discriminate.
Qed.

(* ========================================================================= *)
(* #289: MemVal (-wp-model eva) -- all four upstream MemVal.ml bugs          *)
(* ========================================================================= *)

Definition sep_spec (sep : addr -> Z -> addr -> Z -> bool) : Prop :=
  forall p lp q lq, lp > 0 -> lq > 0 -> (sep p lp q lq = true <-> separated p lp q lq).

Theorem fixed_memval_may_must_satisfies_spec : sep_spec separatedb.
Proof. intros p lp q lq _ _. apply separatedb_spec. Qed.

(** [MemVal.ml:637]: [separated] uses conjunction instead of implication,
    so distinct bases return [false] and [!\separated(&x,&y)] is proved. *)
Theorem refute_buggy_memval_may_must : ~ sep_spec sep_memval_upstream.
Proof.
  intros H. specialize (H (mkaddr 1 0) 4 (mkaddr 2 0) 4 ltac:(lia) ltac:(lia)).
  assert (Hs : separated (mkaddr 1 0) 4 (mkaddr 2 0) 4) by (unfold separated; cbn; lia).
  apply H in Hs. discriminate.
Qed.

(** [MemVal.ml:621]: [range_to_base_offset] builds closed [[a, a + n]]
    instead of [[a, a + n - 1]], so adjacent segments [[0,4)] and [[4,8)]
    share byte [4]. *)
Theorem refute_buggy_memval_may_must_range_offbyone : ~ sep_spec sep_memval_range_upstream.
Proof.
  intros H. specialize (H (mkaddr 1 0) 4 (mkaddr 1 4) 4 ltac:(lia) ltac:(lia)).
  assert (Hs : separated (mkaddr 1 0) 4 (mkaddr 1 4) 4) by (unfold separated; cbn; lia).
  apply H in Hs. discriminate.
Qed.

Theorem fixed_memval_may_must_range_offbyone_satisfies_spec : sep_spec separatedb.
Proof. exact fixed_memval_may_must_satisfies_spec. Qed.

(** [MemVal.ml:641]: [initialized] is hardcoded to [F.p_true], proving
    [\initialized(&x)] for uninitialized variables. *)
Theorem refute_buggy_memval_may_must_initialized : ~ init_memval_spec memval_init_upstream.
Proof.
  intros H. specialize (H [] (mkaddr 1 0)). destruct H as [Hf _].
  specialize (Hf eq_refl). contradiction.
Qed.

Theorem fixed_memval_may_must_initialized_satisfies_spec : init_memval_spec memval_init_fixed.
Proof. exact memval_init_fixed_spec. Qed.

(** [MemVal.ml:540]: [vset_from_validity] maps [Base.Invalid] (NULL) to
    [VSingle 0], proving [\valid_read((char* )0)]. *)
Theorem refute_buggy_memval_may_must_invalid_base :
  ~ valid_base_spec (valid_base_offset vset_of_validity_upstream).
Proof.
  intros H. specialize (H BInvalid 0 1 ltac:(lia)). destruct H as [Hf _].
  specialize (Hf eq_refl 0).
  assert (Hm : vmember 0 (memval_range_fixed 0 1) = true) by reflexivity.
  specialize (Hf Hm). discriminate.
Qed.

Theorem fixed_memval_may_must_invalid_base_satisfies_spec :
  valid_base_spec (valid_base_offset vset_of_validity_fixed).
Proof. exact memval_valid_base_fixed_spec. Qed.

(* ========================================================================= *)
(* Crashes: #290 (Region), #291 (ZeroAlias), #292 (Alias -- all 3 crashes)   *)
(* ========================================================================= *)

Theorem fixed_region_crashes_satisfies_spec : total_region_spec region_node_fixed.
Proof. exact region_node_fixed_spec. Qed.

(** [guards.ml:58]: [Option.get None] on [*(int* )0x4000 = 1]. *)
Theorem refute_buggy_region_crashes : ~ total_region_spec region_node_upstream.
Proof. intros [H _]. apply (H RIntToPtr). reflexivity. Qed.

(** [ranges.ml:34]: [Ranges.singleton] crashes on zero-length FAM. *)
Theorem refute_buggy_region_crashes_fam : ~ (forall off len, region_node_upstream (RField off len) <> None).
Proof. intros H. apply (H 4 0). reflexivity. Qed.

(** [fields.ml]: [SizeOfError] on incomplete array [extern int t[];]. *)
Theorem refute_buggy_region_crashes_incomplete_array : ~ (region_node_upstream RIncompleteArray <> None).
Proof. intros H. apply H. reflexivity. Qed.

Theorem fixed_zeroalias_array_crash_satisfies_spec : zpath_spec obj_of_path_fixed.
Proof. exact obj_of_path_fixed_spec. Qed.

Theorem refute_buggy_zeroalias_array_crash : ~ zpath_spec obj_of_path_upstream.
Proof. intros H. apply (H (OPtr OInt) [RS; RI] I). reflexivity. Qed.

(** #292a ([abstract_state.ml:821]): mixed-arity indirect call targets. *)
Theorem fixed_alias_crashes_satisfies_spec : bind_spec bind_targets_fixed.
Proof. exact bind_targets_fixed_spec. Qed.

Theorem refute_buggy_alias_crashes : ~ bind_spec bind_targets_upstream.
Proof.
  intros H. destruct (H 1%nat [1%nat; 2%nat] (or_introl eq_refl)) as [l [E _]]. discriminate.
Qed.

(** #292b ([abstract_state.ml:46]): [G.fsucc_opt] crashes when a vertex
    has both a [Pointer] edge (from array indexing) and a [Field] lookup
    (from array-to-struct cast, [bug_alias_a2.c]). *)
Theorem fixed_alias_crashes_fsucc_satisfies_spec : fsucc_spec fsucc_opt_fixed.
Proof. exact fsucc_opt_fixed_spec. Qed.

Theorem refute_buggy_alias_crashes_fsucc : ~ fsucc_spec fsucc_opt_upstream.
Proof.
  intros H. specialize (H [(ELPtr, 1%nat); (ELField 0%nat, 2%nat)] 0%nat). discriminate.
Qed.

(** #292c ([abstract_state.ml:459]): [find_or_create_lhost] calls
    [Options.fatal] on constant address [*(int* )0x2000 = 1]
    ([bug_alias_a4.c]). *)
Theorem fixed_alias_crashes_const_addr_satisfies_spec : lhost_mem_spec lhost_mem_fixed.
Proof. exact lhost_mem_fixed_spec. Qed.

Theorem refute_buggy_alias_crashes_const_addr : ~ lhost_mem_spec lhost_mem_upstream.
Proof.
  intros H. apply (H 0%nat (MConstAddr 8192)). reflexivity.
Qed.

(* ========================================================================= *)
(* Alias abstraction of lvalues: #294 (unions), #297 (first member cast)     *)
(* ========================================================================= *)

Theorem fixed_alias_union_fields_satisfies_spec :
  forall ty_of, lval_abs_spec ty_of (vertex_of_lval_fixed ty_of).
Proof. exact vertex_of_lval_fixed_spec. Qed.

(** [union U { int *p; int *q; } u;]: [u.p] (field 0) and [u.q] (field 1)
    both evaluate to concrete byte cell [(0, 0)] under [env_union]. *)
Theorem refute_buggy_alias_union_fields :
  ~ lval_abs_spec env_union (vertex_of_lval_upstream env_union).
Proof.
  intros [Hs _].
  destruct (Hs (mklval 0 None [0%nat]) (mklval 0 None [1%nat]) (0%nat, 0) eq_refl eq_refl) as [v [H1 H2]].
  cbn in H1, H2. rewrite <- H1 in H2. discriminate.
Qed.

Theorem fixed_alias_first_member_cast_satisfies_spec :
  forall ty_of, lval_abs_spec ty_of (vertex_of_lval_fixed ty_of).
Proof. exact vertex_of_lval_fixed_spec. Qed.

(** [struct O { struct I { int *g; } in; } o;]: [((struct I* )&o)->g]
    (cast view [Some ty_struct_I], path [[1]]) and [o.in.g] (view [None],
    path [[0; 1]]) both evaluate to concrete byte cell [(0, 0)] under
    [env_first_member]. *)
Theorem refute_buggy_alias_first_member_cast :
  ~ lval_abs_spec env_first_member (vertex_of_lval_upstream env_first_member).
Proof.
  intros [Hs _].
  destruct (Hs (mklval 0 (Some ty_struct_I) [1%nat]) (mklval 0 None [0%nat; 1%nat]) (0%nat, 0) eq_refl eq_refl)
    as [v [H1 H2]].
  cbn in H1, H2. rewrite <- H1 in H2. discriminate.
Qed.

(* ========================================================================= *)
(* #295: summary instantiation of globals                                    *)
(* ========================================================================= *)

Theorem fixed_alias_global_summary_satisfies_spec :
  forall globals, inst_spec_on globals (inst_fixed_on globals).
Proof. exact inst_fixed_on_spec. Qed.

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

Theorem fixed_alias_loop_fixpoint_satisfies_spec : incl_spec incl_fixed.
Proof. exact incl_fixed_spec. Qed.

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
    be inconsistent, but WP keeps them apart live ([c == 255] Unknown,
    [c == -1] Valid). On the model: the signed read of byte 255 is -1. *)
Theorem companion_literals_signed_char_read : to_sintw 8 255 = -1.
Proof. reflexivity. Qed.
