# Trusted Computing Base Audit: Kernel-Wide `Hptmap_core` Drop-In

This audit documents the trusted computing base (TCB), verified-core symbol routing, hash-consing and marshalling boundaries, file disjointness, and candid limitations of `dropin-integration/hptmap_kernel_patch/`, which routes Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) `src/lib/utils/hptmap.ml` and `src/lib/utils/hptset.ml` through the Rocq-verified Patricia tree core [`../../hptmap-verified/`](../../hptmap-verified/README.md).

## 1. Rocq-Verified Core Linked in `frama-c.verified_hptmap_kernel`

The extracted OCaml module and its shared Zarith shim are copied read-only from `hptmap-verified/rocq/` into `src/lib/utils/verified_hptmap_kernel/` by [`./apply_hptmap_kernel_patch.sh`](./apply_hptmap_kernel_patch.sh) and compiled as a standalone Dune library `(public_name frama-c.verified_hptmap_kernel)` ([`./verified_hptmap_kernel.dune`](./verified_hptmap_kernel.dune)):

| Artifact | Source (read-only) | Verification & Hygiene Status |
| :--- | :--- | :--- |
| `hptmap_core_rocq.ml` / `.mli` | [`../../hptmap-verified/rocq/extracted/hptmap_core_rocq.ml`](../../hptmap-verified/rocq/extracted/hptmap_core_rocq.ml) | `191` proved statements (`130` `Theorem`s + `61` `Lemma`s), `130/130` `Closed under the global context` (`0` axioms, `0` `Admitted`), `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs |
| `zarith_shim.ml` | [`../../hptmap-verified/rocq/zarith_shim.ml`](../../hptmap-verified/rocq/zarith_shim.ml) | `121` LoC; byte-identical (`SHA-256`) to `fval-verified/rocq/zarith_shim.ml` |
| `dune` | [`./verified_hptmap_kernel.dune`](./verified_hptmap_kernel.dune) | `(include_subdirs no)`, `(flags :standard -w -a)`, `(libraries zarith)` -- zero C stubs, zero linker symbol collisions, isolated from `fclib`'s `Z` module shadowing |

`frama-c.verified_hptmap_kernel` is added to `(libraries ...)` in `src/lib/dune` (before `frama-c.fc_internal_z`) via [`./patches/lib_dune_vanilla.patch`](./patches/lib_dune_vanilla.patch) on vanilla Frama-C, [`./patches/lib_dune_v5.patch`](./patches/lib_dune_v5.patch) on top of Unified Drop-In v5, or an order-independent insertion fallback on composed stacks.

## 2. Upstream Patch Footprint & Disjointness

| Patch file | Upstream file(s) | Delta | Role |
| :--- | :--- | :--- | :--- |
| [`./patches/hptmap_kernel.patch`](./patches/hptmap_kernel.patch) | `src/lib/utils/hptmap.ml` | `+1,055 / -1,132` | Routes `Hptmap.Make` / `Make_with_compositional_bool` through `Hptmap_core_rocq` (`53` distinct symbols; `0` `Obj.magic`, `0` `assert false`, `2` `Obj.repr` physical-identity checks / `4` calls, `0` ephemeral wrappers) |
| [`./patches/hptmap_kernel.patch`](./patches/hptmap_kernel.patch) | `src/lib/utils/hptset.ml` | `+3 / -2` | Routes `Hptset.mem` directly to `M.mem` (`pt_mem`, exception-free) and `Hptset.singleton` directly to `M.singleton` (`pt_singleton_hc`) |
| [`./patches/lib_dune_vanilla.patch`](./patches/lib_dune_vanilla.patch) / [`./patches/lib_dune_v5.patch`](./patches/lib_dune_v5.patch) | `src/lib/dune` | `+1 / -1` | Adds `frama-c.verified_hptmap_kernel` to `frama-c.fclib` library dependencies |

- **Zero overlap outside `src/lib/dune`**: Strictly disjoint from `kernel_patch`, `engine_patch`, `non_eva_patch`, `v4_patch`, and `v5_patch`, and touches zero files under `src/kernel/`, `share/libc/`, or `plugins/eva/src/`.
- **Distinct OCaml library namespace**: `frama-c.verified_hptmap_kernel` does not collide with `frama-c.verified_cores`, `frama-c.verified_non_eva_cores`, `frama-c.verified_v4_cores`, or `frama-c.verified_v5_cores`.

## 3. Verified Core Symbol Routing & Live Defect Elimination

Every structural Patricia tree operation in `src/lib/utils/hptmap.ml` (and transitively `src/lib/utils/hptset.ml`, which instantiates `Hptmap.Make(Key)(Datatype.Unit)`) routes through `module H = Hptmap_core_rocq` (`53` distinct constructors and functions):

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Frama-C `Hptmap` / `Hptset` API | Routed `Hptmap_core_rocq` Symbol(s) | Defect / Property Covered |
| :--- | :--- | :--- |
| `empty`, `is_empty`, `singleton`, `is_singleton` | `pt_empty`, `pt_is_empty`, `pt_singleton_hc`, `pt_is_singleton` | Canonical empty/singleton invariants |
| `find`, `find_key`, `find_opt`, `mem` | `pt_find`, `pt_mem` | Exact lookup over zig-zag encoded `Z.t` keys |
| `add`, `remove`, `replace` | `pt_add_hc`, `pt_remove_hc`, `pt_replace_hc` | **`HPT-01` (`#416`)**: canonical `Empty`-child collapse on `None` removal |
| `replace_key` | `pt_replace_key_hc` | **`HPT-02` (`#417`)**: honors caller `decide` without bogus `~symmetric:true ~idempotent:true` shortcuts |
| `initial_values` | `pt_of_list_hc` | **`HPT-03` (`#418`)**: eliminates `Assert_failure` crash on `>= 2` initial bindings |
| `prefix`, `comp_prefixes`, `find_prefix`, `pretty_prefix` | `pt_prefix` (`Prefix_Empty`, `Prefix_Leaf`, `Prefix_Branch`), `pt_comp_prefixes`, `pt_prefix_match`, `match_prefix`, `encode_key` | **`HPT-04` (`#419`)**: eliminates broken leaf mask `-1` check in `pretty_prefix` |
| `join`, `generic_join`, `inter`, `merge` | `pt_join_hc`, `pt_generic_join_hc`, `pt_inter_hc`, `pt_merge_hc` (`HEA_Neutral`, `HEA_Absorbing`, `HEA_Traversing`) | Sound merge/join/inter with `O(changed)` sharing via `fast_eq` & `intern` |
| `inter_with_shape`, `diff_with_shape`, `partition_with_shape` | `pt_inter_with_shape_hc`, `pt_diff_with_shape_hc`, `pt_partition_with_shape_hc` | Shape-indexed projection/difference/partition |
| `filter`, `filter_map`, `map`, `mapi` | `pt_filter_hc`, `pt_filter_map_hc`, `pt_map`, `pt_map_hc`, `pt_mapi` | Canonical structure-preserving transforms |
| `fold`, `fold_rev`, `cardinal`, `min_binding`, `max_binding` | `pt_fold`, `pt_fold_rev`, `pt_cardinal`, `pt_min_binding`, `pt_max_binding` | Deterministic ascending/descending traversal and bounds |
| `binary_predicate`, `decide_fast_inclusion`, `decide_fast_intersection` | `pt_binary_predicate` (`Pred_Universal`, `Pred_Existential`, `FD_True`, `FD_False`, `FD_Unknown`), `decide_fast_inclusion`, `decide_fast_intersection` | Sound universal/existential predicates with verified fast-path shortcuts and canonical subtree delivery |
| `compare` | `pt_compare` | Strict total order over keys and values |
<!-- END GENERATED: hooks-1 -->

## 4. Candid Unverified OCaml Adapter & TCB Boundaries

Everything outside `hptmap_core_rocq.ml{,i}` remains in the unverified OCaml/Frama-C TCB and is audited item-by-item below:

1. **Canonical Node Tree (`TEmpty | TLeaf | TBranch`) & Per-Project `PatriciaHashconsTbl` (`src/lib/utils/hptmap.ml`)**:
   - Every map node (`TEmpty`, `TLeaf`, `TBranch`) wraps its verified `H.ptree` (`core`), its canonical child `tree` pointers (`left`, `right` on `TBranch`), its `O(1)` packed `Tag_comp.t` (`id`, `compositional_bool`, `empty_comp`), and its `O(1)` bottom-up structural hash `th = combine_hash (th_of tl) (th_of tr)`.
   - All nodes are hash-consed in a single per-project `State_builder.Hashconsing_tbl` (`PatriciaHashconsTbl`), ensuring strict project isolation (keys from distinct projects such as `Cil_datatype.Kf` are never compared across project boundaries) and canonical physical identity (`==`) at every subtree.
   - `compositional_bool` is computed bottom-up in strictly `O(1)` time on every `TBranch` for ALL `Compositional_bool` functors (OR, AND, XOR, or arbitrary user functions), eliminating any `O(N)` traversal or auxiliary ephemeron table.
   - Zero ephemeral wrappers exist: `fold2_join_heterogeneous`, `cached_fold`, `comp_prefixes`, and `find_prefix` pass canonical `TBranch` children directly, and `binary_predicate` uses an `O(1)`-amortized DFS ancestor stack (`lookup_with_stack`, with `O(depth)` Patricia-guided fallback `descend_from_root`) so custom `~decide_fast` callbacks (such as `Lmap.is_included`) always receive exact canonical `tree` nodes preserving `==`, `id`, `hash`, and `compositional_bool` (including exact `M.empty` with `Compositional_bool.empty`).
2. **Leak-Free Reverse Lookup (`CoreLookupTbl : Weak.Make`) & 2-Slot Recent Cache**:
   - During bottom-up `H.pt_*_hc intern_core` calls, `intern_core` maps each child `raw_t` back to its canonical `tree` via a 2-slot recent cache (`last_c1`/`last_t1`, `last_c2`/`last_t2`) falling back to `CoreLookupTbl` (`Weak.Make` holding canonical `tree` nodes directly, keyed strictly by physical pointer identity `core_of a == core_of b` and an allocation-free, tail-recursive 4-leaf `Tag_comp` hash `hash_raw_poly` via `leftmost_leaf_tag`/`rightmost_leaf_tag` that always reaches actual leaves even on large identical-key-shape trees with zero `Z.hash` calls).
   - Because `CoreLookupTbl` uses `Weak.Make` (not `Ephemeron.K1.Make`) and never calls `Key.equal`/`V.equal`, dead buckets shrink automatically on GC (`0` leaks) and cross-project isolation is absolute.
3. **`fast_eq` and `intern` Parametric Assumptions**:
   - As documented in [`../../hptmap-verified/TCB_AUDIT.md`](../../hptmap-verified/TCB_AUDIT.md), Rocq theorems for `*_hc` operations hold parametrically under `fast_eq t1 t2 = true -> t1 = t2` and `intern t = t`. The adapter passes physical equality `(==)` for `fast_eq` (sound in OCaml on immutable algebraic values) and `intern_core` (`PatriciaHashconsTbl.merge`) for `intern` (preserves semantic equality modulo `Key.equal`/`V.equal` and canonical sharing).
4. **Minimal `Obj.repr` Usage (`0` `Obj.magic`, `0` `assert false`, `2` `Obj.repr` physical-identity checks)**:
   - The patch contains **zero** `Obj.magic` and **zero** `assert false` calls.
   - Three previously used `Obj.repr ... == Obj.repr ...` checks (`6` calls) were eliminated cleanly in typed OCaml:
     - **`Compositional_bool` detection (`Make_internal`)**: Replaced `Obj.repr Compositional_bool.compose == Obj.repr Comp_unused.compose` with an explicit typed `Has_comp : Comp_flag` (`val has_compositional_bool : bool`, lines 620--653) functor argument to `Make_internal`, instantiated with `Comp_enabled` (`true`) in `Make_with_compositional_bool` (line 1359) and `Comp_disabled` (`false`) in `Make` (line 1366).
     - **`symmetric_binary_predicate` fast-path dispatch (lines 582--597)**: Because `Hptmap_sig.Shape.symmetric_binary_predicate` is homogeneous (`'v map -> 'v map -> predicate_result`), it now dispatches directly via typed physical equality (`decide_fast == decide_fast_inclusion` and `decide_fast == decide_fast_intersection`) straight to the Rocq-verified `H.decide_fast_inclusion ( == )` and `H.decide_fast_intersection ( == )` (`FC_Inclusion` / `FC_Intersection`, hoisting `eval_left`/`eval_right` out of per-call closures) with zero `Obj.repr`.
   - Exactly **two** `Obj.repr ... == Obj.repr ...` physical-identity checks (`4` `Obj.repr` calls total, reduced by `60%` from `5` checks / `10` calls) remain in `src/lib/utils/hptmap.ml` inside `binary_predicate`:
     - Line 572: `Obj.repr decide_fast == Obj.repr decide_fast_inclusion` detects when a caller passes the homogeneous `decide_fast_inclusion : 'v map -> 'v map -> predicate_result` to the heterogeneous `Hptmap_sig.Shape.binary_predicate` (`decide_fast : 'a map -> 'b map -> predicate_result`, which cannot unify `'a` and `'b` without breaking `Hptmap_sig.Shape`).
     - Line 575: `Obj.repr a == Obj.repr b` checks physical identity across `'a raw_tree` and `'b raw_tree` inside that inclusion fast-path (guaranteed `'a = 'b` whenever line 572 succeeds, since `decide_fast_inclusion` unifies both sides at the call site).
   - Empirical justification & soundness: Removing this fast-path on an idle `framac-dropin-src:local` host forces `lookup_with_stack` ancestor-stack reconstruction on hot `Hptset.subset` / `Lmap_bitwise` / `Map_lattice` / `Equality` inclusion checks, adding `+10%`--`+15%` overhead across every real Eva workload (`CruiseControl` `1.265x`, `auto_loop_unroll` `1.226x`, `octagons_domains` `1.144x`, breaching the `<= 1.10x` gate). Both remaining uses are strictly conservative optimizations: if physical identity returns `false`, execution falls through to the general verified stack-backed path (`FC_Custom`).
5. **Marshalling, `Structural_descr`, and `rehash_ref` Audit**:
   - `Structural_descr` describes `tree` via recursive `t_sum` over `TEmpty`, `TLeaf`, and `TBranch`, with `raw_descr` matching `H.Leaf` and `H.Branch` (`p_abstract` for `Z.t` relies on Frama-C's `Unmarshal_z` custom block registration `"_z"`).
   - A single private, functor-local `rehash_ref = ref (fun _ -> empty)` (line 804; eliminating vanilla Frama-C's `assert false` placeholder) breaks the initialization knot between `D = Datatype.Make_with_collections(...)` (which registers `fun x -> !rehash_ref x` at line 848) and `PatriciaHashconsTbl = State_builder.Hashconsing_tbl(...)` (which consumes `D` and is called by `rehash_tree`). It is unconditionally assigned `rehash_tree` at functor instantiation time (line 987) before any value of type `t` can be constructed or unmarshalled.
   - OCaml `module rec` cannot safely replace `rehash_ref` here: both `Datatype.Make_with_collections` and `State_builder.Hashconsing_tbl` are side-effecting functors exporting non-function values (`ty : t Type.t`, `reprs`, `structural_descr`, `self : State.t`) and immediately evaluating `D`'s fields and `initial_values` during functor application, violating OCaml's safe-recursive-module rules (`Undefined_recursive_module`). The private single-assignment `rehash_ref` is therefore the cleanest and safest OCaml idiom.
   - `rehash_tree` re-interns abstract-key trees bottom-up via `reintern_tree` and rebuilds non-abstract-key trees via `H.pt_fold ... add ... empty`, repopulating both `PatriciaHashconsTbl` and `CoreLookupTbl` with canonical `==`, `id`, `hash`, and `compositional_bool`.
6. **Caches, Exception-Bridged Callbacks, and Toolchain**:
   - `Binary_cache` (with a physically distinct `cache_sentinel` block for uninitialized cache slots), `Hptmap` callbacks that signal control flow via user exceptions, `zarith_shim.ml`, OCaml `5.5.2`, Zarith `1.14`, Dune, and all unpatched Frama-C code remain in the TCB.
