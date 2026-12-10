# Trusted Computing Base Audit: Kernel-Wide `Hptmap_core` Drop-In

This audit documents the trusted computing base (TCB), verified-core symbol routing, hash-consing and marshalling boundaries, file disjointness, and candid limitations of `dropin-integration/hptmap_kernel_patch/`, which routes Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) `src/lib/utils/hptmap.ml` and `src/lib/utils/hptset.ml` through the Rocq-verified Patricia tree core [`../../hptmap-verified/`](../../hptmap-verified/README.md).

## 1. Rocq-Verified Core Linked in `frama-c.verified_hptmap_kernel`

The extracted OCaml module and its shared Zarith shim are copied read-only from `hptmap-verified/rocq/` into `src/lib/utils/verified_hptmap_kernel/` by [`./apply_hptmap_kernel_patch.sh`](./apply_hptmap_kernel_patch.sh) and compiled as a standalone Dune library `(public_name frama-c.verified_hptmap_kernel)` ([`./verified_hptmap_kernel.dune`](./verified_hptmap_kernel.dune)):

| Artifact | Source (read-only) | Verification & Hygiene Status |
| :--- | :--- | :--- |
| `hptmap_core_rocq.ml` / `.mli` | [`../../hptmap-verified/rocq/extracted/hptmap_core_rocq.ml`](../../hptmap-verified/rocq/extracted/hptmap_core_rocq.ml) | `191` proved statements (`130` `Theorem`s + `61` `Lemma`s), `130/130` `Closed under the global context` (`0` axioms, `0` `Admitted`), `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs |
| `zarith_shim.ml` | [`../../hptmap-verified/rocq/zarith_shim.ml`](../../hptmap-verified/rocq/zarith_shim.ml) | `121` LoC; byte-identical (`SHA-256`) to `fval-verified/rocq/zarith_shim.ml` |
| `dune` | [`./verified_hptmap_kernel.dune`](./verified_hptmap_kernel.dune) | `(include_subdirs no)`, `(flags :standard -w -a)`, `(libraries zarith)` -- zero C stubs, zero linker symbol collisions, isolated from `fclib`'s `Z` module shadowing |

`frama-c.verified_hptmap_kernel` is added to `(libraries ...)` in `src/lib/dune` (before `frama-c.fc_internal_z`) via [`./patches/lib_dune_vanilla.patch`](./patches/lib_dune_vanilla.patch) on vanilla Frama-C or [`./patches/lib_dune_v5.patch`](./patches/lib_dune_v5.patch) on top of Unified Drop-In v5.

## 2. Upstream Patch Footprint & Disjointness

| Patch file | Upstream file(s) | Delta | Role |
| :--- | :--- | :--- | :--- |
| [`./patches/hptmap_kernel.patch`](./patches/hptmap_kernel.patch) | `src/lib/utils/hptmap.ml` | `+916 / -1,125` | Routes `Hptmap.Make` / `Make_with_compositional_bool` through `Hptmap_core_rocq` (`53` distinct symbols) |
| [`./patches/hptmap_kernel.patch`](./patches/hptmap_kernel.patch) | `src/lib/utils/hptset.ml` | `+3 / -2` | Routes `Hptset.mem` directly to `M.mem` (`pt_mem`, exception-free) and `Hptset.singleton` directly to `M.singleton` (`pt_singleton_hc`) |
| [`./patches/lib_dune_vanilla.patch`](./patches/lib_dune_vanilla.patch) / [`./patches/lib_dune_v5.patch`](./patches/lib_dune_v5.patch) | `src/lib/dune` | `+1 / -1` | Adds `frama-c.verified_hptmap_kernel` to `frama-c.fclib` library dependencies |

- **Zero overlap outside `src/lib/dune`**: Strictly disjoint from `kernel_patch`, `engine_patch`, `non_eva_patch`, `v4_patch`, and `v5_patch`, and touches zero files under `src/kernel/`, `share/libc/`, or `plugins/eva/src/`.
- **Distinct OCaml library namespace**: `frama-c.verified_hptmap_kernel` does not collide with `frama-c.verified_cores`, `frama-c.verified_non_eva_cores`, `frama-c.verified_v4_cores`, or `frama-c.verified_v5_cores`.

## 3. Verified Core Symbol Routing & Live Defect Elimination

Every structural Patricia tree operation in `src/lib/utils/hptmap.ml` (and transitively `src/lib/utils/hptset.ml`, which instantiates `Hptmap.Make(Key)(Datatype.Unit)`) routes through `module H = Hptmap_core_rocq` (`53` distinct constructors and functions):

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
| `binary_predicate`, `decide_fast_inclusion`, `decide_fast_intersection` | `pt_binary_predicate` (`Pred_Universal`, `Pred_Existential`, `FD_True`, `FD_False`, `FD_Unknown`), `decide_fast_inclusion`, `decide_fast_intersection` | Sound universal/existential predicates with verified fast-path shortcuts |
| `compare` | `pt_compare` | Strict total order over keys and values |

## 4. Candid Unverified OCaml Adapter & TCB Boundaries

Everything outside `hptmap_core_rocq.ml{,i}` remains in the unverified OCaml/Frama-C TCB and is audited item-by-item below:

1. **Canonical Root Wrapper & Two-Tier Per-Project Hash-Consing (`src/lib/utils/hptmap.ml`)**:
   - Leaves store `{ lk : Key.t; lv : V.t; lt : Tag_comp.t }` inside `H.ptree`; roots are wrapped in `{ core : leaf_val H.ptree; tag : Tag_comp.t; th : int }`.
   - Internal `H.ptree` nodes are hash-consed in `CoreHashconsTbl` (`State_builder.Hashconsing_tbl`, with `dependencies = PatriciaHashconsTbl.self :: Info.dependencies`) and root wrappers are hash-consed in `PatriciaHashconsTbl`.
   - Making `CoreHashconsTbl` project-scoped via `State_builder.Hashconsing_tbl` (rather than a module-global `Weak.Make`) is required for Frama-C project isolation because datatypes such as `Cil_datatype.Kf.equal` abort if values from two distinct projects with the same integer id are compared.
   - A 1-slot mutable cache (`last_hash_node`, `last_hash_val`) transfers the structural hash just computed during `CoreHashconsTbl.merge` into the root `th` field so `PatriciaHashconsTbl` never re-traverses `core`. Because `th` is purely a hash hint (table lookup still checks exact `equal` on `core`), any stale/missed slot falls back cleanly to `hash_core`.
2. **Bounded Immutable Leaf-Tag Hashing (`sample_core_hash`)**:
   - `hash_core` samples up to `48` leaf tags (`24` left + `24` right) via immutable `Tag_comp.get_tag ld.lt` integers, avoiding OCaml polymorphic `Hashtbl.hash` on `Key.t`/`V.t` (which may contain mutable fields like `varinfo`/`stmt`) and avoiding `Z.hash` C FFI calls on small/medium trees. Equality in `CoreHashconsTbl` remains exact (`raw_eq_shallow`: physical `==` on children + `Key.equal`/`V.equal` on leaves).
3. **`fast_eq` and `intern` Parametric Assumptions**:
   - As documented in [`../../hptmap-verified/TCB_AUDIT.md`](../../hptmap-verified/TCB_AUDIT.md), Rocq theorems for `*_hc` operations hold parametrically under `fast_eq t1 t2 = true -> t1 = t2` and `intern t = t`. The adapter passes physical equality `(==)` for `fast_eq` (sound in OCaml on immutable algebraic values) and `intern_raw` (`CoreHashconsTbl.merge`) for `intern` (preserves semantic equality modulo `Key.equal`/`V.equal` and canonical sharing).
4. **Minimal `Obj.repr` Usage (`0` `Obj.magic`)**:
   - The patch contains **zero** `Obj.magic` calls.
   - Five `Obj.repr ... == Obj.repr ...` physical-identity checks appear in `src/lib/utils/hptmap.ml`:
     - Lines 452--453: detect when a caller passes the standard `decide_fast_inclusion` or `decide_fast_intersection` callbacks to `binary_predicate` so `H.decide_fast_inclusion` / `H.decide_fast_intersection` can be invoked directly without allocating wrapper closures.
     - Lines 457 & 463: polymorphic physical equality check `Obj.repr a == Obj.repr b` inside the standard `decide_fast_inclusion` / `decide_fast_intersection` fast-path adapters (safe across `'a`/`'b` when both trees share the exact same underlying `H.ptree` node).
     - Line 574: detect `Compositional_bool.compose == Comp_unused.compose` to skip `compositional_bool` computation when `Hptmap.Make` (no compositional boolean) is instantiated.
   - All five uses are sound conservative optimizations: if physical identity returns `false`, execution falls through to the general verified path.
5. **Compositional Boolean Dispatch (`Comp_or` / `Comp_and` / `CompTbl`)**:
   - At functor instantiation time, `Compositional_bool.compose` is probed on the 4 boolean pairs `(false/true, false/true)`. Standard OR/AND functors (covering `Lmap` and `Addresses`, i.e., 100% of upstream `Make_with_compositional_bool` instances) use short-circuiting `raw_comp_or` / `raw_comp_and` with zero ephemeron table allocation. Arbitrary custom boolean functors fall back to `Ephemeron.K1.Make` (`CompTbl`) so keys are reclaimed cleanly by OCaml's GC.
   - Assumption: custom `Compositional_bool.compose` functions must be pure functions of their two boolean arguments (matches Frama-C's `Hptmap_sig.Compositional_bool` contract).
6. **Marshalling, `Structural_descr`, and `rehash_ref`**:
   - `Structural_descr` describes `tree` as `t_record [| pack raw_descr; p_abstract; p_int |]` with `raw_descr` matching `H.Leaf` and `H.Branch` (`p_abstract` for `Z.t` relies on Frama-C's `Unmarshal_z` custom block registration `"_z"`).
   - A single functor-local `rehash_ref = ref (fun _ -> assert false)` (line 728) breaks the recursive module initialization knot between `Datatype` (which supplies `rehash`) and `PatriciaHashconsTbl` / `CoreHashconsTbl` (which require `Datatype`); it is unconditionally assigned `rehash_tree` at functor instantiation time (line 876) before any value of type `t` can be constructed or unmarshalled.
   - `rehash_tree` re-encodes keys via `Key.id` and re-interns every leaf and branch through `CoreHashconsTbl` / `PatriciaHashconsTbl`, validating non-abstract key re-indexing after `Project.load`.
7. **Caches, Exception-Bridged Callbacks, and Toolchain**:
   - `Binary_cache` (persistent/temporary memoization caches in Frama-C), `Hptmap` callbacks that signal control flow via user exceptions (`Exit`, `Not_found`, etc. in `iter`/`fold`/`merge`/`find_min_binding`), `zarith_shim.ml`, OCaml `5.5.2`, Zarith `1.14`, Dune, and all unpatched Frama-C code remain in the TCB.
