# Stage A: `Hptmap_core` (`hptmap-verified`)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A big-endian Patricia tree representing a finite map from integer keys to values of a parameter type, with empty, leaf and branch nodes, and a set type obtained by instantiating the value type with the unit type. Operations include lookup, insertion, removal, folds, merges, joins, intersections, differences and comparison predicates.
>
> **Central types:** `ptree` (inductive type, `3` constructors, [`HptTree.v`](./rocq/HptTree.v)); `pset` (definition, [`HptSet.v`](./rocq/HptSet.v)).
>
> **Limits of the model:**
>
> - Keys are integers, encoded to non-negative integers before branching; keys of other types are not modelled. (`encode_key` in [`HptKeyBits.v`](./rocq/HptKeyBits.v))
> - Hash-consing appears as an interning function parameter specified to be the identity; the weak table is outside the model. ([`HptTree.v`](./rocq/HptTree.v))
> - Physical-equality shortcuts enter as callback parameters with a stated hypothesis. ([`HptCombine.v`](./rocq/HptCombine.v))
> - A branch node stores a prefix, a branching bit and two subtrees; no node tag or cached per-subtree value is stored. (`ptree` in [`HptTree.v`](./rocq/HptTree.v))
>
> **Operations:** `90` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `4` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `8` class A1, `24` class B, `56` class C; `2` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). Analyses also call `3` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-12` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Formal Rocq `9.2` (Track B) verification, pure OCaml `5.5.2` extraction,
weak-table hash-consed OCaml adapter, offline differential testing against
real Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`)
`Hptmap` / `Hptset`, and `O(changed)` scaling microbenchmarks for a canonical
big-endian Patricia tree map and set core (`Hptmap_core`).

Trusted computing base boundaries and parametric `fast_eq` / `intern`
assumptions are documented candidly in [./TCB_AUDIT.md](./TCB_AUDIT.md).

## Verification Summary

| Metric | Value | Source |
| --- | --- | --- |
| Track / Stack | Track B (`rocq-core 9.2.0`, `coq-flocq 4.2.2`, `coq-compcert 3.18`, `OCaml 5.5.2`, `zarith 1.14`) | [./docker/Dockerfile.rocq](./docker/Dockerfile.rocq) |
| Rocq Modules / LoC | 10 `.v` files, `6,189` LoC (max `1,187` LoC/file) | [./diff/rocq_report.json](./diff/rocq_report.json) |
| Proved Statements | `191` total (`130` `Theorem`s + `61` `Lemma`s) | [./diff/rocq_report.json](./diff/rocq_report.json) |
| Axiom Audit (`Print Assumptions`) | `130 / 130` `Closed under the global context` (`0` axioms of any kind) | [./rocq/Extract.v](./rocq/Extract.v) |
| Proof & Extraction Hygiene | `0` `Admitted`, `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs, `zarith_shim.ml` byte-identical to `fval-verified` | [./verify.sh](./verify.sh) |
| Differential Validation | `21,312` checks vs real Frama-C `35.0~~dev` `Hptmap`/`Hptset` & OCaml `Map.Make(Z)`/`Set.Make(Z)`, `0` unexpected mismatches, `8 / 8` mutants caught | [./diff/diff_report.json](./diff/diff_report.json) |
| Confirmed Live Frama-C Defects | `4` (`HPT-01` .. `HPT-04`, GitHub `#416` .. `#419`), `4 / 4` reproduced live + `4 / 4` controls + Rocq negative witnesses | [./rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) |
| Scaling Microbenchmark (`N = 4096`, `1%` delta join) | Pure `(==)`: `6.7 us` / `7,891 w` (`14.1x` faster & `7.5x` fewer words than `Map.Make(Z)`); Hash-consed: `37.1 us` / `11,364 w` (`3.3x` faster & `10.7x` fewer words on revert) | [./diff/bench_report.json](./diff/bench_report.json) |

## Architecture & Module Layout

### Rocq Core ([./rocq/](./rocq/))

- [./rocq/HptKeyBits.v](./rocq/HptKeyBits.v) (`390` LoC, `24` lemmas): Bijective zig-zag `Z` key encoding (`encode_key` / `decode_key`, preserving ascending order on `k >= 0` while supporting arbitrary negative and unbounded `Z`), `mask_prefix`, `match_prefix`, and `branch_bit`.
- [./rocq/HptTree.v](./rocq/HptTree.v) (`1,076` LoC, `14` theorems, `21` lemmas): Big-endian Patricia tree `ptree V`, well-formedness invariant `wf_ptree`, unique canonicality (`wf_ptree_canonical`), and `pt_find` / `pt_add` / `pt_remove` / `pt_replace` (with `*_hc` interning hooks).
- [./rocq/HptTreeOps.v](./rocq/HptTreeOps.v) (`586` LoC, `27` theorems, `7` lemmas): `pt_empty`, `pt_is_empty`, `pt_singleton`, `pt_is_singleton`, `pt_mem`, `pt_filter`, `pt_filter_map`, `pt_map`, `pt_mapi`, `pt_fold`, `pt_fold_rev`, `pt_cardinal`, `pt_min_binding`, `pt_max_binding`, `pt_to_list`, `pt_of_list`.
- [./rocq/HptCombine.v](./rocq/HptCombine.v) (`1,122` LoC, `13` theorems, `3` lemmas): Polymorphic `pt_generic_merge` / `pt_merge` (`HEA_Neutral` / `HEA_Absorbing` / `HEA_Traversing`), `pt_join`, `pt_generic_join`, `pt_inter`, `pt_diff`, and shape combinators (`pt_inter_with_shape`, `pt_diff_with_shape`, `pt_partition_with_shape`) proved sound parametrically under `fast_eq` and `intern`.
- [./rocq/HptPredicates.v](./rocq/HptPredicates.v) (`1,187` LoC, `7` theorems, `3` lemmas): `pt_widen`, `pt_replace_key`, `pt_binary_predicate` (`Pred_Universal` / `Pred_Existential`), `decide_fast_inclusion`, `decide_fast_intersection`, `pt_is_included`, `pt_equal`, `pt_intersects`, and total-order `pt_compare`.
- [./rocq/HptLattice.v](./rocq/HptLattice.v) (`678` LoC, `26` theorems, `1` lemma): Partial-order laws for `pt_is_included`, semilattice laws for `pt_join` and `pt_inter`, widening upper-bound soundness (`pt_widen_upper_l`, `pt_widen_upper_r`), difference laws, and total-order laws for `pt_compare`.
- [./rocq/HptSet.v](./rocq/HptSet.v) (`391` LoC, `31` theorems, `2` lemmas): Set specialization `pset := ptree unit` (`ps_*` ops, `wf_pset_canonical`, boolean algebra & subset laws).
- [./rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (`265` LoC, `12` theorems): Refutation, fixed-spec, and companion value theorems for `HPT-01` .. `HPT-04`.
- [./rocq/HptmapApi.v](./rocq/HptmapApi.v) (`113` LoC) & [./rocq/Extract.v](./rocq/Extract.v) (`324` LoC): Complete `Print Assumptions` audit and OCaml extraction of the operations that the patched Frama-C `Hptmap` and `Hptset` call ([`../dropin-integration/hptmap_kernel_patch/`](../dropin-integration/hptmap_kernel_patch/README.md)) to [./rocq/extracted/hptmap_core_rocq.ml](./rocq/extracted/hptmap_core_rocq.ml) and [./rocq/extracted/hptmap_core_rocq.mli](./rocq/extracted/hptmap_core_rocq.mli).
- [./rocq/ExtractDiff.v](./rocq/ExtractDiff.v) (`254` LoC): the same directives, extracting those operations together with the pure variants, the `ps_*` set operations, `decode_key` and the `HPT-01` .. `HPT-04` models to [./rocq/extracted/hptmap_diff_rocq.ml](./rocq/extracted/hptmap_diff_rocq.ml) and [./rocq/extracted/hptmap_diff_rocq.mli](./rocq/extracted/hptmap_diff_rocq.mli), the module the differential harness links. Gate 4 of [./verify.sh](./verify.sh) checks that both files state the same directives and that every definition of `hptmap_core_rocq` appears verbatim in `hptmap_diff_rocq`.

### OCaml Hash-Consed Adapter, Diff Harness, and Benchmark ([./diff/](./diff/))

- [./diff/hc_hptmap.mli](./diff/hc_hptmap.mli) & [./diff/hc_hptmap.ml](./diff/hc_hptmap.ml): Weak-table (`Weak.Make`) hash-consed adapter and `Ephemeron.K1` unique-tag table over pure `Hptmap_diff_rocq` with zero `Obj.magic`, passing `(==)` as `fast_eq` and `O(1)` weak-table `intern` into `*_hc` combinators.
- [./diff/diff_harness.ml](./diff/diff_harness.ml): Five-part offline differential harness compiled directly against `frama-c.kernel` (`Hptmap` / `Hptset`) and `zarith` (`Map.Make(Z)` / `Set.Make(Z)`).
- [./diff/bench_scaling.ml](./diff/bench_scaling.ml): Scaling microbenchmark (`N = 64, 256, 1024, 4096`, `1%` mutated keys per join + `N = 4096` revert workload) measuring wall time and OCaml GC words.

## Confirmed Live Frama-C `35.0~~dev` Defects (`HPT-01` .. `HPT-04`)

All four defects below were reproduced live offline against Frama-C `35.0~~dev`
(`framac-dropin-src:local`, commit `438c6df4c2`), tracked on GitHub
(`Harvester57/Frama-C-verification`), verified with paired controls in
[./diff/diff_report.json](./diff/diff_report.json), and formally refuted/fixed
in [./rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v):

| ID | GitHub Issue | Upstream Location | Failure Class | Summary |
| --- | --- | --- | --- | --- |
| `HPT-01` | [#416](https://github.com/Harvester57/Frama-C-verification/issues/416) | `src/lib/utils/hptmap.ml:868-899` | Soundness | `Hptmap.replace` omits `Empty`-child collapse on `None` removal, breaking Patricia canonicality (`is_empty=false` and `intersects=true` on empty map; `min_binding` raises `Not_found` on singleton) |
| `HPT-02` | [#417](https://github.com/Harvester57/Frama-C-verification/issues/417) | `src/lib/utils/hptmap.ml:1321-1337` | Soundness | `Hptmap.replace_key` hardcodes `~symmetric:true ~idempotent:true` on internal `join`, silently skipping `decide` on equal values (`10 + 10 = 10`) and flipping operand order on non-symmetric combiners |
| `HPT-03` | [#418](https://github.com/Harvester57/Frama-C-verification/issues/418) | `src/lib/utils/hptmap.ml:648-666` | Crash | `Hptmap.Make` `initial_values` crashes with `Assert_failure("src/lib/utils/hptmap.ml", 665, 21)` on any binding list of length `>= 2` |
| `HPT-04` | [#419](https://github.com/Harvester57/Frama-C-verification/issues/419) | `src/lib/utils/hptmap.ml:1340-1361` | Bug | `Hptmap.pretty_prefix` passes leaf prefix mask `-1` into `match_prefix` (`(id land 2) = p`), printing `[[]]` for valid leaves returned by `comp_prefixes` / `find_prefix` |

## Scaling Microbenchmark (`1%` Delta Join, `O(changed)` Confirmation)

Measured offline in `framac-dropin-src:local` (OCaml `5.5.2`, `bench_report.json`):

| `N` (mutated) | `Hptmap_core` pure `(==)` | `Hc_hptmap` (weak HC) | Native Frama-C `Hptmap` | `Hptmap_core` `fast_eq=false` (`O(N)`) | OCaml `Map.Make(Z)` AVL (`O(N)`) |
| --- | --- | --- | --- | --- | --- |
| `64` (`1`) | `0.15 us` (`212 w`) | `0.81 us` (`262 w`) | `0.37 us` (`328 w`) | `1.79 us` (`1,837 w`) | `1.16 us` (`787 w`) |
| `256` (`2`) | `0.33 us` (`393 w`) | `2.34 us` (`525 w`) | `0.79 us` (`656 w`) | `7.07 us` (`7,631 w`) | `4.60 us` (`3,411 w`) |
| `1024` (`10`) | `1.66 us` (`1,969 w`) | `7.92 us` (`2,950 w`) | `3.77 us` (`2,950 w`) | `33.00 us` (`30,661 w`) | `19.87 us` (`14,247 w`) |
| `4096` (`40`) | `6.68 us` (`7,891 w`) | `37.08 us` (`11,364 w`) | `19.29 us` (`12,236 w`) | `177.94 us` (`129,893 w`) | `94.27 us` (`58,875 w`) |

- **Revert / re-converged workload (`N = 4096`)**: After mutating `50%` of keys
  and reverting them back to original values (breaking physical pointer sharing
  without hash-consing), `Hc_hptmap` recovers canonical sharing (`42.7 us`,
  `11,364 w`) versus pure `(==)` without hash-consing (`141.2 us`, `122,052 w`)
  -- **`3.31x` faster** and **`10.74x` fewer allocated words**.

## Reproducing Offline

1. **Build Track B Rocq image** (reuses cached pre-`LABEL` layers):
   `docker build -t hptmap-rocq:local -f hptmap-verified/docker/Dockerfile.rocq hptmap-verified/docker`
2. **End-to-end offline verification (`6 / 6` gates, `--network=none`, zero `-v` bind mounts)**:
   `bash hptmap-verified/verify.sh`
3. **Host QA suite**:
   `python -m pytest hptmap-verified/tests -n 0`, `ruff check hptmap-verified`,
   `ruff format --check hptmap-verified`, and `mypy hptmap-verified`.
