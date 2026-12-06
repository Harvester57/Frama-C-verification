# Architecture & Verification Plan: Formally Verified `Multidim_core` (`multidim-verified/`)

> **Status: COMPLETED (Shipped in [`../multidim-verified/`](../multidim-verified/README.md))**
>
> Sections 0 to 2 are the plan as executed. Section 3 records the deviations from it and the shipped results, with figures from [`../multidim-verified/rocq/rocq_report.json`](../multidim-verified/rocq/rocq_report.json) and [`../multidim-verified/diff/diff_report.json`](../multidim-verified/diff/diff_report.json).

---

## 0. Goal

`Multidim_core` is Frama-C `34.0~beta`'s multidimensional array and structure domain (`src/plugins/eva/domains/multidim/`, option `-eva-domains multidim`): a typed memory tree whose arrays are segmentations with symbolic bounds and whose structures may be disjunctions keyed by some of their fields. The model covers `abstract_offset.ml`, `segmentation.ml`, `abstract_structure.ml` and `typed_memory.ml` (through `abstract_memory.ml`'s types). It is specified, implemented and proved in Rocq `9.2.0` on the unified Track B stack of [`../AGENTS.md`](../AGENTS.md), composed read-only on the sibling theories `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified`, bridged to upstream CompCert `3.18` without any manual mirror, extracted to OCaml `5.5.2`, and compared with live Frama-C and with a four-way `gcc` / `clang` C99 oracle.

The glue of the domain (`cell_memory.ml`, `cell_location.ml`, `cell_oracle.ml`, `multidim.ml`: the map from bases to memories, the referer sets of bound variables, the translation of C expressions to bounds, memexec) is outside the model. It is exercised by the live differential runs only.

---

## 1. Architecture (`multidim-verified/`)

### 1.1 Design decisions

1. **Stack and staging.** [`../multidim-verified/docker/Dockerfile.rocq`](../multidim-verified/docker/Dockerfile.rocq) builds `multidim-rocq:local`. The theory `MultidimVerified` is built in an isolated staging workspace next to unmodified copies of the five sibling theories; `zarith_shim.ml` is byte-identical to the siblings'.
2. **Concrete model.** A concrete memory is an untyped tree (`ctree`): a scalar cell (`CUninit`, `CInt z`, `CPtr b o`), an array (one tree per integer index), a structure (one tree per field), or a union (the active member, its tree, and the residue: the bytes that the active member does not cover). A concrete access is a path of steps (`PIdx`, `PFld`, `PUFld`); `cread` and `cupd` are the reads and updates along a path.
3. **Assumption U1 (unions).** Reading a member that is not the active one gives any tree that satisfies every bit property (`bit`: uninitialized, zero, or any value over a set of bases) satisfied by both the active content and the residue (`pun`, `uview`). This is the only reinterpretation in the model. Floats and the byte-level reinterpretation of a scalar at another type are not modelled.
4. **Bounds.** A bound is a constant or a variable plus a constant (`mbound`), evaluated in unbounded integers in an environment `var_id -> Z`. Upstream allows any linear C expression. The oracle maps a variable to an `IvalVerified` interval; the unification takes one oracle per side.
5. **Abstract values.** `bit` mirrors `Abstract_memory.Bit`; a scalar (`mval`) is bottom, an `IvalVerified` interval or any value over a set of bases, with an initialization flag. Intervals are used under the guard `itv_wfb`.
6. **Generic layers.** `Segmentation.v` and `AbstractStructure.v` are generic in the type of the contents; what upstream takes from functor arguments (`smash`, `of_raw`, `raw`, the unification and update functions) is passed explicitly, and every soundness statement is generic in the predicate that relates a content and a concrete tree. `TypedMemory.v` instantiates them on `mem`; the functions that upstream defines through recursive modules take a fuel (computed from the size of the memories) and answer the raw bits when it runs out.
7. **Shape of the statements.** `gamma e m t` (environment, abstract memory, concrete tree). Reads: every tree read along a path of the offset is in the result. Updates: for every concrete update along a path of the offset by a relation `R`, the result contains the updated tree, provided that the leaf function is sound for `R`; weak updates also contain the unchanged tree. Lattice: `join`, `widen` and `smash` contain both operands; `is_included` implies inclusion of the concretizations; `incr_bound` is sound from the environment before the assignment to the one after.
8. **Totality.** Upstream's `assert false` and `` `Bottom `` paths become options or sound fallbacks; a segmentation with no segment is a value (every cell is padding).

### 1.2 Proof stack

| File | Content |
| :--- | :--- |
| `MultidimTypes.v` | Bits, scalars, bounds, oracle, types and `are_typ_compatible`, concrete trees, `mem`, `raw`, `gamma`, offsets and `gamma_off` |
| `AbstractOffset.v` | `append`, `add_index`, `is_singleton`, `references`, `of_var_address`, `of_ival` |
| `Segmentation.v` | Comparison of bounds, aging bounds, `single`, `raw`, `read`, `remove_empty`, `smash`, `unify`, `update`, `limit_size`, `add_bounds`, `hull`, `incr_bound` |
| `AbstractStructure.v` | Structures and disjunctions: `read`, `update`, `unify`, `is_included`, `weak_erase`, key evaluation |
| `TypedMemory.v` | `top`, `zero`, `is_top`, `get`, `extract`, `erase`, `set`, `overwrite`, `reinforce`, `is_included`, `join`, `widen`, `incr_bound`, `segmentation_hint` |
| `MultidimCompCertBridge.v` | Layout of a tree in a CompCert memory, loads and stores along paths, an initialization loop and a tagged-structure update in `ClightBigstep` |
| `MultidimApi.v` | Non-dependent `api_*` extraction interface |
| `NegativeWitnesses.v` | Refutations of the upstream behaviours found defective, and the fixed counterparts |
| `Extract.v` | `Print Assumptions` for every theorem, extraction |

### 1.3 C99 oracle contract

[`../multidim-verified/diff/c99_multidim_oracle.c`](../multidim-verified/diff/c99_multidim_oracle.c) holds self-contained programs over arrays, matrices, structures, arrays of structures and unions. Each program prints its type layout and one record per observed cell at fixed program points. The output must be bit-identical under `gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0` with `-std=c99 -Wall -Wextra -Werror`, and clean under ASan and UBSan.

---

## 2. Phased Execution

| Phase | Work | Mode |
| :--- | :--- | :--- |
| 0 | Worktree, read the upstream sources in `framac-analysis:latest`, freeze `MultidimTypes.v` | lead |
| 1 | `AbstractOffset.v`, `Segmentation.v`, `AbstractStructure.v`; C99 oracle; live bug hunt | lead and parallel workers with disjoint files |
| 2 | `TypedMemory.v`; CompCert bridge | lead; worker |
| 3 | `MultidimApi.v`, `NegativeWitnesses.v`, `Extract.v`, `verify.sh` | lead; worker |
| 4 | `diff_probe.ml`, `run_diff.sh`, replay of the live defects | worker |
| 5 | README, TCB audit, tests, required host checks | lead |

---

## 3. Deviations and Results

### 3.1 Deviations from the plan and from upstream

1. **Lenient concretization.** The concrete tree is untyped, so the join of an array with raw bits could not be shown to contain a raw tree. `gamma` therefore reads a tree of another shape through the views `as_arr` and `as_str` (every cell or field is the tree itself), and a union memory on a non-union tree asks the member and the padding to hold on the whole tree. On trees of the matching shape the meaning is the planned one.
2. **`raw` of a union** joins the padding of the union (upstream returns the bits of the active member only: live defect, Section 3.4).
3. **`weak_erase` of an array** gives raw bits instead of keeping the bounds: the erased states do not have to order the bounds (`weak_erase_array_bounds` in `NegativeWitnesses.v`, model level only). The cases of a disjunction are erased one by one.
4. **Guards on bounds that upstream does not have.** Turning raw bits into an array in the unification (`raw_to_array`) and adding hint bounds to raw bits (`add_bounds`) require the oracle to prove that the bounds are ordered. The update and hint theorems carry the premise that the offset denotes at least one path (`off_inh`); strong updates and `reinforce` require a single path (`off_single`).
5. **`Top` fallback of an update** through an incompatible type is the join of the raw bits with the bits written (`fb`), where upstream calls the leaf function weakly on `void`.
6. **Fuel.** `unify`, `is_included` and `incr_bound` on memories take a fuel and answer the join of the raw bits (or `false`) when it runs out. The fuel computed from the sizes is enough for the runs of the probe; this is not proved.
7. **Segment reads** return an option (no cell in range) instead of bottom, and an empty list of segments is allowed.
8. **Offsets.** `of_ival` is proved for the offsets it returns (soundness and a closure property); it returns `None` where upstream returns `` `Top ``. `add_index` mirrors upstream, including the absence of a range check (live defect, Section 3.4); the checked version is in `NegativeWitnesses.v`.
9. **Bridge scope.** Scalars of the bridge are `Tint I32 Signed`; arrays, structures and unions (active member only) of them; five theorems are about `ClightBigstep.exec_stmt`.
