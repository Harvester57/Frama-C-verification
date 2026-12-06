# Architecture & Verification Plan: Formally Verified `Multidim_core` (`multidim-verified/`)

> **Status: COMPLETED (Shipped in [`../multidim-verified/`](../multidim-verified/README.md))**
>
> Sections 0 to 2 are the plan as executed. Section 3 records the deviations from it and the shipped results, with figures from [`../multidim-verified/rocq/rocq_report.json`](../multidim-verified/rocq/rocq_report.json) and [`../multidim-verified/diff/diff_report.json`](../multidim-verified/diff/diff_report.json).

---

## 0. Goal

`Multidim_core` is Frama-C `34.0~beta`'s multidimensional array and structure domain (`plugins/eva/src/domains/multidim/`, option `-eva-domains multidim`): a typed memory tree whose arrays are segmentations with symbolic bounds and whose structures may be disjunctions keyed by some of their fields. The model covers `abstract_offset.ml`, `segmentation.ml`, `abstract_structure.ml` and `typed_memory.ml` (through `abstract_memory.ml`'s types). It is specified, implemented and proved in Rocq `9.2.0` on the unified Track B stack of [`../AGENTS.md`](../AGENTS.md), composed read-only on the sibling theories `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified`, bridged to upstream CompCert `3.18` without any manual mirror, extracted to OCaml `5.5.2`, and compared with live Frama-C and with a four-way `gcc` / `clang` C99 oracle.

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

[`../multidim-verified/diff/c99_multidim_oracle.c`](../multidim-verified/diff/c99_multidim_oracle.c) holds self-contained programs over arrays, matrices, structures, arrays of structures and unions. Each program prints one record per execution of a snapshot point and one record per run with the final values of its observed scalar locals; memory is observed by copying a cell into an observed local first. The output must be bit-identical under `gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0` with `-std=c99 -Wall -Wextra -Werror`, and clean under ASan and UBSan.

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
6. **Fuel.** `unify`, `is_included` and `incr_bound` on memories take a fuel and answer the join of the raw bits (or `false`) when it runs out. That the fuel computed from the sizes is always enough is not proved, and fuel exhaustion was not measured in the runs of the probe; it only costs precision, since the fallback is sound.
7. **Segment reads** return an option (no cell in range) instead of bottom, and an empty list of segments is allowed.
8. **Offsets.** `of_ival` is proved for the offsets it returns (soundness and a closure property); it returns `None` where upstream returns `` `Top ``. `add_index` mirrors upstream, including the absence of a range check (live defect, Section 3.4); the checked version is in `NegativeWitnesses.v`.
9. **Bridge scope.** Scalars of the bridge are `Tint I32 Signed`; arrays, structures and unions (active member only) of them; five theorems are about `ClightBigstep.exec_stmt`.

### 3.2 Proof figures

| File | Lines | Theorems | Lemmas |
| :--- | ---: | ---: | ---: |
| `MultidimTypes.v` | 1,123 | 0 | 46 |
| `AbstractOffset.v` | 936 | 11 | 12 |
| `Segmentation.v` | 2,419 | 16 | 82 |
| `AbstractStructure.v` | 713 | 19 | 17 |
| `TypedMemory.v` | 1,580 | 21 | 43 |
| `MultidimApi.v` | 123 | 0 | 0 |
| `MultidimCompCertBridge.v` | 1,727 | 29 | 63 |
| `NegativeWitnesses.v` | 690 | 28 | 4 |
| `Extract.v` | 387 | 0 | 0 |
| Total | `9,698` | `124` | `267` |

`verify.sh` passes 6/6 gates. Of the `124` theorems, `95` are closed under the global context, `24` depend only on the 4 standard `Stdlib` axioms that CompCert pulls in and `5` additionally on CompCert's `Events.external_functions_sem` and `Events.inline_assembly_sem`; all `29` are the bridge theorems, so no bridge theorem is closed. There is no `Admitted` and no axiom of our own. The API exports 63 operations; the extraction has `3,319` lines (`939` for the `.mli`) and references 20 names of the Zarith shim. The build of the multidim theory emits one warning (`multidim_build_warning_count: 1`).

One point differs from what Sections 0 and 1 suggest: the dune stanza lists the five sibling theories, but the `.v` files import only `IvalVerified` and `CvalueVerified`.

### 3.3 Differential figures

- C99 oracle: `153` programs, `22,559` records, four-way agreement and one clean `clang` sanitizer run (the contract asked for at least `15,000` records).
- Live multidim domain on the oracle programs (`648` program points): `110,280` checks in 10 option sets of `11,028` checks each, and `44,112` checks in 4 control runs without the domain, which have `0` failures. The upstream domain has `779` failures that no control run shows, in 3 programs (`seg_idx_unsigned_wrap`, `seg_idx_unsigned_down_wrap`, `md_idx_unsigned`); all are attributed to two catalogued defects and `0` are unexplained.
- Direct calls of the extracted operations: `600` generated cases, `0` soundness failures; 5 model checks of the catalogued defects, all passed.
- Extracted code as the Eva domain `multidim-core`: `110,280` checks in 10 configurations, `0` soundness failures, `0` crashes.
- The ten live defects are all replayed by `run_diff.sh` on the reproducers of `diff/live/` (`reproduced_live: true`).
- Precision at the show points of the default run: against the analysis without the domain, upstream's multidim domain is tighter on `10` points and equal on `630`, and the extracted domain is tighter on `6` and equal on `642`; against upstream's multidim domain the extracted domain is equal on `636` points and less precise on `4`, and `8` points are shown by its run only.
- The probe has no generated-snippet part (no Part C). The option that sets the segment limit in `34.0~beta` is `-eva-multidim-segment-limit` (values below 3 are rejected); the option `-eva-multidim-slice-limit` of the specification of this work does not exist.

### 3.4 Findings

Live defects of Frama-C `34.0~beta` (10: 8 of category `soundness`, 2 of category `crash`), all reproduced live. Nothing has been reported upstream; they are listed for separate packaging in the `frama-c` repository.

Every one of the ten live defects has a `WITNESS` entry of class `bug` in `NegativeWitnesses.v` and a closed refutation theorem (11 entries with the design finding below, `28` theorems, all closed).

Stated on the types and operations of `Multidim_core` (5 defects, `inside_modelled_core: true` in the diff report):

- `bug_multidim_union_padding` (`typed_memory.ml:228`): `raw` of a union drops the padding of the union.
- `bug_multidim_unsigned_wrap_bound` (`segmentation.ml:166-184`): a bound made from an unsigned expression ignores the wrap.
- `bug_multidim_unsigned_wrap_incr` (`cell_memory.ml:234-249`): the rewriting of the bounds at `i = i + c` ignores the wrap. It has its own entry `incr_unsigned_wrap` (`refute_incr_unsigned_wrap`, `fixed_incr_unsigned_wrap_satisfies_spec`).
- `bug_multidim_pointer_index_range` (`abstract_offset.ml:96-115`): `add_index` does not check that the new index is inside the inner array.
- `bug_multidim_partition_empty_crash` (`segmentation.ml:515-518`, category `crash`): a hint with equal bounds makes an empty segmentation, and the invariant check fails at the next update.

For the second, third and fourth of these, the repair is not in the extracted API: the range-checked `add_index_checked` and the no-wrap guard `guard_no_wrap` are defined and proved in `NegativeWitnesses.v` only, and the exported `api_ao_add_index` is the unchecked operation.

Stated on reduced models of the unmodelled glue (5 defects, `inside_modelled_core: false`, which is unchanged and correct). The reduced models are defined in `NegativeWitnesses.v` itself and written from the cited upstream lines: a table of referers (`rstate`, `ref_inv`, `assign_refs`) for the three defects of `cell_memory.ml`, a small expression type (`bexp`) for the two others. That they are faithful to `cell_memory.ml` / `cell_oracle.ml` is an assumption (see the TCB audit); the live evidence for these defects is the replay of the probe:

- `bug_multidim_copy_loses_referers` (`cell_memory.ml:310-343`, `626-637`): a structure copy does not register the destination as a referer of the bound variables.
- `bug_multidim_scope_drops_referers` (`cell_memory.ml:212-217`, `741-747`): the annotation `eva_domain_scope` drops the referer sets of the bound variables.
- `bug_multidim_oracle_addrof_crash` (`cell_oracle.ml:42-45`, category `crash`): an index expression with an address is accepted as a bound, and the oracle aborts when it is compared.
- `bug_multidim_linearity_addrof` (`segmentation.ml:137-160`): `Bound.linearity` stops at `AddrOf`, so a bound that depends on a variable is not rewritten when the variable is assigned.
- `bug_multidim_memexec_stale_bounds` (`cell_memory.ml:774-780`): the replay of a cached call restores a variable but not the bounds that use it.

Model-level finding, proved on the transcription only and not shown reachable from a C program (1): `design_weak_erase_array_bounds` (`typed_memory.ml:252-253`).

The probe also records 7 rejected candidates; every rejection rests on manual container runs that `run_diff.sh` does not replay. The attribution of the `779` live failures on the oracle programs to `bug_multidim_unsigned_wrap_bound` and `bug_multidim_unsigned_wrap_incr` rests on manual counterfactual runs, as the diff report says. Details are in [`../multidim-verified/README.md`](../multidim-verified/README.md).

### 3.5 Limitations

The limits of the model, of the bridge and of the evidence are listed in [`../multidim-verified/README.md`](../multidim-verified/README.md) and [`../multidim-verified/TCB_AUDIT.md`](../multidim-verified/TCB_AUDIT.md). In short:

- the glue of the domain (`cell_memory.ml`, `cell_location.ml`, `cell_oracle.ml`, `multidim.ml`) is not modelled; the theorems of five live defects are about reduced models whose faithfulness is assumed;
- bounds are a variable plus a constant in unbounded integers;
- `add_index_checked` and `guard_no_wrap` are not part of the extracted API;
- the glue of `diff_probe.ml` that runs the extracted code as an Eva domain is unverified, and it is where the hypotheses of the theorems are established;
- the fuel sufficiency is not proved, and fuel exhaustion was not measured;
- the bridge covers `Tint I32 Signed` scalars, arrays, structures and unions with the active member only, and no bridge theorem is closed;
- the model is a transcription compared with upstream by testing, and the domain is not wired into Eva.
