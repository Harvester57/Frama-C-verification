# `Multidim_core`: Formally Verified Model of the Eva Multidim Domain

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** An abstract memory tree for one base whose leaves are scalar values (an integer interval or a set of bases, with an initialization flag), whose arrays are lists of segments between symbolic bounds, and whose structures are field lists or disjunctions keyed by field valuations. Operations read, write, erase, join and widen such trees along abstract offsets made of index ranges and field accesses.
>
> **Central types:** `mem` (inductive type, `6` constructors, [`MultidimTypes.v`](./rocq/MultidimTypes.v)); `aoffset` (inductive type, `3` constructors, [`MultidimTypes.v`](./rocq/MultidimTypes.v)); `sval` (inductive type, `3` constructors, [`MultidimTypes.v`](./rocq/MultidimTypes.v)); `mbound` (inductive type, `2` constructors, [`MultidimTypes.v`](./rocq/MultidimTypes.v)).
>
> **Limits of the model:**
>
> - Scalar cell contents are uninitialized, an integer or an address; floats and reinterpretation of a cell at another scalar type are outside the model. (`bit_eqb` in [`MultidimTypes.v`](./rocq/MultidimTypes.v))
> - An abstract scalar is an integer interval or a set of bases; small integer sets and floats are not kept. (`gamma_bit_top` in [`MultidimTypes.v`](./rocq/MultidimTypes.v))
> - A segmentation bound is a constant or a variable plus a constant; other expressions are not bounds. (`gamma_mval_top` in [`MultidimTypes.v`](./rocq/MultidimTypes.v))
> - The abstract memory type is a tree for the content of one base; it has no map from bases to trees. (`mem` in [`MultidimTypes.v`](./rocq/MultidimTypes.v))
>
> **Operations:** `63` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). The verified fork holds no module of this stage: its `63` operations are class C (the stage has a differential report; method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*).
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-14`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

`Multidim_core` is a Rocq `9.2.0` model of the core of the "multidim" abstract domain of Frama-C `34.0~beta` Eva (`plugins/eva/src/domains/multidim/`, option `-eva-domains multidim`): a typed memory tree whose arrays are segmentations with symbolic bounds and whose structures may be disjunctions keyed by some of their fields. The model covers `abstract_offset.ml`, `segmentation.ml`, `abstract_structure.ml` and `typed_memory.ml`, with the bits of `abstract_memory.ml`. It is proved sound, extracted to OCaml `5.5.2`, bridged to upstream CompCert `3.18` memory and `Clight` / `ClightBigstep` on a fragment, and compared with live Frama-C and with a four-way `gcc` / `clang` C99 oracle. It follows the unified Track B stack of [`../AGENTS.md`](../AGENTS.md).

The glue of the domain (`cell_memory.ml`, `cell_location.ml`, `cell_oracle.ml`, `multidim.ml`) is not modelled. Every one of the ten live defects found has a closed refutation theorem: five are stated on the types and operations of `Multidim_core`, five on reduced models of the unmodelled glue (three in `cell_memory.ml`, one in `cell_oracle.ml`, one about a bound expression that the model cannot express), whose faithfulness is an assumption; see "Findings" and "Limitations".

The proof and differential figures below come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (written by [`./rocq/verify.sh`](./rocq/verify.sh)) and from [`./diff/diff_report.json`](./diff/diff_report.json) (written by [`./diff/run_diff.sh`](./diff/run_diff.sh)); [`./tests/test_multidim_verified.py`](./tests/test_multidim_verified.py) checks the headline figures against both reports.

---

## File Index

| File | Role |
| :--- | :--- |
| [`./rocq/MultidimTypes.v`](./rocq/MultidimTypes.v) | Bits, scalar values, bounds, oracles, types, concrete trees, the memory tree `mem`, `raw`, the concretization `gamma`, offsets and `gamma_off` |
| [`./rocq/AbstractOffset.v`](./rocq/AbstractOffset.v) | `append`, `add_index`, `is_singleton`, `references`, `of_var_address`, `of_ival` |
| [`./rocq/Segmentation.v`](./rocq/Segmentation.v) | Comparison of bounds under an oracle, and the segmentation operations: `single`, `raw`, `read`, `remove_empty`, `unify`, `update`, `add_bounds`, `hull`, `incr_bound` |
| [`./rocq/AbstractStructure.v`](./rocq/AbstractStructure.v) | Structures and disjunctions of structures: `read`, `update`, `unify`, `is_included`, `weak_erase` |
| [`./rocq/TypedMemory.v`](./rocq/TypedMemory.v) | `top`, `zero`, `is_top`, `get`, `extract`, `erase`, `set`, `overwrite`, `reinforce`, `is_included`, `join`, `widen`, `smash`, `incr_bound`, `segmentation_hint` |
| [`./rocq/MultidimApi.v`](./rocq/MultidimApi.v) | The 63 exported `api_*` operations (plain wrappers, no theorem) |
| [`./rocq/MultidimCompCertBridge.v`](./rocq/MultidimCompCertBridge.v) | Bridge to `compcert.common.{Memory,Values,Globalenvs,Events}`, `compcert.lib.Integers`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 11 catalogued upstream behaviours with refutation, fixed and companion theorems, one `WITNESS` line each: the ten live defects (five on `Multidim_core`, five on reduced models of the glue defined in the file) and one design-level finding |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for every theorem, extraction directives |
| [`./rocq/extracted/multidim_core_rocq.ml`](./rocq/extracted/multidim_core_rocq.ml), [`./rocq/extracted/multidim_core_rocq.mli`](./rocq/extracted/multidim_core_rocq.mli) | Committed extraction (`3,510` and `959` lines) |
| [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) | Zarith shim, byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) |
| [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json) | Six-gate offline verification and its report |
| [`./diff/c99_multidim_oracle.c`](./diff/c99_multidim_oracle.c) | C99 oracle: `153` programs |
| [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json) | Live differential probe (Parts A, B, D, E and the catalogue of live defects) and its report |
| [`./diff/live/`](./diff/live/) | The 10 reproducers of the live defects |
| [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) | Image `multidim-rocq:local` (the layers before `LABEL` are those of the `Gauges_core` image) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base audit |
| [`../docs/PLAN_MULTIDIM_VERIFIED.md`](../docs/PLAN_MULTIDIM_VERIFIED.md) | Plan as shipped, deviations and results |

There are 9 `.v` files: 8 proof and definition files and `Extract.v`.

---

## Scope: 63 Exported Operations

[`./rocq/MultidimApi.v`](./rocq/MultidimApi.v) exports 63 `api_*` values, all listed in the extraction command of `Extract.v` and present in the extracted `.mli`:

| Group | Count | Content |
| :--- | ---: | :--- |
| Bits, scalar values and types | 17 | `bit_join`, `bit_is_included`, `bit_eqb`; the scalar values `mv_*` (constructors, conversions to and from bits, `join`, `widen`, `is_included`, `narrow`); `typ_eqb`, `typ_size`, `are_typ_compatible` |
| Abstract offsets | 8 | `ao_eqb`, `ao_append`, `ao_add_index`, `ao_is_singleton`, `ao_references`, `ao_of_var_address`, `ao_of_ival`, `path_bit_offset` |
| Bounds | 10 | `b_cmp`, `b_lt`, `b_le`, `b_eq`, `b_to_integer`, `b_lower_bound`, `b_upper_bound`, `mb_succ`, `mb_pred`, `mb_incr` |
| Segmentations and structures of memories | 7 | `seg_single`, `seg_raw`, `seg_hull`, `seg_remove_empty`, `seg_aging`, `st_read`, `st_raw` |
| Typed memories | 21 | `mk_cfg`; `raw`, `of_raw`, `of_value`, `to_value`; `top`, `zero`, `is_top`; `get`, `extract`; `weak_erase`, `erase`, `set`, `overwrite`, `reinforce`; `is_included`, `join`, `widen`, `smash`; `incr_bound`, `segmentation_hint` |

No wrapper takes or returns a proof, and there is no faithful-upstream variant in the interface. `api_ao_add_index` is the operation of upstream, without a range check (see "Findings", defect 7): the range-checked `add_index_checked` and the no-wrap guard `guard_no_wrap` are defined and proved in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) only and are not part of the extracted API.

The configuration `cfg` of the model holds the option `-eva-multidim-disjunctive-invariants`, the segment limit and the key fields of each structure. The option that sets the segment limit in `34.0~beta` is `-eva-multidim-segment-limit` (default 8; values below 3 are rejected by the option parser). The specification of this work named an option `-eva-multidim-slice-limit`: no option of that name exists in `34.0~beta`.

---

## Semantics and Design Decisions

- **Concrete model.** A concrete memory is an untyped tree (`ctree`): a scalar cell (`CUninit`, `CInt z`, `CPtr b o`), an array (one tree per integer index), a structure (one tree per field) or a union (the active member, its tree, and the residue: the bytes that the active member does not cover). A concrete access is a path of steps (`PIdx`, `PFld`, `PUFld`); `cread` and `cupd` are the reads and updates along a path.
- **Assumption U1 (unions).** Reading a member that is not the active one gives any tree that satisfies every bit property (uninitialized, zero, or any value over a set of bases) satisfied by both the active content and the residue. This is the only reinterpretation in the model: floats and the byte-level reinterpretation of a scalar at another type are not modelled.
- **Bounds.** A bound is a constant or a variable plus a constant (`mbound`), evaluated in unbounded integers in an environment `var_id -> Z`. Upstream accepts any linear C expression. An oracle maps a variable to an `IvalVerified` interval; a unification takes one oracle per side.
- **Abstract values.** A `bit` mirrors `Abstract_memory.Bit`; a scalar (`mval`) is bottom, an `IvalVerified` interval or any value over a set of bases, with an initialization flag.
- **Generic layers.** `Segmentation.v` and `AbstractStructure.v` are generic in the type of the contents; what upstream takes from functor arguments (`smash`, `of_raw`, `raw`, the unification and update functions) is passed explicitly, and every soundness statement is generic in the predicate that relates a content and a concrete tree. `TypedMemory.v` instantiates them on `mem`.
- **Lenient concretization.** `gamma e m t` relates an environment, an abstract memory and a concrete tree. Because the tree is untyped, `gamma` reads a tree of another shape through the views `as_arr` and `as_str` (every cell or field is the tree itself). On trees of the matching shape the meaning is the expected one.
- **Shape of the statements.** Reads: every tree read along a path of the offset is in the result. Updates: for every concrete update along a path of the offset, the result contains the updated tree, provided that the function applied at the leaves is sound; weak updates also contain the unchanged tree. Lattice: `join`, `widen` and `smash` contain both operands; `is_included` implies inclusion of the concretizations; `incr_bound` is sound from the environment before the assignment to the one after.
- **Totality.** The `assert false` and `` `Bottom `` paths of the source become options or sound fallbacks. A segmentation with no segment is a value (every cell is padding).
- **Composition.** The dune stanza lists the five sibling theories `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified`; the `.v` files import `IvalVerified` and `CvalueVerified` only. There is no float shim: the model is integer-only.

### Sound fallbacks

- **Fuel.** `unify` (hence `join`, `widen`, `smash`), `is_included` and `incr_bound` on memories take a fuel computed from the sizes of the memories. When it runs out they answer the join of the raw bits (or `false` for the inclusion test). These answers are proved sound; that the computed fuel is always enough is not proved.
- **Incompatible type.** An update through a type that is not compatible with the memory gives the join of the raw bits with the bits written, where upstream calls the leaf function weakly on `void`.
- **`weak_erase` of an array** gives raw bits instead of keeping the bounds (`design_weak_erase_array_bounds`).
- **Bounds that the oracle cannot order.** Turning raw bits into an array during a unification, and adding hint bounds to raw bits, require the oracle to prove that the bounds are ordered (upstream builds the array in any case); a hint that fails the test leaves the raw bits unchanged.
- **Offsets.** `ao_of_ival` returns `None` where upstream returns `` `Top ``; an update returns `None` exactly when the leaf function returns `None` or the offset cannot be followed.

---

## What the Theorems Claim (and Do Not Claim)

**Claimed.**

- Soundness with respect to the concretization for the operations of the four model files: `AbstractOffset.ao_append_sound`, `ao_add_index_sound`, `ao_is_singleton_sound`, `ao_of_ival_sound`; `Segmentation.b_cmp_sound`, `seg_read_sound`, `seg_update_sound`, `seg_unify_sound_l` / `seg_unify_sound_r`, `seg_is_included_sound`, `seg_add_bounds_sound`, `seg_incr_bound_sound`; `AbstractStructure.st_read_sound`, `st_update_sound`, `dj_read_sound`, `dj_update_sound`, `dj_unify_sound_l` / `dj_unify_sound_r`, `dj_is_included_sound`; `TypedMemory.tm_get_sound`, `tm_extract_sound`, `tm_set_sound`, `tm_erase_sound`, `tm_overwrite_sound`, `tm_reinforce_sound`, `tm_join_sound_l` / `tm_join_sound_r`, `tm_widen_sound_l` / `tm_widen_sound_r`, `tm_smash_sound_l` / `tm_smash_sound_r`, `tm_is_included_sound`, `tm_incr_bound_sound`, `tm_segmentation_hint_sound`. The exported `api_*` values are these operations by definition (`MultidimApi.v` states no theorem of its own).
- The hypotheses are part of the statements: the oracle is sound for the environment (`oracle_sound`); an update needs an offset that denotes at least one path (`off_inh`), and a strong update or `reinforce` an offset that denotes exactly one (`off_single`); `tm_incr_bound_sound` needs `env_incr`, that is, the new value of the variable is the old one plus the increment in unbounded integers.
- On the CompCert side: a tree laid out in a CompCert memory (`tree_at`, defined with `Ctypes.sizeof`, `Ctypes.field_offset` and `Ctypes.union_field_offset`) is read and written along a path by `Mem.load` and `Mem.store` as `cread` and `cupd` say (`bridge_load_path`, `bridge_store_path`, `bridge_load_store_path`, with instances for an array cell, a structure field, a field of an array of structures, a cell of a two-dimensional array and the active member of a union); the abstract memories contain the trees so obtained (`bridge_*_in_gamma`, `bridge_*_itv`); the loop `for (i = 0; i < N; i++) a[i] = v;` and the update `s.tag = c; s.val = w;` are Clight statements, with theorems for every `ClightBigstep.exec_stmt` execution (`bridge_init_iteration`, `bridge_init_loop_sound`, `bridge_init_for_sound`, `bridge_tagged_update_exec`) and one constructed execution of the loop (`bridge_init_for_exec`).

**Not claimed.**

- Nothing is proved about Frama-C's own OCaml code; the model is a transcription, compared with it by testing only.
- Nothing is proved about the glue of the domain: `cell_memory.ml` (the map from bases to memories, the referer sets of the bound variables, memexec), `cell_location.ml` (the translation of an lvalue to an offset), `cell_oracle.ml` and `multidim.ml`. A user of the extracted operations has to establish the hypotheses above; in the probe this is done by hand-written, unverified code.
- No completeness, no optimality, no convergence of widening, no termination bound beyond the fuel.
- The bridge covers scalars of type `Tint I32 Signed`, and arrays, structures and unions of them; for a union, the active member only (plus the reading of an `int` member when the active one is an `int` too). Bit-fields, other integer types, pointers stored in memory and floats have no tree. The CompCert port is x86-64.
- No bridge theorem is closed under the global context: `24` carry the four `Stdlib` axioms that CompCert pulls in, and `5` also carry CompCert's two `Events` parameters. The bridge theorems about statements are big-step: they speak of terminating executions.

---

## Summary of Verified Results

| Item | Value |
| :--- | :--- |
| `verify.sh` | 6/6 gates: `source_hygiene`, `clean_build`, `assumption_audit`, `extraction_hygiene`, `ocaml_compile_and_smoke`, `negative_witnesses_and_report` |
| Proved statements | `391`: `124` Theorems + `267` Lemmas, `0` `Admitted`, `0` axioms of our own |
| `Print Assumptions` | `124` theorems audited: `95` closed under the global context, `24` with the 4 standard `Stdlib` axioms only, `5` with those and CompCert's `Events.external_functions_sem` / `Events.inline_assembly_sem`; `unexpected_axioms: []` |
| Rocq size | `9,674` lines in 9 `.v` files |
| CompCert bridge | `29` theorems + `63` lemmas (`0` closed, `24` with the 4 axioms only, `5` with the two `Events` parameters) |
| Negative witnesses | 11 entries, `28` theorems, all closed: 10 `bug` (5 on the types and operations of `Multidim_core`, 5 on reduced models of the glue), 1 `design`, 0 `precond`, 0 `cand` |
| Extraction | 63 `api_*` values; `3,510`-line `.ml`, `959`-line `.mli`; no `Obj.magic`, `assert false`, physical equality, mutable reference or float primitive; identical to the committed files |
| C99 oracle | `153` programs, `22,559` records, byte-identical across `gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0`; one `clang` ASan + UBSan run, clean, same output |
| Live multidim domain, oracle programs | `648` program points; 10 option sets of `11,028` checks each, `110,280` checks; 4 control runs without the domain, `44,112` checks, `0` failures; `779` failures of the upstream domain that the control runs do not show, in 3 programs, all attributed to two catalogued defects, `0` unexplained |
| Live defects | 10 catalogued (8 `soundness`, 2 `crash`), 10 reproduced live by `run_diff.sh` |
| Direct calls of the extracted operations | `600` generated cases (among them `5,125` strong writes and `2,771` weak writes), `0` soundness failures; 5 model checks of the catalogued defects, all passed |
| Extracted code as an Eva domain | `110,280` checks in 10 configurations, `0` soundness failures, `0` crashes |

The build log of the multidim theory contains one compiler warning (`multidim_build_warning_count: 1`).

---

## Frama-C `34.0~beta` Findings

Per Section 1 of [`../AGENTS.md`](../AGENTS.md), no upstream bug report is created in this repository. Nothing has been reported upstream: the ten live defects below are listed for separate packaging in the `frama-c` repository.

File names are relative to `plugins/eva/src/domains/multidim/` in the `34.0~beta` source tree; the line numbers are those of [`./diff/diff_report.json`](./diff/diff_report.json) (`known_bugs`, field `location`). (`rocq_report.json`, `verify.sh` and the headers of the `.v` files write this directory `src/plugins/eva/domains/multidim/`, which is not its path in `34.0~beta`.)

### Confirmed live defects (10)

Every one is reproduced by `run_diff.sh` on live Frama-C (`reproduced_live: true`) from a reproducer under [`./diff/live/`](./diff/live/). Each reproducer is one C file for Frama-C and for a compiler; the compiled program is built with `gcc` and `clang`, and with `clang -fsanitize=undefined,address` (`concrete_sanitizer: clean` for all ten). For the 8 soundness defects, a program point that the compiled program reaches is dead for `frama-c -eva -eva-domains multidim`, with `0` alarms and exit code `0`, while the same command without the domain shows it. For the 2 crashes, the analysis with the domain stops with an error and the control run ends normally.

Every one of the ten defects has a `WITNESS` entry of class `bug` in `NegativeWitnesses.v`, with a closed refutation theorem (`refute_<stem>`) and a fixed counterpart (`fixed_<stem>_satisfies_spec`). "Theorem on `Multidim_core`" means: the theorems are stated on the types and operations of `Multidim_core` (`inside_modelled_core: true` in the diff report). "Theorem on a reduced model" means: the defect is in the glue that `Multidim_core` does not model (`inside_modelled_core: false`), and its theorems are about a reduced model defined in `NegativeWitnesses.v` itself, written from the cited upstream lines: a table of referers (`rstate`, `ref_inv`, `assign_refs`) for defects 2, 5 and 10, a small expression type (`bexp`) for defects 6 and 8. That a reduced model is faithful to `cell_memory.ml` / `cell_oracle.ml` (and to `Bound.linearity` of `segmentation.ml` for defect 8) is an assumption; the live evidence for these five defects is the replay of the probe.

| # | Identifier | Category | Upstream file and lines | Reproducer | Status in `Multidim_core` |
| ---: | :--- | :--- | :--- | :--- | :--- |
| 1 | `bug_multidim_union_padding` | `soundness` | `typed_memory.ml:228` (`raw`, `Union` case) | [`./diff/live/union_padding.c`](./diff/live/union_padding.c) | Theorem on `Multidim_core` (`WITNESS raw_union_padding`) |
| 2 | `bug_multidim_copy_loses_referers` | `soundness` | `cell_memory.ml:337-343`, `310-326`, `626-637`; `typed_memory.ml:606-613` | [`./diff/live/copy_loses_referers.c`](./diff/live/copy_loses_referers.c) | Theorem on a reduced model (`WITNESS copy_loses_referers`, table of referers) |
| 3 | `bug_multidim_unsigned_wrap_bound` | `soundness` | `segmentation.ml:166-184`, `199-202`, `253-271` | [`./diff/live/unsigned_wrap_bound.c`](./diff/live/unsigned_wrap_bound.c) | Theorem on `Multidim_core` (`WITNESS bound_unsigned_wrap`); the repair is not in the extracted API |
| 4 | `bug_multidim_unsigned_wrap_incr` | `soundness` | `cell_memory.ml:234-249`; `segmentation.ml:224-240` | [`./diff/live/unsigned_wrap_incr.c`](./diff/live/unsigned_wrap_incr.c) | Theorem on `Multidim_core` (`WITNESS incr_unsigned_wrap`); the repair is not in the extracted API |
| 5 | `bug_multidim_scope_drops_referers` | `soundness` | `cell_memory.ml:212-217`, `741-747` | [`./diff/live/scope_drops_referers.c`](./diff/live/scope_drops_referers.c) | Theorem on a reduced model (`WITNESS scope_drops_referers`, table of referers) |
| 6 | `bug_multidim_oracle_addrof_crash` | `crash` | `cell_oracle.ml:42-45`; `segmentation.ml:139-140` | [`./diff/live/oracle_addrof_crash.c`](./diff/live/oracle_addrof_crash.c) | Theorem on a reduced model (`WITNESS oracle_addrof_crash`, expression type `bexp`) |
| 7 | `bug_multidim_pointer_index_range` | `soundness` | `abstract_offset.ml:96-115`, called from `cell_location.ml:58-69`, `83-86` | [`./diff/live/pointer_index_range.c`](./diff/live/pointer_index_range.c) | Theorem on `Multidim_core` (`WITNESS add_index_out_of_range`); the repair is not in the extracted API |
| 8 | `bug_multidim_linearity_addrof` | `soundness` | `segmentation.ml:137-160`, `224-240` | [`./diff/live/linearity_addrof.c`](./diff/live/linearity_addrof.c) | Theorem on a reduced model (`WITNESS linearity_addrof`, expression type `bexp`): a bound of `Multidim_core` cannot hold such an expression |
| 9 | `bug_multidim_partition_empty_crash` | `crash` | `segmentation.ml:515-518` through `521-534`; `typed_memory.ml:531-537` | [`./diff/live/partition_empty_crash.c`](./diff/live/partition_empty_crash.c) | Theorem on `Multidim_core` (`WITNESS empty_segmentation`) |
| 10 | `bug_multidim_memexec_stale_bounds` | `soundness` | `cell_memory.ml:774`, `779-780`, `446-452` | [`./diff/live/memexec_stale_bounds.c`](./diff/live/memexec_stale_bounds.c) | Theorem on a reduced model (`WITNESS memexec_stale_bounds`, table of referers) |

One-line causes:

1. **`bug_multidim_union_padding`.** `raw` of a union returns the bits of the active member only and drops the padding of the union. After a test of the small member (`if (u.c == 0)`), the read of the larger member `u.i` is answered from the small member alone, and the branch the program takes is dead. Theorems: `refute_raw_union_padding`, `fixed_raw_union_padding_satisfies_spec`, `companion_raw_union_padding_values`. The `raw` of `Multidim_core` joins the padding.
2. **`bug_multidim_copy_loses_referers`.** A structure copy copies the segmentation of the source with its symbolic bounds, but the destination base is not registered as a referer of the bound variables: a later write to the index variable leaves the bounds of the copy unchanged. Theorems, on the reduced table of referers: `refute_copy_loses_referers` (the copy breaks the invariant `ref_inv`), `fixed_copy_loses_referers_satisfies_spec`, `companion_copy_loses_referers_stale`.
3. **`bug_multidim_unsigned_wrap_bound`.** `Bound.of_exp` turns the C expression `e + c` into the mathematical bound `e + c`. In an unsigned type the C value is taken modulo `2^N`, so `a[i + 4294967295u]` with `i == 1` (that is, `a[0]`) is recorded at index `i + 4294967295`. Theorems: `refute_bound_unsigned_wrap`, `fixed_bound_unsigned_wrap_satisfies_spec` (for the guard `guard_no_wrap`).
4. **`bug_multidim_unsigned_wrap_incr`.** `i = i + c` rewrites every bound `i + j` into `i + j - c` in unbounded integers. When the unsigned variable wraps (`i--` at `0`) the rewritten bounds no longer denote the same cells. Theorems: `refute_incr_unsigned_wrap`, `fixed_incr_unsigned_wrap_satisfies_spec` (for the guard `guard_no_wrap`).
5. **`bug_multidim_scope_drops_referers`.** The annotation `eva_domain_scope multidim, a;` executed after `a` already has symbolic bounds removes the map entries of the bound variables together with their referer sets: later writes to those variables no longer update `a`. Theorems, on the reduced table of referers: `refute_scope_drops_referers`, `fixed_scope_drops_referers_satisfies_spec`.
6. **`bug_multidim_oracle_addrof_crash`.** An index expression that contains `&x` or an array-to-pointer decay is accepted as a symbolic bound, but the oracle of the domain aborts as soon as that bound must be compared (exit code `4`, "This type of array index expression is not supported"). Theorems, on the reduced expression type `bexp`: `refute_oracle_addrof_crash` (the oracle is not total on the expressions accepted as bounds), `fixed_oracle_addrof_crash_satisfies_spec`.
7. **`bug_multidim_pointer_index_range`.** `p[i]` with `p` pointing into an inner array is located at `inner[k + i]` without checking the size of the inner array (the source has the comment "TODO: is the new range inside bounds ?"): a byte pointer walking over `unsigned char m[2][4]` writes to the wrong cell of the abstract memory. Theorems: `refute_add_index_out_of_range`, `fixed_add_index_out_of_range_satisfies_spec` (for `add_index_checked`), two companions.
8. **`bug_multidim_linearity_addrof`.** A bound such as `&b[j] - &b[0]` depends on `j`, but `Bound.linearity` stops at `AddrOf` and answers `0`: assigning `j` keeps the bound unchanged, and the later read is bottom without alarm. Theorems, on the reduced expression type `bexp`: `refute_linearity_addrof`, `fixed_linearity_addrof_satisfies_spec`.
9. **`bug_multidim_partition_empty_crash`.** The annotation `array_partition a, 0, i;` on an array without segmentation, with bounds that are equal at that point, builds a segmentation whose only segment is empty; the next update removes it and the invariant check fails (exit code `125`, "Assertion failed" at line 517 of `segmentation.ml`). Theorems: `refute_empty_segmentation`, `fixed_empty_segmentation_satisfies_spec`, `fixed_empty_segmentation_check_satisfies_spec`, `companion_empty_segmentation_hint`. In `Multidim_core` a segmentation without segment is a value.
10. **`bug_multidim_memexec_stale_bounds`.** With the default memexec cache, replaying a cached call that modifies a variable used in the bounds of an array of the caller restores the variable but not the array. With `-eva-no-memexec` the upstream domain shows every point of the reproducer. Theorems, on the reduced table of referers: `refute_memexec_stale_bounds` (a replay that leaves the bounds as they were), `fixed_memexec_stale_bounds_satisfies_spec` (for `assign_refs`).

What the repair of each defect rests on, as the diff report states it (`multidim_core_sound`, `multidim_core_sound_basis`):

- **Defects 1 and 9** (`multidim_core_sound: true`): the extracted operations themselves behave soundly, by direct calls (Part D) and in the Eva-driven run of the reproducer.
- **Defects 3, 4 and 7** (`multidim_core_sound: null`): the theorems are about `guard_no_wrap` and `add_index_checked`, which exist in `NegativeWitnesses.v` only. The exported `api_ao_add_index` is the unchecked operation, the bounds of the model are mathematical, and `api_incr_bound` with `Some d` is specified for the mathematical `x + d` only. The hypotheses are established by the caller: in the probe, by the unverified glue of Part E, which applies the no-wrap guard, passes `None` to `api_incr_bound` when an assignment may wrap, and locates pointer accesses with `api_ao_of_ival` instead of `api_ao_add_index`.
- **Defects 2, 5, 6, 8 and 10** (`inside_modelled_core: false`): the `fixed_*` theorems are about the reduced models (`copy_fixed`, `scope_fixed`, `assign_refs`, `linearity_fixed`, `oracle_fixed`), which exist in `NegativeWitnesses.v` only and are not extracted; `Multidim_core` has no model of the glue. The Eva-driven run of each reproducer with the extracted code shows every point the compiled program reaches, but this is a property of the glue of the probe (it has no referer sets and visits every memory on an assignment, it gets no cached state from memexec, the upstream annotations have no effect on it), not a verified repair.

### Design-level finding on the model (1, not a live defect)

- **`design_weak_erase_array_bounds`** (`typed_memory.ml:252-253`): `weak_erase` of an array keeps the bounds of its segmentation, although the erased states do not have to order those bounds. Proved on the model only (`refute_weak_erase_array_bounds`, `fixed_weak_erase_array_bounds_satisfies_spec`) and not shown reachable from a C program. `Multidim_core` gives raw bits.

### Rejected candidates (7)

Recorded in `rejected_candidates` of the diff report: `cand_multidim_typ_compatible_reinterpretation`, `cand_multidim_narrow_unsigned_index_wrap`, `cand_multidim_bound_variable_written_indirectly`, `cand_multidim_disjunctive_invariants`, `cand_multidim_initialized_claims`, `cand_multidim_segment_limit_below_three`, `cand_multidim_degenerate_partition_hints`.

Every rejection rests on manual container runs of the hunt that `run_diff.sh` does not replay (the report says so in each `evidence` field). `cand_multidim_segment_limit_below_three` is rejected because the option parser refuses a segment limit below 3.

### Attribution of the failures on the oracle programs

On the `153` oracle programs, the upstream domain has `779` failures that the control runs do not show, all of the kind "a concrete value is recorded at a point that Eva never shows", in 3 programs:

| Program | Failures | Option sets | Attributed to |
| :--- | ---: | ---: | :--- |
| `seg_idx_unsigned_wrap` | `310` | 10 | `bug_multidim_unsigned_wrap_bound` |
| `seg_idx_unsigned_down_wrap` | `189` | 3 (those with `-eva-slevel`) | `bug_multidim_unsigned_wrap_incr` |
| `md_idx_unsigned` | `280` | 10 | `bug_multidim_unsigned_wrap_bound` |

The probe accepts an attribution only when the text of the program has the trigger of the defect and the same program has no failure with the extracted code. Beyond that, the attribution rests on manual counterfactual runs (the programs rewritten without the wrapping index or without the wrapping decrement show every point), dated in the report and not replayed by `run_diff.sh`.

---

## Differential Probe and Precision Comparison

`run_diff.sh` (seed `42`, `600` generated direct-call cases) runs inside the Frama-C image:

- **Part A**: four-way build of the oracle (`gcc` and `clang`, `-O2` and `-O0`, `-std=c99 -Wall -Wextra -Werror`), byte comparison, and one `clang -fsanitize=address,undefined` run that must be clean and print the same output.
- **Part B**: the oracle programs under live Eva with the multidim domain, in 10 option sets (with and without `-eva-multidim-disjunctive-invariants`, `-eva-multidim-segment-limit` 3, 4 and 16, `-eva-slevel` 20 and 100, `-eva-auto-loop-unroll 0`), each paired with one of 4 control runs without the domain. Every recorded concrete value must lie in what Eva shows at the same program point.
- **Part D**: direct calls of the extracted operations. Each of the `600` cases carries a concrete memory, a concrete environment and an oracle through a random sequence of operations; after every step an executable transcription of `gamma` (trees without union) checks that the concrete memory is in the abstract one. Part D also holds the 5 model checks of the defects that have a model.
- **Part E**: the extracted `Multidim_core` registered as the Eva domain `multidim-core`, run on the oracle programs in 10 configurations and on the 10 reproducers.
- **Catalogue**: the ten live defects replayed on the reproducers of [`./diff/live/`](./diff/live/).

There is no Part C (no generated C snippets) in this probe.

**The glue of Part E is trusted testing code.** The registration in [`./diff/diff_probe.ml`](./diff/diff_probe.ml) is hand-written and unverified. It plays the part of `cell_memory.ml`, `cell_location.ml` and `Bound.of_exp`, and it is where the hypotheses of the theorems are established: an index expression becomes the symbolic bound `x + c` only when the state proves that it does not wrap; `x = x + c` shifts the bounds under the same guard and any other assignment forgets them; there is no set of referers (every memory of the state is visited); an access through a pointer is located with `ao_of_ival`; an update is strong only for one base and an offset that `ao_is_singleton` accepts; a location the model cannot follow makes the base unknown or the answer top. The counters of each run are in the report (`glue_counters`).

Precision is compared on the values Eva prints at the show points of the default configuration (`648` program points):

| Comparison | Tighter | Equal | Other side tighter | Incomparable | Only in the first run |
| :--- | ---: | ---: | ---: | ---: | ---: |
| Upstream multidim vs no domain | `10` | `630` | `0` | `0` | `0` |
| `multidim-core` vs no domain | `6` | `642` | `0` | `0` | `0` |
| `multidim-core` vs upstream multidim | `0` | `636` | `4` | `0` | `8` |

The first row covers 640 of the 648 points. The third row counts `8` points that only the `multidim-core` run shows; the report does not list them, and their number is that of the points missing from the first row. The extracted domain is never less precise than the analysis without the domain, and is less precise than upstream's multidim domain on `4` points.

---

## Reproducible Commands (Windows PowerShell)

Run from the repository root. No `-v` bind mount is used ([`../AGENTS.md`](../AGENTS.md), Section 2).

```powershell
# 1. Build the proof image (one time)
docker build -f multidim-verified/docker/Dockerfile.rocq -t multidim-rocq:local multidim-verified

# 2. Replay the proofs offline: stage the domain next to its five sibling theories
$stage = Join-Path $env:TEMP "multidim-stage"
Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
New-Item -ItemType Directory -Force $stage | Out-Null
Copy-Item -Recurse multidim-verified (Join-Path $stage "multidim-verified")
foreach ($d in "ival-verified", "fval-verified", "offsetmap-verified", "cvalue-verified", "model-verified") {
  New-Item -ItemType Directory -Force (Join-Path $stage $d) | Out-Null
  Copy-Item -Recurse (Join-Path $d "rocq") (Join-Path $stage "$d/rocq")
}
$cid = docker create --network=none --entrypoint bash multidim-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/multidim-verified/rocq && bash verify.sh"
try {
  docker cp "$stage/." "${cid}:/tmp/src"
  docker start -a $cid
  docker cp "${cid}:/tmp/work/multidim-verified/rocq/rocq_report.json" multidim-verified/rocq/rocq_report.json
} finally {
  docker rm -f $cid | Out-Null
}

# 3. Host tests and linters
$env:PYTHONIOENCODING="utf-8"
python -m pytest multidim-verified/tests -n auto
python -m ruff check multidim-verified/tests
python -m ruff format --check multidim-verified/tests
python -m mypy multidim-verified/tests

# 4. Offline proof replay and live differential probe through the test suite
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest multidim-verified/tests -n 2
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

The live probe needs the external image `framac-analysis:latest` (or `$env:FRAMAC_IMAGE`). The staging in step 2 must not contain `_build` directories. `verify.sh` reads [`./diff/diff_report.json`](./diff/diff_report.json) in its sixth gate, so the staged copy must hold it.

---

## Limitations

- **The glue of the domain is not modelled.** `cell_memory.ml`, `cell_location.ml`, `cell_oracle.ml` and `multidim.ml` (the map from bases to memories, the referer sets, the translation of C expressions and lvalues, memexec, the annotations) are outside the model. Five of the ten live defects are there (or, for `bug_multidim_linearity_addrof`, in a bound expression that the model cannot hold). Their theorems are about reduced models written in `NegativeWitnesses.v` from the cited upstream lines; that these reduced models are faithful to `cell_memory.ml` and `cell_oracle.ml` is an assumption, their live evidence is the replay of the probe, and nothing is proved about the glue itself.
- **Bounds are a variable plus a constant in unbounded integers.** Upstream accepts any linear C expression. Wrapping arithmetic and bounds built from addresses are outside what a bound of the model can say; soundness of a bound made from a C expression is a hypothesis on the caller.
- **The guards are not exported.** The range-checked `add_index_checked` and the no-wrap guard `guard_no_wrap` are defined and proved in `NegativeWitnesses.v` only and are not part of the extracted API; the exported `api_ao_add_index` is the unchecked operation of upstream. For defects 3, 4 and 7 the extraction alone does not show a repair.
- **The glue of `diff_probe.ml` is unverified.** Part E is evidence about the extracted operations as driven by this glue on these programs, not a proof about an integration into Eva.
- **The fuel sufficiency is not proved.** The answers on exhausted fuel are sound, but may be imprecise. Fuel exhaustion was not measured: the diff report has no counter for it. It only costs precision, since the fallback is sound.
- **The bridge is a fragment.** It covers `Tint I32 Signed` scalars, arrays, structures and unions with the active member only. No bridge theorem is closed: `24` carry the four `Stdlib` axioms that CompCert pulls in, and `5` also carry CompCert's two `Events` parameters.
- **Attribution rests on manual runs.** The attribution of the `779` live failures on the oracle programs to two known bugs rests on manual counterfactual runs, as `diff_report.json` says, and so does the rejection of the 7 candidates. `run_diff.sh` replays neither.
- **Option name.** The specification of this work mentioned `-eva-multidim-slice-limit`; the option that exists in `34.0~beta` is `-eva-multidim-segment-limit`, which rejects values below 3. The probe uses 3, 4, 8 (the default) and 16.
- **Unions, floats and reinterpretation.** Reads of a non-active union member follow assumption U1; floats and the reinterpretation of a scalar at another type are not modelled. The executable checker of Part D covers trees without union.
- The model is standalone: it is not wired into Frama-C, and its link with the upstream OCaml code is a transcription checked by differential testing. The probe is seeded and finite.
- The verified domain is less precise than upstream on `4` show points of the oracle programs.

The trusted computing base is audited in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).
