# `MemExec_core`: Formally Verified Model of Frama-C Eva Interprocedural MemExec & Recursion

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A call cache as a list of entries (function identifier, argument list, input bases, filtered input state, output bases and output states) over an abstract domain given as a record of relate, filter, reuse and equality functions. It also has read and write footprints of a statement language over base identifiers, a call-target dispatch function, and a renaming of bases for recursive calls.
>
> **Central types:** `memexec_domain` (record, `6` fields, [`MemExecContract.v`](./rocq/MemExecContract.v)); `cache_entry` (record, `7` fields, [`MemExecCache.v`](./rocq/MemExecCache.v)); `prod_state` (definition, [`MemExecApi.v`](./rocq/MemExecApi.v)); `imp_stmt` (inductive type, `7` constructors, [`InoutRecursion.v`](./rocq/InoutRecursion.v)).
>
> **Limits of the model:**
>
> - A concrete store maps a base identifier to one value; offsets inside a base are not modelled in stores. (`store` in [`MemExecContract.v`](./rocq/MemExecContract.v))
> - Statements list the bases they read and write; expressions and values are not part of the statement syntax. (`imp_stmt` in [`InoutRecursion.v`](./rocq/InoutRecursion.v))
> - The exported cache operations are instantiated at one state type: a list from a base to an integer interval, paired with a relational state made of difference constraints between two bases and a list of modified bases. (`prod_state` in [`MemExecApi.v`](./rocq/MemExecApi.v))
> - Function identifiers and call arguments in the exported cache are integers and optional integers. (`api_cache_empty` in [`MemExecApi.v`](./rocq/MemExecApi.v))
>
> **Operations:** `32` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `3` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `2` class A1, `2` class B, `23` class C; `5` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `1` of the operations that analyses call received the same arguments in every counted call. Analyses also call `1` function of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-12` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

`MemExec_core` is a Rocq `9.2.0` formal model and verified implementation of Frama-C `34.0~beta`'s Eva interprocedural call-caching (`mem_exec.{ml,mli}`), input/output footprint restriction (`inout_access.{ml,mli}`), call dispatch (`function_calls.{ml,mli}`), and recursion-unrolling (`recursion.{ml,mli}`) engine, along with cross-domain `Domain_product` soundness contracts for `relate`, `filter`, `reuse`, and recursive scope lifecycle. The model is composed over five sibling verified theories (`IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`), proved sound with zero `Admitted` and zero custom axioms, bridged directly to upstream CompCert `3.18` `Clight` / `ClightBigstep`, extracted to OCaml `5.5.2`, and differentially tested against live Frama-C `34.0~beta` and a four-way `gcc` / `clang` C99 oracle. It follows the unified Track B stack of [`../AGENTS.md`](../AGENTS.md).

The proof and differential figures below come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (written by [`./rocq/verify.sh`](./rocq/verify.sh)) and [`./diff/diff_report.json`](./diff/diff_report.json) (written by [`./diff/run_diff.sh`](./diff/run_diff.sh)); [`./tests/test_memexec_verified.py`](./tests/test_memexec_verified.py) checks the headline figures against both reports.

---

## File Index

| File | Role |
| :--- | :--- |
| [`./rocq/MemExecContract.v`](./rocq/MemExecContract.v) | Abstract domain MemExec contract (`relate`/`filter`/`reuse`/`top`), frame separation, and `Domain_product` preservation proofs |
| [`./rocq/MemExecCache.v`](./rocq/MemExecCache.v) | Known-written base subtraction (`diff_base_full_zone`), bounded `expand_inputs` fixpoint, partition key preservation, `store_computed_call`, and cache replay soundness |
| [`./rocq/InoutRecursion.v`](./rocq/InoutRecursion.v) | `Inout_access` (`Access.{read,write}` over `ModelVerified.MemoryZone`), call dispatch, recursive variable substitution (`rec_make` / `rec_revert`), and pointer-aliased unrolling |
| [`./rocq/MemExecApi.v`](./rocq/MemExecApi.v) | Concrete `ValueMap` + `RelState` + `TaintState` instantiations, `34` exported `api_*` operations (+ `memexec_exported_ops`), and upstream bug-model comparators |
| [`./rocq/MemExecCompCertBridge.v`](./rocq/MemExecCompCertBridge.v) | Direct bridge to upstream CompCert `3.18` (`Values`, `Memory`, `Globalenvs`, `Events`, `Ctypes`, `Cop`, `Clight`, `ClightBigstep`) |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | `6` catalogued negative witnesses (`13` closed theorems: `3` confirmed live Frama-C defects `#32`/`#33`/`#34`, `3` formal contract design traps) |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for every theorem (`76`/`76`), OCaml extraction directives |
| [`./rocq/extracted/memexec_core_rocq.ml`](./rocq/extracted/memexec_core_rocq.ml), [`./rocq/extracted/memexec_core_rocq.mli`](./rocq/extracted/memexec_core_rocq.mli) | Committed extraction (`1,332` and `475` lines) |
| [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) | Zarith shim (`121` lines), byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) |
| [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json) | Six-gate offline verification and its report |
| [`./diff/c99_memexec_oracle.c`](./diff/c99_memexec_oracle.c) | C99 interprocedural & recursion oracle (`42` UB-free programs, `950` lines, `304` 4-way lines, `346` parsed records) |
| [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json) | Live differential probe (Parts A to E, `1,040` lines OCaml, `180` lines shell) and its report |
| [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) | Image `memexec-rocq:local` (layers before `LABEL` byte-identical to `Engine_core`) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base audit |
| [`../docs/PLAN_MEMEXEC_VERIFIED.md`](../docs/PLAN_MEMEXEC_VERIFIED.md) | Architecture and verification plan (completed) |

There are `7` `.v` files: `6` proof files and `Extract.v`.

---

## Scope: 34 Exported Operations

[`./rocq/MemExecApi.v`](./rocq/MemExecApi.v) exports `34` `api_*` operations (plus `memexec_exported_ops = 34`, making `35` values in `MEMEXEC_CORE`), all listed in [`./rocq/Extract.v`](./rocq/Extract.v) and present in [`./rocq/extracted/memexec_core_rocq.mli`](./rocq/extracted/memexec_core_rocq.mli):

| Group | Count | Content |
| :--- | ---: | :--- |
| Domain contract & `MemExecCache` | 10 | `api_val_validity_{empty,var,known}`, `api_diff_base_full_zone`, `api_expand_relations_{vm,rs,prod}`, `api_cache_empty`, `api_{store,reuse}_call_prod` |
| `Inout_access` & `Function_calls` | 12 | `api_acc_{bottom,is_bottom,is_included,join,make,add_read,add_write,keep_globals}`, `api_stmt_access`, `api_use_spec`, `api_analysis_target`, `api_merge_status` |
| Recursion lifecycle & verified fixes | 9 | `api_rec_{make,revert,start_mem,finalize_mem}`, `api_rec_finalize_oct_fixed`, `api_rec_{start,finalize}_taint_fixed`, `api_taint_memexec_{store_fixed,reuse}` |
| Upstream bug models (differential only) | 3 | `api_rec_finalize_oct_upstream`, `api_rec_finalize_taint_upstream`, `api_taint_memexec_store_upstream` |

The `3` `_upstream` values are faithful transcriptions of the three newly confirmed Frama-C `34.0~beta` bugs, exported so Part D of [`./diff/diff_probe.ml`](./diff/diff_probe.ml) and [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) can contrast them directly against the fixed verified operations.

---

## Semantics and Design Decisions

- **Transitive `relate` closure in products (`expand_inputs`).** Single-step componentwise `relate` across `Domain_product` misses multi-hop relational chains (`d1` relates `x ~ y` while `d2` relates `y ~ z`), proved unsound in `product_one_step_relate_insufficient`. `expand_inputs` iterates all domain components' `relate` maps up to fuel `k`, returning `BSLTop` (soundly disabling cache hit/lookup) if the closure does not stabilize within the bound.
- **Strict full-zone output subtraction (`diff_base_full_zone`).** Only bases covered in full (no weak bases, matching `var_validity` bounds) and strictly within `sure_outputs` are removed from `input_bases` by `Mem_exec.store_computed_call`; partial or weak-base writes remain in the cache lookup key.
- **ACSL-preserving `Taint` memexec filter (`api_taint_memexec_store_fixed`).** Restricting tainted outputs purely to C `all_output_bases` drops ACSL `/*@ taint g; */` annotations on globals not written by C assignments; the verified filter retains `ts_acsl_written` bases.
- **Recursive variable substitution and finalized relation cleanup.** `rec_make` maps formal/reused local bases to fresh `\copy<v>` bases and records `rec_subst` and `rec_withdrawal`. On exit, `api_rec_finalize_oct_fixed` maps post-call modified bases back through `rec_revert` (killing caller-side relations on `x` when the recursive callee wrote `\copy<x>` through a pointer), and `api_rec_finalize_taint_fixed` restores `rec_withdrawal` taint from caller `pre`.

---

## What the Theorems Claim (and Do Not Claim)

**Claimed.**

- Frame separation and `Domain_product` contract preservation (`product_memexec_contract_preserved`), bounded transitive `relate` soundness (`expand_inputs_sound_closed`, `expand_inputs_exceeded_returns_top`), cache key preservation (`reuse_preserves_partition_keys`), and full cache replay soundness (`memexec_cache_replay_sound`, `store_computed_call_preserves_cache_sound`).
- Well-formedness and lattice/over-approximation soundness for `Inout_access` (`acc_*`, `stmt_access_overapprox_sound`), specification fallback (`recursion_depth_forces_spec`), and recursive pointer-aliased frame push/pop (`recursion_frame_push_pop_pointer_alias_sound`, `bounded_rec_unroll_sound`, `recursion_modified_zone_revert_sound`).
- Direct CompCert `3.18` `ClightBigstep.eval_funcall` frame separation (`eval_funcall_sassign_frame_separated`), cached execution soundness (`clight_memexec_eval_funcall_sound`), and end-to-end terminating Clight program replay (`clight_worked_cached_call_sound`, `clight_worked_program_terminates_sound`).

**Not claimed.**

- Nothing is proved directly about Frama-C's OCaml implementation or CIL parser; agreement with live Frama-C `34.0~beta` is established by differential testing.
- The CompCert bridge covers terminating big-step `Clight` executions over modeled `Sassign` frames and scalar globals rather than unstructured control flow (`Sgoto`), variadic calls, or unmodeled inline assembly/external builtins.

---

## Summary of Verified Results

| Item | Value |
| :--- | :--- |
| `verify.sh` | 6/6 gates: `source_hygiene`, `clean_build`, `assumption_audit`, `extraction_hygiene`, `ocaml_compile_and_smoke`, `negative_witnesses_and_report` |
| Proved statements | `121`: `76` Theorems + `45` Lemmas, `0` `Admitted`, `0` custom axioms |
| `Print Assumptions` | `76` theorems audited: `62` closed under the global context, `10` with the 4 standard `Stdlib.Reals` axioms only, `4` with those and CompCert's `Events.external_functions_sem` / `Events.inline_assembly_sem`; `unexpected_axioms: []` |
| Rocq size | `3,875` lines in `7` `.v` files (`27.894s` clean offline build) |
| CompCert bridge | `14` theorems + `7` lemmas (`10` Reals-only, `4` with `Events` parameters) |
| Negative witnesses | `6` entries, `13` closed theorems: `3` `bug` (confirmed live, Issues `#32`, `#33`, `#34`), `3` `design` |
| Extraction | `34` `api_*` operations (+ `memexec_exported_ops`); `1,332`-line `.ml`, `475`-line `.mli`; no `Obj.magic`, `assert false`, `==`, mutable reference, or float primitive; byte-identical to committed files |
| C99 oracle (Part A) | `42` programs, `950` lines, `304` 4-way byte-identical output lines (`gcc`/`clang`, `-O2`/`-O0`, ASan/UBSan clean), `346` parsed records |
| Live Frama-C oracle (Part B) | `13` Eva configurations (`228` checks each across 12 runs, `192` checks on `oracle_equality` skipping recursive programs `19..27` due to tracked Issue `#22`): `0` misses |
| Seeded C99 snippets (Part C) | `100` snippets, `244` 4-way records, `0` dropped by ASan/UBSan, `0` misses across `{snip_memexec, snip_nomemexec, snip_oct}` (`229` checks each) and `snip_eq` (`184` checks, skipping recursive branch due to Issue `#22`) |
| Extracted `Memexec_core_rocq` (Part D) | `2,127` checks (`500` `inout_access`, `27` `function_calls`, `300` `diff_base_full_zone`, `300` `expand_relations`, `1,000` `cache_replay`), `0` failures; all `3` upstream bug models reproduced and fixed |

---

## Frama-C `34.0~beta` Findings

Per Section 1 of [`../AGENTS.md`](../AGENTS.md), no ad-hoc upstream bug report file is created in this repository; each confirmed live defect was immediately opened as a GitHub issue on `Harvester57/Frama-C-verification`.

### Confirmed live defects (3)

All three are reproduced deterministically by [`./diff/run_diff.sh`](./diff/run_diff.sh) on live Frama-C `34.0~beta`, formally refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v), fixed by the verified `MemExec_core` operations, and reproduced by the `_upstream` models in Part D:

1. **Issue `#32` -- `Octagons.Domain.finalize_call` ignores recursive variable renaming (`bug_octagons_recursive_finalize_modified`, `live_oct_rec_finalize`; `octagons.ml:1828-1830`).**
   - When a recursive call writes `*p = 10` through `&x` in the caller, `post.modified` carries the copy base `\copy<x>`. Because upstream `Octagons.Domain.finalize_call` ignores `recursion` (`Recursion.revert`), it fails to translate `\copy<x>` back to `x` and retains stale octagon difference bounds (`x - y`), producing unsound `NON TERMINATING FUNCTION` / wrong values while `-eva-no-memexec` / cvalue control stays sound.
   - Witnesses: `refute_octagons_recursive_finalize_modified`, `companion_octagons_recursive_finalize_bottom`, `fixed_octagons_recursive_finalize_modified_satisfies_spec`.
2. **Issue `#33` -- `Taint_domain` ignores recursive `unscope`, dropping caller local taint (`bug_taint_recursive_unscope_drops_caller_taint`, `live_taint_rec_unscope`; `taint_domain.ml:476-488,544-548,773-775`).**
   - `Taint_domain` handles neither `Enter_recursive_call` nor `Leave_recursive_call`; `leave_scope` on the callee's local copies strips caller local variable taint upon return.
   - Witnesses: `refute_taint_recursive_unscope_drops_caller_taint`, `fixed_taint_recursive_unscope_drops_caller_taint_satisfies_spec`.
3. **Issue `#34` -- `Mem_exec.store_computed_call` + `Taint_domain.filter` drops pure ACSL `/*@ taint g; */` writes (`bug_taint_memexec_acsl_taint_dropped`, `live_taint_memexec_acsl`; `mem_exec.ml:183,217-232;taint_domain.ml:787-805`).**
   - On memexec cache store, `Taint_domain.filter` intersects taint with C `all_output_bases`, discarding data/control taint attached via `/*@ taint g; */` to globals not written by C statements; subsequent cached replays miss tainted globals.
   - Witnesses: `refute_taint_memexec_acsl_taint_dropped`, `fixed_taint_memexec_acsl_taint_dropped_satisfies_spec`.

### Design witnesses (3)

1. **`design_omitting_relate_closure`** (`mem_exec.ml:166-175`): proves single-step `relate` misses cross-domain transitive dependencies while fixed-point `expand_inputs` discovers all coupled bases (`refute_omitting_relate_closure`, `fixed_omitting_relate_closure_satisfies_spec`).
2. **`design_omitting_output_invalidation_reuse`** (`octagons.ml:1892-1927`): proves `reuse` must invalidate existing relations over output bases rather than blindly merging post-call state (`refute_omitting_output_invalidation_reuse`, `fixed_omitting_output_invalidation_reuse_satisfies_spec`).
3. **`design_dropping_caller_frame_ptr_writes`** (`recursion.ml:91-130`): proves caller-local restoration on recursive return must preserve `&local` writes mapped via `\copy<x>` (`refute_dropping_caller_frame_ptr_writes`, `fixed_dropping_caller_frame_ptr_writes_satisfies_spec`).

---

## Reproducible Commands (Windows PowerShell)

Run from the repository root. No `-v` bind mount is used ([`../AGENTS.md`](../AGENTS.md), Section 2).

```powershell
# 1. Build the proof image (one time)
docker build -f memexec-verified/docker/Dockerfile.rocq -t memexec-rocq:local memexec-verified

# 2. Replay the proofs offline: stage the domain next to its five sibling theories
$stage = Join-Path $env:TEMP "memexec-stage"
Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
New-Item -ItemType Directory -Force $stage | Out-Null
Copy-Item -Recurse memexec-verified (Join-Path $stage "memexec-verified")
foreach ($d in "ival-verified", "fval-verified", "offsetmap-verified", "cvalue-verified", "model-verified") {
  New-Item -ItemType Directory -Force (Join-Path $stage $d) | Out-Null
  Copy-Item -Recurse (Join-Path $d "rocq") (Join-Path $stage "$d/rocq")
}
$cid = docker create --network=none --entrypoint bash memexec-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/memexec-verified/rocq && bash verify.sh"
try {
  docker cp "$stage/." "${cid}:/tmp/src"
  docker start -a $cid
  docker cp "${cid}:/tmp/work/memexec-verified/rocq/rocq_report.json" memexec-verified/rocq/rocq_report.json
} finally {
  docker rm -f $cid | Out-Null
}

# 3. Host tests and linters
$env:PYTHONIOENCODING="utf-8"
python -m pytest memexec-verified/tests
python -m ruff check memexec-verified/tests
python -m ruff format --check memexec-verified/tests
python -m mypy memexec-verified/tests

# 4. Offline proof replay and live differential probe through the test suite
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest memexec-verified/tests
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

---

## Limitations

- The model is standalone: it is not linked directly into Frama-C's Eva plugin, and fidelity to upstream OCaml is checked by differential testing rather than verified compilation of Frama-C itself.
- The CompCert bridge covers terminating big-step `Clight` executions over modeled `Sassign` frames and scalar globals.
- The trusted computing base is audited in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).
