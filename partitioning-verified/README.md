# Formally Verified `Partitioning_core` Prototype (Rocq 9.2 + Upstream CompCert 3.18 `Clight` / `ClightBigstep` + C99 Oracle)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** Partition keys made of a rationing stamp, a branch history, a stack of loop-unrolling markers, a list of splits and an optional return split; partitioned stores and flows are lists of key and abstract-state buckets of the sibling engine stage plus an alarm set. Transfers apply slevel, split, merge and unroll directives over a directive-annotated mini statement language, and an iterator walks a weak topological ordering of integer nodes.
>
> **Central types:** `part_key` (record, `5` fields, [`PartitionTypes.v`](./rocq/PartitionTypes.v)); `pflow` (record, `2` fields, [`PartitionTypes.v`](./rocq/PartitionTypes.v)); `pstore` (record, `2` fields, [`PartitionTypes.v`](./rocq/PartitionTypes.v)); `part_stmt` (inductive type, `9` constructors, [`PartitionApi.v`](./rocq/PartitionApi.v)).
>
> **Limits of the model:**
>
> - The statement syntax is the mini statement type of the sibling engine stage wrapped with directive constructors; neither type has a constructor for function calls, goto or switch. (`part_stmt` in [`PartitionApi.v`](./rocq/PartitionApi.v))
> - A split in a key is a pair of integers (split identifier and value); the split expression is not stored in the key. (`part_key` in [`PartitionTypes.v`](./rocq/PartitionTypes.v))
> - Ascending and descending iteration are bounded by fuel counters in the widening configuration. (`widen_config` in [`PartitionTypes.v`](./rocq/PartitionTypes.v))
> - The iterator works on an association list from integer node identifiers to partitioned stores; the transfer function of each node is an argument. (`api_p_wto_eval` in [`PartitionApi.v`](./rocq/PartitionApi.v))
>
> **Operations:** `64` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `1` class A1, `57` class C; `6` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*).
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-12` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Isolated formal verification prototype of Frama-C `34.0~beta`'s Eva state partitioning, automatic loop unrolling, return-value splitting, and Bourdoncle WTO fixpoint iteration subsystem (`partitioning/partition.ml`, `trace_partitioning.ml`, `auto_loop_unroll.ml`, `split_return.ml`, `per_stmt_slevel.ml`, `engine/iterator.ml`, `utils/widen.ml`) (**60 exported operations**).

The theory `PartitioningVerified` is proved in **Rocq 9.2.0** with **zero `Admitted`** and **zero custom axioms**, composed directly and read-only on the six sibling theories [`Ival_core`](../ival-verified/README.md), [`Fval_core`](../fval-verified/README.md), [`Offsetmap_core`](../offsetmap-verified/README.md), [`Cvalue_core`](../cvalue-verified/README.md), [`Model_core`](../model-verified/README.md), and [`Engine_core`](../engine-verified/README.md) (no proof duplication, no edits to sibling `.v` files), and proved sound against upstream **CompCert `3.18`** `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` with zero manual CompCert mirrors. It is extracted to native **OCaml 5.5.2** with the three audited shims of [`../fval-verified/rocq/`](../fval-verified/README.md) (byte-identical copies), and validated offline against live **Frama-C 34.0~beta** Eva and a 4-way C99 `gcc`/`clang` ground-truth oracle, with zero modifications to Frama-C itself.

---

## File Index

- **Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 Verification Image:** [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) (`partitioning-rocq:local`; byte-identical `ARG`/`FROM`/`RUN`/`ENV` layers before `LABEL` to [`../engine-verified/docker/Dockerfile.rocq`](../engine-verified/docker/Dockerfile.rocq) for Docker layer-cache sharing)
- **Rocq Formalization & Proofs (`6,980` LoC across `8` `.v` files, `273` proved statements = `162` Theorems + `111` Lemmas, recorded in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) by [`./rocq/verify.sh`](./rocq/verify.sh)):**
  - [`./rocq/dune`](./rocq/dune), [`./rocq/dune-project`](./rocq/dune-project): theory `PartitioningVerified` depending on `Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified EngineVerified`
  - [`./rocq/PartitionTypes.v`](./rocq/PartitionTypes.v): partition keys (`part_key`, `loop_marker`, total lexicographic order), directives (`PDSlevel`, `PDMergeAll`, `PDSplit`, `PDMerge`, `PDUnroll`, `PDMergeAfterLoop`, `PDSplitReturn`), partitioned `pstore`/`pflow`/`pout`, loop-unroll bound AST, Bourdoncle WTO component tree (`wto_elem`), widening config, well-formedness, and bucket-union concretizations (`744` LoC, `10` Theorems, `18` Lemmas)
  - [`./rocq/PartitionStore.v`](./rocq/PartitionStore.v): partitioned `Store` and `Flow` operations (`empty`, `singleton`, `top`, `add`, `join`/`union`, `widen`, `narrow`, `is_included`, `collapse`, `enforce_slevel`, `ration`, `split_branch`, `split_values`, `merge_split`, `merge_all`, `merge_after_loop`, `tag_return`, `flow_to_store`, `store_to_flow`, `pflow_transfer`, `sanitize`) with well-formedness and bucket-union soundness (`1,629` LoC, `62` Theorems, `50` Lemmas)
  - [`./rocq/WtoIterator.v`](./rocq/WtoIterator.v): Bourdoncle WTO widening schedule (`should_widen`, `effective_period`, `merge_hints`), partitioned flow/store fixpoint solver with widening delay/period, dynamic hints, descending narrowing, and sound `pflow_top` fallback, plus recursive WTO component iteration (`wto_eval_elem`, `wto_eval_list`, `wto_nested_component_sound`) (`695` LoC, `15` Theorems, `15` Lemmas)
  - [`./rocq/LoopUnroll.v`](./rocq/LoopUnroll.v): integer range / wraparound guards (`no_wraparound_b`), exact closed-form trip-count inference (`compute_trip_count`, `auto_loop_unroll`) rejecting volatile, aliased, inner-modified, and wrapping counters, and generic `k`-iteration unrolling composed with `WtoIterator.wto_fixpoint_flow` (`691` LoC, `13` Theorems, `5` Lemmas)
  - [`./rocq/PartitionApi.v`](./rocq/PartitionApi.v): partitioned branch splitting, dynamic hint extraction, return-key extraction, partitioned Clight statement transfer (`ptransfer_stmt`, `panalyze_stmt`), directive-annotated `part_stmt` analyzer, and 60-operation non-dependent `PARTITIONING_CORE` extraction API (`api_p_exported_ops := 60`) (`881` LoC, `15` Theorems, `1` Lemma)
  - [`./rocq/PartitionCompCertBridge.v`](./rocq/PartitionCompCertBridge.v): end-to-end soundness against upstream CompCert `3.18` `Clight` and `ClightBigstep.exec_stmt` (`exec_stmt_partitioned_sound`, `exec_loop_unroll_clight_sound`, `exec_loop_auto_unroll_clight_sound`, `wto_loop_head_clight_sound`, `partitioned_zero_alarm_safety`, `partitioned_Sset_no_alarm_defined`, `partitioned_Sassign_no_alarm_progress`, and concrete `Mem.alloc` non-vacuity witness `partitioned_clight_loop_nonvacuity_witness`) (`1,556` LoC, `35` Theorems, `22` Lemmas)
  - [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v): `12` closed negative-witness theorems (`Closed under the global context`, `315` LoC) refuting all `4` live Frama-C `34.0~beta` defects (`PART-01`..`PART-04`, GitHub Issues `#68`..`#71`) and proving the corrected specifications
  - [`./rocq/Extract.v`](./rocq/Extract.v): `Print Assumptions` on every top-level `Theorem` (`162`/`162`) and OCaml extraction directives (`469` LoC)
- **Audited Shims, Extracted OCaml & Verification Driver:**
  - [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC), [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (`361` LoC), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`125` LoC): byte-identical to [`../fval-verified/rocq/`](../fval-verified/README.md)
  - [`./rocq/extracted/partitioning_core_rocq.ml`](./rocq/extracted/partitioning_core_rocq.ml) (`14,592` LoC), [`./rocq/extracted/partitioning_core_rocq.mli`](./rocq/extracted/partitioning_core_rocq.mli) (`3,393` LoC)
  - [`./rocq/verify.sh`](./rocq/verify.sh) (`6` gates), [`./rocq/rocq_report.json`](./rocq/rocq_report.json)
- **Differential Harness & C99 Oracle:**
  - [`./diff/c99_partitioning_oracle.c`](./diff/c99_partitioning_oracle.c) (`1,408` LoC, `40` programs), [`./diff/diff_probe.ml`](./diff/diff_probe.ml) (`1,616` LoC), [`./diff/run_diff.sh`](./diff/run_diff.sh) (`159` LoC), [`./diff/diff_report.json`](./diff/diff_report.json)
- **Trusted Computing Base Audit:** [`./TCB_AUDIT.md`](./TCB_AUDIT.md)
- **Host & Docker Test Suite:** [`./tests/test_partitioning_verified.py`](./tests/test_partitioning_verified.py)
- **Architecture & Verification Plan:** [`../docs/PLAN_PARTITIONING_VERIFIED.md`](../docs/PLAN_PARTITIONING_VERIFIED.md)
- **Reference Frama-C Container:** `framac-analysis:latest` (override via `FRAMAC_IMAGE`; Frama-C `34.0~beta`, OCaml `5.5.2`)

---

## Scope (60 Exported `PARTITIONING_CORE` Operations)

The extracted [`./rocq/extracted/partitioning_core_rocq.ml`](./rocq/extracted/partitioning_core_rocq.ml) exposes `60` `api_p_*` operations (counted by `api_p_exported_ops := 60` in [`./rocq/PartitionApi.v`](./rocq/PartitionApi.v); zero `Obj.magic`, zero `assert false`, zero physical equality `==`, zero mutable references), plus the `EngineApi` mini-AST translators:

- **Configuration, context, sanitization, and constants (10):** `api_p_policy`, `api_p_actx`, `api_p_sanitize_flow`, `api_p_sanitize_store`, `api_p_init_flow`, `api_p_init_store`, `api_p_flow_empty`, `api_p_flow_top`, `api_p_store_empty`, `api_p_store_top`
- **Partitioned store operations (9):** `api_p_store_add`, `api_p_store_join`, `api_p_store_widen`, `api_p_store_narrow`, `api_p_store_is_included`, `api_p_store_collapse`, `api_p_store_enforce_slevel`, `api_p_store_card`, `api_p_store_is_empty`
- **Partitioned flow operations & conversions (18):** `api_p_flow_add`, `api_p_flow_union`, `api_p_flow_widen`, `api_p_flow_narrow`, `api_p_flow_is_included`, `api_p_flow_collapse`, `api_p_flow_enforce_slevel`, `api_p_flow_ration`, `api_p_flow_split_branch`, `api_p_flow_split_on_expr`, `api_p_flow_merge_split`, `api_p_flow_merge_all`, `api_p_flow_merge_after_loop`, `api_p_flow_tag_return`, `api_p_flow_card`, `api_p_flow_is_empty`, `api_p_flow_to_store`, `api_p_store_to_flow`
- **Loop unrolling & Bourdoncle WTO iterator (6):** `api_p_auto_loop_unroll`, `api_p_compute_trip_count`, `api_p_no_wraparound`, `api_p_should_widen`, `api_p_wto_fixpoint_flow`, `api_p_wto_eval`
- **End-to-end partitioned statement analysis (3):** `api_p_transfer_stmt`, `api_p_analyze`, `api_p_analyze_part`
- **Outcome, observation, and alarm queries (14):** `api_p_out_normal`, `api_p_out_break`, `api_p_out_continue`, `api_p_out_return`, `api_p_out_alarms`, `api_p_obs_flow_temp`, `api_p_obs_flow_buckets_temp`, `api_p_obs_flow_cell`, `api_p_key_empty`, `api_p_as_is_empty`, `api_p_as_only_true`, `api_p_as_find`, `api_p_alarm_key`, `api_p_alarm_list`

---

## Summary of Verified Results

Proof metrics come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (written by [`./rocq/verify.sh`](./rocq/verify.sh) inside `partitioning-rocq:local`) and differential metrics come from [`./diff/diff_report.json`](./diff/diff_report.json) (produced offline with `--network=none` inside `framac-analysis:latest`, `seed=42`, `elapsed_seconds=3.242`):

| Verification Layer | Result | Key Metric |
| :--- | :--- | :--- |
| **Rocq 9.2.0 Proof Suite** | PASS | `273` proved statements (`162` Theorems + `111` Lemmas) across `6,980` LoC in `8` `.v` files; isolated 7-theory offline dune build (`72.037s`); **`0` `Admitted`**, **`0` custom axioms** |
| **`Print Assumptions` Audit** | PASS | `162`/`162` theorems audited: `137` `Closed under the global context` (100% of `PartitionTypes`, `PartitionStore`, `WtoIterator`, `LoopUnroll`, `NegativeWitnesses`), `11` `Stdlib.Reals`-only, `14` `Stdlib.Reals` + CompCert `Events` parameters (`exec_stmt`), `0` unexpected axioms |
| **Upstream CompCert `3.18` Clight Bridge** | PASS | `35` Theorems + `22` Lemmas in [`./rocq/PartitionCompCertBridge.v`](./rocq/PartitionCompCertBridge.v) directly importing `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`; concrete `Mem.alloc` non-vacuity witness; `0` manual mirrors |
| **Extraction & Native OCaml 5.5.2 Build** | PASS | `extracted/partitioning_core_rocq.ml` (`14,592` LoC) + `.mli` (`3,393` LoC); `60` exported ops; **`0` `Obj.magic`**, **`0` `assert false`**, **`0` `==`**, **`0` mutable refs**; byte-identical to fresh extraction |
| **Part A: Extracted `Partitioning_core` API** | PASS | `16,404` API cases (store/flow slevel collapse, rationing, splitting, merging, auto-loop-unroll exactness and hazard rejection, WTO delay/period schedule, end-to-end `api_p_analyze`/`api_p_analyze_part`): **`0` soundness failures**, `0` crashes |
| **Part B: C99 `gcc`/`clang` Oracle Programs** | PASS | `40` programs across `6` groups, `680` concrete records bit-for-bit identical across `gcc`/`clang` (`-O2`/`-O0`) + ASan/UBSan; `7,077` Frama-C checks across `7` monotonic partitioning configs: **`0` soundness failures**, `0` crashes; alarms drop `34 -> 1`, tighter variables rise `0 -> 40` (`0` wider) |
| **Part C: Seeded Generated Snippets** | PASS | `120` snippets, `1,188` concrete runs (`ubsan+asan+msan` clean); `8,316` Frama-C checks across `7` configs: **`0` soundness failures**, `0` crashes |
| **Part D: Live Defect Reproducers (`PART-01`..`04`)** | PASS | All `4` confirmed Frama-C `34.0~beta` defects (`#68`, `#69`, `#70`, `#71`) reproduced live offline against sound controls |

### Precision Progression Across Monotonic Eva Configurations (Part B)

| Configuration | Alarms | Equal to Baseline | Tighter than Baseline | Wider than Baseline |
| :--- | ---: | ---: | ---: | ---: |
| `baseline` (`slevel=0`, `unroll=0`, `split-return=none`, `delay=3`, `period=2`) | 34 | 0 | 0 | 0 |
| `widen_tuned` (`delay=6`, `period=1`) | 35 | 70 | 0 | 0 |
| `slevel_8` (`slevel=8`) | 23 | 42 | 28 | 0 |
| `unroll_32` (`slevel=8`, `auto-loop-unroll=32`) | 3 | 34 | 36 | 0 |
| `split_return_auto` (`+ split-return=auto`) | 3 | 32 | 38 | 0 |
| `full_partition_32` (`slevel=32`, `auto-loop-unroll=64`, `split-return=auto`) | 1 | 32 | 38 | 0 |
| `multidomain_partition` (`+ octagon, gauges, equality, symbolic-locations`) | 1 | 30 | 40 | 0 |

---

## Frama-C 34.0~beta Findings

[`./diff/diff_report.json`](./diff/diff_report.json) catalogs `4` confirmed `known_bugs` (all tracked as GitHub issues on `Harvester57/Frama-C-verification` per Section 1 of [`../AGENTS.md`](../AGENTS.md), with zero ad-hoc upstream reports created in this repository), `1` `design_assumption`, `1` `documented_precondition`, and `2` `rejected_candidates`.

### Confirmed Defects (4)

1. **`bug_hierarchical_convergence_stale_index` (`PART-01`, GitHub Issue `#68`, category `soundness`, Part D):**
   - **Upstream location:** `plugins/eva/src/partitioning/trace_partitioning.ml:168-171,247-273` (`reset_store`, `join`/`Index.add`) and `plugins/eva/src/engine/iterator.ml:466-491,573-604` (`reset_component`, `merge_results`).
   - **Root cause:** Under `-eva-hierarchical-convergence`, `reset_store` deletes `Key.exceed_rationing` entries from `store_partition` without clearing `store_index`. On outer iteration 2, when `if (i == 0)` narrows back to an inner state already in `store_index`, `Index.add` suppresses propagation to successor statements, leaving their `store_partition` empty (`Bottom`). Live statements are marked dead, `Inout` omits `g = 42`, `Mem_exec` replays the corrupted summary, and `/*@ assert g == 99; */` is unsoundly proved **Valid**.
   - **Live witness on Frama-C `34.0~beta`:** concrete `gcc -O0` prints `CONCRETE g=42`; `frama-c -no-unicode -eva -eva-hierarchical-convergence -main main repro_part01.c -then -report` reports `1 valid, 0 unknown`, `17 statements reached (out of 21)`, `g IN {99}`. Control (`-eva` without `-eva-hierarchical-convergence`) reports `assertion got status unknown`, `21 statements reached (out of 21)`, `g IN {0; 42; 99}`.
   - **Rocq refutation:** [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (`refute_buggy_hierarchical_convergence_stale_index`, `fixed_hierarchical_convergence_stale_index_satisfies_spec`).

2. **`bug_skip_annot_loop_head_never_widens` (`PART-02`, GitHub Issue `#69`, category `non_termination`, Part D):**
   - **Upstream location:** `plugins/eva/src/partitioning/partitioning_parameters.ml:243-255` (`flow_actions_v`) and `trace_partitioning.ml:240-242,315`.
   - **Root cause:** On a `Skip` statement with a partitioning annotation (`//@ merge x;`, `//@ split x;`), `flow_actions_v` sets `store_results = false` (`dest.rationing = false`) and `Ration (limit = max_int, merge = false)`. When a `goto` loop's WTO head is that `Skip`, `join` skips inclusion checks, every iteration receives a fresh `Some (k, 0)` stamp so `Key.exceed_rationing` stays `false`, and widening never triggers even at default `-eva-slevel 0`.
   - **Live witness on Frama-C `34.0~beta`:** `timeout 3 frama-c -no-unicode -eva -main main repro_part02.c` diverges (`EXIT=124`, `Trace partitioning superposing up to` thousands of states); control without `//@ merge x;` terminates immediately (`EXIT=0`).
   - **Rocq refutation:** [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (`refute_buggy_skip_annot_loop_head_never_widens`, `fixed_skip_annot_loop_head_never_widens_satisfies_spec`).

3. **`bug_find_next_branches_cycle_diverge` (`PART-03`, GitHub Issue `#70`, category `non_termination`, Part D):**
   - **Upstream location:** `plugins/eva/src/partitioning/partitioning_parameters.ml:146-159` (`find_next_branches`).
   - **Root cause:** `find_next_branches` for `//@ split \cases;` follows single-successor edges (`[_, _, v] -> find_next_branches v`) without a visited set, looping forever at 100% CPU during automaton annotation setup on any 1-successor cycle (`while (1);`).
   - **Live witness on Frama-C `34.0~beta`:** `timeout 3 frama-c -no-unicode -eva -main main repro_part03.c` hangs (`EXIT=124`); control without `//@ split \cases;` terminates immediately (`EXIT=0`).
   - **Rocq refutation:** [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (`refute_buggy_find_next_branches_cycle_diverge`, `fixed_find_next_branches_cycle_diverge_satisfies_spec`).

4. **`bug_widen_hint_non_c_lval_crash` (`PART-04`, GitHub Issue `#71`, category `crash`, Part D):**
   - **Upstream location:** `plugins/eva/src/utils/widen_hints_ext.ml:88-123` (line 101 `Logic_to_c.term_lval_to_lval`).
   - **Root cause:** `widen_hint_terms_of_terms` catches `Invalid_hint` but leaves `Frama_c_kernel_base.Logic_to_c.No_conversion` uncaught when a `//@ widen_hints` lvalue mentions a logic constant or logic function, crashing `Widen.precompute_widen_hints`.
   - **Live witness on Frama-C `34.0~beta`:** `frama-c -no-unicode -eva -main main repro_part04.c` crashes (`Unexpected error (Frama_c_kernel_base.Logic_to_c.No_conversion)`, `EXIT=125`); control with C integer constant `5` terminates cleanly (`EXIT=0`).
   - **Rocq refutation:** [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (`refute_buggy_widen_hint_non_c_lval_crash`, `fixed_widen_hint_non_c_lval_crash_satisfies_spec`).

---

## Reproducible Commands (Windows PowerShell)

All offline Docker runs use `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (never `-v` bind mounts under Docker VMM on OneDrive).

### 1. Build the Verification Image (One-Time)

```powershell
docker build -f partitioning-verified/docker/Dockerfile.rocq -t partitioning-rocq:local partitioning-verified/docker
```

### 2. Replay the Proofs Offline (Multi-Theory Staging)

```powershell
$stage = Join-Path $env:TEMP "partitioning-stage-replay"
Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
New-Item -ItemType Directory $stage | Out-Null
Copy-Item -Recurse partitioning-verified "$stage/partitioning-verified"
foreach ($d in "ival", "fval", "offsetmap", "cvalue", "model", "engine") {
  New-Item -ItemType Directory -Force "$stage/$d-verified" | Out-Null
  Copy-Item -Recurse "$d-verified/rocq" "$stage/$d-verified/rocq"
}
$cid = docker create --network=none --entrypoint bash partitioning-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/partitioning-verified/rocq && bash verify.sh"
try {
  docker cp "$stage/." "${cid}:/tmp/src"
  docker start -a $cid
} finally {
  docker rm -f $cid | Out-Null
}
```

### 3. Host Unit Tests, Linters & Offline Docker Integration Tests

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest partitioning-verified/tests
python -m ruff check partitioning-verified/tests
python -m ruff format --check partitioning-verified/tests
python -m mypy partitioning-verified/tests

# Replays rocq/verify.sh in partitioning-rocq:local and diff/run_diff.sh in framac-analysis:latest:
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest partitioning-verified/tests
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the full axiom audit, shim and extraction review, and C99 oracle audit.
