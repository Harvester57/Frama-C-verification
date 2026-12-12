# Architecture & Verification Plan: Formally Verified `Partitioning_core` (`partitioning-verified/`)

> **Status: COMPLETED (Shipped in [`../partitioning-verified/`](../partitioning-verified/README.md))**
>
> Every phase below has been implemented, formally proved, audited, and validated offline against live Frama-C `34.0~beta` Eva across `7` monotonic partitioning configurations and a four-way `gcc`/`clang` + sanitizer C99 oracle. See [`../partitioning-verified/README.md`](../partitioning-verified/README.md) and [`../partitioning-verified/TCB_AUDIT.md`](../partitioning-verified/TCB_AUDIT.md) for the authoritative shipped report, and Section 3 below for the final verified totals and confirmed upstream defects (`#68`..`#71`).

---

## 0. Goal

`Partitioning_core` formally verifies Frama-C `34.0~beta`'s Eva state partitioning, automatic loop unrolling, return-value splitting, and Bourdoncle WTO fixpoint iteration subsystem (`partitioning/partition.ml`, `partitioning/auto_loop_unroll.ml`, `partitioning/trace_partitioning.ml`, `partitioning/split_return.ml`, `partitioning/per_stmt_slevel.ml`, `engine/iterator.ml`, and `utils/widen.ml`). It is built on the unified Track B stack of [`../AGENTS.md`](../AGENTS.md) (`rocq-core.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, OCaml `5.5.2`, `zarith.1.14`), composed read-only over the six sibling verified theories (`IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`, `EngineVerified`), bridged directly to upstream CompCert `3.18` `Clight` and `ClightBigstep` with zero manual CompCert mirrors, extracted to pure OCaml `5.5.2`, and differentially tested offline against live Frama-C `34.0~beta` and a four-way `gcc`/`clang` C99 oracle.

---

## 1. Architecture (`partitioning-verified/`)

### 1.1 Design Decisions

1. **Stack and staging.** [`../partitioning-verified/docker/Dockerfile.rocq`](../partitioning-verified/docker/Dockerfile.rocq) has byte-identical `RUN` layers before `LABEL` to [`../engine-verified/docker/Dockerfile.rocq`](../engine-verified/docker/Dockerfile.rocq) for Docker layer-cache sharing. The theory `PartitioningVerified` declares `(theories Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified EngineVerified)` and builds in an isolated temporary workspace with unmodified copies of the six sibling theories. The three shims (`zarith_shim.ml`, `float_shim.ml`, `float_shim_stubs.c`) are byte-identical copies of [`../fval-verified/rocq/`](../fval-verified/README.md).
2. **Partitioned `Store` and `Flow` (`PartitionTypes.v`, `PartitionStore.v`).** Formalizes partition keys (rationing stamp, bounded FIFO branch history, loop-unroll markers, split map, return-split key), per-statement `slevel`/`merge`/`split`/`unroll`/`split-return` directives, partitioned `pstore` and `pflow` buckets with bucket-union concretization (`gamma_pstore`, `gamma_pflow`), `slevel` budget enforcement, rationing, `split`, `merge`, `merge_after_loop`, `join`/`union`, `widen`, and `narrow`.
3. **Bourdoncle WTO fixpoint iterator (`WtoIterator.v`).** Formalizes Bourdoncle WTO component trees (`wto_elem`), `widening_delay`, `widening_period` (clamped via `effective_period`), dynamic widening hints, partitioned loop-head stabilization, descending narrowing guarded by post-fixpoint inclusion, and nested component soundness.
4. **Automatic loop unrolling (`LoopUnroll.v`).** Formalizes exact closed-form trip-count inference (`compute_trip_count`, `auto_loop_unroll`), safe unroll preconditions (rejecting volatile, aliased, inner-modified, and wrapping counters), and soundness of `k`-iteration unrolling composed with `WtoIterator.wto_fixpoint_flow`.
5. **Extraction API (`PartitionApi.v`).** Exposes a `60`-operation non-dependent `PARTITIONING_CORE` API (`api_p_exported_ops := 60`) over `EngineVerified`, including partitioned Clight statement transfer (`ptransfer_stmt`, `panalyze_stmt`) and directive-annotated `part_stmt` analysis (`api_p_analyze_part`).
6. **Direct upstream CompCert `3.18` bridge (`PartitionCompCertBridge.v`).** Imports upstream `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` and `compcert.common.{AST,Values,Memory,Globalenvs}` directly with zero manual CompCert mirrors, proving partitioned statement execution soundness (`exec_stmt_partitioned_sound`), bounded loop unrolling soundness (`exec_loop_unroll_clight_sound`, `exec_loop_auto_unroll_clight_sound`), WTO head soundness (`wto_loop_head_clight_sound`), zero-alarm safety corollaries, and a concrete non-vacuity witness over `Mem.alloc Mem.empty`.
7. **Negative witnesses (`NegativeWitnesses.v`).** Proves `12` closed Rocq theorems (`Closed under the global context`) refuting all `4` confirmed live upstream Frama-C `34.0~beta` defects (`#68`..`#71`) and verifying the corrected specifications.

### 1.2 Proof Stack

1. [`../partitioning-verified/rocq/PartitionTypes.v`](../partitioning-verified/rocq/PartitionTypes.v) (`744` LoC, `10` Theorems, `18` Lemmas): Keys, directives, `pstore`/`pflow`/`pout`, loop-bound AST, WTO trees.
2. [`../partitioning-verified/rocq/PartitionStore.v`](../partitioning-verified/rocq/PartitionStore.v) (`1,629` LoC, `62` Theorems, `50` Lemmas): Partitioned `Store`/`Flow` operations, `slevel` enforcement, rationing, `split`/`merge`/`merge_after_loop`, soundness.
3. [`../partitioning-verified/rocq/WtoIterator.v`](../partitioning-verified/rocq/WtoIterator.v) (`695` LoC, `15` Theorems, `15` Lemmas): Bourdoncle WTO recursive fixpoint iteration with widening delay, period, and dynamic hints.
4. [`../partitioning-verified/rocq/LoopUnroll.v`](../partitioning-verified/rocq/LoopUnroll.v) (`691` LoC, `13` Theorems, `5` Lemmas): Loop-bound inference, safety preconditions, bounded unrolling + residual WTO loop soundness.
5. [`../partitioning-verified/rocq/PartitionApi.v`](../partitioning-verified/rocq/PartitionApi.v) (`881` LoC, `15` Theorems, `1` Lemma): Non-dependent `60`-op `PARTITIONING_CORE` extraction API over `EngineVerified`.
6. [`../partitioning-verified/rocq/PartitionCompCertBridge.v`](../partitioning-verified/rocq/PartitionCompCertBridge.v) (`1,556` LoC, `35` Theorems, `22` Lemmas): End-to-end soundness against upstream CompCert `3.18` `Clight` / `ClightBigstep`.
7. [`../partitioning-verified/rocq/NegativeWitnesses.v`](../partitioning-verified/rocq/NegativeWitnesses.v) (`315` LoC, `12` Theorems, `0` Lemmas): Closed negative witnesses for live upstream defects `#68`..`#71`.
8. [`../partitioning-verified/rocq/Extract.v`](../partitioning-verified/rocq/Extract.v) (`469` LoC): `Print Assumptions` audit on all `162` top-level `Theorem`s and OCaml extraction directives.

---

## 2. Differential Validation

- **Part A (Extracted `Partitioning_core` API):** `16,404` checks directly on extracted `Partitioning_core_rocq` (`60` ops): `0` failures, `0` crashes.
- **Part B (C99 `gcc`/`clang` Oracle, [`../partitioning-verified/diff/c99_partitioning_oracle.c`](../partitioning-verified/diff/c99_partitioning_oracle.c)):** `40` strictly UB-free C99 programs across `6` groups (`680` concrete runs, 4-way `gcc`/`clang` `-O2`/`-O0` + ASan/UBSan bit-for-bit equal), `7,077` Frama-C `34.0~beta` checks across `7` monotonic partitioning configurations (`0` soundness failures, `0` crashes; alarms drop `34 -> 1`, tighter variables rise `0 -> 40`).
- **Part C (Seeded Generated Snippets):** `120` seeded snippets (`DIFF_SEED=42`, `1,188` concrete runs, `ubsan+asan+msan` clean), `8,316` Frama-C checks across `7` configurations (`0` soundness failures, `0` crashes).
- **Part D (Live Upstream Defect Reproducers):** All `4` confirmed Frama-C `34.0~beta` defects reproduced live offline against sound controls (tracked on GitHub per [`../AGENTS.md`](../AGENTS.md) Section 1):
  1. `bug_hierarchical_convergence_stale_index` (`PART-01`, GitHub `#68`, soundness): `-eva-hierarchical-convergence` `reset_store` deletes `Key.exceed_rationing` entries from `store_partition` without clearing `store_index` (`trace_partitioning.ml:168-171,247-273`; `iterator.ml:466-491,573-604`), causing false `Valid` assertions (`1 valid` on `g == 99` when concrete `g == 42`), dead nested-loop statements (`17/21`), and corrupted `Inout`/`Mem_exec` summaries.
  2. `bug_skip_annot_loop_head_never_widens` (`PART-02`, GitHub `#69`, non-termination): `Skip` statement with `//@ merge x;` at a `goto` loop WTO head (`partitioning_parameters.ml:243-255`, `trace_partitioning.ml:240-242,315`) sets `store_results = false` and `Ration (limit = max_int, merge = false)`, so `Key.exceed_rationing` stays `false` and widening never triggers even at default `-eva-slevel 0`.
  3. `bug_find_next_branches_cycle_diverge` (`PART-03`, GitHub `#70`, non-termination): `//@ split \cases;` before a 1-successor cycle (`while (1);`) hangs forever in `find_next_branches` (`partitioning_parameters.ml:146-159`) because no visited set guards single-successor traversal.
  4. `bug_widen_hint_non_c_lval_crash` (`PART-04`, GitHub `#71`, crash): `//@ widen_hints a[k], 5;` with a logic constant `k` crashes `Widen.precompute_widen_hints` with uncaught `Frama_c_kernel_base.Logic_to_c.No_conversion` (`widen_hints_ext.ml:88-123`).

---

## 3. Final Shipped Results

- **Rocq proof stack ([`../partitioning-verified/rocq/rocq_report.json`](../partitioning-verified/rocq/rocq_report.json)):** `6,980` LoC across `8` `.v` files; `273` proved statements (`162` Theorems + `111` Lemmas), `0` `Admitted`, `0` custom axioms, `6/6` `verify.sh` gates passed (`72.037s` clean offline build).
- **Axiom audit (`162`/`162`):** `137` `Closed under the global context`, `11` `Stdlib.Reals`-only, `14` `Stdlib.Reals` + CompCert `Events` parameters (`exec_stmt`), `0` unexpected axioms.
- **Extraction:** `60` exported `api_p_*` ops extracted to `partitioning_core_rocq.ml` (`14,592` LoC) + `.mli` (`3,393` LoC) with `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs, byte-identical to fresh extraction.
- **Differential campaign ([`../partitioning-verified/diff/diff_report.json`](../partitioning-verified/diff/diff_report.json)):** `status: "passed"` (`3.242s`, `seed=42`), `16,404` Part A API checks + `7,077` Part B oracle checks + `8,316` Part C snippet checks (`0` unexpected failures), plus `4/4` live defect reproducers (`#68`..`#71`).
