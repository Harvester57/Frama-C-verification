# Trusted Computing Base (TCB) Audit (`Partitioning_core`)

Independent axiom, shim, extraction, and oracle audit for the formally verified `Partitioning_core` prototype in [`./README.md`](./README.md) (`60` exported operations across partitioned `Store`/`Flow`, `slevel` rationing/splitting/merging, automatic loop unrolling, return-value splitting, and Bourdoncle WTO fixpoint iteration, proved against upstream CompCert `3.18` `Clight` and `ClightBigstep`).

`Print Assumptions` totals, theorem and lemma counts, LoC, and build timing are recorded in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) by [`./rocq/verify.sh`](./rocq/verify.sh). Differential and oracle figures are recorded in [`./diff/diff_report.json`](./diff/diff_report.json) by [`./diff/run_diff.sh`](./diff/run_diff.sh). Both are produced offline (`--network=none`).

---

## 1. Rocq 9.2.0 Proof and Axiom Boundary

### Toolchain and Build

- **Container image:** `partitioning-rocq:local` ([`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) pinning `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `zarith.1.14`, OCaml `5.5.2`, `dune`, and `ocamlfind`. The layers before `LABEL` are byte-identical to [`../engine-verified/docker/Dockerfile.rocq`](../engine-verified/docker/Dockerfile.rocq) (asserted by [`./tests/test_partitioning_verified.py`](./tests/test_partitioning_verified.py)).
- **Isolated multi-theory dune build:** [`./rocq/verify.sh`](./rocq/verify.sh) builds unmodified copies of `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`, and `EngineVerified` next to `PartitioningVerified` in a temporary workspace (`72.037s` clean build), so no `.lia.cache` / `.nia.cache` / `.nra.cache` file reaches the repository.
- **Six gates:** `[1/6]` source hygiene (forbidden holes/declarations on comment-stripped sources, ASCII/LF/no-tabs, zero solver caches); `[2/6]` clean offline build of all 7 theories; `[3/6]` strict three-class `Print Assumptions` audit of every `Theorem` (`162`/`162`); `[4/6]` fresh extraction byte-identical to committed [`./rocq/extracted/partitioning_core_rocq.ml`](./rocq/extracted/partitioning_core_rocq.ml) and [`.mli`](./rocq/extracted/partitioning_core_rocq.mli), zero `Obj.magic`/`assert false`/`==`/mutable state; `[5/6]` OCaml compile of shims + extraction + interface check (`60` ops) + smoke tests; `[6/6]` 1-to-1 cross-check of [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) against [`./diff/diff_report.json`](./diff/diff_report.json) and report emission.
- **Proof holes and custom declarations:** zero `Admitted`, `Axiom(s)`, `Parameter(s)`, `Conjecture`, `Variable(s)`, `Hypothesis`/`Hypotheses`, `Context`, and `Abort` across all `.v` files (gate 1 and host tests).

| Rocq Source File | LoC | Theorems | Lemmas | Closed | `Stdlib.Reals` only | plus CompCert `Events` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| [`./rocq/PartitionTypes.v`](./rocq/PartitionTypes.v) | 744 | 10 | 18 | 10 | 0 | 0 |
| [`./rocq/PartitionStore.v`](./rocq/PartitionStore.v) | 1,629 | 62 | 50 | 62 | 0 | 0 |
| [`./rocq/WtoIterator.v`](./rocq/WtoIterator.v) | 695 | 15 | 15 | 15 | 0 | 0 |
| [`./rocq/LoopUnroll.v`](./rocq/LoopUnroll.v) | 691 | 13 | 5 | 13 | 0 | 0 |
| [`./rocq/PartitionApi.v`](./rocq/PartitionApi.v) | 881 | 15 | 1 | 8 | 7 | 0 |
| [`./rocq/PartitionCompCertBridge.v`](./rocq/PartitionCompCertBridge.v) | 1,556 | 35 | 22 | 17 | 4 | 14 |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 315 | 12 | 0 | 12 | 0 | 0 |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 469 | 0 | 0 | 0 | 0 | 0 |
| **Total** | **6,980** | **162** | **111** | **137** | **11** | **14** |

### Axiom Partition (`Print Assumptions` Audit)

[`./rocq/Extract.v`](./rocq/Extract.v) audits all `162` top-level `Theorem` declarations (enforced exact equality by gate 3 and [`./tests/test_partitioning_verified.py`](./tests/test_partitioning_verified.py)). `PartitioningVerified` declares zero axioms and zero parameters of its own:

1. **`137` theorems print `Closed under the global context`**: 100% of `PartitionTypes.v` (`10`), `PartitionStore.v` (`62`), `WtoIterator.v` (`15`), `LoopUnroll.v` (`13`), and `NegativeWitnesses.v` (`12`), plus `8` in `PartitionApi.v` and `17` in `PartitionCompCertBridge.v`.
2. **`11` theorems depend only on the 4 standard `Stdlib.Reals` axioms** (`ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic`, `FunctionalExtensionality.functional_extensionality_dep`): `7` in `PartitionApi.v` and `4` in `PartitionCompCertBridge.v` (reaching `Clight.eval_expr` / `Mem.mem` / Flocq).
3. **`14` theorems depend on those 4 axioms plus upstream CompCert `3.18`'s two `compcert.common.Events` parameters** (`Events.external_functions_sem`, `Events.inline_assembly_sem`), all in `PartitionCompCertBridge.v` and stated over `ClightBigstep.exec_stmt` (`exec_loop_unroll_clight_sound`, `exec_loop_auto_unroll_clight_sound`, `exec_stmt_partitioned_transfer_sound`, `exec_stmt_partitioned_sound`, per-outcome corollaries, `api_p_analyze_clight_sound`, `wto_loop_head_clight_sound`, `partitioned_zero_alarm_safety`, `partitioned_zero_alarm_safety_none`, and `partitioned_clight_loop_nonvacuity_witness`).

### Upstream CompCert 3.18 Bridge

[`./rocq/PartitionCompCertBridge.v`](./rocq/PartitionCompCertBridge.v) (`35` Theorems, `22` Lemmas) imports `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`, `compcert.common.{AST,Values,Memory,Globalenvs}`, and `compcert.lib.{Coqlib,Maps,Integers}` directly with zero manual CompCert mirrors (enforced by host test `test_no_manual_compcert_mirrors`). It proves Clight concretization preservation for every partitioned store/flow operation, bounded loop-unrolling soundness (`exec_loop_unroll_clight_sound`, `exec_loop_auto_unroll_clight_sound`), partitioned statement soundness (`exec_stmt_partitioned_sound`), WTO head soundness (`wto_loop_head_clight_sound`), zero-alarm safety and expression/assignment progress, and a concrete non-vacuity witness (`partitioned_clight_loop_nonvacuity_witness`) built over `Mem.alloc Mem.empty`.

### Scope and Modeling Caveats

- **Inherited statement scope:** Inherited from `EngineVerified`, `ptransfer_stmt_g` soundly over-approximates `Scall`, `Sbuiltin`, `Sswitch`, and `Sgoto` with `pout_top`.
- **Directive-annotated statements:** `pflow_split_on_expr` and `api_p_analyze_part` (`//@ split expr;` annotations) prove well-formedness (`*_wf`), whereas the CompCert `ClightBigstep` soundness theorems target `panalyze_stmt` / `api_p_analyze`.
- **Nested WTO components:** Single-loop WTO fixpoint soundness is proved in full (`wto_fixpoint_iter_sound`, `wto_loop_head_clight_sound`); `WtoIterator.wto_nested_component_sound` proves inflationary preservation (existing states are never dropped across nested component updates).
- **Loop unrolling spec:** In `exec_loop_auto_unroll_clight_sound`, `spec` is an explicit argument; soundness holds for any unroll bound because residual iterations fall back to `wto_fixpoint_flow`.

### Negative Witnesses

[`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (`12` Theorems, all `Closed under the global context`) carries four `WITNESS` lines matching the four `known_bugs` in [`./diff/diff_report.json`](./diff/diff_report.json) 1-to-1:

1. `bug_hierarchical_convergence_stale_index` (`PART-01`, GitHub `#68`, soundness)
2. `bug_skip_annot_loop_head_never_widens` (`PART-02`, GitHub `#69`, non-termination)
3. `bug_find_next_branches_cycle_diverge` (`PART-03`, GitHub `#70`, non-termination)
4. `bug_widen_hint_non_c_lval_crash` (`PART-04`, GitHub `#71`, crash)

Each defect has a concrete witness theorem, a refutation of the buggy upstream model, and a universal proof that the fixed specification satisfies the soundness/termination/totality contract. The Rocq models capture the abstracted root causes; the live evidence on unmodified Frama-C `34.0~beta` is established by the Part D reproducers in [`./diff/diff_report.json`](./diff/diff_report.json).

---

## 2. OCaml Extraction and Shim Audit

- **Size:** [`./rocq/extracted/partitioning_core_rocq.ml`](./rocq/extracted/partitioning_core_rocq.ml) (`14,592` LoC) + [`./rocq/extracted/partitioning_core_rocq.mli`](./rocq/extracted/partitioning_core_rocq.mli) (`3,393` LoC).
- **Zero unsafe constructs:** `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` `ref` / `:=` / `mutable` (enforced by gate 4 and host test `test_extracted_ocaml_hygiene`).
- **Operation count:** `api_p_exported_ops` decodes to `60`, matching [`./rocq/PartitionApi.v`](./rocq/PartitionApi.v), [`./rocq/Extract.v`](./rocq/Extract.v), [`./rocq/extracted/partitioning_core_rocq.mli`](./rocq/extracted/partitioning_core_rocq.mli), [`./rocq/rocq_report.json`](./rocq/rocq_report.json), and [`./diff/diff_report.json`](./diff/diff_report.json).
- **Runtime boundary:** zero references to `Obj`, `Unix`, `Sys`, `Marshal`, `Printf`, `Format`, `Hashtbl`, `Array`, or `Bytes`. Direct runtime references are pinned to `{Stdlib.succ, Stdlib.Int32.shift_left, Stdlib.Int32.logor, Stdlib.Int32.float_of_bits, Stdlib.Int64.shift_left, Stdlib.Int64.logor, Stdlib.Int64.float_of_bits}` (the realizations of `IvalUnified.flt32_of_bits` and `IvalUnified.flt64_of_bits`, as in `Engine_core`; `Binary.b2BSN` is not reached); the float match stub `(fun _ _ _ _ _ -> Float_shim.f_nan)` has `0` occurrences in the extracted `.ml`.
- **Shims:** [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), [`./rocq/float_shim.ml`](./rocq/float_shim.ml), and [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) are byte-identical to [`../fval-verified/rocq/`](../fval-verified/README.md) (host test `test_shim_parity_with_fval_verified`).
- **Extraction directives:** [`./rocq/Extract.v`](./rocq/Extract.v) reuses the audited directive block of [`../engine-verified/rocq/Extract.v`](../engine-verified/rocq/Extract.v) (documented in [`../engine-verified/TCB_AUDIT.md`](../engine-verified/TCB_AUDIT.md)).
- **Trusted toolchain:** Rocq `9.2.0` kernel and extractor; upstream `coq-compcert.3.18`; Flocq `4.2.2`; OCaml `5.5.2`; Zarith `1.14` / GMP; GCC and glibc for [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c); and the six sibling theories audited in their own `TCB_AUDIT.md` files.

---

## 3. C99 Oracle and Differential Probe Audit

[`./diff/run_diff.sh`](./diff/run_diff.sh) runs offline (`--network=none`) inside `framac-analysis:latest` and writes [`./diff/diff_report.json`](./diff/diff_report.json) (`status: "passed"`, `seed: 42`, `random_cases: 120`, `elapsed_seconds: 3.242`):

- **Part A (`16,404` API checks):** Exercises extracted `Partitioning_core_rocq` (`60` ops) across store/flow `slevel` collapse, rationing, branch/value splitting, merging, `auto_loop_unroll` exactness and hazard rejection (volatile, aliased, inner-modified, wraparound), `should_widen` delay/period schedules, WTO fixpoint iteration, and end-to-end `api_p_analyze` / `api_p_analyze_part` statements (`0` failures, `0` crashes).
- **Part B (`40` oracle programs, `680` concrete runs, `7,077` Frama-C checks):** [`./diff/c99_partitioning_oracle.c`](./diff/c99_partitioning_oracle.c) (`1,408` LoC) is compiled 4 ways (`gcc`/`clang`, `-O2`/`-O0`, `-std=c99 -ffp-contract=off -Wall -Wextra -Werror`) plus `clang -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all`; all 5 outputs must be bit-for-bit identical (`cmp`). Live Frama-C `34.0~beta` runs `7` monotonically non-reverting configurations (`baseline`, `widen_tuned`, `slevel_8`, `unroll_32`, `split_return_auto`, `full_partition_32`, `multidomain_partition`), avoiding tuning-parameter reversion (`bug_stale_status_after_tuning_revert`): `0` soundness failures, `0` crashes, alarms drop `34 -> 1`, tighter variables rise `0 -> 40`.
- **Part C (`120` seeded snippets, `1,188` concrete runs, `8,316` Frama-C checks):** Deterministic seeded snippets (`branch_corr`, `bounded_unroll`, `early_exit`, `wto_two_phase`) verified 4 ways + `ubsan+asan+msan` clean across all `7` Eva configs: `0` soundness failures, `0` crashes.
- **Part D (`4` live defect reproducers):** Standalone CLI runs (`run_reproducers.sh`) confirm all `4` live Frama-C `34.0~beta` defects (`PART-01`..`PART-04`, GitHub Issues `#68`..`#71`) against sound controls and concrete `gcc -O0` execution.
- **Not in proof TCB:** [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/c99_partitioning_oracle.c`](./diff/c99_partitioning_oracle.c), and [`./diff/run_diff.sh`](./diff/run_diff.sh) are unverified testing code; an error there cannot invalidate any Rocq theorem.
