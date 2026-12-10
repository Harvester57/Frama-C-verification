# Additive Verified Eva Extension Layer (`eva_ext_patch`, 8 Standalone Eva Cores)

This directory extends Unified Drop-In v5 ([`../v5_patch/README.md`](../v5_patch/README.md)) by wiring **8 additional standalone Rocq-verified Eva cores** (`BuiltinsMem_core`, `InitScoping_core`, `Partitioning_core`, `Traces_core`, `LogicEval_core`, `Mthread_core`, `LogicEvalExt_core`, and `Numerors_core`; `0` `Admitted`, `0` custom axioms, `0` `Obj.magic`/`assert false`/`==`/mutable refs) strictly into `plugins/eva/src/` (`46` files across `7` pairwise-disjoint sub-patches) to build a single **36-core unified Frama-C binary** (`35.0~~dev`, `framac-dropin-src:local`, commit `438c6df4c2`), eliminating **67/67 confirmed live Frama-C Eva defects** (`#49`--`#56`, `#62`--`#103`, `#123`--`#139`) with `0` crashes, `0` timeouts, `0` control regressions (`67/67` controls passing), `0` unexpected upstream `ptests` regressions (`735/794` byte-identical + `59` classified `soundness_fix`), and `109/109` passing simultaneous 8-domain full-stack tests.

All earlier drop-in layers ([`../kernel_patch/verified-kernel.patch`](../kernel_patch/verified-kernel.patch), [`../engine_patch/README.md`](../engine_patch/README.md), [`../non_eva_patch/README.md`](../non_eva_patch/README.md), [`../v4_patch/README.md`](../v4_patch/README.md), [`../v5_patch/README.md`](../v5_patch/README.md), and [`../eva_plugins/build.sh`](../eva_plugins/build.sh)) remain 100% read-only and untouched; `src/kernel/`, `src/lib/`, and `share/libc/` are untouched.

## Architecture & Files

| File | Role |
| :--- | :--- |
| [`./verified_eva_ext_cores.dune`](./verified_eva_ext_cores.dune) | Dune library `(public_name frama-c.verified_eva_ext_cores)` compiling all 8 read-only extracted cores plus shared `zarith_shim.ml` and `float_shim.ml` in `src/verified_eva_ext_cores/` (zero duplicate C stubs, zero symbol collisions) |
| [`./apply_eva_ext_patch.sh`](./apply_eva_ext_patch.sh) | Copies the 8 extracted cores read-only into `src/verified_eva_ext_cores/` and applies the 7 pairwise-disjoint `plugins/eva/src/` sub-patches cleanly on top of Unified v5 |
| [`./patches/eva_dune.patch`](./patches/eva_dune.patch) | Adds `frama-c.verified_eva_ext_cores` to `plugins/eva/src/dune` (additive over `engine_patch`) and `plugins/eva/src/domains/numerors/dune` (`2` files) |
| [`./patches/builtins_init.patch`](./patches/builtins_init.patch) | Wires `Builtins_mem_core_rocq` (`#49`--`#56`) and `Init_scoping_core_rocq` (`#62`--`#67`) into Eva Cvalue builtins and initialization (`8` files) |
| [`./patches/logic_eval.patch`](./patches/logic_eval.patch) | Wires `Logic_eval_core_rocq` (`#82`--`#94`) and `Logic_eval_ext_core_rocq` (`#123`--`#129`) into Eva ACSL term/predicate/contract evaluation (`6` files) |
| [`./patches/partitioning.patch`](./patches/partitioning.patch) | Wires `Partitioning_core_rocq` (`#68`--`#71`) into `iterator.ml`, `trace_partitioning.ml` (additive over `engine_patch`), `partitioning_parameters.ml`, and `widen_hints_ext.ml` (`6` files) |
| [`./patches/numerors.patch`](./patches/numerors.patch) | Wires `Numerors_core_rocq` (`#130`--`#139`) into Eva Numerors IEEE-754 rounding-error arithmetic and domain reduction (`7` files) |
| [`./patches/traces.patch`](./patches/traces.patch) | Wires `Traces_core_rocq` (`#72`--`#81`) into `domains/traces_domain.ml{,i}` (`4` files) |
| [`./patches/mthread.patch`](./patches/mthread.patch) | Wires `Mthread_core_rocq` (`#95`--`#103`) into Eva Mthread registers, interference injection, shared-base detection, and CFG contexts (`13` files) |
| [`./eva_ext_report.py`](./eva_ext_report.py) | Verifies composition/disjointness/hygiene, replays all 67 defect/control pairs, compares upstream `ptests` byte-for-byte, aggregates 8-domain results, and writes [`./eva_ext_dropin_report.json`](./eva_ext_dropin_report.json) |
| [`./run_eva_ext_dropin.sh`](./run_eva_ext_dropin.sh) | Strictly offline end-to-end 36-core validation runner inside `framac-dropin-src:local` |
| [`./ptests_classification.json`](./ptests_classification.json) | Explicit root-cause classification of all `59` upstream `ptests` differences (`59` `soundness_fix`, `0` `precision`, `0` unexpected regressions) |
| [`./reproducers/cases.json`](./reproducers/cases.json) | Manifest of all `67` live defect reproducers, OCaml probes, and paired sound controls |
| [`./eva_ext_dropin_report.json`](./eva_ext_dropin_report.json) | Full offline verification report (`passed: true`, build + install `50.853s`) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Direct value-delegated hook matrix (`43` defects + live widening schedule) and audited theorem-guided structural glue table (`24` defects) plus read-only `eva_plugins/` TCB glue reduction recommendations |

## Live Defect Verification Summary (36-Core Unified Binary)

All `67` live defect witnesses (`#49`--`#56`, `#62`--`#103`, `#123`--`#139`) and `67` paired controls were verified offline inside `framac-dropin-src:local` (`--network=none`) in [`./eva_ext_dropin_report.json`](./eva_ext_dropin_report.json) (36-core rebuild + install in `50.853s`):

| Core | Stage | Issues | Native Repro | Patched Fixed | Paired Controls | Crashes |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: |
| `BuiltinsMem_core` | [`../../builtins-mem-verified/README.md`](../../builtins-mem-verified/README.md) | 8 (`#49`--`#56`) | `8/8` | `8/8` | `8/8` | `0` |
| `InitScoping_core` | [`../../init-scoping-verified/README.md`](../../init-scoping-verified/README.md) | 6 (`#62`--`#67`) | `6/6` | `6/6` | `6/6` | `0` |
| `Partitioning_core` | [`../../partitioning-verified/README.md`](../../partitioning-verified/README.md) | 4 (`#68`--`#71`) | `4/4` | `4/4` | `4/4` | `0` |
| `Traces_core` | [`../../traces-verified/README.md`](../../traces-verified/README.md) | 10 (`#72`--`#81`) | `10/10` | `10/10` | `10/10` | `0` |
| `LogicEval_core` | [`../../logic-eval-verified/README.md`](../../logic-eval-verified/README.md) | 13 (`#82`--`#94`) | `13/13` | `13/13` | `13/13` | `0` |
| `Mthread_core` | [`../../mthread-verified/README.md`](../../mthread-verified/README.md) | 9 (`#95`--`#103`) | `9/9` | `9/9` | `9/9` | `0` |
| `LogicEvalExt_core` | [`../../logic-eval-ext-verified/README.md`](../../logic-eval-ext-verified/README.md) | 7 (`#123`--`#129`) | `7/7` | `7/7` | `7/7` | `0` |
| `Numerors_core` | [`../../numerors-verified/README.md`](../../numerors-verified/README.md) | 10 (`#130`--`#139`) | `10/10` | `10/10` | `10/10` | `0` |
| **Total (`eva_ext_patch`)** | **8 verified Eva cores** | **67/67 fixed** | **`67/67`** | **`67/67`** | **`67/67`** | **`0`** |

## Upstream `ptests` & 8-Domain Simultaneous Validation

- **Upstream Eva `ptests` (`7` suites, `794` tests total):** `735` byte-for-byte identical to native Frama-C, `59` classified `soundness_fix` (`30` inherited from Unified v5 `kernel_patch`/`engine_patch`/`unified_patch`/`v4_patch` plus `29` from the 8 wired Eva cores), `0` `precision` diffs, and **`0` unexpected regressions**:
  - `plugins/eva/tests/value`: `529/554` identical, `25` `soundness_fix`, `0` unexpected
  - `plugins/eva/tests/float`: `52/55` identical, `3` `soundness_fix`, `0` unexpected
  - `plugins/eva/tests/builtins`: `48/62` identical, `14` `soundness_fix`, `0` unexpected
  - `plugins/eva/tests/secure_flow`: `71/76` identical, `5` `soundness_fix`, `0` unexpected
  - `plugins/eva/tests/numerors`: `1/2` identical, `1` `soundness_fix`, `0` unexpected
  - `plugins/eva/tests/traces`: `3/5` identical, `2` `soundness_fix`, `0` unexpected
  - `plugins/eva/tests/mthread`: `31/40` identical, `9` `soundness_fix`, `0` unexpected
- **Simultaneous 8-domain full-stack suite (`-eva-domains cvalue,verified-sign,verified-equality,verified-symbolic-locs,verified-taint,verified-octagon,verified-gauges,verified-bitwise,verified-multidim`):** **`109/109` passed** (`0` failures, `0` crashes).

## Reproducing Offline

Run [`./run_eva_ext_dropin.sh`](./run_eva_ext_dropin.sh) inside an ephemeral `--network=none` `framac-dropin-src:local` container using `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (never `-v` host bind mounts on OneDrive). Host QA tests live in [`../tests/test_eva_ext_patch.py`](../tests/test_eva_ext_patch.py).
