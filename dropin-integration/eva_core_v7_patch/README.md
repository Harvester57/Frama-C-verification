# Additive Verified Eva Core Layer (`eva_core_v7_patch`, Final 8 Standalone Eva Cores)

This directory extends the 38-core verified Frama-C stack (`kernel_patch` + `engine_patch` + `non_eva_patch` + `v4_patch` + `v5_patch` + `hptmap_kernel_patch` + `v6_patch` + [`../eva_ext_patch/README.md`](../eva_ext_patch/README.md)) by wiring the **final 8 active standalone Rocq-verified Eva cores** (`EvaInfra_core`, `ApronGlue_core`, `EvaGlue_core`, `MemExec_core`, `EvalTransfer_core`, `DomainProduct_core`, `SubdividedEval_core`, and `Engine_core`; `0` `Admitted`, `0` custom axioms, `0` `Obj.magic`/`assert false`/`==`/mutable refs) strictly into `plugins/eva/src/` (`37` files across `6` pairwise-disjoint sub-patches) to produce a single **46-core unified Frama-C binary** (`35.0~~dev`, `framac-dropin-src:local`, commit `438c6df4c2`).

The 46-core binary eliminates **41/41 live defect test cases** (covering all `33` remaining Eva engine/infra/product/apron defects: `#32`--`#34`, `#42`, `#104`--`#105`, `#111`--`#113`, `#118`--`#122`, `#140`--`#153`, `#198`, `#216`--`#218`, and `Engine_core` `bug_alarmset_combine_noncanonical`) with `0` crashes, `0` control regressions (`41/41` controls passing), `67/67` `eva_ext_patch` non-regression tests passing (`0` crashes), `109/109` simultaneous 8-domain full-stack tests passing (`0` failures), and **`0` unexpected upstream `ptests` regressions** (`717/794` byte-identical + `73` classified `soundness_fix` + `4` classified `precision`).

All earlier drop-in layers ([`../kernel_patch/verified-kernel.patch`](../kernel_patch/verified-kernel.patch), [`../engine_patch/README.md`](../engine_patch/README.md), [`../non_eva_patch/README.md`](../non_eva_patch/README.md), [`../v4_patch/README.md`](../v4_patch/README.md), [`../v5_patch/README.md`](../v5_patch/README.md), [`../hptmap_kernel_patch/README.md`](../hptmap_kernel_patch/README.md), [`../v6_patch/README.md`](../v6_patch/README.md), [`../eva_ext_patch/README.md`](../eva_ext_patch/README.md), and [`../eva_plugins/build.sh`](../eva_plugins/build.sh)) remain 100% read-only and untouched; `src/kernel/`, `src/lib/`, and `share/libc/` are untouched.

## Architecture & Files

| File | Role |
| :--- | :--- |
| [`./verified_eva_v7_cores.dune`](./verified_eva_v7_cores.dune) | Dune library `(public_name frama-c.verified_eva_v7_cores)` compiling read-only copies of all 8 extracted cores plus shared `zarith_shim.ml` and `float_shim.ml` in `src/verified_eva_v7_cores/` (zero duplicate C stubs, zero symbol collisions) |
| [`./apply_eva_core_v7_patch.sh`](./apply_eva_core_v7_patch.sh) | Copies the 8 extracted cores read-only into `src/verified_eva_v7_cores/` and applies the 6 pairwise-disjoint `plugins/eva/src/` sub-patches cleanly on top of the 38-core stack |
| [`./patches/eva_v7_dune.patch`](./patches/eva_v7_dune.patch) | Adds `frama-c.verified_eva_v7_cores` to `plugins/eva/src/dune` (`frama-c-eva.core` and optional `frama-c-eva.apron.core`, additive over `engine_patch` and `eva_ext_patch`) (`1` file) |
| [`./patches/eva_infra.patch`](./patches/eva_infra.patch) | Wires `Eva_infra_core_rocq` (`#140`--`#153`) into Eva AST builder/utils, `eval_typ`, `widen`, `eva_annotations`, `cvalue_queries`, `eva_results`, `results`, `red_statuses`, `eval_annots`, `builtins`, `compute_functions`, and `builtins_misc` (`15` files) |
| [`./patches/eva_glue_engine.patch`](./patches/eva_glue_engine.patch) | Wires `Eva_glue_core_rocq` (`#198`, `#216`--`#218`), `Engine_core_rocq` (`Alarmset.combine` canonicality), and `Eval_transfer_core_rocq` (`#111` bitfield equality guard) into `equality_domain.ml`, `parameters.ml`, and `alarmset.ml` (`5` files) |
| [`./patches/eval_subdiv_memexec.patch`](./patches/eval_subdiv_memexec.patch) | Wires `Eval_transfer_core_rocq` (`#112`--`#113`), `Subdivided_eval_rocq` (`#42`), and `Memexec_core_rocq` (`#32`, `#34`, and sorted-zone cache filtering) into `evaluation.ml`, `backward_formals.ml`, `transfer_stmt.ml`, `subdivided_evaluation.ml`, `octagons.ml`, and `mem_exec.ml` (`8` files) |
| [`./patches/domain_product.patch`](./patches/domain_product.patch) | Wires `Domain_product_core_rocq` (`#104`--`#105`, `fmode_print_fixed`) and `Memexec_core_rocq` (`#33`) into `taint_domain.ml`, `abstractions.ml`, and `domain_mode.ml` (`5` files) |
| [`./patches/apron_glue.patch`](./patches/apron_glue.patch) | Wires `Apron_glue_core_rocq` (`#118`--`#122`) into `domains/apron/apron_domain.ml` via `domains/apron/eva_v7_apron_glue.ml{,i}` (`3` files) |
| [`./eva_core_v7_report.py`](./eva_core_v7_report.py) | Verifies composition/disjointness/hygiene, replays all `41` defect/control pairs, compares upstream `ptests` byte-for-byte, aggregates 8-domain and `eva_ext` non-regression results, and writes [`./eva_core_v7_dropin_report.json`](./eva_core_v7_dropin_report.json) |
| [`./run_eva_core_v7_dropin.sh`](./run_eva_core_v7_dropin.sh) | Strictly offline end-to-end 46-core validation runner inside `framac-dropin-src:local` |
| [`./ptests_classification.json`](./ptests_classification.json) | Generated by [`../../tools/ledger/attribution.py`](../../tools/ledger/attribution.py) from the ablation records: the upstream `ptests` outputs that change at this layer's step, each with its attribution and category ([`../../docs/TEST_ORACLE_ATTRIBUTION.md`](../../docs/TEST_ORACLE_ATTRIBUTION.md)); the report reads it through [`../ptests_allowlist.py`](../ptests_allowlist.py) |
| [`./reproducers/cases.json`](./reproducers/cases.json) | Manifest of all `41` live defect reproducers, OCaml probes, and paired sound controls |
| [`./eva_core_v7_dropin_report.json`](./eva_core_v7_dropin_report.json) | Full offline verification report (`passed: true`, 46-core build + install `52.318s`) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Complete live-data Rocq hook traceability matrix, extracted-core hygiene counts, Apron optional opam verification boundary, and residual TCB notes |

## Live Defect Verification Summary (46-Core Unified Binary)

All `41` defect test cases and `41` paired controls across all `8` cores were verified offline inside `framac-dropin-src:local` (`--network=none`) in [`./eva_core_v7_dropin_report.json`](./eva_core_v7_dropin_report.json) (46-core rebuild + install in `52.318s`):

| Core | Stage | Defects / Cases | Native Repro | Patched Fixed | Paired Controls | Crashes |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: |
| `EvaInfra_core` | [`../../eva-infra-verified/README.md`](../../eva-infra-verified/README.md) | 14 issues (`#140`--`#153`, 21 cases) | `21/21` | `21/21` | `21/21` | `0` |
| `EvaGlue_core` | [`../../eva-glue-verified/README.md`](../../eva-glue-verified/README.md) | 4 issues (`#198`, `#216`--`#218`, 5 cases) | `5/5` | `5/5` | `5/5` | `0` |
| `Engine_core` | [`../../engine-verified/README.md`](../../engine-verified/README.md) | `bug_alarmset_combine_noncanonical` (1 case) | `1/1` | `1/1` | `1/1` | `0` |
| `EvalTransfer_core` | [`../../eval-transfer-verified/README.md`](../../eval-transfer-verified/README.md) | 3 issues (`#111`--`#113`, 3 cases) | `3/3` | `3/3` | `3/3` | `0` |
| `SubdividedEval_core` | [`../../subdivided-eval-verified/README.md`](../../subdivided-eval-verified/README.md) | 1 issue (`#42`, 1 case) | `1/1` | `1/1` | `1/1` | `0` |
| `MemExec_core` | [`../../memexec-verified/README.md`](../../memexec-verified/README.md) | 3 issues (`#32`--`#34`, 3 cases) | `3/3` | `3/3` | `3/3` | `0` |
| `DomainProduct_core` | [`../../domain-product-verified/README.md`](../../domain-product-verified/README.md) | 2 issues (`#104`--`#105`, 2 cases) | `2/2` | `2/2` | `2/2` | `0` |
| `ApronGlue_core` | [`../../apron-glue-verified/README.md`](../../apron-glue-verified/README.md) | 5 issues (`#118`--`#122`, 5 cases; see note) | `5/5` | `5/5` | `5/5` | `0` |
| **Total (`eva_core_v7_patch`)** | **8 verified Eva cores** | **33 defects (`41` cases)** | **`41/41`** | **`41/41`** | **`41/41`** | **`0`** |

**Apron verification note:** The optional opam package `apron` is not installed in `framac-dropin-src:local` (`apron_opam_installed: false`). Accordingly, [`./run_eva_core_v7_dropin.sh`](./run_eva_core_v7_dropin.sh) compiles `eva_v7_apron_glue.ml{,i}` against the installed `frama-c.verified_eva_v7_cores` library (`helper_typecheck_ok: true`), syntax-checks patched `apron_domain.ml` (`apron_domain_parse_ok: true`), executes all five `#118`--`#122` defect/control probes live via [`./reproducers/apron_glue/v7_apron_probe.ml`](./reproducers/apron_glue/v7_apron_probe.ml), and runs all five paired C controls under `frama-c -eva` (`0` crashes).

## Upstream `ptests`, `eva_ext` Non-Regression, & 8-Domain Validation

- **Upstream Eva `ptests` (`7` suites, `794` tests total):** `717` byte-for-byte identical to native Frama-C, `73` classified `soundness_fix`, `4` classified `precision`, and **`0` unexpected regressions**:
  - `plugins/eva/tests/value`: `522/554` identical, `31` `soundness_fix`, `1` `precision` (`shift_neg.1` `#217` diagnostic direction), `0` unexpected
  - `plugins/eva/tests/float`: `44/55` identical, `11` `soundness_fix` (including `special_floats.0` `#140`), `0` `precision`, `0` unexpected
  - `plugins/eva/tests/builtins`: `45/62` identical, `14` `soundness_fix`, `3` `precision` (`linked_list.{0,1,2}` `v6_patch` line shift), `0` unexpected
  - `plugins/eva/tests/secure_flow`: `71/76` identical, `5` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/eva/tests/numerors`: `1/2` identical, `1` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/eva/tests/traces`: `3/5` identical, `2` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/eva/tests/mthread`: `31/40` identical, `9` `soundness_fix`, `0` `precision`, `0` unexpected
- **`eva_ext_patch` non-regression on the 46-core binary:** **`67/67` defects fixed, `67/67` paired controls passing, `0` crashes**.
- **Simultaneous 8-domain full-stack suite (`-eva-domains cvalue,verified-sign,verified-equality,verified-symbolic-locs,verified-taint,verified-octagon,verified-gauges,verified-bitwise,verified-multidim`):** **`109/109` passed** (`0` failures, `0` crashes).

## Reproducing Offline

Run [`./run_eva_core_v7_dropin.sh`](./run_eva_core_v7_dropin.sh) inside an ephemeral `--network=none` `framac-dropin-src:local` container using `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (never `-v` host bind mounts on OneDrive). Host QA tests live in [`../tests/test_eva_core_v7_patch.py`](../tests/test_eva_core_v7_patch.py).
