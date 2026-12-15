# Additive Verified Eva Gap Layer (`eva_gap_v9_patch`, Stage 50 `EvaGap_core` + 24/24 Section 3B Glue Upgrades)

This directory extends the 11-layer 46-core verified Frama-C stack (`kernel_patch` + `engine_patch` + `non_eva_patch` + `v4_patch` + `v5_patch` + `hptmap_kernel_patch` + `v6_patch` + [`../eva_ext_patch/README.md`](../eva_ext_patch/README.md) + [`../eva_core_v7_patch/README.md`](../eva_core_v7_patch/README.md) + [`../wp_full_v8_patch/README.md`](../wp_full_v8_patch/README.md) + [`../cil_acsl_full_v8_patch/README.md`](../cil_acsl_full_v8_patch/README.md)) as Layer v9b by wiring Stage 50 [`EvaGap_core`](../../eva-gap-verified/README.md) (`0` `Admitted`, `0` custom axioms, `0` `Obj.magic`/`assert false`/`==`/mutable refs) into Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) to produce a **47-core unified Frama-C binary**:

1. **All 10 Stage 50 live defects (`#430`--`#439`)** routed value-delegated into `Frama_c_verified_eva_gap_cores.Eva_gap_core_rocq`: **`10/10` fixed end-to-end**, **`10/10` paired controls passing**, **`0` crashes**.
2. **All 24 Section 3B structural OCaml glue fixes** from [`../eva_ext_patch/TCB_AUDIT.md`](../eva_ext_patch/TCB_AUDIT.md) upgraded additively to live `Eva_gap_core_rocq.api_glue_fix_*` calls (`#49`, `#55`, `#68`--`#75`, `#77`--`#79`, `#83`, `#87`--`#88`, `#90`, `#94`--`#96`, `#100`--`#101`, `#103`, `#124`), reducing residual Section 3B structural glue from **`24` to `0`** while keeping **`67/67`** `eva_ext_patch` non-regression checks passing (`0` crashes).
3. **Full-stack validation:** **`109/109`** simultaneous 8-domain Track 1 full-stack cases passing (`0` failures, `0` crashes) and **`0` unexpected upstream Eva/kernel/mthread `ptests` regressions** across `958` tests (`877/958` byte-identical, `74` classified `soundness_fix`, `7` classified `precision`).

All earlier drop-in layers remain 100% read-only and untouched; upstream patches are strictly restricted to `src/lib/dune`, `src/lib/arithmetic/`, `src/kernel/services/abstract_interp/`, `plugins/eva/share/eva/`, and `plugins/eva/src/` (`29` files across `7` pairwise-disjoint sub-patches; zero edits to `plugins/wp/`, `plugins/region/`, or `src/lib/qed/`).

## Architecture & Files

| File | Role |
| :--- | :--- |
| [`./verified_eva_gap_cores.dune`](./verified_eva_gap_cores.dune) | Dune library `(public_name frama-c.verified_eva_gap_cores)` (`(libraries zarith)`) compiling read-only copies of `eva_gap_core_rocq.ml{,i}` and `zarith_shim.ml` in `src/verified_eva_gap_cores/` |
| [`./apply_eva_gap_v9_patch.sh`](./apply_eva_gap_v9_patch.sh) | Copies `eva_gap_core_rocq.ml{,i}` and `zarith_shim.ml` read-only into `src/verified_eva_gap_cores/`, composes `(re_export frama-c.verified_eva_gap_cores)` into `src/lib/dune` (order-independent over `v6_patch`/`wp_gap_v9_patch`), and applies the `7` pairwise-disjoint sub-patches |
| [`./patches/lib_reexport.patch`](./patches/lib_reexport.patch) | Adds `(re_export frama-c.verified_eva_gap_cores)` to `src/lib/dune` (`1` file) |
| [`./patches/rational_numerors.patch`](./patches/rational_numerors.patch) | Wires `#439` (`api_rational_of_string`, `api_numerors_classify_str_bytes`, `api_numerors_rational_of_string_guard`) into `src/lib/arithmetic/rational.ml` and `plugins/eva/src/values/non_integer_arithmetic/IEEE754.ml` (`2` files) |
| [`./patches/abstract_interp.patch`](./patches/abstract_interp.patch) | Wires `#430` (`api_base_alignof_abs`), `#431` (`api_final_empty_struct`), `#432` (`api_convert_abs_targets`), and `#433` (`api_int_set_complement_under`, `api_int_set_scale`) into `src/kernel/services/abstract_interp/{base,addresses,int_set}.ml` (`3` files) |
| [`./patches/eva_domains_engine.patch`](./patches/eva_domains_engine.patch) | Wires `#435` (`api_recursion_check_spec`), `#436` (`api_inout_assign`, `api_inout_overwrite`), `#437` (fix informed by a verified model), and `#438` (`api_domain_mode_pretty`) into `plugins/eva/src/engine/recursion.ml` and `plugins/eva/src/domains/{inout_domain,simple_memory,domain_mode}.ml` (`4` files) |
| [`./patches/mthread_v9.patch`](./patches/mthread_v9.patch) | Wires `#434` (`api_pthread_mutex_trylock`, `api_pthread_join_ret`) into `plugins/eva/share/eva/{mthread.h,mthread_pthread.c}` and `plugins/eva/src/mthread/{mt_analysis_hooks.mli,mt_analysis_hooks.ml,mt_main.ml,mt_analysis_fixpoint.ml}`, and upgrades Section 3B `#95`, `#96`, `#100`, `#101`, `#103` (`10` files) |
| [`./patches/glue_builtins_part.patch`](./patches/glue_builtins_part.patch) | Upgrades Section 3B `#49`, `#55`, `#68`, `#69`, `#70`, `#71` to `api_glue_fix_*` in `builtins_memory.ml`, `builtins_malloc.ml`, `iterator.ml`, `trace_partitioning.ml`, `partitioning_parameters.ml`, and `widen_hints_ext.ml` (`6` files) |
| [`./patches/glue_traces_logic.patch`](./patches/glue_traces_logic.patch) | Upgrades Section 3B `#72`, `#73`, `#74`, `#75`, `#77`, `#78`, `#79`, `#83`, `#87`, `#88`, `#90`, `#94`, `#124` to `api_glue_fix_*` in `traces_domain.ml`, `eval_terms.ml`, and `transfer_logic.ml` (`3` files) |
| [`./eva_gap_v9_report.py`](./eva_gap_v9_report.py) | Verifies composition/disjointness/hygiene and 24/24 Section 3B symbol coverage, replays all `10` Stage 50 defect/control suites, compares `ptests` byte-for-byte, aggregates `eva_ext` and 8-domain results, and writes [`./eva_gap_v9_dropin_report.json`](./eva_gap_v9_dropin_report.json) |
| [`./run_eva_gap_v9_dropin.sh`](./run_eva_gap_v9_dropin.sh) | Strictly offline (`--network=none`) end-to-end 47-core validation runner inside `framac-dropin-src:local` |
| [`./reproducers/cases.json`](./reproducers/cases.json) | Manifest of all `10` Stage 50 live defect reproducers (`13` defect runs), paired sound controls (`12` control runs), plus [`./reproducers/glue_upgrade_probe.ml`](./reproducers/glue_upgrade_probe.ml) |
| [`./ptests_classification.json`](./ptests_classification.json) | Generated by [`../../tools/ledger/attribution.py`](../../tools/ledger/attribution.py) from the ablation records: the upstream `ptests` outputs that change at this layer's step, each with its attribution and category ([`../../docs/TEST_ORACLE_ATTRIBUTION.md`](../../docs/TEST_ORACLE_ATTRIBUTION.md)); the report reads it through [`../ptests_allowlist.py`](../ptests_allowlist.py) |
| [`./eva_gap_v9_dropin_report.json`](./eva_gap_v9_dropin_report.json) | Full offline verification report (`passed: true`, 47-core build + install `68.292s`) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Complete live-data Rocq hook traceability matrix for all `10` Stage 50 defects and all `24` Section 3B upgrades |

## Live Defect Verification Summary (47-Core Unified Binary)

All `10` Stage 50 defects and `10` paired controls were verified offline inside `framac-dropin-src:local` (`--network=none`) in [`./eva_gap_v9_dropin_report.json`](./eva_gap_v9_dropin_report.json) (47-core rebuild + install in `68.292s`):

| Defect | Issue | Target | Native Repro | Patched Fixed | Paired Control | Crashes |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: |
| `EG-1` | `#430` | `base.ml` (`alignof` byte vs bit alignment) | Pass | Pass | Pass | `0` |
| `EG-2` | `#431` | `base.ml` (`final_empty_struct` nested/union, 2+2 cases) | Pass | Pass | Pass | `0` |
| `EG-3` | `#432` | `addresses.ml` (`convert_absolute_addresses` adjacent OOB) | Pass | Pass | Pass | `0` |
| `EG-4` | `#433` | `int_set.ml` (`complement_under` clamping + `scale 0` dedup) | Pass | Pass | Pass | `0` |
| `EG-5` | `#434` | `mthread_pthread.c` + `mt_analysis_hooks.ml` (`trylock`/`join`) | Pass | Pass | Pass | `0` |
| `EG-6` | `#435` | `recursion.ml` (`check_spec` unknown `requires`) | Pass | Pass | Pass | `0` |
| `EG-7` | `#436` | `inout_domain.ml` (volatile `under_outputs` & `overwrite`) | Pass | Pass | Pass | `0` |
| `EG-8` | `#437` | `simple_memory.ml` (`remove` on `Top` crash) | Pass | Pass | Pass | `0` |
| `EG-9` | `#438` | `domain_mode.ml` (`Mode.pretty` crash) | Pass | Pass | Pass | `0` |
| `EG-10` | `#439` | `rational.ml` + `IEEE754.ml` (hex/`0e<huge>` `of_string`, 2+2 cases) | Pass | Pass | Pass | `0` |
| **Total** | **`#430`--`#439`** | **`EvaGap_core` (Stage 50)** | **`10/10`** | **`10/10`** | **`10/10`** | **`0`** |

## Section 3B Upgrade, Non-Regression, 8-Domain, & Upstream `ptests`

- **Section 3B structural glue upgrade (`24 -> 0`):** `24/24` `api_glue_fix_*` hooks statically verified in live patches (`0` `unit -> bool` probes, `0` dummy probes, `0` `ignore` on Rocq outputs) and `24/24` dynamically verified via [`./reproducers/glue_upgrade_probe.ml`](./reproducers/glue_upgrade_probe.ml) (`GLUE_UPGRADE_24_OF_24=OK`).
- **`eva_ext_patch` non-regression on the 47-core binary:** **`67/67` defects fixed, `67/67` paired controls passing, `0` crashes**.
- **Simultaneous 8-domain Track 1 suite:** **`109/109` sound and crash-free** (`0` failures).
- **Upstream Eva, kernel, and mthread `ptests` (`8` suites, `958` tests total):** **`877/958` byte-identical**, **`74` classified `soundness_fix`**, **`7` classified `precision`** (including `plugins/eva/tests/value/absolute_addresses.{1,2}`, where `EG-3` `#432` `api_convert_abs_targets` eliminates the three upstream-annotated false alarms at `absolute_addresses.c:{63,75,82}`), and **`0` unexpected regressions**:
  - `plugins/eva/tests/value`: `520/554` identical, `31` `soundness_fix`, `3` `precision`, `0` unexpected
  - `plugins/eva/tests/float`: `44/55` identical, `11` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/eva/tests/builtins`: `45/62` identical, `14` `soundness_fix`, `3` `precision`, `0` unexpected
  - `plugins/eva/tests/secure_flow`: `71/76` identical, `5` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/eva/tests/numerors`: `1/2` identical, `1` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/eva/tests/traces`: `3/5` identical, `2` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/eva/tests/mthread`: `31/40` identical, `9` `soundness_fix`, `0` `precision`, `0` unexpected
  - `tests/misc`: `162/164` identical, `1` `soundness_fix`, `1` `precision`, `0` unexpected

## Reproducing Offline

Run [`./run_eva_gap_v9_dropin.sh`](./run_eva_gap_v9_dropin.sh) inside an ephemeral `--network=none` `framac-dropin-src:local` container using `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (never `-v` host bind mounts on OneDrive).
