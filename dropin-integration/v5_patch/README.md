# Unified Drop-In v5 Layer (`Eacsl_core`, `EacslExt_core`, `SpecializedPlugins_core`)

This directory extends Unified Drop-In v4 ([`../v4_patch/README.md`](../v4_patch/README.md)) by wiring **3 additional Rocq-verified cores** (`818` proved statements, `256` ops, `0` `Admitted`, `0` custom axioms) into Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) to build a single **28-core unified Frama-C binary**, eliminating **74 additional live GitHub issues** (`#182`--`#191`, `#254`--`#281`, `#342`--`#377`) with `0` crashes, `0` timeouts, `0` control regressions, `0` unexpected upstream `ptests` regressions, and `100%` v4 compatibility (`144/144` v4 cases passing).

All earlier drop-in layers ([`../kernel_patch/`](../kernel_patch/verified-kernel.patch), [`../engine_patch/`](../engine_patch/README.md), [`../non_eva_patch/`](../non_eva_patch/README.md), [`../v4_patch/`](../v4_patch/README.md), and [`../eva_plugins/`](../eva_plugins/build.sh)) remain 100% read-only and untouched.

## Architecture & Files

| File | Role |
| :--- | :--- |
| [`./verified_v5_cores.dune`](./verified_v5_cores.dune) | Dune library `(public_name frama-c.verified_v5_cores)` compiling the 3 read-only extracted v5 cores plus shared `zarith_shim.ml` in `src/verified_v5_cores/` (zero C stubs, zero symbol collisions) |
| [`./apply_v5_patch.sh`](./apply_v5_patch.sh) | Copies the 3 extracted cores read-only into `src/verified_v5_cores/` and applies `patches/lib_reexport.patch` plus the 4 domain sub-patches (supports `--only <subpatch>`) |
| [`./patches/lib_reexport.patch`](./patches/lib_reexport.patch) | Re-exports `frama-c.verified_v5_cores` from `frama-c.fclib` (`src/lib/dune`) alongside `frama-c.verified_non_eva_cores` and `frama-c.verified_v4_cores` |
| [`./patches/eacsl_ocaml.patch`](./patches/eacsl_ocaml.patch) | `Eacsl_core_rocq` + `Eacsl_ext_core_rocq` OCaml wiring across 26 files in `plugins/e-acsl/src/*` (`#182`, `#184`--`#189`, `#191`, `#255`--`#272`, `#278`, `#279`; 68 routed symbols) |
| [`./patches/eacsl_runtime.patch`](./patches/eacsl_runtime.patch) | E-ACSL C memory-tracking and contract runtime fixes across 12 files in `plugins/e-acsl/share/e-acsl/*` (`#183`, `#190`, `#254`, `#273`--`#281`; 1-to-1 Rocq theorem correspondence, validated on both `segment` and `bittree` under `gcc`, UBSan, and `clang`) |
| [`./patches/specialized_aorai_inst_imp.patch`](./patches/specialized_aorai_inst_imp.patch) | `Specialized_plugins_core_rocq` wiring across 21 files in `plugins/{aorai,instantiate,acsl-importer}/src/*` (`#342`--`#358`; 71 routed symbols) |
| [`./patches/specialized_analysis.patch`](./patches/specialized_analysis.patch) | `Specialized_plugins_core_rocq` wiring across 20 files in `plugins/{inout,callgraph,loop_analysis,nonterm,volatile,security_slicing,constant_propagation}/src/*` (`#359`--`#377`; 65 routed symbols) |
| [`./v5_report.py`](./v5_report.py) | Checks 5-layer patch/library composition, orchestrates all 4 reproducer checkers, verifies v4 compatibility, compares upstream `ptests` byte-for-byte, and emits [`../reports/v5_dropin_report.json`](../reports/v5_dropin_report.json) |
| [`./run_v5_dropin.sh`](./run_v5_dropin.sh) | Strictly offline end-to-end 28-core validation runner inside `framac-dropin-src:local` |
| [`./ptests_classification.json`](./ptests_classification.json) | Explicit classification of every upstream `ptests` difference (`37` `soundness_fix`, `1` `precision`, `0` unexpected regressions) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Combined v5 layer TCB audit (`200` distinct routed Rocq symbols + 12 C runtime theorem correspondences; links per-subsystem notes in [`./notes/`](./notes/eacsl_tcb.md)) |

## Live Defect Verification Summary (28-Core Unified v5 Binary)

All `165` live v5 cases (`88` defect witnesses covering all `74/74` distinct issues plus `77` paired controls and dual-model/compiler matrix checks) were verified offline in [`../reports/v5_dropin_report.json`](../reports/v5_dropin_report.json) on the single 28-core unified Frama-C binary (rebuild + install in `50.49s`):

| Subsystem | Extracted Core | Issues | Defect Cases (Native -> Unified) | Controls (Native -> Unified) | Crashes / Timeouts | Per-Core Audit |
| :--- | :--- | :--- | :---: | :---: | :---: | :--- |
| E-ACSL Core | `Eacsl_core_rocq` | 10 (`#182`--`#191`) | `0/20` -> `20/20` | `12/12` -> `12/12` | `0` / `0` | [`./notes/eacsl_tcb.md`](./notes/eacsl_tcb.md) |
| E-ACSL Extended | `Eacsl_ext_core_rocq` | 28 (`#254`--`#281`) | `0/32` -> `32/32` | `29/29` -> `29/29` | `0` / `0` | [`./notes/eacsl_ext_tcb.md`](./notes/eacsl_ext_tcb.md) |
| Aorai / Instantiate / ACSL-Importer | `Specialized_plugins_core_rocq` | 17 (`#342`--`#358`) | `0/17` -> `17/17` | `17/17` -> `17/17` | `0` / `0` | [`./notes/specialized_aorai_inst_imp_tcb.md`](./notes/specialized_aorai_inst_imp_tcb.md) |
| Inout / Callgraph / Loop / Nonterm / Volatile / SecSlicing / ConstProp | `Specialized_plugins_core_rocq` | 19 (`#359`--`#377`) | `0/19` -> `19/19` | `19/19` -> `19/19` | `0` / `0` | [`./notes/specialized_analysis_tcb.md`](./notes/specialized_analysis_tcb.md) |
| **Total (`v5_patch`)** | **3 verified cores** | **74/74 fixed** | **`0/88` -> `88/88`** | **`77/77` -> `77/77`** | **`0` / `0`** | [`./TCB_AUDIT.md`](./TCB_AUDIT.md) |

## Upstream `ptests` & v4 Compatibility Summary

- **Upstream `ptests` (`26` result-producing suites, `374` test cases total across E-ACSL and all 8 specialized plugins with upstream test dirs):** `336` byte-for-byte identical to native, `37` classified `soundness_fix`, `1` classified `precision`, and **`0` unexpected regressions**. (`plugins/e-acsl/tests/gmp-only` emits no default `ptests` `result/` directory and is covered directly by the `#264` `-e-acsl-O-gmp-only` live reproducer and control; `inout` and `security_slicing` have no upstream `tests/` directories.)
- **v4 Compatibility Smoke Verification (`28-core` binary):** `100%` pass across all 4 v4 subsystems (`parser`: `51/51`, `kernelspec`: `20/20`, `wpbackend`: `33/33`, `fps`: `40/40`, `0` crashes, `0` timeouts).

## Reproducing Offline

Run [`./run_v5_dropin.sh`](./run_v5_dropin.sh) inside a fresh ephemeral `--network=none` `framac-dropin-src:local` container using `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (never `-v` host bind mounts on OneDrive).
