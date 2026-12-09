# Unified Drop-In v4 Layer (`Parser_core`, `KernelSpec_core`, `WpBackend_core`, `FromPdgSlicing_core`)

This directory extends Unified Drop-In v3 ([`../non_eva_patch/README.md`](../non_eva_patch/README.md)) by wiring **4 additional Rocq-verified cores** (`875` proved statements, `0` `Admitted`, `0` custom axioms) into Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`), eliminating **52 additional live GitHub issues** (`#212`--`#215`, `#222`--`#226`, `#299`--`#341`) with `0` crashes, `0` control regressions, and `0` unexpected upstream `ptests` regressions.

All earlier drop-in layers ([`../kernel_patch/`](../kernel_patch/verified-kernel.patch), [`../engine_patch/`](../engine_patch/README.md), [`../non_eva_patch/`](../non_eva_patch/README.md), and [`../eva_plugins/`](../eva_plugins/build.sh)) remain 100% read-only and untouched.

## Architecture & Files

| File | Role |
| :--- | :--- |
| [`./verified_v4_cores.dune`](./verified_v4_cores.dune) | Dune library `(public_name frama-c.verified_v4_cores)` compiling the 4 read-only extracted v4 cores plus shared `zarith_shim.ml` in `src/verified_v4_cores/` |
| [`./apply_v4_patch.sh`](./apply_v4_patch.sh) | Copies the 4 extracted cores read-only into `src/verified_v4_cores/` and applies `patches/lib_reexport.patch` plus the 4 domain sub-patches (supports `--only <subpatch>`) |
| [`./patches/lib_reexport.patch`](./patches/lib_reexport.patch) | Re-exports `frama-c.verified_v4_cores` from `frama-c.fclib` (`src/lib/dune`) alongside `frama-c.verified_non_eva_cores` |
| [`./patches/parser.patch`](./patches/parser.patch) | `Parser_core` wiring across 8 files in `src/kernel/internals/parsing/*` (`#331`--`#341`, 34 routed symbols) |
| [`./patches/kernelspec.patch`](./patches/kernelspec.patch) | `KernelSpec_core` wiring across 9 files in `property_status.ml`, `statuses_by_call.ml`, `ghost_accesses.ml`, `ghost_cfg.ml`, `plugins/report/src/*`, and `plugins/reduc/src/*` (`#212`--`#215`, `#222`--`#226`, 10 routed symbols; `logic_const.ml` untouched) |
| [`./patches/wpbackend.patch`](./patches/wpbackend.patch) | `WpBackend_core` wiring across 15 files in `src/lib/qed/*` and `plugins/wp/src/*` layered cleanly over `non_eva_patch` (`#299`--`#310`, 19 routed symbols; `cfg.ml` untouched) |
| [`./patches/fps.patch`](./patches/fps.patch) | `FromPdgSlicing_core` wiring across 24 files in `plugins/{from,pdg,slicing,sparecode,impact,scope}/src/*` (`#311`--`#330`, 30 routed symbols) |
| [`./v4_report.py`](./v4_report.py) | Orchestrates all 4 reproducer checkers (`check_parser.py`, `check_kernelspec.py`, `check_wpbackend.py`, `check_fps.py`) and builds per-issue and `ptests` comparison reports |
| [`./run_v4_dropin.sh`](./run_v4_dropin.sh) | Standalone offline runner for `non_eva_patch` + `v4_patch` validation |
| [`./ptests_classification.json`](./ptests_classification.json) | Explicit classification of every upstream `ptests` difference introduced by `v4_patch` |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Combined v4 layer TCB audit (links per-core audits in [`./notes/`](./notes/parser_tcb.md)) |

## Live Defect Verification Summary (Unified v4 Binary)

All `144` live cases (`76` defect witnesses covering all `52` distinct issues plus `68` paired controls) were verified offline in [`../reports/unified_dropin_report.json`](../reports/unified_dropin_report.json) on the single unified 25-core Frama-C binary:

| Subsystem | Extracted Core | Issues | Defect Cases (Native -> Unified) | Controls (Native -> Unified) | Crashes (Unified) | Per-Core Audit |
| :--- | :--- | :--- | :---: | :---: | :---: | :--- |
| Parsing | `Parser_core_rocq` | 11 (`#331`--`#341`) | `0/26` -> `26/26` | `25/25` -> `25/25` | `0` | [`./notes/parser_tcb.md`](./notes/parser_tcb.md) |
| KernelSpec / Report / Reduc | `Kernel_spec_core_rocq` | 9 (`#212`--`#215`, `#222`--`#226`) | `0/11` -> `11/11` | `9/9` -> `9/9` | `0` | [`./notes/kernelspec_tcb.md`](./notes/kernelspec_tcb.md) |
| Qed / WP Backend | `Wp_backend_core_rocq` | 12 (`#299`--`#310`) | `0/19` -> `19/19` | `14/14` -> `14/14` | `0` | [`./notes/wpbackend_tcb.md`](./notes/wpbackend_tcb.md) |
| From / PDG / Slicing / Sparecode / Impact / Scope | `From_pdg_slicing_core_rocq` | 20 (`#311`--`#330`) | `0/20` -> `20/20` | `20/20` -> `20/20` | `0` | [`./notes/fps_tcb.md`](./notes/fps_tcb.md) |
| **Total (`v4_patch`)** | **4 verified cores** | **52/52 fixed** | **`0/76` -> `76/76`** | **`68/68` -> `68/68`** | **`0`** | [`./TCB_AUDIT.md`](./TCB_AUDIT.md) |

## Reproducing Offline

Use [`../unified_patch/run_unified_dropin.sh`](../unified_patch/run_unified_dropin.sh) for the full 25-core unified campaign or [`./run_v4_dropin.sh`](./run_v4_dropin.sh) for the standalone `non_eva_patch` + `v4_patch` layer inside an ephemeral `--network=none` `framac-dropin-src:local` container (never `-v` bind mounts on OneDrive).
