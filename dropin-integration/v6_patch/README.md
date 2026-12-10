# Unified Drop-In v6 Layer (`KernelStdlibAux_core`, Stage 48)

This directory extends Unified Drop-In v5 ([`../v5_patch/README.md`](../v5_patch/README.md)) by wiring Stage 48 (`KernelStdlibAux_core`, `510` proved statements, `201` exported operations, `0` `Admitted`, `0` custom axioms, from [`../../kernel-stdlib-aux-verified/README.md`](../../kernel-stdlib-aux-verified/README.md)) into Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) to build a single **29-core unified Frama-C binary**, eliminating all **38/38 live GitHub issues** (`#378`--`#415`) with `0` crashes, `0` timeouts, `0` control regressions, `6/6` `cil_printer` reparse + `gcc -std=c99 -Wall -Werror` round-trips, `3/3` Eva/WP/E-ACSL `share/libc/` sanity checks passing, and `0` unexpected upstream `ptests` regressions across `13` suites (`1,227` test cases).

All earlier drop-in layers ([`../kernel_patch/`](../kernel_patch/verified-kernel.patch), [`../engine_patch/`](../engine_patch/README.md), [`../non_eva_patch/`](../non_eva_patch/README.md), [`../v4_patch/`](../v4_patch/README.md), [`../v5_patch/`](../v5_patch/README.md), and [`../eva_plugins/`](../eva_plugins/build.sh)) remain 100% read-only and untouched.

## Architecture & Files

| File | Role |
| :--- | :--- |
| [`./verified_v6_cores.dune`](./verified_v6_cores.dune) | Dune library `(public_name frama-c.verified_v6_cores)` compiling read-only `kernel_stdlib_aux_core_rocq.ml{,i}` plus shared `zarith_shim.ml` in `src/verified_v6_cores/` (zero C stubs, zero symbol collisions) |
| [`./apply_v6_patch.sh`](./apply_v6_patch.sh) | Copies `kernel_stdlib_aux_core_rocq.ml{,i}` and `zarith_shim.ml` read-only into `src/verified_v6_cores/` and applies `patches/lib_reexport.patch` plus the 4 domain sub-patches (supports `--only <subpatch>`) |
| [`./patches/lib_reexport.patch`](./patches/lib_reexport.patch) | Re-exports `frama-c.verified_v6_cores` from `frama-c.fclib` (`src/lib/dune`), exposing `Frama_c_verified_v6_cores.Kernel_stdlib_aux_core_rocq` to all kernel modules with zero edits to `src/kernel/dune` |
| [`./patches/variadic.patch`](./patches/variadic.patch) | `Kernel_stdlib_aux_core_rocq` OCaml wiring across 5 files in `src/kernel/services/ast_transformations/variadic/` (`#410`--`#415`; 10 routed `api_var_*` entrypoints + `vPAR_ID` and C99 `%n` conversion-count exclusion) |
| [`./patches/analysis.patch`](./patches/analysis.patch) | `Kernel_stdlib_aux_core_rocq` OCaml wiring across 6 files in `src/kernel/services/analysis/` (`#390`--`#395`; 8 routed `api_ana_*` / `service_graph_compute_verified` entrypoints) |
| [`./patches/printing.patch`](./patches/printing.patch) | `Kernel_stdlib_aux_core_rocq` OCaml wiring in `src/kernel/services/ast_printing/cil_printer.ml` (`#400`, `#402`, `#404`, `#406`, `#408`, `#409`; 9 routed `api_*` entrypoints) |
| [`./patches/libc.patch`](./patches/libc.patch) | Verified ACSL header contracts and C stubs across 35 files in `share/libc/` (`#378`--`#389`, `#396`--`#399`, `#401`, `#403`, `#405`, `#407`; 20 defect groups mapped 1-to-1 to Rocq theorem pairs) |
| [`./reproducers/check_v6_ksa.py`](./reproducers/check_v6_ksa.py) | Replays all 38/38 live defects (`#378`--`#415`), 38/38 paired controls, and 6/6 `cil_printer` reparse + `gcc -std=c99 -Wall -Werror` round-trips |
| [`./reproducers/check_libc_sanity.py`](./reproducers/check_libc_sanity.py) | Cross-checks modified `share/libc/` headers under Eva, WP (`qed,alt-ergo`), and E-ACSL for zero annotation parse errors and zero `\false` contradictions |
| [`./v6_report.py`](./v6_report.py) | Checks 6-layer composition/disjointness, runs reproducers and libc sanity checks, compares upstream `ptests` byte-for-byte, and emits [`./v6_dropin_report.json`](./v6_dropin_report.json) |
| [`./run_v6_dropin.sh`](./run_v6_dropin.sh) | Strictly offline end-to-end 29-core validation runner inside `framac-dropin-src:local` |
| [`./ptests_classification.json`](./ptests_classification.json) | Explicit classification of every upstream `ptests` difference (`70` `soundness_fix`, `24` `precision`, `0` unexpected regressions) |
| [`./v6_dropin_report.json`](./v6_dropin_report.json) | Full offline validation report from the 29-core unified Frama-C build |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Complete TCB audit mapping every patched OCaml hook to its extracted `Kernel_stdlib_aux_core_rocq` symbol and every `share/libc/` edit to its Rocq theorem pair |

## Live Defect Verification Summary (29-Core Unified v6 Binary)

All `76` live v6 cases (`38` defect witnesses covering all `38/38` distinct issues `#378`--`#415` plus `38` paired controls) were verified offline in [`./v6_dropin_report.json`](./v6_dropin_report.json) on the single 29-core unified Frama-C binary (rebuild + install in `61.202s`):

| Subsystem | Issues | Defect Cases (Native -> Unified) | Controls (Native -> Unified) | Crashes / Timeouts |
| :--- | :--- | :---: | :---: | :---: |
| Variadic (`variadic.patch`) | 6 (`#410`--`#415`) | `0/6` -> `6/6` | `6/6` -> `6/6` | `0` / `0` |
| Analysis (`analysis.patch`) | 6 (`#390`--`#395`) | `0/6` -> `6/6` | `6/6` -> `6/6` | `0` / `0` |
| Pretty-Printer (`printing.patch`) | 6 (`#400`, `#402`, `#404`, `#406`, `#408`, `#409`) | `0/6` -> `6/6` | `6/6` -> `6/6` | `0` / `0` |
| Libc Core (`libc.patch`) | 8 (`#396`--`#399`, `#401`, `#403`, `#405`, `#407`) | `0/8` -> `8/8` | `8/8` -> `8/8` | `0` / `0` |
| Libc Math / Fenv / Atomic (`libc.patch`) | 7 (`#378`--`#384`) | `0/7` -> `7/7` | `7/7` -> `7/7` | `0` / `0` |
| Libc POSIX (`libc.patch`) | 5 (`#385`--`#389`) | `0/5` -> `5/5` | `5/5` -> `5/5` | `0` / `0` |
| **Total (`v6_patch`)** | **38/38 fixed** | **`0/38` -> `38/38`** | **`38/38` -> `38/38`** | **`0` / `0`** |

## Upstream `ptests`, Round-Trip & Libc Sanity Summary

- **Upstream `ptests` (`13` suites, `1,227` test cases total across `tests/libc`, `tests/variadic/{declared,defined,erroneous,known}`, `tests/pretty_printing`, `tests/syntax`, `tests/spec`, `plugins/eva/tests/{builtins,float}`, `plugins/wp/tests/wp_acsl`, and `plugins/e-acsl/tests/{libc,format}`):** `1,133` byte-for-byte identical to native, `70` classified `soundness_fix`, `24` classified `precision`, and **`0` unexpected regressions**.
- **Pretty-printer round-trips (`6/6` passing):** all 6 `KSA_PRINT_01`--`KSA_PRINT_06` witnesses pretty-print with exit code `0`, reparse cleanly in Frama-C, and compile cleanly with `gcc -std=c99 -Wall -Werror`.
- **`scanf` `%n` C99 7.19.6.2p12 regression (`passed`):** `sscanf("10 20", "%d %n %d", &a, &n, &b)` generates `ensures \result <= 0 || \initialized(param0);` and `ensures \result <= 1 || \initialized(param2);` (never shifting `param2` to `<= 2` and never emitting unconditional `\initialized(param1)` on `%n`), and Eva soundly refuses to validate unchecked `\initialized(&b)`.
- **`share/libc/` Eva + WP + E-ACSL sanity (`3/3` passing):** [`./reproducers/check_libc_sanity.py`](./reproducers/check_libc_sanity.py) passes under Eva (`123` completely validated), WP (`qed,alt-ergo`, `121` completely validated), and E-ACSL instrumentation with zero annotation parse errors and zero false-Valid `\false` contradictions.

## Reproducing Offline

Run [`./run_v6_dropin.sh`](./run_v6_dropin.sh) inside a fresh ephemeral `--network=none` `framac-dropin-src:local` container using `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (never `-v` host bind mounts on OneDrive).
