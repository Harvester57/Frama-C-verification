# Non-Eva Verified Drop-In Layer (`frama-c.verified_non_eva_cores`)

This directory contains the standalone, strictly disjoint drop-in patch layer that routes verified Rocq-extracted logic into Frama-C's non-Eva subsystems on Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`):

- **RTE (`Rte_core`):** [`../../rte-verified/`](../../rte-verified/) (`#192`--`#197`)
- **ACSL Typing & Kernel Logic (`AcslTyping_core`):** [`../../acsl-typing-verified/`](../../acsl-typing-verified/) (`#236`--`#240`, `#298`)
- **CIL Front End & Transforms (`Cil_core`, `CilTransform_core`):** [`../../cil-verified/`](../../cil-verified/) and [`../../cil-transform-verified/`](../../cil-transform-verified/) (`#199`--`#202`, `#210`, `#211`, `#243`--`#245`)
- **WP / Qed / Why3 (`WpQed_core`, `WpVc_core`, `WpRegionWhy3_core`):** [`../../wp-qed-verified/`](../../wp-qed-verified/), [`../../wp-vc-verified/`](../../wp-vc-verified/), and [`../../wp-region-why3-verified/`](../../wp-region-why3-verified/) (`#162`, `#164`, `#165`, `#221`, `#231`--`#233`, `#235`, `#282`)

## Architecture and Disjointness

- [`./apply_non_eva_patch.sh`](./apply_non_eva_patch.sh) copies the 7 extracted Rocq cores and the shared `zarith_shim.ml` read-only into `src/verified_non_eva_cores/`, installs [`./verified_non_eva_cores.dune`](./verified_non_eva_cores.dune) (`(public_name frama-c.verified_non_eva_cores)`), and applies [`./verified-non-eva.patch`](./verified-non-eva.patch).
- `src/lib/dune` re-exports `frama-c.verified_non_eva_cores` via `(re_export frama-c.verified_non_eva_cores)` so every `src/lib/` and `src/kernel/` module sees `Frama_c_verified_non_eva_cores` without touching `src/kernel/dune` (which belongs to [`../kernel_patch/`](../kernel_patch/)).
- [`./verified-non-eva.patch`](./verified-non-eva.patch) touches **23** upstream files with **0** file overlap with [`../kernel_patch/verified-kernel.patch`](../kernel_patch/verified-kernel.patch) (`13` files) and [`../engine_patch/verified-engine.patch`](../engine_patch/verified-engine.patch) (`8` files).

## Files

- [`./verified-non-eva.patch`](./verified-non-eva.patch) -- 23-file patch across `src/lib/`, `src/kernel/services/ast_data/`, `src/kernel/services/ast_queries/`, `src/kernel/internals/typing/`, `plugins/rte/src/`, `plugins/wp/src/`, and `plugins/wp/share/why3/frama_c_wp/`.
- [`./verified_non_eva_cores.dune`](./verified_non_eva_cores.dune) -- Dune library stanza (`frama-c.verified_non_eva_cores`) bundling all 7 extracted cores + `zarith_shim.ml`.
- [`./apply_non_eva_patch.sh`](./apply_non_eva_patch.sh) -- Read-only applier script.
- [`./run_non_eva_dropin.sh`](./run_non_eva_dropin.sh) -- Standalone offline validation runner (native baseline, single rebuild + install, verified replay, and 7 upstream RTE + WP `ptests` suites).
- [`./non_eva_report.py`](./non_eva_report.py) -- Reproducer/control replay harness and JSON report generator (uses `-wp-cache none` so native and verified phases never share WP prover cache).
- [`./ptests_classification.json`](./ptests_classification.json) -- Explicit classification of upstream RTE/WP `ptests` oracle differences caused by verified soundness fixes.
- [`./reproducers/`](./reproducers/) -- Paired defect reproducers and controls across `rte/`, `acsl/`, `cil/`, `wp/`, `wp/tactics/`, `non_eva_probe.ml`, and `cil_constfold_logical_probe.ml`.
- [`./TCB_AUDIT.md`](./TCB_AUDIT.md) -- Trusted computing base audit and explicit upstream boundaries.
- [`../reports/non_eva_dropin_report.json`](../reports/non_eva_dropin_report.json) -- Machine-readable validation report.

## Defect Coverage Summary

| Subsystem | Rocq Core(s) | Live Issues Fixed | Upstream Suite Validation |
| --- | --- | --- | --- |
| RTE | `Rte_core` | `#192`, `#193`, `#194`, `#195`, `#196`, `#197` | `plugins/rte/tests/{basic,manual}` |
| ACSL Typing & Logic | `AcslTyping_core` | `#236`, `#237`, `#238` (value + div0 crash), `#239`, `#240`, `#298` | Kernel + WP suites |
| CIL Front End & Transforms | `Cil_core`, `CilTransform_core` | `#199`, `#200`, `#201`, `#202`, `#210`, `#211`, `#243`, `#244`, `#245` | Kernel + RTE + Eva suites |
| WP / Qed / Why3 | `WpQed_core`, `WpVc_core`, `WpRegionWhy3_core` | `#162` (with `#164` guard), `#165`, `#221`, `#231`, `#232`, `#233`, `#235`, `#282` | `plugins/wp/tests/{wp_acsl,wp_bytes,wp_typed,wp_tip,wp_bts}` |

All `29` targeted GitHub issues (`31` defect reproducer witnesses) reproduce natively and are fixed on the verified build, all `5` paired control suites pass (`0` control regressions), and all `324` upstream RTE + WP `ptests` cases pass with `0` unexpected regressions (`318` byte-for-byte identical + `6` classified soundness fixes in [`./ptests_classification.json`](./ptests_classification.json)).

## Running Offline

Execute inside an ephemeral `--network=none` container built from `framac-dropin-src:local` (copying inputs into `/tmp/work`, never bind-mounting OneDrive paths):

```bash
bash /tmp/work/dropin-integration/non_eva_patch/run_non_eva_dropin.sh /tmp/work /tmp/neout
```
