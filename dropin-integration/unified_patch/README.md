# Unified Drop-In Integration v4 (Kernel + Engine Hooks + Non-Eva v3 + v4 Subsystems + 8 Overlaid Eva Plugins)

This directory composes all five drop-in layers read-only into a single unified Frama-C `35.0~~dev` (`438c6df4c2`) build (**25 live Rocq-verified cores**, **4,709 proved statements**, **0 `Admitted`**) and validates them end to end offline:

- **Track 2 kernel patch** ([`../kernel_patch/verified-kernel.patch`](../kernel_patch/verified-kernel.patch)): 13 files in `src/kernel/` (`+574/-32`), linking `frama-c.verified_cores` (`Ival_core`, `Fval_core`, `BuiltinsFloat_core`, `Cvalue_core`, `Offsetmap_core`, and `Model_core`).
- **Engine taint hooks** ([`../engine_patch/verified-engine.patch`](../engine_patch/verified-engine.patch)): 8 files in `plugins/eva/src/` (`+190/-1`), linking `frama-c.verified_engine_cores` (`Taint_core` engine hooks).
- **Non-Eva verified subsystem patch** ([`../non_eva_patch/verified-non-eva.patch`](../non_eva_patch/verified-non-eva.patch)): 23 files across `src/lib/`, `src/kernel/`, `plugins/rte/`, and `plugins/wp/` (`+394/-95`), linking `frama-c.verified_non_eva_cores` (`Rte_core`, `AcslTyping_core`, `Cil_core`, `CilTransform_core`, `WpQed_core`, `WpVc_core`, and `WpRegionWhy3_core`).
- **Unified v4 verified subsystem layer** ([`../v4_patch/README.md`](../v4_patch/README.md)): 57 files across 5 pairwise file-disjoint sub-patches (`lib_reexport`, `parser`, `kernelspec`, `wpbackend`, `fps`, `+2,858/-870`), linking `frama-c.verified_v4_cores` (`Parser_core`, `KernelSpec_core`, `WpBackend_core`, and `FromPdgSlicing_core`).
- **Track 1 Eva domain plugins** ([`../eva_plugins/build.sh`](../eva_plugins/build.sh)) plus the 9-line taint overlay ([`../engine_patch/verified-taint-overlay.patch`](../engine_patch/verified-taint-overlay.patch), built via [`../engine_patch/build_overlay_plugin.sh`](../engine_patch/build_overlay_plugin.sh)): `verified-sign`, `verified-equality`, `verified-symbolic-locs`, `verified-octagon`, `verified-gauges`, `verified-bitwise`, `verified-multidim`, and overlaid `verified-taint`.

All numbers below come directly from [`../reports/unified_dropin_report.json`](../reports/unified_dropin_report.json), produced offline on `framac-dropin-src:local` by [`./run_unified_dropin.sh`](./run_unified_dropin.sh) and [`./unified_report.py`](./unified_report.py). The combined trusted computing base is audited in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).

## Files

| File | Role |
| :--- | :--- |
| [`./run_unified_dropin.sh`](./run_unified_dropin.sh) | Offline end-to-end runner: 4-layer composition check, native baseline, single unified rebuild, overlaid 8-plugin build, unified Eva + Non-Eva v3 + v4 verification, upstream domain checks, 19 `ptests` suites, corpus benchmark, and report generation |
| [`./unified_report.py`](./unified_report.py) | 4-layer composition verifier, native/unified reproducer replay, simultaneous 8-domain full-stack check, upstream domain test comparator, 20-program C99 corpus benchmark, and report builder |
| [`./ptests_classification.json`](./ptests_classification.json) | Explicit cross-layer classification for upstream Eva `ptests` affected by `#194` (`alarms.ml`) and `#243` (`cabs2cil.ml` `tmp` materialization) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Combined TCB audit covering all 25 verified Rocq cores (`4,709` theorems), 96 distinct patched Frama-C files, 8 domain adapters, and the 9-line overlay |
| [`../reports/unified_dropin_report.json`](../reports/unified_dropin_report.json) | Complete structured JSON report of the offline Unified Drop-In v4 campaign |
| [`../tests/test_unified_dropin.py`](../tests/test_unified_dropin.py) | Host QA tests: 4-layer patch/library disjointness, report completeness, README consistency, and hygiene |
| [`../tests/test_v4_dropin.py`](../tests/test_v4_dropin.py) | Dedicated host QA tests for the `v4_patch/` layer |

## Composition and Single Rebuild

- **Strict patch isolation:** `kernel_patch` (13 files under `src/kernel/`), `engine_patch` (8 files under `plugins/eva/src/`), `non_eva_patch` (23 files), and the 5 `v4_patch` sub-patches (`lib_reexport`: 1 file, `parser`: 8 files, `kernelspec`: 9 files, `wpbackend`: 15 files, `fps`: 24 files) have **0 overlap with `kernel_patch` and `engine_patch`** and **0 pairwise overlap among the 5 `v4_patch` sub-patches** (`96` distinct upstream files total; 5 files cleanly layered between `v4_patch` and `non_eva_patch`).
- **Zero library collision:** `frama-c.verified_cores` (`src/verified_cores/`), `frama-c.verified_engine_cores` (`src/verified_engine_cores/`), `frama-c.verified_non_eva_cores` (`src/verified_non_eva_cores/`), and `frama-c.verified_v4_cores` (`src/verified_v4_cores/`, re-exported alongside `frama-c.verified_non_eva_cores` via `src/lib/dune`) coexist in one tree without conflict.
- **Single rebuild and install:** `49.716 s` (`dune build @install` + `dune install --release`).
- **Frama-C `35.0~~dev` plugin compatibility:** All eight Track 1 adapters (`verified_sign`, `verified_equality`, `verified_symbolic_locs`, `verified_octagon`, `verified_gauges`, `verified_bitwise`, `verified_multidim`, and overlaid `verified_taint`) compile cleanly with **0 API deltas**, dynlink together in one `-load-module` invocation, and register `verified-bitwise`, `verified-equality`, `verified-gauges`, `verified-multidim`, `verified-octagon`, `verified-sign`, `verified-symbolic-locs`, and `verified-taint`.

## End-to-End Live Defect Verification

Every catalogued live defect across Track 2 kernel, Track 1 Eva plugins, Engine hooks, Non-Eva v3 subsystems, and v4 subsystems is verified on the single unified 25-core Frama-C binary:

- **Kernel operation probe (`kernel_probe.ml`, `#1`--`#8`, `#12`--`#17`, `#38`, `#106`, plus 7 `Cvalue_core`/`Offsetmap_core`/`Model_core` probes):** `23/23` native unsound, `0/23` unified unsound.
- **Track 2 Eva reproducers:** `2/2` live defects fixed (`#4` `k4_backward_cast_inf.c`, `#106` `k106_pow_nan.c`), `#3` not reproduced at Eva level, `0` regressed.
- **Track 1 reproducers (`88` cases across 8 domains: `43` defect, `44` control, `1` not-reproduced):** `88/88` meet expectation, `0` control regressions (including `3/3` `bitwise` controls and `3/3` `multidim` controls deciding beyond `cvalue` alone, plus `2` unnumbered native `multidim` crashes eliminated).
- **Engine reproducers (`16` cases: `10` defect, `6` control):** `16/16` meet expectation on unified native `taint` and `16/16` meet expectation on unified overlaid `verified-taint`, with `0` control regressions.
- **Non-Eva v3 reproducers on the unified binary (`34` cases: `30` defect, `4` control):** `29/29` targeted issues fixed (`#162`, `#165`, `#192`--`#197`, `#199`--`#202`, `#210`, `#211`, `#221`, `#231`--`#233`, `#235`--`#240`, `#243`--`#245`, `#282`, `#298`, plus `#164` axiom guard in `cfloat.mlw`), `0` unsound on unified, `0` control regressions.
- **v4 subsystem reproducers on the unified binary (`144` cases: `76` defect, `68` control):** `52/52` targeted issues fixed (`#212`--`#215`, `#222`--`#226`, `#299`--`#341`), `0` unsound on unified, `0` crashes, `0` control regressions.
- **Consolidated live defect count:** **34/34** distinct live Eva issues fixed, plus **14** kernel-probe-only issues, plus **29/29** live Non-Eva v3 issues, plus **52/52** live v4 issues = **129/129** distinct GitHub issues eliminated end to end in one binary (plus `7` unnumbered kernel op/crash probes and `2` unnumbered `multidim` crashes).

| Layer | Issues fixed | Witnesses | Native | Unified v4 + 8 overlaid plugins |
| :--- | :--- | ---: | :--- | :--- |
| Track 2 kernel (probe) | `#1`--`#3`, `#5`--`#8`, `#12`--`#17`, `#38` + 7 ops/crashes | 21 | 21/21 unsound / crash | 21/21 sound, 0 crashes |
| Track 2 kernel (Eva + probe) | `#4`, `#106` | 2 | Unsound (`Valid` / `Dead`) | Sound (`Unknown` / `Valid`) |
| Track 1 `verified-equality` | `#21`, `#22`, `#117`, `#181`, `#198` | 8 | Unsound / erased `!\dangling` | Sound / alarm preserved |
| Track 1 `verified-symbolic-locs` | `#57`, `#58`, `#59`, `#60`, `#61` | 5 | Unsound / crash (`#58`) / missing alarm (`#59`) | Sound, 0 crashes, alarm restored |
| Track 1 `verified-octagon` | `#9`, `#10`, `#32` (+ `!=` precision) | 3 (+1) | Unsound (`Valid` / `Dead`) | Sound (`Unknown`), `!=` proved `Valid` |
| Track 1 `verified-gauges` | `#18`, `#19` | 2 | Unsound (`Valid` / `Dead`) | Sound (`Unknown`) |
| Track 1 `verified-bitwise` | `#41` (2 witnesses) | 2 | Precision loss (`Unknown`) | Proved `Valid` (shift+cast strengthen) |
| Track 1 `verified-multidim` | `#24`--`#31` + 2 crashes | 10 | Unsound (`Dead`) / crashes (`ec=4`, `ec=125`) | Sound (`Valid`), 0 crashes |
| Track 1 `verified-taint` | `#33`, `#43`--`#47` | 11 | Unsound (`Valid`) | Sound (`Unknown`) |
| Engine hooks + overlaid `verified-taint` | `#34`, `#48` | 12 | Unsound (`Valid`) | Sound (`Unknown`) |
| Non-Eva RTE (`Rte_core`) | `#192`--`#197` | 6 | Missing alarms / false RTE / `Z.Overflow` | Sound alarms, 0 false RTE, 0 crashes |
| Non-Eva ACSL (`AcslTyping_core`) | `#236`--`#240`, `#298` | 7 | Unsound `Valid` / div0 crash / hang | Sound, 0 crashes, cyclic error rejected |
| Non-Eva CIL (`Cil_core`, `CilTransform_core`) | `#199`--`#202`, `#210`, `#211`, `#243`--`#245` | 9 | Erased UB / wrong rounding / wrong CFG | Sound alarms, exact rounding, valid CFG |
| Non-Eva WP/Qed/Why3 (`WpQed`/`WpVc`/`WpRegionWhy3`) | `#162` (`#164`), `#165`, `#221`, `#231`--`#233`, `#235`, `#282` | 8 | Unsound `Valid` / `Z.Overflow` | Sound `Unknown`, 0 crashes |
| v4 Parsing (`Parser_core`) | `#331`--`#341` | 26 | Code deletion / comment injection / crashes | 26/26 sound, 25/25 controls, 0 crashes |
| v4 KernelSpec (`KernelSpec_core`) | `#212`--`#215`, `#222`--`#226` | 11 | Unsound `Valid` / dropped invalid / bad ghost | 11/11 sound, 9/9 controls, 0 crashes |
| v4 WP Backend (`WpBackend_core`) | `#299`--`#310` | 19 | Unsound `Valid` / Why3 clash / JSON crash | 19/19 sound, 14/14 controls, 0 crashes |
| v4 From/PDG/Slicing/Sparecode/Impact/Scope (`FromPdgSlicing_core`) | `#311`--`#330` | 20 | Unsound deps / miscompiled slice / crashes | 20/20 sound, 20/20 controls, 0 crashes |

### Cross-Layer Simultaneous 8-Domain Full-Stack Check (`107/107` Sound)

Running all `107` Eva reproducer and control cases (`88` Track 1 + `16` engine + `3` Track 2 Eva) with all eight verified domains active simultaneously on the 25-core binary produced:

- **0 crashes**, **0 soundness regressions**, **0 tracked cross-layer interactions**, **0 control differences**, and **107/107** sound/expected outcomes.

## Upstream Regression Suites (19 Suites, `2,207` Cases) and 11 Domain Tests

All nineteen upstream suites (`2,207` test cases total: all 11 v3 Eva/RTE/WP suites plus `report`, `pdg`, `slicing`, `sparecode`, `impact`, `scope`, `tests/syntax`, and `tests/spec`) were run on both native and unified Frama-C and compared byte-for-byte on every `.res.log` and `.err.log`:

| Suite | Test cases | Identical to native | Differing | Soundness fixes | Precision | Unexpected |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `plugins/eva/tests/builtins` | 62 | 55 | 7 | 7 | 0 | 0 |
| `plugins/eva/tests/float` | 55 | 52 | 3 | 3 | 0 | 0 |
| `plugins/eva/tests/secure_flow` | 76 | 71 | 5 | 2 | 3 | 0 |
| `plugins/eva/tests/value` | 554 | 534 | 20 | 19 | 1 | 0 |
| `plugins/impact/tests/impact` | 19 | 16 | 3 | 3 | 0 | 0 |
| `plugins/pdg/tests/pdg` | 53 | 50 | 3 | 3 | 0 | 0 |
| `plugins/report/tests/report` | 12 | 10 | 2 | 2 | 0 | 0 |
| `plugins/rte/tests/basic` | 73 | 69 | 4 | 4 | 0 | 0 |
| `plugins/rte/tests/manual` | 14 | 13 | 1 | 1 | 0 | 0 |
| `plugins/scope/tests/scope` | 7 | 7 | 0 | 0 | 0 | 0 |
| `plugins/slicing/tests/slicing` | 219 | 215 | 4 | 4 | 0 | 0 |
| `plugins/sparecode/tests/sparecode` | 33 | 32 | 1 | 1 | 0 | 0 |
| `plugins/wp/tests/wp_acsl` | 105 | 105 | 0 | 0 | 0 | 0 |
| `plugins/wp/tests/wp_bts` | 46 | 46 | 0 | 0 | 0 | 0 |
| `plugins/wp/tests/wp_bytes` | 12 | 12 | 0 | 0 | 0 | 0 |
| `plugins/wp/tests/wp_tip` | 10 | 9 | 1 | 1 | 0 | 0 |
| `plugins/wp/tests/wp_typed` | 64 | 64 | 0 | 0 | 0 | 0 |
| `tests/spec` | 230 | 226 | 4 | 3 | 1 | 0 |
| `tests/syntax` | 563 | 561 | 2 | 1 | 1 | 0 |
| **Total** | **2207** | **2147** | **60** | **54** | **6** | **0** |

- **Exact breakdown of the `60` classified differences (`0` unexpected regressions):**
  - `31` inherited v3 differences (`3` `Offsetmap_core` `#7`, `5` engine taint hooks, `6` standalone Non-Eva `#194`/`#232`/`#300`, `1` cross-layer `#194`, `16` cross-layer `#243`),
  - `2` inherited v3 Non-Eva differences exposed by adding `tests/spec` (`abrupt.0` `#245`, `bts0283.0` `#243`),
  - `4` `Parser_core` differences (`tests/spec/assigns_array.0` benign print order `#340`, `tests/spec/precedence.0` unary `+` preservation `#341`, `tests/syntax/line_number.0` `//@` preservation at exact line `6` `#336`, `tests/syntax/ghost_else_bad.2` exact multi-line span `lines 48-49` on `#336`),
  - `2` `KernelSpec_core` soundness fixes (`plugins/report/tests/report/hyp.{0,1}` dead-hypothesis consolidation `#212`/`#215`),
  - `21` `FromPdgSlicing_core` soundness fixes (`10` across `plugins/eva/tests/{builtins,secure_flow,value}` for `#313`/`#314`/`#315`/`#329`, plus `11` across `impact`, `pdg`, `slicing`, `sparecode` for `#315`/`#318`/`#325`/`#326`/`#327`).
- **Eva suite timing (3 forced runs across all 4 Eva suites):** native median `22.446 s` (`22.592`, `22.446`, `22.432`), unified median `22.984 s` (`22.984`, `22.979`, `23.152`), ratio `1.0240x`.
- **Upstream domain tests (`11/11` exit `0`):**
  - `octagon` (`4/4` exact parity), `gauges` (`1/1` exact parity), `bitwise` (`4/4` exact parity), and `multidim` (`2/2` exit `0`, exact assertion and statement parity).

## 20-Program C99 Corpus (`BENCH_RUNS=5`)

Every program is timed across 5 runs after 1 warm-up with `Gc.quick_stat` counters, assertion/alarm comparisons, and `ORACLE` concrete value containment checks against the four-way gcc/clang ground truth (`96` concrete values per configuration, `768` total unified checks across 8 configurations):

| Comparison | Programs | Median time ratio | Geomean time ratio | Max time ratio | Minor words median | Major words median | Same statuses | Same alarms | Soundness misses (nat / uni) | Unchecked oracles (nat / uni) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: |
| `cvalue` (native vs unified 25-core) | 20 | 1.0258 | 1.0274 | 1.0893 | 1.0653 | 0.9998 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,taint` (native vs unified native `taint`) | 20 | 1.0263 | 1.0275 | 1.0703 | 1.0646 | 0.9986 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,taint` (native vs unified overlaid `verified-taint`) | 20 | 1.0506 | 1.0528 | 1.1351 | 1.0727 | 1.0116 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,octagon` (native vs unified `verified-octagon`) | 20 | 1.0412 | 1.0475 | 1.1156 | 1.0853 | 1.0265 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,gauges` (native vs unified `verified-gauges`) | 20 | 1.0474 | 1.0575 | 1.2302 | 1.0812 | 1.0157 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,bitwise` (native vs unified `verified-bitwise`) | 20 | 1.0648 | 1.0824 | 1.3502 | 1.0965 | 1.0529 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue` vs unified `cvalue,verified-multidim` | 20 | 1.3872 | 1.4277 | 3.0082 | 1.4582 | 1.2056 | 19/20 | 15/20 | 0 / 0 | 0 / 0 |
| Full stack (7-domain native vs 8-domain unified + overlaid) | 20 | 1.5926 | 1.6290 | 2.7975 | 1.7367 | 1.3598 | 19/20 | 16/20 | 0 / 0 | 0 / 0 |

Native `multidim` aborts on recursive corpus programs (`b11`, `b12`, `b13`), so `cvalue,verified-multidim` is timed against native `cvalue` and the full 8-domain verified stack is timed against the 7-domain native stack (all native domains except `multidim`). All `160` unified program-config runs exit `0` with `0` soundness misses and `0` unchecked oracle values (`768/768` contained).

## Reproducing Offline

Package `dropin-integration/` and the `rocq/` directories of all 25 verified cores into `unified_src.tar`, then execute inside an ephemeral `--network=none` container (never `-v` bind mounts on OneDrive):

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work /tmp/uout && cd /tmp/work && tar xf /tmp/src.tar && bash /tmp/work/dropin-integration/unified_patch/run_unified_dropin.sh /tmp/work /tmp/uout'
docker cp unified_src.tar "${cid}:/tmp/src.tar"
docker start -a $cid
docker cp "${cid}:/tmp/uout/unified_dropin_report.json" dropin-integration/reports/unified_dropin_report.json
docker rm -f $cid
```

Host QA gate:

```powershell
$env:PYTHONIOENCODING = "utf-8"
python -m pytest dropin-integration/tests -n 0
python -m ruff check dropin-integration/tests
python -m ruff format --check dropin-integration/tests
python -m mypy dropin-integration/tests
```
