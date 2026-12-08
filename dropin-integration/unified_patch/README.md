# Unified Drop-In Integration v2 (Kernel + Engine Hooks + 6 Overlaid Eva Plugins)

This directory composes all three drop-in layers read-only into a single unified Frama-C `35.0~~dev` (`438c6df4c2`) build and validates them end to end offline:

- **Track 2 kernel patch** ([`../kernel_patch/verified-kernel.patch`](../kernel_patch/verified-kernel.patch)): 7 files in `src/kernel/` (`+417/-20`), linking `frama-c.verified_cores` (`Ival_core`, `Fval_core`, `BuiltinsFloat_core`, and `Cvalue_core`).
- **Engine taint hooks** ([`../engine_patch/verified-engine.patch`](../engine_patch/verified-engine.patch)): 8 files in `plugins/eva/src/` (`+190/-1`), linking `frama-c.verified_engine_cores` (`Taint_core` engine hooks).
- **Track 1 Eva domain plugins** ([`../eva_plugins/build.sh`](../eva_plugins/build.sh)) plus the 9-line taint overlay ([`../engine_patch/verified-taint-overlay.patch`](../engine_patch/verified-taint-overlay.patch), built via [`../engine_patch/build_overlay_plugin.sh`](../engine_patch/build_overlay_plugin.sh)): `verified-sign`, `verified-equality` (with the verified `#198` `Alarmset.all` fix), `verified-symbolic-locs`, `verified-octagon`, `verified-gauges`, and overlaid `verified-taint`.

All numbers below come directly from [`../reports/unified_dropin_report.json`](../reports/unified_dropin_report.json), produced offline on `framac-dropin-src:local` by [`./run_unified_dropin.sh`](./run_unified_dropin.sh) and [`./unified_report.py`](./unified_report.py). The combined trusted computing base is audited in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).

## Files

| File | Role |
| :--- | :--- |
| [`./run_unified_dropin.sh`](./run_unified_dropin.sh) | Offline end-to-end runner: composition check, native baseline, single unified rebuild, overlaid 6-plugin build, unified verification, upstream octagon/gauges domain checks, and report generation |
| [`./unified_report.py`](./unified_report.py) | Composition verifier, native/unified reproducer replay, cross-layer simultaneous 6-domain full-stack check, upstream domain test comparator, 20-program C99 corpus benchmark, and report builder |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Combined TCB audit covering all 10 verified Rocq cores, 15 patched Frama-C files, 6 domain adapters, and the 9-line overlay |
| [`../reports/unified_dropin_report.json`](../reports/unified_dropin_report.json) | Complete structured JSON report of the offline unified v2 campaign |
| [`../tests/test_unified_dropin.py`](../tests/test_unified_dropin.py) | Host QA tests: patch/library disjointness, report completeness, README consistency, and hygiene |

## Composition and Single Rebuild

- **Strict patch disjointness:** `kernel_patch` (7 files under `src/kernel/`) and `engine_patch` (8 files under `plugins/eva/src/`) have **0 overlapping files** (`15 files changed, 607 insertions(+), 21 deletions(-)`).
- **Zero library collision:** `frama-c.verified_cores` (`src/verified_cores/`) and `frama-c.verified_engine_cores` (`src/verified_engine_cores/`) coexist in one tree without conflict.
- **Single rebuild and install:** `47.62 s` (`dune build @install` + `dune install --release`).
- **Frama-C `35.0~~dev` plugin compatibility:** All six Track 1 adapters (`verified_sign`, `verified_equality`, `verified_symbolic_locs`, `verified_octagon`, `verified_gauges`, and overlaid `verified_taint`) compile cleanly with **0 API deltas**, dynlink together in one `-load-module` invocation, and register `verified-equality`, `verified-gauges`, `verified-octagon`, `verified-sign`, `verified-symbolic-locs`, and `verified-taint`.

## End-to-End Live Defect Verification

Every catalogued live Eva defect across Track 2, Track 1, and Engine Hooks is verified simultaneously on the single unified Frama-C binary with all six overlaid plugins loaded together:

- **Kernel operation probe (`kernel_probe.ml`, `#1`-#4, `#8`, `#38`, `#106`, plus 5 `Cvalue_core` op probes):** `12/12` native unsound, `0/12` unified unsound.
- **Track 2 Eva reproducers:** `2/2` live defects fixed (`#4` `k4_backward_cast_inf.c`, `#106` `k106_pow_nan.c`), `#3` not reproduced at Eva level, `0` regressed.
- **Track 1 reproducers (`70` cases: `31` defect, `38` control, `1` not-reproduced):** `70/70` meet expectation, `0` control regressions (`33` of `38` controls decided beyond `cvalue` alone, including `5/5` in `equality`, `4/4` in `octagon`, `3/3` in `gauges`, `5/5` in `symbolic-locations`, and `16/18` in `taint`). Applying the verified `#198` fix (`Alarmset.all`) eliminates both `#198` reproducers (`198-eq-free`, `198-eq-scope`) and restores `!\dangling(&t[i])` on `59-free-dangling` in the full-stack run.
- **Engine reproducers (`16` cases: `10` defect, `6` control):** `16/16` meet expectation on unified native `taint` and `16/16` meet expectation on unified overlaid `verified-taint`, with `0` control regressions.
- **Consolidated live defect count:** **25/25** distinct live Eva issues fixed (`#4`, `#9`, `#10`, `#18`, `#19`, `#21`, `#22`, `#32`, `#33`, `#34`, `#43`, `#44`, `#45`, `#46`, `#47`, `#48`, `#57`, `#58`, `#59`, `#60`, `#61`, `#106`, `#117`, `#181`, `#198`) -- plus `#1`, `#2`, `#3`, `#8`, and `#38` verified at the kernel-probe level (`30` distinct GitHub issues total), plus 5 additional `Cvalue_core` kernel-probe fixes (`Int_val.forward_comp`, `Ival.cast_int_to_float_inverse`, `Cvalue.V.merge_distinct_bits`, `Cvalue.V.cast_int_to_int`, `Ival.widen`) and the `Octagons_core` `!=` precision improvement (`ctl-eval-ne`).

| Layer | Issues fixed | Witnesses | Native | Unified + overlaid plugins |
| :--- | :--- | ---: | :--- | :--- |
| Track 2 kernel (probe) | `#1`, `#2`, `#3`, `#8`, `#38` + 5 `Cvalue_core` ops | 10 | 10/10 unsound / crash | 10/10 sound, 0 crashes |
| Track 2 kernel (Eva + probe) | `#4`, `#106` | 2 | Unsound (`Valid` / `Dead`) | Sound (`Unknown` / `Valid`) |
| Track 1 `verified-equality` | `#21`, `#22`, `#117`, `#181`, `#198` | 8 | Unsound (`Invalid` / `Dead` / erased `!\dangling`) | Sound (`Unknown` / `Valid` / alarm preserved) |
| Track 1 `verified-symbolic-locs` | `#57`, `#58`, `#59`, `#60`, `#61` | 5 | Unsound / crash (`#58`) / missing alarm (`#59`) | Sound, 0 crashes, alarm restored |
| Track 1 `verified-octagon` | `#9`, `#10`, `#32` (+ `!=` precision) | 3 (+1) | Unsound (`Valid` / `Dead`) | Sound (`Unknown`), `!=` proved `Valid` |
| Track 1 `verified-gauges` | `#18`, `#19` | 2 | Unsound (`Valid` / `Dead`) | Sound (`Unknown`) |
| Track 1 `verified-taint` | `#33`, `#43`, `#44`, `#45`, `#46`, `#47` | 11 | Unsound (`Valid`) | Sound (`Unknown`) |
| Engine hooks + overlaid `verified-taint` | `#34`, `#48` | 12 | Unsound (`Valid`) | Sound (`Unknown`) |

### Cross-Layer Simultaneous Full-Stack Check (`89/89` Sound, `#198` Resolved)

Running all `89` reproducer and control cases (`70` Track 1 + `16` engine + `3` Track 2 Eva) with all six verified domains active simultaneously (`-eva-domains cvalue,verified-sign,verified-equality,verified-symbolic-locs,verified-taint,verified-octagon,verified-gauges`) produced:

- **0 crashes**, **0 soundness regressions**, **0 tracked cross-layer interactions**, **0 control differences**, and **89/89** sound/expected outcomes.
- With [`../../eva-glue-verified/patches/fix_198_and_adapters.patch`](../../eva-glue-verified/patches/fix_198_and_adapters.patch) applied to [`../eva_plugins/verified_equality/verified_equality.ml`](../eva_plugins/verified_equality/verified_equality.ml), `59-free-dangling` now preserves `!\dangling(&t[i])` when `verified-equality` and `verified-symbolic-locs` (and all other verified domains) run together, closing the cross-layer interaction tracked in [GitHub issue #198](https://github.com/Harvester57/Frama-C-verification/issues/198).

## Upstream Eva Regression Suites (`value`, `float`, `builtins`, `secure_flow`) and Domain Tests

All four upstream Eva suites (`747` test cases total) were run on both native and unified Frama-C and compared byte-for-byte on every `.res.log` and `.err.log`:

| Suite | Test cases | Identical to native | Differing | Soundness fixes | Precision | Unexpected |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `plugins/eva/tests/value` | 554 | 553 | 1 | 0 | 1 | 0 |
| `plugins/eva/tests/float` | 55 | 55 | 0 | 0 | 0 | 0 |
| `plugins/eva/tests/builtins` | 62 | 62 | 0 | 0 | 0 | 0 |
| `plugins/eva/tests/secure_flow` | 76 | 72 | 4 | 1 | 3 | 0 |
| **Total** | **747** | **742** | **5** | **1** | **4** | **0** |

- **Exact union of differences (`5` cases):** `secure_flow/malloc3.0` (soundness fix) plus `secure_flow/loop3.0`, `secure_flow/loop4.0`, `secure_flow/loop5.0`, and `value/taint.0` (engine-hook precision).
- **Kernel/`Cvalue_core`/float/builtins differences:** `0` (`float`: `55/55` identical, `builtins`: `62/62` identical; Track 2 kernel standalone achieves `671/671` byte-identical).
- **Unexpected regressions:** `0`.
- **Timing (3 forced runs across all 4 suites):** native median `24.296 s` (`25.891`, `24.296`, `24.243`), unified median `27.311 s` (`29.361`, `27.311`, `23.891`), ratio `1.1241x`.
- **Upstream octagon and gauges domain tests (`5/5` exact match, exit `0`):**
  - `octagons.c`: `11/11` alarms, `254/254` statements reached (native vs `verified-octagon`);
  - `octagons-pointers-simple.c`: `12/12` alarms, `38/38` statements reached;
  - `octagons-pointers-intermediate.c`: `15/15` alarms, `36/36` statements reached;
  - `octagons-pointers.c`: `18/18` alarms, `38/38` statements reached;
  - `gauges.c`: `17/17` alarms, `407/407` statements reached (native vs `verified-gauges`).

## 20-Program C99 Corpus (`BENCH_RUNS=5`)

Every program is timed across 5 runs after 1 warm-up with `Gc.quick_stat` counters, assertion/alarm identity checks, and `ORACLE` concrete value containment checks against the four-way gcc/clang ground truth (`96` concrete values per configuration, `576` total unified checks):

| Comparison | Programs | Median time ratio | Geomean time ratio | Max time ratio | Minor words median | Major words median | Same statuses | Same alarms | Soundness misses (nat / uni) | Unchecked oracles (nat / uni) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: |
| `cvalue` (native vs unified kernel + engine) | 20 | 1.0185 | 0.9589 | 1.3781 | 1.0055 | 1.0004 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,taint` (native vs unified native `taint`) | 20 | 0.9688 | 0.9487 | 1.1973 | 1.0093 | 1.0023 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,taint` (native vs unified overlaid `verified-taint`) | 20 | 1.0014 | 0.9658 | 1.1629 | 1.0150 | 1.0120 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,octagon` (native vs unified `verified-octagon`) | 20 | 1.0318 | 0.9773 | 1.3705 | 1.0312 | 1.0223 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,gauges` (native vs unified `verified-gauges`) | 20 | 1.0091 | 0.9974 | 1.9001 | 1.0205 | 1.0187 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| Full 6-domain stack (native vs unified + overlaid) | 20 | 1.0954 | 1.1342 | 2.0692 | 1.1762 | 1.0705 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |

The native baselines run with `dropin_profile.cmxs` only, while the overlaid unified plugin configurations load `dropin_profile.cmxs`, `dropin_common.cmxs`, and all six overlaid `.cmxs` adapters; the maximum full-stack ratio (`2.0692x`) occurs on `b12_recursive_search`. All 120 unified program-config runs exit `0` with `0` soundness misses and `0` unchecked oracle values.

## Reproducing Offline

Package `dropin-integration/` and the `rocq/` directories of `ival`, `fval`, `builtins-float`, `cvalue`, `inout-sign`, `equality`, `taint`, `symbolic-locs`, `octagons`, and `gauges` into `unified_src.tar`, then execute inside an ephemeral `--network=none` container (never `-v` bind mounts on OneDrive):

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work /tmp/uout && cd /tmp/work && tar xf /tmp/src.tar && bash /tmp/work/dropin-integration/unified_patch/run_unified_dropin.sh /tmp/work /tmp/uout'
docker cp unified_src.tar "${cid}:/tmp/src.tar"
docker start -a $cid
docker cp "${cid}:/tmp/uout/unified_dropin_report.json" dropin-integration/reports/unified_dropin_report.json
docker rm -f $cid
```

Host QA gate:

```powershell
pytest dropin-integration/tests -n 0
ruff check dropin-integration/tests
ruff format --check dropin-integration/tests
mypy dropin-integration/tests
```
