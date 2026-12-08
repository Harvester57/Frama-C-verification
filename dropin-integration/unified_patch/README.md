# Unified Drop-In Integration (Kernel + Engine Hooks + Overlaid Eva Plugins)

This directory composes all three drop-in layers read-only into a single unified Frama-C `35.0~~dev` (`438c6df4c2`) build and validates them end to end offline:

- **Track 2 kernel patch** ([`../kernel_patch/verified-kernel.patch`](../kernel_patch/verified-kernel.patch)): 6 files in `src/kernel/` (`+239/-2`), linking `frama-c.verified_cores` (`Ival_core`, `Fval_core`, `BuiltinsFloat_core`).
- **Engine taint hooks** ([`../engine_patch/verified-engine.patch`](../engine_patch/verified-engine.patch)): 8 files in `plugins/eva/src/` (`+190/-1`), linking `frama-c.verified_engine_cores` (`Taint_core` engine hooks).
- **Track 1 Eva domain plugins** ([`../eva_plugins/build.sh`](../eva_plugins/build.sh)) plus the 9-line taint overlay ([`../engine_patch/verified-taint-overlay.patch`](../engine_patch/verified-taint-overlay.patch), built via [`../engine_patch/build_overlay_plugin.sh`](../engine_patch/build_overlay_plugin.sh)): `verified-sign`, `verified-equality`, `verified-symbolic-locs`, and overlaid `verified-taint`.

All numbers below come directly from [`../reports/unified_dropin_report.json`](../reports/unified_dropin_report.json), produced offline on `framac-dropin-src:local` by [`./run_unified_dropin.sh`](./run_unified_dropin.sh) and [`./unified_report.py`](./unified_report.py). The combined trusted computing base is audited in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).

## Files

| File | Role |
| :--- | :--- |
| [`./run_unified_dropin.sh`](./run_unified_dropin.sh) | Offline end-to-end runner: composition check, native baseline, single unified rebuild, overlaid 4-plugin build, unified verification, and report generation |
| [`./unified_report.py`](./unified_report.py) | Composition verifier, native/unified reproducer replay, cross-layer simultaneous full-stack check, 20-program C99 corpus benchmark, and report builder |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Combined TCB audit covering all 7 verified Rocq cores, 14 patched Frama-C files, 4 domain adapters, and the 9-line overlay |
| [`../reports/unified_dropin_report.json`](../reports/unified_dropin_report.json) | Complete structured JSON report of the offline unified campaign |
| [`../tests/test_unified_dropin.py`](../tests/test_unified_dropin.py) | Host QA tests: patch/library disjointness, report completeness, README consistency, and hygiene |

## Composition and Single Rebuild

- **Strict patch disjointness:** `kernel_patch` (6 files under `src/kernel/`) and `engine_patch` (8 files under `plugins/eva/src/`) have **0 overlapping files** (`14 files changed, 429 insertions(+), 3 deletions(-)`).
- **Zero library collision:** `frama-c.verified_cores` (`src/verified_cores/`) and `frama-c.verified_engine_cores` (`src/verified_engine_cores/`) coexist in one tree without conflict.
- **Single rebuild and install:** `46.062 s` (`dune build @install` + `dune install --release`).
- **Frama-C `35.0~~dev` plugin compatibility:** All four Track 1 adapters (`verified_sign`, `verified_equality`, `verified_symbolic_locs`, and overlaid `verified_taint`) compile cleanly with **0 API deltas**, dynlink together in one `-load-module` invocation, and register `verified-equality`, `verified-sign`, `verified-symbolic-locs`, and `verified-taint`.

## End-to-End Live Defect Verification

Every catalogued live Eva defect across Track 2, Track 1, and Engine Hooks is verified simultaneously on the single unified Frama-C binary with all four overlaid plugins loaded together:

- **Kernel operation probe (`kernel_probe.ml`, `#1`-#4, `#106`):** `5/5` native unsound, `0/5` unified unsound.
- **Track 2 Eva reproducers:** `2/2` live defects fixed (`#4` `k4_backward_cast_inf.c`, `#106` `k106_pow_nan.c`), `#3` not reproduced at Eva level, `0` regressed.
- **Track 1 reproducers (`54` cases: `24` defect, `29` control, `1` not-reproduced):** `54/54` meet expectation, `0` control regressions (`24` of `29` controls decided beyond `cvalue` alone). With the unified engine + overlay, `34-memexec-acsl` and `48-slevel-one-sided` now flip from unsound `Valid` to sound `Unknown`.
- **Engine reproducers (`16` cases: `10` defect, `6` control):** `16/16` meet expectation on unified native `taint` and `16/16` meet expectation on unified overlaid `verified-taint`, with `0` control regressions.
- **Consolidated live defect count:** **19/19** distinct live Eva issues fixed (`#4`, `#106`, `#21`, `#22`, `#117`, `#181`, `#57`, `#58`, `#59`, `#60`, `#61`, `#33`, `#34`, `#43`, `#44`, `#45`, `#46`, `#47`, `#48`) -- note that `../README.md` listed all 19 IDs across its Track 1/Track 2/Engine breakdown while citing a headline total of 18 before `#181` was counted in the sum -- plus `#1`, `#2`, and `#3` verified at the kernel-probe level (`22` distinct issues total).

| Layer | Issues fixed | Witnesses | Native | Unified + overlaid plugins |
| :--- | :--- | ---: | :--- | :--- |
| Track 2 kernel (probe) | `#1`, `#2`, `#3` (op-level) | 3 | 3/3 unsound | 3/3 sound |
| Track 2 kernel (Eva + probe) | `#4`, `#106` | 2 | Unsound (`Valid` / `Dead`) | Sound (`Unknown` / `Valid`) |
| Track 1 `verified-equality` | `#21`, `#22`, `#117`, `#181` | 6 | Unsound (`Invalid` / `Dead`) | Sound (`Unknown` / `Valid`) |
| Track 1 `verified-symbolic-locs` | `#57`, `#58`, `#59`, `#60`, `#61` | 5 | Unsound / crash (`#58`) / missing alarm (`#59`) | Sound, 0 crashes, alarm restored |
| Track 1 `verified-taint` | `#33`, `#43`, `#44`, `#45`, `#46`, `#47` | 11 | Unsound (`Valid`) | Sound (`Unknown`) |
| Engine hooks + overlaid `verified-taint` | `#34`, `#48` | 12 | Unsound (`Valid`) | Sound (`Unknown`) |

### Cross-Layer Simultaneous Full-Stack Check and New Defect [#198](https://github.com/Harvester57/Frama-C-verification/issues/198)

Running all `73` reproducer and control cases (`54` Track 1 + `16` engine + `3` Track 2 Eva) with all four verified domains active simultaneously (`-eva-domains cvalue,verified-sign,verified-equality,verified-symbolic-locs,verified-taint`) produced **0 crashes**, **0 control differences**, and **72/73** identical/sound outcomes, while surfacing **1 cross-layer soundness interaction** on `59-free-dangling` (now tracked in [GitHub issue #198](https://github.com/Harvester57/Frama-C-verification/issues/198)):

- `verified-symbolic-locs` alone fixes `#59` and emits `!\dangling(&t[i])`.
- Enabling `equality` (native or `verified-equality`) at the same time suppresses both `!\dangling(&t[i])` and `!\dangling(&p)`.
- Root cause: upstream Frama-C's `plugins/eva/src/domains/equality/equality_domain.ml` (`coop_eval`, lines 229-246) discards oracle alarms and returns `Alarmset.none`, so `Domain_product`'s alarmset intersection erases `cvalue`'s escaping-address alarms whenever a pointer equality was recorded before `free()` or `leave_scope`. Pure native `frama-c -eva -eva-domains cvalue,equality` emits `0` alarms on both `free()` and stack-escaping reproducers where `cvalue` emits `2`. The read-only Track 1 adapter [`../eva_plugins/verified_equality/verified_equality.ml`](../eva_plugins/verified_equality/verified_equality.ml) (lines 540-553) mirrors that unverified `Alarmset.none` return and is left untouched on this branch per strict isolation rules; fixing it is tracked in [#198](https://github.com/Harvester57/Frama-C-verification/issues/198).

## Upstream Eva Regression Suites (`value`, `float`, `builtins`, `secure_flow`)

All four upstream Eva suites (`747` test cases total) were run on both native and unified Frama-C and compared byte-for-byte on every `.res.log` and `.err.log`:

| Suite | Test cases | Identical to native | Differing | Soundness fixes | Precision | Unexpected |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `plugins/eva/tests/value` | 554 | 553 | 1 | 0 | 1 | 0 |
| `plugins/eva/tests/float` | 55 | 55 | 0 | 0 | 0 | 0 |
| `plugins/eva/tests/builtins` | 62 | 62 | 0 | 0 | 0 | 0 |
| `plugins/eva/tests/secure_flow` | 76 | 72 | 4 | 1 | 3 | 0 |
| **Total** | **747** | **742** | **5** | **1** | **4** | **0** |

- **Exact union of differences (`5` cases):** `secure_flow/malloc3.0` (soundness fix) plus `secure_flow/loop3.0`, `secure_flow/loop4.0`, `secure_flow/loop5.0`, and `value/taint.0` (engine-hook precision).
- **Kernel/float/builtins differences:** `0` (`float`: `55/55` identical, `builtins`: `62/62` identical).
- **Unexpected regressions:** `0`.
- **Timing (3 forced runs across all 4 suites):** native median `22.849 s` (`22.828`, `22.849`, `23.096`), unified median `23.393 s` (`23.812`, `23.393`, `23.327`), ratio `1.0238x`.

## 20-Program C99 Corpus (`BENCH_RUNS=5`)

Every program is timed across 5 runs after 1 warm-up with `Gc.quick_stat` counters, assertion/alarm identity checks, and `ORACLE` concrete value containment checks against the four-way gcc/clang ground truth (`96` concrete values per configuration, `384` total unified checks):

| Comparison | Programs | Median time ratio | Geomean time ratio | Max time ratio | Minor words median | Major words median | Same statuses | Same alarms | Soundness misses (nat / uni) | Unchecked oracles (nat / uni) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: |
| `cvalue` (native vs unified kernel + engine) | 20 | 0.9801 | 0.9821 | 1.0270 | 1.0036 | 1.0015 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,taint` (native vs unified native `taint`) | 20 | 0.9819 | 0.9853 | 1.0584 | 1.0037 | 1.0019 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,taint` (native vs unified overlaid `verified-taint`) | 20 | 0.9913 | 1.0006 | 1.0743 | 1.0095 | 1.0086 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| Full 4-domain stack (native vs unified + overlaid) | 20 | 1.0625 | 1.0920 | 1.4619 | 1.1286 | 1.0508 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |

The native baselines run with `dropin_profile.cmxs` only, while the overlaid unified plugin configurations load `dropin_profile.cmxs`, `dropin_common.cmxs`, and all four overlaid `.cmxs` adapters; the maximum full-stack ratio (`1.4619x`) occurs on `b12_recursive_search`. All 80 unified program-config runs exit `0` with `0` soundness misses and `0` unchecked oracle values.

## Reproducing Offline

Package `dropin-integration/` and the `rocq/` directories of `ival`, `fval`, `builtins-float`, `inout-sign`, `equality`, `taint`, and `symbolic-locs` into `unified_src.tar`, then execute inside an ephemeral `--network=none` container (never `-v` bind mounts on OneDrive):

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work /tmp/uout && cd /tmp/work && tar xf /tmp/src.tar && bash /tmp/work/dropin-integration/unified_patch/run_unified_dropin.sh /tmp/work /tmp/uout'
docker cp unified_src.tar "${cid}:/tmp/src.tar"
docker start -a $cid
docker cp "${cid}:/tmp/uout/unified_dropin_report.json" dropin-integration/reports/unified_dropin_report.json
docker rm -f $cid
```

Host QA gate:

```powershell
pytest dropin-integration/tests
ruff check dropin-integration/tests
ruff format --check dropin-integration/tests
mypy dropin-integration/tests
```
