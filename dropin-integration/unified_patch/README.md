# Unified Drop-In Integration v3 (Kernel + Engine Hooks + Non-Eva Subsystems + 8 Overlaid Eva Plugins)

This directory composes all four drop-in layers read-only into a single unified Frama-C `35.0~~dev` (`438c6df4c2`) build and validates them end to end offline:

- **Track 2 kernel patch** ([`../kernel_patch/verified-kernel.patch`](../kernel_patch/verified-kernel.patch)): 13 files in `src/kernel/` (`+574/-32`), linking `frama-c.verified_cores` (`Ival_core`, `Fval_core`, `BuiltinsFloat_core`, `Cvalue_core`, `Offsetmap_core`, and `Model_core`).
- **Engine taint hooks** ([`../engine_patch/verified-engine.patch`](../engine_patch/verified-engine.patch)): 8 files in `plugins/eva/src/` (`+190/-1`), linking `frama-c.verified_engine_cores` (`Taint_core` engine hooks).
- **Non-Eva verified subsystem patch** ([`../non_eva_patch/verified-non-eva.patch`](../non_eva_patch/verified-non-eva.patch)): 23 files across `src/lib/`, `src/kernel/`, `plugins/rte/`, and `plugins/wp/` (`+394/-95`), linking `frama-c.verified_non_eva_cores` (`Rte_core`, `AcslTyping_core`, `Cil_core`, `CilTransform_core`, `WpQed_core`, `WpVc_core`, and `WpRegionWhy3_core`).
- **Track 1 Eva domain plugins** ([`../eva_plugins/build.sh`](../eva_plugins/build.sh)) plus the 9-line taint overlay ([`../engine_patch/verified-taint-overlay.patch`](../engine_patch/verified-taint-overlay.patch), built via [`../engine_patch/build_overlay_plugin.sh`](../engine_patch/build_overlay_plugin.sh)): `verified-sign`, `verified-equality`, `verified-symbolic-locs`, `verified-octagon`, `verified-gauges`, `verified-bitwise`, `verified-multidim`, and overlaid `verified-taint`.

All numbers below come directly from [`../reports/unified_dropin_report.json`](../reports/unified_dropin_report.json), produced offline on `framac-dropin-src:local` by [`./run_unified_dropin.sh`](./run_unified_dropin.sh) and [`./unified_report.py`](./unified_report.py). The combined trusted computing base is audited in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).

## Files

| File | Role |
| :--- | :--- |
| [`./run_unified_dropin.sh`](./run_unified_dropin.sh) | Offline end-to-end runner: 3-way composition check, native baseline, single unified rebuild, overlaid 8-plugin build, unified Eva + Non-Eva verification, upstream domain checks, 11 `ptests` suites, and report generation |
| [`./unified_report.py`](./unified_report.py) | 3-way composition verifier, native/unified reproducer replay, simultaneous 8-domain full-stack check, upstream domain test comparator, 20-program C99 corpus benchmark, and report builder |
| [`./ptests_classification.json`](./ptests_classification.json) | Explicit cross-layer classification for upstream Eva `ptests` affected by `#194` (`alarms.ml`) and `#243` (`cabs2cil.ml` `tmp` materialization) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Combined TCB audit covering all 21 verified Rocq cores (`3,834` theorems), 44 disjoint patched Frama-C files, 8 domain adapters, and the 9-line overlay |
| [`../reports/unified_dropin_report.json`](../reports/unified_dropin_report.json) | Complete structured JSON report of the offline unified v3 campaign |
| [`../tests/test_unified_dropin.py`](../tests/test_unified_dropin.py) | Host QA tests: 3-way patch/library disjointness, report completeness, README consistency, and hygiene |

## Composition and Single Rebuild

- **Strict 3-way patch disjointness:** `kernel_patch` (13 files under `src/kernel/`), `engine_patch` (8 files under `plugins/eva/src/`), and `non_eva_patch` (23 files across `src/lib/`, `src/kernel/`, `plugins/rte/`, and `plugins/wp/`) have **0 overlapping files** (`44` disjoint upstream files total, `+1,158/-128` lines).
- **Zero library collision:** `frama-c.verified_cores` (`src/verified_cores/`), `frama-c.verified_engine_cores` (`src/verified_engine_cores/`), and `frama-c.verified_non_eva_cores` (`src/verified_non_eva_cores/`, re-exported via `src/lib/dune`) coexist in one tree without conflict.
- **Single rebuild and install:** `47.574 s` (`dune build @install` + `dune install --release`).
- **Frama-C `35.0~~dev` plugin compatibility:** All eight Track 1 adapters (`verified_sign`, `verified_equality`, `verified_symbolic_locs`, `verified_octagon`, `verified_gauges`, `verified_bitwise`, `verified_multidim`, and overlaid `verified_taint`) compile cleanly with **0 API deltas**, dynlink together in one `-load-module` invocation, and register `verified-bitwise`, `verified-equality`, `verified-gauges`, `verified-multidim`, `verified-octagon`, `verified-sign`, `verified-symbolic-locs`, and `verified-taint`.

## End-to-End Live Defect Verification

Every catalogued live defect across Track 2 kernel, Track 1 Eva plugins, Engine hooks, and Non-Eva subsystems is verified on the single unified Frama-C binary:

- **Kernel operation probe (`kernel_probe.ml`, `#1`--`#8`, `#12`--`#17`, `#38`, `#106`, plus 7 `Cvalue_core`/`Offsetmap_core`/`Model_core` probes):** `23/23` native unsound, `0/23` unified unsound.
- **Track 2 Eva reproducers:** `2/2` live defects fixed (`#4` `k4_backward_cast_inf.c`, `#106` `k106_pow_nan.c`), `#3` not reproduced at Eva level, `0` regressed.
- **Track 1 reproducers (`88` cases across 8 domains: `43` defect, `44` control, `1` not-reproduced):** `88/88` meet expectation, `0` control regressions (including `3/3` `bitwise` controls and `3/3` `multidim` controls deciding beyond `cvalue` alone, plus `2` unnumbered native `multidim` crashes eliminated).
- **Engine reproducers (`16` cases: `10` defect, `6` control):** `16/16` meet expectation on unified native `taint` and `16/16` meet expectation on unified overlaid `verified-taint`, with `0` control regressions.
- **Non-Eva reproducers on the unified binary (`34` cases: `30` defect, `4` control):** `29/29` targeted issues fixed (`#162`, `#165`, `#192`--`#197`, `#199`--`#202`, `#210`, `#211`, `#221`, `#231`--`#233`, `#235`--`#240`, `#243`--`#245`, `#282`, `#298`, plus `#164` axiom guard in `cfloat.mlw`), `0` unsound on unified, `0` control regressions.
- **Consolidated live defect count:** **34/34** distinct live Eva issues fixed (`#4`, `#9`, `#10`, `#18`, `#19`, `#21`, `#22`, `#24`--`#34`, `#41`, `#43`--`#48`, `#57`--`#61`, `#106`, `#117`, `#181`, `#198`), plus **14** kernel-probe-only issues (`#1`--`#3`, `#5`--`#8`, `#12`--`#17`, `#38`), plus **29/29** live Non-Eva issues = **77** distinct GitHub issues fixed end to end in one binary (plus `7` unnumbered kernel op/crash probes and `2` unnumbered `multidim` crashes).

| Layer | Issues fixed | Witnesses | Native | Unified + 8 overlaid plugins |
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

### Cross-Layer Simultaneous 8-Domain Full-Stack Check (`107/107` Sound)

Running all `107` Eva reproducer and control cases (`88` Track 1 + `16` engine + `3` Track 2 Eva) with all eight verified domains active simultaneously (`-eva-domains cvalue,verified-sign,verified-equality,verified-symbolic-locs,verified-taint,verified-octagon,verified-gauges,verified-bitwise,verified-multidim`) produced:

- **0 crashes**, **0 soundness regressions**, **0 tracked cross-layer interactions**, **0 control differences**, and **107/107** sound/expected outcomes.

## Upstream Regression Suites (11 Eva + RTE + WP Suites, `1,071` Cases) and 11 Domain Tests

All eleven upstream suites (`1,071` test cases total) were run on both native and unified Frama-C and compared byte-for-byte on every `.res.log` and `.err.log`:

| Suite | Test cases | Identical to native | Differing | Soundness fixes | Precision | Unexpected |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `plugins/eva/tests/value` | 554 | 542 | 12 | 11 | 1 | 0 |
| `plugins/eva/tests/float` | 55 | 52 | 3 | 3 | 0 | 0 |
| `plugins/eva/tests/builtins` | 62 | 56 | 6 | 6 | 0 | 0 |
| `plugins/eva/tests/secure_flow` | 76 | 72 | 4 | 1 | 3 | 0 |
| `plugins/rte/tests/basic` | 73 | 69 | 4 | 4 | 0 | 0 |
| `plugins/rte/tests/manual` | 14 | 13 | 1 | 1 | 0 | 0 |
| `plugins/wp/tests/wp_acsl` | 105 | 105 | 0 | 0 | 0 | 0 |
| `plugins/wp/tests/wp_bts` | 46 | 46 | 0 | 0 | 0 | 0 |
| `plugins/wp/tests/wp_bytes` | 12 | 12 | 0 | 0 | 0 | 0 |
| `plugins/wp/tests/wp_tip` | 10 | 9 | 1 | 1 | 0 | 0 |
| `plugins/wp/tests/wp_typed` | 64 | 64 | 0 | 0 | 0 | 0 |
| **Total** | **1071** | **1040** | **31** | **27** | **4** | **0** |

- **Exact breakdown of the `31` classified differences (`0` unexpected regressions):**
  - `3` Track 2 kernel `Offsetmap_core` `#7` soundness fixes (`value/offsetmap.{0,1,2}`),
  - `5` Engine taint-hook differences (`secure_flow/malloc3.0` soundness fix + `secure_flow/loop{3,4,5}.0` and `value/taint.0` precision),
  - `6` standalone Non-Eva soundness fixes (`rte/basic/{addsub,addsub_typedef,minus,float_to_int}.0`, `rte/manual/float.0`, `wp/wp_tip/split.0`),
  - `1` cross-layer `#194` `alarms.ml` soundness fix on Eva (`value/overflow_cast_float_int.0`),
  - `16` cross-layer `#243` `cabs2cil.ml` conditional-assignment `tresult` temporary materializations (`builtins/{memchr,memset,strchr,strlen,strnlen2,wcslen}.0`, `float/{const,conv,div}.0`, `value/{alias.5,cast.0,deep_conditionals.0,local.0,ptr_relation.1,ptr_relation.2,small_conditionals.0}` -- verified byte-for-byte to change only `[inout] Out (internal)` `tmp` lists with `0` alarm, value, or assertion changes).
- **Eva suite timing (3 forced runs across all 4 Eva suites):** native median `25.561 s` (`25.561`, `34.275`, `23.733`), unified median `23.195 s` (`23.364`, `23.195`, `23.165`), ratio `0.9074x`.
- **Upstream domain tests (`11/11` exit `0`):**
  - `octagon` (`4/4` exact parity): `octagons.c` (`11/11` alarms, `254/255` stmts), `octagons-pointers-simple.c` (`12/12`, `38/38`), `octagons-pointers-intermediate.c` (`15/15`, `36/36`), `octagons-pointers.c` (`18/18`, `38/38`);
  - `gauges` (`1/1` exact parity): `gauges.c` (`17/17` alarms, `407/413` stmts);
  - `bitwise` (`4/4` exact parity): `bitwise.i` (`0/0` alarms, `128/133` stmts), `bitwise_float.c` (`0/0`, `4/4`), `bitwise_pointer.i` (`4/4`, `8/8`), `bitwise_reduction.i` (`3/3`, `20/20`);
  - `multidim` (`2/2` exit `0`, `2/2` exact assertion and statement parity): `multidim.c` (`0/0` alarms, `137/139` stmts) and `multidim-relations.c` (`24/24` stmts, `2` vs `1` alarms -- sound over-approximation of `SAny` pointer bases).

## 20-Program C99 Corpus (`BENCH_RUNS=5`)

Every program is timed across 5 runs after 1 warm-up with `Gc.quick_stat` counters, assertion/alarm comparisons, and `ORACLE` concrete value containment checks against the four-way gcc/clang ground truth (`96` concrete values per configuration, `768` total unified checks across 8 configurations):

| Comparison | Programs | Median time ratio | Geomean time ratio | Max time ratio | Minor words median | Major words median | Same statuses | Same alarms | Soundness misses (nat / uni) | Unchecked oracles (nat / uni) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: |
| `cvalue` (native vs unified kernel + engine + non-Eva) | 20 | 0.9949 | 0.9917 | 1.0939 | 1.0089 | 1.0008 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,taint` (native vs unified native `taint`) | 20 | 0.9980 | 0.9999 | 1.1056 | 1.0096 | 1.0015 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,taint` (native vs unified overlaid `verified-taint`) | 20 | 1.0246 | 1.0206 | 1.1428 | 1.0157 | 1.0127 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,octagon` (native vs unified `verified-octagon`) | 20 | 1.0097 | 1.0031 | 1.1088 | 1.0318 | 1.0230 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,gauges` (native vs unified `verified-gauges`) | 20 | 1.0288 | 1.0258 | 1.1856 | 1.0229 | 1.0182 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue,bitwise` (native vs unified `verified-bitwise`) | 20 | 1.0324 | 1.0443 | 1.2988 | 1.0403 | 1.0506 | 20/20 | 20/20 | 0 / 0 | 0 / 0 |
| `cvalue` vs unified `cvalue,verified-multidim` | 20 | 1.3333 | 1.3780 | 2.9406 | 1.4007 | 1.2014 | 19/20 | 15/20 | 0 / 0 | 0 / 0 |
| Full stack (7-domain native vs 8-domain unified + overlaid) | 20 | 1.5499 | 1.5673 | 2.7684 | 1.6879 | 1.3645 | 19/20 | 16/20 | 0 / 0 | 0 / 0 |

Native `multidim` aborts on recursive corpus programs (`b11`, `b12`, `b13`), so `cvalue,verified-multidim` is timed against native `cvalue` and the full 8-domain verified stack is timed against the 7-domain native stack (all native domains except `multidim`). All `160` unified program-config runs exit `0` with `0` soundness misses and `0` unchecked oracle values (`768/768` contained).

## Reproducing Offline

Package `dropin-integration/` and the `rocq/` directories of all 21 verified cores into `unified_src.tar`, then execute inside an ephemeral `--network=none` container (never `-v` bind mounts on OneDrive):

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
