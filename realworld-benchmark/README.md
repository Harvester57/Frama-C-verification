# Real-World C Benchmark Campaign: Vanilla Frama-C 35.0~~dev vs. `frama-c-verified` (Unified v5 + Stage B/C)

This directory contains a reproducible, strictly offline head-to-head benchmark campaign comparing unpatched **vanilla Frama-C `35.0~~dev` (`e9c3c961da`)** against **`frama-c-verified` (`3239f88e20`, Unified Drop-in v5 + Stage B/C `Hptmap_core` across 6/8 built-in verified Eva domains, 28 Rocq-verified cores)** across **19 real-world open-source C codebases** spanning **440 LoC to 52,650 LoC** (**270,260 raw LoC**, **76,024 preprocessed CIL statements**, **2,802 functions**).

The checked-in **Unified Drop-in v4 baseline** ([`./reports/realworld_bench_report.json`](./reports/realworld_bench_report.json), `438c6df4c2` vs. v4 25 cores + 8 non-`Hptmap_core` overlaid plugins) is preserved intact alongside the new **Unified v5 + Stage B/C dataset** ([`./reports/realworld_bench_v5_stagec_report.json`](./reports/realworld_bench_v5_stagec_report.json)) for exact before-vs-after evaluation. Both campaigns were produced strictly offline (`--network=none`) inside [`./Dockerfile.corpus`](./Dockerfile.corpus) (`framac-realworld-corpus:local`, OCaml 5.5.2, Zarith 1.14, Alt-Ergo 2.6.4, 32 x86-64 CPUs, 35 GiB RAM) by [`./run_realworld_bench.sh`](./run_realworld_bench.sh) and [`./analyze_bench.py`](./analyze_bench.py).

- Detailed Axis 1 soundness & alarm-delta triage (`0` soundness regressions): [`./SOUNDNESS_TRIAGE.md`](./SOUNDNESS_TRIAGE.md)
- Detailed Axis 3 5k-50k+ LoC scaling curves, v4 -> v5+Stage B/C deltas & remaining hotspot backlog: [`./SCALING_PROFILE.md`](./SCALING_PROFILE.md)
- Pinned corpus manifest & SHA-256 provenance: [`./corpus_manifest.json`](./corpus_manifest.json)
- Driver harnesses & deterministic SQLite slicer: [`./harnesses/`](./harnesses/)
- Host QA test suite: [`./tests/test_realworld_bench.py`](./tests/test_realworld_bench.py)

## Executive Summary Across All Three Axes (Unified v5 + Stage B/C vs. v4 Baseline)

1. **Axis 1 (Soundness Impact — Zero Soundness Regressions Across All 19 Targets):**
   - **Both v4 `verified_bitwise.ml` adapter regressions are 100% resolved** (`Shiftlt` unwrapped-vs-wrapped narrowing and `Ival.is_float Ival.zero = true`):
     - `mbedtls_core`: `full-domains-eva` and `full-domains-eva-no-multidim` restored from `-1,746` reached statements / `-69` and `-114` lost alarms (`NON TERMINATING FUNCTION`) to **`0` statement delta and `0` alarm delta** (`1` live `#214` soundness fix on `stdlib.h:627:free`).
     - `musl_math`: restored from `-488` reached statements / `-10` and `-9` lost alarms to **`0` statement delta and `+2` conservative alarms** (`__rem_pio2.c:175`, `__rem_pio2_large.c:302`) alongside the `7` `#194` IEEE-754 predicate upgrades.
     - `freertos_kernel`: `+11` spurious alarms on `event_groups.c:637` eliminated (`0` alarm delta).
     - `oscs_papabench`: `+55` spurious `!\is_NaN` alarms eliminated (`+56` -> `+6` conservative `#57` `verified-symbolic-locs` alarms).
   - **All live real-world soundness fixes from Unified v4/v5 continue to fire with `0` soundness regressions** across all `57` completing `(target, profile)` pairs (`34` soundness-direction pairs, `919` raw property flips; `19` reverse-direction pairs, `632` raw property flips — 100% accounted for by `#194` IEEE-754 predicate rewrites, `#243` `tmp_N` materialization/renumbering, and `2` verified `tweetnacl` Poly1305 initialization proofs):
     - `Rte_core` **`#192`**: **229 restored `float_to_int` checks** on typedef'd integer casts across 9 real codebases (`oscs_microstrain`: +154, `oscs_papabench`: +21, `oscs_libspng`: +20, `oscs_chrony`: +14, `musl_math`: +6, `oscs_mini_gmp`: +6, `oscs_khash`: +4, `oscs_genann`: +2, `sqlite_core_50k`: +2).
     - `Rte_core` **`#194`**: upgraded `float_to_int` bounds to exact IEEE-754 predicates across 6 real codebases (`musl_math`, `oscs_chrony`, `oscs_microstrain`, `oscs_papabench`, `sqlite_core_50k`, `oscs_libspng`).
     - `KernelSpec_core` **`#214` / `#212`**: live `Valid -> Unknown` soundness fix on `mbedtls_core` (`stdlib.h:627:free` across all 4 profiles) and `6` live `Valid -> Partially proven` consolidations on `musl_string` WP.
     - `SymbolicLocs_core` **`#59`** (`oscs_libspng`, +2 alarms) and `EvaGlue_core` **`#198`** (`oscs_libyaml`, +9 alarms in both `full-domains-eva` and `full-domains-eva-no-multidim`; `sqlite_core_50k`, +6 alarms).
     - **WP + PDG (`wp-and-slicing`, 8/8 valid targets):** `53/70` WP VCs proved identically (`0` VC regressions, `8/8` PDGs computed identically).
     - See [`./SOUNDNESS_TRIAGE.md`](./SOUNDNESS_TRIAGE.md) for the complete 100% per-pair classification table.

2. **Axis 2 (Stability Impact — OOM Eliminated, 3 Fewer Failures):**
   - **Core stack (`core-eva-rte` 19/19, `wp-and-slicing` 8/8 valid targets):** `0` crashes, `0` hangs, `0` new exceptions (`3` identical `both_failed` `wp-and-slicing` exits on `musl_math`, `oscs_mini_gmp`, and `oscs_x509_parser` match vanilla).
   - **Multi-domain Eva (`full-domains-eva` & `full-domains-eva-no-multidim`):** verified failures dropped from **`11` (`1` OOM + `10` timeouts)** in v4 to **`8` (`0` OOMs + `8` timeouts)** in Unified v5 + Stage B/C:
     - **`oscs_microstrain` (`full-domains-eva-no-multidim`) OOM ELIMINATED:** previously `SIGKILL` (`exit 137`) at **`32,789.29 MiB`** RSS in v4; now completes cleanly (`exit 0`) in **`53.9232s`** (`1.2919x` wall) at **`569.03 MiB`** peak RSS (`1.2861x` RSS, **`57.6x`** peak memory reduction, `+2` sound `pointer_alignment` alarms).
     - **`oscs_genann` (`full-domains-eva`) timeout ELIMINATED:** `Timeout` (`>300s`) -> **`13.5455s`** (`2.8271x` wall, `219.38 MiB`, `1.1183x` RSS).
     - **`oscs_libyaml` (`full-domains-eva`) timeout ELIMINATED:** `Timeout` (`>300s`) -> **`88.7124s`** (`4.1463x` wall, `426.77 MiB`, `1.1737x` RSS).
     - **Remaining `8` timeouts (`0` OOMs):** `6` in `full-domains-eva` (`oscs_chrony`, `oscs_jsmn`, `oscs_libspng`, `oscs_microstrain`, `oscs_miniz`, `oscs_x509_parser`) and `2` in `full-domains-eva-no-multidim` (`oscs_miniz`, `oscs_x509_parser`).

3. **Axis 3 (Performance & Memory Footprint — Stage B/C `Hptmap_core` Transformation):**
   - **Standalone per-domain ablation (32 paired runs across 4 scaling targets):**
     - `verified-multidim` (Stage B): **`24.3402x -> 1.1446x`** median wall (**`21.3x`** overhead drop), **`4.8906x -> 1.0482x`** median RSS, **`18.0008x -> 0.9953x`** median major words (below native!).
     - `verified-bitwise` (Stage B): **`1.3990x -> 1.0036x`** median wall, **`2.4836x -> 1.0660x`** median RSS, **`3.4809x -> 1.0189x`** median major words.
     - `verified-equality` (Stage B): **`1.2580x -> 1.1949x`** median wall (`3.7757x -> 2.4951x` max on `oscs_libspng`), **`1.3222x -> 1.1069x`** RSS, **`1.7501x -> 1.0704x`** major words (now the #1 remaining standalone hotspot).
     - Stage C domains: `verified-octagon` **`1.0794x -> 1.0342x`** (`1.2546x -> 1.0164x` major words), `verified-gauges` **`1.0831x -> 1.0131x`** (`1.0770x -> 1.0193x` major words), `verified-sign` **`1.0933x -> 1.0400x`** (`1.1170x -> 1.0199x` major words).
   - **Multi-domain & 50k+ LoC scaling:**
     - `full-domains-eva-no-multidim` (`17/19` completing): median wall **`2.0031x -> 1.3471x`**, median RSS **`1.9199x -> 1.1392x`** (max **`7.5578x -> 1.2861x`**), median major words **`6.8868x -> 1.3429x`**.
     - `full-domains-eva` (`13/19` completing): median wall **`5.1286x -> 1.9549x`**, median RSS **`1.7271x -> 1.1183x`** (max **`20.7100x -> 1.2386x`**), median major words **`2.8889x -> 1.1674x`**.
     - **`sqlite_core_50k` (`52,650` LoC, `full-domains-eva`):** **`179.2716s` (`31.7672x`) / `5,103.15 MiB` (`20.7100x` RSS) -> `11.4968s` (`2.0905x`) / `302.95 MiB` (`1.2386x` RSS)** — **`15.6x` faster** and **`16.8x` lower peak RSS**!
     - **`core-eva-rte` (`19/19`) & `wp-and-slicing` (`8/8`):** deterministic allocation overhead remains flat across all 4 LoC buckets (`core-eva-rte`: `1.0370x` minor words, `1.0177x` major words, `1.0638x` RSS, `0.9595x` median wall; `wp-and-slicing`: `1.0261x` minor words, `1.0368x` major words, `1.0627x` RSS, `0.9682x` median wall; see [`./SCALING_PROFILE.md`](./SCALING_PROFILE.md) for host-load notes on vanilla phase wall times).

## Pinned Real-World C Corpus (19 Targets, 270,260 Raw LoC)

| Target | Family | Bucket | Raw LoC | CIL Stmts | Functions | Globals | Features |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| `oscs_2048` | OSCS | `<5k` | 440 | 399 | 18 | 5 | integers, arrays, loops |
| `oscs_khash` | OSCS | `<5k` | 650 | 205 | 7 | 1 | pointers, bitwise, alloc |
| `musl_string` | musl 1.2.5 | `<5k` | 795 | 540 | 24 | 0 | pointers, bitwise, strings, ACSL |
| `oscs_jsmn` | OSCS | `<5k` | 1,016 | 1,220 | 26 | 2 | pointers, arrays, strings |
| `tweetnacl_crypto` | TweetNaCl | `<5k` | 1,168 | 1,114 | 65 | 15 | crypto, bitwise, pointers, ACSL |
| `oscs_qlz` | OSCS | `<5k` | 1,168 | 369 | 20 | 1 | bitwise, pointers, arrays |
| `oscs_genann` | OSCS | `<5k` | 1,186 | 1,052 | 25 | 6 | IEEE-754 floats, arrays |
| `musl_math` | musl 1.2.5 | `<5k` | 3,090 | 1,808 | 66 | 34 | IEEE-754 floats, subnormals, NaN, ACSL |
| `oscs_libspng` | OSCS | `<5k` | 4,455 | 3,779 | 94 | 22 | integers, pointers, bitwise, PNG |
| `oscs_x509_parser` | OSCS | `5k-15k` | 9,457 | 3,125 | 99 | 190 | ACSL, pointers, ASN.1, WP |
| `oscs_miniz` | OSCS | `5k-15k` | 10,846 | 4,081 | 64 | 20 | bitwise, DEFLATE, pointers |
| `oscs_mini_gmp` | OSCS | `5k-15k` | 11,706 | 3,876 | 257 | 8 | multi-precision ints, pointers |
| `oscs_papabench` | OSCS | `5k-15k` | 12,250 | 3,908 | 84 | 181 | UAV floats, volatile, globals |
| `oscs_libyaml` | OSCS | `15k-30k` | 16,983 | 16,592 | 199 | 3 | YAML parser, pointers, alloc |
| `mbedtls_core` | Mbed TLS 3.6.2 | `15k-30k` | 22,049 | 5,604 | 301 | 40 | AES, SHA, ChaChaPoly, MPI, ASN.1, ACSL |
| `freertos_kernel` | FreeRTOS V11.1.0 | `15k-30k` | 29,830 | 2,960 | 175 | 46 | lists, queues, tasks, timers, volatile, ACSL |
| `oscs_chrony` | OSCS | `30k-50k+` | 39,501 | 8,291 | 474 | 241 | NTP floats, structs, pointers |
| `oscs_microstrain` | OSCS | `30k-50k+` | 51,020 | 4,939 | 204 | 21 | IMU/GNSS floats, packed structs, bitwise |
| `sqlite_core_50k` | SQLite 3.47.2 | `30k-50k+` | 52,650 | 12,162 | 600 | 51 | printf, UTF-8, tokenize, hash, btree, bitvec |
| **Total** | **5 families** | **4 buckets** | **270,260** | **76,024** | **2,802** | **887** | |

## Headline Results by Analysis Profile: v4 Baseline vs. Unified v5 + Stage B/C

| Profile | Completed (v4 -> v5+B/C) | Verified Fails (v4 -> v5+B/C) | Wall Ratio Median (v4 -> v5+B/C) | Wall Ratio Geomean (v4 -> v5+B/C) | Wall Min / Max (v5+B/C) | Peak RSS Median / Max (v5+B/C; v4 Med) | Minor Words Med (v4 -> v5+B/C) | Major Words Med (v4 -> v5+B/C) |
| :--- | :---: | :---: | :---: | :---: | :--- | :--- | :---: | :---: |
| `core-eva-rte` | 19/19 -> **19/19** | 0 -> **0** | 1.0445x -> **0.9595x** | 1.0447x -> **0.7350x** | 0.2527x / 1.1064x | **1.0638x** / 1.1100x (v4: 1.0244x) | 1.0356x -> **1.0370x** | 0.9998x -> **1.0177x** |
| `wp-and-slicing` | 8/11 -> **8/11** | 3 -> **3** | 1.0193x -> **0.9682x** | 1.0227x -> **0.8259x** | 0.5193x / 1.0936x | **1.0627x** / 1.0776x (v4: 1.0277x) | 1.0249x -> **1.0261x** | 1.0042x -> **1.0368x** |
| `full-domains-eva-no-multidim` | 16/19 -> **17/19** | 3 -> **2** | 2.0031x -> **1.3471x** | 2.0006x -> **1.2660x** | 0.4341x / 2.1469x | **1.1392x** / 1.2861x (v4: 1.9199x) | 2.3201x -> **1.3295x** | 6.8868x -> **1.3429x** |
| `full-domains-eva` | 11/19 -> **13/19** | 8 -> **6** | 5.1286x -> **1.9549x** | 5.7991x -> **1.7471x** | 0.2962x / 9.9174x | **1.1183x** / 1.2386x (v4: 1.7271x) | 3.8282x -> **1.4391x** | 2.8889x -> **1.1674x** |

## Spotlight Before-vs-After Deltas (Key v4 Bottleneck Targets)

| Target | Profile | v4 Verified Result | v5 + Stage B/C Verified Result | Delta / Analysis |
| :--- | :--- | :--- | :--- | :--- |
| `oscs_microstrain` | `full-domains-eva-no-multidim` | **`SIGKILL` (`137`), `32,789.29 MiB` OOM** | **`exit 0`, `53.9232s` (`1.2919x`), `569.03 MiB` (`1.2861x` RSS)** | **OOM eliminated (`57.6x` lower peak RSS)** via Stage B `BitwiseOffsm_core` + `Equality_core` `Hptmap_core` migration (`1.3691x` major words, `+2` sound alarms) |
| `oscs_microstrain` | `full-domains-eva` | `Timeout` (`124`, `>600s`) | `Timeout` (`124`, `>600s`) | `full-domains-eva-no-multidim` finishes in `53.92s`, confirming remaining `>600s` timeout is 8-domain Product + `verified-multidim` cross-reduction amplification |
| `sqlite_core_50k` | `full-domains-eva` | `179.2716s` (`31.7672x`), `5,103.15 MiB` (`20.7100x` RSS) | **`11.4968s` (`2.0905x`), `302.95 MiB` (`1.2386x` RSS)** | **`15.6x` faster, `16.8x` lower RSS** (`ablation-multidim` dropped `20.5652x -> 1.1309x` wall, `26.3886x -> 0.9923x` major words) |
| `sqlite_core_50k` | `full-domains-eva-no-multidim` | `11.0412s` (`2.3319x`), `1,042.30 MiB` (`4.5595x` RSS) | **`8.1317s` (`1.6947x`), `287.54 MiB` (`1.2136x` RSS)** | **`3.6x` lower RSS**, `1.3796x` major words |
| `oscs_miniz` | `full-domains-eva-no-multidim` | `Timeout` (`124`, `>300s`) | `Timeout` (`124`, `>300s`; vanilla `132.6874s`) | Vanilla itself takes `132.7s` (near half the `300s` cap); remaining `verified-equality` (`2.4951x` max) + unmigrated `verified-symbolic-locs` push over `300s` |
| `oscs_miniz` | `full-domains-eva` | `Timeout` (`124`, `>300s`) | `Timeout` (`124`, `>300s`; vanilla `158.9113s`) | Vanilla takes `158.9s`; `>1.89x` multi-domain overhead exceeds `300s` cap |
| `oscs_x509_parser` | `full-domains-eva-no-multidim` | `Timeout` (`124`, `>300s`) | `Timeout` (`124`, `>300s`; vanilla `36.6773s`) | `190` globals + heavy pointer/equality state still trips `verified-equality` partition scan + unmigrated `verified-symbolic-locs` |
| `oscs_x509_parser` | `full-domains-eva` | `Timeout` (`124`, `>300s`) | `Timeout` (`124`, `>300s`; vanilla `51.0312s`) | Same as above plus 8-domain Product + `verified-multidim` interaction |
| `oscs_genann` | `full-domains-eva` | `Timeout` (`124`, `>300s`) | **`exit 0`, `13.5455s` (`2.8271x`), `219.38 MiB` (`1.1183x` RSS)** | **Timeout eliminated** (`>22x` speedup from `>300s`) |
| `oscs_libyaml` | `full-domains-eva` | `Timeout` (`124`, `>300s`) | **`exit 0`, `88.7124s` (`4.1463x`), `426.77 MiB` (`1.1737x` RSS)** | **Timeout eliminated** (`16,592` CIL statements, `+9` live `#198` alarms) |
| `oscs_chrony` | `full-domains-eva-no-multidim` | `187.4610s` (`13.1513x`), `4,917.17 MiB` (`7.5578x` RSS) | **`59.0797s` (`1.6053x`), `822.04 MiB` (`1.2029x` RSS)** | **`3.2x` faster, `6.0x` lower RSS** across `241` globals |
| `oscs_papabench` | `full-domains-eva` | `131.9530s` (`19.7275x`), `1,561.11 MiB` (`5.9530x` RSS) | **`13.7415s` (`1.9549x`), `286.36 MiB` (`1.1212x` RSS)** | **`9.6x` faster, `5.5x` lower RSS** + Adapter Bug #2 `+55` spurious alarms removed |

## Axis 2: Stability Matrix (All Non-Zero Exits in Unified v5 + Stage B/C)

| Target | Bucket | Profile | Vanilla RC / Class | Verified RC / Class | Outcome & Root Cause (vs. v4) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `musl_math` | `<5k` | `wp-and-slicing` | `3` (`ExitCode_3`) | `3` (`ExitCode_3`) | `both_failed`: upstream WP `[Plug-in wp] 128-bits floats` unimplemented feature |
| `oscs_mini_gmp` | `5k-15k` | `wp-and-slicing` | `1` (`AbortFatal`) | `1` (`AbortFatal`) | `both_failed`: `-kernel-warn-key annot:missing-spec=abort` on `__FC_assert` under WP |
| `oscs_x509_parser` | `5k-15k` | `wp-and-slicing` | `1` (`ExitCode_1`) | `1` (`ExitCode_1`) | `both_failed`: manifest `-wp-fct` includes non-existent `parse_null` |
| `oscs_jsmn` | `<5k` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: 8-domain Product + `verified-multidim` exceeded `300s` (completes in `36.6206s` without `multidim`) |
| `oscs_libspng` | `<5k` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: 8-domain Product + `verified-multidim` + `verified-equality` (`19.368s` alone) under 200-state trace partitioning exceeded `300s` (completes in `35.8721s` without `multidim`; `ablation-multidim` alone is `5.663s`) |
| `oscs_miniz` | `5k-15k` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: vanilla takes `158.9113s`; multi-domain verified stack exceeded `300s` |
| `oscs_miniz` | `5k-15k` | `full-domains-eva-no-multidim` | `0` | `124` (`Timeout`) | `new_verified_failure`: vanilla takes `132.6874s`; `verified-equality` + unmigrated `verified-symbolic-locs` exceeded `300s` |
| `oscs_x509_parser` | `5k-15k` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: `190` globals under 8-domain Product exceeded `300s` |
| `oscs_x509_parser` | `5k-15k` | `full-domains-eva-no-multidim` | `0` | `124` (`Timeout`) | `new_verified_failure`: `190` globals under `verified-equality` + unmigrated `verified-symbolic-locs` exceeded `300s` |
| `oscs_chrony` | `30k-50k+` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: 8-domain Product + `verified-multidim` on `241` globals exceeded `600s` (completes in `59.0797s` without `multidim`) |
| `oscs_microstrain` | `30k-50k+` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: 8-domain Product + `verified-multidim` exceeded `600s` (completes in `53.9232s` / `569.03 MiB` without `multidim`; v4 `32,789.29 MiB` OOM eliminated) |

*(Resolved since v4: `oscs_microstrain full-domains-eva-no-multidim` OOM -> `exit 0` in `53.9232s` / `569.03 MiB`; `oscs_genann full-domains-eva` Timeout -> `exit 0` in `13.5455s`; `oscs_libyaml full-domains-eva` Timeout -> `exit 0` in `88.7124s`.)*

## CIL-Native Verified-Domain and Partitioning Heuristics (Phase 2 Strictly Out-of-Sample Evaluation)

The offline v2.0 dataset ([`./reports/cil_heuristics_dataset.json`](./reports/cil_heuristics_dataset.json): `2,869` functions across `24` projects, `32` native CIL features, `62` domain positives, `51` joint partitioning positives) and the symmetric, strictly out-of-sample 19-target evaluation ([`./reports/cil_heuristics_eval_report.json`](./reports/cil_heuristics_eval_report.json), fork `fc5438d974`, `--network=none`) are summarized below (full forensics, per-domain allowlists, nested inner-CV results, and Tier 2 GNN `ARCHIVE_NO_GO` rationale in [`../docs/PLAN_CIL_NATIVE_HEURISTICS.md`](../docs/PLAN_CIL_NATIVE_HEURISTICS.md)):

| Config | Split Protocol | Completed | Timeouts | Median Wall (all 19, s) | Total Wall (all 19, s) | Capped Retention vs `full-domains-eva` (%) | Total Alarm Red. (completed) | Cov. Drops (total / unexp.) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `cvalue` | `baseline_or_tier0` | `19/19` | `0` | `3.77` | `219.14` | `0.00` | `0` | `0 / 0` |
| `eva-precision-1` | `baseline_or_tier0` | `19/19` | `0` | `6.56` | `327.71` | `98.33` | `3571` | `11 / 2` |
| `full-domains-eva` | `baseline_or_tier0` | `15/19` | `4` | `19.22` | `2386.76` | `100.00` | `240` | `4 / 2` |
| `tier0-apply` | `baseline_or_tier0` | `17/19` | `2` | `9.87` | `1438.80` | `81.67` | `3486` | `8 / 0` |
| `tier1-apply` | `strictly_out_of_sample` | `19/19` | `0` | `4.07` | `244.69` | `37.50` | `2585` | `7 / 0` |
| `tier1-combine` | `strictly_out_of_sample` | `19/19` | `0` | `4.22` | `304.22` | `56.67` | `2656` | `7 / 0` |
| `tier1-apply-in-sample` | `in_sample_reference_only` | `19/19` | `0` | `5.55` | `240.38` | `55.42` | `2637` | `6 / 0` |

Strictly out-of-sample `tier1-apply` and `tier1-combine` eliminated all timeouts (`0/19`), achieved `0` unexplained coverage drops, and ran `3.993x` faster at median than `full-domains-eva` (`244.69s` vs `327.71s` total wall vs `eva-precision-1`), but did not clear the `80%` capped retention gate (`37.50%` OOS) or match `eva-precision-1` on alarm count (`2,585` vs `3,571`). `-verified-heuristic-mode off` (with `-eva-precision 1` as primary practical baseline and `suggest`/`tier0` for opt-in advisory use) remains the recommended default.

## Reproducing the Offline Campaign

1. Build the deterministic corpus image layer once (verifies all archive SHA-256 checksums):
   ```powershell
   docker build -t framac-realworld-corpus:local -f realworld-benchmark/Dockerfile.corpus realworld-benchmark
   ```
2. Stage tarballs of `realworld-benchmark/` (+ `dropin_profile.ml`) and the clean `master` (`e9c3c961da`) and `verified-main` (`3239f88e20`) trees from `frama-c-verified`, then run strictly offline (`--network=none`) without host bind mounts (`docker create` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f`):
   ```powershell
   tar -cf bench.tar realworld-benchmark dropin-integration/eva_plugins/common/dropin_profile.ml
   git -C ../frama-c-verified archive --format=tar master -o vanilla_fork.tar
   git -C ../frama-c-verified archive --format=tar verified-main -o verified_fork.tar
   docker create --network=none --name rw-bench framac-realworld-corpus:local bash /tmp/driver.sh
   docker cp driver.sh rw-bench:/tmp/driver.sh
   docker cp bench.tar rw-bench:/tmp/bench.tar
   docker cp vanilla_fork.tar rw-bench:/tmp/vanilla_fork.tar
   docker cp verified_fork.tar rw-bench:/tmp/verified_fork.tar
   docker start -a rw-bench
   docker cp rw-bench:/tmp/out/realworld_bench_v5_stagec_report.json realworld-benchmark/reports/realworld_bench_v5_stagec_report.json
   docker rm -f rw-bench
   ```
3. Run host QA verification gates:
   ```powershell
   python -m pytest realworld-benchmark/tests/test_realworld_bench.py
   python -m ruff check realworld-benchmark
   python -m ruff format --check realworld-benchmark
   python -m mypy realworld-benchmark
   ```
