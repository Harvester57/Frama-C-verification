# Axis 3: 5k-50k+ LoC Scaling Profile & Post-Stage B/C `Hptmap_core` Evaluation

Back to [`./README.md`](./README.md). Complete machine-readable datasets:
- Unified v5 + Stage B/C (`3239f88e20` vs. vanilla `e9c3c961da`): [`./reports/realworld_bench_v5_stagec_report.json`](./reports/realworld_bench_v5_stagec_report.json)
- Unified v4 baseline (`438c6df4c2` vs. v4 overlaid plugins): [`./reports/realworld_bench_report.json`](./reports/realworld_bench_report.json)

## Measurement Methodology

- **Environment:** Single offline container (`framac-realworld-corpus:local`, `--network=none`), OCaml 5.5.2, Zarith 1.14, Linux 7.0.14-linuxkit, 32 x86-64 CPUs, 35 GiB RAM. Both vanilla (`e9c3c961da`, clean upstream `master` of `frama-c-verified`) and verified (`3239f88e20`, `verified-main` with Unified v5 28 Rocq cores + 8 built-in Eva domains, 6/8 migrated to `Hptmap_core`) were built identically with `dune build --release @install` and `dune install --release` (`89.991s` verified build+install).
- **Protocol:** `1` warm-up run followed by `3` timed runs (`2` timed runs when warm-up wall time exceeds `60s`), executed with `BENCH_JOBS=4` on 32 cores (12.5% core utilization).
- **Instrumentation:** Peak RSS via `/usr/bin/time -v` (`Maximum resident set size (kbytes)` converted to MiB); deterministic OCaml GC counters (`minor_words`, `promoted_words`, `major_words`, `major_collections`, `top_heap_words`) via `dropin_profile.cmxs` (`Gc.quick_stat` at exit) loaded symmetrically in both Vanilla and Verified invocations.
- **Ratios & Contention Note:** All ratios are `verified / vanilla` (`< 1.0x` is faster / lower memory; `> 1.0x` is overhead). During parts of the vanilla `core-eva-rte` and `wp-and-slicing` phases, brief concurrent host Docker activity slowed a handful of vanilla wall-clock runs (e.g., `oscs_qlz`, `tweetnacl_crypto`, `oscs_jsmn`, `oscs_chrony`, `oscs_microstrain`), depressing the raw `core-eva-rte` median wall ratio to `0.9595x` (`0.7350x` geomean). The contention-immune deterministic metrics (`minor_words`: `1.0370x`, `major_words`: `1.0177x`, peak RSS: `1.0638x`) and the uncontended 32-run ablation phase confirm true core overhead remains flat at ~`1.02x`-`1.06x` up to `52,650 LoC`.

## 1. Scaling Curves by LoC Bucket (`<5k` to `30k-50k+`) — Unified v5 + Stage B/C

### Profile A: `core-eva-rte` (Verified Kernel + Parser + CIL + RTE + KernelSpec + v5, 19/19 Targets)

| LoC Bucket | Completed | Wall Ratio (Median) | Wall Ratio (Geomean) | Wall Ratio (Max) | RSS Ratio (Median) | RSS Ratio (Max) | Minor Words Ratio | Major Words Ratio |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `<5k` | 9 / 9 | **0.9631x** | 0.6347x | 1.0942x | **1.0773x** | 1.0943x | 1.0358x | 1.0478x |
| `5k-15k` | 4 / 4 | **0.9828x** | 0.9786x | 1.1064x | **1.0629x** | 1.1100x | 1.0346x | 1.0087x |
| `15k-30k` | 3 / 3 | **0.9092x** | 0.8515x | 0.9706x | **1.0421x** | 1.0657x | 1.0394x | 1.0105x |
| `30k-50k+` | 3 / 3 | **0.6314x** | 0.6725x | 0.9910x | **1.0286x** | 1.0394x | 1.0895x | 1.0155x |
| **All Targets (v5+B/C)** | **19 / 19** | **0.9595x** | **0.7350x** | **1.1064x** | **1.0638x** | **1.1100x** | **1.0370x** | **1.0177x** |
| *v4 Baseline (reference)* | *19 / 19* | *1.0445x* | *1.0447x* | *1.0772x* | *1.0244x* | *1.0389x* | *1.0356x* | *0.9998x* |

**Key takeaway:** Adding Unified v5 (`Eacsl_core`, `EacslExt_core`, `SpecializedPlugins_core`) and auto-loading the built-in `frama-c-verified-eva` plugin adds only ~`+3.9%` baseline RSS (`1.0244x -> 1.0638x`, ~`+10-15 MiB` static code/table footprint from the built-in 28-core + 8-domain binary) with virtually unchanged GC allocation (`minor_words` `1.0356x -> 1.0370x`, `major_words` `0.9998x -> 1.0177x`) all the way to `52,650 LoC` (`sqlite_core_50k`: `5.2202s`, `252.20 MiB`, `1.0053x` minor words, `1.0155x` major words).

### Profile C: `wp-and-slicing` (Eva + WP Qed/Alt-Ergo + PDG + Sparecode, 8/8 Valid Targets)

| LoC Bucket | Completed | Wall Ratio (Median) | Wall Ratio (Geomean) | Wall Ratio (Max) | RSS Ratio (Median) | RSS Ratio (Max) | Minor Words Ratio | Major Words Ratio |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `<5k` | 5 / 5 | **0.9620x** | 0.8176x | 1.0936x | **1.0665x** | 1.0776x | 1.0206x | 1.0413x |
| `5k-15k` | 1 / 1 | **0.6084x** | 0.6084x | 0.6084x | **1.0573x** | 1.0573x | 1.0732x | 1.0566x |
| `15k-30k` | 2 / 2 | **0.9869x** | 0.9868x | 0.9995x | **1.0505x** | 1.0667x | 1.0387x | 1.0099x |
| **All Valid (v5+B/C)** | **8 / 8** | **0.9682x** | **0.8259x** | **1.0936x** | **1.0627x** | **1.0776x** | **1.0261x** | **1.0368x** |
| *v4 Baseline (reference)* | *8 / 8* | *1.0193x* | *1.0227x* | *1.0737x* | *1.0277x* | *1.0343x* | *1.0249x* | *1.0042x* |

### Profile B-no-multidim: `full-domains-eva-no-multidim` (7 Verified Domains Without `multidim`, 17/19 Completing)

| LoC Bucket | Completed | Wall Ratio (Median) | Wall Ratio (Geomean) | Wall Ratio (Max) | RSS Ratio (Median) | RSS Ratio (Max) | Minor Words Ratio | Major Words Ratio |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `<5k` | 9 / 9 | **1.1864x** | 1.1901x | 2.1469x | **1.1161x** | 1.2218x | 1.6908x | 1.3429x |
| `5k-15k` | 2 / 4 | **1.3787x** | 1.3783x | 1.4103x | **1.1377x** | 1.1447x | 1.2883x | 1.1850x |
| `15k-30k` | 3 / 3 | **1.2571x** | 1.1992x | 1.3731x | **1.0781x** | 1.1515x | 1.3295x | 1.1504x |
| `30k-50k+` | 3 / 3 | **1.6053x** | 1.5204x | 1.6947x | **1.2136x** | 1.2861x | 1.7745x | 1.3796x |
| **All Completing (v5+B/C)** | **17 / 19** | **1.3471x** | **1.2660x** | **2.1469x** | **1.1392x** | **1.2861x** | **1.3295x** | **1.3429x** |
| *v4 Baseline (reference)* | *16 / 19* | *2.0031x* | *2.0006x* | *13.1513x* | *1.9199x* | *7.5578x* | *2.3201x* | *6.8868x* |

**Key takeaway:** In the `30k-50k+` bucket, `full-domains-eva-no-multidim` jumped from **`2/3`** completing (`7.7416x` median wall, `6.0587x` median RSS, **`56.6511x`** major words, plus **`oscs_microstrain` 32.8 GiB OOM**) to **`3/3`** completing (**`1.6053x`** median wall, **`1.2136x`** median RSS, **`1.3796x`** major words — a **`41.1x`** reduction in major-heap allocation ratio in the largest LoC bucket!).

### Profile B: `full-domains-eva` (All 8 Verified Domains Including `verified-multidim`, 13/19 Completing)

| LoC Bucket | Completed | Wall Ratio (Median) | Wall Ratio (Geomean) | Wall Ratio (Max) | RSS Ratio (Median) | RSS Ratio (Max) | Minor Words Ratio | Major Words Ratio |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `<5k` | 7 / 9 | **1.1151x** | 1.5818x | 9.9174x | **1.1089x** | 1.2098x | 1.2556x | 1.1016x |
| `5k-15k` | 2 / 4 | **1.9823x** | 1.9822x | 2.0098x | **1.1339x** | 1.1465x | 1.4068x | 1.1736x |
| `15k-30k` | 3 / 3 | **1.6329x** | 1.9077x | 4.1463x | **1.0752x** | 1.1737x | 1.7056x | 1.1497x |
| `30k-50k+` | 1 / 3 | **2.0905x** | 2.0905x | 2.0905x | **1.2386x** | 1.2386x | 1.8661x | 1.3410x |
| **All Completing (v5+B/C)** | **13 / 19** | **1.9549x** | **1.7471x** | **9.9174x** | **1.1183x** | **1.2386x** | **1.4391x** | **1.1674x** |
| *v4 Baseline (reference)* | *11 / 19* | *5.1286x* | *5.7991x* | *39.6794x* | *1.7271x* | *20.7100x* | *3.8282x* | *2.8889x* |

**Key takeaway:** Peak RSS ratio across all 13 completing 8-domain runs never exceeds **`1.2386x`** (down from **`20.7100x`** in v4!), and `sqlite_core_50k` (`52,650` LoC) drops from **`31.7672x` (`179.2716s`, `5,103.15 MiB`)** to **`2.0905x` (`11.4968s`, `302.95 MiB`)**.

## 2. Per-Domain Ablation Matrix: v4 vs. Post-Stage B/C (4 Scaling Targets, 32 Paired Runs)

Running each verified domain individually (`cvalue,verified-<d>` vs. `cvalue,<d>`) across `oscs_libspng` (`4.5k` LoC), `oscs_papabench` (`12.3k` LoC, `181` globals), `freertos_kernel` (`29.8k` LoC), and `sqlite_core_50k` (`52.6k` LoC, `600` functions) cleanly isolates the exact impact of Stage B (`multidim`, `bitwise`, `equality`) and Stage C (`sign`, `gauges`, `octagon`) `Hptmap_core` migrations:

| Verified Domain | Migration Stage | Wall Median (v4 -> v5+B/C) | Wall Max (v4 -> v5+B/C) | RSS Median (v4 -> v5+B/C) | Minor Words Med (v4 -> v5+B/C) | Major Words Med (v4 -> v5+B/C) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| `verified-multidim` | **Stage B (`Hptmap_core`)** | 24.3402x -> **1.1446x** | 30.4184x -> **2.0735x** (`papabench`) | 4.8906x -> **1.0482x** | 16.2051x -> **1.0712x** | 18.0008x -> **0.9953x** |
| `verified-bitwise` | **Stage B (`Hptmap_core`)** | 1.3990x -> **1.0036x** | 2.2037x -> **1.0546x** (`papabench`) | 2.4836x -> **1.0660x** | 1.3109x -> **1.0377x** | 3.4809x -> **1.0189x** |
| `verified-equality` | **Stage B (`Hptmap_core`)** | 1.2580x -> **1.1949x** | 3.7757x -> **2.4951x** (`libspng`) | 1.3222x -> **1.1069x** | 1.3291x -> **1.1709x** | 1.7501x -> **1.0704x** |
| `verified-octagon` | **Stage C (`Hptmap_core`)** | 1.0794x -> **1.0342x** | 1.2784x -> **1.3303x** (`libspng`) | 1.1308x -> **1.0705x** | 1.1841x -> **1.0539x** | 1.2546x -> **1.0164x** |
| `verified-gauges` | **Stage C (`Hptmap_core`)** | 1.0831x -> **1.0131x** | 1.3541x -> **1.6197x** (`libspng`) | 1.0593x -> **1.0690x** | 1.0537x -> **1.0534x** | 1.0770x -> **1.0193x** |
| `verified-sign` | **Stage C (`Hptmap_core`)** | 1.0933x -> **1.0400x** | 1.2038x -> **1.0816x** (`papabench`) | 1.0726x -> **1.0646x** | 1.0601x -> **1.0444x** | 1.1170x -> **1.0199x** |
| `verified-taint` | Overlaid (Engine) | 1.0621x -> **1.0211x** | 1.1064x -> **1.0564x** (`freertos`) | 1.0364x -> **1.0652x** | 1.0376x -> **1.0392x** | 1.0006x -> **1.0191x** |
| `verified-symbolic-locs` | Unmigrated (`FMapAVL`) | 1.0585x -> **0.9962x** | 1.0642x -> **1.0568x** (`freertos`) | 1.0535x -> **1.0896x** | 1.0645x -> **1.0682x** | 1.0505x -> **1.0646x** |

### Per-Target Stage B/C Ablation Highlights

| Target | Domain | v4 Wall Ratio | v5+B/C Wall (`ver` / `van`) | v4 RSS Ratio | v5+B/C RSS Ratio | v4 Major Words | v5+B/C Major Words |
| :--- | :--- | ---: | :--- | ---: | ---: | ---: | ---: |
| `oscs_libspng` | `multidim` | 30.4184x | **1.1584x** (`5.6627s` / `4.8883s`) | 6.3638x | **1.0396x** | 21.0330x | **0.9618x** |
| `sqlite_core_50k` | `multidim` | 20.5652x | **1.1309x** (`4.9097s` / `4.3415s`) | 13.3111x | **1.0313x** | 26.3886x | **0.9923x** |
| `oscs_papabench` | `multidim` | 28.1151x | **2.0735x** (`7.4801s` / `3.6075s`) | 3.4173x | **1.0569x** | 14.9687x | **0.9983x** |
| `freertos_kernel` | `multidim` | 3.9816x | **1.0665x** (`1.3100s` / `1.2283s`) | 1.5038x | **1.0686x** | 1.9678x | **1.0176x** |
| `oscs_papabench` | `bitwise` | 2.2037x | **1.0546x** (`2.9485s` / `2.7959s`) | 3.1270x | **1.0659x** | 9.1346x | **1.0147x** |
| `oscs_libspng` | `bitwise` | 1.4874x | **0.9888x** (`4.0321s` / `4.0777s`) | 2.6174x | **1.0661x** | 4.2700x | **1.0300x** |
| `sqlite_core_50k` | `bitwise` | 1.3106x | **0.9441x** (`3.8317s` / `4.0587s`) | 2.3498x | **1.0636x** | 2.6919x | **1.0166x** |
| `oscs_libspng` | `equality` | 3.7757x | **2.4951x** (`19.3679s` / `7.7623s`) | 2.0760x | **1.2096x** | 7.6742x | **1.3782x** |
| `oscs_papabench` | `sign` | 1.2038x | **1.0816x** (`3.0978s` / `2.8642s`) | 1.2768x | **1.0645x** | 1.5866x | **1.0119x** |
| `oscs_libspng` | `octagon` | 1.2784x | **1.3303x** (`6.0796s` / `4.5701s`) | 1.4382x | **1.0871x** | 2.0065x | **1.0527x** |
| `oscs_libspng` | `gauges` | 1.3541x | **1.6197x** (`7.0248s` / `4.3371s`) | 1.1565x | **1.0701x** | 1.2516x | **1.0312x** |

## 3. Deep-Dive on the Four v4 Spotlight Targets

1. **`oscs_microstrain` (`51,020` LoC, `4,939` CIL stmts) — 32.8 GiB OOM Eliminated:**
   - **v4:** `full-domains-eva-no-multidim` crashed with `SIGKILL` (`exit 137`) at **`32,789.29 MiB`** peak RSS (driven by `BitwiseOffsm_core`'s unshared `MMap` association list and `Equality_core`'s unshared `FMapAVL`).
   - **v5 + Stage B/C:** `full-domains-eva-no-multidim` completes cleanly (`exit 0`) in **`53.9232s`** vs. vanilla `41.7387s` (**`1.2919x`** wall) at **`569.03 MiB`** vs. vanilla `442.43 MiB` (**`1.2861x`** RSS, **`57.6x`** peak memory reduction, `1.3691x` major words).
   - **Remaining gap:** `full-domains-eva` (adding `verified-multidim` to the other 7 domains) still hits the `600s` timeout (see Hotspot #2 below).

2. **`sqlite_core_50k` (`52,650` LoC, `12,162` CIL stmts, `600` functions) — `31.8x` Slowdown Cut to `2.09x`:**
   - **v4:** `full-domains-eva` took **`179.2716s`** (**`31.7672x`** wall) and **`5,103.15 MiB`** (**`20.7100x`** RSS); `full-domains-eva-no-multidim` took `11.0412s` (`2.3319x`) and `1,042.30 MiB` (`4.5595x` RSS).
   - **v5 + Stage B/C:** `full-domains-eva` drops to **`11.4968s`** vs. vanilla `5.4996s` (**`2.0905x`** wall — **`15.6x`** faster!) and **`302.95 MiB`** vs. vanilla `244.60 MiB` (**`1.2386x`** RSS — **`16.8x`** lower RAM, `1.3410x` major words). `full-domains-eva-no-multidim` drops to **`8.1317s`** (`1.6947x`) and **`287.54 MiB`** (`1.2136x` RSS). Standalone `ablation-multidim` dropped from `20.5652x` wall / `26.3886x` major words to **`1.1309x`** wall / **`0.9923x`** major words.

3. **`oscs_miniz` (`10,846` LoC, `4,081` CIL stmts, DEFLATE bitstream loops):**
   - **v4 -> v5 + Stage B/C:** `core-eva-rte` completes cleanly (`33.4312s`, `292.84 MiB`, `1.0548x` RSS, `1.0076x` major words, `0` alarm delta), but both `full-domains-eva-no-multidim` (vanilla `132.6874s`) and `full-domains-eva` (vanilla `158.9113s`) still exceed the `300s` timeout. Because vanilla already consumes `44%`-`53%` of the `300s` budget, even a `2.3x` multi-domain overhead from `verified-equality` + unmigrated `verified-symbolic-locs` exceeds `300s`.

4. **`oscs_x509_parser` (`9,457` LoC, `3,125` CIL stmts, `190` globals):**
   - **v4 -> v5 + Stage B/C:** `core-eva-rte` completes cleanly (`4.8998s`, `219.53 MiB`, `1.0638x` RSS, `1.0177x` major words, `0` alarm delta), while both `full-domains-eva-no-multidim` (vanilla `36.6773s`) and `full-domains-eva` (vanilla `51.0312s`) still hit the `300s` timeout across `190` globals (pointing directly to `verified-equality`'s bucket-list `eq_class` hashing/killing and unmigrated `verified-symbolic-locs`).

## 4. Updated Post-Stage B/C Remaining Hotspot Backlog

All five v4 major-heap OOM/allocation hotspots (`multidim` `18.00x`, `bitwise` `3.48x`, `equality` `1.75x`, `octagon` `1.25x`, `sign`/`gauges` `1.08x`-`1.12x`) have been reduced to `0.995x`-`1.070x` standalone major-word ratios (`0` OOMs across all 19 targets). The remaining `8` multi-domain timeouts isolate **four concrete next optimization targets**:

1. **Rank #1 — `verified-equality` (`Equality_core` + `verified_equality.ml`, `1.1949x` median wall, `2.4951x` wall / `2.8690x` minor words on `oscs_libspng`):**
   - **Evidence:** Now the #1 standalone slowdown among all 8 verified domains (`19.3679s` vs. `7.7623s` on `oscs_libspng`), and a primary driver of the `2` remaining `full-domains-eva-no-multidim` timeouts (`oscs_miniz`, `oscs_x509_parser`).
   - **Root Cause:** Although outer maps use `Hptmap_core`, hash-consed `eq_class` buckets still hash/compare linear `(sym * eq_class) list` / `(sym * zone) list` values (`list_equal` / `hash_list`) and `api_eqd_join_hc` lacks a binary-operation memoization cache matching Frama-C's `Hptmap.inter`/`join` `cache_name` table.
   - **Target Fix:** Add bounded binary-op caching (`join`/`inter`/`is_included`) on hash-consed node IDs and eliminate list conversions in `verified_equality.ml`'s `eqs_kill_zone` and `coop_eval` hot paths.

2. **Rank #2 — 8-Domain `Product` + `verified-multidim` Cross-Reduction & Join Amplification (`6/8` remaining timeouts):**
   - **Evidence:** Standalone `ablation-multidim` runs at **`1.1446x`** median (`5.6627s` on `oscs_libspng`, `4.9097s` on `sqlite_core_50k`), and `full-domains-eva-no-multidim` finishes cleanly on `oscs_libspng` (`35.8721s`), `oscs_jsmn` (`36.6206s`), `oscs_chrony` (`59.0797s`), and `oscs_microstrain` (`53.9232s`). Yet combining `verified-multidim` with the other 7 verified domains in `full-domains-eva` pushes all four over their `300s`/`600s` timeouts (and pushes `tweetnacl_crypto` from `1.7640x` to `9.9174x` and `oscs_2048` from `2.1469x` to `6.7123x`).
   - **Root Cause:** Under Eva's 8-domain `Product` with trace partitioning (`200` superposed states in `oscs_libspng`), cross-domain reductions trigger repeated `verified_multidim.extract_lval` / `assume_valuation` / `api_glue_cm_join_hc` calls where `api_glue_cm_join_hc` constructs fresh `mk_bioracle` closures and performs uncached tree joins without Frama-C's `Hptmap` binary-op cache.
   - **Target Fix:** Memoize `api_glue_cm_join_hc` / `is_included_hc` by `(id_a, id_b)` pairs (matching native `Hptmap`'s binary cache) and fast-path `extract_lval` / `assume_valuation` when the base is absent from the `Hptmap_core` root.

3. **Rank #3 — `verified-gauges` & `verified-octagon` Minor-Word Allocation Under Heavy Loop/Branch Density (`1.6197x` & `1.3303x` wall on `oscs_libspng`):**
   - **Evidence:** Peak RSS and major words dropped cleanly in Stage C (`1.0701x` RSS / `1.0312x` major words for `gauges`; `1.0871x` RSS / `1.0527x` major words for `octagon`), yet minor-word allocation on `oscs_libspng` remains elevated (`1.6717x` for `gauges`, `1.4378x` for `octagon`) due to per-transfer adapter marshaling (`Ival`/`Z.t` wrapping).
   - **Target Fix:** Add binary-op `join`/`is_included` caching by `Hptmap_core` node ID and fast-path unchanged/top scalar transfers in `verified_gauges.ml` and `verified_octagon.ml`.

4. **Rank #4 — Stage D Migration for the Final `2/8` Unmigrated Eva Domains (`verified-symbolic-locs`, `verified-taint`):**
   - **Evidence:** `verified-symbolic-locs` currently has the highest standalone RSS (`1.0896x`) and second-highest major-word ratio (`1.0646x`, `1.0767x` on `oscs_libspng`) outside `verified-equality`, because it still backs its state with `FMapAVL` rather than `Hptmap_core`.
   - **Target Fix:** Complete Stage D migration of `SymbolicLocs_core` (and `Taint_core` overlay maps) to `Hptmap_core` so `8/8` verified Eva domains share uniform O(1) physical-equality/hash-consed lattice operations.
