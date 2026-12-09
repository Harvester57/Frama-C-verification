# Axis 3: 5k-50k+ LoC Scaling Profile & Ranked `Hptmap_core` Hotspot Backlog

Back to [`./README.md`](./README.md). Complete machine-readable dataset: [`./reports/realworld_bench_report.json`](./reports/realworld_bench_report.json).

## Measurement Methodology

- **Environment:** Single offline container (`framac-realworld-corpus:local`, `--network=none`), OCaml 5.5.2, Zarith 1.14, Linux 7.0.14-linuxkit, 32 x86-64 CPUs, 35 GiB RAM.
- **Protocol:** `1` warm-up run followed by `3` timed runs (`2` timed runs when warm-up wall time exceeds `60s`), executed with `BENCH_JOBS=2` on 32 cores to eliminate CPU contention.
- **Instrumentation:** Peak RSS via `/usr/bin/time -v` (`Maximum resident set size (kbytes)` converted to MiB); OCaml GC counters (`minor_words`, `promoted_words`, `major_words`, `major_collections`, `top_heap_words`) via `dropin_profile.cmxs` (`Gc.quick_stat` at exit) loaded symmetrically in both Vanilla and Verified invocations.
- **Ratios:** All ratios are `verified / vanilla` (`< 1.0x` is faster / lower memory; `> 1.0x` is overhead).

## 1. Scaling Curves by LoC Bucket (`<5k` to `30k-50k+`)

### Profile A: `core-eva-rte` (Verified Kernel + Parser + CIL + RTE + KernelSpec, 19/19 Targets)

| LoC Bucket | Completed | Wall Ratio (Median) | Wall Ratio (Geomean) | Wall Ratio (Max) | RSS Ratio (Median) | RSS Ratio (Max) | Minor Words Ratio | Major Words Ratio |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `<5k` | 9 / 9 | **1.0280x** | 1.0389x | 1.0772x | **1.0302x** | 1.0389x | 1.0328x | 0.9992x |
| `5k-15k` | 4 / 4 | **1.0545x** | 1.0508x | 1.0679x | **1.0167x** | 1.0244x | 1.0333x | 0.9998x |
| `15k-30k` | 3 / 3 | **1.0406x** | 1.0361x | 1.0491x | **1.0183x** | 1.0283x | 1.0376x | 0.9943x |
| `30k-50k+` | 3 / 3 | **1.0652x** | 1.0631x | 1.0684x | **1.0267x** | 1.0329x | 1.0845x | 1.0106x |
| **All Targets** | **19 / 19** | **1.0445x** | **1.0447x** | **1.0772x** | **1.0244x** | **1.0389x** | **1.0356x** | **0.9998x** |

**Key takeaway:** The verified core stack (Track 2 kernel + Engine hooks + Non-Eva v3 + v4 Parser/KernelSpec/WpBackend/FromPdgSlicing) scales **linearly with O(1) constant factor (+4.5% wall time, +2.4% peak RSS, +0.0% major heap)** all the way to `52,650 LoC` (`sqlite_core_50k`: `5.21s -> 5.50s`, `1.0557x`; `242.9 MiB -> 250.9 MiB`, `1.0329x`) and `51,020 LoC` (`oscs_microstrain`: `36.44s -> 38.93s`, `1.0684x`; `381.0 MiB -> 391.2 MiB`, `1.0267x`).

### Profile C: `wp-and-slicing` (Eva + WP Qed/Alt-Ergo + PDG + Sparecode, 8/8 Valid Targets)

| LoC Bucket | Completed | Wall Ratio (Median) | Wall Ratio (Geomean) | Wall Ratio (Max) | RSS Ratio (Median) | RSS Ratio (Max) | Minor Words Ratio | Major Words Ratio |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `<5k` | 5 / 5 | **1.0152x** | 1.0134x | 1.0444x | **1.0316x** | 1.0343x | 1.0187x | 1.0035x |
| `5k-15k` | 1 / 1 | **1.0737x** | 1.0737x | 1.0737x | **0.9946x** | 0.9946x | 1.0758x | 1.0421x |
| `15k-30k` | 2 / 2 | **1.0211x** | 1.0210x | 1.0258x | **1.0239x** | 1.0270x | 1.0371x | 1.0042x |
| **All Valid** | **8 / 8** | **1.0193x** | **1.0227x** | **1.0737x** | **1.0277x** | **1.0343x** | **1.0249x** | **1.0042x** |

### Profile B-no-multidim: `full-domains-eva-no-multidim` (7 Verified Domains Without `multidim`, 16/19 Completing)

| LoC Bucket | Completed | Wall Ratio (Median) | Wall Ratio (Geomean) | Wall Ratio (Max) | RSS Ratio (Median) | RSS Ratio (Max) | Minor Words Ratio | Major Words Ratio |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `<5k` | 9 / 9 | **1.8140x** | 1.9838x | 4.8046x | **1.7063x** | 6.9932x | 2.3191x | 5.8891x |
| `5k-15k` | 2 / 4 | **2.0031x** | 1.9998x | 2.1184x | **2.8552x** | 3.6142x | 2.1393x | 7.8000x |
| `15k-30k` | 3 / 3 | **1.1613x** | 1.0411x | 2.2838x | **1.1554x** | 5.5606x | 1.1404x | 1.2047x |
| `30k-50k+` | 2 / 3 | **7.7416x** | 5.5378x | 13.1513x | **6.0587x** | 7.5578x | 7.2815x | 56.6511x |
| **All Completing** | **16 / 19** | **2.0031x** | **2.0006x** | **13.1513x** | **1.9199x** | **7.5578x** | **2.3201x** | **6.8868x** |

*(Note: `mbedtls_core` `0.4255x` and `musl_math` `1.2476x` reflect early termination from `verified_bitwise.ml` Adapter Bug #1; `oscs_chrony` reached `13.15x` wall / `4,917 MiB` RSS / `105.4x` major words, and `oscs_microstrain` OOM'd at `32,789 MiB`.)*

### Profile B: `full-domains-eva` (All 8 Verified Domains Including `verified-multidim`, 11/19 Completing)

| LoC Bucket | Completed | Wall Ratio (Median) | Wall Ratio (Geomean) | Wall Ratio (Max) | RSS Ratio (Median) | RSS Ratio (Max) | Minor Words Ratio | Major Words Ratio |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `<5k` | 6 / 9 | **2.3035x** | 4.2559x | 39.6794x | **1.5547x** | 3.9359x | 2.3041x | 2.4171x |
| `5k-15k` | 2 / 4 | **25.9929x** | 25.2265x | 32.2583x | **7.9534x** | 9.9537x | 21.3574x | 34.0642x |
| `15k-30k` | 2 / 3 | **2.7667x** | 1.4410x | 5.1286x | **1.2948x** | 1.7244x | 2.1778x | 1.7256x |
| `30k-50k+` | 1 / 3 | **31.7672x** | 31.7672x | 31.7672x | **20.7100x** | 20.7100x | 23.6499x | 55.9339x |
| **All Completing** | **11 / 19** | **5.1286x** | **5.7991x** | **39.6794x** | **1.7271x** | **20.7100x** | **3.8282x** | **2.8889x** |

## 2. Per-Domain Ablation Matrix (4 Representative Scaling Targets, 32 Paired Runs)

Running each verified domain individually (`cvalue,verified-<d>` vs. `cvalue,<d>`) across `oscs_libspng` (`4.5k` LoC), `oscs_papabench` (`12.3k` LoC, `181` globals), `freertos_kernel` (`29.8k` LoC), and `sqlite_core_50k` (`52.6k` LoC, `600` functions) cleanly isolates each domain's standalone cost:

| Verified Domain | Wall Ratio (Median) | Wall Ratio (Max) | RSS Ratio (Median) | Minor Words (Median) | Major Words (Median) | `oscs_microstrain` 20s RSS Probe |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `verified-multidim` | **24.3402x** | **30.4184x** (`libspng`) | **4.8906x** (`13.31x` on `sqlite`) | **16.2051x** | **18.0008x** (`26.39x` on `sqlite`) | timeout |
| `verified-bitwise` | **1.3990x** | **2.2037x** (`papabench`) | **2.4836x** (`3.13x` on `papabench`) | **1.3109x** | **3.4809x** (`9.13x` on `papabench`) | **3,656 MiB** (`10.0x` taint) |
| `verified-equality` | **1.2580x** | **3.7757x** (`libspng`) | **1.3222x** (`2.08x` on `libspng`) | **1.3291x** | **1.7501x** (`7.67x` on `libspng`) | **939 MiB** (`2.57x` taint) |
| `verified-octagon` | **1.0794x** | **1.2784x** (`libspng`) | **1.1308x** (`1.44x` on `libspng`) | **1.1841x** | **1.2546x** (`2.01x` on `libspng`) | 420 MiB |
| `verified-gauges` | **1.0831x** | **1.3541x** (`libspng`) | **1.0593x** (`1.16x` on `libspng`) | **1.0537x** | **1.0770x** (`1.25x` on `libspng`) | 416 MiB |
| `verified-sign` | **1.0933x** | **1.2038x** (`papabench`) | **1.0726x** (`1.28x` on `papabench`) | **1.0601x** | **1.1170x** (`1.59x` on `papabench`) | 465 MiB |
| `verified-taint` | **1.0621x** | **1.1064x** (`libspng`) | **1.0364x** | **1.0376x** | **1.0006x** | 365 MiB |
| `verified-symbolic-locs` | **1.0585x** | **1.0642x** (`sqlite`) | **1.0535x** | **1.0645x** | **1.0505x** | 372 MiB |

## 3. Ranked Top 5 Performance & Memory Hotspots (Actionable Backlog for `Hptmap_core`)

1. **Rank #1 — `verified-multidim` (`Multidim_core` + `MultidimGlue_core`, `24.34x` median wall, `30.42x` max, `13.31x` RSS / `26.39x` major words on `sqlite_core_50k`):**
   - **Evidence:** Alone responsible for `8/10` verified timeouts (`oscs_chrony`, `oscs_genann`, `oscs_jsmn`, `oscs_libspng`, `oscs_libyaml`, `oscs_microstrain`, `oscs_miniz`, `oscs_x509_parser`); on `oscs_2048` (`440` LoC), wall time jumps from `2.02s` to `80.01s` (`39.68x`, `65.17x` major words); on `sqlite_core_50k`, from `3.84s` / `223 MiB` to `78.88s` / `2,974 MiB`.
   - **Root Cause:** Base-to-cell memory map and bound-referer maps are plain OCaml association lists / unshared trees (`Base.t -> typed_memory`) with no hash-consing and no O(1) physical-equality short-circuit in `join`/`is_included`/`widen`, causing full deep tree traversals and quadratic referer scans at every CFG merge point.
   - **Target Fix:** Back `MultidimGlue_core` base maps and referer maps with a verified Patricia-tree `Hptmap_core` (hash-consed IDs + O(1) `decide_fast_inclusion` + subtree-sharing `join`/`inter`).

2. **Rank #2 — `verified-bitwise` (`BitwiseOffsm_core` `MMap` association-list memory state, `2.48x` median RSS, `9.13x` major words on `papabench`, `3,656 MiB` in 20s / `32,789 MiB` OOM on `oscs_microstrain`):**
   - **Evidence:** On `oscs_microstrain`, `verified-bitwise` alone allocates `3,656 MiB` in 20 seconds (`10x` higher than `verified-taint` at `365 MiB`) and drives the `full-domains-eva-no-multidim` OOM (`SIGKILL` at `32.8 GiB`). On `oscs_papabench` (`181` globals), major heap allocation spikes `9.13x` (`669 MiB` vs `214 MiB` native).
   - **Root Cause:** `BitwiseOffsm_core.bw_state` stores `MMap of (Z.t * offsetmap) list` (sorted association list) with non-hashconsed `slice list` offsetmaps; every state join across `N` CFG points clones unchanged bases onto the major heap instead of sharing subtrees via `Hptmap`, and `compare_state`/`hash_state` re-walk the entire list on every Eva state-table insertion.
   - **Target Fix:** Replace `MMap` association list with hash-consed `Hptmap_core` (giving O(1) `hash`/`equal` for Eva's `State_Datatype`, subtree-sharing `join`/`widen`, and O(log N) lookup/store), plus hash-consed `offsetmap` leaves.

3. **Rank #3 — `verified-equality` (`Equality_core` `eqs_kill_zone` partition scan + unshared `FMapAVL`, `1.26x` median wall, `3.78x` wall / `7.67x` major words on `oscs_libspng`, `939 MiB` in 20s on `oscs_microstrain`):**
   - **Evidence:** On `oscs_libspng`, `verified-equality` alone jumps from `7.83s` to `29.57s` (`3.78x`) with `7.20x` minor words and `7.67x` major words; on `oscs_microstrain`, it is the #2 RAM consumer (`939 MiB` in 20s).
   - **Root Cause:** While dependency maps were upgraded to `FMapAVL`, the equivalence partition (`eq_partition`) is still scanned linearly on every `eqs_kill_zone`, and `FMapAVL` lacks hash-consed subtree sharing across Eva's widening/join lattice merges (`O(N)` per join instead of `O(changed)`).
   - **Target Fix:** Back both the equality dependency map and equivalence-class table with `Hptmap_core` + indexed zone-to-class reverse map so `eqs_kill_zone` touches only affected classes.

4. **Rank #4 — `verified-octagon` (`Octagons_core` two-level relation map without `Hptmap` sharing, `1.08x` median, `1.28x` wall / `2.87x` minor words / `2.01x` major words on `oscs_libspng`):**
   - **Evidence:** `2.87x` minor allocation and `2.01x` major allocation on `oscs_libspng`, `1.44x` RSS (`306 MiB` vs `213 MiB`).
   - **Root Cause:** Nested relation maps (`var -> var -> interval`) lack hash-consed subtree sharing during `join` and `is_included` across large local/global frames.
   - **Target Fix:** Migrate the outer and inner octagon maps to `Hptmap_core` with cached hash-consed inner maps.

5. **Rank #5 — `verified-gauges` & `verified-sign` (`FMapAVL` without O(1) physical-equality / `Hptmap` `decide_fast_inclusion`, `1.08x`-`1.09x` median wall, `1.35x` max on `libspng`, `1.59x` major words on `papabench`):**
   - **Evidence:** On `oscs_papabench` (`181` globals), `verified-sign` allocates `1.59x` major words and `1.28x` RSS; on `oscs_libspng`, `verified-gauges` takes `1.35x` wall time.
   - **Root Cause:** `FMapAVL` trees are structurally identical across unchanged globals at CFG joins, but without hash-consing (`Hptmap_core`) `join`/`is_included`/`equal`/`hash` still traverse shared unchanged branches and allocate fresh spine nodes, plus per-transfer OCaml<->core conversion adapters allocate short-lived `Z.t` / `Ival` wrappers.
   - **Target Fix:** Adopt `Hptmap_core` as the uniform backing map across all 8 verified Eva domains (eliminating per-node `hash`/`compare` traversals in `Datatype.Make_with_collections`) and avoid allocating intermediate lists in `cval_to_core` / `ival_to_core` on fast scalar paths.
