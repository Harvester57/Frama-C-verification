# Post-Phase-4 Real-World Benchmark Baseline & S1/S2 Bottleneck Profile

Datasets and tooling:
- Post-Phase-4 baseline report (`95bba40702` vs. vanilla `861727a356`): [`../reports/realworld_bench_v6_baseline_report.json`](../reports/realworld_bench_v6_baseline_report.json)
- Previous Stage B/C reference report (`3239f88e20` vs. vanilla `e9c3c961da`): [`../reports/realworld_bench_v5_stagec_report.json`](../reports/realworld_bench_v5_stagec_report.json)
- Machine-readable bottleneck & profiler dataset: [`./s2_bottleneck_profile.json`](./s2_bottleneck_profile.json)
- Profiler hook and campaign scripts: [`../../dropin-integration/eva_plugins/common/dropin_profile.ml`](../../dropin-integration/eva_plugins/common/dropin_profile.ml), [`./exec_prof.py`](./exec_prof.py), [`./run_s2_profiler.py`](./run_s2_profiler.py), [`./build_bottleneck_report.py`](./build_bottleneck_report.py)

## 1. Executive Summary

Running the 19-target real-world benchmark offline (`framac-realworld-corpus:local`, `--network=none`) against the Post-Phase-4 verified fork (`95bba40702`, compared symmetrically against clean upstream `master` `861727a356` built with `--release`) and profiling every remaining timeout and `>1.3x` slowdown with OCaml 5.5.2 `ITIMER_PROF` (`100 Hz` CPU callstacks) + `Gc.Memprof` (`1e-5` minor/major/promoted allocation callstacks) + `SIGTERM` flushing revealed **three severe, line-exact regressions** and **two secondary S1/S2 bottlenecks**:

1. **All 8 previous Eva `exit 124` timeouts remain**, plus **1 new `wp-and-slicing` timeout** (`oscs_jsmn`, vanilla `169.89s`), for **9 verified timeouts total**:
   - `full-domains-eva` (`6/19` timeouts, `13/19` completing): `oscs_chrony`, `oscs_jsmn`, `oscs_libspng`, `oscs_microstrain`, `oscs_miniz`, `oscs_x509_parser`.
   - `full-domains-eva-no-multidim` (`2/19` timeouts, `17/19` completing): `oscs_miniz`, `oscs_x509_parser`.
   - `wp-and-slicing` (`1/8` valid targets timing out, `7/8` completing): `oscs_jsmn`.
2. **Rank #1 (S2 Blocker — 55%–87% of CPU, 60%–86% of minor words across 5/8 Eva domains):** [`Dropin_bridge.Make_ptree_hc`](../../dropin-integration/eva_plugins/common/dropin_bridge.ml) hashes `Branch (p, b, _, _)` solely from `(p, b)` (key prefix and branching bit, ignoring values). Every state over the same variable set collides into a single `Weak.Make` bucket, degenerating `Weak_node.merge` into an O(N) linear scan that allocates a polymorphic variant via `P.destr` on every bucket slot. This single bug dominates `verified-multidim`, `verified-sign`, `verified-symbolic-locs`, `verified-bitwise`, and `verified-taint`.
3. **Rank #2 (S1 Blocker — 59%–73% of CPU in pure `cvalue` `core-eva-rte` & `oscs_jsmn` `wp-and-slicing`):** `Lmap_bitwise.Make_bitwise.of_bo` (`src/kernel/services/abstract_interp/lmap_bitwise.ml:238-260`) folds `LOffset.add_binding_intervals` over every interval in `bo'`, while `Offsetmap.Make_bitwise.add_binding_intervals` (`offsetmap.ml:2642-2655`) re-flattens and rebuilds the entire offsetmap tree on each step (and each `nNode` calls `Make_Generic_Lattice_Set.hash` which folds over `Hptset` instead of using O(1) `Set.hash`). This O(K^2 log K * |V|) loop pushed pure `core-eva-rte` (`cvalue`) to **15.89x** on `oscs_jsmn` (`32.93x` minor words), **13.93x** on `oscs_libspng` (`20.93x` minor words), and **4.93x** on `oscs_microstrain`.
4. **Rank #3 (WP Blocker — 89.1% of CPU, 99.2% of minor words on `oscs_papabench` `wp-and-slicing`):** `wp-gap-verified/rocq/Extract.v` extracts `nat` to OCaml `int` without `Extract Inlined Constant` for `Nat.{eqb,leb,ltb,min}`, causing `Wp_gap_core_rocq.Nat.eqb` (`src/verified_wp_gap_cores/wp_gap_core_rocq.ml:37-79`) to compare CIL `varinfo.vid` values via O(n) Peano unary recursion (2 closure allocations per decrement), driving **30.61x** wall slowdown and **510.40x** minor words on `oscs_papabench` (`122.57s` vs. `4.00s`) and **3.00x** wall / **26.94x** minor words on `mbedtls_core`.
5. **Rank #4 (S2 High — `verified-equality`):** Quadratic `Equality_core_rocq.insert_itv` (`10.9%` CPU / `18.1%` minor words on `oscs_libspng`), polymorphic `Hashtbl.hash` inside `Ephemeron.K1` `Tags` (`10.5%` CPU in `Obj.Ephemeron.get_key`), and uncached `api_eqd_join_fast_hc` / `api_eqd_is_included_hc` drive `3.40x` median standalone overhead and `>90s` timeouts on `oscs_x509_parser` and `oscs_miniz`.
6. **Rank #5 (S1/S2 Medium):** Kernel `Hptmap.Make_internal.intern_core` (`src/lib/utils/hptmap.ml:906-943`, `2.2%–7.8%` self CPU), defensive round-trip inclusion guards in `Dropin_bridge`, uncached `zone_of_mz` and missing empty-state fast paths in `verified_symbolic_locs.ml`, and `verified_multidim.ml`'s `Mem_hc` polymorphic hashing + `join_hook` product-sharing break.

---

## 2. Post-Phase-4 Baseline Results (`v5` Stage B/C vs. `v6` Post-Phase-4)

Environment: `framac-realworld-corpus:local` (`--network=none`), OCaml 5.5.2, Zarith 1.14, 32 x86-64 CPUs, 35 GiB RAM, `BENCH_JOBS=6`, verified fork build+install `62.428s`.

### 2.1 Profile-Level Summary (`verified / vanilla`)

| Profile | Completed (`v5 -> v6`) | Wall Median (`v5 -> v6`) | Wall Geomean (`v5 -> v6`) | Wall Max (`v5 -> v6`) | RSS Median (`v5 -> v6`) | Minor Words Med (`v5 -> v6`) | Major Words Med (`v5 -> v6`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `core-eva-rte` | `19/19 -> 19/19` | `0.9595x -> 1.5120x` | `0.7350x -> 2.2400x` | `1.1064x -> 15.8876x` | `1.0638x -> 1.1807x` | `1.0370x -> 1.5679x` | `1.0177x -> 1.1199x` |
| `full-domains-eva` | `13/19 -> 13/19` | `1.9549x -> 3.0137x` | `1.7471x -> 3.6764x` | `9.9174x -> 35.4010x` | `1.1183x -> 1.1850x` | `1.4391x -> 4.1469x` | `1.1674x -> 1.2166x` |
| `full-domains-eva-no-multidim` | `17/19 -> 17/19` | `1.3471x -> 2.7087x` | `1.2660x -> 2.9197x` | `2.1469x -> 9.8095x` | `1.1392x -> 1.1853x` | `1.3295x -> 2.5279x` | `1.3429x -> 1.2686x` |
| `wp-and-slicing` | `8/8 -> 7/8` | `0.9682x -> 1.5834x` | `0.8259x -> 2.5327x` | `1.0936x -> 30.6097x` | `1.0627x -> 1.1333x` | `1.0261x -> 4.2648x` | `1.0368x -> 1.0780x` |

### 2.2 All Verified Timeouts (`exit 124`, 9 Total: 8 Carried Over + 1 New)

| Target | Profile | Vanilla Wall | Verified Outcome | Status vs. `v5` | Primary Root Cause Rank(s) |
| :--- | :--- | ---: | :--- | :--- | :--- |
| `oscs_chrony` | `full-domains-eva` | `27.24s` | `exit 124` (>300s) | Remaining | Rank #1 (`Make_ptree_hc` `53.3%` CPU), Rank #4 |
| `oscs_jsmn` | `full-domains-eva` | `38.27s` | `exit 124` (>300s) | Remaining | Rank #1 (`68.0%` CPU), Rank #2 (`cvalue` `15.89x`) |
| `oscs_libspng` | `full-domains-eva` | `18.21s` | `exit 124` (>300s) | Remaining | Rank #1, Rank #2 (`cvalue` `13.93x`), Rank #4 |
| `oscs_microstrain` | `full-domains-eva` | `66.52s` | `exit 124` (>600s) | Remaining | Rank #1, Rank #2 (`cvalue` `250.19s`, `4.93x`) |
| `oscs_miniz` | `full-domains-eva` | `135.57s` | `exit 124` (>300s) | Remaining | Rank #1, Rank #2 (`cvalue` `2.68x`), Rank #4 |
| `oscs_x509_parser` | `full-domains-eva` | `28.30s` | `exit 124` (>300s) | Remaining | Rank #1 (`sign`/`symlocs`/`multidim`), Rank #4 |
| `oscs_miniz` | `full-domains-eva-no-multidim` | `107.87s` | `exit 124` (>300s) | Remaining | Rank #1 (`37.4%` CPU), Rank #2, Rank #4 |
| `oscs_x509_parser` | `full-domains-eva-no-multidim` | `12.57s` | `exit 124` (>300s) | Remaining | Rank #1 (`50.1%` CPU), Rank #4 (`equality` TO) |
| `oscs_jsmn` | `wp-and-slicing` | `169.89s` | `exit 124` (>300s) | **New regression** | Rank #2 (`Lmap_bitwise.add_binding` `73.0%` CPU) |

### 2.3 Top Completing Slowdowns (`>1.3x` Wall Ratio)

| Profile | Target | Vanilla | Verified | Wall Ratio | Minor Words | Major Words | RSS |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `full-domains-eva` | `tweetnacl_crypto` | `2.80s` | `99.22s` | **35.40x** | `40.81x` | `2.62x` | `1.29x` |
| `wp-and-slicing` | `oscs_papabench` | `4.00s` | `122.57s` | **30.61x** | `510.40x` | `1.21x` | `1.11x` |
| `core-eva-rte` | `oscs_jsmn` | `8.81s` | `139.96s` | **15.89x** | `32.93x` | `10.22x` | `1.44x` |
| `core-eva-rte` | `oscs_libspng` | `6.30s` | `87.72s` | **13.93x** | `20.93x` | `3.08x` | `1.39x` |
| `full-domains-eva` | `oscs_2048` | `1.98s` | `26.80s` | **13.56x** | `25.92x` | `2.64x` | `1.27x` |
| `full-domains-eva` | `oscs_libyaml` | `24.22s` | `268.01s` | **11.07x** | `13.06x` | `1.85x` | `1.18x` |
| `full-domains-eva-no-multidim` | `oscs_chrony` | `17.77s` | `174.28s` | **9.81x** | `8.90x` | `2.20x` | `1.18x` |
| `full-domains-eva-no-multidim` | `oscs_2048` | `1.55s` | `10.36s` | **6.68x** | `3.44x` | `1.38x` | `1.25x` |
| `full-domains-eva-no-multidim` | `oscs_jsmn` | `21.70s` | `125.14s` | **5.77x** | `8.83x` | `3.23x` | `1.53x` |
| `full-domains-eva-no-multidim` | `oscs_libspng` | `13.87s` | `78.23s` | **5.64x** | `7.79x` | `1.93x` | `1.48x` |
| `full-domains-eva-no-multidim` | `oscs_microstrain` | `43.82s` | `240.13s` | **5.48x** | `7.41x` | `3.39x` | `1.70x` |
| `full-domains-eva` | `oscs_genann` | `4.64s` | `24.73s` | **5.33x** | `9.15x` | `1.72x` | `1.22x` |
| `core-eva-rte` | `oscs_microstrain` | `50.71s` | `250.19s` | **4.93x** | `8.17x` | `4.31x` | `1.39x` |
| `core-eva-rte` | `tweetnacl_crypto` | `1.15s` | `5.28s` | **4.58x** | `1.58x` | `1.16x` | `1.20x` |
| `full-domains-eva` | `oscs_papabench` | `6.47s` | `25.21s` | **3.89x** | `5.38x` | `1.36x` | `1.20x` |
| `full-domains-eva` | `mbedtls_core` | `7.32s` | `23.32s` | **3.19x** | `4.56x` | `1.22x` | `1.14x` |
| `full-domains-eva` | `sqlite_core_50k` | `6.21s` | `18.72s` | **3.01x** | `4.15x` | `1.33x` | `1.24x` |
| `wp-and-slicing` | `mbedtls_core` | `6.70s` | `20.10s` | **3.00x** | `26.94x` | `1.12x` | `1.11x` |

---

## 3. Per-Domain Ablation Matrix (12 Primary Targets x 8 Verified Domains)

Each cell below reports `verified / vanilla` wall-time ratio under a `90s` guard (`TO` = verified exceeded `90s` while vanilla completed). The `cvalue` column isolates S1 kernel/`cvalue`/`Hptmap_core` overhead; the 8 domain columns isolate `cvalue,verified-<d>` vs. `cvalue,<d>`.

| Target | `cvalue` (S1) | `sign` | `equality` | `symbolic-locs` | `taint` | `octagon` | `gauges` | `bitwise` | `multidim` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `oscs_chrony` | `1.46x` | `1.80x` | `3.15x` | `1.93x` | `1.48x` | `1.62x` | `1.47x` | `1.47x` | **TO** |
| `oscs_jsmn` | `7.62x` | `6.98x` | `6.51x` | `8.30x` | `7.78x` | `6.71x` | `6.41x` | `7.94x` | **TO** |
| `oscs_libspng` | `7.97x` | `8.03x` | `6.09x` | `6.31x` | `6.22x` | `6.01x` | `6.58x` | `5.98x` | `6.22x` |
| `oscs_microstrain` | **TO** | **TO** | **TO** | **TO** | **TO** | **TO** | **TO** | **TO** | **TO** |
| `oscs_miniz` | `3.53x` | **TO** | **TO** | **TO** | **TO** | **TO** | **TO** | **TO** | **TO** |
| `oscs_x509_parser` | `2.03x` | **7.37x** | **TO** | **TO** | `2.19x` | `3.13x` | `3.37x` | `3.51x` | **TO** |
| `tweetnacl_crypto` | `2.26x` | `2.40x` | `3.40x` | `3.53x` | `2.59x` | `2.40x` | `2.24x` | `2.43x` | **TO** |
| `oscs_2048` | `2.46x` | `2.47x` | `3.61x` | `2.61x` | `2.49x` | `2.51x` | `3.30x` | `3.03x` | **8.69x** |
| `oscs_libyaml` | `2.99x` | `3.41x` | `3.71x` | `3.15x` | `2.41x` | `2.42x` | `1.88x` | `2.04x` | **TO** |
| `oscs_genann` | `2.05x` | `2.22x` | `3.26x` | `2.14x` | `1.97x` | `1.84x` | `1.82x` | `1.72x` | `3.13x` |
| `oscs_papabench` | `1.42x` | `2.13x` | `1.65x` | `1.79x` | `1.41x` | `1.57x` | `1.47x` | `1.60x` | `2.99x` |
| `mbedtls_core` | `1.97x` | `2.04x` | `2.18x` | `2.94x` | `2.00x` | `2.05x` | `2.01x` | `2.15x` | `3.47x` |
| **Completed Median** | **2.26x** | **2.43x** | **3.40x** | **2.94x** | **2.30x** | **2.41x** | **2.13x** | **2.29x** | **3.47x** |
| **Timeouts (`>90s`)** | `1/12` | `2/12` | `3/12` | `3/12` | `2/12` | `2/12` | `2/12` | `2/12` | **7/12** |

### Leave-One-Out (LOO) Ablation on the 6 `full-domains-eva` Timeout Targets (`90s` Guard)

Dropping any single domain (`minus-sign`, ..., `minus-multidim`) still exceeds `90s` on all 6 timeout targets (`48/48` LOO runs hit `exit 124` at `90s`). This confirms that **multiple overlapping bottlenecks** act simultaneously on those 6 targets:
- On `oscs_jsmn`, `oscs_libspng`, `oscs_microstrain`, and `oscs_miniz`, the S1 `Lmap_bitwise.of_bo` regression (Rank #2) already consumes `29s–250s` in pure `cvalue` alone.
- On `oscs_x509_parser` and `oscs_chrony`, BOTH `Make_ptree_hc` hash collisions (Rank #1, active in `multidim`, `sign`, `symbolic-locs`, `bitwise`, `taint`) AND `verified-equality` (Rank #4) independently push runtimes past `90s`–`300s`.

---

## 4. Ranked Bottleneck Analysis & Wave 2 (`eva-opt`) Action Plan

### Rank #1 [S2 Blocker]: `Dropin_bridge.Make_ptree_hc` Hash Collisions & `P.destr` Variant Churn

- **Affected Domains (5/8):** `verified-multidim`, `verified-sign`, `verified-symbolic-locs`, `verified-bitwise`, `verified-taint`.
- **Exact Code Sites:**
  - [`dropin-integration/eva_plugins/common/dropin_bridge.ml`](../../dropin-integration/eva_plugins/common/dropin_bridge.ml) (fork `plugins/verified_eva_domains/src/dropin_bridge.ml:686-731`): `Make_ptree_hc.root_hash` (line 689), `Make_ptree_hc.node_hash` (line 695), `Make_ptree_hc.Weak_node.equal` (line 704), `Make_ptree_hc.intern` (line 723).
  - Adapter `pt_destr` callbacks: `verified_multidim.ml:17`, `verified_sign.ml:114`, `verified_symbolic_locs.ml:23`, `verified_bitwise.ml:185`, `verified_taint.ml:38`.
- **Empirical CPU & Allocation Profile:**
  - `tweetnacl_crypto` (`single-multidim`, `37.28s` vs. `1.15s`): **`52.7%` self CPU** in `weak.ml` (`37.1%` `Weak.get`, `8.9%` `Weak.Make.merge`, `6.5%` `Weak.Make.find_aux`) + **`34.0%` self CPU** in `Verified_multidim.pt_destr@verified_multidim.ml:17` = **`86.7%` total CPU**; **`85.7%` minor words** in `pt_destr` and **`68.5%` promoted words** in `Weak.get`.
  - `tweetnacl_crypto` (`full-domains-eva`, `99.22s` vs. `2.80s`, `35.40x`): **`75.6%` self CPU** (`42.4%` `weak.ml` + `29.9%` `pt_destr` + `3.3%` `dropin_bridge.ml:689`) and **`78.6%` minor words** in `pt_destr`.
  - `oscs_chrony` (`full-domains-eva`, TO): **`53.3%` self CPU** (`28.7%` `weak.ml` + `24.6%` `verified_multidim.ml:17`), **`56.7%` minor words**.
  - `oscs_jsmn` (`full-domains-eva`, TO): **`68.0%` self CPU** (`36.6%` `weak.ml` + `28.6%` `verified_multidim.ml:17` + `2.8%` `dropin_bridge.ml`).
  - `oscs_x509_parser` (`single-sign`, `27.85s` vs. `3.78s`, `7.37x`): **`65.3%` self CPU** (`38.3%` `weak.ml` + `27.0%` `verified_sign.ml:114`).
  - `oscs_x509_parser` (`single-symbolic-locs`, TO): **`75.0%` self CPU** (`36.2%` `weak.ml` + `22.8%` `dropin_bridge.ml:689,695` + `16.0%` `verified_symbolic_locs.ml:23`).
  - `oscs_x509_parser` (`full-domains-eva-no-multidim`, TO): **`50.1%` self CPU** (`26.1%` `weak.ml` + `11.1%` `verified_sign.ml:114` + `8.4%` `dropin_bridge.ml:689,695` + `4.5%` `verified_symbolic_locs.ml:23`), **`55.9%` minor words** in `destr`.
  - `oscs_miniz` (`full-domains-eva-no-multidim`, TO): **`37.4%` self CPU**, **`36.6%` minor words** in `sign`/`symbolic-locs` `destr`.
- **Root Cause:**
  1. `Make_ptree_hc.root_hash` (`dropin_bridge.ml:690`) computes `mix_pt (mix_pt 2 (Z.hash p)) (Z.hash b)` for any `Branch`, discarding child hashes and leaf values. Any Patricia tree with depth >= 2 over the same set of variable IDs produces the exact same `node_hash`, collapsing thousands of distinct loop/branch states into one `Weak.Make` bucket.
  2. `Weak_node.equal` (`dropin_bridge.ml:704`) calls `P.destr a, P.destr b` on every element of that collision chain, allocating a fresh polymorphic variant `` `Branch (p, b, l, r) `` on the minor heap per comparison.
  3. None of the 5 adapters cache binary lattice operations (`join`, `is_included`, `widen`, `narrow`) by `(tag_a, tag_b)`.
- **Concrete Wave 2 Fix (`eva-opt`):**
  1. Replace `root_hash`/`node_hash` in `Dropin_bridge.Make_ptree_hc` with O(1) child-tag hashing: assign canonical integer tags immediately upon interning (or use bounded value-sampling matching `verified_gauges.ml:29-42`, better yet: `mix4 (Z.hash p) (Z.hash b) (tag_imm l) (tag_imm r)` using O(1) child tags, or canonical wrapper nodes carrying inline `(tag, hash)` as in `src/lib/utils/hptmap.ml:90-95`).
  2. Remove polymorphic variant allocation (`P.destr`) from `Weak_node.equal` and `node_hash`: pass direct zero-allocation `equal_node` / `hash_node` / `is_empty` functions into `Make_ptree_hc` so `Branch`/`Leaf` constructors are matched directly without heap allocation.
  3. Add a bounded direct-mapped `Binary_cache` (keyed by `(tag_a, tag_b)`) in `Dropin_bridge` and wrap `join`, `is_included`, `widen`, and `narrow` across all 8 verified Eva domains.

---

### Rank #2 [S1 Blocker]: `Lmap_bitwise.Make_bitwise.of_bo` -> `Offsetmap.Make_bitwise.add_binding_intervals` O(K^2 log K * |V|) Regression

- **Affected Profiles:** `core-eva-rte` (pure `cvalue`), `wp-and-slicing` (`oscs_jsmn` new timeout), and all Eva multi-domain profiles (fixed 3x–16x floor).
- **Exact Code Sites (in `frama-c-verified` / `dropin-integration/`):**
  - `src/kernel/services/abstract_interp/lmap_bitwise.ml:238-260` (`Make_bitwise.of_bo`) and `lmap_bitwise.ml:333-358` (`Make_bitwise.add_binding`).
  - `src/kernel/services/abstract_interp/offsetmap.ml:2597-2610` (`Make_bitwise.of_bo`), `offsetmap.ml:2642-2655` (`Make_bitwise.add_binding_intervals`), `offsetmap.ml:318,353-354` (`Make.hash_internal`, `Make.nNode`).
  - `src/kernel/services/abstract_interp/abstract_interp.ml:38-42` (`Make_Generic_Lattice_Set.hash`).
- **Empirical CPU & Allocation Profile:**
  - `oscs_jsmn` (`core-eva-rte`: `139.96s` vs. `8.81s`, **15.89x wall**, **32.93x minor words**, **10.22x major words**): **`70.2%` inclusive CPU** in `Lmap_bitwise.add_binding -> of_bo -> Offsetmap.add_binding_intervals -> Offsetmap.of_bo -> nNode`, breaking down to **`45.9%` self CPU** in `offsetmap.ml`, **`11.1%`** in `weak.ml`, **`8.9%`** in `Make_Generic_Lattice_Set.hash.f@abstract_interp.ml:41`, and **`6.2%`** in `Hptmap_core_rocq.pt_fold@hptmap_core_rocq.ml:333`.
  - `oscs_libspng` (`core-eva-rte`: `87.72s` vs. `6.30s`, **13.93x wall**, **20.93x minor words**): **`49.5%` self CPU** in `offsetmap.ml` + **`11.6%`** in `abstract_interp.ml` + **`10.5%`** in `weak.ml`.
  - `oscs_microstrain` (`core-eva-rte`: `250.19s` vs. `50.71s`, **4.93x wall**, **8.17x minor words**): **`58.7%` inclusive CPU** in `Scope__Datascope.compute -> Lmap_bitwise.add_binding -> of_bo -> Offsetmap.add_binding_intervals`.
  - `oscs_jsmn` (`wp-and-slicing`: **new `exit 124` timeout**, vanilla `169.89s`): **`73.0%` inclusive CPU** in the exact same `Lmap_bitwise.add_binding -> of_bo` stack.
- **Root Cause:**
  1. `Lmap_bitwise.add_binding` converts `LOffset.t -> bit_offsetmap`, calls `MC.api_lmb_add_binding_base_step`, and calls `Lmap_bitwise.of_bo` (`lmap_bitwise.ml:252-260`), which loops over all `K` intervals calling `LOffset.add_binding_intervals`.
  2. Each call to `Offsetmap.Make_bitwise.add_binding_intervals` (`offsetmap.ml:2652-2654`) re-converts the accumulator via `to_bo`, runs `MC_core.api_bo_add_iset`, and rebuilds the entire offsetmap tree via `Offsetmap.Make_bitwise.of_bo` (`add_node` / `nNode`), turning one update into O(K^2 log K) `nNode` calls.
  3. Each `nNode` hashes `V` via `Make_Generic_Lattice_Set.hash` (`abstract_interp.ml:41`), which calls `Set.fold (fun v acc -> 67 * acc + V.hash v) s 17` (O(|V|) `Hptmap_core_rocq.pt_fold`) instead of O(1) `Set.hash s`.
- **Concrete Wave 2 Fix (`eva-opt`):**
  1. Expose `Offsetmap.Make_bitwise.of_bo` in `Offsetmap_sig.S_bitwise` (or call `LOffset.add_binding_intervals` once directly from `Lmap_bitwise.add_binding` when a base is already bound, and build `of_bo` in one O(K) pass via `add_node`), eliminating the nested quadratic loop.
  2. Replace `Set.fold` in `Abstract_interp.Make_Generic_Lattice_Set.hash` (`abstract_interp.ml:38-42`) with `Set.hash s` (O(1) hash-consed `Hptset` ID), removing `8.9%–11.6%` self CPU and `11.2%` minor allocations in `Hptmap_core_rocq.pt_fold`.

---

### Rank #3 [WP Blocker]: `Wp_gap_core_rocq.Nat.{eqb,leb,ltb,min}` Peano Unary Extraction

- **Affected Profile:** `wp-and-slicing`.
- **Exact Code Sites:**
  - `wp-gap-verified/rocq/Extract.v` (missing `Extract Inlined Constant` directives).
  - `src/verified_wp_gap_cores/wp_gap_core_rocq.ml:37-79` (`Nat.eqb`, `Nat.leb`, `Nat.ltb`, `Nat.min`) called via `lookup_ra@651 <- tu_global_addrof@713 <- Wp__RefUsage.get_verified@plugins/wp/src/RefUsage.ml:1061`.
- **Empirical CPU & Allocation Profile:**
  - `oscs_papabench` (`wp-and-slicing`: `122.57s` vs. `4.00s`, **30.61x wall**, **510.40x minor words**): **`89.11%` self CPU** (`61.1%` line 39 + `27.9%` line 47) and **`99.2%` of all `107.51 Gw` minor allocations** in `Wp_gap_core_rocq.Nat.eqb`.
  - `mbedtls_core` (`wp-and-slicing`: `20.10s` vs. `6.70s`, **3.00x wall**, **26.94x minor words**): **`51.44%` self CPU** and **`91.8%` of all `42.96 Gw` minor allocations** in `Wp_gap_core_rocq.Nat.eqb`.
- **Root Cause:** `wp-gap-verified/rocq/Extract.v` maps `nat` to OCaml `int` without inlining `Nat.eqb`, `Nat.leb`, `Nat.ltb`, and `Nat.min`, causing every equality comparison on a CIL `varinfo.vid` to recurse `vid` times allocating 2 closures per step.
- **Concrete Fix:** Add the 4 already-probed directives (`Extract Inlined Constant Nat.eqb => "(=)"`, `Nat.leb => "(<=)"`, `Nat.ltb => "(<)"`, `Nat.min => "min"`) to `wp-gap-verified/rocq/Extract.v`, replay `wp-gap-verified`, and sync. Expected recovery: `oscs_papabench` `122.57s -> ~4.2s` (~29x speedup).

---

### Rank #4 [S2 High]: `verified-equality` Quadratic `insert_itv`, `Hashtbl.hash` Ephemerons, & Uncached Joins

- **Affected Domain:** `verified-equality` (standalone median `3.40x` ver/van across 12 targets; `3/12` timeouts at `90s`: `oscs_x509_parser`, `oscs_miniz`, `oscs_microstrain`; `2.36x` incremental over verified `cvalue` on `oscs_chrony`).
- **Exact Code Sites:**
  - `plugins/verified_eva_domains/src/verified_equality.ml:39-43,120-124,182` (`Make_hc.Tags` and `Make_ptree_hc.Tags` keying `Ephemeron.K1` on `(==)` with polymorphic `let hash = Hashtbl.hash`; `Dep_hc.hash` invoking `Sym_hc.tag_of` and `Zone_hc.tag_of`).
  - `plugins/verified_eva_domains/src/verified_equality.ml:273-286` (`zone_of_uncached`) and `plugins/verified_eva_domains/cores/equality_core_rocq.ml:511-520` (`insert_itv`), `191` (`pt_find`), `1049` (`lex_cmp`).
  - `plugins/verified_eva_domains/src/verified_equality.ml:394-398` (uncached `is_included`, `join`, `widen`, `narrow`).
- **Empirical CPU & Allocation Profile:**
  - `oscs_libspng` (`single-equality`, TO at `40s`): **`10.9%` self CPU** / **`18.1%` minor words** / **`6.7%` promoted words** in `Equality_core_rocq.insert_itv@equality_core_rocq.ml:518`, plus **`10.5%` self CPU** in `Obj.Ephemeron.get_key <- Make_hc.tag_of@verified_equality.ml:56 <- Dep_hc.hash@verified_equality.ml:182`.
  - `oscs_x509_parser` (`single-equality`, TO at `90s`): **`11.1%` self CPU** in `equality_core_rocq.ml` (`6.4%` `pt_find@191 <- eqs_find`), `6.4%` `weak.ml`, `2.4%` `Ephemeron.get_key`.
- **Concrete Wave 2 Fix (`eva-opt`):**
  1. Replace `let hash = Hashtbl.hash` in `Make_hc.Tags` and `Make_ptree_hc.Tags` (`verified_equality.ml:42,123`) with O(1) structural/child-tag hashing and avoid repeated `Ephemeron` probes inside `Eqs_hc.hash`/`Dep_hc.hash`.
  2. In `zone_of_uncached` (`verified_equality.ml:279-284`), construct `C.ZMap` and `C.IItvList` directly from `Dropin_bridge.zone_to_core`'s already-sorted output instead of folding `C.insert_itv` and `C.z_join` quadratically; replace repeated `insert_itv` in `Equality_core.itv_join` with an O(N+M) sorted-list merge.
  3. Add bounded binary-op caching on `(Eqs_hc.tag_of, Dep_hc.tag_of)` for `api_eqd_join_fast_hc` and `api_eqd_is_included_hc`.

---

### Rank #5 [S1/S2 Medium]: `Hptmap.intern_core`, `Dropin_bridge` Round-Trip Checks, & Missing Empty-State Fast Paths

- **Affected Domains:** `cvalue`, `verified-multidim`, `verified-symbolic-locs`, `verified-octagon`, `verified-gauges`.
- **Exact Code Sites:**
  - `src/lib/utils/hptmap.ml:906-943` (`Make_internal.resolve`, `rebuild`, `intern_core`): `2.2%–7.8%` self CPU across all verified targets (`7.8%` self / `15.4%` file total on `oscs_x509_parser :: single-octagon`, which already avoids Rank #1 via `sample_hash`).
  - `plugins/verified_eva_domains/src/dropin_bridge.ml:164,205,305,392`: `ival_to_bounds`, `fval_to_bits`, `zone_to_core`, and `cval_to_core_checked` reconstruct the full Frama-C abstract value on every call to verify round-trip inclusion.
  - `plugins/verified_eva_domains/src/verified_symbolic_locs.ml:218,220,350-351`: `cval_of_v` runs `v_back` + `V.equal` on every valuation entry; `zone_of_mz` is uncached (unlike `verified_equality` and `verified_octagon`); `extract_expr` / `extract_lval` lower `raw_of_exp` even when `state == C.api_top`.
  - `plugins/verified_eva_domains/src/verified_multidim.ml:27-37,349-355,464-479`: `Mem_hc` uses polymorphic `=` / `Hashtbl.hash` inside `entry_hash`; `extract_lval` does not short-circuit on `state.cm_map == C.Empty`; `join_hook` unconditionally executes `set Domain.key C.api_glue_cm_top` on both sides even when `a == b` or `equal_state sa sb` (breaking `Product.join` physical-equality shortcuts and allocating fresh `eval_side` closures).
- **Concrete Wave 2 Fix (`eva-opt`):**
  1. `verified_multidim.ml`: short-circuit `join_hook` when `a == b` (return `a`) and skip `eval_side` / `set Domain.key top` when `equal_state sa sb`; fast-path `extract_lval` when `state.cm_map == C.Empty`; replace `Hashtbl.hash m` in `entry_hash` with an O(1) `Mem_hc.tag_of`.
  2. `verified_symbolic_locs.ml`: guard `extract_expr`/`extract_lval` with `if state.C.sl_values == C.Empty then top_query`; memoize `zone_of_mz` via `Dropin_bridge.Make_project_ephemeron_cache`.
  3. `dropin_bridge.ml`: bypass round-trip reconstruction on exact singleton/bounded-interval fast paths in `ival_to_bounds` and cache `zone_to_core` via `Make_project_ephemeron_cache`.
  4. `src/lib/utils/hptmap.ml:906-943`: streamline `intern_core` for single-path updates to avoid `fr.fresh` list allocation and redundant trail rescans.

---

## 5. `dropin_profile.ml` Profiler Enhancements

[`../../dropin-integration/eva_plugins/common/dropin_profile.ml`](../../dropin-integration/eva_plugins/common/dropin_profile.ml) was upgraded while remaining 100% pure OCaml standard library (verified to compile cleanly with zero warnings under `-w +a-4-9-40-41-42-44-45-70` in both standalone `ocamlfind ocamlopt -shared` and `-package frama-c.kernel` modes):

- **Zero overhead when unset:** When neither `DROPIN_GC_OUT` nor `DROPIN_PROFILE_OUT` is set, zero signal handlers, GC alarms, or `Gc.Memprof` hooks are installed (`enabled = false`).
- **Backward-compatible `DROPIN_GC_OUT` mode:** Preserves exact `analyze_bench.py` JSON schema (`minor_words`, `promoted_words`, `major_words`, `minor_collections`, `major_collections`, `compactions`, `heap_words`, `top_heap_words`, plus additive `cpu_time_s`).
- **Deep `DROPIN_PROFILE_OUT` mode:** Combines `ITIMER_PROF` / `SIGPROF` CPU callstack sampling (via [`./exec_prof.py`](./exec_prof.py)), `Gc.Memprof` minor/major/promoted allocation callstack attribution, major-GC time-series snapshots, programmatic `Dropin_profile.{time,record_span,incr_counter}` hooks, and `SIGTERM`/`SIGINT` flushing so timed-out (`exit 124`) runs emit complete profiles.
