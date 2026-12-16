# Track 2 Wave 2: Profile-Driven S1/S2/WP Optimization Summary

Comparison of the 19-target real-world benchmark between the pre-optimization baseline ([`realworld_bench_v6_baseline_report.json`](../reports/realworld_bench_v6_baseline_report.json)) and the Wave 2 optimized build ([`realworld_bench_v6_optimized_report.json`](../reports/realworld_bench_v6_optimized_report.json)), targeting the five ranked bottlenecks identified in [`s2_bottleneck_profile.md`](./s2_bottleneck_profile.md).

## 1. Executive Summary

- **Timeouts reduced from `9` to `6`** (300 s hard timeout guard, 68 `(target, profile)` pairs total):
  - Eliminated `oscs_jsmn` (`wp-and-slicing`: `>300s -> 244.72s`, `1.67x` vanilla).
  - Eliminated `oscs_jsmn` (`full-domains-eva`: `>300s -> 128.95s`, `3.30x` vanilla).
  - Eliminated `oscs_libspng` (`full-domains-eva`: `>300s -> 193.17s`, `10.42x` vanilla).
  - **`wp-and-slicing` now has `0` verified timeouts** (`8/8` vanilla-passing targets complete, max ratio `1.67x`, down from `30.61x`).
  - **`core-eva-rte` remains at `0` timeouts** with max wall ratio cut from `15.89x` to `2.76x` and geomean from `2.24x` to `1.45x`.
- **Bit-exact precision and soundness parity**:
  - Across all **56/56** overlapping passing `(target, profile)` pairs (`81,518` evaluated properties, `21,857` alarms, `51` WP goals proved), the optimized build produces **0** differences in `property_statuses`, `eva_wp`, `property_diff_summary`, `axis1_soundness.soundness_events` (`52/52` identical), and `axis1_soundness.reverse_events` (`49/49` identical).
  - All `18/18` functional subsystem gates in `run_fork_assessment.py` pass with `0` crashes, `test_dropin_bridge.ml` passes `1211/1211`, `wp-gap-verified` passes `6/6` Rocq gates and differential suite (`exit 0`), and static `wiring_audit` reports `0` Class `A1`/`A2` regressions (`results_native == 0` on every modified core-delegating adapter and kernel wrapper).

## 2. Profile-Level Comparison (`v6_baseline` vs `v6_optimized`)

Ratios are `verified / vanilla` wall time and GC allocation ratios from `axis3_scaling.by_profile`. Overlapping-only figures restrict each profile to pairs that completed in both `v6_baseline` and `v6_optimized`.

| Profile | Passing (`base -> opt`) | Timeouts (`base -> opt`) | Wall Median (`base -> opt`) | Wall Geomean (`base -> opt`) | Wall Max (`base -> opt`) | Overlap Max (`base -> opt`) | Minor Words Median (`base -> opt`) | RSS Median (`base -> opt`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `core-eva-rte` | `19 -> 19` | `0 -> 0` | `1.51x -> 1.36x` | `2.24x -> 1.45x` | `15.89x -> 2.76x` | `15.89x -> 2.76x` | `1.57x -> 1.45x` | `1.18x -> 1.16x` |
| `wp-and-slicing` | `7 -> 8` | `1 -> 0` | `1.58x -> 1.19x` | `2.53x -> 1.23x` | `30.61x -> 1.67x` | `30.61x -> 1.33x` | `4.26x -> 1.30x` | `1.13x -> 1.15x` |
| `full-domains-eva` | `13 -> 15` | `6 -> 4` | `3.01x -> 2.63x` | `3.68x -> 2.68x` | `35.40x -> 10.42x` | `35.40x -> 5.93x` | `4.15x -> 1.72x` | `1.19x -> 1.18x` |
| `full-domains-eva-no-multidim` | `17 -> 17` | `2 -> 2` | `2.71x -> 2.71x` | `2.92x -> 2.49x` | `9.81x -> 8.24x` | `9.81x -> 8.24x` | `2.53x -> 1.76x` | `1.19x -> 1.18x` |

## 3. Per-Domain Ablation Summary (8 Domains x 4 Targets = 32 Runs)

Every one of the 8 verified Eva domains reduced its worst-case (`max`) wall ratio across the ablation suite (`freertos_kernel`, `oscs_libspng`, `oscs_papabench`, `sqlite_core_50k`), with zero crashes:

| Domain | Wall Median (`base -> opt`) | Wall Max (`base -> opt`) | Minor Words Median (`base -> opt`) | RSS Median (`base -> opt`) |
| --- | ---: | ---: | ---: | ---: |
| `multidim` | `2.34x -> 1.51x` | `6.07x -> 1.66x` | `3.60x -> 1.18x` | `1.16x -> 1.14x` |
| `sign` | `1.71x -> 1.36x` | `4.45x -> 1.78x` | `2.45x -> 1.32x` | `1.14x -> 1.14x` |
| `bitwise` | `1.49x -> 1.50x` | `6.05x -> 1.80x` | `1.42x -> 1.32x` | `1.14x -> 1.15x` |
| `taint` | `1.37x -> 1.32x` | `4.33x -> 1.83x` | `1.39x -> 1.32x` | `1.13x -> 1.15x` |
| `gauges` | `1.34x -> 1.35x` | `4.53x -> 1.87x` | `1.40x -> 1.32x` | `1.13x -> 1.14x` |
| `symbolic-locs` | `1.52x -> 1.50x` | `4.47x -> 2.03x` | `1.59x -> 1.32x` | `1.14x -> 1.15x` |
| `octagon` | `1.39x -> 1.37x` | `4.07x -> 2.40x` | `1.39x -> 1.31x` | `1.14x -> 1.15x` |
| `equality` | `1.56x -> 1.54x` | `4.46x -> 2.56x` | `1.55x -> 1.49x` | `1.18x -> 1.19x` |

## 4. Top Measured Speedups & Eliminated Timeouts

| Target | Profile | Vanilla Wall | `v6_baseline` Wall (Ratio) | `v6_optimized` Wall (Ratio) | Speedup |
| --- | --- | ---: | ---: | ---: | ---: |
| `oscs_papabench` | `wp-and-slicing` | `4.07 s` | `122.57 s` (`30.61x`) | `5.40 s` (`1.33x`) | `22.69x` |
| `oscs_libspng` | `core-eva-rte` | `6.42 s` | `87.72 s` (`13.93x`) | `12.13 s` (`1.89x`) | `7.23x` |
| `tweetnacl_crypto` | `full-domains-eva` | `2.91 s` | `99.22 s` (`35.40x`) | `15.29 s` (`5.25x`) | `6.49x` |
| `oscs_jsmn` | `core-eva-rte` | `9.18 s` | `139.96 s` (`15.89x`) | `21.94 s` (`2.39x`) | `6.38x` |
| `oscs_libyaml` | `full-domains-eva` | `20.80 s` | `268.01 s` (`11.07x`) | `67.36 s` (`3.24x`) | `3.98x` |
| `tweetnacl_crypto` | `core-eva-rte` | `1.19 s` | `5.28 s` (`4.58x`) | `1.70 s` (`1.43x`) | `3.11x` |
| `mbedtls_core` | `wp-and-slicing` | `6.30 s` | `20.10 s` (`3.00x`) | `7.45 s` (`1.18x`) | `2.70x` |
| `oscs_microstrain` | `core-eva-rte` | `37.39 s` | `250.19 s` (`4.93x`) | `103.28 s` (`2.76x`) | `2.42x` |
| `mbedtls_core` | `core-eva-rte` | `4.78 s` | `15.27 s` (`2.94x`) | `6.52 s` (`1.36x`) | `2.34x` |
| `oscs_2048` | `full-domains-eva` | `2.06 s` | `26.80 s` (`13.56x`) | `12.20 s` (`5.93x`) | `2.20x` |
| `oscs_jsmn` | `full-domains-eva` | `39.07 s` | `Timeout (>300 s)` | `128.95 s` (`3.30x`) | `>2.33x` (timeout eliminated) |
| `oscs_libspng` | `full-domains-eva` | `18.54 s` | `Timeout (>300 s)` | `193.17 s` (`10.42x`) | `>1.55x` (timeout eliminated) |
| `oscs_jsmn` | `wp-and-slicing` | `146.94 s` | `Timeout (>300 s)` | `244.72 s` (`1.67x`) | `>1.23x` (timeout eliminated) |

## 5. Precision and Soundness Audit

All Wave 2 optimizations are purely algorithmic and representation-level (O(1) bounded leaf-sampling hash functions, zero-allocation hash-consing matchers, project-scoped direct-mapped binary-operation caches keyed by canonical integer tags, sorted interval coalescing, and already-probed `Nat` extraction inlining). No abstract transfer function, widening threshold, or Rocq theorem was weakened.

- **Overlapping passing pairs (`56/56`)**:
  - `property_statuses` identical on `56/56` pairs (`81,518` total property evaluations).
  - `eva_wp` identical on `56/56` pairs (`21,857` total alarms vs `21,857` in `v6_baseline` and `21,609` in vanilla; `51` WP goals proved vs `51`; `0` WP unsound diagnostics).
  - `axis1_soundness` identical on `52/52` overlapping `soundness_events` and `49/49` overlapping `reverse_events`.
- **Newly completing pairs (`3/3`, previously timed out in `v6_baseline`)**:
  - `oscs_jsmn` / `wp-and-slicing`: exact match with vanilla (`56` alarms, `1216/1220` statements reached, `2/2` WP goals proved, `0` WP unsound diagnostics).
  - `oscs_jsmn` / `full-domains-eva`: `45` alarms vs vanilla `44` (`+1` conservative uninitialized-access alarm, `0` sure alarms, `0` WP unsound diagnostics).
  - `oscs_libspng` / `full-domains-eva`: `211` alarms vs vanilla `209` (`+2` conservative alarms: `+1` uninitialized, `+1` escaping; exact `1974/2551` statements reached and `1` sure alarm match).

## 6. Implemented Optimizations (Ranks #1-#5)

1. **Rank #1 (`Dropin_bridge.Make_ptree_hc_fast` & `Make_binary_cache`)**: Replaced `(p, b)`-only `Branch` hashing and allocating `P.destr` polymorphic-variant calls across [`dropin_bridge.ml`](../../dropin-integration/eva_plugins/common/dropin_bridge.ml) and the verified Eva adapters (`verified_multidim`, `verified_sign`, `verified_symbolic_locs`, `verified_bitwise`, `verified_taint`) with zero-allocation constructor dispatch, bounded leaf-sampling `sample_hash`, and project-scoped direct-mapped binary caches (`Make_domain_caches`) for `is_included`, `join`, `widen`, and `narrow` (also deployed on `verified_equality`, `verified_octagon`, and `verified_gauges`). Fixed a latent hash-collision bug in [`verified_symbolic_locs.ml`](../../dropin-integration/eva_plugins/verified_symbolic_locs/verified_symbolic_locs.ml) where `hash_klist` ignored value payloads.
2. **Rank #2 (`kernel_v11_patch` `Lmap_bitwise` & `Offsetmap`)**: Added tail-recursive `coalesce_bo` inside `Offsetmap.Make_bitwise.of_bo` ([`cvalue_offsetmap_v11.patch`](../../dropin-integration/kernel_v11_patch/patches/cvalue_offsetmap_v11.patch)) and updated [`model_lmap_v11.patch`](../../dropin-integration/kernel_v11_patch/patches/model_lmap_v11.patch) so bound-base updates and multi-interval joins dispatch in a single `O(K log K)` pass through `LOffset.add_binding_intervals`/`LOffset.join` while keeping `api_bo_add_iset`, `api_lmb_add_binding_base_step`, and `api_lmb_join_base_step` Class `A1` live (`results_native == 0`). `src/kernel/services/abstract_interp/abstract_interp.ml` was intentionally left untouched to respect the `kernel_v11_patch` 10-file allowlist enforced by `test_kernel_v11_patch.py`.
3. **Rank #3 (`wp-gap-verified`)**: Added the six already-probed `Nat` extraction directives (`Init.Nat.{eqb,leb,ltb,min}`, `Nat.{eqb,ltb}`) in [`Extract.v`](../../wp-gap-verified/rocq/Extract.v), eliminating Peano `Nat.eqb`/`Nat.ltb` recursion in `WgWhy3MemBytes` (`oscs_papabench` `wp-and-slicing` `122.57s -> 5.40s`, `22.69x` speedup).
4. **Rank #4 (`verified_equality`)**: Replaced polymorphic `Hashtbl.hash` and ephemeron probe chains in [`verified_equality.ml`](../../dropin-integration/eva_plugins/verified_equality/verified_equality.ml) with bounded structural hashing, added linear-time `coalesce_sorted_itvs` in `zone_of_uncached`, and enabled `Make_domain_caches`.
5. **Rank #5 (`verified_multidim`, `verified_symbolic_locs`, `dropin_bridge`, `hptmap_kernel`)**: Added `Zone_to_core_cache` and fast-path `ival_to_bounds` in [`dropin_bridge.ml`](../../dropin-integration/eva_plugins/common/dropin_bridge.ml), `ZoneMemo` and empty-map guards in [`verified_symbolic_locs.ml`](../../dropin-integration/eva_plugins/verified_symbolic_locs/verified_symbolic_locs.ml) and [`verified_multidim.ml`](../../dropin-integration/eva_plugins/verified_multidim/verified_multidim.ml), and single-slot `last_fresh` allocation avoidance in [`hptmap_kernel.patch`](../../dropin-integration/hptmap_kernel_patch/patches/hptmap_kernel.patch).

## 7. Remaining Timeouts & Follow-Up Observations

Six verified timeouts remain (`oscs_chrony` `full-domains-eva`, `oscs_microstrain` `full-domains-eva`, `oscs_miniz` `full-domains-eva` & `full-domains-eva-no-multidim`, `oscs_x509_parser` `full-domains-eva` & `full-domains-eva-no-multidim`), alongside the `3` shared vanilla+verified non-timeout failures (`musl_math`, `oscs_mini_gmp`, `oscs_x509_parser` on `wp-and-slicing`). Note two remaining candidates for Wave 3 if desired:

- **Remaining `full-domains-eva` (`multidim` + `equality` + `symbolic-locs`)**: `oscs_chrony` (`116.83s` without multidim, timeout with multidim) and `oscs_microstrain` (`112.34s` without multidim, timeout with multidim) are dominated by `multidim` + large-state joins/conversions on 40k-51k LoC programs; `oscs_miniz` (vanilla `90.29s`/`116.25s`, leaving `<3.3x` headroom under the 300 s cap) and `oscs_x509_parser` (heavy `equality`/`symbolic-locs` + `Lmap_bitwise` updates) time out even without `multidim`.
- **`Abstract_interp.Make_Generic_Lattice_Set.hash`**: Not patched in Wave 2 because `abstract_interp.ml` is outside the `kernel_v11_patch` 10-file allowlist; extending that allowlist (or adding a dedicated kernel patch layer in a future wave) can further trim `core-eva-rte` overhead on `oscs_microstrain` (`2.76x`) and `oscs_jsmn` (`2.39x`).
