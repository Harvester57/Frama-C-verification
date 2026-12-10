# Kernel-Wide `Hptmap_core` Drop-In (`hptmap_kernel_patch`)

Routes Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) kernel Patricia maps and sets (`src/lib/utils/hptmap.ml` and `src/lib/utils/hptset.ml`) through the Rocq-verified `Hptmap_core` ([`../../hptmap-verified/`](../../hptmap-verified/README.md)) using per-project two-tier weak hash-consing (`State_builder.Hashconsing_tbl`).

Trusted computing base boundaries, symbol routing (`53` `Hptmap_core_rocq` symbols), and candid adapter assumptions are documented in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).

## Summary Metrics

All results below were produced offline (`--network=none`) inside `framac-dropin-src:local` and recorded verbatim in [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json):

| Gate / Metric | Result | Evidence |
| :--- | :--- | :--- |
| Upstream patch surface | `src/lib/utils/hptmap.ml` (`+916/-1,125`), `src/lib/utils/hptset.ml` (`+3/-2`), `src/lib/dune` (`+1/-1`) | [`./patches/hptmap_kernel.patch`](./patches/hptmap_kernel.patch) |
| Verified OCaml library | `frama-c.verified_hptmap_kernel` (`0` collisions with `kernel`/`non_eva`/`v4`/`v5`) | [`./verified_hptmap_kernel.dune`](./verified_hptmap_kernel.dune) |
| Composition (standalone & Unified v5) | Clean apply, build (`54.7s` standalone / `95.2s` v5+hptmap), `dune runtest src/lib`, `0` cross-layer overlaps outside `src/lib/dune` | [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json) |
| Live Frama-C defects fixed | `4/4` (`HPT-01`..`HPT-04`, GitHub `#416`--`#419`) reproduced on vanilla, fixed standalone & v5-composed | [`./reproducers/hptmap_kernel_suite.ml`](./reproducers/hptmap_kernel_suite.ml) |
| Paired controls | `4/4` passing on vanilla, standalone patched, and v5-composed (`0` regressions) | [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json) |
| Runtime & GC stress suites | `4/4` passing (`Project.copy`/marshalling/`rehash`/cross-project isolation, `Datatype` laws, 25k-tree GC stress `delta=294 w` standalone / `426 w` v5, callbacks) | [`./reproducers/hptmap_kernel_suite.ml`](./reproducers/hptmap_kernel_suite.ml) |
| Upstream `ptests` (11 kernel/Eva/WP suites) | `1888 / 1888` (`100.0%`) byte-for-byte identical, `0` unexpected regressions (`exit 0`, `57.1s` patched vs `87.4s` native) | [`./ptests_classification.json`](./ptests_classification.json) |
| Real upstream Eva workloads (8 benchmarks, 5 reps) | Geomean **`1.059x`** wall median / **`1.059x`** CPU median / **`1.068x`** wall min (`<= 1.10x` target), `0` alarm mismatches | [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json) |

## Live Defects Eliminated (`4/4`) & Paired Controls (`4/4`)

| Defect | GitHub Issue | Root Cause | Vanilla Frama-C `35.0~~dev` | Patched (Standalone & v5-Composed) |
| :--- | :--- | :--- | :--- | :--- |
| `HPT-01` | `#416` | `Hptmap.replace` omits `Empty`-child collapse on `None` removal | `FAILED`: non-canonical `Branch` (`sing=false min=false eq_sing=false empty=false no_inter=false`) | `PASSED`: routed through `Hptmap_core_rocq.pt_replace_hc` |
| `HPT-02` | `#417` | `Hptmap.replace_key` hardcodes `~symmetric:true ~idempotent:true` on internal join | `FAILED`: skips `decide` (`v_idem=10` instead of `20`) and flips operand order (`v_nonsym=-70` instead of `70`) | `PASSED`: routed through `Hptmap_core_rocq.pt_replace_key_hc` |
| `HPT-03` | `#418` | `Hptmap.Make` `initial_values` crashes on list length `>= 2` | `FAILED`: `Assert_failure("src/lib/utils/hptmap.ml", 665, 21)` | `PASSED`: routed through `Hptmap_core_rocq.pt_of_list_hc` (`map_phys_eq=true set_phys_eq=true`) |
| `HPT-04` | `#419` | `Hptmap.pretty_prefix` passes leaf mask `-1` into `match_prefix` | `FAILED`: prints `"[[]]"` for valid leaves | `PASSED`: abstract `prefix = H.pt_prefix` routed through `pt_comp_prefixes` / `pt_prefix_match` |

All four paired controls (`HPT-01-ctrl`, `HPT-02-ctrl`, `HPT-03-ctrl`, `HPT-04-ctrl`) pass identically on vanilla, standalone patched, and Unified v5 + `hptmap_kernel_patch`.

## Stress Suites (`4/4` Passing)

1. **`project_copy_and_marshal`**: Verifies `Project.copy`, `Project.save` / `Project.load` binary marshalling with a non-abstract `ShiftingKey` (`rehash` re-indexing under changed key IDs), and cross-project key isolation (`ProjKey` asserting that keys from different projects sharing identical integer IDs are never compared across `CoreHashconsTbl`).
2. **`datatype_laws`**: Verifies reflexivity, antisymmetry, and transitivity of `compare`, `equal`/`hash`/`id` canonicality, and `pretty` output across dense and negative-ID maps.
3. **`gc_ephemeron_stress`**: Allocates 25,000 transient maps across 5 rounds with `Gc.full_major ()` while retaining live anchors; live heap delta after 5 rounds is `+294` words standalone (`+426` words v5-composed) vs `+472` words on vanilla Frama-C (`0` leaks, all anchors intact).
4. **`nontrivial_callbacks`**: Exercises `~symmetric:false`, `~idempotent:false`, `merge`, `generic_join`, `inter`, `inter_with_shape` / `diff_with_shape` / `partition_with_shape`, `cached_fold`, `cached_map`, `fold2_join_heterogeneous`, `binary_predicate`, `Hptset` operations, and cache clearing.

## Upstream `ptests` Validation (`1888 / 1888` Identical)

Ran 11 upstream suites covering Frama-C kernel, libc, Eva, and WP:
- Kernel & libc: `tests/saveload`, `tests/misc`, `tests/syntax`, `tests/spec`, `tests/libc`
- Eva: `plugins/eva/tests/value`, `plugins/eva/tests/builtins`, `plugins/eva/tests/float`, `plugins/eva/tests/traces`
- WP: `plugins/wp/tests/wp_acsl`, `plugins/wp/tests/wp_eva`

Result: **`1888 / 1888`** tests 100.0% byte-for-byte identical between vanilla and patched (`0` unexpected regressions, `0` classified diffs, `exit 0`).

## Performance: Real Eva Workloads & Microbenchmark

### Real Eva Workloads (Offline `framac-dropin-src:local`)

Upstream benchmarks run 5 timed iterations after 1 warmup; synthetic stress benchmarks run 3 timed iterations after 1 warmup. Alarm line counts and exit codes (`0`) are 100% identical across all 10 workloads.

| Workload | Kind | Vanilla Med (s) | Patched Med (s) | Wall Ratio | Wall Min Ratio | CPU Ratio | Alarms (Van / Pat) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `CruiseControl` (`-eva-precision 2`) | upstream | `0.8616` | `0.9816` | `1.139x` | `1.139x` | `1.139x` | `17 / 17` |
| `recursion` (`-eva-slevel 20`) | upstream | `0.3163` | `0.3281` | `1.037x` | `1.044x` | `1.038x` | `50 / 50` |
| `octagons_domains` (`cvalue,octagon,equality,symbolic-locations`) | upstream | `0.3266` | `0.3535` | `1.082x` | `1.081x` | `1.082x` | `24 / 24` |
| `auto_loop_unroll` (`-eva-auto-loop-unroll 128`) | upstream | `0.5962` | `0.6656` | `1.116x` | `1.143x` | `1.116x` | `36 / 36` |
| `logic` (`-eva-precision 2`) | upstream | `0.3044` | `0.3092` | `1.016x` | `1.004x` | `1.016x` | `79 / 79` |
| `taint` (`cvalue,taint`) | upstream | `0.2851` | `0.2772` | `0.972x` | `1.003x` | `0.973x` | `23 / 23` |
| `gauges` (`cvalue,gauges`) | upstream | `0.3903` | `0.4161` | `1.066x` | `1.073x` | `1.066x` | `37 / 37` |
| `behaviors2` (`-eva-precision 2`) | upstream | `0.2921` | `0.3076` | `1.053x` | `1.064x` | `1.051x` | `7 / 7` |
| **Upstream Geomean (8 real Eva workloads)** | **upstream** | -- | -- | **`1.059x`** | **`1.068x`** | **`1.059x`** | **`0` mismatches** |
| `eva_workload_bench_slevel40` | synthetic stress | `3.4803` | `4.7699` | `1.371x` | `1.351x` | `1.370x` | `7 / 7` |
| `eva_workload_bench_p3` | synthetic stress | `10.7725` | `18.3356` | `1.702x` | `1.485x` | `1.702x` | `2 / 2` |
| **All-10 Geomean** | **all** | -- | -- | **`1.140x`** | -- | **`1.139x`** | **`0` mismatches** |

### Microbenchmark (`1%` Delta Operations, `N = 64 .. 4096`)

Cached operations (`join_cached`, `set_union`) run at parity (`0.857x`--`1.059x`, `0.0` words/op) because root `id` and `hash` are stored directly in the canonical root record. Uncached operations (`join_nocache`, `find_16`, `add`) pay the expected boxed `Z.t` key-encoding cost in OCaml (`3.05x`--`11.40x` in tight micro-loops) while maintaining `O(changed)` sharing and allocating equal or fewer words than vanilla (`11,363.8 w` vs `12,309.4 w` on `N=4096` `join_nocache`):

| `N` (mutated) | `join_nocache` (van / pat, ratio, words) | `join_cached` (van / pat, ratio) | `find_16` (van / pat, ratio) | `add` (van / pat, ratio) | `set_union` (van / pat, ratio) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `64` (`1`) | `0.333 / 1.017 us` (`3.054x`, `263.1 / 262.2 w`) | `0.017 / 0.017 us` (`1.000x`) | `0.242 / 1.961 us` (`8.103x`) | `0.286 / 1.150 us` (`4.021x`) | `0.019 / 0.017 us` (`0.895x`) |
| `256` (`2`) | `0.832 / 3.215 us` (`3.864x`, `535.2 / 524.5 w`) | `0.017 / 0.017 us` (`1.000x`) | `0.301 / 2.520 us` (`8.372x`) | `0.353 / 2.180 us` (`6.176x`) | `0.017 / 0.018 us` (`1.059x`) |
| `1024` (`10`) | `4.851 / 18.492 us` (`3.812x`, `2976.9 / 2950.0 w`) | `0.021 / 0.018 us` (`0.857x`) | `0.331 / 3.148 us` (`9.511x`) | `0.423 / 3.392 us` (`8.019x`) | `0.018 / 0.017 us` (`0.944x`) |
| `4096` (`40`) | `18.450 / 81.716 us` (`4.429x`, `12309.4 / 11363.8 w`) | `0.017 / 0.017 us` (`1.000x`) | `0.343 / 3.911 us` (`11.402x`) | `0.477 / 4.613 us` (`9.671x`) | `0.018 / 0.017 us` (`0.944x`) |

## Usage & Offline Reproduction

### Applying Standalone or on Top of Unified Drop-In v5

```bash
# Inside a clean Frama-C 35.0~~dev source tree:
bash /path/to/repo/dropin-integration/hptmap_kernel_patch/apply_hptmap_kernel_patch.sh \
  /path/to/frama-c /path/to/repo
opam exec -- dune build @install
opam exec -- dune runtest src/lib
opam exec -- dune install --release
```

To compose on top of Unified Drop-In v5, apply `kernel_patch`, `engine_patch`, `non_eva_patch`, `v4_patch`, and `v5_patch` first, then run [`./apply_hptmap_kernel_patch.sh`](./apply_hptmap_kernel_patch.sh) (which auto-detects `src/lib/dune` and applies [`./patches/lib_dune_v5.patch`](./patches/lib_dune_v5.patch)).

### Full Offline E2E Pipeline & Host QA

1. **Offline Docker E2E runner** (inside `framac-dropin-src:local` with `--network=none` + `docker cp`, never `-v` bind mounts):
   [`./run_hptmap_kernel_dropin.sh`](./run_hptmap_kernel_dropin.sh)
2. **Host QA tests & lint**:
   - `python -m pytest dropin-integration/tests/test_hptmap_kernel_patch.py`
   - `ruff check dropin-integration/hptmap_kernel_patch dropin-integration/tests/test_hptmap_kernel_patch.py`
   - `ruff format --check dropin-integration/hptmap_kernel_patch dropin-integration/tests/test_hptmap_kernel_patch.py`
