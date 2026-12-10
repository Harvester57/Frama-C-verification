# Kernel-Wide `Hptmap_core` Drop-In (`hptmap_kernel_patch`)

Routes Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) kernel Patricia maps and sets (`src/lib/utils/hptmap.ml` and `src/lib/utils/hptset.ml`) through the Rocq-verified `Hptmap_core` ([`../../hptmap-verified/`](../../hptmap-verified/README.md)) using canonical node trees (`TEmpty | TLeaf | TBranch`), per-project `State_builder.Hashconsing_tbl` (`PatriciaHashconsTbl`), and a leak-free `Weak.Make` reverse lookup (`CoreLookupTbl`).

Trusted computing base boundaries, symbol routing (`53` `Hptmap_core_rocq` symbols), and candid adapter assumptions are documented in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).

## Summary Metrics

All results below were produced offline (`--network=none`) inside `framac-dropin-src:local` and recorded verbatim in [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json):

| Gate / Metric | Result | Evidence |
| :--- | :--- | :--- |
| Upstream patch surface | `src/lib/utils/hptmap.ml` (`+1,035/-1,169`), `src/lib/utils/hptset.ml` (`+3/-2`), `src/lib/dune` (`+1/-1`) | [`./patches/hptmap_kernel.patch`](./patches/hptmap_kernel.patch) |
| Verified OCaml library | `frama-c.verified_hptmap_kernel` (`0` collisions with `kernel`/`non_eva`/`v4`/`v5`) | [`./verified_hptmap_kernel.dune`](./verified_hptmap_kernel.dune) |
| Composition (standalone & Unified v5) | Clean apply, build (`47.6s` standalone / `56.3s` v5+hptmap), `dune runtest src/lib`, `0` cross-layer overlaps outside `src/lib/dune` | [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json) |
| Live Frama-C defects fixed | `4/4` (`HPT-01`..`HPT-04`, GitHub `#416`--`#419`) reproduced on vanilla, fixed standalone & v5-composed | [`./reproducers/hptmap_kernel_suite.ml`](./reproducers/hptmap_kernel_suite.ml) |
| Paired controls | `4/4` passing on vanilla, standalone patched, and v5-composed (`0` regressions) | [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json) |
| Runtime, canonical-subtree & GC stress suites | `5/5` passing (`Project.copy`/marshalling/`rehash`/cross-project isolation, `Datatype` laws, OR+XOR 25k-tree GC stress `delta=+3,440 w` standalone / `+3,326 w` v5, canonical `fold2`/`binary_predicate` subtrees & `O(log N)` comp scaling `1.061x` / `1.020x`, callbacks) | [`./reproducers/hptmap_kernel_suite.ml`](./reproducers/hptmap_kernel_suite.ml) |
| Upstream `ptests` (11 kernel/Eva/WP suites) | `1888 / 1888` (`100.0%`) byte-for-byte identical, `0` unexpected regressions (`exit 0`, `51.1s` patched vs `56.2s` native) | [`./ptests_classification.json`](./ptests_classification.json) |
| Real upstream Eva workloads (8 benchmarks, 5 reps) | Geomean **`1.010x`** wall median / **`1.009x`** CPU median / **`1.010x`** wall min (`<= 1.10x` target), `0` alarm mismatches | [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json) |

## Live Defects Eliminated (`4/4`) & Paired Controls (`4/4`)

| Defect | GitHub Issue | Root Cause | Vanilla Frama-C `35.0~~dev` | Patched (Standalone & v5-Composed) |
| :--- | :--- | :--- | :--- | :--- |
| `HPT-01` | `#416` | `Hptmap.replace` omits `Empty`-child collapse on `None` removal | `FAILED`: non-canonical `Branch` (`sing=false min=false eq_sing=false empty=false no_inter=false`) | `PASSED`: routed through `Hptmap_core_rocq.pt_replace_hc` |
| `HPT-02` | `#417` | `Hptmap.replace_key` hardcodes `~symmetric:true ~idempotent:true` on internal join | `FAILED`: skips `decide` (`v_idem=10` instead of `20`) and flips operand order (`v_nonsym=-70` instead of `70`) | `PASSED`: routed through `Hptmap_core_rocq.pt_replace_key_hc` |
| `HPT-03` | `#418` | `Hptmap.Make` `initial_values` crashes on list length `>= 2` | `FAILED`: `Assert_failure("src/lib/utils/hptmap.ml", 665, 21)` | `PASSED`: routed through `Hptmap_core_rocq.pt_of_list_hc` (`map_phys_eq=true set_phys_eq=true`) |
| `HPT-04` | `#419` | `Hptmap.pretty_prefix` passes leaf mask `-1` into `match_prefix` | `FAILED`: prints `"[[]]"` for valid leaves | `PASSED`: abstract `prefix = H.pt_prefix` routed through `pt_comp_prefixes` / `pt_prefix_match` |

All four paired controls (`HPT-01-ctrl`, `HPT-02-ctrl`, `HPT-03-ctrl`, `HPT-04-ctrl`) pass identically on vanilla, standalone patched, and Unified v5 + `hptmap_kernel_patch`.

## Stress Suites (`5/5` Passing)

1. **`project_copy_and_marshal`**: Verifies `Project.copy`, `Project.save` / `Project.load` binary marshalling with abstract (`M`, `MC`, `MXor`, `MAnd`, `S`) and non-abstract `ShiftingKey` (`rehash` re-indexing under changed key IDs), and cross-project key isolation (`ProjKey` asserting that keys from different projects sharing identical integer IDs are never compared across hash-consing tables).
2. **`datatype_laws`**: Verifies reflexivity, antisymmetry, and transitivity of `compare`, `equal`/`hash`/`id` canonicality, and `pretty` output across dense and negative-ID maps.
3. **`gc_ephemeron_stress`**: Allocates 25,000 transient maps across 5 rounds for both `CompEven` (OR) and `CompXor` (non-monotone general XOR) with `Gc.full_major ()` / `Gc.compact ()` while retaining 128 live anchors; live heap delta after 5 rounds is `+3,440` words standalone (`+3,326` words v5-composed, `< 0.3%`) vs `+1,794` words on vanilla Frama-C (`0` leaks, all anchors intact).
4. **`canonical_subtrees_and_comp_scaling`**: Verifies that every subtree passed to `fold2_join_heterogeneous` (`~empty_left`, `~empty_right`, and `Mem_exec`-style `~empty_right:(fun v -> v)` escape) and `binary_predicate` (custom `~decide_fast` mirroring `Lmap.is_included`, plus `CompAnd` with `empty = true`) preserves canonical `==`, `id`, `hash`, and `compositional_bool` with zero ephemeral wrappers, and confirms `O(log N)` scaling for all-false `Make_with_compositional_bool` (`N = 4096` build ratio `1.061x` standalone / `1.020x` v5-composed vs `M.add`).
5. **`nontrivial_callbacks`**: Exercises `~symmetric:false`, `~idempotent:false`, `merge`, `generic_join`, `inter`, `inter_with_shape` / `diff_with_shape` / `partition_with_shape`, `cached_fold`, `cached_map`, `fold2_join_heterogeneous`, `binary_predicate`, `Hptset` operations, and cache clearing.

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
| `CruiseControl` (`-eva-precision 2`) | upstream | `0.7990` | `0.9138` | `1.144x` | `1.149x` | `1.143x` | `17 / 17` |
| `recursion` (`-eva-slevel 20`) | upstream | `0.2864` | `0.2845` | `0.993x` | `1.014x` | `0.992x` | `50 / 50` |
| `octagons_domains` (`cvalue,octagon,equality,symbolic-locations`) | upstream | `0.2969` | `0.3239` | `1.091x` | `1.041x` | `1.091x` | `24 / 24` |
| `auto_loop_unroll` (`-eva-auto-loop-unroll 128`) | upstream | `0.5337` | `0.6062` | `1.136x` | `1.121x` | `1.136x` | `36 / 36` |
| `logic` (`-eva-precision 2`) | upstream | `0.2749` | `0.2712` | `0.987x` | `0.983x` | `0.984x` | `79 / 79` |
| `taint` (`cvalue,taint`) | upstream | `0.2519` | `0.2449` | `0.972x` | `0.967x` | `0.972x` | `23 / 23` |
| `gauges` (`cvalue,gauges`) | upstream | `0.4086` | `0.3662` | `0.896x` | `0.936x` | `0.895x` | `37 / 37` |
| `behaviors2` (`-eva-precision 2`) | upstream | `0.3170` | `0.2832` | `0.893x` | `0.895x` | `0.895x` | `7 / 7` |
| **Upstream Geomean (8 real Eva workloads)** | **upstream** | -- | -- | **`1.010x`** | **`1.010x`** | **`1.009x`** | **`0` mismatches** |
| `eva_workload_bench_slevel40` | synthetic stress | `3.2922` | `4.9540` | `1.505x` | `1.611x` | `1.510x` | `7 / 7` |
| `eva_workload_bench_p3` | synthetic stress | `8.7602` | `15.7112` | `1.793x` | `1.804x` | `1.788x` | `2 / 2` |
| **All-10 Geomean** | **all** | -- | -- | **`1.113x`** | -- | **`1.113x`** | **`0` mismatches** |

### Microbenchmark (`1%` Delta Operations & `Make_with_compositional_bool`, `N = 64 .. 4096`)

Cached operations (`join_cached`, `set_union`) run at parity (`0.944x`--`1.000x`, `0.0` words/op). `add_comp_false` (`Make_with_compositional_bool` with all-false leaves) tracks plain `add` closely across every size (`1.082 us` vs `1.130 us` at `N=64`; `3.956 us` vs `3.630 us` at `N=4096`), confirming strictly `O(log N)` scaling with `O(1)` bottom-up `compositional_bool`:

| `N` (mutated) | `join_nocache` (van / pat, ratio) | `join_cached` (van / pat, ratio) | `find_16` (van / pat, ratio) | `add` (van / pat, ratio) | `add_comp_false` (van / pat, ratio) | `set_union` (van / pat, ratio) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `64` (`1`) | `0.303 / 1.028 us` (`3.393x`) | `0.019 / 0.018 us` (`0.947x`) | `0.209 / 1.969 us` (`9.421x`) | `0.272 / 1.130 us` (`4.154x`) | `0.278 / 1.082 us` (`3.892x`) | `0.019 / 0.018 us` (`0.947x`) |
| `256` (`2`) | `0.733 / 3.008 us` (`4.104x`) | `0.018 / 0.018 us` (`1.000x`) | `0.232 / 2.539 us` (`10.944x`) | `0.338 / 1.815 us` (`5.370x`) | `0.352 / 1.755 us` (`4.986x`) | `0.019 / 0.018 us` (`0.947x`) |
| `1024` (`10`) | `3.721 / 18.109 us` (`4.867x`) | `0.018 / 0.017 us` (`0.944x`) | `0.270 / 3.183 us` (`11.789x`) | `0.431 / 2.934 us` (`6.807x`) | `0.426 / 2.724 us` (`6.394x`) | `0.019 / 0.018 us` (`0.947x`) |
| `4096` (`40`) | `17.733 / 87.946 us` (`4.959x`) | `0.017 / 0.017 us` (`1.000x`) | `0.303 / 3.792 us` (`12.515x`) | `0.583 / 3.630 us` (`6.226x`) | `0.560 / 3.956 us` (`7.064x`) | `0.018 / 0.018 us` (`1.000x`) |

## Usage & Offline Reproduction

### Applying Standalone or on Top of Unified Drop-In v5

```bash
# Inside a clean Frama-C 35.0~~dev source tree:
bash /path/to/repo/dropin-integration/hptmap_kernel_patch/apply_hptmap_kernel_patch.sh \
  /path/to/repo /path/to/frama-c
opam exec -- dune build @install
opam exec -- dune runtest src/lib
opam exec -- dune install --release
```

To compose on top of Unified Drop-In v5, apply `kernel_patch`, `engine_patch`, `non_eva_patch`, `v4_patch`, and `v5_patch` first, then run [`./apply_hptmap_kernel_patch.sh`](./apply_hptmap_kernel_patch.sh) (which auto-detects `src/lib/dune` and applies [`./patches/lib_dune_v5.patch`](./patches/lib_dune_v5.patch) or its order-independent fallback).

### Full Offline E2E Pipeline & Host QA

1. **Offline Docker E2E runner** (inside `framac-dropin-src:local` with `--network=none` + `docker cp`, never `-v` bind mounts):
   [`./run_hptmap_kernel_dropin.sh`](./run_hptmap_kernel_dropin.sh)
2. **Host QA tests & lint**:
   - `python -m pytest dropin-integration/tests/test_hptmap_kernel_patch.py`
   - `ruff check dropin-integration/hptmap_kernel_patch dropin-integration/tests/test_hptmap_kernel_patch.py`
   - `ruff format --check dropin-integration/hptmap_kernel_patch dropin-integration/tests/test_hptmap_kernel_patch.py`
