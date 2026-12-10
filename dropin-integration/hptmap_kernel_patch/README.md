# Kernel-Wide `Hptmap_core` Drop-In (`hptmap_kernel_patch`)

Routes Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) kernel Patricia maps and sets (`src/lib/utils/hptmap.ml` and `src/lib/utils/hptset.ml`) through the Rocq-verified `Hptmap_core` ([`../../hptmap-verified/`](../../hptmap-verified/README.md)) using canonical node trees (`TEmpty | TLeaf | TBranch`), per-project `State_builder.Hashconsing_tbl` (`PatriciaHashconsTbl`), and a leak-free `Weak.Make` reverse lookup (`CoreLookupTbl`).

Trusted computing base boundaries, symbol routing (`53` `Hptmap_core_rocq` symbols), `Obj.repr` reduction (`5` checks / `10` calls -> `2` checks / `4` calls via explicit typed `Has_comp` and typed `symmetric_binary_predicate` dispatch), and `rehash_ref` / adapter assumptions are documented in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).

## Summary Metrics

All results below were produced offline (`--network=none`) inside `framac-dropin-src:local` and recorded verbatim in [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json):

| Gate / Metric | Result | Evidence |
| :--- | :--- | :--- |
| Upstream patch surface | `src/lib/utils/hptmap.ml` (`+1,055/-1,132`; `0` `Obj.magic`, `0` `assert false`, `2` `Obj.repr` checks / `4` calls), `src/lib/utils/hptset.ml` (`+3/-2`), `src/lib/dune` (`+1/-1`) | [`./patches/hptmap_kernel.patch`](./patches/hptmap_kernel.patch) |
| Verified OCaml library | `frama-c.verified_hptmap_kernel` (`0` collisions with `kernel`/`non_eva`/`v4`/`v5`) | [`./verified_hptmap_kernel.dune`](./verified_hptmap_kernel.dune) |
| Composition (standalone & Unified v5) | Clean apply, build (`53.1s` standalone / `74.1s` v5+hptmap), `dune runtest src/lib`, `0` cross-layer overlaps outside `src/lib/dune` | [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json) |
| Live Frama-C defects fixed | `4/4` (`HPT-01`..`HPT-04`, GitHub `#416`--`#419`) reproduced on vanilla, fixed standalone & v5-composed | [`./reproducers/hptmap_kernel_suite.ml`](./reproducers/hptmap_kernel_suite.ml) |
| Paired controls | `4/4` passing on vanilla, standalone patched, and v5-composed (`0` regressions) | [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json) |
| Runtime, canonical-subtree & GC stress suites | `5/5` passing (`Project.copy`/marshalling/`rehash`/cross-project isolation, `Datatype` laws, OR+XOR 25k-tree GC stress `delta=+1,444 w` standalone / `+2,978 w` v5, canonical `fold2`/`binary_predicate` subtrees & `O(log N)` comp scaling `1.019x` / `0.901x`, callbacks) | [`./reproducers/hptmap_kernel_suite.ml`](./reproducers/hptmap_kernel_suite.ml) |
| Upstream `ptests` (11 kernel/Eva/WP suites) | `1888 / 1888` (`100.0%`) byte-for-byte identical, `0` unexpected regressions (`exit 0`, `71.8s` patched vs `59.8s` native) | [`./ptests_classification.json`](./ptests_classification.json) |
| Real upstream Eva workloads (8 benchmarks, 5 reps) | Geomean **`1.033x`** wall median / **`1.033x`** CPU median / **`1.060x`** wall min (`<= 1.10x` target), `0` alarm mismatches | [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json) |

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
3. **`gc_ephemeron_stress`**: Allocates 25,000 transient maps across 5 rounds for both `CompEven` (OR) and `CompXor` (non-monotone general XOR) with `Gc.full_major ()` / `Gc.compact ()` while retaining 128 live anchors; live heap delta after 5 rounds is `+1,444` words standalone (`+2,978` words v5-composed, `< 0.3%`) vs `+1,794` words on vanilla Frama-C (`0` leaks, all anchors intact).
4. **`canonical_subtrees_and_comp_scaling`**: Verifies that every subtree passed to `fold2_join_heterogeneous` (`~empty_left`, `~empty_right`, and `Mem_exec`-style `~empty_right:(fun v -> v)` escape) and `binary_predicate` (custom `~decide_fast` mirroring `Lmap.is_included`, plus `CompAnd` with `empty = true`) preserves canonical `==`, `id`, `hash`, and `compositional_bool` with zero ephemeral wrappers, and confirms `O(log N)` scaling for all-false `Make_with_compositional_bool` (`N = 4096` build ratio `1.019x` standalone / `0.901x` v5-composed vs `M.add`).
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
| `CruiseControl` (`-eva-precision 2`) | upstream | `0.9374` | `1.0828` | `1.155x` | `1.147x` | `1.155x` | `17 / 17` |
| `recursion` (`-eva-slevel 20`) | upstream | `0.3522` | `0.3534` | `1.003x` | `1.051x` | `1.003x` | `50 / 50` |
| `octagons_domains` (`cvalue,octagon,equality,symbolic-locations`) | upstream | `0.3314` | `0.3769` | `1.137x` | `1.168x` | `1.137x` | `24 / 24` |
| `auto_loop_unroll` (`-eva-auto-loop-unroll 128`) | upstream | `0.5899` | `0.8172` | `1.385x` | `1.411x` | `1.387x` | `36 / 36` |
| `logic` (`-eva-precision 2`) | upstream | `0.3952` | `0.3535` | `0.894x` | `0.874x` | `0.895x` | `79 / 79` |
| `taint` (`cvalue,taint`) | upstream | `0.3913` | `0.3327` | `0.850x` | `0.923x` | `0.850x` | `23 / 23` |
| `gauges` (`cvalue,gauges`) | upstream | `0.4647` | `0.4976` | `1.071x` | `1.049x` | `1.069x` | `37 / 37` |
| `behaviors2` (`-eva-precision 2`) | upstream | `0.4051` | `0.3521` | `0.869x` | `0.945x` | `0.871x` | `7 / 7` |
| **Upstream Geomean (8 real Eva workloads)** | **upstream** | -- | -- | **`1.033x`** | **`1.060x`** | **`1.033x`** | **`0` mismatches** |
| `eva_workload_bench_slevel40` | synthetic stress | `6.8306` | `4.9844` | `0.730x` | `0.790x` | `0.729x` | `7 / 7` |
| `eva_workload_bench_p3` | synthetic stress | `11.2647` | `17.4721` | `1.551x` | `1.547x` | `1.549x` | `2 / 2` |
| **All-10 Geomean** | **all** | -- | -- | **`1.039x`** | -- | **`1.039x`** | **`0` mismatches** |

### Microbenchmark (`1%` Delta Operations & `Make_with_compositional_bool`, `N = 64 .. 4096`)

Cached operations (`join_cached`, `set_union`) run at `0.017`--`0.018 us` (`0.0` words/op). `add_comp_false` (`Make_with_compositional_bool` with all-false leaves) tracks plain `add` closely across every size (`0.958 us` vs `0.972 us` at `N=64`; `2.403 us` vs `2.360 us` at `N=4096`), confirming strictly `O(log N)` scaling with `O(1)` bottom-up `compositional_bool`:

| `N` (mutated) | `join_nocache` (van / pat, ratio) | `join_cached` (van / pat, ratio) | `find_16` (van / pat, ratio) | `add` (van / pat, ratio) | `add_comp_false` (van / pat, ratio) | `set_union` (van / pat, ratio) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `64` (`1`) | `1.022 / 0.875 us` (`0.856x`) | `0.029 / 0.017 us` (`0.586x`) | `0.563 / 1.952 us` (`3.467x`) | `0.499 / 0.972 us` (`1.948x`) | `0.565 / 0.958 us` (`1.696x`) | `0.063 / 0.017 us` (`0.270x`) |
| `256` (`2`) | `2.504 / 2.231 us` (`0.891x`) | `0.056 / 0.017 us` (`0.304x`) | `0.929 / 2.618 us` (`2.818x`) | `0.858 / 1.277 us` (`1.488x`) | `0.615 / 1.236 us` (`2.010x`) | `0.040 / 0.018 us` (`0.450x`) |
| `1024` (`10`) | `10.041 / 14.264 us` (`1.421x`) | `0.028 / 0.018 us` (`0.643x`) | `0.506 / 3.190 us` (`6.304x`) | `0.830 / 2.057 us` (`2.478x`) | `0.850 / 1.871 us` (`2.201x`) | `0.028 / 0.018 us` (`0.643x`) |
| `4096` (`40`) | `47.336 / 71.286 us` (`1.506x`) | `0.028 / 0.017 us` (`0.607x`) | `0.537 / 3.809 us` (`7.093x`) | `1.077 / 2.360 us` (`2.191x`) | `0.923 / 2.403 us` (`2.603x`) | `0.062 / 0.017 us` (`0.274x`) |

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
