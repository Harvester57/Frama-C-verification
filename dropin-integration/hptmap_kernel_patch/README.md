# Kernel-Wide `Hptmap_core` Drop-In (`hptmap_kernel_patch`)

Routes Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) kernel Patricia maps and sets (`src/lib/utils/hptmap.ml` and `src/lib/utils/hptset.ml`) through the Rocq-verified `Hptmap_core` ([`../../hptmap-verified/`](../../hptmap-verified/README.md)) using canonical node trees (`TEmpty | TLeaf | TBranch`), per-project `State_builder.Hashconsing_tbl` (`PatriciaHashconsTbl`), and per-call frames in which `intern_core` resolves the children of every node an extracted `*_hc` function builds, without hashing raw trees.

Trusted computing base boundaries, symbol routing (`50` `Hptmap_core_rocq` symbols), `Obj.repr` reduction (`5` checks / `10` calls -> `2` checks / `4` calls via explicit typed `Has_comp` and typed `symmetric_binary_predicate` dispatch), and `rehash_ref` / adapter assumptions are documented in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).

## Summary Metrics

All results below were produced offline (`--network=none`) inside `framac-dropin-src:local`. The native and standalone phases of [`./run_hptmap_kernel_dropin.sh`](./run_hptmap_kernel_dropin.sh) for the patch as it is now are recorded in [`./hptmap_kernel_standalone_report.json`](./hptmap_kernel_standalone_report.json) (builds and ptests at `-j 4`). Its composed phase (Unified v5 + this patch) stops before this patch is applied: [`../v5_patch/patches/eacsl_ocaml.patch`](../v5_patch/patches/eacsl_ocaml.patch) was rebased onto the fork's upstream base `9cc2d11373`, which the image does not contain, and does not apply to its `438c6df4c2` (`composed_phase` of that report). The last full report, [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json), was taken on `2026-12-10` with the previous adapter (reverse table `CoreLookupTbl`); the rows marked *previous adapter* quote it.

| Gate / Metric | Result | Evidence |
| :--- | :--- | :--- |
| Upstream patch surface | `src/lib/utils/hptmap.ml` (`+1,053/-1,137`; `0` `Obj.magic`, `0` `assert false`, `2` `Obj.repr` checks / `4` calls), `src/lib/utils/hptset.ml` (`+3/-2`), `src/lib/dune` (`+1/-1`) | [`./patches/hptmap_kernel.patch`](./patches/hptmap_kernel.patch) |
| Verified OCaml library | `frama-c.verified_hptmap_kernel` (`0` collisions with `kernel`/`non_eva`/`v4`/`v5`) | [`./verified_hptmap_kernel.dune`](./verified_hptmap_kernel.dune) |
| Composition (standalone) | Clean apply, build (`74.6s` at `-j 4`), `dune runtest src/lib`, `0` cross-layer overlaps outside `src/lib/dune` | [`./hptmap_kernel_standalone_report.json`](./hptmap_kernel_standalone_report.json) |
| Composition (Unified v5), previous adapter | Clean apply, build (`74.1s` v5+hptmap), `dune runtest src/lib`, defects `4/4`, controls `4/4`, stresses `5/5` | [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json) |
| Live Frama-C defects fixed | `4/4` (`HPT-01`..`HPT-04`, GitHub `#416`--`#419`) reproduced on vanilla, fixed standalone | [`./reproducers/hptmap_kernel_suite.ml`](./reproducers/hptmap_kernel_suite.ml) |
| Paired controls | `4/4` passing on vanilla and standalone patched (`0` regressions) | [`./hptmap_kernel_standalone_report.json`](./hptmap_kernel_standalone_report.json) |
| Runtime, canonical-subtree & GC stress suites | `5/5` passing (`Project.copy`/marshalling/`rehash`/cross-project isolation, `Datatype` laws, OR+XOR 25k-tree GC stress `delta=-1,530 w`, canonical `fold2`/`binary_predicate` subtrees & `O(log N)` comp scaling `1.024x`, callbacks) | [`./reproducers/hptmap_kernel_suite.ml`](./reproducers/hptmap_kernel_suite.ml) |
| Upstream `ptests` (11 kernel/Eva/WP suites) | `1888 / 1888` byte-for-byte identical, `0` unexpected regressions (`exit 0`, `93.1s` patched vs `87.1s` native at `-j 4`) | [`./hptmap_kernel_standalone_report.json`](./hptmap_kernel_standalone_report.json), [`./ptests_classification.json`](./ptests_classification.json) |
| Real upstream Eva workloads (8 benchmarks, 5 reps) | Geomean **`1.128x`** wall median / **`1.128x`** CPU median / **`1.137x`** wall min (`<= 1.10x` target: **report status `failed`**), `0` alarm mismatches; previous adapter **`1.033x`** CPU | [`./hptmap_kernel_standalone_report.json`](./hptmap_kernel_standalone_report.json) |
| `ptests` CPU against native Hptmap (`72` suites incl. E-ACSL, `3,337` tests, `-j 4`) | `0.991x` (`865.9s` / `873.7s`), wall `0.994x`; previous adapter `1.828x` CPU, `3.051x` wall | [`./perf/hptmap_perf_ab.json`](./perf/hptmap_perf_ab.json) |

## Live Defects Eliminated (`4/4`) & Paired Controls (`4/4`)

| Defect | GitHub Issue | Root Cause | Vanilla Frama-C `35.0~~dev` | Patched (Standalone) |
| :--- | :--- | :--- | :--- | :--- |
| `HPT-01` | `#416` | `Hptmap.replace` omits `Empty`-child collapse on `None` removal | `FAILED`: non-canonical `Branch` (`sing=false min=false eq_sing=false empty=false no_inter=false`) | `PASSED`: routed through `Hptmap_core_rocq.pt_replace_hc` |
| `HPT-02` | `#417` | `Hptmap.replace_key` hardcodes `~symmetric:true ~idempotent:true` on internal join | `FAILED`: skips `decide` (`v_idem=10` instead of `20`) and flips operand order (`v_nonsym=-70` instead of `70`) | `PASSED`: routed through `Hptmap_core_rocq.pt_replace_key_hc` |
| `HPT-03` | `#418` | `Hptmap.Make` `initial_values` crashes on list length `>= 2` | `FAILED`: `Assert_failure("src/lib/utils/hptmap.ml", 665, 21)` | `PASSED`: routed through `Hptmap_core_rocq.pt_of_list_hc` (`map_phys_eq=true set_phys_eq=true`) |
| `HPT-04` | `#419` | `Hptmap.pretty_prefix` passes leaf mask `-1` into `match_prefix` | `FAILED`: prints `"[[]]"` for valid leaves | `PASSED`: abstract `prefix` (an `H.pt_prefix` with its encoded position) routed through `pt_comp_prefixes` / `pt_prefix_match` |

All four paired controls (`HPT-01-ctrl`, `HPT-02-ctrl`, `HPT-03-ctrl`, `HPT-04-ctrl`) pass identically on vanilla and standalone patched; with the previous adapter they also passed on Unified v5 + `hptmap_kernel_patch`.

## Stress Suites (`5/5` Passing)

1. **`project_copy_and_marshal`**: Verifies `Project.copy`, `Project.save` / `Project.load` binary marshalling with abstract (`M`, `MC`, `MXor`, `MAnd`, `S`) and non-abstract `ShiftingKey` (`rehash` re-indexing under changed key IDs), and cross-project key isolation (`ProjKey` asserting that keys from different projects sharing identical integer IDs are never compared across hash-consing tables).
2. **`datatype_laws`**: Verifies reflexivity, antisymmetry, and transitivity of `compare`, `equal`/`hash`/`id` canonicality, and `pretty` output across dense and negative-ID maps.
3. **`gc_ephemeron_stress`**: Allocates 25,000 transient maps across 5 rounds for both `CompEven` (OR) and `CompXor` (non-monotone general XOR) with `Gc.full_major ()` / `Gc.compact ()` while retaining 128 live anchors; live heap delta after 5 rounds is `-1,530` words standalone vs `+1,572` words on vanilla Frama-C (`0` leaks, all anchors intact).
4. **`canonical_subtrees_and_comp_scaling`**: Verifies that every subtree passed to `fold2_join_heterogeneous` (`~empty_left`, `~empty_right`, and `Mem_exec`-style `~empty_right:(fun v -> v)` escape) and `binary_predicate` (custom `~decide_fast` mirroring `Lmap.is_included`, plus `CompAnd` with `empty = true`) preserves canonical `==`, `id`, `hash`, and `compositional_bool` with zero ephemeral wrappers, and confirms `O(log N)` scaling for all-false `Make_with_compositional_bool` (`N = 4096` build ratio `1.045x` vs `M.add`).
5. **`nontrivial_callbacks`**: Exercises `~symmetric:false`, `~idempotent:false`, `merge`, `generic_join`, `inter`, `inter_with_shape` / `diff_with_shape` / `partition_with_shape`, `cached_fold`, `cached_map`, `fold2_join_heterogeneous`, `binary_predicate`, `Hptset` operations, and cache clearing.

## Upstream `ptests` Validation (`1888 / 1888` Identical)

Ran 11 upstream suites covering Frama-C kernel, libc, Eva, and WP:
- Kernel & libc: `tests/saveload`, `tests/misc`, `tests/syntax`, `tests/spec`, `tests/libc`
- Eva: `plugins/eva/tests/value`, `plugins/eva/tests/builtins`, `plugins/eva/tests/float`, `plugins/eva/tests/traces`
- WP: `plugins/wp/tests/wp_acsl`, `plugins/wp/tests/wp_eva`

Result: **`1888 / 1888`** tests byte-for-byte identical between vanilla and patched (`0` unexpected regressions, `exit 0`).

## Performance: Real Eva Workloads, ptests CPU & Microbenchmark

### ptests CPU and Memory against Native Hptmap

[`./perf/hptmap_perf_ab.json`](./perf/hptmap_perf_ab.json) runs the `72` suites of the Step 7 ablation (kernel, Eva, WP, E-ACSL, Aorai and other plug-ins; [`./perf/suites.txt`](./perf/suites.txt)) at `-j 4` on three trees: the ablation's step 5 (native Hptmap), its step 6 (this layer with the previous adapter) and step 6 with this patch. CPU is user + system time of each test ([`./perf/ptests_ab.sh`](./perf/ptests_ab.sh), [`./perf/compare_traces.py`](./perf/compare_traces.py)); other containers loaded the host, which affects wall time more than CPU time.

| Trees | Tests | CPU (s) | CPU ratio | Wall (s) | `printf.0` | `quantif.0` | `fibo.0` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| native / previous adapter | `3,337` | `696.8 / 1273.8` | `1.828x` | `201.8 / 615.7` | `18.51x` | `17.15x` | `3.75x` |
| native / this patch | `3,337` | `873.7 / 865.9` | `0.991x` | `252.0 / 250.6` | `1.02x` | `0.83x` | `1.11x` |

Failing tests are the same on the native tree and with this patch: `tests/pretty_printing/result/annotations.0.exec.wtests` (an upstream failure of the base that the fork corrects).

Run directly ([`./perf/single_test_ab.sh`](./perf/single_test_ab.sh)), the three E-ACSL tests that the previous adapter slowed most print identical outputs on both trees:

| Test | CPU (s) native / patched | Max RSS (KB) native / patched | `top_heap_words` native / patched | `minor_words` ratio |
| :--- | :--- | :--- | :--- | ---: |
| `quantif` | `4.0 / 4.29` | `149,792 / 159,256` | `12,181,304 / 13,435,411` | `1.12x` |
| `fibo` | `11.36 / 14.97` | `141,540 / 142,016` | `11,147,726 / 11,291,283` | `1.37x` |
| `printf` | `26.98 / 28.39` | `203,992 / 211,212` | `17,291,975 / 18,265,568` | `1.21x` |

### Real Eva Workloads (Offline `framac-dropin-src:local`)

Upstream benchmarks run 5 timed iterations after 1 warmup; synthetic stress benchmarks run 3 timed iterations after 1 warmup. Alarm line counts and exit codes are compared for all 10 workloads.

The run recorded below ended with report status `failed`: its upstream geomeans exceed the `<= 1.10x` gate. The native and patched workloads run one after the other, not interleaved, and other containers shared the host during this run.

| Workload | Kind | Vanilla Med (s) | Patched Med (s) | Wall Ratio | Wall Min Ratio | CPU Ratio | Alarms (Van / Pat) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `CruiseControl` | upstream | `0.8089` | `0.9356` | `1.157x` | `1.152x` | `1.156x` | `17 / 17` |
| `recursion` | upstream | `0.3092` | `0.3111` | `1.006x` | `1.018x` | `1.006x` | `50 / 50` |
| `octagons_domains` | upstream | `0.3112` | `0.3484` | `1.120x` | `1.190x` | `1.120x` | `24 / 24` |
| `auto_loop_unroll` | upstream | `0.5248` | `0.6234` | `1.188x` | `1.206x` | `1.188x` | `36 / 36` |
| `logic` | upstream | `0.2615` | `0.3001` | `1.148x` | `1.141x` | `1.150x` | `79 / 79` |
| `taint` | upstream | `0.2449` | `0.2685` | `1.096x` | `1.097x` | `1.092x` | `23 / 23` |
| `gauges` | upstream | `0.3439` | `0.3946` | `1.147x` | `1.166x` | `1.147x` | `37 / 37` |
| `behaviors2` | upstream | `0.2578` | `0.3027` | `1.174x` | `1.137x` | `1.174x` | `7 / 7` |
| `eva_workload_bench_slevel40` | synthetic stress | `3.0954` | `4.2616` | `1.377x` | `1.389x` | `1.377x` | `7 / 7` |
| `eva_workload_bench_p3` | synthetic stress | `8.0787` | `16.3976` | `2.030x` | `1.746x` | `2.027x` | `2 / 2` |
| **Upstream Geomean (8 real Eva workloads)** | **upstream** | -- | -- | **`1.128x`** | **`1.137x`** | **`1.128x`** | **`0` mismatches** |
| **All-10 Geomean** | **all** | -- | -- | **`1.220x`** | -- | **`1.220x`** | **`0` mismatches** |

With the previous adapter, [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json) gave upstream geomeans of `1.033x` wall, `1.060x` wall min and `1.033x` CPU.

### Microbenchmark (`1%` Delta Operations & `Make_with_compositional_bool`, `N = 64 .. 4096`)

Per-operation times of the suite's microbenchmark, vanilla against patched in the same run. Each call of an extracted `*_hc` function allocates its frame, which shows in the words per `add` on small maps; `find` routes through `pt_find` on the encoded `Z.t` key in both adapters.

| `N` (mutated) | `join_nocache` (van / pat, ratio) | `join_cached` (van / pat, ratio) | `find_16` (van / pat, ratio) | `add` (van / pat, ratio) | `add_comp_false` (van / pat, ratio) | `set_union` (van / pat, ratio) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `64` (`1`) | `0.309 / 1.015 us` (`3.285x`) | `0.017 / 0.017 us` (`1.000x`) | `0.213 / 1.932 us` (`9.070x`) | `0.274 / 1.122 us` (`4.095x`) | `0.282 / 1.176 us` (`4.170x`) | `0.019 / 0.016 us` (`0.842x`) |
| `256` (`2`) | `0.728 / 2.456 us` (`3.374x`) | `0.019 / 0.019 us` (`1.000x`) | `0.237 / 2.505 us` (`10.570x`) | `0.333 / 1.430 us` (`4.294x`) | `0.345 / 1.485 us` (`4.304x`) | `0.018 / 0.018 us` (`1.000x`) |
| `1024` (`10`) | `3.752 / 12.914 us` (`3.442x`) | `0.017 / 0.016 us` (`0.941x`) | `0.274 / 3.142 us` (`11.467x`) | `0.407 / 1.796 us` (`4.413x`) | `0.411 / 1.855 us` (`4.513x`) | `0.018 / 0.017 us` (`0.944x`) |
| `4096` (`40`) | `18.206 / 57.131 us` (`3.138x`) | `0.017 / 0.017 us` (`1.000x`) | `0.307 / 3.653 us` (`11.899x`) | `0.534 / 2.124 us` (`3.978x`) | `0.520 / 2.186 us` (`4.204x`) | `0.018 / 0.030 us` (`1.667x`) |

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

To compose on top of Unified Drop-In v5, apply `kernel_patch`, `engine_patch`, `non_eva_patch`, `v4_patch`, and `v5_patch` first, then run [`./apply_hptmap_kernel_patch.sh`](./apply_hptmap_kernel_patch.sh) (which auto-detects `src/lib/dune` and applies [`./patches/lib_dune_v5.patch`](./patches/lib_dune_v5.patch) or its order-independent fallback). `v5_patch` applies to the fork's upstream base `9cc2d11373`, not to the image's `438c6df4c2`.

### Full Offline E2E Pipeline & Host QA

1. **Offline Docker E2E runner** (inside `framac-dropin-src:local` with `--network=none` + `docker cp`, never `-v` bind mounts):
   [`./run_hptmap_kernel_dropin.sh`](./run_hptmap_kernel_dropin.sh)
2. **Host QA tests & lint**:
   - `python -m pytest dropin-integration/tests/test_hptmap_kernel_patch.py`
   - `ruff check dropin-integration/hptmap_kernel_patch dropin-integration/tests/test_hptmap_kernel_patch.py`
   - `ruff format --check dropin-integration/hptmap_kernel_patch dropin-integration/tests/test_hptmap_kernel_patch.py`
