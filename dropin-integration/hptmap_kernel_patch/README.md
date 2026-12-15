# Kernel-Wide `Hptmap_core` Drop-In (`hptmap_kernel_patch`)

Routes Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) kernel Patricia maps and sets (`src/lib/utils/hptmap.ml` and `src/lib/utils/hptset.ml`) through the Rocq-verified `Hptmap_core` ([`../../hptmap-verified/`](../../hptmap-verified/README.md)) using canonical node trees (`TEmpty | TLeaf | TBranch`), per-project `State_builder.Hashconsing_tbl` (`PatriciaHashconsTbl`), and per-call frames in which `intern_core` resolves the children of every node an extracted `*_hc` function builds, without hashing raw trees.

Trusted computing base boundaries, symbol routing (`52` `Hptmap_core_rocq` symbols), `Obj.repr` reduction (`5` checks / `10` calls -> `2` checks / `4` calls via explicit typed `Has_comp` and typed `symmetric_binary_predicate` dispatch), and `rehash_ref` / adapter assumptions are documented in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).

## Summary Metrics

All results below were produced offline (`--network=none`) inside `framac-dropin-src:local`. The native and standalone phases of [`./run_hptmap_kernel_dropin.sh`](./run_hptmap_kernel_dropin.sh) for the patch as it is now are recorded in [`./hptmap_kernel_standalone_report.json`](./hptmap_kernel_standalone_report.json) (builds and ptests at `-j 4`). Its composed phase (Unified v5 + this patch) stops before this patch is applied: [`../v5_patch/patches/eacsl_ocaml.patch`](../v5_patch/patches/eacsl_ocaml.patch) was rebased onto the fork's upstream base `9cc2d11373`, which the image does not contain, and does not apply to its `438c6df4c2` (`composed_phase` of that report). The last full report, [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json), was taken on `2026-12-10` with the previous adapter (reverse table `CoreLookupTbl`); the rows marked *previous adapter* quote it.

| Gate / Metric | Result | Evidence |
| :--- | :--- | :--- |
| Upstream patch surface | `src/lib/utils/hptmap.ml` (`+1,043/-1,138`; `0` `Obj.magic`, `0` `assert false`, `2` `Obj.repr` checks / `4` calls), `src/lib/utils/hptset.ml` (`+3/-2`), `src/lib/dune` (`+1/-1`) | [`./patches/hptmap_kernel.patch`](./patches/hptmap_kernel.patch) |
| Verified OCaml library | `frama-c.verified_hptmap_kernel` (`0` collisions with `kernel`/`non_eva`/`v4`/`v5`) | [`./verified_hptmap_kernel.dune`](./verified_hptmap_kernel.dune) |
| Composition (standalone) | Clean apply, build (`76.5s` at `-j 4`), `dune runtest src/lib`, `0` cross-layer overlaps outside `src/lib/dune` | [`./hptmap_kernel_standalone_report.json`](./hptmap_kernel_standalone_report.json) |
| Composition (Unified v5), previous adapter | Clean apply, build (`74.1s` v5+hptmap), `dune runtest src/lib`, defects `4/4`, controls `4/4`, stresses `5/5` | [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json) |
| Live Frama-C defects fixed | `4/4` (`HPT-01`..`HPT-04`, GitHub `#416`--`#419`) reproduced on vanilla, fixed standalone | [`./reproducers/hptmap_kernel_suite.ml`](./reproducers/hptmap_kernel_suite.ml) |
| Paired controls | `4/4` passing on vanilla and standalone patched (`0` regressions) | [`./hptmap_kernel_standalone_report.json`](./hptmap_kernel_standalone_report.json) |
| Runtime, canonical-subtree & GC stress suites | `5/5` passing (`Project.copy`/marshalling/`rehash`/cross-project isolation, `Datatype` laws, OR+XOR 25k-tree GC stress `delta=-1,530 w`, canonical `fold2`/`binary_predicate` subtrees & `O(log N)` comp scaling `1.045x`, callbacks) | [`./reproducers/hptmap_kernel_suite.ml`](./reproducers/hptmap_kernel_suite.ml) |
| Upstream `ptests` (11 kernel/Eva/WP suites) | `1888 / 1888` byte-for-byte identical, `0` unexpected regressions (`exit 0`, `87.5s` patched vs `99.2s` native at `-j 4`) | [`./hptmap_kernel_standalone_report.json`](./hptmap_kernel_standalone_report.json), [`./ptests_classification.json`](./ptests_classification.json) |
| Real upstream Eva workloads (8 benchmarks, 5 reps) | Geomean **`0.910x`** wall median / **`0.909x`** CPU median / **`0.951x`** wall min (`<= 1.10x` target), `0` alarm mismatches; previous adapter **`1.033x`** CPU | [`./hptmap_kernel_standalone_report.json`](./hptmap_kernel_standalone_report.json) |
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

| Workload | Kind | Vanilla Med (s) | Patched Med (s) | Wall Ratio | Wall Min Ratio | CPU Ratio | Alarms (Van / Pat) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `CruiseControl` | upstream | `0.9607` | `0.9901` | `1.031x` | `1.024x` | `1.029x` | `17 / 17` |
| `recursion` | upstream | `0.3576` | `0.3207` | `0.897x` | `0.931x` | `0.896x` | `50 / 50` |
| `octagons_domains` | upstream | `0.4194` | `0.3421` | `0.816x` | `0.926x` | `0.816x` | `24 / 24` |
| `auto_loop_unroll` | upstream | `0.7089` | `0.6529` | `0.921x` | `1.006x` | `0.920x` | `36 / 36` |
| `logic` | upstream | `0.3884` | `0.3073` | `0.791x` | `0.829x` | `0.790x` | `79 / 79` |
| `taint` | upstream | `0.3009` | `0.2897` | `0.963x` | `1.005x` | `0.962x` | `23 / 23` |
| `gauges` | upstream | `0.4542` | `0.4039` | `0.889x` | `0.890x` | `0.891x` | `37 / 37` |
| `behaviors2` | upstream | `0.3083` | `0.3079` | `0.999x` | `1.019x` | `0.998x` | `7 / 7` |
| `eva_workload_bench_slevel40` | synthetic stress | `3.8841` | `4.3646` | `1.124x` | `1.161x` | `1.122x` | `7 / 7` |
| `eva_workload_bench_p3` | synthetic stress | `11.6492` | `12.7726` | `1.096x` | `1.124x` | `1.096x` | `2 / 2` |
| **Upstream Geomean (8 real Eva workloads)** | **upstream** | -- | -- | **`0.910x`** | **`0.951x`** | **`0.909x`** | **`0` mismatches** |
| **All-10 Geomean** | **all** | -- | -- | **`0.947x`** | -- | **`0.946x`** | **`0` mismatches** |

With the previous adapter, [`./hptmap_kernel_report.json`](./hptmap_kernel_report.json) gave upstream geomeans of `1.033x` wall, `1.060x` wall min and `1.033x` CPU.

### Microbenchmark (`1%` Delta Operations & `Make_with_compositional_bool`, `N = 64 .. 4096`)

Per-operation times of the suite's microbenchmark, vanilla against patched in the same run. Each call of an extracted `*_hc` function allocates its frame, which shows in the words per `add` on small maps; `find` routes through `pt_find` on the encoded `Z.t` key in both adapters.

| `N` (mutated) | `join_nocache` (van / pat, ratio) | `join_cached` (van / pat, ratio) | `find_16` (van / pat, ratio) | `add` (van / pat, ratio) | `add_comp_false` (van / pat, ratio) | `set_union` (van / pat, ratio) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `64` (`1`) | `0.309 / 1.014 us` (`3.282x`) | `0.018 / 0.017 us` (`0.944x`) | `0.228 / 1.966 us` (`8.623x`) | `0.431 / 1.113 us` (`2.582x`) | `0.271 / 1.168 us` (`4.310x`) | `0.017 / 0.017 us` (`1.000x`) |
| `256` (`2`) | `0.731 / 2.491 us` (`3.408x`) | `0.019 / 0.016 us` (`0.842x`) | `0.246 / 2.703 us` (`10.988x`) | `0.335 / 1.498 us` (`4.472x`) | `0.348 / 1.540 us` (`4.425x`) | `0.019 / 0.017 us` (`0.895x`) |
| `1024` (`10`) | `3.749 / 13.241 us` (`3.532x`) | `0.019 / 0.016 us` (`0.842x`) | `0.284 / 3.154 us` (`11.106x`) | `0.429 / 1.849 us` (`4.310x`) | `0.493 / 1.895 us` (`3.844x`) | `0.019 / 0.017 us` (`0.895x`) |
| `4096` (`40`) | `20.049 / 58.366 us` (`2.911x`) | `0.017 / 0.017 us` (`1.000x`) | `0.311 / 3.800 us` (`12.219x`) | `0.533 / 2.467 us` (`4.629x`) | `0.533 / 2.157 us` (`4.047x`) | `0.018 / 0.015 us` (`0.833x`) |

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
