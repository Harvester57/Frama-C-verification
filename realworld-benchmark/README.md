# Real-World C Benchmark Campaign: Vanilla Frama-C 35.0~~dev vs. Unified Drop-in v4

This directory contains a reproducible, strictly offline head-to-head benchmark campaign comparing unpatched **vanilla Frama-C `35.0~~dev` (`438c6df4c2`)** against **Unified Drop-in v4 (`frama-c-verified`**, composing 25 Rocq-verified cores across 4 patch layers plus 8 overlaid Eva domain plugins) across **19 real-world open-source C codebases** spanning **440 LoC to 52,650 LoC** (**270,260 raw LoC**, **76,024 preprocessed CIL statements**, **2,802 functions**).

All measurements come directly from [`./reports/realworld_bench_report.json`](./reports/realworld_bench_report.json), produced offline (`--network=none`) inside [`./Dockerfile.corpus`](./Dockerfile.corpus) (`framac-realworld-corpus:local` built on `framac-dropin-src:local`, OCaml 5.5.2, Zarith 1.14, Alt-Ergo 2.6.4, 32 x86-64 CPUs, 35 GiB RAM) by [`./run_realworld_bench.sh`](./run_realworld_bench.sh) and [`./analyze_bench.py`](./analyze_bench.py).

- Detailed Axis 1 soundness & reverse-delta triage: [`./SOUNDNESS_TRIAGE.md`](./SOUNDNESS_TRIAGE.md)
- Detailed Axis 3 5k-50k+ LoC scaling curves & `Hptmap_core` hotspot backlog: [`./SCALING_PROFILE.md`](./SCALING_PROFILE.md)
- Pinned corpus manifest & SHA-256 provenance: [`./corpus_manifest.json`](./corpus_manifest.json)
- Driver harnesses & deterministic SQLite slicer: [`./harnesses/`](./harnesses/)
- Host QA test suite: [`./tests/test_realworld_bench.py`](./tests/test_realworld_bench.py)

## Executive Summary Across All Three Axes

1. **Axis 1 (Soundness Impact):**
   - **Verified cores (`core-eva-rte`, 19/19 targets; `wp-and-slicing`, 8/8 valid targets): zero soundness regressions and high live bug-fixing impact on unmodified real-world C code.**
     - `Rte_core` **`#192`** restored **229 silently dropped `float_to_int` runtime-error checks** on typedef'd integer casts (`int32_t`, `uint32_t`, `uint16_t`, `int64_t`, `size_t`, `khint_t`, `mp_limb_t`, `sqlite3_int64`) across 9 real codebases (`oscs_microstrain`: +154, `oscs_papabench`: +21, `oscs_libspng`: +20, `oscs_chrony`: +14, `musl_math`: +6, `oscs_mini_gmp`: +6, `oscs_khash`: +4, `oscs_genann`: +2, `sqlite_core_50k`: +2).
     - `Rte_core` **`#194`** upgraded real-arithmetic `float_to_int` bounds to exact IEEE-754 `\add_double`/`\mul_double`/`\sub_float`/`\neg_double` predicates across 6 real codebases (`musl_math`, `oscs_chrony`, `oscs_microstrain`, `oscs_papabench`, `sqlite_core_50k`, `oscs_libspng`).
     - `KernelSpec_core` **`#214` / `#212`** fired live on **Mbed TLS v3.6.2** (downgrading `stdlib.h:627:free:precondition:freeable` from unsound `Valid` to sound `Unknown` in the presence of indirect function pointer `mbedtls_free_func = free` in `platform.c`) and on **musl `string` WP** (downgrading 6 hypothesis-dependent `verified_copy_bytes` properties from `Valid` to `Partially proven`).
     - `SymbolicLocs_core` **`#59`** fired live on **libspng** (`spng.c:2304` `spng_ctx_free`), restoring 2 `!\dangling` / `\initialized` alarms after `spng__free()` that native `symbolic-locations` silently erased; `EvaGlue_core` **`#198`** fired live on **libyaml** (`src/api.c:261`, `src/reader.c:70`), restoring 9 alarms suppressed by native `equality`.
     - `CilTransform_core` **`#243`** materialized conditional assignment temporaries across 5 codebases (`freertos_kernel`, `oscs_libyaml`, `oscs_mini_gmp`, `oscs_papabench`, `sqlite_core_50k`).
     - **WP + PDG (`wp-and-slicing`, 8/8 completing targets):** `53/70` WP VCs proved identically (`0` VC regressions, `8/8` PDGs computed identically).
   - **Critical unverified-adapter regression caught by real-world testing (`verified_bitwise.ml` only; 0 bugs in Rocq-verified `BitwiseOffsm_core`):**
     - **Adapter Bug #1 (`verified_bitwise.ml:659-660`):** `forward_binop` narrowed Eva's unwrapped mathematical `CVal.forward_binop` left-shift output against `BitwiseOffsm_core`'s wrapped modular output before `rewrap_integer`, causing false `Bottom` / `NON TERMINATING FUNCTION` on `mbedtls_core` (`aes.c:436`, `-1,746` reached statements) and `musl_math` (`exp.c:118`, `pow.c:64`, `sqrt.c:50`, `-488` reached statements).
     - **Adapter Bug #2 (`verified_bitwise.ml:170, 575, 622`):** `Ival.is_float` returned `true` for integer `0` (`Ival.zero`), causing `~0` (`BNot 0`) to take the `#38` float fallback and overwrite `{0xFFFFFFFF}` with `Cvalue.V.top` (`{{ ANYTHING }}`), creating `+11` spurious escaping/overflow alarms on `freertos_kernel` (`event_groups.c:637`) and `+55` spurious `!\is_NaN` alarms on `oscs_papabench`.
     - All other 6 verified Eva domains (`verified-sign`, `verified-equality`, `verified-symbolic-locs`, `verified-taint`, `verified-octagon`, `verified-gauges`) plus `verified-multidim` exhibited **zero soundness regressions** across all 19 targets.
     - See [`./SOUNDNESS_TRIAGE.md`](./SOUNDNESS_TRIAGE.md) for minimal standalone reproducers and 100% per-delta classification.

2. **Axis 2 (Stability Impact):**
   - **Core stack (`core-eva-rte` 19/19, `wp-and-slicing` 8/8 valid targets): 0 crashes, 0 hangs, 0 new exceptions** (3 identical `wp-and-slicing` non-zero exits on both vanilla and verified are documented Frama-C/harness limitations: WP 128-bit float unimplemented feature on `musl_math`, missing `__FC_assert` spec abort on `oscs_mini_gmp`, and `-wp-fct` function name `parse_null` on `oscs_x509_parser`).
   - **Multi-domain Eva (`full-domains-eva` & `full-domains-eva-no-multidim`):** vanilla Frama-C exited `0` on all 19 targets (`0` vanilla crashes to eliminate in this corpus), while `frama-c-verified` hit **10 hard timeouts (`exit 124`)** and **1 OOM (`SIGKILL`, exit `137`, `32,789 MiB` RSS)** on large targets:
     - `8/10` timeouts occur only when `verified-multidim` is enabled (`24.34x` median wall-time overhead).
     - `2/10` timeouts (`oscs_miniz`, `oscs_x509_parser`) and the `1` OOM (`oscs_microstrain`, `32,789 MiB`) persist without `verified-multidim`, pinpointed by per-domain profiling to `verified-bitwise` (`3,656 MiB` RSS in 20s on `oscs_microstrain`) and `verified-equality` (`939 MiB` in 20s) lacking hash-consed `Hptmap` subtree sharing.

3. **Axis 3 (Performance & Memory Footprint, 440 LoC to 52,650 LoC):**
   - **`core-eva-rte` (19/19 targets, up to 52.6k LoC):** **`1.0445x`** median wall time (`1.0447x` geomean, `1.0175x`-`1.0772x`), **`1.0244x`** median peak RSS (`1.0389x` max), **`1.0356x`** minor words, **`0.9998x`** major words. Overhead stays flat across all four LoC buckets (`1.0280x` at `<5k` to `1.0652x` at `30k-50k+`).
   - **`wp-and-slicing` (8/8 completing targets):** **`1.0193x`** median wall time (`1.0227x` geomean, `0.9837x`-`1.0737x`), **`1.0277x`** median peak RSS, **`1.0042x`** major words.
   - **`full-domains-eva-no-multidim` (16/19 completing pairs):** **`2.0031x`** median wall time (`1.9199x` RSS, `6.8868x` major words), climbing to **`7.7416x`** wall time and **`56.6511x`** major words in the `30k-50k+` bucket.
   - **`full-domains-eva` (11/19 completing pairs):** **`5.1286x`** median wall time (`1.7271x` RSS), reaching **`31.7672x`** wall time and **`20.7100x`** RSS (`5,103 MiB`) on `sqlite_core_50k` (`52,650` LoC).
   - **Per-domain hotspot ranking (32 ablation runs across 4 scaling targets):** `#1 verified-multidim` (`24.34x` wall, `4.89x` RSS, `18.00x` major words), `#2 verified-bitwise` (`1.40x` wall, `2.48x` RSS, `3.48x` major words, `3,656 MiB` in 20s on `microstrain`), `#3 verified-equality` (`1.26x` wall, `3.78x` max on `libspng`, `1.75x` major words), `#4 verified-octagon` (`1.08x` wall, `1.25x` major words), `#5 verified-sign` / `verified-gauges` (`1.08x`-`1.09x` wall). See [`./SCALING_PROFILE.md`](./SCALING_PROFILE.md).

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

## Headline Results by Analysis Profile

| Profile | Completed Pairs | Vanilla Fails | Verified Fails | Wall Ratio (Median) | Wall Ratio (Geomean) | Wall Ratio (Min / Max) | Peak RSS Ratio (Median / Max) | Minor Words Ratio (Median) | Major Words Ratio (Median) |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- | :--- | ---: | ---: |
| `core-eva-rte` | 19 / 19 | 0 | 0 | **1.0445x** | **1.0447x** | 1.0175x / 1.0772x | **1.0244x** / 1.0389x | 1.0356x | 0.9998x |
| `wp-and-slicing` | 8 / 11 | 3 | 3 | **1.0193x** | **1.0227x** | 0.9837x / 1.0737x | **1.0277x** / 1.0343x | 1.0249x | 1.0042x |
| `full-domains-eva-no-multidim` | 16 / 19 | 0 | 3 | **2.0031x** | **2.0006x** | 0.4255x / 13.1513x | **1.9199x** / 7.5578x | 2.3201x | 6.8868x |
| `full-domains-eva` | 11 / 19 | 0 | 8 | **5.1286x** | **5.7991x** | 0.4049x / 39.6794x | **1.7271x** / 20.7100x | 3.8282x | 2.8889x |

## Axis 2: Stability Matrix (All Non-Zero Exits)

| Target | Bucket | Profile | Vanilla RC / Class | Verified RC / Class | Outcome & Root Cause |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `musl_math` | `<5k` | `wp-and-slicing` | `3` (`ExitCode_3`) | `3` (`ExitCode_3`) | `both_failed`: upstream WP `[Plug-in wp] 128-bits floats` unimplemented feature |
| `oscs_mini_gmp` | `5k-15k` | `wp-and-slicing` | `1` (`AbortFatal`) | `1` (`AbortFatal`) | `both_failed`: `-kernel-warn-key annot:missing-spec=abort` on `__FC_assert` under WP |
| `oscs_x509_parser` | `5k-15k` | `wp-and-slicing` | `1` (`ExitCode_1`) | `1` (`ExitCode_1`) | `both_failed`: manifest `-wp-fct` included non-existent `parse_null` |
| `oscs_genann` | `<5k` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: `verified-multidim` 24x slowdown (`300s` limit) |
| `oscs_jsmn` | `<5k` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: `verified-multidim` 24x slowdown (`300s` limit) |
| `oscs_libspng` | `<5k` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: `verified-multidim` (`148.5s` alone) + `verified-equality` (`29.6s`) exceeded `300s` |
| `oscs_miniz` | `5k-15k` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: `verified-multidim` + non-hashconsed domain state exceeded `300s` |
| `oscs_miniz` | `5k-15k` | `full-domains-eva-no-multidim` | `0` | `124` (`Timeout`) | `new_verified_failure`: vanilla took `88.3s`; non-hashconsed `bitwise` + `equality` exceeded `300s` |
| `oscs_x509_parser` | `5k-15k` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: `verified-multidim` + non-hashconsed domain state exceeded `300s` |
| `oscs_x509_parser` | `5k-15k` | `full-domains-eva-no-multidim` | `0` | `124` (`Timeout`) | `new_verified_failure`: `190` globals + non-hashconsed `bitwise` / `equality` exceeded `300s` |
| `oscs_libyaml` | `15k-30k` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: `verified-multidim` on `16,592` CIL statements exceeded `300s` |
| `oscs_chrony` | `30k-50k+` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: `verified-multidim` on `241` globals exceeded `600s` (completes in `187.5s` without `multidim`) |
| `oscs_microstrain` | `30k-50k+` | `full-domains-eva` | `0` | `124` (`Timeout`) | `new_verified_failure`: `verified-multidim` + `verified-bitwise` exceeded `600s` |
| `oscs_microstrain` | `30k-50k+` | `full-domains-eva-no-multidim` | `0` | `137` (`SIGKILL`) | `new_verified_failure`: OOM at `32,789.29 MiB` RSS; bisected to `verified-bitwise` (`3,656 MiB` in 20s) |

## Reproducing the Offline Campaign

1. Build the deterministic corpus image layer once (verifies all archive SHA-256 checksums):
   ```powershell
   docker build -t framac-realworld-corpus:local -f realworld-benchmark/Dockerfile.corpus realworld-benchmark
   ```
2. Run the full paired campaign strictly offline (`--network=none`) without host bind mounts (`docker create` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f`):
   ```powershell
   git archive --format=tar HEAD -o repo.tar
   docker create --network=none --name rw-bench framac-realworld-corpus:local bash -lc "mkdir -p /tmp/work /tmp/out && tar -xf /tmp/stage/repo.tar -C /tmp/work && bash /tmp/work/realworld-benchmark/run_realworld_bench.sh /tmp/work /tmp/out"
   docker cp repo.tar rw-bench:/tmp/stage/
   docker start -a rw-bench
   docker cp rw-bench:/tmp/out/realworld_bench_report.json realworld-benchmark/reports/realworld_bench_report.json
   docker rm -f rw-bench
   ```
3. Run host QA verification gates:
   ```powershell
   python -m pytest realworld-benchmark/tests
   python -m ruff check realworld-benchmark
   python -m ruff format --check realworld-benchmark
   python -m mypy realworld-benchmark
   ```
