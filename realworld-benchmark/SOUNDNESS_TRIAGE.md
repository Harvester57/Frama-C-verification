# Axis 1 Soundness & Alarm-Delta Triage (Unified v5 + Stage B/C)

Back to [`./README.md`](./README.md). Complete machine-readable datasets:
- Unified v5 + Stage B/C (`3239f88e20` vs. vanilla `e9c3c961da`): [`./reports/realworld_bench_v5_stagec_report.json`](./reports/realworld_bench_v5_stagec_report.json)
- Unified v4 baseline (`438c6df4c2` vs. v4): [`./reports/realworld_bench_report.json`](./reports/realworld_bench_report.json)
- Upstream defect catalog: [`../docs/DEFECT_CATALOG.md`](../docs/DEFECT_CATALOG.md)

## Verdict: Zero Soundness Regressions Across All 19 Real-World Codebases

Across **68 paired `(target, profile)` runs** (**57** completing cleanly on both vanilla `e9c3c961da` and verified `3239f88e20`, up from `54` in v4), the comparator identified **34 soundness-direction pairs** (`919` raw property-key differences before `tmp_N` normalization) and **19 reverse-direction pairs** (`632` raw property-key differences before `tmp_N` normalization), plus `1` pair (`musl_string` `wp-and-slicing`) with `6` `other`-category `Valid -> Partially proven` consolidations.

**Every single alarm and property delta has been triaged (`100%` coverage) with `0` soundness regressions:**

- **Category A (Verified Soundness Fixes & Conservative Precision Boundaries — `0` regressions):** Live real-world firings of catalogued Unified v4/v5 defects (`#59`, `#192`, `#194`, `#198`, `#212`/`#214`, `#243`) plus documented sound conservative boundaries (`#57` `verified-symbolic-locs` reuse, `verified-octagon` relation retention, `verified-multidim` initialization conservatism, and `oscs_microstrain`/`musl_math` conservative alarms).
- **Category B (Justified Precision / Normalization Deltas — `0` regressions):** `#243` `cabs2cil` temporary variable renumbering (`tmp_k` -> `tmp_{k+m}`) and branch-alarm merging, `#194` IEEE-754 predicate syntax replacement (`a * b` -> `\mul_double(a, b)`, `a - b` -> `\sub_float(a, b)`, `-c` -> `\neg_double((double)c)`), and `verified-multidim` proving `2` genuinely initialized `tweetnacl` Poly1305 array accesses (`tweetnacl.c:207`).
- **Category C (v4 `verified_bitwise.ml` Adapter Bugs #1 & #2 — `100% RESOLVED` in `3239f88e20`):** Both unverified glue bugs discovered by the v4 campaign (`Shiftlt` unwrapped-vs-wrapped narrowing and `Ival.is_float Ival.zero = true`) were fixed in `frama-c-verified` prior to `3239f88e20` and are verified completely eliminated across `mbedtls_core`, `musl_math`, `freertos_kernel`, and `oscs_papabench` (see Section 3 below).

No brand-new uncatalogued upstream Frama-C soundness bugs were triggered outside the already-catalogued `#57`/`#59`/`#192`/`#194`/`#198`/`#212`/`#214`/`#243` defects.

## 1. Live Real-World Firings of Catalogued Unified v4/v5 Soundness Fixes

| Catalog Issue | Verified Core | Real-World Targets Affected | Quantitative Impact | Mechanism |
| :--- | :--- | :--- | :--- | :--- |
| **`#192`** | `Rte_core` | `oscs_microstrain` (+154), `oscs_papabench` (+21), `oscs_libspng` (+20), `oscs_chrony` (+14), `musl_math` (+6), `oscs_mini_gmp` (+6), `oscs_khash` (+4), `oscs_genann` (+2), `sqlite_core_50k` (+2) | **229 restored `float_to_int` checks across 9 codebases** | Vanilla RTE drops `float_to_int` guards whenever the cast target is a `typedef` (`int32_t`, `uint32_t`, `uint16_t`, `size_t`, `khint_t`, `mp_limb_t`, `sqlite3_int64`); `Rte_core` unrolls typedefs before checking `TInt`. |
| **`#194`** | `Rte_core` | `oscs_microstrain` (144 in both `core-eva-rte` and `full-domains-eva-no-multidim`), `oscs_papabench` (12 in `core-eva-rte`, 1 in `full-domains`/`wp`), `oscs_chrony` (10), `musl_math` (7 across all 3 Eva profiles), `sqlite_core_50k` (1) | **174+ upgraded `float_to_int` / `is_nan` predicates across 5 codebases** | Vanilla `Alarms.create_predicate` emits real-arithmetic `*`/`+`/`-` in `float_to_int` bounds; `Rte_core` emits rounded IEEE-754 `\mul_double`/`\add_double`/`\sub_float`/`\neg_double`. |
| **`#214`** | `KernelSpec_core` | `mbedtls_core` (all 4 profiles: `core-eva-rte`, `full-domains-eva`, `full-domains-eva-no-multidim`, `wp-and-slicing`) | **`1` live `Valid -> Unknown` soundness fix on `stdlib.h:627:free` (all 4 profiles)** | Mbed TLS `platform.c` stores `&free` into function pointer `mbedtls_free_func`; vanilla `Statuses_by_call` ignores indirect calls and consolidates `free`'s `freeable` precondition as `Valid`, while `KernelSpec_core` soundly reports `Unknown`. |
| **`#212` / `#214`** | `KernelSpec_core` | `musl_string` (`wp-and-slicing`) | **`6` live `Valid -> Partially proven` consolidations** | `verified_copy_bytes` postcondition, assigns, termination, and loop invariants depend on callsite hypotheses; `KernelSpec_core` prevents premature consolidation to unconditional `Valid`. |
| **`#59`** | `SymbolicLocs_core` | `oscs_libspng` (`full-domains-eva-no-multidim`) | **`2` restored `!\dangling` / `\initialized` alarms (`spng.c:2304`)** | Inside `spng_ctx_free`'s `for` loop calling `spng__free(ctx, ctx->splt_list[i].entries)`, native `symbolic-locations` failed to invalidate the symbolic key on `free()`, erasing both alarms; `verified-symbolic-locs` restored both. |
| **`#198`** | `EvaGlue_core` / `Equality_core` | `oscs_libyaml` (`full-domains-eva`, `full-domains-eva-no-multidim`), `sqlite_core_50k` (`full-domains-eva`, `full-domains-eva-no-multidim`) | **`+9` alarms restored in `libyaml` (`api.c:261`, `reader.c:70`, `reader.c:76`), `+6` in `sqlite_core_50k`** | Native `Equality_domain.coop_eval` returns `Alarmset.none`, suppressing `differing_blocks` and `signed_overflow` alarms on repeated pointer-subtraction / arithmetic expressions; `verified-equality` returns `Alarmset.all`. |
| **`#243`** | `CilTransform_core` | `oscs_papabench` (+33 stmts), `oscs_mini_gmp` (+12), `sqlite_core_50k` (+10), `oscs_libyaml` (+6), `freertos_kernel` (+3) | **5 codebases, `+64` materialized conditional statements** | `cabs2cil` preserves full `tresult` conversion chains on `x = c ? e2 : e3` via a materialized `tmp` variable. Renumbers subsequent `tmp_k` names in CSV keys and merges duplicated per-branch checks (`freertos_kernel` 4 dead `\aligned(pxCurrentTCB)` checks, `sqlite_core_50k` `-2` merged branch alarms, `oscs_mini_gmp` `-2` merged branch alarms). |
| **`#57` / Conservative Boundaries** | `SymbolicLocs_core`, `Octagons_core`, `Multidim_core`, `Equality_core` | `oscs_papabench` (+6), `musl_math` (+2), `oscs_chrony` (+2), `oscs_microstrain` (+2), `oscs_jsmn` (+1), `tweetnacl_crypto` (+1) | **14 conservative alarms (strictly sounder)** | `verified-symbolic-locs` conservative reuse (`jsmn/testutil.h:52`, `papabench` `nav.c:162,164` & `pp_math.c:34,39`), `musl_math` (`__rem_pio2.c:175` `\initialized(&tx[i])`, `__rem_pio2_large.c:302` `index_bound:jz < 20`), `oscs_chrony` (`regress.c:283` `index_bound`, `regress.c:47` `\initialized(&y[j])`), `oscs_microstrain` (`mip_sdk_inteface.c:749,756` `\aligned(device_interface_0,alignof(mip_interface))`), and `tweetnacl_crypto` (`tweetnacl_driver.c:55` `\initialized(in + i)`). |

## 2. Complete Per-Pair Classification Table (All 34 Soundness Pairs, 19 Reverse Pairs & 1 `other` Pair)

Every completing pair with any property, alarm, or statement delta between vanilla `e9c3c961da` and verified `3239f88e20` is listed below (`22` additional completing pairs are `100%` byte-identical in properties, alarms, and reached statements):

| Target | Profile | Soundness Flips | Reverse Flips | Other Flips | Alarm Delta | Stmt Delta | Classification |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `freertos_kernel` | `core-eva-rte` | 0 | 4 | 0 | 0 | +3 | **Cat B (`#243`)**: conditional materialization (`tasks.c:2628` `prvGetTCBFromHandle`; 4 dead `\aligned(pxCurrentTCB)` checks merged onto `tmp`) |
| `freertos_kernel` | `full-domains-eva` | 0 | 0 | 0 | 0 | +3 | **Cat B (`#243`)**: +3 stmts, `0` alarm delta (**v4 Adapter Bug #2 `+11` alarms RESOLVED**) |
| `freertos_kernel` | `full-domains-eva-no-multidim` | 0 | 0 | 0 | 0 | +3 | **Cat B (`#243`)**: +3 stmts, `0` alarm delta (**v4 Adapter Bug #2 `+11` alarms RESOLVED**) |
| `freertos_kernel` | `wp-and-slicing` | 0 | 0 | 0 | 0 | +3 | **Cat B (`#243`)**: +3 stmts; WP `4/4` identical |
| `mbedtls_core` | `core-eva-rte` | 1 | 0 | 0 | 0 | 0 | **Cat A (`#214`)**: `stdlib.h:627:free:precondition:freeable` `Valid -> Unknown` |
| `mbedtls_core` | `full-domains-eva` | 1 | 0 | 0 | 0 | 0 | **Cat A (`#214`)**: `stdlib.h:627:free` `Valid -> Unknown`; `0` alarm/stmt delta (**v4 Adapter Bug #1 `-1,746` stmts / `-69` alarms RESOLVED**) |
| `mbedtls_core` | `full-domains-eva-no-multidim` | 1 | 0 | 0 | 0 | 0 | **Cat A (`#214`)**: `stdlib.h:627:free` `Valid -> Unknown`; `0` alarm/stmt delta (**v4 Adapter Bug #1 `-1,746` stmts / `-114` alarms RESOLVED**) |
| `mbedtls_core` | `wp-and-slicing` | 1 | 0 | 0 | 0 | 0 | **Cat A (`#214`)**: `stdlib.h:627:free` `Valid -> Unknown`; WP `9/9` identical |
| `musl_math` | `core-eva-rte` | 13 | 7 | 0 | +6 | 0 | **Cat A (`#192`)** (+6 restored `float_to_int` checks on `int32_t`) + **Cat A/B (`#194`)** (7 IEEE-754 predicate upgrades) |
| `musl_math` | `full-domains-eva` | 9 | 7 | 0 | +2 | 0 | **Cat A/B (`#194`)** (7 predicate upgrades) + **Cat A** (`+2` sound conservative alarms: `__rem_pio2.c:175` `\initialized(&tx[i])`, `__rem_pio2_large.c:302` `index_bound:jz < 20`); **v4 Adapter Bug #1 `-488` stmts RESOLVED** |
| `musl_math` | `full-domains-eva-no-multidim` | 9 | 7 | 0 | +2 | 0 | Same as above (**`#194`** + `+2` sound conservative alarms; **v4 Adapter Bug #1 `-488` stmts RESOLVED**) |
| `musl_string` | `wp-and-slicing` | 0 | 0 | 6 | 0 | 0 | **Cat A (`#212`/`#214`)**: `6` `Valid -> Partially proven` consolidations on `verified_copy_bytes`; WP `14/14` identical |
| `oscs_chrony` | `core-eva-rte` | 24 | 10 | 0 | 0 | 0 | **Cat A (`#192`)** (+14 dead-code `float_to_int` checks on typedefs) + **Cat A/B (`#194`)** (10 IEEE-754 predicate upgrades) |
| `oscs_chrony` | `full-domains-eva-no-multidim` | 2 | 0 | 0 | +2 | 0 | **Cat A**: conservative `verified-octagon` (`regress.c:283` `index_bound`) + `verified-equality` `#198` (`regress.c:47` `\initialized(&y[j])`) |
| `oscs_genann` | `core-eva-rte` | 2 | 0 | 0 | +2 | 0 | **Cat A (`#192`)**: +2 `float_to_int` checks on `size_t` cast at `genann.c:92` |
| `oscs_jsmn` | `full-domains-eva-no-multidim` | 1 | 0 | 0 | +1 | 0 | **Cat A (`#57`)**: conservative `verified-symbolic-locs` reuse (`testutil.h:52` `\initialized(&(t + i)->start)`) |
| `oscs_khash` | `core-eva-rte` | 4 | 0 | 0 | +4 | 0 | **Cat A (`#192`)**: +4 `float_to_int` checks on `khint_t` cast at `khash.c:3` |
| `oscs_libspng` | `core-eva-rte` | 20 | 0 | 0 | 0 | 0 | **Cat A (`#192`)**: +20 dead-code `float_to_int` checks on `uint16_t`/`uint32_t` casts in `spng.c` |
| `oscs_libspng` | `full-domains-eva-no-multidim` | 2 | 0 | 0 | +2 | 0 | **Cat A (`#59`)**: `verified-symbolic-locs` restores `!\dangling` + `\initialized` at `spng.c:2304` (`spng_ctx_free`) after `free()` |
| `oscs_libyaml` | `core-eva-rte` | 47 | 47 | 0 | 0 | +6 | **Cat B (`#243`)**: `tmp_k` renumbering in `emitter.c` (`tmp_77_0` -> `tmp_83_1`; `0` real property changes after normalization) |
| `oscs_libyaml` | `full-domains-eva` | 20 | 11 | 0 | +9 | +6 | **Cat A (`#198`)** (+9 alarms restored at `api.c:261`, `reader.c:70`, `reader.c:76`) + **Cat B (`#243`)** (11 `tmp_k` renumberings) — newly completing in v5+B/C |
| `oscs_libyaml` | `full-domains-eva-no-multidim` | 20 | 11 | 0 | +9 | +6 | Same as above (**`#198`** +9 alarms + **`#243`** 11 `tmp_k` renumberings) |
| `oscs_microstrain` | `core-eva-rte` | 298 | 144 | 0 | +154 | 0 | **Cat A (`#192`)** (+154 `float_to_int` checks on `u32`/`s32` typedefs) + **Cat A/B (`#194`)** (144 IEEE-754 predicate upgrades) |
| `oscs_microstrain` | `full-domains-eva-no-multidim` | 146 | 144 | 0 | +2 | 0 | **Cat A/B (`#194`)** (144 IEEE-754 predicate upgrades) + **Cat A** (`+2` sound conservative `pointer_alignment` alarms at `mip_sdk_inteface.c:749,756`) — newly completing after OOM elimination |
| `oscs_mini_gmp` | `core-eva-rte` | 23 | 17 | 0 | -2 | +12 | **Cat A (`#192`)** (+6 dead-code `float_to_int` checks on `mp_limb_t`) + **Cat B (`#243`)** (17 `tmp_k` renumberings, 2 merged branch alarms; `0` lost checks after `tmp_N` norm) |
| `oscs_mini_gmp` | `full-domains-eva` | 0 | 0 | 0 | 0 | +12 | **Cat B (`#243`)**: +12 stmts, `0` alarm delta |
| `oscs_mini_gmp` | `full-domains-eva-no-multidim` | 0 | 0 | 0 | 0 | +12 | **Cat B (`#243`)**: +12 stmts, `0` alarm delta |
| `oscs_papabench` | `core-eva-rte` | 88 | 67 | 0 | +21 | +33 | **Cat A (`#192`)** (+21 `float_to_int` checks) + **Cat A/B (`#194`)** (5 `float_to_int` + 7 `is_nan` `\neg_double` predicate upgrades) + **Cat B (`#243`)** (9 materialized `is_nan` `tmp_N` + 46 `tmp_k` renumberings) |
| `oscs_papabench` | `full-domains-eva` | 19 | 13 | 0 | +6 | +33 | **Cat A (`#57`)** (`verified-symbolic-locs` +6 `!\is_NaN` at `nav.c:162,164`, `pp_math.c:34,39`) + **Cat A/B (`#194`/`#243`)** (1 predicate upgrade + 12 `tmp_k` renames); **v4 Adapter Bug #2 `+55` spurious alarms RESOLVED** |
| `oscs_papabench` | `full-domains-eva-no-multidim` | 19 | 13 | 0 | +6 | +33 | Same as above (**`#57`** +6 + **`#194`/`#243`**; **v4 Adapter Bug #2 RESOLVED**) |
| `oscs_papabench` | `wp-and-slicing` | 14 | 14 | 0 | 0 | +33 | **Cat A/B (`#194`/`#243`)**: 1 predicate upgrade (`main.c:492`) + 13 `tmp_k` renames, `0` alarm delta; WP `2/9` identical |
| `sqlite_core_50k` | `core-eva-rte` | 54 | 50 | 0 | -1 | +10 | **Cat A (`#192`)** (+2 `float_to_int` on `sqlite3_int64` at `sqlite3OsCurrentTimeInt64` + 1 `float_to_int` at `sqlite3FpDecode` + 1 dead `\aligned`) + **Cat A/B (`#194`)** (`sqlite3FpDecode` `\neg_double`) + **Cat B (`#243`)** (49 `tmp_k` renumberings, 2 merged branch alarms) |
| `sqlite_core_50k` | `full-domains-eva` | 40 | 32 | 0 | +6 | +10 | **Cat A (`#198` + `#57`)** (`+8` sound alarms at `sqlite3_str_vappendf` & `sqlite3FpDecode`, minus 2 `#243` merged branch alarms = `+6` net) + **Cat A/B (`#194`/`#243`)** (1 predicate upgrade + 31 `tmp_k` renumberings) |
| `sqlite_core_50k` | `full-domains-eva-no-multidim` | 40 | 32 | 0 | +6 | +10 | Same as above (**`#198` + `#57` + `#194`/`#243`**) |
| `tweetnacl_crypto` | `full-domains-eva` | 1 | 2 | 0 | -1 | 0 | **Cat B**: justified `verified-multidim` precision proof (`-2` genuinely initialized Poly1305 `r[...]` checks at `tweetnacl.c:207`) + **Cat A** (`+1` conservative `\initialized(in + i)` at `tweetnacl_driver.c:55`) |

## 3. Verification of v4 `verified_bitwise.ml` Adapter Fixes (Closed Regressions)

The two unverified glue bugs originally caught by the v4 campaign in [`../dropin-integration/eva_plugins/verified_bitwise/verified_bitwise.ml`](../dropin-integration/eva_plugins/verified_bitwise/verified_bitwise.ml) (`0` defects in Rocq-verified `BitwiseOffsm_core`) were patched before `3239f88e20` and are verified closed across all four affected real-world codebases:

1. **Adapter Bug #1 (`Shiftlt` unwrapped vs. wrapped narrowing in `forward_binop`) — FIXED:**
   - **v4 symptom:** `forward_binop` narrowed Eva's unwrapped mathematical `CVal.forward_binop` left-shift result against `BitwiseOffsm_core`'s modularly wrapped output before `rewrap_integer`, causing false `Bottom` / `NON TERMINATING FUNCTION` on `mbedtls_core` (`aes.c:436`, `-1,746` statements, `-69`/`-114` alarms) and `musl_math` (`exp.c:118`, `pow.c:64`, `sqrt.c:50`, `-488` statements, `-10`/`-9` alarms).
   - **v5 + Stage B/C verification (`3239f88e20`):** `mbedtls_core` reaches the exact same statement count (`stmt_delta = 0`, `alarm_delta = 0`, `0` reverse flips) on both `full-domains-eva` and `full-domains-eva-no-multidim`; `musl_math` reaches the exact same statement count (`stmt_delta = 0`, `alarm_delta = +2` conservative, `0` non-`#194` reverse flips).

2. **Adapter Bug #2 (`Ival.is_float Ival.zero = true` misclassifying integer `0` as float) — FIXED:**
   - **v4 symptom:** `~0` (`BNot 0`) took the `#38` float fallback and overwrote `{0xFFFFFFFFU}` with `Cvalue.V.top` (`{{ ANYTHING }}`), injecting `+11` spurious alarms on `freertos_kernel` (`event_groups.c:637`) and `+55` spurious `!\is_NaN` alarms on `oscs_papabench`.
   - **v5 + Stage B/C verification (`3239f88e20`):** `freertos_kernel` drops to `0` alarm delta (`0` soundness flips, `0` reverse flips) on both `full-domains-eva` and `full-domains-eva-no-multidim`; `oscs_papabench` drops from `+56` to `+6` alarms (leaving only the `+6` sound conservative `#57` `verified-symbolic-locs` alarms).
