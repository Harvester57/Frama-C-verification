# Axis 1 Soundness & Reverse-Delta Triage

Back to [`./README.md`](./README.md). Complete machine-readable dataset: [`./reports/realworld_bench_report.json`](./reports/realworld_bench_report.json). Upstream defect index: [`../docs/DEFECT_CATALOG.md`](../docs/DEFECT_CATALOG.md).

Across **68 paired `(target, profile)` runs** (`54` completing cleanly on both binaries), the comparator identified **32 soundness-direction pairs** (`699` raw property-key differences before `tmp_N` normalization) and **19 reverse-direction pairs** (`531` raw property-key differences before `tmp_N` normalization). Every single delta has been audited and classified below into:

- **Category A (Verified Soundness Fixes — 0 regressions):** Live real-world firings of catalogued Unified Drop-in v4 defects (`#59`, `#192`, `#194`, `#198`, `#212`/`#214`, `#243`) plus documented conservative precision boundaries (`#57` `verified-symbolic-locs` reuse, `verified-octagon` relation retention).
- **Category B (Justified Precision / Normalization Deltas — 0 regressions):** `#243` `cabs2cil` temporary variable renumbering (`tmp_k` -> `tmp_{k+2}`), `#194` IEEE-754 predicate syntax replacement (`a * b` -> `\mul_double(a, b)`), and `verified-multidim` proving 2 genuinely initialized `tweetnacl` Poly1305 array accesses (`tweetnacl.c:207`).
- **Category C (Unverified Adapter Regressions in `verified_bitwise.ml` — 2 distinct glue bugs, 0 bugs in Rocq-verified `BitwiseOffsm_core`):** Discovered live by this campaign on `mbedtls_core`, `musl_math`, `freertos_kernel`, and `oscs_papabench`. Both bugs live strictly in [`../dropin-integration/eva_plugins/verified_bitwise/verified_bitwise.ml`](../dropin-integration/eva_plugins/verified_bitwise/verified_bitwise.ml) and are documented with minimal standalone C reproducers and exact fixes below.

No brand-new uncatalogued upstream Frama-C soundness bugs were triggered outside the already-catalogued `#57`/`#59`/`#192`/`#194`/`#198`/`#212`/`#214`/`#243` defects; every newly observed real-world divergence traced either to those catalogued upstream defects or to the two `verified_bitwise.ml` adapter bugs.

## 1. Live Real-World Firings of Catalogued Unified v4 Soundness Fixes

| Catalog Issue | Verified Core | Real-World Targets Affected | Quantitative Impact | Mechanism |
| :--- | :--- | :--- | :--- | :--- |
| **`#192`** | `Rte_core` | `oscs_microstrain` (+154), `oscs_papabench` (+21), `oscs_libspng` (+20), `oscs_chrony` (+14), `musl_math` (+6), `oscs_mini_gmp` (+6), `oscs_khash` (+4), `oscs_genann` (+2), `sqlite_core_50k` (+2) | **229 restored `float_to_int` checks across 9 codebases** | Vanilla RTE drops `float_to_int` guards whenever the cast target is a `typedef` (`int32_t`, `uint32_t`, `uint16_t`, `size_t`, `khint_t`, `mp_limb_t`, `sqlite3_int64`); `Rte_core` unrolls typedefs before checking `TInt`. |
| **`#194`** | `Rte_core` | `oscs_microstrain` (144), `oscs_papabench` (19), `oscs_chrony` (10), `musl_math` (7), `sqlite_core_50k` (1) | **181 upgraded `float_to_int` predicates across 5 codebases** | Vanilla `Alarms.create_predicate` emits real-arithmetic `*`/`+`/`-` in `float_to_int` bounds; `Rte_core` emits rounded IEEE-754 `\mul_double`/`\add_double`/`\sub_float`/`\neg_double`. |
| **`#214`** | `KernelSpec_core` | `mbedtls_core` (`core-eva-rte`, `wp-and-slicing`) | **`1` live `Valid -> Unknown` soundness fix on `stdlib.h:627:free`** | Mbed TLS `platform.c` stores `&free` into function pointer `mbedtls_free_func`; vanilla `Statuses_by_call` ignores indirect calls and consolidates `free`'s `freeable` precondition as `Valid`, while `KernelSpec_core` soundly reports `Unknown`. |
| **`#212` / `#214`** | `KernelSpec_core` | `musl_string` (`wp-and-slicing`) | **`6` live `Valid -> Partially proven` consolidations** | `verified_copy_bytes` postcondition, assigns, termination, and loop invariants depend on callsite hypotheses; `KernelSpec_core` prevents premature consolidation to unconditional `Valid`. |
| **`#59`** | `SymbolicLocs_core` | `oscs_libspng` (`full-domains-eva-no-multidim`, `ablation-symbolic-locs`) | **`2` restored `!\dangling` / `\initialized` alarms (`spng.c:2304`)** | Inside `spng_ctx_free`'s `for` loop calling `spng__free(ctx, ctx->splt_list[i].entries)`, native `symbolic-locations` failed to invalidate the symbolic key on `free()`, erasing both alarms; `verified-symbolic-locs` restored both. |
| **`#198`** | `EvaGlue_core` / `Equality_core` | `oscs_libyaml` (`full-domains-eva-no-multidim`), `sqlite_core_50k` (`ablation-equality`) | **`+9` alarms restored in `libyaml` (`api.c:261`, `reader.c:70`), `+3` in `sqlite_core_50k`** | Native `Equality_domain.coop_eval` returns `Alarmset.none`, suppressing `differing_blocks` and `signed_overflow` alarms on repeated pointer-subtraction expressions; `verified-equality` returns `Alarmset.all`. |
| **`#243`** | `CilTransform_core` | `oscs_papabench` (+33 stmts), `oscs_mini_gmp` (+12), `sqlite_core_50k` (+10), `oscs_libyaml` (+6), `freertos_kernel` (+3) | **5 codebases, `+64` materialized conditional statements** | `cabs2cil` preserves full `tresult` conversion chains on `x = c ? e2 : e3` via a materialized `tmp` variable. Renumbers subsequent `tmp_k` names in CSV keys and merges duplicated per-branch checks (`freertos_kernel` 4 dead `\aligned(pxCurrentTCB)` checks, `sqlite_core_50k` `-2` merged branch alarms, `oscs_mini_gmp` `-2` merged branch alarms). |
| **`#57` / Conservative Boundaries** | `SymbolicLocs_core`, `Octagons_core`, `Multidim_core` | `oscs_jsmn` (+1), `oscs_papabench` (+6 via `symbolic-locs`), `oscs_chrony` (+2), `sqlite_core_50k` (+1 via `symbolic-locs`), `tweetnacl_crypto` (+1 via `multidim`) | **11 conservative alarms (strictly sounder)** | `verified-symbolic-locs` conservative `sl_reuse` across calls (`jsmn/testutil.h:52`, `papabench`), `verified-octagon` conservative `index_bound` (`chrony/regress.c:283`), and `verified-multidim` conservative `\initialized(in + i)` (`tweetnacl_driver.c:55`). |

## 2. Complete Per-Pair Classification Table (All 32 Soundness Pairs & 19 Reverse Pairs)

| Target | Profile | Soundness Flips | Reverse Flips | Alarm Delta | Stmt Delta | Classification |
| :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| `freertos_kernel` | `core-eva-rte` | 0 | 4 | 0 | +3 | `#243` conditional materialization (`tasks.c:2628` `prvGetTCBFromHandle`; 4 dead `\aligned` checks merged onto `tmp`) |
| `freertos_kernel` | `full-domains-eva` | 11 | 0 | +11 | +3 | **Adapter Bug #2 (`verified_bitwise.ml:170,622`)**: `~0` treated as float `#38` -> `{{ ANYTHING }}` (`event_groups.c:637`), plus `#243` (+3 stmts) |
| `freertos_kernel` | `full-domains-eva-no-multidim` | 11 | 0 | +11 | +3 | Same as above (**Adapter Bug #2** + `#243`) |
| `freertos_kernel` | `wp-and-slicing` | 0 | 0 | 0 | +3 | `#243` (+3 stmts); WP `4/4` identical |
| `mbedtls_core` | `core-eva-rte` | 1 | 0 | 0 | 0 | **`#214`** live fix: `stdlib.h:627:free:precondition:freeable` `Valid -> Unknown` |
| `mbedtls_core` | `wp-and-slicing` | 1 | 0 | 0 | 0 | **`#214`** live fix: `stdlib.h:627:free:precondition:freeable` `Valid -> Unknown`; WP `9/9` identical |
| `mbedtls_core` | `full-domains-eva` | 1 | 76 | -69 | -1,746 | **Adapter Bug #1 (`verified_bitwise.ml:659-660`)**: false `Bottom` on `FT0[i] << 8` (`aes.c:436`) -> `NON TERMINATING FUNCTION` |
| `mbedtls_core` | `full-domains-eva-no-multidim` | 1 | 121 | -114 | -1,746 | Same as above (**Adapter Bug #1**) |
| `musl_math` | `core-eva-rte` | 13 | 7 | +6 | 0 | **`#192`** (+6 restored `float_to_int` checks on `int32_t`) + **`#194`** (7 IEEE-754 predicate upgrades) |
| `musl_math` | `full-domains-eva` | 8 | 19 | -10 | -488 | **`#194`** (7 predicate upgrades) + **Adapter Bug #1 (`verified_bitwise.ml:659-660`)** false `Bottom` on `ki << 45` (`exp.c:118`), `-1ULL << 32` (`pow.c:64`), `ix << 11` (`sqrt.c:50`) |
| `musl_math` | `full-domains-eva-no-multidim` | 9 | 19 | -9 | -488 | Same as above (**`#194`** + **Adapter Bug #1**) |
| `musl_string` | `wp-and-slicing` | 0 | 0 | 0 | 0 | **`#212`/`#214`** (`6` `Valid -> Partially proven` on `verified_copy_bytes`, counted in `other` status category); WP `14/14` identical |
| `oscs_chrony` | `core-eva-rte` | 24 | 10 | 0 | 0 | **`#192`** (+14 dead-code `float_to_int` checks on typedefs) + **`#194`** (10 IEEE-754 predicate upgrades) |
| `oscs_chrony` | `full-domains-eva-no-multidim` | 2 | 0 | +2 | 0 | Conservative `verified-octagon` (`regress.c:283` `index_bound`) + `verified-equality` `#198` (`test/unit/regress.c:47` `\initialized(&y[j])`) |
| `oscs_genann` | `core-eva-rte` | 2 | 0 | +2 | 0 | **`#192`** (+2 `float_to_int` checks on `size_t` cast at `genann.c:92`) |
| `oscs_jsmn` | `full-domains-eva-no-multidim` | 1 | 0 | +1 | 0 | **`#57`** conservative `verified-symbolic-locs` reuse (`testutil.h:52` `\initialized(&(t + i)->start)`) |
| `oscs_khash` | `core-eva-rte` | 4 | 0 | +4 | 0 | **`#192`** (+4 `float_to_int` checks on `khint_t` cast at `khash.c:3`) |
| `oscs_libspng` | `core-eva-rte` | 20 | 0 | 0 | 0 | **`#192`** (+20 dead-code `float_to_int` checks on `uint16_t`/`uint32_t` casts in `spng.c`) |
| `oscs_libspng` | `full-domains-eva-no-multidim` | 2 | 0 | +2 | 0 | **`#59`** live fix in `verified-symbolic-locs` (`spng.c:2304` `spng_ctx_free` `!\dangling` + `\initialized` restored after `free()`) |
| `oscs_libyaml` | `core-eva-rte` | 47 | 47 | 0 | +6 | **`#243`** `tmp_k` renumbering in `emitter.c` (`0` real property changes after `tmp_N` normalization) |
| `oscs_libyaml` | `full-domains-eva-no-multidim` | 20 | 11 | +9 | +6 | **`#198`** (+9 alarms restored at `api.c:261`, `reader.c:70`) + **`#243`** (11 `tmp_k` renumberings in `reader.c`) |
| `oscs_microstrain` | `core-eva-rte` | 298 | 144 | +154 | 0 | **`#192`** (+154 `float_to_int` checks on `u32`/`s32` typedefs) + **`#194`** (144 IEEE-754 predicate upgrades) |
| `oscs_mini_gmp` | `core-eva-rte` | 23 | 17 | -2 | +12 | **`#192`** (+6 `float_to_int` checks on `mp_limb_t`) + **`#243`** (17 `tmp_k` renumberings, 2 merged branch alarms; 0 lost checks after `tmp_N` norm) |
| `oscs_mini_gmp` | `full-domains-eva` / `-no-multidim` | 0 | 0 | 0 | +12 | **`#243`** (+12 stmts, 0 alarm delta) |
| `oscs_papabench` | `core-eva-rte` | 88 | 67 | +21 | +33 | **`#192`** (+21 `float_to_int` checks) + **`#194`** (19 predicate upgrades) + **`#243`** (48 `tmp_k` renumberings) |
| `oscs_papabench` | `full-domains-eva` / `-no-multidim` | 69 | 13 | +56 | +33 | **Adapter Bug #2 (`verified_bitwise.ml:170,622`)** (`+55` `!\is_NaN` alarms) + **`#57`** `verified-symbolic-locs` (+6) + **`#194`/`#243`** (13 predicate/`tmp_k` renames) |
| `oscs_papabench` | `wp-and-slicing` | 14 | 14 | 0 | +33 | **`#194`/`#243`** (14 predicate/`tmp_k` renames, 0 alarm delta); WP `2/9` identical |
| `sqlite_core_50k` | `core-eva-rte` | 54 | 50 | -1 | +10 | **`#192`** (+2 `float_to_int` on `sqlite3_int64`) + **`#194`** (`sqlite3FpDecode` `\neg_double`) + **`#243`** (50 `tmp_k` renumberings, 2 merged branch alarms) |
| `sqlite_core_50k` | `full-domains-eva` / `-no-multidim` | 40 | 32 | +6 | +10 | **`#198`** `verified-equality` (+3) + `verified-symbolic-locs` (+1) + **`#243`** (32 `tmp_k` renumberings, +10 stmts) |
| `tweetnacl_crypto` | `full-domains-eva` | 1 | 2 | -1 | 0 | Justified `verified-multidim` precision fix (`-2` initialized Poly1305 `r[...]` checks at `tweetnacl.c:207`) + 1 conservative `\initialized(in + i)` alarm (`tweetnacl_driver.c:55`) |

## 3. Root-Cause Report: Two Unverified Glue Bugs in `verified_bitwise.ml`

Direct OCaml unit probes against extracted `Bitwise_offsm_rocq` confirmed **0 defects in the Rocq-verified `BitwiseOffsm_core`** (`api_ov_reduced_binop` returned the exact sound interval `[0..18446744073709549568],0%2048` on all four inputs). Both issues are strictly in the unverified OCaml adapter [`../dropin-integration/eva_plugins/verified_bitwise/verified_bitwise.ml`](../dropin-integration/eva_plugins/verified_bitwise/verified_bitwise.ml):

### Adapter Bug #1: Unwrapped vs. Wrapped Narrowing in `forward_binop` (`Shiftlt`)

- **Location:** [`../dropin-integration/eva_plugins/verified_bitwise/verified_bitwise.ml`](../dropin-integration/eva_plugins/verified_bitwise/verified_bitwise.ml) lines 654-661.
- **Root Cause:** In Frama-C Eva's `Abstract_value.S` protocol, `CVal.forward_binop` returns the **mathematical (unwrapped)** left-shift result `x * 2^s` (which exceeds `2^w - 1`); modular wrapping occurs later in Eva's separate `rewrap_integer` callback. `verified_bitwise.ml:659-660` calls `C.api_ov_reduced_binop` (whose bit-vector result is already wrapped modulo `2^w`) and immediately calls `Cvalue.V.narrow` against the unwrapped `get_cvalue res`. Whenever `min(x) * 2^s >= 2^w`, the intersection is empty (`Bottom`), silently killing all subsequent reachable code (`NON TERMINATING FUNCTION`).
- **Minimal 8-line standalone C reproducer (extracted from `musl/src/math/sqrt.c:50`):**
  ```c
  #include <stdint.h>
  #include "__fc_builtin.h"
  int main(void) {
    union { double f; uint64_t i; } u;
    u.f = Frama_C_double_interval(0.25, 4.0);
    uint64_t ix = u.i;
    uint64_t m = (ix << 11) | 0x8000000000000000ULL;
    return (int)(m >> 60);
  }
  ```
- **Observed trace:** `orig = [9417062849628726099968..9453956337776145203200],0%2048` (unwrapped `ix * 2^11`), `core = [0..18446744073709549568],0%2048` (wrapped mod `2^64`), `Cvalue.V.narrow orig core = Bottom`.
- **Required fix (for follow-up `dropin-integration/` patch):** For `Shiftlt`, defer `narrow_cval_from_core` from `forward_binop` to `rewrap_integer` (or wrap `orig` modulo `2^w` before narrowing only when `rewrap_integer` is invoked).

### Adapter Bug #2: `Ival.is_float Ival.zero = true` Misclassifies Integer `0` as Float

- **Location:** [`../dropin-integration/eva_plugins/verified_bitwise/verified_bitwise.ml`](../dropin-integration/eva_plugins/verified_bitwise/verified_bitwise.ml) lines 170, 575, and 622.
- **Root Cause:** In Frama-C's `Ival` representation, `Ival.is_float Ival.zero` returns `true` (integer `0` and IEEE-754 `+0.0` share the zero representation). `ival_to_core` therefore encodes integer `0` as `C.IFloat64 [0.0 .. 0.0]`, and `forward_unop BNot` takes the `#38` float-guard branch (`if is_float_val`), bypassing `Cvalue.V.narrow` and overwriting `~0` (`0xFFFFFFFFU`) with `Cvalue.V.top` (`{{ ANYTHING }}`). In FreeRTOS (`event_groups.c:637`: `pxEventBits->uxEventBits &= ~uxBitsToClear;` with `uxBitsToClear == 0`), this injects `{{ ANYTHING }}` into `g_event_group_buf.uxEventBits`, causing spurious escaping-local and overflow alarms (`+11` alarms); in `oscs_papabench`, it widens float/integer state to `[--..--]`, causing `+55` spurious `!\is_NaN` alarms.
- **Required fix (for follow-up `dropin-integration/` patch):** Replace `Ival.is_float iv` with `Ival.is_float iv && not (Ival.is_int iv)` (or `not (Ival.is_zero iv)`), and never bypass `Cvalue.V.narrow` when `typ` is an integer type.
