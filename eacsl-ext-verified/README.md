# `EacslExt_core`: Formally Verified Model of the Extended Frama-C E-ACSL Subsystems

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A set of models of runtime-checking subsystems: contract behaviours as records of evaluated booleans with behaviour counting, a table of labelled pre-state values, a trie of memory blocks with address, size, flags and initialisation bits plus a list of safe locations, a temporal state of timestamped blocks, and term types for logic normalisation and an intermediate expression language. Operations are lookups, validity and initialisation queries, and checks over these records.
>
> **Central types:** `bt_state` (record, `2` fields, [`EacslExtBittree.v`](./rocq/EacslExtBittree.v)); `pt_tree` (inductive type, `3` constructors, [`EacslExtBittree.v`](./rocq/EacslExtBittree.v)); `bt_block` (record, `5` fields, [`EacslExtBittree.v`](./rocq/EacslExtBittree.v)); `behavior_eval` (record, `3` fields, [`EacslExtContract.v`](./rocq/EacslExtContract.v)).
>
> **Limits of the model:**
>
> - A contract behaviour is a record of already evaluated booleans for its assumes, requires and ensures clauses, not a predicate syntax tree. (`behavior_eval` in [`EacslExtContract.v`](./rocq/EacslExtContract.v))
> - Logic terms of the normaliser model have constant, numof, sum and call forms only. (`lterm` in [`EacslExtLogic.v`](./rocq/EacslExtLogic.v))
> - The intermediate-language expression type has constant, variable, coercion and conditional forms over four arithmetic types. (`il_exp` in [`EacslExtLogic.v`](./rocq/EacslExtLogic.v))
> - A memory block is an integer address, a size, two flags and a list of initialisation bits; block contents are not stored. (`bt_block` in [`EacslExtBittree.v`](./rocq/EacslExtBittree.v))
>
> **Operations:** `43` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `29` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `2` class B, `41` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `1` of the operations that analyses call received the same arguments in every counted call. Analyses also call `1` function of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-15`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Stage 44 of the verification campaign. `EacslExt_core` formalizes the remaining Frama-C E-ACSL subsystems outside Stage 33 ([`../eacsl-verified/README.md`](../eacsl-verified/README.md), issues `#182`-`#191`) in Rocq 9.2 against upstream CompCert 3.18, extracts the verified core to OCaml 5.5.2, and validates it differentially offline against the live plugin and both its `segment` and `bittree` C runtimes.

Upstream under test: Frama-C `35.0~~dev (Bromine)`, git commit `438c6df4c2`, from local image `framac-dropin-src:local` (see [`../docs/PLAN_EACSL_EXT_VERIFIED.md`](../docs/PLAN_EACSL_EXT_VERIFIED.md)).

Modeled subsystems (upstream paths under `plugins/e-acsl/src/` and `plugins/e-acsl/share/e-acsl/`):

1. **Contracts, `\at` labels, exit points, and injector**: `code_generator/{contract.ml, translate_ats.ml, injector.ml}`, `analyses/{labels.ml, exit_points.ml}`, and `instrumentation_model/e_acsl_contract.c` (behavior `assumes`/`requires`/`ensures`/`complete`/`disjoint`, occurrence-keyed `\old`/`\at`, multi-variable flat-array indexing, GMP `\old` storage, loop vs `switch` `continue` cleanup, post-call initialization placement).
2. **Logic functions, inductive predicates, logic normalizer, arrays, and interlang**: `code_generator/{logic_functions.ml, logic_array.ml}`, `analyses/{inductive.ml, logic_normalizer.ml}`, and `interlang/{interlang.ml, interlang_trans.ml}` (interval-indexed monomorphization, injective mode inversion, pattern-first constructor evaluation, whole-program normalization, array equality typing, and `Coerce`-preserving `interlang` optimization).
3. **Static memory tracking, global observer, RTE analysis, and temporal validity**: `analyses/{memory_tracking.ml, rte_analysis.ml}`, `code_generator/{temporal.ml, memory_observer.ml, global_observer.ml}`, and `instrumentation_model/e_acsl_temporal.c` (relevance dataflow aliasing soundness, recursive fixpoint tracking, `main` contract seeding, `const` global read-only marking, nested RTE retention on array comparisons, origin/referent timestamps, one-past-the-end base extraction, FIFO VLA initialization, and function-pointer referent propagation).
4. **Patricia-trie / bittree memory model and libc runtimes**: `observation_model/{internals/e_acsl_patricia_trie.c, bittree_model/e_acsl_bittree*.c, e_acsl_observation_model.c}`, `code_generator/libc.ml`, and `libc_replacements/e_acsl_{string,stdio}.c` (Patricia-trie `pt_lookup`/`pt_find`, bittree bit-level `\initialized` with bounds checking, safe locations, `\freeable`, `\object_pointer`, `\separated`, `\block_length`, `\offset`, `memcpy` init bit copy, bounded `strncat`, `%0` format-string arg index, and overlapping `memcmp`).

## Verification Summary

| Item | Result |
| --- | --- |
| Rocq gates ([`./rocq/verify.sh`](./rocq/verify.sh)) | 6/6 passed, offline, [`./rocq/rocq_report.json`](./rocq/rocq_report.json) |
| Proved statements | 145 (130 Theorems + 15 Lemmas), 0 `Admitted` |
| Assumption audit (every Theorem) | 123 closed, 5 Stdlib.Reals only, 2 Stdlib.Reals + CompCert `Events` parameters (all 7 in the bridge), 0 unexpected axioms |
| Rocq sources | 8 files, 3,342 lines (largest: [`./rocq/EacslExtBittree.v`](./rocq/EacslExtBittree.v), 547) |
| Extracted OCaml | [`./rocq/extracted/eacsl_ext_core_rocq.ml`](./rocq/extracted/eacsl_ext_core_rocq.ml) (2,187 lines) and `.mli` (642 lines); 72 `api_*` operations (43 verified + 29 `_upstream`) |
| Differential campaign ([`./diff/run_diff.sh`](./diff/run_diff.sh)) | 5/5 parts passed, offline, [`./diff/diff_report.json`](./diff/diff_report.json) |
| Live defects | 28 confirmed, issues `#254` to `#281` |

Differential parts:

- **Part A**: C99 oracle [`./diff/c99_eacsl_ext_oracle.c`](./diff/c99_eacsl_ext_oracle.c), 332 lines (18/18 facts true, 16 contract bitset, 36 `\at` index, 128 arithmetic wrap, 64 bittree, 64 temporal, 6 libc records), byte-identical under `gcc` and `clang` at `-O0` and `-O2`, clean under `gcc` ASan+UBSan.
- **Part B**: 28 live defect reproducers and 28 controls in [`./diff/live/`](./diff/live/), built with `e-acsl-gcc` across `segment`, `bittree`, `--temporal`, `-e-acsl-interlang`, `--libc-replacements`, and `--validate-format-strings`; 28/28 reproducers confirm the defect and 28/28 controls match ACSL ground truth.
- **Part C**: 20 seeded UB-free C99 programs with 20 non-blocking `check` annotations each (193 true, 207 false), executed under **both** `-m segment` (400/400) and `-m bittree` (400/400) for 800/800 live outcomes agreeing with exact Python truth and with extracted `Eacsl_ext_core_rocq` (0 crashes, 0 mismatches).
- **Part D**: Direct OCaml probe [`./diff/diff_probe_upstream.ml`](./diff/diff_probe_upstream.ml) loaded into live Frama-C comparing `Ival.c_rem`/`Ival.div` (500/500 agree) and `Ival.add_int` 32-bit unsigned wrap (500/500 agree) against `Eacsl_ext_core_rocq`, plus 28/28 structural signatures matched in the upstream sources.
- **Part E**: Native harness [`./diff/diff_probe_extracted.ml`](./diff/diff_probe_extracted.ml) executes 2,874 checks exercising 72/72 exported `api_*` operations (100% coverage), all oracle records, bug and control live model agreement for all 28 defects, 400/400 seeded cases, randomized sweeps, and 4/4 intentional mutants caught.

## File Index

| File | Content |
| --- | --- |
| [`./rocq/EacslExtContract.v`](./rocq/EacslExtContract.v) | Contract bitsets, `complete`/`disjoint`, `\at`/`\old` lookup, multi-var indexing, GMP `\old`, `continue`-in-`switch`, post-call init |
| [`./rocq/EacslExtLogic.v`](./rocq/EacslExtLogic.v) | Logic function interval memoization, inductive mode inversion and guard order, normalizer traversal, array comparison typing, `interlang` optimization |
| [`./rocq/EacslExtTracking.v`](./rocq/EacslExtTracking.v) | Relevance dataflow aliasing soundness, recursive fixpoint, `main` contract seeding, `const` global `mark_readonly`, RTE array guards, temporal timestamps |
| [`./rocq/EacslExtBittree.v`](./rocq/EacslExtBittree.v) | Patricia trie (`pt_lookup`, `pt_find`), bittree `\valid`/`\initialized`/`\freeable`/`\separated`/`\block_length`/`\offset`, safe locations, `\object_pointer`, libc/string/stdio runtimes |
| [`./rocq/EacslExtApi.v`](./rocq/EacslExtApi.v) | 72 flat extractable operations (43 verified + 29 `_upstream`) |
| [`./rocq/EacslExtCompCertBridge.v`](./rocq/EacslExtCompCertBridge.v) | Bridges to CompCert 3.18 `Integers`, `Floats`, `Values`, `Memdata`, `Memory`, `Cop`, `Clight`, `ClightBigstep` |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 28 `WITNESS` entries with `refute_buggy_<stem>` / `fixed_<stem>_satisfies_spec` theorem pairs |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for all 130 Theorems, `Zarith_shim` OCaml extraction |
| [`./diff/diff_driver.py`](./diff/diff_driver.py), [`./diff/seeded_snippets.py`](./diff/seeded_snippets.py), [`./diff/diff_probe_upstream.ml`](./diff/diff_probe_upstream.ml) | Differential driver, dual-model Part C generator, Part D live Frama-C probe |
| [`./tests/test_eacsl_ext_verified.py`](./tests/test_eacsl_ext_verified.py) | Host QA suite |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base and modeling caveats |

## Confirmed Live Defects (Frama-C `35.0~~dev`, `438c6df4c2`)

Every defect has a live reproducer and control in [`./diff/live/`](./diff/live/), a structural signature in Part D, bug and control model-agreement checks in Part E, and a `refute_buggy_<stem>` / `fixed_<stem>_satisfies_spec` pair in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v). Labels: `bug`, `upstream-pending`, plus `soundness` where marked.

| Issue | Defect ID | Class | Upstream Location | Live Symptom |
| --- | --- | --- | --- | --- |
| [#254](https://github.com/Harvester57/Frama-C-verification/issues/254) | `bug_contract_partial_count` | Soundness | `e_acsl_contract.c:103-114` | Violated `disjoint behaviors b1, b2, b3` (with `b4`) passes (`i < 2` instead of `result < 2`) |
| [#255](https://github.com/Harvester57/Frama-C-verification/issues/255) | `bug_at_pred_struct_eq` | Soundness | `labels.ml:51,307`, `analyses_datatype.ml:60` | Duplicate `\old(x == 0)` shadows first contract and evaluates in post-state |
| [#256](https://github.com/Harvester57/Frama-C-verification/issues/256) | `bug_at_multivar_transpose` | Soundness | `labels.ml:452`, `quantif.ml:90` | Multi-variable `\at(a[i][j], L)` transposes flat-array strides (`j*M+i` vs `i*N+j`) |
| [#257](https://github.com/Harvester57/Frama-C-verification/issues/257) | `bug_at_gmp_memo_stale` | Soundness | `translate_ats.ml:275`, `env.ml:225,276` | GMP `\old(x + LLONG_MAX)` reused across two statement contracts (stale value) |
| [#258](https://github.com/Harvester57/Frama-C-verification/issues/258) | `bug_continue_switch_leak` | Soundness | `exit_points.ml:138-152` | `continue` inside `switch` inside `while` leaks loop locals; dangling `\valid(p)` passes |
| [#259](https://github.com/Harvester57/Frama-C-verification/issues/259) | `bug_call_full_init_before` | Soundness | `injector.ml:209-216` | `x = foo(&x)` marks `x` initialized before `foo` runs; `requires \initialized(p)` passes |
| [#260](https://github.com/Harvester57/Frama-C-verification/issues/260) | `bug_logic_fn_memo_ival` | Soundness | `logic_functions.ml:306-344` | `Gen_functions.memo` ignores `params_ival`; `p(UINT_MAX)` wraps to `9U < 100U` and passes |
| [#261](https://github.com/Harvester57/Frama-C-verification/issues/261) | `bug_inductive_div_invert` | Soundness | `inductive.ml:278-299` | Unsound division inversion `k / 2 -> n * 2` in `Complete` mode; `!half_odd(1)` passes |
| [#262](https://github.com/Harvester57/Frama-C-verification/issues/262) | `bug_inductive_hyp_order` | Bug (False RTE) | `inductive.ml:508-517` | `flush_conds` evaluates `10 / x == 2` before `tag == 1`, aborting valid `!P(0, 2)` |
| [#263](https://github.com/Harvester57/Frama-C-verification/issues/263) | `bug_logic_norm_skip_fun` | Crash | `logic_normalizer.ml:295`, `translate_terms.ml:815` | `\numof` inside a logic function hits `Assert_failure` because `vannotation` skips bodies |
| [#264](https://github.com/Harvester57/Frama-C-verification/issues/264) | `bug_logic_array_gmp_only` | UB / Crash | `logic_array.ml:178-186`, `typing.ml:54,81` | `a == b` under `-e-acsl-O-gmp-only` passes raw `int`s to `__gmpz_cmp` (`SIGSEGV`) |
| [#265](https://github.com/Harvester57/Frama-C-verification/issues/265) | `bug_interlang_strip_coerce` | Soundness | `interlang.ml:68-71,284-309` | `-e-acsl-interlang` strips `Coerce` in `(1 ? x : 3000000000L) == u`; `-1 == UINT_MAX` passes |
| [#266](https://github.com/Harvester57/Frama-C-verification/issues/266) | `bug_mtracking_rec_memo` | Soundness | `memory_tracking.ml:767-790` | Recursive `Compute.get` memoizes before fixpoint; `rot(2, &x, &y, &z)` fails valid `\valid(p)` |
| [#267](https://github.com/Harvester57/Frama-C-verification/issues/267) | `bug_mtracking_main_contract` | Soundness | `memory_tracking.ml:539`, `prepare_ast.ml:679-691` | `memory_tracking` skips contracts on `main`; valid `ensures \valid(&g)` aborts |
| [#268](https://github.com/Harvester57/Frama-C-verification/issues/268) | `bug_global_const_mark_ro` | Soundness / Crash | `global_observer.ml:121-137` | Emits `mark_readonly((void *)x)` (value instead of `&x`); `const int x = 42` aborts at startup |
| [#269](https://github.com/Harvester57/Frama-C-verification/issues/269) | `bug_rte_array_cmp_skip` | UB | `rte_analysis.ml:545-559,834-839` | `add_array_comparison` skips children; `a[1 / d] == b` with `d = 0` hits `SIGILL` instead of RTE |
| [#270](https://github.com/Harvester57/Frama-C-verification/issues/270) | `bug_temporal_one_past_end` | Soundness | `temporal.ml:135-139` | Passes `rhs` instead of `base`; `end = a + 4; last = end - 1` fails valid `\valid(last)` |
| [#271](https://github.com/Harvester57/Frama-C-verification/issues/271) | `bug_temporal_lifo_vla` | Soundness | `env.ml:397,515`, `injector.ml:135` | LIFO `post_stmts` runs `temporal_store_nblock` before `store_block`; VLA fails `\valid(&a[0])` |
| [#272](https://github.com/Harvester57/Frama-C-verification/issues/272) | `bug_temporal_fp_launder` | Soundness | `temporal.ml:325,336`, `functions.ml:16-23` | Function-pointer call treated as `alloc = true`, laundering dangling pointer into `\valid` |
| [#273](https://github.com/Harvester57/Frama-C-verification/issues/273) | `bug_freeable_safeloc` | Soundness | `e_acsl_segment_observation_model.c:128-136` | Segment `eacsl_freeable` returns `1` on safe locations; valid `!\freeable(f)` for `stdout` aborts |
| [#274](https://github.com/Harvester57/Frama-C-verification/issues/274) | `bug_patricia_lookup_uninit` | Soundness / UB | `e_acsl_patricia_trie.c:423-464` | `pt_lookup` never assigns `res = tmp->leaf` on hit; `\freeable(p)` fails under `-m bittree -O2` |
| [#275](https://github.com/Harvester57/Frama-C-verification/issues/275) | `bug_bittree_init_no_bounds` | Soundness | `e_acsl_bittree_observation_model.c:176-202` | Bittree `eacsl_initialized` omits bounds check; `\initialized(p + (0..255))` on 4B `calloc` passes |
| [#276](https://github.com/Harvester57/Frama-C-verification/issues/276) | `bug_bittree_safeloc_missing` | Soundness | `e_acsl_bittree_observation_model.c:581-593` | Bittree `eacsl_memory_init` never calls `collect_safe_locations()`; `\valid(stdout)` fails |
| [#277](https://github.com/Harvester57/Frama-C-verification/issues/277) | `bug_object_pointer_spec` | Soundness | `e_acsl_observation_model.c:103-107` | `eacsl_object_pointer` omits `NULL` check and rejects read-only string literals |
| [#278](https://github.com/Harvester57/Frama-C-verification/issues/278) | `bug_libc_memcpy_init` | Soundness | `libc.ml:343-347`, `e_acsl_string.c:226,248` | `memcpy` unconditionally marks destination initialized; uninitialized `\initialized(&s2.b)` passes |
| [#279](https://github.com/Harvester57/Frama-C-verification/issues/279) | `bug_libc_strncat_non_nul` | Bug (False Abort) | `libc.ml:283-301` | Calls `strlen(src)` before `strncat(dest, src, 3)`, aborting valid non-NUL-terminated `src` |
| [#280](https://github.com/Harvester57/Frama-C-verification/issues/280) | `bug_stdio_zero_flag_argno` | Soundness | `e_acsl_stdio.c:283-304` | Early return on `'0'` flag leaves `arg.index == 0`; `snprintf("%d %04d", 1, (void *)0)` passes |
| [#281](https://github.com/Harvester57/Frama-C-verification/issues/281) | `bug_string_memcmp_overlap` | Bug (False Abort) | `e_acsl_string.c:237-242` | `eacsl_builtin_memcmp` rejects identical/overlapping `memcmp(a, a, 4)` under `--libc-replacements` |

## Reproducing Offline

```powershell
.\tools\rocq_dev.ps1 init eacsl-ext -Image eacsl-ext-rocq:local
```

The 6-gate Rocq verification runs `cd eacsl-ext-verified/rocq && bash ./verify.sh` inside `eacsl-ext-rocq:local` (built from [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)); the 5-part differential suite runs `cd eacsl-ext-verified/diff && bash ./run_diff.sh` inside `framac-dropin-src:local`. Both use offline `--network=none` ephemeral containers (`docker create` + `docker cp` + `docker start -a` + `docker rm -f`) with zero bind mounts, as automated by the Docker-gated pytest integration test:

```powershell
$env:FRAMAC_DOCKER_TESTS = "1"; pytest eacsl-ext-verified/tests -n 0
```
