# Stage 44 Plan: `EacslExt_core` (Extended Frama-C E-ACSL Subsystems)

## 1. Scope and Upstream Target

Stage 44 (`EacslExt_core`) formally verifies the remaining Frama-C E-ACSL subsystems outside Stage 33 (`Eacsl_core`, issues `#182`-`#191`, see [`../eacsl-verified/README.md`](../eacsl-verified/README.md)) in Rocq 9.2 against upstream CompCert 3.18, extracts the verified core to OCaml 5.5.2, and validates it offline with a 5-part differential campaign against live Frama-C.

- **Upstream under test**: Frama-C `35.0~~dev (Bromine)`, git commit `438c6df4c2`, from local image `framac-dropin-src:local` (`e-acsl-gcc`, `gcc`, `clang`, ASan/UBSan).
- **Verification image**: `eacsl-ext-rocq:local` built from [`../eacsl-ext-verified/docker/Dockerfile.rocq`](../eacsl-ext-verified/docker/Dockerfile.rocq) (Track B: `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`), byte-identical to `rte-verified/docker/Dockerfile.rocq` before `LABEL`.
- **Non-duplication**: Excludes Stage 33 (`#182`-`#191`: core `interval`/`typing`, basic `translate_terms`/`predicates`/`loops`/`quantif`, segment model core, `%.12g` float literals).

### Audited Upstream Subsystems (~12.3k LoC outside Stage 33)

1. **Contracts, `\at` Labels, Injector & Exit Points**:
   - `plugins/e-acsl/src/code_generator/{contract.ml, contract_types.ml, translate_ats.ml, injector.ml}`
   - `plugins/e-acsl/src/analyses/{labels.ml, exit_points.ml}`
   - `plugins/e-acsl/share/e-acsl/instrumentation_model/e_acsl_contract.{h,c}`
2. **Logic Functions, Inductive Predicates, Logic Normalizer, Logic Arrays & Interlang**:
   - `plugins/e-acsl/src/code_generator/{logic_functions.ml, logic_array.ml}`
   - `plugins/e-acsl/src/analyses/{inductive.ml, logic_normalizer.ml}`
   - `plugins/e-acsl/src/interlang/{interlang.ml, interlang_gen.ml, interlang_trans.ml, monad_rws.ml}`
3. **Static Memory Tracking, Global Observer, RTE Analysis & Temporal Validity**:
   - `plugins/e-acsl/src/analyses/{memory_tracking.ml, rte_analysis.ml}`
   - `plugins/e-acsl/src/code_generator/{temporal.ml, memory_observer.ml, global_observer.ml}`
   - `plugins/e-acsl/share/e-acsl/instrumentation_model/e_acsl_temporal*.{h,c}`
4. **Bittree/Patricia-Trie Observation Model & Libc Runtimes**:
   - `plugins/e-acsl/share/e-acsl/observation_model/internals/e_acsl_patricia_trie.{h,c}`
   - `plugins/e-acsl/share/e-acsl/observation_model/bittree_model/e_acsl_bittree*.{h,c}`
   - `plugins/e-acsl/share/e-acsl/observation_model/e_acsl_observation_model.c`
   - `plugins/e-acsl/src/code_generator/libc.ml`
   - `plugins/e-acsl/share/e-acsl/libc_replacements/e_acsl_{string,stdio}.{h,c}`

## 2. Modular Rocq 9.2 Formalization (`EacslExtVerified`)

All Rocq modules reside in `eacsl-ext-verified/rocq/`, stay well below 1,500 lines each, use ASCII LF formatting, contain zero `Admitted` and zero custom axioms, and link directly to upstream `coq-compcert.3.18` with byte-identical shims from `fval-verified/rocq/`:

1. `EacslExtContract.v`: Contract behavior bitset (`assumes`/`requires`/`ensures`/`complete`/`disjoint`), `\at`/`\old` occurrence-keyed lookup, multi-variable `\at` flat-array indexing, GMP `\old` freshness, `Exit_points` loop vs `switch` target resolution, and `Injector` post-call initialization order.
2. `EacslExtLogic.v`: Interval-indexed logic function monomorphization, injective inductive predicate mode inversion, pattern-first constructor evaluation order, full-program `Logic_normalizer` traversal, `Logic_array` element comparison typing, and `Interlang` optimization preserving `Coerce` casts.
3. `EacslExtTracking.v`: Static relevance dataflow (`memory_tracking.ml`) aliasing soundness and recursive fixpoint convergence, `main` contract seeding, `Global_observer` address-of `const` read-only marking, `Rte_analysis` nested guard retention on array comparisons, and temporal validity (`origin`/`referent` timestamps, one-past-the-end base extraction, FIFO VLA initialization order, function-pointer return referent propagation).
4. `EacslExtBittree.v`: Patricia-trie exact lookup and interval lookup (`pt_lookup`, `pt_find`), bittree block representation, bit-level initialization with bounds checking, safe-location registration, segment `\freeable` on safe locations, `\object_pointer` semantics, and `libc`/`e_acsl_string`/`e_acsl_stdio` runtime invariants (`memcpy` init bit copy, bounded `strncat`, `%0` format arg index, overlapping `memcmp`).
5. `EacslExtApi.v`: Flat extractable API (`api_*` verified + `_upstream` models).
6. `EacslExtCompCertBridge.v`: Direct bridges to upstream CompCert 3.18 (`Integers`, `Floats`, `Values`, `Memdata`, `Memory`, `Cop`, `Clight`, `ClightBigstep`).
7. `NegativeWitnesses.v`: `WITNESS` catalogue and `refute_buggy_<stem>` / `fixed_<stem>_satisfies_spec` theorem pairs for all 28 confirmed live defects.
8. `Extract.v`: `Print Assumptions` for every `Theorem` across all modules and OCaml + `Zarith_shim` extraction to `extracted/eacsl_ext_core_rocq.{ml,mli}`.

## 3. Confirmed Live Defects (Frama-C `35.0~~dev`, `438c6df4c2`)

Every defect below was reproduced live on `framac-dropin-src:local` with a minimal reproducer and control, tracked as an `upstream-pending` GitHub issue on `Harvester57/Frama-C-verification`, and paired with a `refute_buggy_*` / `fixed_*_satisfies_spec` proof in `NegativeWitnesses.v`:

| Issue | Defect ID | Class | Upstream Location |
| --- | --- | --- | --- |
| [#254](https://github.com/Harvester57/Frama-C-verification/issues/254) | `bug_contract_partial_count` | Soundness | `e_acsl_contract.c:103-114` |
| [#255](https://github.com/Harvester57/Frama-C-verification/issues/255) | `bug_at_pred_struct_eq` | Soundness | `labels.ml:51,307`, `analyses_datatype.ml:60` |
| [#256](https://github.com/Harvester57/Frama-C-verification/issues/256) | `bug_at_multivar_transpose` | Soundness | `labels.ml:452`, `quantif.ml:90` |
| [#257](https://github.com/Harvester57/Frama-C-verification/issues/257) | `bug_at_gmp_memo_stale` | Soundness | `translate_ats.ml:275`, `env.ml:225,276` |
| [#258](https://github.com/Harvester57/Frama-C-verification/issues/258) | `bug_continue_switch_leak` | Soundness | `exit_points.ml:138-152` |
| [#259](https://github.com/Harvester57/Frama-C-verification/issues/259) | `bug_call_full_init_before` | Soundness | `injector.ml:209-216` |
| [#260](https://github.com/Harvester57/Frama-C-verification/issues/260) | `bug_logic_fn_memo_ival` | Soundness | `logic_functions.ml:306-344` |
| [#261](https://github.com/Harvester57/Frama-C-verification/issues/261) | `bug_inductive_div_invert` | Soundness | `inductive.ml:278-299` |
| [#262](https://github.com/Harvester57/Frama-C-verification/issues/262) | `bug_inductive_hyp_order` | Bug (False RTE) | `inductive.ml:508-517` |
| [#263](https://github.com/Harvester57/Frama-C-verification/issues/263) | `bug_logic_norm_skip_fun` | Crash | `logic_normalizer.ml:295`, `translate_terms.ml:815` |
| [#264](https://github.com/Harvester57/Frama-C-verification/issues/264) | `bug_logic_array_gmp_only` | UB / Crash | `logic_array.ml:178-186`, `typing.ml:54,81` |
| [#265](https://github.com/Harvester57/Frama-C-verification/issues/265) | `bug_interlang_strip_coerce` | Soundness | `interlang.ml:68-71,284-309` |
| [#266](https://github.com/Harvester57/Frama-C-verification/issues/266) | `bug_mtracking_rec_memo` | Soundness | `memory_tracking.ml:767-790` |
| [#267](https://github.com/Harvester57/Frama-C-verification/issues/267) | `bug_mtracking_main_contract` | Soundness | `memory_tracking.ml:539`, `prepare_ast.ml:679-691` |
| [#268](https://github.com/Harvester57/Frama-C-verification/issues/268) | `bug_global_const_mark_ro` | Soundness / Crash | `global_observer.ml:121-137` |
| [#269](https://github.com/Harvester57/Frama-C-verification/issues/269) | `bug_rte_array_cmp_skip` | UB | `rte_analysis.ml:545-559,834-839` |
| [#270](https://github.com/Harvester57/Frama-C-verification/issues/270) | `bug_temporal_one_past_end` | Soundness | `temporal.ml:135-139` |
| [#271](https://github.com/Harvester57/Frama-C-verification/issues/271) | `bug_temporal_lifo_vla` | Soundness | `env.ml:397,515`, `injector.ml:135`, `temporal.ml:356-378` |
| [#272](https://github.com/Harvester57/Frama-C-verification/issues/272) | `bug_temporal_fp_launder` | Soundness | `temporal.ml:325,336`, `functions.ml:16-23` |
| [#273](https://github.com/Harvester57/Frama-C-verification/issues/273) | `bug_freeable_safeloc` | Soundness | `e_acsl_segment_observation_model.c:128-136` |
| [#274](https://github.com/Harvester57/Frama-C-verification/issues/274) | `bug_patricia_lookup_uninit` | Soundness / UB | `e_acsl_patricia_trie.c:423-464` |
| [#275](https://github.com/Harvester57/Frama-C-verification/issues/275) | `bug_bittree_init_no_bounds` | Soundness | `e_acsl_bittree_observation_model.c:176-202` |
| [#276](https://github.com/Harvester57/Frama-C-verification/issues/276) | `bug_bittree_safeloc_missing` | Soundness | `e_acsl_bittree_observation_model.c:581-593` |
| [#277](https://github.com/Harvester57/Frama-C-verification/issues/277) | `bug_object_pointer_spec` | Soundness | `e_acsl_observation_model.c:103-107` |
| [#278](https://github.com/Harvester57/Frama-C-verification/issues/278) | `bug_libc_memcpy_init` | Soundness | `libc.ml:343-347`, `e_acsl_string.c:226,248` |
| [#279](https://github.com/Harvester57/Frama-C-verification/issues/279) | `bug_libc_strncat_non_nul` | Bug (False Abort) | `libc.ml:283-301` |
| [#280](https://github.com/Harvester57/Frama-C-verification/issues/280) | `bug_stdio_zero_flag_argno` | Soundness | `e_acsl_stdio.c:283-304` |
| [#281](https://github.com/Harvester57/Frama-C-verification/issues/281) | `bug_string_memcmp_overlap` | Bug (False Abort) | `e_acsl_string.c:237-242` |

## 4. Verification and Differential Gates

1. **6-gate offline Rocq verification** (`eacsl-ext-verified/rocq/verify.sh` -> `rocq_report.json`):
   - Gate 1: Source hygiene (0 forbidden holes, ASCII, LF, <= 1,500 LoC/file, 0 solver caches, byte-identical shims from `fval-verified/rocq/`).
   - Gate 2: Clean offline `dune build -j 4` in `eacsl-ext-rocq:local`.
   - Gate 3: Strict `Print Assumptions` audit against every `Theorem` (0 unexpected axioms; core and negative witnesses closed under the global context; CompCert parameters confined to `EacslExtCompCertBridge.v`).
   - Gate 4: Extraction hygiene (0 `Obj.magic`, 0 `assert false`, 0 `==`, 0 mutable refs, 0 `Rdefinitions`/`Classical`, byte-identical to committed `extracted/eacsl_ext_core_rocq.{ml,mli}`).
   - Gate 5: Native OCaml compilation + full `EACSL_EXT_CORE` interface check and smoke suite.
   - Gate 6: Negative-witness catalogue audit cross-checked against `diff_report.json`.
2. **5-part offline differential campaign** (`eacsl-ext-verified/diff/run_diff.sh` -> `diff_report.json`):
   - Part A: UB-free C99 ground-truth oracle (`c99_eacsl_ext_oracle.c`) covering contracts, bitsets, Patricia trie, bittree init bitmaps, temporal timestamps, and libc/stdio/string semantics, byte-identical across 4 builds (`gcc`/`clang` x `-O0`/`-O2`) and clean under `gcc` ASan+UBSan.
   - Part B: 28 live defect reproducers + 28 controls (`diff/live/`), built and executed with `e-acsl-gcc` across both `segment` and `bittree` models, `--temporal`, `-e-acsl-interlang`, `--libc-replacements`, and `--validate-format-strings`.
   - Part C: Seeded UB-free C99 programs testing contracts, `\at`/`\old`, logic functions, arrays, and memory predicates across BOTH `-m segment` and `-m bittree` models (three-way agreement between live `segment`, live `bittree`, exact Python truth, and extracted OCaml).
   - Part D: Direct Frama-C kernel/plugin OCaml probe + structural signatures of all 28 confirmed defects in the upstream OCaml/C runtime sources.
   - Part E: Native OCaml harness (`diff_probe_extracted.ml`) exercising 100% of exported `api_*` operations (oracle records, live defect/control model agreement for all 28 defects, randomized sweeps, Part C cross-check, and 4 intentional mutants caught).
3. **Host QA suite**: `pytest eacsl-ext-verified/tests -n 0`, `ruff check`, `ruff format --check`, and `mypy`.
