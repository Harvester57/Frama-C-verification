# `EvaGap_core`: Verified Closure of Remaining Frama-C Eva Regions and Residual TCB Gaps (Stage 50)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A bundle of per-area models built on abstract values imported from another stage: memory cells holding an abstract value with initialisation and escaping flags, a memory state mapping a base identifier to offset intervals bound to cells, a bit-level value given as a width and a list of three-valued bits, and an input-output state of integer sets. Further models cover message queues and thread tables, partition and unrolling buckets over integers, an ordering tree over integer vertices, expression keys, and intervals of extended rationals.
>
> **Central types:** `pmem_cell` (record, `3` fields, [`EvaGapPointerMem.v`](./rocq/EvaGapPointerMem.v)); `pmem_state` (inductive type, `3` constructors, [`EvaGapPointerMem.v`](./rocq/EvaGapPointerMem.v)); `offsm_val` (inductive type, `2` constructors, [`EvaGapOffsmValue.v`](./rocq/EvaGapOffsmValue.v)); `inout_state` (record, `4` fields, [`EvaGapEngineDomains.v`](./rocq/EvaGapEngineDomains.v)).
>
> **Limits of the model:**
>
> - The abstract value stored in a cell and the integer-set type are imported from the cvalue stage and are not defined here. ([`EvaGapPointerMem.v`](./rocq/EvaGapPointerMem.v))
> - A memory state binds each base identifier to a list of offset intervals, each with one cell. (`pmem_binding` in [`EvaGapPointerMem.v`](./rocq/EvaGapPointerMem.v))
> - The input-output state is a record of integer sets; locations in its event type are integers. (`inout_state` in [`EvaGapEngineDomains.v`](./rocq/EvaGapEngineDomains.v))
> - The weak topological ordering is a tree over integer vertex identifiers. (`wto_elem` in [`EvaGapPartitionWto.v`](./rocq/EvaGapPartitionWto.v))
>
> **Operations:** `140` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `13` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `28` class A1, `1` class A2, `7` class B, `104` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `8` of the operations that analyses call received the same arguments in every counted call.
>
> **Last offline replay:** The proof script passed on `2026-12-19`. The differential script passed on `2026-12-19` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Stage 50 (`EvaGap_core`) formally verifies the remaining unmodeled Frama-C Eva analysis regions and residual drop-in TCB boundaries against vanilla upstream Frama-C `35.0~~dev (Bromine)` (`e9c3c961da`, offline image `framac-dropin-src:local`):

- **Area 1 (Pointer/Garbled-Mix Memory + `Int_set` + `Offsm_value`):** `Cvalue.V`-carrying memory cells, garbled mixes, `Base.alignof` byte alignment, `Base.final_empty_struct`, `Addresses.Bits.convert_absolute_addresses` / `remove_absolute_addresses`, canonical `Int_set`, `BitwiseOperator`, and `Offsm_value` + `Cvalue x Offsm_value` mutual reduction.
- **Area 2 (Concurrency/Mthread + Unmodeled Engine & Domain Subsystems):** bounded/unbounded FIFO message queues, interrupt-masking depth, `pthread_mutex_trylock` (`EBUSY`) and `pthread_join` return-pointer preservation, multi-chunk interference propagation, `mt_analysis_fixpoint`, `transfer_specification`, `recursion.ml` (`check_spec`), `signal`, `inout_domain`, `simple_memory`, `domain_mode`, `hcexprs`, `builtins_split`, `builtins_watchpoint`, and `locals_scoping`.
- **Area 3 (Partitioning, Widening, and CFG Automata):** `auto_loop_unroll`, `split_return`, `per_stmt_slevel` budgeted partitioning, `path_partitioning_heuristic`, `basic_analysis`, Bourdoncle WTO/SCC cycle-head and post-fixpoint soundness, and `widen_visitor` hint stabilization.
- **Area 4 (24 Section 3B Glue Replacements + Adapter/Float/Field Boundaries):** pure value-delegated Rocq replacements for all 24 structural OCaml glue fixes from [../dropin-integration/eva_ext_patch/TCB_AUDIT.md](../dropin-integration/eva_ext_patch/TCB_AUDIT.md) Section 3B, Track 1 adapter invariants (`verified_symbolic_locs.ml` `Alarmset.none` and escape-path `sl_remove_bases`; `verified_equality.ml` full C-expression key injectivity), `Numerors` NaN/infinity/`Rational.of_string`, `long double`/`fma` fallback enclosure, and `field_interval.ml`.

Full audit dossier and specification: [../docs/PLAN_EVA_GAP_VERIFIED.md](../docs/PLAN_EVA_GAP_VERIFIED.md). TCB analysis: [./TCB_AUDIT.md](./TCB_AUDIT.md).

## Verification Summary

| Gate / Campaign | Result |
| :--- | :--- |
| [rocq/verify.sh](./rocq/verify.sh) | **6/6 gates passed** (`frama-c-verification-track-b:local`, `--network=none`, 49.63s clean multi-theory build, 0 warnings) |
| Rocq proofs | **12 `.v` files**, **11,633 LoC**, **316 theorems, 132 lemmas** (**448 proved statements**), 0 `Admitted`, 0 custom axioms |
| `Print Assumptions` (316/316) | **312** `Closed under the global context`, **4** `Stdlib.Reals`-only (`EvaGapCompCertBridge.v` `Mem.{load,store,free}`), **0** CompCert parameters, **0** unexpected axioms |
| Extracted OCaml | [extracted/eva_gap_core_rocq.ml](./rocq/extracted/eva_gap_core_rocq.ml) (6,536 LoC) + [.mli](./rocq/extracted/eva_gap_core_rocq.mli) (1,617 LoC), byte-identical to fresh extraction; **0** `Obj.magic`, **0** `assert false`, **0** `==`, **0** mutable refs, **0** `Rdefinitions`, **0** `Classical` |
| API surface | **153 `api_*` operations** (**140** verified across Areas 1--4 + all 24 Section 3B glue replacements + v2/constant upgrades + **13** `*_upstream` mutant-kill models) |
| Shim | [zarith_shim.ml](./rocq/zarith_shim.ml) (121 LoC), byte-identical to `fval-verified/rocq/zarith_shim.ml` |
| [diff/run_diff.sh](./diff/run_diff.sh) | **5/5 parts passed** (`framac-dropin-src:local`, `--network=none`): Part A 167 lines 4-way + ASan/UBSan clean; Part B **10/10** live defects (`#430`--`#439`) reproduced with controls + C99 exec; Part C **32/32** seeded programs clean (0 soundness misses); Part D **31/31** direct Frama-C API checks; Part E **153/153** `api_*` ops, 167/167 oracle replay (0 disagreements), **3,595** property checks, **13/13** mutants killed |

## Confirmed Live Defects (`#430`--`#439`, Vanilla Frama-C `35.0~~dev`)

| ID | Issue | Area | Class | Upstream File & Lines | Rocq Negative-Witness Theorems ([NegativeWitnesses.v](./rocq/NegativeWitnesses.v)) |
| :--- | :---: | :---: | :--- | :--- | :--- |
| `EG-1` | [#430](https://github.com/Harvester57/Frama-C-verification/issues/430) | 1 | Soundness | `src/kernel/services/abstract_interp/base.ml:160-171` | `refute_buggy_base_alignof_abs_bits`, `fixed_base_alignof_abs_bytes_satisfies_spec` |
| `EG-2` | [#431](https://github.com/Harvester57/Frama-C-verification/issues/431) | 1 | Soundness | `src/kernel/services/abstract_interp/base.ml:303-322` | `refute_buggy_final_empty_struct_nested_and_union`, `fixed_final_empty_struct_satisfies_spec` |
| `EG-3` | [#432](https://github.com/Harvester57/Frama-C-verification/issues/432) | 1 | Soundness | `src/kernel/services/abstract_interp/addresses.ml:377-401` | `refute_buggy_convert_abs_adjacent_oob`, `fixed_convert_abs_satisfies_spec` |
| `EG-4` | [#433](https://github.com/Harvester57/Frama-C-verification/issues/433) | 1 | Soundness | `src/kernel/services/abstract_interp/int_set.ml:594-615,647-655` | `refute_buggy_int_set_complement_under_unclamped`, `fixed_int_set_complement_under_satisfies_spec`, `refute_buggy_int_set_scale_zero_dup`, `fixed_int_set_scale_satisfies_spec` |
| `EG-5` | [#434](https://github.com/Harvester57/Frama-C-verification/issues/434) | 2 | Soundness | `plugins/eva/share/eva/mthread_pthread.c:50-53,66-72` | `refute_buggy_mthread_trylock_and_join`, `fixed_mthread_trylock_and_join_satisfies_spec` |
| `EG-6` | [#435](https://github.com/Harvester57/Frama-C-verification/issues/435) | 2 | Soundness | `plugins/eva/src/engine/recursion.ml:33-55` | `refute_buggy_recursion_check_spec_skips_unknown_requires`, `fixed_recursion_check_spec_satisfies_spec` |
| `EG-7` | [#436](https://github.com/Harvester57/Frama-C-verification/issues/436) | 2 | Soundness | `plugins/eva/src/domains/inout_domain.ml:163-178,256-259` | `refute_buggy_inout_domain_volatile_and_overwrite`, `fixed_inout_domain_satisfies_spec` |
| `EG-8` | [#437](https://github.com/Harvester57/Frama-C-verification/issues/437) | 2 | Crash | `plugins/eva/src/domains/simple_memory.ml:144-147` | `refute_buggy_simple_memory_remove_top_crash`, `fixed_simple_memory_remove_satisfies_spec` |
| `EG-9` | [#438](https://github.com/Harvester57/Frama-C-verification/issues/438) | 2 | Crash | `plugins/eva/src/domains/domain_mode.ml:20-29`, `domain_builder.ml:344-345` | `refute_buggy_domain_mode_missing_pretty_crash`, `fixed_domain_mode_pretty_satisfies_spec` |
| `EG-10` | [#439](https://github.com/Harvester57/Frama-C-verification/issues/439) | 4 | Soundness | `src/lib/arithmetic/rational.ml:36-78`, `IEEE754.ml:587-590` | `refute_buggy_rational_of_string_hex_and_zero_exp`, `fixed_rational_of_string_satisfies_spec` |

## Pure Rocq Replacements for All 24 Section 3B Structural Glue Fixes

All 24 structural OCaml glue fixes from [../dropin-integration/eva_ext_patch/TCB_AUDIT.md](../dropin-integration/eva_ext_patch/TCB_AUDIT.md) Section 3B are formalized with concrete soundness theorems in [EvaGapGlueReplacements.v](./rocq/EvaGapGlueReplacements.v) and exported via [EvaGapApi.v](./rocq/EvaGapApi.v):

- **Builtins memory (`2`):** `api_glue_fix_49` (`#49`), `api_glue_fix_55` (`#55`).
- **Partitioning (`4`):** `api_glue_fix_68` (`#68`), `api_glue_fix_69` (`#69`), `api_glue_fix_70` (`#70`), `api_glue_fix_71` (`#71`).
- **Traces (`7`):** `api_glue_fix_72` (`#72`), `api_glue_fix_73` (`#73`), `api_glue_fix_74` / `api_glue_fix_74_join` (`#74`), `api_glue_fix_75` (`#75`), `api_glue_fix_77` (`#77`), `api_glue_fix_78` (`#78`), `api_glue_fix_79` (`#79`).
- **Logic evaluation (`5`):** `api_glue_fix_83` (`#83`), `api_glue_fix_87` / `api_glue_fix_87_norm_bool` (`#87`), `api_glue_fix_88` (`#88`), `api_glue_fix_90` (`#90`), `api_glue_fix_94` (`#94`).
- **Mthread (`5`):** `api_glue_fix_95` (`#95`), `api_glue_fix_96` (`#96`), `api_glue_fix_100` (`#100`), `api_glue_fix_101` (`#101`), `api_glue_fix_103` (`#103`).
- **Engine specifications (`1`):** `api_glue_fix_124` (`#124`).

## Module and File Index

- [docker/Dockerfile.rocq](./docker/Dockerfile.rocq): Track B image `eva-gap-rocq:local`.
- [rocq/EvaGapPointerMem.v](./rocq/EvaGapPointerMem.v): 3,062 LoC, 45 theorems, 36 lemmas (Area 1a + `EG-1`..`EG-4` models).
- [rocq/EvaGapOffsmValue.v](./rocq/EvaGapOffsmValue.v): 1,047 LoC, 24 theorems, 18 lemmas (Area 1b `Offsm_value` + `Cvalue x Offsm_value` reduction).
- [rocq/EvaGapMthreadExt.v](./rocq/EvaGapMthreadExt.v): 849 LoC, 26 theorems, 5 lemmas (Area 2a concurrency/mqueue/IRQ/pthread/fixpoint + `EG-5` models).
- [rocq/EvaGapEngineDomains.v](./rocq/EvaGapEngineDomains.v): 1,036 LoC, 34 theorems, 7 lemmas (Area 2b engine/domains + `EG-6`..`EG-9` models).
- [rocq/EvaGapPartitionWto.v](./rocq/EvaGapPartitionWto.v): 1,234 LoC, 33 theorems, 26 lemmas (Area 3 partitioning, basic pre-analysis, Bourdoncle WTO, widening).
- [rocq/EvaGapGlueReplacements.v](./rocq/EvaGapGlueReplacements.v): 864 LoC, 60 theorems, 5 lemmas (Area 4a all 24 Section 3B glue replacements + `_v2` upgrades).
- [rocq/EvaGapAdapterInvariants.v](./rocq/EvaGapAdapterInvariants.v): 566 LoC, 16 theorems, 8 lemmas (Area 4b Track 1 adapter invariants).
- [rocq/EvaGapFloatField.v](./rocq/EvaGapFloatField.v): 1,158 LoC, 36 theorems, 26 lemmas (Area 4c Numerors/float/FMA/`field_interval` + `EG-10` models).
- [rocq/EvaGapApi.v](./rocq/EvaGapApi.v): 523 LoC, 153 `api_*` exports (140 verified + 13 `_upstream`).
- [rocq/EvaGapCompCertBridge.v](./rocq/EvaGapCompCertBridge.v): 331 LoC, 20 theorems, 1 lemma (direct upstream CompCert 3.18 bridge).
- [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v): 353 LoC, 22 theorems (all 10 `EG-1`..`EG-10` refutations + verified-fix specs).
- [rocq/Extract.v](./rocq/Extract.v): 610 LoC, 316/316 `Print Assumptions` + OCaml extraction.
- [rocq/verify.sh](./rocq/verify.sh), [rocq/rocq_report.json](./rocq/rocq_report.json), [rocq/zarith_shim.ml](./rocq/zarith_shim.ml).
- [diff/run_diff.sh](./diff/run_diff.sh), [diff/diff_driver.py](./diff/diff_driver.py), [diff/c99_eva_gap_oracle.c](./diff/c99_eva_gap_oracle.c), [diff/seeded_programs.py](./diff/seeded_programs.py), [diff/diff_probe_upstream.ml](./diff/diff_probe_upstream.ml), [diff/diff_probe_extracted.ml](./diff/diff_probe_extracted.ml), [diff/live/manifest.json](./diff/live/manifest.json), [diff/diff_report.json](./diff/diff_report.json).
- [tests/test_eva_gap_verified.py](./tests/test_eva_gap_verified.py): host unit and offline Docker integration test suite.
