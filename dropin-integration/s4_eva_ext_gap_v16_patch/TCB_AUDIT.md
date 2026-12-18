# TCB Audit: Layer 21 (`s4_eva_ext_gap_v16_patch`)

Additive Drop-In Layer 21 factors out pure result-constructor decoders and boolean simplifications on fully delegated adapters across 10 S4 Eva extension and gap stages (`eva-gap-verified`, `logic-eval-verified`, `logic-eval-ext-verified`, `init-scoping-verified`, `builtins-mem-verified`, `numerors-verified`, `mthread-verified`, `traces-verified`, `eva-glue-verified`, `domain-product-verified`), composed read-only on top of the Layer 1..19 stack ([`../s2_eva_domains_v14_patch/README.md`](../s2_eva_domains_v14_patch/README.md)) and pairwise disjoint from Layer 20 (`s3_kernel_non_eva_v15_patch`).

Final operation classes (`A1`, `A2`, `B`, `C`, `D`) are computed solely by [`../../tools/ledger/liveness.py`](../../tools/ledger/liveness.py) from fresh offline `wiring_audit.py fork` and `coverage_run.py` / `live_coverage.py` measurements after fork synchronization.

## 1. Provenance and Composition Guarantees

- **Zero vendored extracted code, zero adapter overlays, and zero `dune` edits**: Layer 21 adds no `src/verified_*_cores/` directory, no vendored `.ml`/`.mli` files, no `eva_plugins/` edits, and no Rocq source changes. All 10 extracted cores remain linked read-only by earlier layers:
  - [`../../eva-gap-verified/rocq/extracted/eva_gap_core_rocq.ml`](../../eva-gap-verified/rocq/extracted/eva_gap_core_rocq.ml)
  - [`../../logic-eval-verified/rocq/extracted/logic_eval_core_rocq.ml`](../../logic-eval-verified/rocq/extracted/logic_eval_core_rocq.ml)
  - [`../../logic-eval-ext-verified/rocq/extracted/logic_eval_ext_core_rocq.ml`](../../logic-eval-ext-verified/rocq/extracted/logic_eval_ext_core_rocq.ml)
  - [`../../init-scoping-verified/rocq/extracted/init_scoping_core_rocq.ml`](../../init-scoping-verified/rocq/extracted/init_scoping_core_rocq.ml)
  - [`../../builtins-mem-verified/rocq/extracted/builtins_mem_core_rocq.ml`](../../builtins-mem-verified/rocq/extracted/builtins_mem_core_rocq.ml)
  - [`../../numerors-verified/rocq/extracted/numerors_core_rocq.ml`](../../numerors-verified/rocq/extracted/numerors_core_rocq.ml)
  - [`../../mthread-verified/rocq/extracted/mthread_core_rocq.ml`](../../mthread-verified/rocq/extracted/mthread_core_rocq.ml)
  - [`../../traces-verified/rocq/extracted/traces_core_rocq.ml`](../../traces-verified/rocq/extracted/traces_core_rocq.ml)
  - [`../../eva-glue-verified/rocq/extracted/eva_glue_core_rocq.ml`](../../eva-glue-verified/rocq/extracted/eva_glue_core_rocq.ml)
  - [`../../domain-product-verified/rocq/extracted/domain_product_core_rocq.ml`](../../domain-product-verified/rocq/extracted/domain_product_core_rocq.ml)
- **Hardened static wiring audit**: [`../../tools/ledger/wiring_audit.ml`](../../tools/ledger/wiring_audit.ml) resolves locally-referenced pass-through forwarding wrappers into `core_values` so partial callers are audited directly. No wrapper-only hunk remains in Layer 21.
- **Pairwise-disjoint upstream patch partition**: The four unified diffs under [`./patches/`](./patches/) strictly partition 10 fork OCaml files, verified by [`./s4_eva_ext_gap_v16_report.py`](./s4_eva_ext_gap_v16_report.py) (`check-composition`) and [`../tests/test_s4_eva_ext_gap_v16_patch.py`](../tests/test_s4_eva_ext_gap_v16_patch.py).
- **Zero banned constructs**: `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs across all 10 extracted cores; `0` ignored core calls, `0` `Obj.magic`, `0` `assert false`, and `0` `dummy` identifiers on added patch lines.

## 2. Sub-Patch Partition and Refactored Components

| Sub-Patch | Target Fork Files (10 total) | Core(s) | Refactored Operations (29 total) |
|---|---|---|---|
| [`eva_gap_engine_v16.patch`](./patches/eva_gap_engine_v16.patch) | `plugins/eva/src/utils/widen_hints_ext.ml`, `src/lib/arithmetic/rational.ml` (2 files) | `Eva_gap_core_rocq` | `api_glue_fix_71` (`widen_hint_terms_of_terms`), `api_rational_of_string` (`of_string`) |
| [`eva_gap_domains_v16.patch`](./patches/eva_gap_domains_v16.patch) | `plugins/eva/src/domains/domain_mode.ml` (1 file) | `Eva_gap_core_rocq` | `api_domain_mode_pretty` (`pretty`) |
| [`eva_ext_logic_init_v16.patch`](./patches/eva_ext_logic_init_v16.patch) | `plugins/eva/src/utils/eva_ext_builtins_init.ml`, `plugins/eva/src/utils/eva_ext_logic_eval.ml` (2 files) | `Builtins_mem_core_rocq`, `Init_scoping_core_rocq`, `Logic_eval_core_rocq`, `Logic_eval_ext_core_rocq` | `api_alloc_size_ok`; `api_lib_entry_float32`, `api_lib_entry_float64`, `api_float64_allows_nan`, `api_float64_allows_inf`; `api_reduce_not_initialized`, `behavior_clause_status`; `Logic_eval_ext_core_rocq.api_behavior_clause` |
| [`eva_ext_v7_v16.patch`](./patches/eva_ext_v7_v16.patch) | `plugins/eva/src/utils/eva_ext_mthread.ml`, `plugins/eva/src/utils/eva_ext_numerors.ml`, `plugins/eva/src/utils/eva_ext_traces.ml`, `plugins/eva/src/utils/eva_v7_domain_product.ml`, `plugins/eva/src/utils/eva_v7_glue_engine.ml` (5 files) | `Mthread_core_rocq`, `Numerors_core_rocq`, `Traces_core_rocq`, `Domain_product_core_rocq`, `Eva_glue_core_rocq` | `api_cfg_locks_pre`; `api_itv_abs_bounds`, `api_pow2_of`, `normal_range`, `backward_le_v`, `backward_eq_v`, `int_cast_v`, `sqrt_v`, `double_interval_v`, `cast_v`; `api_lbase`, `api_lopen_loop`, `api_mk_graph_state`, `api_widen_bounded`, `api_post_analysis`; `api_cfg_fixed`; `api_eq_coop`, `api_help_refers`, `api_lhs_shift_msg` |

## 3. Remaining Class B Sites (Transparently Preserved)

The remaining S4 Eva extension and gap call sites reside inside partial, multi-branch, or unit-returning callers whose untouched native branches cannot be honestly promoted without deeper upstream refactoring or Rocq model extensions. All wrapper-only hunks for these sites were removed:

- **`builtins-float-verified`** (`Builtins_float_core_rocq`): `plugins/eva/src/domains/cvalue/builtins_split.ml` (`api_aux_split`).
- **`eva-gap-verified`** (`Eva_gap_core_rocq`): `iterator.ml` (`api_glue_fix_68`), `recursion.ml` (`api_recursion_check_spec`), `transfer_logic.ml` (`api_glue_fix_124`), `transfer_stmt.ml` (`api_glue_fix_101`), `eval_terms.ml` (`api_glue_fix_83/87/87_norm_bool/88/90/94`), `partitioning_parameters.ml` (`api_glue_fix_69/70`), `trace_partitioning.ml` (`api_glue_fix_68`), `IEEE754.ml` (`api_numerors_classify_str_bytes`, `api_numerors_rational_of_string_guard`), `addresses.ml` (`api_convert_abs_targets`), `builtins_malloc.ml` (`api_glue_fix_55`), `builtins_memory.ml` (`api_glue_fix_49`), `inout_domain.ml` (`api_inout_assign`), `mt_domain.ml` (`api_glue_fix_96`), `mt_register.ml` (`api_glue_fix_95`), `traces_domain.ml` (`api_glue_fix_74_join/75/77/78/79`), and `mt_analysis_hooks.ml` (`api_glue_fix_96/103`, `api_pthread_join_ret`, `api_pthread_mutex_trylock`).
- **`init-scoping-verified`** (`Init_scoping_core_rocq`): `eva_ext_builtins_init.ml` (`revert_clob_bases` and `memset_clobbered`).
- **`logic-eval-verified` / `logic-eval-ext-verified`**: `eva_ext_logic_eval.ml` (`eval_bnot_integer`, `reduce_aligned_value`, `try_int_itv_opt`, `eval_subset`, `check_float_to_int_range`, `eval_valid_const`, `eval_valid_at_label`, `check_from_verified`, `eval_freeable`, `extremum_range_nonempty`).
- **`mthread-verified`**: `eva_ext_mthread.ml` (`is_shared_write_write` and `zset_memb`).
- **`numerors-verified`**: `eva_ext_numerors.ml` (`constant_error_bounds` / `NC.constant_v`).
- **`memexec-verified`**: `eva_v7_eval_subdiv_memexec.ml` (`memexec_filter_uncertain_bases` / `ME.api_diff_base_full_zone`).

## 4. Explicit Remaining Scope Boundaries (Unverified TCB Surface)

1. **OCaml adapter and marshaling boundary**: Conversion between Frama-C OCaml data structures (`Cil_types`, `Eva_ast`, `Base.t`, `Base.Hptset.t`, `Cvalue.V.t`, `Ival.t`, `Fval.t`, `Alarmset.status`, `Format.formatter`) and extracted core representations remains in the OCaml adapter layer, as do outer `try ... with` exception handlers, alarm emission, and Frama-C diagnostics.
2. **Ledger measurement prerequisite**: Layer 21 makes no unmeasured liveness claim here; post-sync `wiring_audit.py fork`, `coverage_run.py`, `live_coverage.py`, `ratchet.py --check`, `build_ledger.py`, and `render_docs.py` establish the authoritative classes in [`../../docs/TCB_AND_BRIDGES.md`](../../docs/TCB_AND_BRIDGES.md).
