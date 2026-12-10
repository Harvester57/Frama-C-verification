# Trusted Computing Base Audit: `eva_ext_patch` (8 Standalone Verified Eva Cores)

This audit documents the unverified OCaml glue and patch boundary connecting eight Rocq-verified standalone Eva cores into Frama-C `35.0~~dev` (`438c6df4c2`) as an additive layer over Unified Drop-In v5 ([`../v5_patch/README.md`](../v5_patch/README.md)).

## 1. Read-Only Extracted Cores & Hygiene

`apply_eva_ext_patch.sh` copies all eight extracted OCaml cores read-only from their verified stage directories into `src/verified_eva_ext_cores/` (library `frama-c.verified_eva_ext_cores`). None of the extracted `.ml`/`.mli` files are vendored inside `dropin-integration/eva_ext_patch/` or hand-edited.

| Core | Stage Directory | Extracted Module | `.ml` LoC | `.mli` LoC | `Obj.magic` | `assert false` | `==` | Mutable refs |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `BuiltinsMem_core` | [`../../builtins-mem-verified/README.md`](../../builtins-mem-verified/README.md) | `Builtins_mem_core_rocq` | 5,157 | 1,253 | 0 | 0 | 0 | 0 |
| `InitScoping_core` | [`../../init-scoping-verified/README.md`](../../init-scoping-verified/README.md) | `Init_scoping_core_rocq` | 2,718 | 706 | 0 | 0 | 0 | 0 |
| `Partitioning_core` | [`../../partitioning-verified/README.md`](../../partitioning-verified/README.md) | `Partitioning_core_rocq` | 14,345 | 3,364 | 0 | 0 | 0 | 0 |
| `LogicEval_core` | [`../../logic-eval-verified/README.md`](../../logic-eval-verified/README.md) | `Logic_eval_core_rocq` | 3,059 | 778 | 0 | 0 | 0 | 0 |
| `LogicEvalExt_core` | [`../../logic-eval-ext-verified/README.md`](../../logic-eval-ext-verified/README.md) | `Logic_eval_ext_core_rocq` | 1,874 | 591 | 0 | 0 | 0 | 0 |
| `Numerors_core` | [`../../numerors-verified/README.md`](../../numerors-verified/README.md) | `Numerors_core_rocq` | 1,512 | 380 | 0 | 0 | 0 | 0 |
| `Traces_core` | [`../../traces-verified/README.md`](../../traces-verified/README.md) | `Traces_core_rocq` | 2,187 | 602 | 0 | 0 | 0 | 0 |
| `Mthread_core` | [`../../mthread-verified/README.md`](../../mthread-verified/README.md) | `Mthread_core_rocq` | 1,911 | 677 | 0 | 0 | 0 | 0 |

Shared shims: `zarith_shim.ml` (byte-identical across all 8 stages, SHA-256 prefix `63301c0e6b33`) and `float_shim.ml` (byte-identical across `fval-verified`, `init-scoping-verified`, `partitioning-verified`, and `logic-eval-ext-verified`, SHA-256 prefix `caee97fa1ed2`). C rounding stubs (`float_shim_stubs.c`) are linked once through `frama-c.verified_cores` (`kernel_patch`) with zero duplicate C symbols.

## 2. Upstream Patch Surface & Composition Disjointness

Every file modified by `eva_ext_patch` resides strictly under `plugins/eva/src/` (zero edits to `src/kernel/`, `src/lib/`, `share/libc/`, or any non-Eva plugin). The seven sub-patches are pairwise file-disjoint:

1. [`./patches/eva_dune.patch`](./patches/eva_dune.patch): `plugins/eva/src/dune` (additive over `engine_patch`) and `plugins/eva/src/domains/numerors/dune`.
2. [`./patches/builtins_init.patch`](./patches/builtins_init.patch): `utils/eva_ext_builtins_init.ml{,i}`, `domains/cvalue/{builtins_memory,builtins_string,builtins_malloc,cvalue_init,cvalue_domain}.ml`, `engine/initialization.ml`.
3. [`./patches/logic_eval.patch`](./patches/logic_eval.patch): `utils/eva_ext_logic_eval.ml{,i}`, `legacy/{eval_terms,eval_op,logic_inout}.ml`, `engine/transfer_logic.ml`.
4. [`./patches/partitioning.patch`](./patches/partitioning.patch): `utils/eva_ext_partitioning.ml{,i}`, `engine/iterator.ml`, `partitioning/trace_partitioning.ml` (additive over `engine_patch`), `partitioning/partitioning_parameters.ml`, `utils/widen_hints_ext.ml`.
5. [`./patches/numerors.patch`](./patches/numerors.patch): `utils/eva_ext_numerors.ml{,i}`, `values/non_integer_arithmetic/{IEEE754_sig,IEEE754}.ml`, `domains/numerors/{domain.ml,value.ml,value.mli}`.
6. [`./patches/traces.patch`](./patches/traces.patch): `utils/eva_ext_traces.ml{,i}`, `domains/traces_domain.ml{,i}`.
7. [`./patches/mthread.patch`](./patches/mthread.patch): `utils/eva_ext_mthread.ml{,i}`, `domains/mthread/{mt_register,mt_domain}.ml`, `engine/engine_sig.ml`, `engine/concurrency/interferences.ml`, `engine/transfer_stmt.ml`, `mthread/{mt_shared_vars,mt_mutexes,mt_interferences,mt_memory,mt_analysis_hooks,mt_cfg}.ml`.

## 3. Hook-to-Core Symbol Traceability Matrix

Every patched OCaml hook routes its decision through an extracted `*_core_rocq` function in `Frama_c_verified_eva_ext_cores`:

### 3.1 `BuiltinsMem_core` (`#49`--`#56`) and `InitScoping_core` (`#62`--`#67`) via `Eva_ext_builtins_init`

| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) |
| :--- | :--- | :--- | :--- |
| `#49` | `domains/cvalue/builtins_memory.ml` (`frama_c_memset_imprecise`) | `memset_imprecise_keep_tail` | `Builtins_mem_core_rocq.m_is_reachable` |
| `#50` | `domains/cvalue/builtins_memory.ml` (`frama_C_is_base_aligned`) | `is_base_aligned` | `Builtins_mem_core_rocq.api_builtin_is_base_aligned` |
| `#51` | `domains/cvalue/builtins_string.ml` (`read_exact_char`) | `read_exact_char` | `Builtins_mem_core_rocq.api_read_exact_char` |
| `#52` | `domains/cvalue/builtins_string.ml` (`return_pointer`) | `return_pointer_join_null` | `Builtins_mem_core_rocq.api_return_pointer` |
| `#53` | `domains/cvalue/builtins_string.ml` (`return_top`) | `return_top` | `Builtins_mem_core_rocq.api_return_top` |
| `#54` | `domains/cvalue/builtins_malloc.ml` (`frama_c_vla_free`) | `vla_free_is_strong` | `Builtins_mem_core_rocq.api_resolve_bases_to_free` |
| `#55` | `domains/cvalue/builtins_malloc.ml` (`realloc_imprecise_weakest`) | `realloc_imprecise_should_copy` | `Builtins_mem_core_rocq.api_builtin_realloc` |
| `#56` | `domains/cvalue/builtins_malloc.ml` (`zero_to_max_bytes`, `alloc_size_ok`) | `zero_to_max_bytes`, `alloc_size_ok` | `Builtins_mem_core_rocq.api_zero_to_max_bytes`, `api_alloc_size_ok` |
| `#62` | `engine/initialization.ml` (`initialize_var_zero_or_volatile`, `initialize_var_not_lib_entry`) | `type_has_volatile_union` | `Init_scoping_core_rocq.c_type_has_volatile` |
| `#63` | `engine/initialization.ml` (`apply_cil_const_initializer`) | `union_const_init_allowed` | `Init_scoping_core_rocq.api_lib_entry_global`, `api_read_raw`, `api_cell_is_top_byte` |
| `#64` | `engine/initialization.ml` (`initialize_var_lib_entry`) | `lib_entry_strinit_is_mutable` | `Init_scoping_core_rocq.api_lib_entry_global`, `api_read_raw`, `api_cell_is_top_byte` |
| `#65` | `domains/cvalue/cvalue_init.ml` (`initialize_var_using_type`) | `lib_entry_float` | `Init_scoping_core_rocq.api_lib_entry_float64`, `api_lib_entry_float32`, `api_float64_allows_nan`, `api_float64_allows_inf` |
| `#66` | `domains/cvalue/cvalue_domain.ml` (`finalize_call`) | `revert_clob_bases` | `Init_scoping_core_rocq.api_bs_of_list`, `subst_base_set`, `bs_mem_b` |
| `#67` | `domains/cvalue/builtins_memory.ml` (`frama_c_memset`) | `memset_clobbered` | `Init_scoping_core_rocq.api_init_global`, `api_enter_block`, `api_memset_bytes`, `api_is_clobbered` |

### 3.2 `LogicEval_core` (`#82`--`#94`) and `LogicEvalExt_core` (`#123`--`#129`) via `Eva_ext_logic_eval`

| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) |
| :--- | :--- | :--- | :--- |
| `#82` | `legacy/eval_terms.ml` (`TUnOp BNot`, `TCast (true, Linteger, _)`) | `bnot_use_signed_math`, `eval_bnot_integer` | `Logic_eval_core_rocq.api_etype`, `api_eval_term` |
| `#83` | `legacy/eval_terms.ml` (`reduce_by_predicate` on `false, Pexists`) | `nexists_inner_polarity` | `Logic_eval_core_rocq.api_reduce_nexists`, `api_eval_term`, `api_itv_mem` |
| `#84` | `legacy/eval_terms.ml` (`reduce_by_predicate` on `Paligned`) | `reduce_aligned_value` | `Logic_eval_core_rocq.api_reduce_aligned` |
| `#85` | `legacy/eval_terms.ml` (`eval_known_papp` on `\subset`) | `eval_subset` | `Logic_eval_core_rocq.api_set_make`, `api_subset` |
| `#86` | `legacy/eval_op.ml` (`reduce_by_initialized_defined`) | `reduce_not_initialized_slices` | `Logic_eval_core_rocq.api_reduce_not_initialized` |
| `#87` | `legacy/eval_terms.ml` (`is_noop_cast`, `pass_logic_cast`) | `bool_cast_is_noop` | `Logic_eval_core_rocq.api_cast_bool`, `api_itv_mem` |
| `#88` | `legacy/eval_terms.ml` (`Tblock_length`) | `block_length_etype` | `Logic_eval_core_rocq.api_block_length_etype` |
| `#89` | `legacy/eval_terms.ml` (`cast` `TSFloat -> TSInt`) | `check_float_to_int_range` | `Logic_eval_core_rocq.api_cast_f2i` |
| `#90` | `legacy/eval_terms.ml` (`eval_term_as_exact_locs` `TCast (true, Lreal, _)`) | `allow_int_lvar_real_narrow` | `Logic_eval_core_rocq.narrow_by_real` |
| `#91` | `legacy/eval_terms.ml` (`Pvalid` on const pointer) | `eval_valid_const` | `Logic_eval_core_rocq.valid_const` |
| `#92` | `legacy/eval_terms.ml` (`Pvalid`/`Pvalid_read`/`Pobject_pointer` with label) | `eval_valid_at_label` | `Logic_eval_core_rocq.valid_at` |
| `#93` | `engine/transfer_logic.ml` (`eval_and_reduce`, `check_fct_postconditions_of_behaviors`) | `behavior_clause_status` | `Logic_eval_core_rocq.behavior_clause_status`, `Logic_eval_ext_core_rocq.api_behavior_clause` |
| `#94` | `legacy/eval_terms.ml` (`Tcomprehension`) | `comprehension_under_empty` | `Logic_eval_core_rocq.api_comprehension` |
| `#123` | `legacy/logic_inout.ml` (`check_from`) | `check_from_verified` | `Logic_eval_ext_core_rocq.api_check_from` |
| `#124` | `engine/transfer_logic.ml` (`emit_postcond_status`) | `emit_use_spec_post` | `Logic_eval_ext_core_rocq.api_use_spec_post` |
| `#125` | `engine/transfer_logic.ml` (`check_fct_preconditions_of_behaviors`, `check_fct_postconditions_of_behaviors`) | `behavior_clause_status` | `Logic_eval_ext_core_rocq.api_behavior_clause` |
| `#126` | `engine/transfer_logic.ml` (`interp_annot`) | `for_behavior_status` | `Logic_eval_ext_core_rocq.api_for_behavior` |
| `#127` | `legacy/eval_terms.ml` (`Pfreeable`) | `eval_freeable` | `Logic_eval_ext_core_rocq.api_freeable` |
| `#128` | `legacy/eval_terms.ml` (`eval_extremum`) | `extremum_range_nonempty` | `Logic_eval_ext_core_rocq.api_extremum` |
| `#129` | `legacy/eval_op.ml` (`find_offsm_under`) | `offsm_under_binding_ok` | `Logic_eval_ext_core_rocq.api_under` |

### 3.3 `Partitioning_core` (`#68`--`#71`) via `Eva_ext_partitioning`

| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) |
| :--- | :--- | :--- | :--- |
| `#68` | `partitioning/trace_partitioning.ml` (`reset_store`), `engine/iterator.ml` (`iterate_element`) | `reset_store_clears_index` | `Partitioning_core_rocq.api_p_store_is_empty`, `api_p_store_empty` |
| `#69` | `partitioning/partitioning_parameters.ml` (`flow_actions_v`) | `skip_annot_must_ration` | `Partitioning_core_rocq.api_p_should_widen` |
| `#70` | `partitioning/partitioning_parameters.ml` (`find_next_branches`) | `find_next_branches_visit` | `Partitioning_core_rocq.api_p_flow_is_empty`, `api_p_flow_empty` |
| `#71` | `utils/widen_hints_ext.ml` (`widen_hint_terms_of_terms`) | `reject_non_c_widen_hint` | `Partitioning_core_rocq.api_p_should_widen` |

### 3.4 `Numerors_core` (`#130`--`#139`) via `Eva_ext_numerors`

| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) |
| :--- | :--- | :--- | :--- |
| `#130` | `values/non_integer_arithmetic/IEEE754.ml` (`elementary`) | `elementary_abs_bound` | `Numerors_core_rocq.api_elementary_abs` |
| `#131` | `values/non_integer_arithmetic/IEEE754.ml` (`( * )`, `( / )`) | `mul_is_exact`, `div_is_exact` | `Numerors_core_rocq.api_pow2_of`, `normal_range`, `api_itv_abs_bounds` |
| `#132` | `values/non_integer_arithmetic/IEEE754.ml` (`backward_binop`) | `backward_le`, `backward_eq` | `Numerors_core_rocq.backward_le_v`, `backward_eq_v` |
| `#133` | `domains/numerors/domain.ml` (`Reduce_Cast.cast`) | `int_cast_bounds` | `Numerors_core_rocq.int_cast_v` |
| `#134` | `domains/numerors/domain.ml` (`Verified_Rational.sqrt`) | `sqrt_bounds` | `Numerors_core_rocq.api_itv_sqrt` |
| `#135` | `values/non_integer_arithmetic/IEEE754.ml` (`sqrt`) | `sqrt_uses_result_scale` | `Numerors_core_rocq.sqrt_v` |
| `#136` | `domains/numerors/value.ml` (`between`) | `double_interval_bounds` | `Numerors_core_rocq.double_interval_v` |
| `#137` | `values/non_integer_arithmetic/IEEE754.ml` (`represents`) | `constant_error_bounds` | `Numerors_core_rocq.constant_v` |
| `#138` | `values/non_integer_arithmetic/IEEE754.ml` (`is_an_exact_constant_in_format`) | `cast_double_to_single_is_exact` | `Numerors_core_rocq.cast_v` |
| `#139` | `values/non_integer_arithmetic/IEEE754.ml` (`is_linear_exact`, `is_addition_exact`, `is_subtraction_exact`) | `is_linear_exact` | `Numerors_core_rocq.api_linear_exact` |

### 3.5 `Traces_core` (`#72`--`#81`) via `Eva_ext_traces`

| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) |
| :--- | :--- | :--- | :--- |
| `#72` | `domains/traces_domain.ml` (`Loops.is_included`) | `base_is_included` | `Traces_core_rocq.api_is_included` |
| `#73` | `domains/traces_domain.ml` (`Traces.is_included`) | `state_is_included_with_top` | `Traces_core_rocq.api_is_included`, `api_top` |
| `#74` | `domains/traces_domain.ml` (`Loops.is_included`, `join_loops`) | `unroll_open_is_included`, `join_unroll_open_returns_top` | `Traces_core_rocq.api_is_included`, `api_join` |
| `#75` | `domains/traces_domain.ml` (`Traces.join`) | `join_origin_mismatch_merges` | `Traces_core_rocq.api_join` |
| `#76` | `domains/traces_domain.ml` (`Traces.widen`, `D.enter_loop`, `D.incr_loop_counter`) | `unify_loop_exceeds_bound` | `Traces_core_rocq.api_widen_bounded` |
| `#77` | `domains/traces_domain.ml` (`D.start_call`) | `start_call_saves_arg_temps` | `Traces_core_rocq.api_start_call_safe` |
| `#78` | `domains/traces_domain.ml` (`Traces.copy_edges`) | `copy_edges_must_bind_start` | `Traces_core_rocq.api_leave_loop` |
| `#79` | `domains/traces_domain.ml` (`widen`, `enter_loop`, `incr_loop_counter`, `leave_loop`) | `loop_op_fallback_is_top` | `Traces_core_rocq.api_incr_loop_counter`, `api_top` |
| `#80` | `domains/traces_domain.ml` (`D.post_analysis`) | `post_analysis_should_skip` | `Traces_core_rocq.api_post_analysis` |
| `#81` | `domains/traces_domain.ml` (`Graph.epsilon_path`) | `epsilon_path` | `Traces_core_rocq.api_graph_epsilon_path` |

### 3.6 `Mthread_core` (`#95`--`#103`) via `Eva_ext_mthread`

| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) |
| :--- | :--- | :--- | :--- |
| `#95` | `domains/mthread/mt_register.ml` (`Make.update`) | `register_update_is_weak` | `Mthread_core_rocq.api_mr_lock`, `api_mr_locked` |
| `#96` | `domains/mthread/mt_domain.ml` (`finalize_call`), `mthread/mt_analysis_hooks.ml` (`aux_mutex`) | `unlock_error_resets_mutexes` | `Mthread_core_rocq.api_mr_unlock`, `api_mr_locked` |
| `#97` | `engine/concurrency/interferences.ml`, `mthread/{mt_shared_vars,mt_mutexes,mt_analysis_hooks}.ml` | `can_thread_interfere`, `mark_thread_replicated` | `Mthread_core_rocq.api_can_thread_interfere` |
| `#98` | `engine/concurrency/interferences.ml` (`Interference.is_included`) | `interference_is_included` | `Mthread_core_rocq.api_interf_is_included` |
| `#99` | `mthread/mt_shared_vars.ml` (`concurrent_accesses_all_threads`) | `include_write_write_shared` | `Mthread_core_rocq.api_compute_shared_bases`, `zset_memb` |
| `#100` | `engine/concurrency/interferences.ml`, `mthread/{mt_shared_vars,mt_interferences,mt_memory}.ml` | `keep_shared_base` | `Mthread_core_rocq.api_inject_after_change`, `aval_is_included`, `am_get` |
| `#101` | `engine/engine_sig.ml`, `engine/concurrency/interferences.ml`, `engine/transfer_stmt.ml` | `unlock_must_inject_all_domains` | `Mthread_core_rocq.api_inject_after_unlock`, `aval_is_included`, `am_get` |
| `#102` | `mthread/mt_cfg.ml` (`update_cfg_contexts`) | `cfg_context_uses_pre_locks` | `Mthread_core_rocq.api_cfg_locks_pre`, `zset_memb` |
| `#103` | `mthread/mt_analysis_hooks.ml` (`hook_thread_creation`, `hook_thread_start_suspend`) | `imprecise_thread_op_handles_all` | `Mthread_core_rocq.api_tr_start`, `api_tr_status` |

## 4. Residual Unverified Adapter Trust Assumptions

- **Identifier interning and Frama-C AST/value marshaling.** Each `Eva_ext_*` hook translates Frama-C `Base.t`, `Ival.t`, `Fval.t`, `Q.t`, `Cvalue.V.t`, `Memory_zone.t`, and `Cil_types.typ` values into the corresponding extracted core's algebraic types and translates the core's answer back into Frama-C values. No hook uses `Obj.magic`, `assert false`, or physical-equality shortcuts on unverified structures.
- **Project-cleared replication state (`Eva_ext_mthread`).** One `Hashtbl.t` (`replicated_threads`) records thread IDs spawned more than once within an Mthread analysis and is cleared inside `Interferences.reset ()` between analyses. It is adapter bookkeeping metadata (identifying `MReplicated` vs `MUnique` for `Mthread_core_rocq.api_can_thread_interfere`), not an abstract domain lattice.
- **Decision-level delegation vs full module replacement.** Where Frama-C's native engine integrates deeply with `Project` marshaling, `State_builder` tables, `Eva_ast` caching, or `Domain_product` functors (e.g. `Trace_partitioning`, `Traces_domain`, `Mt_analysis_hooks`), the hooks delegate the critical soundness/termination/precision decisions to the verified cores while leaving unchanged Frama-C orchestration code in place.

## 5. Recommendations for `eva_plugins/` TCB Glue Reductions (Read-Only Audit)

Per workspace ownership boundaries, `dropin-integration/eva_plugins/` was inspected read-only and **not** edited on this branch. Three concrete follow-up reductions are recommended for a dedicated `eva_plugins/` pass:

1. **Migrate `verified_bitwise.ml` (`1,050` LoC) and `verified_multidim.ml` (`998` LoC) onto `Dropin_bridge` + Stage C `HptmapVerified`.** Six of the eight Eva plugin adapters already share [`../eva_plugins/common/dropin_bridge.ml`](../eva_plugins/common/dropin_bridge.ml) (`426` LoC) and weak hash-consed `Hptmap_core` trees. `verified_bitwise` and `verified_multidim` still maintain local copies of base interning and `Ival`/`Fval`/`Cvalue.V`/`Locations` marshaling; unifying them onto `Dropin_bridge` is estimated to remove ~300--450 LoC of duplicated OCaml glue and bring `8/8` Eva plugins onto `Hptmap_core`.
2. **Shrink `verified_taint.ml` (`1,014` LoC) by moving ACSL predicate dispatch and auto-taint classification into `Taint_core`.** Lines 450--544 (auto-taint libc function/format classification) and lines 778--1014 (ACSL `interpret_taint_logic` predicate/extension walking, plus the mutable `lhs_indirect` reference bridging the ACSL hook to `logic_assign`) account for ~330 LoC of unverified glue that can be pushed into Rocq-verified dispatch helpers inside `taint-verified`.
3. **Shrink `verified_symbolic_locs.ml` (`744` LoC) using the `EqCexp.v` Rocq expression-encoding pattern.** `verified_equality.ml` dropped from `928` LoC to `515` LoC after moving C-expression translation and dependency extraction into `EqCexp.v`; applying the same verified C-expression encoder to `symbolic-locs-verified` would eliminate ~200 LoC of unverified AST-to-core translation and ad-hoc positive base interning.
