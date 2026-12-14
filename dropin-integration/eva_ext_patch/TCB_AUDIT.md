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

## 3. Hook-to-Core Classification & Symbol Traceability

To maintain strict TCB transparency, this audit separates:
- **Section 3A (Direct Value-Delegated Rocq Core Hooks):** `43` defects plus the live widening schedule in `Trace_partitioning.widen` where live Frama-C AST/value/graph/mutex/interval inputs are marshaled into `Frama_c_verified_eva_ext_cores.*_core_rocq` and the extracted Rocq result directly drives Frama-C's output or control flow. Every adapter module has **zero** `unit -> bool` constant probes, **zero** hardcoded dummy-witness probes, and **zero** dead-coded branches.
- **Section 3B (Audited Structural OCaml Glue Fixes):** `24` defects whose root causes live in Frama-C-specific stateful containers, AST/variant matching, functor plumbing, or OCaml exception boundaries that cannot be round-tripped cleanly without rewriting whole upstream Eva modules. Rather than disguising them behind constant probes, these are implemented as minimal, directly readable OCaml fixes guided by each stage's Rocq `NegativeWitnesses.v` theorems and explicitly accounted for as audited glue below.

### 3A. Direct Value-Delegated Rocq Core Hooks (`43` Defects + Live Widening Schedule)

#### 3A.1 `BuiltinsMem_core` (`6/8`) and `InitScoping_core` (`6/6`) via `Eva_ext_builtins_init`

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- | :--- |
| `#50` | `domains/cvalue/builtins_memory.ml` (`frama_C_is_base_aligned`) | `is_base_aligned` | `Builtins_mem_core_rocq.api_builtin_is_base_aligned` (real `ptr`, `align`) |
| `#51` | `domains/cvalue/builtins_string.ml` (`read_exact_char`) | `read_exact_char` | `Builtins_mem_core_rocq.api_read_exact_char` (real `offset`, `from`) |
| `#52` | `domains/cvalue/builtins_string.ml` (`return_pointer`) | `return_pointer_join_null` | `Builtins_mem_core_rocq.api_return_pointer` (real `zero`, `has_null`, pointer `Cvalue.V.t`) |
| `#53` | `domains/cvalue/builtins_string.ml` (`return_top`) | `return_top` | `Builtins_mem_core_rocq.api_return_top` (real `length`, pointer `Cvalue.V.t`) |
| `#54` | `domains/cvalue/builtins_malloc.ml` (`frama_c_vla_free`) | `vla_free_is_strong` | `Builtins_mem_core_rocq.api_resolve_bases_to_free` (real pointer bases and weak/strong flags) |
| `#56` | `domains/cvalue/builtins_malloc.ml` (`zero_to_max_bytes`, `alloc_size_ok`) | `zero_to_max_bytes`, `alloc_size_ok` | `Builtins_mem_core_rocq.api_zero_to_max_bytes`, `api_alloc_size_ok` (real `max_bytes`, size `Cvalue.V.t`) |
| `#62` | `engine/initialization.ml` (`initialize_var_zero_or_volatile`, `initialize_var_not_lib_entry`) | `type_has_volatile_union` | `Init_scoping_core_rocq.c_type_has_volatile` (real `Cil_types.typ`) |
| `#63` | `engine/initialization.ml` (`apply_cil_const_initializer`) | `union_const_init_allowed` | `Init_scoping_core_rocq.api_lib_entry_global`, `api_read_raw`, `api_cell_is_top_byte` (real `Cil_types.typ`) |
| `#64` | `engine/initialization.ml` (`initialize_var_lib_entry`) | `lib_entry_strinit_is_mutable` | `Init_scoping_core_rocq.api_lib_entry_global`, `api_read_raw`, `api_cell_is_top_byte` (real `vi.vtype`, `fc_mutable`) |
| `#65` | `domains/cvalue/cvalue_init.ml` (`initialize_var_using_type`) | `lib_entry_float` | `Init_scoping_core_rocq.api_lib_entry_float64`, `api_lib_entry_float32`, `api_float64_allows_nan`, `api_float64_allows_inf` (real `fkind`, special-float mode) |
| `#66` | `domains/cvalue/cvalue_domain.ml` (`finalize_call`) | `revert_clob_bases` | `Init_scoping_core_rocq.api_bs_of_list`, `subst_base_set`, `bs_mem_b` (real formal-to-local map and clobbered base set) |
| `#67` | `domains/cvalue/builtins_memory.ml` (`frama_c_memset`) | `memset_clobbered` | `Init_scoping_core_rocq.api_init_global`, `api_enter_block`, `api_memset_bytes`, `api_is_clobbered` (real destination bases and written `Cvalue.V.t`) |
<!-- END GENERATED: hooks-1 -->

#### 3A.2 `LogicEval_core` (`8/13`) and `LogicEvalExt_core` (`6/7`) via `Eva_ext_logic_eval`

<!-- BEGIN GENERATED: hooks-2 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- | :--- |
| `#82` | `legacy/eval_terms.ml` (`TUnOp BNot`, `TCast (true, Linteger, _)`) | `eval_bnot_integer` | `Logic_eval_core_rocq.api_eval_term` (real integer `Ival` bounds) |
| `#84` | `legacy/eval_terms.ml` (`reduce_by_predicate` on `Paligned`) | `reduce_aligned_value` | `Logic_eval_core_rocq.api_reduce_aligned` (real alignment, polarity, base/offset `Ival`s) |
| `#85` | `legacy/eval_terms.ml` (`eval_known_papp` on `\subset`) | `eval_subset` | `Logic_eval_core_rocq.api_set_make`, `api_subset` (real `l_over`, `l_under`, `l_empty`, `r_over`, `r_under`, `r_empty` integer bounds) |
| `#86` | `legacy/eval_op.ml` (`reduce_by_initialized_defined`) | `reduce_not_initialized_slices` | `Logic_eval_core_rocq.api_reduce_not_initialized` (real slice `V_Or_Uninitialized` flags) |
| `#89` | `legacy/eval_terms.ml` (`cast` `TSFloat -> TSInt`) | `check_float_to_int_range` | `Logic_eval_core_rocq.api_cast_f2i` (real `Fval` bounds, target signedness/bit-width) |
| `#91` | `legacy/eval_terms.ml` (`Pvalid` on const pointer) | `eval_valid_const` | `Logic_eval_core_rocq.valid_const` (real base IDs, `Base.validity`, element byte size, offset `Ival`s, `empty`) |
| `#92` | `legacy/eval_terms.ml` (`Pvalid`/`Pvalid_read`/`Pobject_pointer` with label) | `eval_valid_at_label` | `Logic_eval_core_rocq.valid_at` (real base IDs, `Base.validity`, liveness at label, element byte size, offset `Ival`s) |
| `#93` | `engine/transfer_logic.ml` (`eval_and_reduce`, `check_fct_postconditions_of_behaviors`) | `behavior_clause_status` | `Logic_eval_core_rocq.behavior_clause_status`, `Logic_eval_ext_core_rocq.api_behavior_clause` (real `assumes` and clause statuses) |
| `#123` | `legacy/logic_inout.ml` (`check_from`) | `check_from_verified` | `Logic_eval_ext_core_rocq.api_check_from` (real `found_direct`, `found_indirect`, `stated_direct`, `stated_indirect` base ID sets) |
| `#125` | `engine/transfer_logic.ml` (`check_fct_preconditions_of_behaviors`, `check_fct_postconditions_of_behaviors`) | `behavior_clause_status` | `Logic_eval_ext_core_rocq.api_behavior_clause` (real `assumes` and clause statuses) |
| `#126` | `engine/transfer_logic.ml` (`interp_annot`) | `for_behavior_status` | `Logic_eval_ext_core_rocq.api_for_behavior` (real behavior status and annotation status) |
| `#127` | `legacy/eval_terms.ml` (`Pfreeable`) | `eval_freeable` | `Logic_eval_ext_core_rocq.api_freeable` (real base kind, dynamic/weak/alive metadata, offsets) |
| `#128` | `legacy/eval_terms.ml` (`eval_quantifier_extremum`) | `extremum_range_nonempty` | `Logic_eval_ext_core_rocq.api_extremum` (real `[min, max]` integer range) |
| `#129` | `legacy/eval_op.ml` (`find_offsm_under`) | `offsm_under_binding_ok` | `Logic_eval_ext_core_rocq.api_under` (real binding start/stop/vsize/voffset and access interval/modu/size) |
<!-- END GENERATED: hooks-2 -->

#### 3A.3 `Partitioning_core` (Live Widening Schedule) via `Eva_ext_partitioning`

<!-- BEGIN GENERATED: hooks-3 (python tools/ledger/render_docs.py) -->
| Scope | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- | :--- |
| Live widening schedule | `partitioning/trace_partitioning.ml` (`widen`) | `should_widen` | `Partitioning_core_rocq.api_p_should_widen` (real `max 1 widening_delay`, `widening_period`, `widening_iter`) |
<!-- END GENERATED: hooks-3 -->

#### 3A.4 `Numerors_core` (`10/10`) via `Eva_ext_numerors`

<!-- BEGIN GENERATED: hooks-4 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- | :--- |
| `#130` | `values/non_integer_arithmetic/IEEE754.ml` (`elementary`) | `elementary_abs_bound` | `Numerors_core_rocq.api_elementary_abs` (real format, `lower`, `upper` `Q.t`) |
| `#131` | `values/non_integer_arithmetic/IEEE754.ml` (`( * )`, `( / )`) | `mul_is_exact`, `div_is_exact` | `Numerors_core_rocq.api_pow2_of`, `normal_range`, `api_itv_abs_bounds` (real format and operand/result `Q.t` bounds) |
| `#132` | `values/non_integer_arithmetic/IEEE754.ml` (`backward_binop`) | `backward_le`, `backward_eq` | `Numerors_core_rocq.backward_le_v`, `backward_eq_v` (real format and operand exact/absolute `Q.t` bounds) |
| `#133` | `domains/numerors/domain.ml` (`Reduce_Cast.cast`) | `int_cast_bounds` | `Numerors_core_rocq.int_cast_v` (real format and integer `min`/`max` `Z.t`) |
| `#134` | `domains/numerors/domain.ml` (`Verified_Rational.sqrt`) | `sqrt_bounds` | `Numerors_core_rocq.api_itv_sqrt` (real `Q.t` interval bounds) |
| `#135` | `values/non_integer_arithmetic/IEEE754.ml` (`sqrt`) | `sqrt_v_bounds` | `Numerors_core_rocq.sqrt_v` (real format, exact and absolute `Q.t` bounds) |
| `#136` | `domains/numerors/value.ml` (`between`) | `double_interval_bounds` | `Numerors_core_rocq.double_interval_v` (real endpoint exact/absolute `Q.t` bounds) |
| `#137` | `values/non_integer_arithmetic/IEEE754.ml` (`represents`) | `constant_error_bounds` | `Numerors_core_rocq.constant_v` (real format and `Q.t` constant) |
| `#138` | `values/non_integer_arithmetic/IEEE754.ml` (`perform_imprecise_cast`) | `cast_double_to_single_bounds` | `Numerors_core_rocq.cast_v` (real exact and absolute `Q.t` bounds) |
| `#139` | `values/non_integer_arithmetic/IEEE754.ml` (`is_linear_exact`, `is_addition_exact`, `is_subtraction_exact`) | `is_linear_exact` | `Numerors_core_rocq.api_linear_exact` (real operand exact `Q.t` bounds) |
<!-- END GENERATED: hooks-4 -->

#### 3A.5 `Traces_core` (`3/10`) via `Eva_ext_traces`

<!-- BEGIN GENERATED: hooks-5 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- | :--- |
| `#76` | `domains/traces_domain.ml` (`Traces.widen`, `D.enter_loop`, `D.incr_loop_counter`) | `unify_loop_exceeds_bound` | `Traces_core_rocq.api_widen_bounded` (real nested loop depth) |
| `#80` | `domains/traces_domain.ml` (`D.post_analysis`) | `post_analysis_should_emit` | `Traces_core_rocq.api_post_analysis` (real `want`, `is_bottom`, `is_top`, `has_open_loop` flags) |
| `#81` | `domains/traces_domain.ml` (`Graph.epsilon_path`) | `epsilon_path` | `Traces_core_rocq.api_graph_epsilon_path` (real current node ID, stop node ID, and epsilon edge list) |
<!-- END GENERATED: hooks-5 -->

#### 3A.6 `Mthread_core` (`4/9`) via `Eva_ext_mthread`

<!-- BEGIN GENERATED: hooks-6 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- | :--- |
| `#97` | `engine/concurrency/interferences.ml`, `mthread/{mt_shared_vars,mt_mutexes,mt_analysis_hooks}.ml` | `can_thread_interfere`, `mark_thread_replicated` | `Mthread_core_rocq.api_can_thread_interfere` (real `src_tid`, `dst_tid`, and replicated thread multiplicity) |
| `#98` | `engine/concurrency/interferences.ml` (`Interference.is_included`) | `interference_accesses_included` | `Mthread_core_rocq.api_interf_is_included` (real read/write `Memory_zone.t` base sets) |
| `#99` | `mthread/mt_shared_vars.ml` (`concurrent_accesses_all_threads`) | `is_shared_write_write` | `Mthread_core_rocq.api_compute_shared_bases` (real `Memory_zone.t` base IDs and concurrent writer thread IDs) |
| `#102` | `mthread/mt_cfg.ml` (`update_cfg_contexts`) | `cfg_context_pre_locks` | `Mthread_core_rocq.api_cfg_locks_pre` (real pre/post `Mutex.id` lists from `ctx_before`/`ctx_after`) |
<!-- END GENERATED: hooks-6 -->

### 3B. Audited Structural OCaml Glue Fixes (`24` Defects, Theorem-Guided)

The following `24` defects reside in Frama-C-specific stateful data structures, AST pattern matching, functor wiring, or exception boundaries. Each fix implements the exact invariant proved in the corresponding Rocq `NegativeWitnesses.v` theorem directly in minimal OCaml without wrapping it in a constant probe:

<!-- BEGIN GENERATED: hooks-7 (python tools/ledger/render_docs.py) -->
| Issue | Stage & Guiding Rocq Theorem(s) | Upstream File & Function | Audited Structural Fix Summary |
| :--- | :--- | :--- | :--- |
| `#49` | `builtins-mem-verified`: `refute_buggy_memset_imprecise_extra_oob_bottom`, `fixed_memset_imprecise_extra_oob_bottom_satisfies_spec` | `domains/cvalue/builtins_memory.ml` (`frama_c_memset_imprecise`) | Guard post-write tail return with `Cvalue.Model.is_reachable state'` instead of discarding reachable `state'` when out-of-bounds sub-ranges collapse to bottom. |
| `#55` | `builtins-mem-verified`: `refute_buggy_realloc_imprecise_loses_data`, `fixed_realloc_imprecise_loses_data_satisfies_spec` | `domains/cvalue/builtins_malloc.ml` (`realloc_imprecise_weakest`) | Copy existing source bases into the fresh imprecise allocation whenever `not (Base.Hptset.is_empty bases)` instead of unconditionally leaving the new base uninitialized. |
| `#68` | `partitioning-verified`: `refute_buggy_hierarchical_convergence_stale_index`, `fixed_hierarchical_convergence_stale_index_satisfies_spec` | `partitioning/trace_partitioning.ml` (`reset_store`), `engine/iterator.ml` (`iterate_element`) | Clear `s.store_index <- Index.empty ()` alongside `s.store_partition <- Partition.empty` on hierarchical reset, and skip resetting a sub-component when `has_incoming` is false. |
| `#69` | `partitioning-verified`: `refute_buggy_skip_annot_loop_head_never_widens`, `fixed_skip_annot_loop_head_never_widens_satisfies_spec` | `partitioning/partitioning_parameters.ml` (`flow_actions_v`) | Preserve rationing (`has_loop_annot` / `Eva_automata.is_wto_head vertex`) on `Skip` annotations placed at WTO loop heads so loop widening cannot be bypassed. |
| `#70` | `partitioning-verified`: `refute_buggy_find_next_branches_cycle_diverge`, `fixed_find_next_branches_cycle_diverge_satisfies_spec` | `partitioning/partitioning_parameters.ml` (`find_next_branches`) | Track visited `(stmt.sid, label)` keys via `List.mem key visited` during CFG traversal so cyclic `goto` loops terminate cleanly. |
| `#71` | `partitioning-verified`: `refute_buggy_widen_hint_non_c_lval_crash`, `fixed_widen_hint_non_c_lval_crash_satisfies_spec` | `utils/widen_hints_ext.ml` (`widen_hint_terms_of_terms`) | Catch `Logic_to_c.No_conversion` and drop non-C ACSL widen hints (`None`) instead of crashing with an uncaught exception. |
| `#72` | `traces-verified`: `fixed_traces_base_is_included_drops_branch_satisfies_spec` | `domains/traces_domain.ml` (`Loops.is_included`) | Check edge inclusion across all outgoing edges of each matched node rather than returning early on the first branch. |
| `#73` | `traces-verified`: `fixed_traces_is_included_top_false_satisfies_spec` | `domains/traces_domain.ml` (`Traces.is_included`) | Handle `Top` on the right-hand side (`_, Top -> true`) and left-hand side (`Top, _ -> false`) explicitly in `Traces.is_included`. |
| `#74` | `traces-verified`: `fixed_traces_unroll_open_join_corrupts_trace_satisfies_spec` | `domains/traces_domain.ml` (`Loops.is_included`, `join_loops`) | Require `Graph.epsilon_path s2 c2 g2` for `UnrollLoop <= OpenLoop` and preserve unrolled loop entry via `join_path ~all_edges_ever_created g s c` when joining `OpenLoop` and `UnrollLoop` (matching `TracesGraph.v`). |
| `#75` | `traces-verified`: `fixed_traces_join_not_same_origin_crash_satisfies_spec` | `domains/traces_domain.ml` (`Traces.join`) | Merge distinct trace origins by introducing a fresh common root node instead of calling `Self.fatal "not same origin"`. |
| `#77` | `traces-verified`: `fixed_traces_rec_call_scope_shadowing_satisfies_spec` | `domains/traces_domain.ml` (`D.start_call`) | Memoize per-formal temporary variables (`arg_temp_for`) and bind argument values before entering recursive callees so caller bindings are not shadowed. |
| `#78` | `traces-verified`: `fixed_traces_copy_edges_empty_exit_not_found_satisfies_spec` | `domains/traces_domain.ml` (`Traces.copy_edges`) | Bind the loop start node explicitly in the copied-node map before traversing outgoing edges so empty-exit loops never raise `Not_found`. |
| `#79` | `traces-verified`: `fixed_traces_top_loop_ops_crash_satisfies_spec`, `fixed_traces_top_loop_ops_crash_enter_loop_satisfies_spec` | `domains/traces_domain.ml` (`widen`, `enter_loop`, `incr_loop_counter`, `leave_loop`) | Preserve `Top` soundly across all loop-state transfer operations instead of aborting on `Top` or unexpected loop stacks. |
| `#83` | `logic-eval-verified`: `fixed_nexists_positive_reduce_satisfies_spec` | `legacy/eval_terms.ml` (`reduce_by_predicate` on `false, Pexists`) | Keep the negated predicate untouched when reducing `false, Pexists` (do not invert inner polarity into an unsound positive reduction). |
| `#87` | `logic-eval-verified`: `fixed_bool_cast_noop_satisfies_spec` | `legacy/eval_terms.ml` (`is_noop_cast`, `pass_logic_cast`) | Exclude `_Bool` target types from `is_noop_cast` so nonzero integers normalize to `{0, 1}` rather than passing through unchanged. |
| `#88` | `logic-eval-verified`: `fixed_block_length_etype_crash_satisfies_spec` | `legacy/eval_terms.ml` (`Tblock_length`) | Use `Linteger` (unbounded mathematical integer) instead of `Ctype` as the `etype` of `\block_length`, preventing `Ctype` projection crashes. |
| `#90` | `logic-eval-verified`: `fixed_integer_var_real_narrow_crash_satisfies_spec` | `legacy/eval_terms.ml` (`eval_term_as_exact_locs` on `TCast (true, Lreal, _)`) | Stop narrowing integer logic variables through `Lreal` casts so float intervals are never narrowed directly into integer `Ival`s. |
| `#94` | `logic-eval-verified`: `fixed_comprehension_under_separated_satisfies_spec` | `legacy/eval_terms.ml` (`Tcomprehension`) | Return `eunder = Cvalue.V.bottom` and `empty = true` for `Tcomprehension` sets whose predicate may filter out all elements. |
| `#95` | `mthread-verified`: `fixed_weak_update_strong_lock_suspend_satisfies_spec` | `domains/mthread/mt_register.ml` (`Make.update`) | Perform a weak join with the existing abstract register entry when updating lock/suspension registers on weak or multi-target bases. |
| `#96` | `mthread-verified`: `fixed_unlock_error_keeps_locked_satisfies_spec` | `domains/mthread/mt_domain.ml` (`finalize_call`), `mthread/mt_analysis_hooks.ml` (`aux_mutex`) | Reset/weaken mutex state to `MaybeLocked` (top) upon unlock error or imprecise mutex target instead of keeping the mutex strongly locked. |
| `#100` | `mthread-verified`: `fixed_local_stack_ptr_shared_ignored_satisfies_spec` | `utils/eva_ext_mthread.ml` (`keep_shared_base`), `engine/concurrency/interferences.ml`, `mthread/{mt_shared_vars,mt_interferences,mt_memory}.ml` | Keep address-taken local stack bases (`not (Base.is_null b \|\| Base.is_function b \|\| Base.is_read_only b)`) in shared-memory interference tracking instead of filtering out all non-global bases. |
| `#101` | `mthread-verified`: `fixed_unlock_missing_domain_interference_injection_satisfies_spec` | `engine/engine_sig.ml`, `engine/concurrency/interferences.ml`, `engine/transfer_stmt.ml` | Inject concurrent interferences across all active Eva domains (not only Cvalue) upon mutex unlock and thread synchronization points. |
| `#103` | `mthread-verified`: `fixed_imprecise_thread_create_start_ignored_satisfies_spec` | `mthread/mt_analysis_hooks.ml` (`hook_thread_creation`, `hook_thread_start_suspend`) | Propagate thread creation/start/suspend effects across every possible target thread when the thread-ID expression evaluates to an imprecise set. |
| `#124` | `logic-eval-ext-verified`: `refute_buggy_use_spec_post_valid_without_hyps`, `fixed_use_spec_post_valid_without_hyps_satisfies_spec` | `engine/transfer_logic.ml` (`emit_postcond_status`) | Do not emit `Valid` without hypotheses for `use-spec` postconditions when callee behavior assumptions are unverified. |
<!-- END GENERATED: hooks-7 -->

## 4. Residual Unverified Adapter Trust Assumptions & Probe Notes

- **Identifier interning and Frama-C AST/value marshaling.** Each `Eva_ext_*` hook in Section 3A translates Frama-C `Base.t`, `Ival.t`, `Fval.t`, `Q.t`, `Cvalue.V.t`, `Memory_zone.t`, and `Cil_types.typ` values into the corresponding extracted core's algebraic types and translates the core's answer back into Frama-C values. No hook uses `Obj.magic`, `assert false`, or physical-equality shortcuts on unverified structures.
- **Project-cleared replication state (`Eva_ext_mthread`).** One `Hashtbl.t` (`replicated_threads`) records thread IDs spawned more than once within an Mthread analysis and is cleared inside `Interferences.reset ()` between analyses. It is adapter bookkeeping metadata (identifying `MReplicated` vs `MUnique` for `Mthread_core_rocq.api_can_thread_interfere` and `api_compute_shared_bases`), not an abstract domain lattice.
- **Live witness structure for `#81` (`traces_probe_81.ml` / `traces_probe_81_patched.ml`).** In vanilla `traces_domain.ml`, every `add_trans` and `join_path` allocates strictly monotonically increasing `Node.next ()` IDs (`src < dst`); only `copy_edges` (invoked inside `leave_loop`) emits a backward epsilon edge `u -> v` with `u > v` (specifically `83 -> 80` on [`./reproducers/traces/bug_81_backward_epsilon.c`](./reproducers/traces/bug_81_backward_epsilon.c)), and `leave_loop` immediately appends a higher-ID exit node `w > u > v`. Because vanilla `traces_domain.mli` does not expose `Graph.epsilon_path`, the native probe ([`./reproducers/traces/traces_probe_81.ml`](./reproducers/traces/traces_probe_81.ml)) records the live backward join edge (`BACK_JOINS=1`, `83 -> 80`) produced by vanilla Eva (whose internal `epsilon_path` rejects all `current > stop` edges by construction, refuted formally by `Traces_core` theorem `fixed_traces_backward_epsilon_path_satisfies_spec`), while the patched probe ([`./reproducers/traces/traces_probe_81_patched.ml`](./reproducers/traces/traces_probe_81_patched.ml)) invokes the exposed live `TD.Graph.epsilon_path src e.TD.edge_dst g` (routed through `Eva_ext_traces.epsilon_path` -> `Traces_core_rocq.api_graph_epsilon_path`) on that exact live backward edge (`BACK_JOINS=1 EPS_OK=1 EPS_FAIL=0`).

## 5. Recommendations for `eva_plugins/` TCB Glue Reductions (Read-Only Audit)

Per workspace ownership boundaries, `dropin-integration/eva_plugins/` was inspected read-only and **not** edited on this branch. Three concrete follow-up reductions are recommended for a dedicated `eva_plugins/` pass:

1. **Migrate `verified_bitwise.ml` (`1,050` LoC) and `verified_multidim.ml` (`998` LoC) onto `Dropin_bridge` + Stage C `HptmapVerified`.** Six of the eight Eva plugin adapters already share [`../eva_plugins/common/dropin_bridge.ml`](../eva_plugins/common/dropin_bridge.ml) (`426` LoC) and weak hash-consed `Hptmap_core` trees. `verified_bitwise` and `verified_multidim` still maintain local copies of base interning and `Ival`/`Fval`/`Cvalue.V`/`Locations` marshaling; unifying them onto `Dropin_bridge` is estimated to remove ~300--450 LoC of duplicated OCaml glue and bring `8/8` Eva plugins onto `Hptmap_core`.
2. **Shrink `verified_taint.ml` (`1,014` LoC) by moving ACSL predicate dispatch and auto-taint classification into `Taint_core`.** Lines 450--544 (auto-taint libc function/format classification) and lines 778--1014 (ACSL `interpret_taint_logic` predicate/extension walking, plus the mutable `lhs_indirect` reference bridging the ACSL hook to `logic_assign`) account for ~330 LoC of unverified glue that can be pushed into Rocq-verified dispatch helpers inside `taint-verified`.
3. **Shrink `verified_symbolic_locs.ml` (`744` LoC) using the `EqCexp.v` Rocq expression-encoding pattern.** `verified_equality.ml` dropped from `928` LoC to `515` LoC after moving C-expression translation and dependency extraction into `EqCexp.v`; applying the same verified C-expression encoder to `symbolic-locs-verified` would eliminate ~200 LoC of unverified AST-to-core translation and ad-hoc positive base interning.
