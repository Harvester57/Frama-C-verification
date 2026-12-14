# Trusted Computing Base Audit: `eva_gap_v9_patch` (Stage 50 `EvaGap_core` + 24/24 Section 3B Glue Upgrades)

This audit documents the unverified OCaml glue and patch boundary connecting Stage 50 [`EvaGap_core`](../../eva-gap-verified/README.md) into Frama-C `35.0~~dev` (`438c6df4c2`) as Layer v9b additively on top of the 11-layer 46-core stack (`kernel_patch` + `engine_patch` + `non_eva_patch` + `v4_patch` + `v5_patch` + `hptmap_kernel_patch` + `v6_patch` + [`../eva_ext_patch/README.md`](../eva_ext_patch/README.md) + [`../eva_core_v7_patch/README.md`](../eva_core_v7_patch/README.md) + [`../wp_full_v8_patch/README.md`](../wp_full_v8_patch/README.md) + [`../cil_acsl_full_v8_patch/README.md`](../cil_acsl_full_v8_patch/README.md)) to produce a single **47-core** unified Frama-C binary.

## 1. Read-Only Extracted Core & Hygiene

[`./apply_eva_gap_v9_patch.sh`](./apply_eva_gap_v9_patch.sh) copies `eva_gap_core_rocq.ml{,i}` read-only from [`../../eva-gap-verified/rocq/extracted/`](../../eva-gap-verified/rocq/extracted/) and `zarith_shim.ml` read-only from [`../../fval-verified/rocq/zarith_shim.ml`](../../fval-verified/rocq/zarith_shim.ml) into `src/verified_eva_gap_cores/` (public library `frama-c.verified_eva_gap_cores`, `(libraries zarith)` defined by [`./verified_eva_gap_cores.dune`](./verified_eva_gap_cores.dune)). Zero extracted `.ml`/`.mli` files are vendored inside `dropin-integration/eva_gap_v9_patch/` or hand-edited.

| Core | Stage Directory | Extracted Module | `.ml` LoC | `.mli` LoC | `Obj.magic` | `assert false` | `==` | Mutable refs |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `EvaGap_core` | [`../../eva-gap-verified/README.md`](../../eva-gap-verified/README.md) | `Eva_gap_core_rocq` | 6,202 | 1,540 | 0 | 0 | 0 | 0 |

Shared shim: `zarith_shim.ml` (byte-identical to [`../../fval-verified/rocq/zarith_shim.ml`](../../fval-verified/rocq/zarith_shim.ml)). `Eva_gap_core_rocq` does not use `Float_shim` or C stubs, and re-exporting `(re_export frama-c.verified_eva_gap_cores)` from `frama-c.fclib` in `src/lib/dune` makes `Frama_c_verified_eva_gap_cores.Eva_gap_core_rocq` directly available in `fclib`/`rational.ml`, `kernel_base`/`abstract_interp`, `frama-c.kernel`, `frama-c-eva.core`, and `frama-c-eva.numerors.core` with zero circular dependencies and zero duplicate C stubs.

## 2. Upstream Patch Surface & Composition Disjointness

All `29` modified files reside strictly within `src/lib/dune`, `src/lib/arithmetic/`, `src/kernel/services/abstract_interp/`, `plugins/eva/share/eva/`, and `plugins/eva/src/`. Zero files in `plugins/wp/`, `plugins/region/`, or `src/lib/qed/` are touched (100% disjoint from `wp_gap_v9_patch`). The `7` sub-patches are 100% pairwise file-disjoint:

1. [`./patches/lib_reexport.patch`](./patches/lib_reexport.patch) (`1` file): `src/lib/dune` (additive `(re_export frama-c.verified_eva_gap_cores)` with order-independent fallback in [`./apply_eva_gap_v9_patch.sh`](./apply_eva_gap_v9_patch.sh)).
2. [`./patches/rational_numerors.patch`](./patches/rational_numerors.patch) (`2` files): `src/lib/arithmetic/rational.ml`, `plugins/eva/src/values/non_integer_arithmetic/IEEE754.ml`.
3. [`./patches/abstract_interp.patch`](./patches/abstract_interp.patch) (`3` files): `src/kernel/services/abstract_interp/{base,addresses,int_set}.ml`.
4. [`./patches/eva_domains_engine.patch`](./patches/eva_domains_engine.patch) (`4` files): `plugins/eva/src/engine/recursion.ml`, `plugins/eva/src/domains/{inout_domain,simple_memory,domain_mode}.ml`.
5. [`./patches/mthread_v9.patch`](./patches/mthread_v9.patch) (`10` files): `plugins/eva/share/eva/{mthread.h,mthread_pthread.c}`, `plugins/eva/src/mthread/{mt_analysis_hooks.mli,mt_analysis_hooks.ml,mt_main.ml,mt_analysis_fixpoint.ml}`, `plugins/eva/src/domains/mthread/{mt_register,mt_domain}.ml`, `plugins/eva/src/utils/eva_ext_mthread.ml`, `plugins/eva/src/engine/transfer_stmt.ml`.
6. [`./patches/glue_builtins_part.patch`](./patches/glue_builtins_part.patch) (`6` files): `plugins/eva/src/domains/cvalue/{builtins_memory,builtins_malloc}.ml`, `plugins/eva/src/engine/iterator.ml`, `plugins/eva/src/partitioning/{trace_partitioning,partitioning_parameters}.ml`, `plugins/eva/src/utils/widen_hints_ext.ml`.
7. [`./patches/glue_traces_logic.patch`](./patches/glue_traces_logic.patch) (`3` files): `plugins/eva/src/domains/traces_domain.ml`, `plugins/eva/src/legacy/eval_terms.ml`, `plugins/eva/src/engine/transfer_logic.ml`.

## 3. Live-Data Rocq Hook Traceability Matrix

Every patched site routes live Frama-C AST, type, value, memory-zone, graph, thread, mutex, or string-literal inputs into `Frama_c_verified_eva_gap_cores.Eva_gap_core_rocq` and consumes the extracted Rocq return value directly to drive Frama-C behavior. Across all `7` sub-patches there are **zero** `unit -> bool` constant probes, **zero** hardcoded dummy-witness probes, **zero** `ignore` calls on Rocq outputs, and **zero** dead-coded branches.

### 3A. Stage 50 Live Defects (`10/10`: `#430`--`#439`)

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Defect | Issue | Upstream File & Function | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :---: | :--- | :--- |
| `EG-1` | `#430` | `src/kernel/services/abstract_interp/base.ml` (`alignof`) | `Eva_gap_core_rocq.api_base_alignof_abs` (live `Absolute { start }` bit offset converted to byte alignment) |
| `EG-2` | `#431` | `src/kernel/services/abstract_interp/base.ml` (`final_empty_struct`) | `Eva_gap_core_rocq.api_final_empty_struct` (live `Cil_types.typ` lowered to `ctype_shape` handling nested structs and non-empty unions) |
| `EG-3` | `#432` | `src/kernel/services/abstract_interp/addresses.ml` (`Bits.convert_absolute_addresses`) | `Eva_gap_core_rocq.api_convert_abs_targets` (live `Base.absolute_addresses ()` ranges and `Null` offsets disambiguating adjacent ranges and removing covered `Null` offsets) |
| `EG-4` | `#433` | `src/kernel/services/abstract_interp/int_set.ml` (`complement_under`, `scale`) | `Eva_gap_core_rocq.api_int_set_complement_under` (live `[min..max]` bounds and sorted elements), `Eva_gap_core_rocq.api_int_set_scale` (live factor `f` and sorted element list with `f = 0` deduplication) |
| `EG-5` | `#434` | `plugins/eva/share/eva/mthread.h` (new `Frama_C_mutex_trylock`, `Frama_C_thread_join`), `plugins/eva/share/eva/mthread_pthread.c` (`pthread_mutex_trylock`, `pthread_join`), `plugins/eva/src/mthread/mt_analysis_hooks.ml` (new `hook_trylock_mutex`, `hook_thread_join`; `is_mthread_builtin`), `plugins/eva/src/mthread/mt_analysis_hooks.mli`, `plugins/eva/src/mthread/mt_main.ml` (`register_hooks`, `register_no_hooks`, `make_analysis_state`, new `wrap_multi_builtin`), `plugins/eva/src/mthread/mt_analysis_fixpoint.ml` (`post_thread_analysis`) | `Eva_gap_core_rocq.api_pthread_mutex_trylock` (live concurrency flag and `mutex_state` yielding `0`/`EBUSY=16`/`EINVAL=22` branches), `Eva_gap_core_rocq.api_pthread_join_ret` (live `Cvalue.V.t` thread return value round-tripped through `cval` preserving base pointers) |
| `EG-6` | `#435` | `plugins/eva/src/engine/recursion.ml` (`check_spec`) | `Eva_gap_core_rocq.api_recursion_check_spec` (live `has_assigns` flag and `ReqValid` status forcing `mark_unknown_requires` even without `assigns`) |
| `EG-7` | `#436` | `plugins/eva/src/domains/inout_domain.ml` (`Transfer.effects_assign`, `Domain.overwrite`) | `Eva_gap_core_rocq.api_inout_assign` (live `exact_outputs`, volatile flag, and base ID excluding volatile writes from `under_outputs`), `Eva_gap_core_rocq.api_inout_overwrite` (live `over_outputs`/`over_inputs`/`under_outputs`/`operational_inputs` base IDs preserving inputs across `overwrite`) |
| `EG-8` | `#437` | `plugins/eva/src/domains/simple_memory.ml` (`Make_Memory.remove`) | `Eva_gap_core_rocq.api_sm_remove` (live `SMRTop` / `SMRBases` target and sorted memory map returning `SMROk sm_top` instead of raising `Abstract_interp.Error_Top`) |
| `EG-9` | `#438` | `plugins/eva/src/domains/domain_mode.ml` (`Mode.pretty`) | `Eva_gap_core_rocq.api_domain_mode_pretty` (live `mode` permissions mapped to `DMDisabled`/`DMEnabled`/`DMRestricted`, eliminating `Datatype.undefined` assertion failure) |
| `EG-10` | `#439` | `src/lib/arithmetic/rational.ml` (`of_string`), `plugins/eva/src/values/non_integer_arithmetic/IEEE754.ml` (`constant`) | `Eva_gap_core_rocq.api_rational_of_string` (live parsed `RSLHex`/`RSLDec`/`RSLDecHugeExp`/`RSLDecTinyExp` literal handling `0x...p...` and `0e<huge>`), `Eva_gap_core_rocq.api_numerors_classify_str_bytes` and `api_numerors_rational_of_string_guard` (live ASCII bytes and finite `num_literal` guard in Numerors) |
<!-- END GENERATED: hooks-1 -->

### 3B. Upgrade of All 24 Section 3B Structural OCaml Glue Fixes (`24 -> 0` Residual Structural Glue)

All `24` structural OCaml glue fixes previously listed in [`../eva_ext_patch/TCB_AUDIT.md`](../eva_ext_patch/TCB_AUDIT.md) Section 3B are now upgraded additively so live Frama-C inputs flow directly through `Eva_gap_core_rocq.api_glue_fix_*`, reducing residual Section 3B structural glue in the composed stack from **`24` to `0`** while maintaining **`67/67`** `eva_ext_patch` defect and control checks passing:

<!-- BEGIN GENERATED: hooks-2 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Extracted Rocq Symbol(s) (Live Inputs) |
| :---: | :--- | :--- |
| `#49` | `plugins/eva/src/domains/cvalue/builtins_memory.ml` (`frama_c_memset_imprecise`) | `Eva_gap_core_rocq.api_glue_fix_49` (live reachability of base `state` and tail `state'`) |
| `#55` | `plugins/eva/src/domains/cvalue/builtins_malloc.ml` (`realloc_imprecise_weakest`) | `Eva_gap_core_rocq.api_glue_fix_55` (live source `Base.id` list and fresh allocation `Base.id`) |
| `#68` | `plugins/eva/src/engine/iterator.ml` (`iterate_element`), `plugins/eva/src/partitioning/trace_partitioning.ml` (`reset_store`) | `Eva_gap_core_rocq.api_glue_fix_68` (live `hierarchical_convergence && has_incoming`, component node count, and `Partition.size`) |
| `#69` | `plugins/eva/src/partitioning/partitioning_parameters.ml` (`flow_actions_v`) | `Eva_gap_core_rocq.api_glue_fix_69` (live `is_skip`, non-skip flag, and `Eva_automata.is_wto_head vertex`) |
| `#70` | `plugins/eva/src/partitioning/partitioning_parameters.ml` (`find_next_branches`) | `Eva_gap_core_rocq.api_glue_fix_70` (live visited `(vertex_key, sid)` list and current vertex key) |
| `#71` | `plugins/eva/src/utils/widen_hints_ext.ml` (`widen_hint_terms_of_terms`) | `Eva_gap_core_rocq.api_glue_fix_71` (live parsed `Some vid` / `None` hint option list) |
| `#72` | `plugins/eva/src/domains/traces_domain.ml` (`Loops.is_included` on `Base`) | `Eva_gap_core_rocq.api_glue_fix_72` (live outgoing `(src_id, dst_id)` edge lists of `g1` and `g2`) |
| `#73` | `plugins/eva/src/domains/traces_domain.ml` (`Traces.is_included`) | `Eva_gap_core_rocq.api_glue_fix_73` (live `l_top`, `r_top`, and `body_incl` booleans) |
| `#74` | `plugins/eva/src/domains/traces_domain.ml` (`Loops.is_included`, `join_loops`) | `Eva_gap_core_rocq.api_glue_fix_74` (live `epsilon_path` and inner inclusion), `Eva_gap_core_rocq.api_glue_fix_74_join` (live open-loop edges and `(s, c)` bridge pair) |
| `#75` | `plugins/eva/src/domains/traces_domain.ml` (`Traces.join`) | `Eva_gap_core_rocq.api_glue_fix_75` (live `c1.start`, `c2.start`, and next node ID) |
| `#77` | `plugins/eva/src/domains/traces_domain.ml` (`D.start_call`) | `Eva_gap_core_rocq.api_glue_fix_77` (live formal `vid` list and fresh base ID) |
| `#78` | `plugins/eva/src/domains/traces_domain.ml` (`Traces.copy_edges`) | `Eva_gap_core_rocq.api_glue_fix_78` (live loop start node ID `s` and current copied node ID) |
| `#79` | `plugins/eva/src/domains/traces_domain.ml` (`widen`, `enter_loop`, `incr_loop_counter`, `leave_loop`) | `Eva_gap_core_rocq.api_glue_fix_79` (live `is_top`, operation kind `0..3`, and loop stack depth) |
| `#83` | `plugins/eva/src/legacy/eval_terms.ml` (`reduce_by_predicate` on `Pforall`/`Pexists`) | `Eva_gap_core_rocq.api_glue_fix_83` (live `positive` polarity and `Pexists` constructor flag) |
| `#87` | `plugins/eva/src/legacy/eval_terms.ml` (`is_noop_cast`, `pass_logic_cast`, `cast_to_bool`) | `Eva_gap_core_rocq.api_glue_fix_87` (live `_Bool` target/source flags and range inclusion), `Eva_gap_core_rocq.api_glue_fix_87_norm_bool` (live `Z.t` integer values normalized to `{0, 1}`) |
| `#88` | `plugins/eva/src/legacy/eval_terms.ml` (`eval_term` on `Tblock_length`) | `Eva_gap_core_rocq.api_glue_fix_88` (live `Tblock_length` term node classification) |
| `#90` | `plugins/eva/src/legacy/eval_terms.ml` (`eval_term_as_exact_locs` on `TCast (true, Lreal, _)`) | `Eva_gap_core_rocq.api_glue_fix_90` (live `is_integral` source type and `Lreal` target type flags) |
| `#94` | `plugins/eva/src/legacy/eval_terms.ml` (`eval_term` on `Tcomprehension`) | `Eva_gap_core_rocq.api_glue_fix_94` (live `Option.is_some predicate` and `r.eunder` non-bottom flags) |
| `#95` | `plugins/eva/src/domains/mthread/mt_register.ml` (`Make.update`) | `Eva_gap_core_rocq.api_glue_fix_95` (live `List.length keys` target count driving weak vs strong bitmask) |
| `#96` | `plugins/eva/src/domains/mthread/mt_domain.ml` (`finalize_call`), `plugins/eva/src/mthread/mt_analysis_hooks.ml` (`aux_mutex`) | `Eva_gap_core_rocq.api_glue_fix_96` (live unlock-error / imprecise-unlock flags driving `MaybeLocked = 3`) |
| `#100` | `plugins/eva/src/utils/eva_ext_mthread.ml` (`keep_shared_base`) | `Eva_gap_core_rocq.api_glue_fix_100` (live `is_null`, `is_function`, `is_read_only`, and `is_local` base flags) |
| `#101` | `plugins/eva/src/engine/transfer_stmt.ml` (`Make.call`, its local `process_one_function`) | `Eva_gap_core_rocq.api_glue_fix_101` (live state index list and `Frama_C_mutex_unlock` sync-point flag) |
| `#103` | `plugins/eva/src/mthread/mt_analysis_hooks.ml` (`hook_thread_creation`, `hook_thread_start_suspend`) | `Eva_gap_core_rocq.api_glue_fix_103` (live candidate `kf` / thread ID lists for imprecise targets) |
| `#124` | `plugins/eva/src/engine/transfer_logic.ml` (`emit_postcond_status`) | `Eva_gap_core_rocq.api_glue_fix_124` (live `PostUseSpec` vs `PostBody` kind driving `ValidUnderHyps = 1` vs `Valid = 2`) |
<!-- END GENERATED: hooks-2 -->

## 4. Residual Unverified Adapter Trust Assumptions

- **AST/value marshaling between Frama-C and `Eva_gap_core_rocq`.** Each patched call site translates Frama-C `Cil_types.typ`, `Base.t`, `Ival.t`, `Cvalue.V.t`, `Memory_zone.t`, `Domain_mode.mode`, and numeric literal strings into `Eva_gap_core_rocq`'s algebraic types and translates the core's verified answer back into Frama-C values. All `Simple_memory` and `Inout_domain` key lists are sorted by `Z.compare` to uphold `Eva_gap_core_rocq`'s sorted-map invariants.
- **Per-analysis join bookkeeping (`mt_analysis_hooks.ml`, `#434`).** Two `Hashtbl.t` tables (`thread_return_values` and `thread_join_waiters`) are cleared inside `Mt_main.make_analysis_state` before every Mthread analysis; they record each thread's joined return `Cvalue.V.t` and trigger Mthread fixpoint recomputation of joining callers once a spawned thread completes its first pass. The returned `Cvalue.V.t` itself is round-tripped through `Eva_gap_core_rocq.api_pthread_join_ret`.
- **Huge-exponent guard in `rational.ml` (`#439`).** Decimal and hexadecimal exponents exceeding `100,000` (or overflowing OCaml `int`) are classified into `RSLDecHugeExp` / `RSLDecTinyExp` before entering `api_rational_of_string` so `Z.pow` cannot exhaust memory, while preserving exact `0` for zero mantissas (`0e<huge> -> 0`) and signed infinity for nonzero overflow exponents.
