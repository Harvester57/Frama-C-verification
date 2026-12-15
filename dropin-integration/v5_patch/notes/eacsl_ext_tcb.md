# Per-Core TCB Audit: `EacslExt_core` (`#254`--`#281`)

This note audits the live Frama-C wiring of [`../../../eacsl-ext-verified/README.md`](../../../eacsl-ext-verified/README.md) (`146` proved statements: `131` Theorems + `15` Lemmas, `0` `Admitted`, `0` custom axioms) inside [`../patches/eacsl_ocaml.patch`](../patches/eacsl_ocaml.patch) and [`../patches/eacsl_runtime.patch`](../patches/eacsl_runtime.patch).

## 1. OCaml Call-Site Routing (`patches/eacsl_ocaml.patch`)

All 20 OCaml defects (`#255`--`#272`, `#278`, `#279`) were routed through `Frama_c_verified_v5_cores.Eacsl_ext_core_rocq` when this layer was built (`41` distinct Rocq symbols across `plugins/e-acsl/src/`). Since then the dummy-glue call sites that `ledger/wiring_audit.json` flags have been removed from the patch: each row lists the symbols the patch still uses, and a row whose symbols were all removed reads "none: fix informed by a verified model".

| Issue(s) | Upstream file(s) | Routed `Eacsl_ext_core_rocq` symbol(s) |
| :--- | :--- | :--- |
| `#255`, `#256`, `#257` | `analyses/labels.ml`, `libraries/analyses_datatype.ml`, `code_generator/translate_ats.ml`, `env.ml` | none: fix informed by a verified model |
| `#258`, `#259` | `analyses/exit_points.ml`, `code_generator/injector.ml` | none: fix informed by a verified model |
| `#260`, `#261`, `#262` | `code_generator/logic_functions.ml`, `analyses/inductive.ml`, `code_generator/inductive.ml` | none: fix informed by a verified model |
| `#263`, `#264`, `#265` | `analyses/logic_normalizer.ml`, `code_generator/logic_array.ml`, `interlang/interlang.ml`, `interlang/interlang_gen.ml` | `array_cmp_plan_verified` |
| `#266`, `#267`, `#268`, `#269` | `analyses/memory_tracking.ml`, `code_generator/global_observer.ml`, `analyses/rte_analysis.ml` | `back_iter`, `rot_edges`, `mtrack_seed_contract_verified` |
| `#270`, `#271`, `#272` | `code_generator/temporal.ml`, `code_generator/env.{ml,mli}` | none: fix informed by a verified model |
| `#278`, `#279` | `code_generator/libc.ml`, `analyses/memory_tracking.ml`, `libraries/functions.ml` | none: fix informed by a verified model |

## 2. C Runtime 1-to-1 Theorem Correspondence (`patches/eacsl_runtime.patch`)

All 10 C runtime defects (`#254`, `#273`--`#281`) under `plugins/e-acsl/share/e-acsl/` are audited in 1-to-1 correspondence with the proved `refute_buggy_*` / `fixed_*_satisfies_spec` theorem pairs in [`../../../eacsl-ext-verified/rocq/NegativeWitnesses.v`](../../../eacsl-ext-verified/rocq/NegativeWitnesses.v):

| Issue | Runtime file(s) | Fix summary | Rocq theorem correspondence |
| :--- | :--- | :--- | :--- |
| `#254` | `instrumentation_model/e_acsl_contract.c` | Loop over all `count` behaviors in `eacsl_contract_partial_count` (removing `i < 2` cap) | `refute_buggy_contract_partial_count`, `fixed_contract_partial_count_satisfies_spec` |
| `#273` | `observation_model/segment_model/e_acsl_segment_observation_model.c`, `bittree_model/e_acsl_bittree_observation_model.c` | Reject safe-location pointers in `eacsl_freeable` (never heap-freeable) | `refute_buggy_freeable_safeloc`, `fixed_freeable_safeloc_satisfies_spec` |
| `#274` | `observation_model/internals/e_acsl_patricia_trie.c` | Zero-initialize `pt_leaf_t res = {0}` in `pt_lookup` before tree search | `refute_buggy_patricia_lookup_uninit`, `fixed_patricia_lookup_uninit_satisfies_spec` |
| `#275` | `observation_model/bittree_model/e_acsl_bittree_observation_model.c` | Enforce `[addr, addr + size)` containment within `tmp->ptr .. tmp->ptr + tmp->size` in bittree `eacsl_initialized` | `refute_buggy_bittree_init_no_bounds`, `fixed_bittree_init_no_bounds_satisfies_spec` |
| `#276` | `observation_model/bittree_model/e_acsl_bittree_observation_model.c` | Register and query safe locations in bittree model matching segment model | `refute_buggy_bittree_safeloc_missing`, `fixed_bittree_safeloc_missing_satisfies_spec` |
| `#277` | `observation_model/e_acsl_observation_model.c` | Enforce object-pointer validity/bounds in `eacsl_valid` / `eacsl_object_pointer` | `refute_buggy_object_pointer_spec`, `fixed_object_pointer_spec_satisfies_spec` |
| `#278` | `observation_model/segment_model/e_acsl_segment_observation_model.c`, `bittree_model/e_acsl_bittree_observation_model.c`, `e_acsl_observation_model.h` | Add `eacsl_copy_initialization(dest, src, n)` propagating per-byte init shadow bits from `src` to `dest` on `memcpy`/`memmove` | `refute_buggy_libc_memcpy_init`, `fixed_libc_memcpy_init_satisfies_spec` |
| `#279` | `observation_model/e_acsl_observation_model.h`, `libc_replacements/e_acsl_string.c` | Add `eacsl_builtin_strnlen` bounded NUL scan so `strncat` does not read past `n` bytes on non-NUL-terminated buffers | `refute_buggy_libc_strncat_non_nul`, `fixed_libc_strncat_non_nul_satisfies_spec` |
| `#280` | `libc_replacements/e_acsl_stdio.c` | Parse `'0'` flag in format-string positional-argument scanner without corrupting `argno` | `refute_buggy_stdio_zero_flag_argno`, `fixed_stdio_zero_flag_argno_satisfies_spec` |
| `#281` | `libc_replacements/e_acsl_string.c` | Allow overlapping source/destination buffers in `eacsl_builtin_memcmp` per C99 7.21.4.1 | `refute_buggy_string_memcmp_overlap`, `fixed_string_memcmp_overlap_satisfies_spec` |

## 3. TCB Boundaries

- Thin OCaml adapters marshal Frama-C AST/CFG/label/interval structures into `Eacsl_ext_core_rocq` calls.
- `env.ml` preserves upstream LIFO ordering for default `add_stmt` calls and adds an optional `~append:true` parameter used strictly by `temporal.ml` (`#271`) so temporal post-statements execute after `store_block`.
- For `#261`, rejecting integer-division inversion in `analyses/inductive.ml` causes unsupported division-inversion inductive predicates (such as `power2`) to emit an explicit warning and ignore the annotation rather than generating an unsound check.
