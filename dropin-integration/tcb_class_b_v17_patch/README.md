# Drop-In Layer 22 (`tcb_class_b_v17_patch`)

This layer closes Class B native fallback branches across 10 Frama-C kernel, WP, and Eva files by routing them directly to proved Rocq operations in [hptmap-verified](../../hptmap-verified/README.md), [wp-qed-verified](../../wp-qed-verified/README.md), [eva-gap-verified](../../eva-gap-verified/README.md), [cvalue-verified](../../cvalue-verified/README.md), and [ival-verified](../../ival-verified/README.md).

## Sub-patches (10 Closed Files)

- [kernel_hptmap_v17.patch](./patches/kernel_hptmap_v17.patch) (2 files):
  - `src/kernel/services/abstract_interp/ival.ml`: routes `cardinal`, `intersects` (via `Cvalue_core_rocq.api_ival_intersects_v2`), `backward_mult_int_left`, and `extract_bits` directly to verified Rocq operations.
  - `src/lib/utils/hptmap.ml`: routes `may_hold`, `find_prefix`, and `pretty_prefix` (via `Hptmap_core_rocq.pt_prefix_to_list`) directly to verified Patricia tree operations.
- [wp_qed_v17.patch](./patches/wp_qed_v17.patch) (3 files):
  - `plugins/wp/src/Cint.ml`: routes `smp_cmp_with_lsl` and `smp_bitk_positive` through unified `Wp_qed_core_rocq.api_smp_cmp_with_lsl_dispatch` and `api_smp_bitk_dispatch` (calling `api_smp_bitk_power2` directly for power-of-two cases).
  - `plugins/wp/src/Cmath.ml`: routes `builtin_pow` rational exponent simplification through `Wp_qed_core_rocq.api_cmath_pow_simp_q`.
  - `plugins/wp/src/MemVar.ml`: routes `loc_compare` through `Wp_qed_core_rocq.api_memvar_loc_compare`.
- [eva_gap_v17.patch](./patches/eva_gap_v17.patch) (5 files):
  - `src/kernel/services/abstract_interp/addresses.ml`: routes `Bits.convert_absolute_addresses` through `Eva_gap_core_rocq.api_bits_convert_absolute`.
  - `plugins/eva/src/engine/transfer_logic.ml`: routes `emit_postcond_status` leaf/spec status selection through `Eva_gap_core_rocq.api_glue_fix_124_v2`.
  - `plugins/eva/src/legacy/eval_terms.ml`: routes `is_noop_cast`, `pass_logic_cast`, and `cast_to_bool` through `Eva_gap_core_rocq.api_glue_fix_87_v2` and `api_glue_fix_87_norm_bool_v2`.
  - `plugins/eva/src/partitioning/partitioning_parameters.ml`: routes `flow_actions_v` rationing mode selection through `Eva_gap_core_rocq.api_glue_fix_69_v2`.
  - `plugins/eva/src/values/non_integer_arithmetic/IEEE754.ml`: routes `constant` evaluation through `Eva_gap_core_rocq.api_numerors_eval_constant`.

## Deferred Eva Class B Sites (Not Patched in v17)

The following 4 Eva files remain intentionally deferred rather than patched in `tcb_class_b_v17_patch`, because closing their native logic honestly requires richer Rocq models of Frama-C's live domain and mthread state rather than thin wrapper shims:

- `plugins/eva/src/domains/cvalue/builtins_malloc.ml` (`realloc_imprecise_weakest`)
- `plugins/eva/src/domains/inout_domain.ml` (`effects_assign`)
- `plugins/eva/src/engine/recursion.ml` (`check_spec`)
- `plugins/eva/src/mthread/mt_analysis_hooks.ml` (`hook_thread_creation`, `hook_thread_start_suspend`, `pthread_join` return handling, `hook_trylock_mutex`)

## Modeling Notes

- In `Eva_gap_core_rocq.api_glue_fix_87_v2` (`plugins/eva/src/legacy/eval_terms.ml`), the identity logic-type pairs `(LSKLInt, LSKLInt)` and `(LSKLReal, LSKLReal)` return `true` (casting `integer` to `integer` or `real` to `real` is a no-op). In `is_noop_cast`, both `src` and `dst` are C scalar types so `LSKLInt`/`LSKLReal` are unreachable there; in `pass_logic_cast`, `Linteger -> Linteger` and `Lreal -> Lreal` are treated as no-ops consistent with ACSL logic typing.
