# TCB Audit: Layer 19 (`s2_eva_domains_v14_patch`)

Additive Drop-In Layer 19 refactors higher-order call wrappers, unfactored result decoders, local exception scopes, and anonymous hook closures across the nine S2 Eva domain stages (`octagons-verified`, `bitwise-offsm-verified`, `inout-sign-verified`, `gauges-verified`, `gauges-term-verified`, `equality-verified`, `symbolic-locs-verified`, `taint-verified`, `multidim-glue-verified`), composed read-only on top of the 18-layer stack ([`../s1_abstract_interp_v13_patch/README.md`](../s1_abstract_interp_v13_patch/README.md)).

Final operation classes (`A1`, `A2`, `B`, `C`, `D`) are computed solely by [`../../tools/ledger/liveness.py`](../../tools/ledger/liveness.py) from fresh offline `wiring_audit.py fork` and `coverage_run.py` / `live_coverage.py` measurements after fork synchronization.

## 1. Provenance and Composition Guarantees

- **Zero vendored extracted code and zero `dune` edits**: Layer 19 adds no `src/verified_*_cores/` directory, no vendored `.ml`/`.mli` files, and no Rocq source changes. All nine extracted cores remain linked read-only by earlier layers:
  - [`../../octagons-verified/rocq/extracted/octagons_core_rocq.ml`](../../octagons-verified/rocq/extracted/octagons_core_rocq.ml)
  - [`../../bitwise-offsm-verified/rocq/extracted/bitwise_offsm_rocq.ml`](../../bitwise-offsm-verified/rocq/extracted/bitwise_offsm_rocq.ml)
  - [`../../inout-sign-verified/rocq/extracted/inout_sign_core_rocq.ml`](../../inout-sign-verified/rocq/extracted/inout_sign_core_rocq.ml)
  - [`../../gauges-verified/rocq/extracted/gauges_core_rocq.ml`](../../gauges-verified/rocq/extracted/gauges_core_rocq.ml)
  - [`../../gauges-term-verified/rocq/extracted/gauges_term_core_rocq.ml`](../../gauges-term-verified/rocq/extracted/gauges_term_core_rocq.ml)
  - [`../../equality-verified/rocq/extracted/equality_core_rocq.ml`](../../equality-verified/rocq/extracted/equality_core_rocq.ml)
  - [`../../symbolic-locs-verified/rocq/extracted/symbolic_locs_core_rocq.ml`](../../symbolic-locs-verified/rocq/extracted/symbolic_locs_core_rocq.ml)
  - [`../../taint-verified/rocq/extracted/taint_core_rocq.ml`](../../taint-verified/rocq/extracted/taint_core_rocq.ml)
  - [`../../multidim-glue-verified/rocq/extracted/multidim_glue_rocq.ml`](../../multidim-glue-verified/rocq/extracted/multidim_glue_rocq.ml)
- **Zero audit weakening**: [`../../tools/ledger/wiring_audit.ml`](../../tools/ledger/wiring_audit.ml) and [`../../tools/ledger/liveness.py`](../../tools/ledger/liveness.py) are untouched.
- **Pairwise-disjoint upstream patch partition**: The two unified diffs under [`./patches/`](./patches/) strictly partition three fork OCaml files, verified by [`./s2_eva_domains_v14_report.py`](./s2_eva_domains_v14_report.py) (`check-composition`) and [`../tests/test_s2_eva_domains_v14_patch.py`](../tests/test_s2_eva_domains_v14_patch.py).
- **Additive adapter overlay**: [`./patches/verified_taint_overlay_v14.patch`](./patches/verified_taint_overlay_v14.patch) applies cleanly to `plugins/verified_eva_domains/src/verified_taint.ml` immediately after read-only Layer 2 [`../engine_patch/verified-taint-overlay.patch`](../engine_patch/verified-taint-overlay.patch), keeping Layer 2 strictly unchanged.
- **Zero banned constructs**: `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs across all nine extracted cores; `0` ignored core calls, `0` `Obj.magic`, `0` `assert false`, and `0` `dummy` identifiers on added patch lines and refactored Eva adapters.

## 2. Sub-Patch Partition and Refactored Components

### Upstream Fork Sub-Patches

| Sub-Patch | Target Fork Files | Core(s) | Refactored Operations |
|---|---|---|---|
| [`offsm_inout_v14.patch`](./patches/offsm_inout_v14.patch) | `plugins/eva/src/values/offsm_value.ml`, `plugins/eva/src/domains/inout_domain.ml` | `Bitwise_offsm_rocq`, `Inout_sign_core_rocq` | Factors `is_bw_vou_isotropic` (`vou_is_isotropic`), `decode_bit` (`api_ov_read_bit`), `decode_signed_default` (`api_ov_inject`), `offsm_range_to_bw` (`mk_norm_slice`), `bw_om_size` and `checked_aligned_size` (`ov_map2`, `om_size`); factors `add_itv_pair` (`insert_itv`) and `enc_finite_intervals` (`itv_of_list`) in `inout_domain.ml` |
| [`taint_hooks_v14.patch`](./patches/taint_hooks_v14.patch) | `plugins/eva/src/utils/engine_taint_hooks.ml` | `Taint_core_rocq` | Factors top-level `filter_bases_by_ids` so `extend_bases` passes `Core.api_memexec_extend_bases` directly into `filter_bases_by_ids` |

### Additive Adapter Overlay and Refactored Eva Domain Adapters

| Component | Core(s) | Refactored Adapter Helpers |
|---|---|---|
| [`../eva_plugins/verified_octagon/verified_octagon.ml`](../eva_plugins/verified_octagon/verified_octagon.ml) | `Octagons_core_rocq` | Factors pure decoders and top-level helpers (`ov_of_or_bottom`, `ov_of_int_bounds`, `ov_add_byte_offset`, `ov_add_scaled_offset`, `omz_of_entries`, `pset_of_bases_uncached`, `base_set_of_pset`, `is_non_top_ov`, `reduce_diamond`, `related_diamonds`, `decode_oct_eval`, `eval_oct_cexp`, `project_ov_of_ctyp`, `cexp_var_kind`, `set_lval_interval`, `add_oct_constraint`, `apply_oct_constraints`, `add_binop_octagons`) and tightens `Cil.SizeOfError` handling around CIL metadata lookups |
| [`../eva_plugins/verified_bitwise/verified_bitwise.ml`](../eva_plugins/verified_bitwise/verified_bitwise.ml) | `Bitwise_offsm_rocq` | Eta-expands `Verified_Offsm.compare` (`bw_cmp_offsm_or_top`) and `Pset_hc.add` (`ps_add`), factors `fval_itv_to_core` (`flt32_of_bits`, `flt64_of_bits`), and lifts the five `Abstractions.Hooks.register` helpers (`reduced_unop_plan`, `reduced_binop_prep`, `reduced_binop_finish`, `reduced_rewrap_plan`, `reduced_cast_plan`) to top-level bindings |
| [`../eva_plugins/verified_gauges/verified_gauges.ml`](../eva_plugins/verified_gauges/verified_gauges.ml) | `Gauges_core_rocq` | Separates `Cvalue.V.find_lonely_key` `Not_found` handling from top-level `make_gval_checked` (`api_gauges_gv_make_checked`) and factors `state_loops_of` (`api_state_loops`) |
| [`../eva_plugins/verified_termination/verified_termination.ml`](../eva_plugins/verified_termination/verified_termination.ml) | `Gauges_term_core_rocq`, `Gauges_core_rocq` | Factors pure top-level helpers out of `unit`-returning observers and `run_termination_pass` (`gauges_state_loops`, `extract_iter_bound`, `extract_loop_bound`, `merge_term_bound`, `analyze_term_wto`, `classify_and_join_loop`, `join_verdict`, `verdict_bound`, `emit_loop_variant`, `eval_function_verdict`, `verdict_is_terminates`, `compute_wto_max_steps`) |
| [`../eva_plugins/verified_equality/verified_equality.ml`](../eva_plugins/verified_equality/verified_equality.ml) | `Equality_core_rocq` | Factors `hash_unop`, `hash_binop`, `zone_fast_eq`, `proj_cexp_opt` / `encode_cexp_core`, `proj_clval_opt` / `encode_clval_core`, `register_deps`, `equivalent_exps`, and `eqs_is_empty` |
| [`../eva_plugins/verified_symbolic_locs/verified_symbolic_locs.ml`](../eva_plugins/verified_symbolic_locs/verified_symbolic_locs.ml) | `Symbolic_locs_core_rocq` | Factors `aval_eq`, `zone_eq`, `hash_sym_expr`, `lower_cexp_tagged`, `sym_expr_eq`, `is_interesting_exp`, and `make_val_entry` |
| [`../eva_plugins/verified_taint/verified_taint.ml`](../eva_plugins/verified_taint/verified_taint.ml) + [`./patches/verified_taint_overlay_v14.patch`](./patches/verified_taint_overlay_v14.patch) | `Taint_core_rocq` | Factors `add_itv` (`insert_itv`), `tz_add_entry` (`api_tz_add_hc`), `join_auto_target` (`api_join_auto_target`), `acsl_taint_direct` (`api_mt_acsl_taint_hc`), `decode_taint_truth` / `eval_taint_pred` (`api_eval_taint_pred_hc`), `reduce_taint_pred` (`api_reduce_taint_pred_hc`), and `all_assumes_ints` (`api_mt_all_assumes` via the additive overlay) |
| [`../eva_plugins/verified_multidim/verified_multidim.ml`](../eva_plugins/verified_multidim/verified_multidim.ml) | `Multidim_glue_rocq` | Factors top-level `join_states_with_oracles` (`api_glue_cm_join_fast_hc`) out of the anonymous `Abstractions.Hooks.register` join hook |

## 3. Explicit Remaining Scope Boundaries (Unverified TCB Surface)

1. **Zero Tier 3 operations left in Class B**: All 74 S2 Class B operations triaged as Tier 1A (pure eta-expansions, top-level single-responsibility adapter helpers, anonymous hook/closure lifts, narrowed local exception scopes, and pure nullary/option/variant decoders) and promoted to Class A1 (`9` operations) or Class A2 (`65` operations) in the offline measurement recorded in [`./s2_eva_domains_v14_report.json`](./s2_eva_domains_v14_report.json) (`0` remaining S2 Class B operations, `0` blocking flags, `0` ratchet regressions).
2. **`offsm_value.ml` `map2` payload boundary**: `offsm_value.ml`'s `map2` delegates domain-alignment and bit-width checking unconditionally to `Bw.ov_map2` + `Bw.om_size` (through `checked_aligned_size` and `bw_om_size`) while keeping pointwise `V_Or_Uninitialized.t` payload combination (`aux_or`/`aux_and`/`aux_xor`) in Frama-C's native value layer.
3. **OCaml adapter and runtime boundary**: Marshaling between Frama-C OCaml data structures (`Base.t`, `Memory_zone.t`, `Int_Intervals.t`, `Cvalue.V.t`, `Eva_ast`, `Cil_types`, weak hash-consing tables) and extracted core representations, plus Frama-C diagnostics, exception dispatch, and `Abstractions.Hooks` registration, remain in the OCaml adapter layer.
4. **Measured Ledger Verification**: Offline `wiring_audit.py fixtures`, `wiring_audit.py fork`, `coverage_run.py`, `live_coverage.py --import`, `build_ledger.py`, and `ratchet.py --check --base-ref main` against `wire/s2-eva-domains-v14` (`2adc0e49c9`) compute S2 subtotal `18 A1 / 224 A2 / 0 B / 45 C / 0 D` and repository totals `Class A = 624` (`400 A1 + 224 A2`, `+74` over `main`, `B = 178`, `C = 1,408`, `D = 0`, `0` flagged sites, `0` stale stages); see [`./s2_eva_domains_v14_report.json`](./s2_eva_domains_v14_report.json).
