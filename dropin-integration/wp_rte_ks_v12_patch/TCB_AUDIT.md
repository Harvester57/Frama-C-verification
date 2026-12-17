# TCB Audit: Layer 17 (`wp_rte_ks_v12_patch`)

Additive Drop-In Layer 17 promotes `34` WP, RTE, and KernelSpec operations from Class B to Class A1 (and removes one degenerate hardcoded-empty call to `api_memval_init`, moving it honestly from Class B to Class C) on top of the 16-layer stack ([`../kernel_v11_patch/README.md`](../kernel_v11_patch/README.md)).

## 1. Provenance and Composition Guarantees

- **Zero vendored extracted code and zero `dune` edits**: Layer 17 adds no `src/verified_*_cores/` directory and no vendored `.ml`/`.mli` files. The 3 updated extracted cores (`KernelSpec_core_rocq`, `Wp_region_why3_core_rocq`, `Wp_gap_core_rocq`) and 3 unchanged cores (`Rte_core_rocq`, `Wp_backend_core_rocq`, `Wp_vc_core_rocq`) are linked read-only by earlier layers:
  - [`../../kernel-spec-verified/rocq/extracted/kernel_spec_core_rocq.ml`](../../kernel-spec-verified/rocq/extracted/kernel_spec_core_rocq.ml)
  - [`../../rte-verified/rocq/extracted/rte_core_rocq.ml`](../../rte-verified/rocq/extracted/rte_core_rocq.ml)
  - [`../../wp-backend-verified/rocq/extracted/wp_backend_core_rocq.ml`](../../wp-backend-verified/rocq/extracted/wp_backend_core_rocq.ml)
  - [`../../wp-vc-verified/rocq/extracted/wp_vc_core_rocq.ml`](../../wp-vc-verified/rocq/extracted/wp_vc_core_rocq.ml)
  - [`../../wp-region-why3-verified/rocq/extracted/wp_region_why3_core_rocq.ml`](../../wp-region-why3-verified/rocq/extracted/wp_region_why3_core_rocq.ml)
  - [`../../wp-gap-verified/rocq/extracted/wp_gap_core_rocq.ml`](../../wp-gap-verified/rocq/extracted/wp_gap_core_rocq.ml)
- **Zero audit weakening**: [`../../tools/ledger/wiring_audit.ml`](../../tools/ledger/wiring_audit.ml) and [`../../tools/ledger/liveness.py`](../../tools/ledger/liveness.py) are untouched, and `wiring_audit.py fixtures` passes unchanged.
- **Pairwise-disjoint 5-patch partition**: The 5 unified diffs under [`./patches/`](./patches/) strictly partition `23` fork OCaml files, verified by [`./wp_rte_ks_v12_report.py`](./wp_rte_ks_v12_report.py) (`check-composition`) and [`../tests/test_wp_rte_ks_v12_patch.py`](../tests/test_wp_rte_ks_v12_patch.py).
- **Zero banned constructs**: `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs across all 6 extracted cores; `0` ignored core calls and `0` `dummy` identifiers on added patch lines.

## 2. Sub-Patch Partition and Promoted Operations

| Sub-Patch | Target Fork Files | Core(s) | Promoted Operations (Class B -> A1) |
|---|---|---|---|
| [`kernelspec_v12.patch`](./patches/kernelspec_v12.patch) | `property_status.ml`, `statuses_by_call.ml`, `ghost_cfg.ml`, `classify.ml`, `value2acsl.ml` | `KernelSpec_core_rocq` | `api_classify`, `api_reduce`, `api_proxy`, `api_ghost_check_term`, `api_merge`, `api_consolidate`, `api_value2acsl`, `api_ext_bits` (`+8`) |
| [`rte_v12.patch`](./patches/rte_v12.patch) | `alarms.ml`, `rte.ml`, `visit.ml` | `Rte_core_rocq` | `api_f32_of_bits`, `api_f64_of_bits`, `api_create_pred`, `api_f2i`, `api_lval_assertion`, `api_shl_exceeds`, `api_cast_node` (`+7`) |
| [`wp_backend_vc_v12.patch`](./patches/wp_backend_vc_v12.patch) | `cfgInfos.ml`, `cfgCalculus.ml`, `TacSplit.ml`, `TacCompute.ml`, `TacHavoc.ml`, `ExportWhy3.ml`, `Cfloat.ml`, `LogicUsage.ml`, `ProverScript.ml` | `Wp_backend_core_rocq`, `Wp_vc_core_rocq` | `api_export_triggers`, `api_parse_literal`, `api_why3_name`, `api_dead`, `api_terminates`, `api_tac_absurd`, `api_tac_contrapose`, `api_tac_rewrite`; `api_dead_exit`, `api_frame`, `api_tac_split`, `api_tac_compute_ite`, `api_tac_separated` (`+13`) |
| [`wp_region_alias_v12.patch`](./patches/wp_region_alias_v12.patch) | `abstract_state.ml`, `ranges.ml`, `memory.ml`, `MemVal.ml` | `Wp_region_why3_core_rocq` | `api_region_node`, `api_bind_targets`, `api_alias_inst_summary`, `api_alias_incl` (`+4`); `api_memval_init` moved `B -> C` |
| [`wp_gap_v12.patch`](./patches/wp_gap_v12.patch) | `TacBitrange.ml`, `LogicSemantics.ml` | `Wp_gap_core_rocq` | `api_bitrange_land_leq_cond`, `api_ptr_comparable` (`+2`) |

## 3. Explicit Remaining Scope Boundaries (Unverified TCB Surface)

1. **Tier 3 Class B operations retained honestly (`9` operations)**:
   - `wp-vc-verified`: `api_sig` (`LogicCompiler.ml`), `api_tac_congruence` (`TacCongruence.ml`)
   - `wp-backend-verified`: `api_load_script` (`ProofSession.ml`), `api_tac_split_forall_if` (`TacSplit.ml`)
   - `wp-region-why3-verified`: `api_alias_lhost_mem` (`abstract_state.ml`), `api_contract_may_alias` (`annot.ml`), `api_obj_path` (`MemZeroAlias.ml`)
   - `wp-gap-verified`: `api_caveat_main_sep` (`MemoryContext.ml`), `api_ptr_subset` (`Cvalues.ml`)
2. **`MemVal.ml` uninterpreted `MEMVAL_INIT` (`#289c`)**: The degenerate `WR.api_memval_init [] zb zo` call was removed. The uninterpreted `MEMVAL_INIT` predicate in `plugins/wp/src/MemVal.ml` is documented as a fix informed by the verified `WpRegionWhy3_core` model (`#289c`, per [`../../docs/ALIGNMENT_PLAN.md`](../../docs/ALIGNMENT_PLAN.md)), and `api_memval_init` is honestly classified as Class C (`0` live calls).
3. **CIL/Qed AST encoding and side-effect dispatch**: Encoding Frama-C OCaml ASTs (`Cil_types`, `Lang.F`, `Property_status` emitter maps, `Alias` `Fieldinfo` interning) into extracted core types and dispatching Frama-C side effects (`on_alarm`, `Kernel.fatal`, `Property_status.emit`) remain in the OCaml adapter boundary.
