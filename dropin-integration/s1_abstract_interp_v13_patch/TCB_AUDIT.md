# TCB Audit: Layer 18 (`s1_abstract_interp_v13_patch`)

Additive Drop-In Layer 18 refactors native fallback branches, physical-equality shortcuts, higher-order call wrappers, and unfactored decoders across the six S1 abstract-interpretation stages (`fval-verified`, `ival-verified`, `cvalue-verified`, `offsetmap-verified`, `model-verified`, `hptmap-verified`) and companion `builtins-float-verified`, composed read-only on top of the 17-layer stack ([`../wp_rte_ks_v12_patch/README.md`](../wp_rte_ks_v12_patch/README.md)).

Final operation classes (`A1`, `A2`, `B`, `C`, `D`) are computed solely by [`../../tools/ledger/liveness.py`](../../tools/ledger/liveness.py) from fresh offline `wiring_audit.py fork` and `coverage_run.py` / `live_coverage.py` measurements after fork synchronization.

## 1. Provenance and Composition Guarantees

- **Zero vendored extracted code and zero `dune` edits**: Layer 18 adds no `src/verified_*_cores/` directory and no vendored `.ml`/`.mli` files. The 5 updated extracted cores (`Fval_core_rocq`, `Builtins_float_core_rocq`, `Cvalue_core_rocq`, `Offsetmap_core_rocq`, `Model_core_rocq`) and 2 unchanged cores (`Ival_core_rocq`, `Hptmap_core_rocq`) are linked read-only by earlier layers:
  - [`../../fval-verified/rocq/extracted/fval_core_rocq.ml`](../../fval-verified/rocq/extracted/fval_core_rocq.ml)
  - [`../../builtins-float-verified/rocq/extracted/builtins_float_core_rocq.ml`](../../builtins-float-verified/rocq/extracted/builtins_float_core_rocq.ml)
  - [`../../ival-verified/rocq/extracted/ival_core_rocq.ml`](../../ival-verified/rocq/extracted/ival_core_rocq.ml)
  - [`../../cvalue-verified/rocq/extracted/cvalue_core_rocq.ml`](../../cvalue-verified/rocq/extracted/cvalue_core_rocq.ml)
  - [`../../offsetmap-verified/rocq/extracted/offsetmap_core_rocq.ml`](../../offsetmap-verified/rocq/extracted/offsetmap_core_rocq.ml)
  - [`../../model-verified/rocq/extracted/model_core_rocq.ml`](../../model-verified/rocq/extracted/model_core_rocq.ml)
  - [`../../hptmap-verified/rocq/extracted/hptmap_core_rocq.ml`](../../hptmap-verified/rocq/extracted/hptmap_core_rocq.ml)
- **Zero audit weakening**: [`../../tools/ledger/wiring_audit.ml`](../../tools/ledger/wiring_audit.ml) and [`../../tools/ledger/liveness.py`](../../tools/ledger/liveness.py) are untouched.
- **Pairwise-disjoint 5-patch partition**: The 5 unified diffs under [`./patches/`](./patches/) strictly partition 13 fork OCaml files, verified by [`./s1_abstract_interp_v13_report.py`](./s1_abstract_interp_v13_report.py) (`check-composition`) and [`../tests/test_s1_abstract_interp_v13_patch.py`](../tests/test_s1_abstract_interp_v13_patch.py).
- **Zero banned constructs**: `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs across all 7 extracted cores; `0` ignored core calls and `0` `dummy` identifiers on added patch lines.

## 2. Sub-Patch Partition and Refactored Operations

| Sub-Patch | Target Fork Files | Core(s) | Refactored Operations |
|---|---|---|---|
| [`fval_v13.patch`](./patches/fval_v13.patch) | `float_interval.ml`, `fval.ml`, `builtins_watchpoint.ml` | `Fval_core_rocq`, `Builtins_float_core_rocq` | Removes `Fc_native`/`with_prec`, eta-expands `add`/`sub`/`mul`/`div` and the 11 `BuiltinsFloat_core` ops (`api_acos`, `api_asin`, `api_atan`, `api_atan2`, `api_cos`, `api_exp`, `api_fmod`, `api_log`, `api_log10`, `api_pow`, `api_sin`), routes all 4 precisions (`Single`, `Double`, `Long_Double`, `Real`) including `forward_cast_d2s`/`forward_cast_id`, `next_float_frama`/`prev_float_frama`, pure `inject` decoder, and pure `api_add_watch` decoder |
| [`ival_cvalue_v13.patch`](./patches/ival_cvalue_v13.patch) | `int_interval.ml`, `int_val.ml`, `ival.ml`, `cvalue.ml`, `cvalue_forward.ml`, `cvalue_backward.ml` | `Ival_core_rocq`, `Cvalue_core_rocq`, `Offsetmap_core_rocq` | Factors `make_or_bottom` and `wf_bool` adapters; removes `==` shortcuts on `api_iv_join_v2`, `iv_narrow`, `api_iv_widen_full`, `api_ival_narrow_full`; routes `api_iv_sub_int_v2`, `api_ival_cardinal_zero_or_one`, `api_ival_subdivide`, `iv_cast_float_to_int`, `iv_cast_float_to_int_inverse`, `iv_cast_int_to_float`, `iv_cast_int_to_float_inverse`, `iv_reinterpret_as_float`, `api_cv_backward_comp_int_left_v2`, `api_cv_forward_comp_int_v2`, `vou_flags_unspecify_escaping_locals`, and `map_lookup` unconditionally; updates `fprec` exhaustiveness match in `cvalue_backward.ml` for `Long_Double`/`Real` |
| [`offsetmap_v13.patch`](./patches/offsetmap_v13.patch) | `offsetmap.ml` | `Offsetmap_core_rocq`, `Model_core_rocq` | Removes `==`/equality shortcuts on `itv_join`, `itv_link`, `itv_meet`, `itv_narrow`, `api_bo_join`; routes `size_from_validity`, `om_trim_by_validity_ext`, `om_copy_slice_plan`, `om_paste_slice_plan`, `om_weak_update_node_step`, `om_widen_node_step`, and the extended `api_bo_add_iset` unconditionally via pure decoders and top-level step helpers |
| [`model_lmap_v13.patch`](./patches/model_lmap_v13.patch) | `lmap.ml`, `lmap_bitwise.ml` | `Model_core_rocq` | Factors top-level step helpers for `api_lm_add_binding_step`, `api_lm_copy_offsetmap_step`, `api_lm_decide_join_base`, `api_lm_decide_widen_base`, `api_lm_decide_narrow_base`, `api_lm_find_step`, `api_lm_paste_offsetmap_step`, `api_lm_finalize_binding`, `api_lmb_add_binding_base_step`, `api_lmb_find_base_step`, `api_lmb_is_included_base_step`, `api_lmb_loc_exact`, and removes the `is_single_interval` fallback on `api_lmb_join_base_step` |
| [`hptmap_v13.patch`](./patches/hptmap_v13.patch) | `hptmap.ml` | `Hptmap_core_rocq` | Factors top-level `leaf_matches_prefix` calling `H.pt_prefix_match kz pr.pref` directly, called by `pretty_prefix_aux` |

## 3. Explicit Remaining Scope Boundaries (Unverified TCB Surface)

1. **Out-of-scope operations left untouched**: `api_aux_split` in `plugins/eva/src/domains/cvalue/builtins_split.ml` is not modified by Layer 18. Any remaining non-`A1` operations across these 7 stages are recorded by the ledger after offline measurement.
2. **OCaml adapter and runtime boundary**: Encoding Frama-C OCaml data structures (`Base.t`, `Base.validity`, `Ival.t`, `Fval.t`, `Int_Intervals.t`, `Hptmap` hash-consed trees, `Location_Bytes` / `Cvalue.V` maps) into extracted core representations, pointer-sharing wrappers (`share_if_equal`), and Frama-C side-effect/exception dispatch (`Can_not_subdiv`, `Kernel.fatal`, `Format.fprintf`) remain in the OCaml adapter layer.
3. **Ledger measurement prerequisite**: Layer 18 makes no unmeasured liveness claim here; post-sync `wiring_audit.py fork`, `coverage_run.py`, `live_coverage.py`, `ratchet.py --check`, `build_ledger.py`, and `render_docs.py` establish the authoritative counts in [`../../docs/TCB_AND_BRIDGES.md`](../../docs/TCB_AND_BRIDGES.md).
