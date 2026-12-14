# Trusted Computing Base Audit: `eva_core_v7_patch` (Final 8 Standalone Verified Eva Cores)

This audit documents the unverified OCaml glue and patch boundary connecting the final eight standalone Rocq-verified Eva cores (`EvaInfra_core`, `ApronGlue_core`, `EvaGlue_core`, `MemExec_core`, `EvalTransfer_core`, `DomainProduct_core`, `SubdividedEval_core`, and `Engine_core`) into Frama-C `35.0~~dev` (`438c6df4c2`) as an additive 9th layer on top of the 38-core stack (`kernel_patch` + `engine_patch` + `non_eva_patch` + `v4_patch` + `v5_patch` + `hptmap_kernel_patch` + `v6_patch` + [`../eva_ext_patch/README.md`](../eva_ext_patch/README.md)) to produce a single **46-core** unified Frama-C binary.

## 1. Read-Only Extracted Cores & Hygiene

[`./apply_eva_core_v7_patch.sh`](./apply_eva_core_v7_patch.sh) copies all eight extracted OCaml cores read-only from their verified stage directories into `src/verified_eva_v7_cores/` (library `(public_name frama-c.verified_eva_v7_cores)` defined by [`./verified_eva_v7_cores.dune`](./verified_eva_v7_cores.dune)). Zero extracted `.ml`/`.mli` files are vendored inside `dropin-integration/eva_core_v7_patch/` or hand-edited.

| Core | Stage Directory | Extracted Module | `.ml` LoC | `.mli` LoC | `Obj.magic` | `assert false` | `==` | Mutable refs |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `EvaInfra_core` | [`../../eva-infra-verified/README.md`](../../eva-infra-verified/README.md) | `Eva_infra_core_rocq` | 2,071 | 614 | 0 | 0 | 0 | 0 |
| `ApronGlue_core` | [`../../apron-glue-verified/README.md`](../../apron-glue-verified/README.md) | `Apron_glue_core_rocq` | 1,996 | 595 | 0 | 0 | 0 | 0 |
| `EvaGlue_core` | [`../../eva-glue-verified/README.md`](../../eva-glue-verified/README.md) | `Eva_glue_core_rocq` | 1,268 | 464 | 0 | 0 | 0 | 0 |
| `MemExec_core` | [`../../memexec-verified/README.md`](../../memexec-verified/README.md) | `Memexec_core_rocq` | 1,309 | 474 | 0 | 0 | 0 | 0 |
| `EvalTransfer_core` | [`../../eval-transfer-verified/README.md`](../../eval-transfer-verified/README.md) | `Eval_transfer_core_rocq` | 2,293 | 548 | 0 | 0 | 0 | 0 |
| `DomainProduct_core` | [`../../domain-product-verified/README.md`](../../domain-product-verified/README.md) | `Domain_product_core_rocq` | 1,424 | 520 | 0 | 0 | 0 | 0 |
| `SubdividedEval_core` | [`../../subdivided-eval-verified/README.md`](../../subdivided-eval-verified/README.md) | `Subdivided_eval_rocq` | 10,397 | 2,459 | 0 | 0 | 0 | 0 |
| `Engine_core` | [`../../engine-verified/README.md`](../../engine-verified/README.md) | `Engine_core_rocq` | 12,896 | 3,013 | 0 | 0 | 0 | 0 |

Shared shims: `zarith_shim.ml` (byte-identical across [`../../fval-verified/rocq/zarith_shim.ml`](../../fval-verified/rocq/zarith_shim.ml) and all 8 stages, SHA-256 prefix `63301c0e6b33`) and `float_shim.ml` (byte-identical across [`../../fval-verified/rocq/float_shim.ml`](../../fval-verified/rocq/float_shim.ml), `eval-transfer-verified`, `subdivided-eval-verified`, and `engine-verified`, SHA-256 prefix `caee97fa1ed2`). C rounding stubs (`float_shim_stubs.c`) are linked once through `frama-c.verified_cores` (`kernel_patch`) with zero duplicate C stubs and zero symbol collisions across all 9 layers.

## 2. Upstream Patch Surface & Composition Disjointness

Every file modified by `eva_core_v7_patch` resides strictly under `plugins/eva/src/` (`37` files total; zero edits to `src/kernel/`, `src/lib/`, `share/libc/`, or any non-Eva plugin). The six sub-patches are 100% pairwise file-disjoint:

1. [`./patches/eva_v7_dune.patch`](./patches/eva_v7_dune.patch) (`1` file): `plugins/eva/src/dune` (additive over `engine_patch` and `eva_ext_patch`, adding `frama-c.verified_eva_v7_cores` to both `frama-c-eva.core` and optional `frama-c-eva.apron.core`).
2. [`./patches/eva_infra.patch`](./patches/eva_infra.patch) (`15` files): `utils/eva_v7_infra.ml{,i}`, `ast/{eva_ast_builder,eva_ast_utils}.ml`, `utils/{eval_typ,widen,eva_annotations,eva_results,results,red_statuses}.ml`, `legacy/eval_annots.ml`, `domains/cvalue/{cvalue_queries,builtins,builtins_misc}.ml`, `engine/compute_functions.ml`.
3. [`./patches/eva_glue_engine.patch`](./patches/eva_glue_engine.patch) (`5` files): `utils/eva_v7_glue_engine.ml{,i}`, `domains/equality/equality_domain.ml`, `parameters.ml`, `alarmset.ml`.
4. [`./patches/eval_subdiv_memexec.patch`](./patches/eval_subdiv_memexec.patch) (`8` files): `utils/eva_v7_eval_subdiv_memexec.ml{,i}`, `engine/{evaluation,transfer_stmt,subdivided_evaluation,mem_exec}.ml`, `utils/backward_formals.ml`, `domains/octagons.ml`.
5. [`./patches/domain_product.patch`](./patches/domain_product.patch) (`5` files): `utils/eva_v7_domain_product.ml{,i}`, `domains/{taint_domain,domain_mode}.ml`, `engine/abstractions.ml`.
6. [`./patches/apron_glue.patch`](./patches/apron_glue.patch) (`3` files): `domains/apron/eva_v7_apron_glue.ml{,i}`, `domains/apron/apron_domain.ml`.

Additive file overlaps with earlier layers are strictly bounded to four files:
- `engine_patch`: `plugins/eva/src/dune`, `plugins/eva/src/domains/taint_domain.ml`, `plugins/eva/src/engine/mem_exec.ml`.
- `eva_ext_patch`: `plugins/eva/src/dune`, `plugins/eva/src/engine/transfer_stmt.ml`.
- Zero overlap with `kernel_patch`, `non_eva_patch`, `v4_patch`, `v5_patch`, `hptmap_kernel_patch`, and `v6_patch`.

## 3. Live-Data Rocq Hook Traceability Matrix

Every patched site routes live Frama-C AST, type, value, alarm, memory-zone, or domain configuration data into `Frama_c_verified_eva_v7_cores.*_rocq` and consumes the extracted Rocq return value directly to drive Frama-C control flow or results. Across all 6 sub-patches there are **zero** `unit -> bool` constant probes, **zero** `ignore` calls on Rocq helpers, and **zero** dead-coded branches.

### 3.1 `EvaInfra_core` (`14` Issues: `#140`--`#153`) via `Eva_v7_infra`

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- | :--- |
| `#140` | `ast/eva_ast_builder.ml` (`normalize_condition`) | `should_invert_condition` | `Eva_infra_core_rocq.normalize_condition` (real operator relation and operand float/int type) |
| `#141` | `ast/eva_ast_utils.ml` (`const_fold`, `fold_to_integer`) | `const_fold_land`, `const_fold_int_to_float32` | `Eva_infra_core_rocq.eval_land`, `Eva_infra_core_rocq.cast_int_to_float32` (real integer constants and `Z.t` operand) |
| `#142` | `ast/eva_ast_builder.ml` (`Build.field`, `Build.lval`) | `field_type_is_comp`, `lval_unqualify_expr_type` | `Eva_infra_core_rocq.build_field`, `Eva_infra_core_rocq.build_lval` (real `Cil_types.typ` including typedefs/qualifiers) |
| `#143` | `utils/eval_typ.ml` (`need_cast`) | `need_cast_scalar` | `Eva_infra_core_rocq.need_cast` (real source/destination pointer/integer `Cil_types.typ` and alignment/size) |
| `#144` | `utils/eval_typ.ml` (`range_lower_bound`, `range_upper_bound`, `compatible_functions`) | `range_lower_bound`, `range_upper_bound`, `compatible_functions_is_fun` | `Eva_infra_core_rocq.range_lower_bound`, `range_upper_bound`, `compatible_functions` (real bitfield width/signedness and callee `Cil_types.typ`) |
| `#145` | `utils/widen.ml` (`dynamic_bases_of_lval`) | `dynamic_bases_is_empty_on_top` | `Eva_infra_core_rocq.dynamic_bases_of_lval` (handles `Abstract_interp.Error_Top` soundly without crashing) |
| `#146` | `utils/eva_annotations.ml` (`Split.export`, `Split.import`) | `export_split_is_cases`, `import_split_is_cases` | `Eva_infra_core_rocq.export_split`, `import_split` (disambiguates `ConditionalCases` from literal `"\\cases"` via empty `Ext_terms []`) |
| `#147` | `domains/cvalue/cvalue_queries.ml` (`Queries.backward_location`) | `backward_is_aggregate` | `Eva_infra_core_rocq.eval_lval_aggregate` (real `Cil_types.typ` aggregate/scalar classification) |
| `#148` | `utils/eva_results.ml` (`get_results`) | `preserve_reachable_status` | `Eva_infra_core_rocq.get_results_filter` (preserves `Property.IPReachable` across `get_results`/`set_results` roundtrip) |
| `#149` | `utils/results.ml` (`Response.consolidated`, `is_bottom`, `is_empty`, `by_callstack`, `callee`) | `consolidated_is_top`, `is_bottom_eval`, `is_empty_cvalue`, `by_callstack_cvalue_empty`, `callee_compatible` | `Eva_infra_core_rocq.consolidate_state`, `results_is_bottom`, `results_is_empty`, `results_by_callstack`, `callee_compatible` |
| `#150` | `utils/red_statuses.ml` (`is_red`), `legacy/eval_annots.ml` (`mark_green_and_red`) | `red_is_red_query` | `Eva_infra_core_rocq.is_red` (real entry statement ID, query `kinstr` including `Kglobal`, and recorded red property table) |
| `#151` | `domains/cvalue/builtins.ml` (`apply_builtin`), `engine/compute_functions.ml` (`compute_builtin`) | `preserve_clobbered_bases` | `Eva_infra_core_rocq.apply_builtin_clobbered` (real pre-call and builtin-returned clobbered `Base.SetLattice.t`) |
| `#152` | `domains/cvalue/builtins.ml` (`inconsistent_builtin_typ`, `apply_builtin`) | `inconsistent_builtin_is_fun`, `dispatch_extra_args_trim` | `Eva_infra_core_rocq.inconsistent_builtin_typ`, `dispatch_args` (unrolls typedef function types and handles excess call arguments) |
| `#153` | `domains/cvalue/builtins_misc.ml` (`frama_C_assert`) | `frama_c_assert_verdict` | `Eva_infra_core_rocq.frama_c_assert` (real scalar/non-scalar type flag and `Cvalue.V.t` bottom/zero/nonzero verdict) |
<!-- END GENERATED: hooks-1 -->

### 3.2 `EvaGlue_core` (`4` Issues: `#198`, `#216`--`#218`) & `Engine_core` (`bug_alarmset_combine_noncanonical`) via `Eva_v7_glue_engine`

<!-- BEGIN GENERATED: hooks-2 (python tools/ledger/render_docs.py) -->
| Issue / Defect | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- | :--- |
| `#198` | `domains/equality/equality_domain.ml` (`coop_eval`) | `eq_coop_alarmset_is_all` | `Eva_glue_core_rocq.api_eq_coop_eval_fixed` (real lvalue/expression equality lookup; uses `Alarmset.all` instead of `Alarmset.none` so `Domain_product.Alarmset.inter` never drops or silences cvalue alarms) |
| `#216` | `parameters.ml` (`Precision.set`) | `precision_option_step` | `Eva_glue_core_rocq.api_prec_step_fixed` (real user-set flag, precision-ownership flag, and reset-to-default flag across `-then` stages) |
| `#217` | `alarmset.ml` (`emit_alarm` on `Invalid_shift`) | `lhs_shift_alarm_message` | `Eva_glue_core_rocq.api_lhs_shift_msg_fixed` (real shift kind `Left`/`Right` for negative LHS diagnostic text) |
| `#218` | `parameters.ml` (`EqualityCallFunction.help`) | `equality_call_help_option` | `Eva_glue_core_rocq.api_help_opt_fixed` (returns canonical `-eva-equality-through-calls` option name) |
| `bug_alarmset_combine_noncanonical` | `alarmset.ml` (`merge`) | `combine_canonical_keep` | `Engine_core_rocq.api_as_combine`, `api_as_is_empty` (real combined alarm status and closed-set flag; guarantees `Alarmset.combine` returns canonical `Alarmset.none` whenever all entries collapse to `True`) |
<!-- END GENERATED: hooks-2 -->

### 3.3 `EvalTransfer_core` (`3` Issues: `#111`--`#113`), `SubdividedEval_core` (`#42`), & `MemExec_core` (`#32`, `#34`, Cache Guard) via `Eva_v7_eval_subdiv_memexec`

<!-- BEGIN GENERATED: hooks-3 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- | :--- |
| `#111` | `domains/equality/equality_domain.ml` (`assign`, `rhs_bounds_of_valuation`) | `bitfield_assign_exact` (via `Eva_v7_glue_engine`, keeping `equality_domain.ml` disjoint in `eva_glue_engine.patch`) | `Eval_transfer_core_rocq.bf_abs` (real bitfield width, signedness, and unwrapped pre-cast RHS interval bounds from valuation) |
| `#112` | `utils/backward_formals.ml` (`written_formals`), `engine/transfer_stmt.ml` (`filter_safe_arguments`) | `can_reduce_formal` | `Eval_transfer_core_rocq.reduce_one_arg` (real formal `vid` and `written_formals` IDs including `Asm` output operands) |
| `#113` | `engine/evaluation.ml` (`truncate_float_bound`) | `non_finite_float_bound` | `Eval_transfer_core_rocq.inject_range`, `mem` (guards non-finite `Z.to_float` overflow on 128-bit integer bounds with finite float extrema) |
| `#42` | `engine/subdivided_evaluation.ml` (`make_info_list`) | `filter_subdividable_lvals` | `Subdivided_eval_rocq.api_select_nonlinear_vars` (real lvalue volatility, singleton-location flags, and `Ival` bounds) |
| `#32` | `domains/octagons.ml` (`finalize_call`) | `revert_recursive_modified_zone` | `Memexec_core_rocq.api_rec_finalize_oct_fixed` (real recursion depth, `(copy, orig)` substitution, withdrawal list, and modified `Memory_zone.t`) |
| `#34` | `engine/mem_exec.ml` (`store_computed_call`) | `memexec_extend_output_bases`, `memexec_filter_uncertain_bases` | `Memexec_core_rocq.taint_memexec_output_bases_fixed`, `api_diff_base_full_zone` (real C output bases, ACSL-tainted bases, base validities, and `Z`-sorted `under_outputs` `Memory_zone.t`) |
<!-- END GENERATED: hooks-3 -->

### 3.4 `DomainProduct_core` (`2` Issues: `#104`--`#105` + `fmode_print_fixed`) & `MemExec_core` (`#33`) via `Eva_v7_domain_product`

<!-- BEGIN GENERATED: hooks-4 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- | :--- |
| `#104` | `domains/taint_domain.ml` (`logic_assign`) | `taint_havoc_should_taint` | `Domain_product_core_rocq.api_taint_havoc_fixed`, `taint_mem` (real written `Memory_zone.t` bases under `logic_assign None` / `Restrict`) |
| `#105` | `engine/abstractions.ml` (`Config.configure`) | `validate_domain_function_config` | `Domain_product_core_rocq.api_cfg_fixed` (real registered domains, enabled flags, `-eva-domains-function` presence, and `cvalue` `absent_top = false` guard, lazily computing `main_id` only when `Ast.is_computed ()` and per-function modes are present) |
| `fmode_print` | `domains/domain_mode.ml` (`Function_Mode.to_string`) | `format_function_mode` | `Domain_product_core_rocq.api_fmode_print_fixed` (real current/call read/write permission flags) |
| `#33` | `domains/taint_domain.ml` (`start_call`, `finalize_call`) | `rec_start_taint_zone`, `rec_finalize_taint_zone` | `Memexec_core_rocq.api_rec_start_taint_fixed`, `api_rec_finalize_taint_fixed` (encodes full `locs_data`/`locs_control` `Memory_zone.t` into `Z`-sorted `ME.zone`, runs Rocq substitution/withdrawal/restoration, and decodes the Rocq `ME.zone` back to `Memory_zone.t`) |
<!-- END GENERATED: hooks-4 -->

### 3.5 `ApronGlue_core` (`5` Issues: `#118`--`#122`) via `Eva_v7_apron_glue`

<!-- BEGIN GENERATED: hooks-5 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Adapter Hook | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- | :--- |
| `#118` | `domains/apron/apron_domain.ml` (`translate_expr` on `CastE`) | `cast_needs_operand_coerce` | `Apron_glue_core_rocq.api_cast_fixed` (real warn-overflow flags and source integer bit-width/signedness) |
| `#119` | `domains/apron/apron_domain.ml` (`start_call`) | `start_call_needs_coerce` | `Apron_glue_core_rocq.api_start_call_fixed` (real warn-overflow flags and formal parameter bit-width/signedness) |
| `#120` | `domains/apron/apron_domain.ml` (`truncate_interval`) | `overflow_forbidden` | `Apron_glue_core_rocq.api_truncate_fixed` (real warn-overflow flags and integer bit-width/signedness, fixing inverted overflow guard) |
| `#121` | `domains/apron/apron_domain.ml` (`reduce_apron_itv`) | `ival_is_bottom_for_apron`, `reduce_apron_itv_is_bottom` | `Apron_glue_core_rocq.api_reduce_itv_fixed` (real `Ival` emptiness and Apron/Cvalue interval bounds, preventing `Abstract_interp.Error_Bottom` crash) |
| `#122` | `domains/apron/apron_domain.ml` (`reduce`, `Make.D.compare`, `Make.is_included`, `Make.join`, `Make.widen`, `Make.narrow`, `Make.enter_scope`, new `Make.reconcile`) | `env_filter_new_vars` | `Apron_glue_core_rocq.api_env_union_fixed` (real existing and candidate Apron variable IDs) |
<!-- END GENERATED: hooks-5 -->

## 4. Apron Optional Opam Dependency & Verification Boundary

In `framac-dropin-src:local`, the optional opam package `apron` is **not** installed (`plugins/eva/src/dune` marks `frama-c-eva.apron.core` as `(optional)`). Because offline verification executes strictly with `--network=none`, `eva_core_v7_patch` validates the Apron layer through three independent checks recorded in [`./eva_core_v7_dropin_report.json`](./eva_core_v7_dropin_report.json):

1. **Direct helper compilation:** `plugins/eva/src/domains/apron/eva_v7_apron_glue.mli` and `eva_v7_apron_glue.ml` are compiled with `ocamlfind ocamlopt -package zarith,frama-c.verified_eva_v7_cores` against the installed 46-core library (`helper_typecheck_ok: true`).
2. **Patched upstream syntax check:** `plugins/eva/src/domains/apron/apron_domain.ml` (after applying [`./patches/apron_glue.patch`](./patches/apron_glue.patch)) is parsed cleanly with `ocamlopt -stop-after parsing` (`apron_domain_parse_ok: true`).
3. **Live OCaml probe against installed 46-core library:** [`./reproducers/apron_glue/v7_apron_probe.ml`](./reproducers/apron_glue/v7_apron_probe.ml) links against installed `frama-c.verified_eva_v7_cores` + `eva_v7_apron_glue.cmx` and executes all five `#118`--`#122` defect and control assertions live, paired with five live Frama-C `-eva` control runs on [`./reproducers/apron_glue/`](./reproducers/apron_glue/).

If `framac-dropin-src:local` is later rebuilt with `opam install apron`, [`./patches/eva_v7_dune.patch`](./patches/eva_v7_dune.patch) and [`./patches/apron_glue.patch`](./patches/apron_glue.patch) already wire `frama-c-eva.apron.core` to `frama-c.verified_eva_v7_cores` with no further patch changes required.

## 5. Residual Unverified Adapter Trust Assumptions

- **AST/value marshaling between Frama-C and extracted Rocq cores.** Each `Eva_v7_*` helper translates Frama-C `Cil_types.typ`, `Eva_ast.exp`, `Base.t`, `Int_Intervals.t`, `Memory_zone.t`, `Ival.t`, `Cvalue.V.t`, and `Alarmset.status` values into the extracted core's algebraic types and translates the core's answer back into Frama-C values. All `Memory_zone.t` encodings sort keys by `Z.compare` to uphold `Memexec_core_rocq.am_find`'s sorted-map invariant.
- **Precision ownership bookkeeping (`parameters.ml`, `#216`).** One per-option boolean reference `owned_by_precision` pairs with clearing the kernel's `P.name ^ " is set"` state immediately after `-eva-precision` writes an option so `P.is_set ()` accurately reports explicit user overrides across `-then` stages; all apply/skip/ownership transitions are computed by `Eva_glue_core_rocq.api_prec_step_fixed`.
- **Single-line `Kglobal` red-status tracking (`eval_annots.ml`, `#150`).** `eval_annots.ml` registers `False_if_reachable` code annotations in `Red_statuses` so `Red_statuses.is_red` (routed through `Eva_infra_core_rocq.is_red`) observes both `Kglobal` and `\at`-labeled invalid properties.
