# KernelSpec_core Unified Drop-In v4 -- TCB & Verification Audit

This document audits the trusted computing base (TCB), Rocq-to-OCaml call-site routing, reproducer matrix, and upstream `ptests` impact of [`../patches/kernelspec.patch`](../patches/kernelspec.patch) on Frama-C `35.0~~dev (Bromine)` (`framac-dropin-src:local`, commit `438c6df4c2`), applied on top of [`../../non_eva_patch/verified-non-eva.patch`](../../non_eva_patch/verified-non-eva.patch) and [`../patches/lib_reexport.patch`](../patches/lib_reexport.patch).

## 1. Verified Core & Strict File Boundary

- **Verified core**: [`../../../kernel-spec-verified/rocq/extracted/kernel_spec_core_rocq.ml`](../../../kernel-spec-verified/rocq/extracted/kernel_spec_core_rocq.ml) and [`.mli`](../../../kernel-spec-verified/rocq/extracted/kernel_spec_core_rocq.mli) (Stage 37, Rocq 9.2.0 / CompCert 3.18 / Flocq 4.2.2, 135 proved statements, 0 `Admitted`, 0 unexpected axioms), linked read-only into `frama-c.verified_v4_cores` ([`../verified_v4_cores.dune`](../verified_v4_cores.dune)) and re-exported into `src/kernel/**` via `frama-c.fclib` ([`../patches/lib_reexport.patch`](../patches/lib_reexport.patch)).
- **Patched upstream files (9 files, zero overlap with `non_eva_patch`, `lib_reexport`, `src/kernel/dune`, `src/lib/dune`, or `logic_const.ml`)**:
  1. `src/kernel/services/ast_data/property_status.ml` (`#212`, `#215`)
  2. `src/kernel/services/ast_data/statuses_by_call.ml` (`#214`)
  3. `src/kernel/internals/typing/ghost_accesses.ml` (`#222`)
  4. `src/kernel/internals/typing/ghost_cfg.ml` (`#223`)
  5. `plugins/report/src/dune` (adds `frama-c.verified_v4_cores`)
  6. `plugins/report/src/classify.ml` (`#213`)
  7. `plugins/reduc/src/dune` (adds `frama-c.verified_v4_cores`)
  8. `plugins/reduc/src/value2acsl.ml` (`#224`, `#225`, `#226`)
  9. `plugins/reduc/src/misc.ml` (`#224` defense-in-depth guard)

## 2. Routed `Frama_c_verified_v4_cores.Kernel_spec_core_rocq` Symbols

| Issue | Upstream file(s) | Routed Rocq-verified symbol(s) | Thin OCaml adapter / plumbing |
| --- | --- | --- | --- |
| `#212` | `src/kernel/services/ast_data/property_status.ml` | `api_reduce`, `hconj_v`, `hconj_up`, `api_consolidate` | Converts `Consolidation.consolidated_status` to `KS.cstatus`; replaces global `visited_ppt` + `Considered_valid` cycle shortcut with explicit DFS `path` cycle detection returning `Unknown` without caching cycle-tainted nodes in `Consolidated_status`; gates small cyclic graphs (`<= 64` nodes) via `KS.api_consolidate`; uses `KS.hconj_up` strictly on `"Call Preconditions"` `IPPropertyInstance` edges (matching `proxy_v` / `callsite_proxy_sound`) and `KS.hconj_v` on all general hypotheses (matching `cons_v` / `consolidation_sound`). |
| `#213` | `plugins/report/src/classify.ml` | `api_classify` | Maps `Property_status.Consolidation.get ip` to `KS.cstatus` and dispatches on `KS.api_classify cs []`, classifying `CInvalidUnderHyp` as `KS.RInvalid` (`INVALID` / `[ERROR:unclassified.invalid]`) rather than `PENDING`. |
| `#214` | `src/kernel/services/ast_data/statuses_by_call.ml` | `api_proxy` | Checks `(Kernel_function.get_vi called_kf).vaddrof` and scans fundec statements for indirect `Call (_, Mem _, _, _)` sites not covered by `PreCondAt`, `FunctionPointers`, or an excluding `calls` annotation; appends `{ cs_direct = false; cs_status = CUnknown }` and invokes `KS.api_proxy sites`, emitting `Dont_know` (or withholding `logical_consequence` on empty call-site lists) whenever `KS.api_proxy` does not return `CValid`. |
| `#215` | `src/kernel/services/ast_data/property_status.ml` | `api_merge` | In `merge_hypotheses_and_local_status` for `(Valid set, Local.Inconsistent i)`, encodes valid/invalid emitter hypotheses and dispatches on `KS.api_merge`: returns `Invalid` when only invalid emitters have valid hypotheses and `Valid` when only valid emitters have valid hypotheses, never fabricating `Invalid_but_dead` or `Valid_but_dead` without an invalid hypothesis. |
| `#222` | `src/kernel/internals/typing/ghost_accesses.ml` | `api_ghost_check` | In `vinst` inside ghost sections, checks non-observation builtins (`not (Ast_info.start_with_frama_c_builtin fct.vname)`) pointer/array arguments via `KS.api_ghost_check` (`SGhost (SInstr (IBuiltin (LDeref 1) ...))`) and checks inline `Asm` outputs, `"memory"` clobbers, and unextended `Asm` via `KS.api_ghost_check` (`SGhost (SInstr (IAsm ...))`), reporting `wkey_ghost_bad_use` errors when rejected. |
| `#223` | `src/kernel/internals/typing/ghost_cfg.ml` | `api_ghost_check_term` | Replaces `if fd.svar.vghost then ()` with termination-aware ghost-function checking: builds a file-wide `KS.gtfenv` recording each ghost function's body (`SWhileVar` for `AVariant`-annotated `Loop`, `SWhile` for unannotated `Loop` or non-variant CFG cycles cutting only natural back-edges of `AVariant` loops), `Annotations.decreases`, and unconditional `Annotations.terminates` / non-`noreturn` status, and rejects via `alteredCFG` whenever `KS.api_ghost_check_term gi tfe (SGhost (SInstr (ICall fid)))` returns `false`. |
| `#224` | `plugins/reduc/src/value2acsl.ml`, `plugins/reduc/src/misc.ml` | `api_value2acsl`, `api_ext_bits` | Delegates float `Ival` translation to `KS.api_value2acsl (IFloat ...)` (and `KS.api_ext_bits` for pure-NaN `(None, true)` intervals), emitting `\is_NaN(t)` or `\is_NaN(t) || range` via `Logic_env.find_all_logic_functions "\\is_NaN"` instead of `Logic_const.pfalse`. In `misc.ml`, `assert_and_validate` refuses to validate a syntactic `Pfalse` as `True`. |
| `#225` | `plugins/reduc/src/value2acsl.ml` | `api_value2acsl` | Uses the exact dyadic rationals `KS.PGeQ q` / `KS.PLeQ q` computed by `KS.api_value2acsl` (proved equal to Flocq `B2R` by `float_bound_exact`) and formats `q = qnum / 2^k` as an exact decimal `LReal` literal directly inside `value2acsl.ml` (leaving `logic_const.ml` untouched), fixing both standard (`1.0/3.0`) and RTE (`1e308`) inward-rounding unsoundness. |
| `#226` | `plugins/reduc/src/value2acsl.ml` | `api_value2acsl` | Delegates small sets (`KS.ISmall`), bounded integer intervals (`KS.IItv`), and congruence predicates (`KS.PFloorModEq (m, r)`) to `KS.api_value2acsl`, emitting `(te - rem) % modulo == 0` instead of the unsound truncating `te % modulo == rem`. |

## 3. Offline Verification Results (`check_kernelspec.py`)

Executed offline (`--network=none`) via [`../reproducers/kernelspec/check_kernelspec.py`](../reproducers/kernelspec/check_kernelspec.py) on `framac-dropin-src:local` (`438c6df4c2`), with `-wp-cache none` on every WP run:

| Run | Defects Sound | Controls Sound | Crashes | Timeouts |
| --- | --- | --- | --- | --- |
| Native (`438c6df4c2`) | `0 / 11` (all 9 issues + `#222` asm + `#225` RTE reproduce) | `9 / 9` | `0` | `0` |
| Patched (`non_eva_patch` + `v4_patch --only kernelspec`) | `11 / 11` (9/9 issues fixed) | `9 / 9` | `0` | `0` |

Case-by-case summary (native -> patched):

- `#212` `212_cycle_memo_order`: `report_D_valid=True, order1_D=CValid, order2_D=CValidUnderHyp` -> `report_D_valid=False, order1_D=CValidUnderHyp, order2_D=CValidUnderHyp` (control `212_cycle_memo_order_ctrl`: order-consistent on both).
- `#213` `213_classify_invalid_under_hyp`: `rc=0, error_classified=False` -> `rc=1, error_classified=True` (control `213_classify_invalid_under_hyp_ctrl`: `review_classified=True` on both).
- `#214` `214_callsite_fptr_proxy`: `Pos_valid=True, Pos_unproved=False` -> `Pos_valid=False, Pos_unproved=True` (control `214_callsite_fptr_proxy_ctrl`: `Pos_valid=False, Pos_unproved=True` on both).
- `#215` `215_false_reachable_dead`: `pP=CInvalidButDead, dead_report=True, bug_report=False` -> `pP=CInvalid, dead_report=False, bug_report=True` (control `215_false_reachable_dead_ctrl`: `pP=CInconsistent, unsound_report=True` on both).
- `#222` `222_ghost_builtin_write`: `rc=0, ghost_bad_use=False, X1_valid=True` -> `rc=1, ghost_bad_use=True, X1_valid=False` (control `222_ghost_builtin_write_ctrl`: `rc=0, X1_valid=True, rte_valid=True` on both).
- `#222` `222_ghost_asm_write`: `rc=0, ghost_bad_use=False` -> `rc=1, ghost_bad_use=True`.
- `#223` `223_ghost_nonterm_call`: `rc=0, rejected=False, NZ_dead=True` -> `rc=1, rejected=True, NZ_dead=False` (control `223_ghost_nonterm_call_ctrl`: `rc=1, rejected=True, NZ_dead=False` on both).
- `#224` `224_reduc_nan_false`: `has_reduc_false=True, wp_proved_0_of_1=False` -> `has_reduc_false=False, wp_proved_0_of_1=True` (control `224_reduc_nan_false_ctrl`: `has_reduc_false=False, wp_proved_0_of_1=True` on both).
- `#225` `225_reduc_float_bound_inward`: `unsound_valid=True, inward_333=True` -> `unsound_valid=False, inward_333=False` (control `225_reduc_float_bound_inward_ctrl`: `unsound_valid=False` on both).
- `#225` `225_reduc_float_bound_inward_rte`: `unsound_valid=True, inward_1e308=True` -> `unsound_valid=False, inward_1e308=False`.
- `#226` `226_reduc_congruence_negative`: `unsound_valid=True, trunc_mod=True, floor_mod=False` -> `unsound_valid=False, trunc_mod=False, floor_mod=True` (control `226_reduc_congruence_negative_ctrl`: `unsound_valid=False` on both).

## 4. Upstream `ptests` Regression Audit (Native vs. Patched)

Executed `./dev/test.sh -p plugins/report/tests/report tests/spec tests/syntax plugins/eva/tests/value` offline on native vs. `non_eva_patch` + `v4_patch --only kernelspec` (`5,314` result files excluding Dune `.merlin-conf`/`.eobjs` and timing/flamegraph artifacts):

| Suite | Result files | Identical | Changed | Attribution |
| --- | --- | --- | --- | --- |
| `plugins/report/tests/report` | `63` | `61` | `2` | `hyp.0.res.log` (`one_hyp.ml`) and `hyp.1.res.log` (`several_hyps.ml`): expected soundness improvement from `Kernel_spec_core_rocq.hconj_v` (`Valid_but_dead` / `Unknown_but_dead` hypotheses downgrade non-dead dependents from `[ Valid ]` to `[ Partial ]`). All other tests (`classify.c`, `csv.c`, `multi_emitters`, `no_hyp`, `projectified_status`) are byte-identical. |
| `tests/spec` | `1010` | `1008` | `2` | `abrupt.0.res.log` (`#245` `cfg.ml` switch simplification) and `bts0283.0.res.log` (`#243` `cabs2cil.ml` conditional `tmp`), both from `non_eva_patch`. **0 diffs from `kernelspec.patch`.** |
| `tests/syntax` | `2152` | `2152` | `0` | **100% byte-identical** (including all `ghost_*` tests). |
| `plugins/eva/tests/value` | `2089` | `2081` | `8` | `alias.5`, `cast.0`, `deep_conditionals.0`, `local.0`, `overflow_cast_float_int.0`, `ptr_relation.{1,2}`, `small_conditionals.0` -- all 8 from `non_eva_patch` (`#243` `cabs2cil.ml` / `#194` `alarms.ml`). `dead_statuses.0.res.log` is byte-identical because `"Call Preconditions"` uses `KS.hconj_up` (`proxy_v`). **0 diffs from `kernelspec.patch`.** |

Total unexpected regressions across all `5,314` files: **0**.

## 5. Candid Boundaries & Remaining TCB

- **Unchanged upstream design choices**: `infer_assigns.ml`, `populate_spec.ml`, and `asm_contracts.ml` (model-only design choices documented in [`../../../kernel-spec-verified/README.md`](../../../kernel-spec-verified/README.md)) are deliberately outside `kernelspec.patch`.
- **Ghost calls to external/undefined ghost functions**: `ghost_cfg.ml` checks termination of all defined ghost functions in the AST (including loops, CFG cycles, and direct/mutual recursion). Undefined ghost functions declared only via `GFunDecl` with an `assigns` specification remain checked by `ghost_accesses.ml` (`vglob_aux` / `vassigns`).
- **Remaining TCB**: OCaml 5.5.2 compiler/runtime, Zarith 1.14, shared `zarith_shim.ml` (121 LoC), Dune build system, Alt-Ergo/Z3 external solvers, unpatched Frama-C kernel/Eva/WP code outside the 9 patched files, and the thin OCaml AST/status marshaling wrappers documented in Section 2.
