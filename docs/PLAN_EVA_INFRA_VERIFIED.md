# Verification Plan: Eva Infrastructure (`EvaInfra_core`)

## 1. Scope and Upstream Targets

This stage formally verifies the remaining core infrastructure of Frama-C 34.0~beta / master (`438c6df4`) Eva across 15 upstream OCaml modules (4,259 LoC total):

- **Eva AST and CFG Automata** (`plugins/eva/src/ast/`):
  - `eva_ast_types.ml` (119), `eva_ast_typing.ml` (52), `eva_ast_builder.ml` (266), `eva_ast_utils.ml` (389), `eva_ast_deps.ml` (88), `eva_automata.ml` (392)
- **Typing, Widening, Annotations, Results, and Red Statuses** (`plugins/eva/src/utils/`):
  - `eval_typ.ml` (188), `widen.ml` (541), `eva_annotations.ml` (475), `results.ml` (789), `eva_results.ml` (183), `red_statuses.ml` (192)
- **Cvalue Queries and Builtin Dispatch** (`plugins/eva/src/domains/cvalue/`):
  - `cvalue_queries.ml` (182), `builtins.ml` (303), `builtins_misc.ml` (42) (plus `Frama_C_abstract_cardinal`/`min`/`max` from `builtins_split.ml`)

All 15 modules were audited byte-identically between `framac-analysis:latest` (34.0~beta) and `framac-master-audit:438c6df4` (35.0~~dev).

## 2. Unified Track B Verification Architecture

The Rocq theory `EvaInfraVerified` under [eva-infra-verified/rocq/](../eva-infra-verified/rocq/) compiles on Track B (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`), composing read-only on `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified`:

| Module | Upstream Targets | Core Proved Properties |
|---|---|---|
| [EvaAstSpec.v](../eva-infra-verified/rocq/EvaAstSpec.v) | `eva_ast_{types,typing,builder,utils,deps}.ml` | Qualifier-stripping `Build.lval`, typedef-unrolling `Build.field`, IEEE 754 `NaN`-safe `normalize_condition`, C99 `const_fold` (`LAnd`/`LOr` normalization + single binary32 rounding), structural equality/hash congruence, `deps_of_exp` non-interference |
| [EvaAutomata.v](../eva-infra-verified/rocq/EvaAutomata.v) | `eva_automata.ml` | Strict `wto_priority` (`LoopHead > Some stmt > None`), Bourdoncle `wto_index_diff` entry/exit invariants, `is_back_edge`, total `loop_stmt`, CFG reachability and `Enter`/`Leave` scope balance |
| [EvalTypWiden.v](../eva-infra-verified/rocq/EvalTypWiden.v) | `eval_typ.ml`, `widen.ml`, `eva_annotations.ml` | `range_lower_bound`/`range_upper_bound`/`range_inclusion` bounds, guarded `ik_attrs_range` and `refine_fun_ptr`, alignment- and pointer-aware `need_cast`, sorted widening threshold soundness/termination, `Error_Top`-safe `dynamic_bases_of_lval`, injective `SplitTermAnnotation` codec, flow-annotation order preservation |
| [ResultsQueries.v](../eva-infra-verified/rocq/ResultsQueries.v) | `results.ml`, `eva_results.ml`, `red_statuses.ml`, `cvalue_queries.ml` | `Response.consolidated` `Top` fidelity, `is_empty` vs `is_reachable` duality, `is_bottom` inner-evaluation check, total `by_callstack`, arity-checked `callee`, `IPReachable`-preserving `Eva_results` round-trip, `Kglobal` + `\at` red-status coherence, non-conflating aggregate `backward_location` |
| [BuiltinsDispatch.v](../eva-infra-verified/rocq/BuiltinsDispatch.v) | `builtins.ml`, `builtins_misc.ml`, `builtins_split.ml` | Typedef-unrolling `inconsistent_builtin_typ`, safe extra-argument `compute_arguments`, `clobbered_set`-preserving `process_result`, bottom-filtering `States`, scalar/`V.bottom`-guarded `Frama_C_assert`, total `Frama_C_abstract_cardinal`/`min`/`max` |
| [EvaInfraApi.v](../eva-infra-verified/rocq/EvaInfraApi.v) | Extraction boundary | Total `Z`/`bool`/ADT `api_*` operations (both verified and `_upstream` models) |
| [EvaInfraCompCertBridge.v](../eva-infra-verified/rocq/EvaInfraCompCertBridge.v) | CompCert 3.18 bridge | Direct bridge (zero manual mirrors) to `compcert.lib.{Integers,Floats}`, `compcert.common.Memory`, and `compcert.cfrontend.{Cop,Clight,ClightBigstep}` |
| [NegativeWitnesses.v](../eva-infra-verified/rocq/NegativeWitnesses.v) | Live defects `#140`..`#153` | Formal `refute_*` and `fixed_*_satisfies_spec` theorem pairs for all 14 confirmed live Frama-C defects |
| [Extract.v](../eva-infra-verified/rocq/Extract.v) | Audit and extraction | `Print Assumptions` for every `Theorem` + OCaml extraction to `eva_infra_core_rocq.{ml,mli}` |

## 3. Confirmed Live Defects (`#140`..`#153`)

All 14 defects below were reproduced live on Frama-C 34.0~beta (`framac-analysis:latest`), verified byte-identical in upstream master (`438c6df4`), checked against `#1`..`#139` for zero duplicates, and filed on `Harvester57/Frama-C-verification` with label `upstream-pending`:

| Issue | Stem | Class | Upstream Location | Summary |
|---|---|---|---|---|
| `#140` | `normalize_condition_nan` | Soundness | `eva_ast_builder.ml:250-256` | Inverts IEEE 754 float order comparisons, dropping `NaN` and eliminating reachable branches under `-warn-special-float none` |
| `#141` | `const_fold_land_and_double_round` | Soundness | `eva_ast_utils.ml:287,343-346` | `LAnd`/`LOr` returns unnormalized/wrong-typed operand (`fold_to_integer = 42` for `1 && (int*)42`); `int64 -> float` double-rounds by 1 ULP |
| `#142` | `build_field_typedef_crash` | Crash | `eva_ast_builder.ml:210-217,229-230` | `Build.field` raises `Assert_failure` on typedef'd structs; `Build.lval` fails to strip qualifiers |
| `#143` | `eval_typ_need_cast_pointer_alarms` | Soundness | `eval_typ.ml:180-188` | `need_cast` strips pointer-alignment and int-to-pointer casts, suppressing `Unaligned_pointer` and `Invalid_pointer` alarms |
| `#144` | `eval_typ_bitfield_and_funptr_crash` | Crash | `eval_typ.ml:92-98,132-153` | `FRAMA_C_BITFIELD_SIZE(0)` crashes with `Invalid_argument` (`RC=125`); `refine_fun_ptr` raises `Assert_failure` on non-function types |
| `#145` | `widen_dynamic_top_crash` | Crash | `widen.ml:423-430` | `dynamic_bases_of_lval` calls `Addresses.Bits.fold_bases` without catching `Error_Top` on dynamic `widen_hints` over `Top` pointers |
| `#146` | `eva_annotations_cases_collision` | Bug | `eva_annotations.ml:208-239` | `SplitTermAnnotation` `export`/`import` collides string literal `"\\cases"` with `\cases` (`ConditionalCases`) |
| `#147` | `cvalue_queries_backward_aggregate_padding` | Soundness | `cvalue_queries.ml:115-150` | `backward_location` uses `Model.find` (`conflate_bottom:true`) on aggregates, collapsing initialized padded structs to `BOTTOM` |
| `#148` | `eva_results_roundtrip_dead_to_valid` | Soundness | `eva_results.ml:137-138,144-183` | `get_results`/`set_results` drops `Property.IPReachable`, promoting `Valid_but_dead` false assertions to `Valid` |
| `#149` | `results_queries_bottom_empty_top_callee` | Soundness + Crash | `results.ml:121-125,256-266,494-498,591-601,753-755` | `is_empty` returns `true` on `Top`/`in_cvalue_state`; `is_bottom` ignores eval bottom; `by_callstack(in_cvalue_state)` raises `Assert_failure`; `callee` ignores args |
| `#150` | `red_statuses_kglobal_and_at_label` | Soundness | `red_statuses.ml:86-102` | `Red_statuses.is_red` returns `false` for invalid `Kglobal` initializer alarms and invalid `\at(_, L)` assertions |
| `#151` | `builtins_result_drops_clobbered` | Soundness | `builtins.ml:259,273` | `process_result` resets `Locals_scoping.clobbered_set` for `Result` builtins, missing `locals-escaping` and `!\dangling` alarms |
| `#152` | `builtins_typedef_fn_and_extra_args` | Crash | `builtins.ml:153-164,248-256,297-300` | `inconsistent_builtin_typ` raises `Assert_failure` on function-type `typedef` (`RC=125`); `compute_arguments` aborts on fn-ptr extra args |
| `#153` | `builtins_misc_assert_struct` | Soundness + Crash | `builtins_misc.ml:17-42` | `Frama_C_assert` crashes with `Self.fatal` (`RC=4`) on struct containing zero and silently reports `true` on uninitialized struct |

## 4. Verification and Differential Gates

1. **Rocq 6-gate offline verification** ([verify.sh](../eva-infra-verified/rocq/verify.sh)): source hygiene (zero holes/caches/CRLF/tabs/non-ASCII, byte-identical `zarith_shim.ml`), clean offline `dune build`, strict three-class `Print Assumptions` audit covering every `Theorem`, extraction hygiene + byte-identical comparison against committed `extracted/eva_infra_core_rocq.{ml,mli}`, OCaml interface + smoke test, and `NegativeWitnesses.v` cross-check against `diff_report.json`.
2. **Offline 5-part differential suite** ([run_diff.sh](../eva-infra-verified/diff/run_diff.sh)) inside `framac-analysis:latest`:
   - Part A: 4-way C99 oracle (`gcc`/`clang` x `-O2`/`-O0`) + ASan/UBSan clean.
   - Part B: All 14 live defect reproducers paired with controls.
   - Part C: Seeded generated C99 snippets testing `Results`, `Cvalue_queries`, `Red_statuses`, `Widen`, `Eva_automata`, and `builtins_misc`.
   - Part D: Direct OCaml API checks against `Eva__Eva_ast`, `Eva__Eval_typ`, `Eva__Widen`, `Eva__Results`, `Eva__Eva_results`, `Eva__Red_statuses`, `Eva__Builtins`.
   - Part E: Extracted `Eva_infra_core_rocq` replay on oracle lines, defect witnesses, and verified-vs-upstream contrasts.
3. **Host + Docker pytest suite** ([test_eva_infra_verified.py](../eva-infra-verified/tests/test_eva_infra_verified.py)) passing `pytest`, `ruff check`, and `mypy`.
