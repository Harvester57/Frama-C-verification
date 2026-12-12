# Trusted Computing Base Audit: `glue_v10_patch` (Layer v10b Glue Upgrade)

This audit documents the unverified OCaml glue boundary, static anti-dummy-glue guarantees, and extracted Rocq core traceability for `dropin-integration/glue_v10_patch/` (Layer v10b), applied additively on top of the 14-layer 50-core Frama-C `35.0~~dev` stack (`kernel_patch` through [`../eva_tail_v10_patch/README.md`](../eva_tail_v10_patch/README.md)).

## 1. Zero New Libraries, Zero `dune` Edits, Zero Vendored Cores

Layer v10b introduces **no** `src/verified_*_cores/` library directory and modifies **no** `dune` files. All `10` verified cores called by the `8` sub-patches are already compiled read-only by earlier drop-in layers (`non_eva_patch`, `v4_patch`, `v6_patch`, and `engine_patch`), with updated extracted artifacts picked up automatically from:

- [`../../parser-verified/README.md`](../../parser-verified/README.md) (`parser_core_rocq.ml{,i}`: `213` Theorems [`+2`], `0` `Admitted`, `0` custom axioms)
- [`../../taint-verified/README.md`](../../taint-verified/README.md) (`taint_core_rocq.ml{,i}`: `287` Theorems [`+10`], `0` `Admitted`, `0` custom axioms)
- [`../../kernel-stdlib-aux-verified/README.md`](../../kernel-stdlib-aux-verified/README.md) (`kernel_stdlib_aux_core_rocq.ml{,i}`: `412` Theorems [`+6`], `203` `api_*` ops [`+2`], `0` `Admitted`, `0` custom axioms)

Zero extracted `.ml` or `.mli` files are vendored inside `dropin-integration/glue_v10_patch/`. Every one of the `10` extracted cores (`Rte_core`, `WpVc_core`, `Cil_core`, `AcslTyping_core`, `CilTransform_core`, `Parser_core`, `KernelSpec_core`, `FromPdgSlicing_core`, `KernelStdlibAux_core`, `Taint_core`) is audited by [`./glue_v10_report.py`](./glue_v10_report.py) for `0` `Obj.magic`, `0` `assert false`, `0` physical equality (`==`), and `0` mutable references.

## 2. Sub-Patch Disjointness & Forbidden Path Boundaries

The `8` sub-patches under `dropin-integration/glue_v10_patch/patches/` touch `15` upstream files total, are 100% pairwise file-disjoint, and are strictly disjoint from:

- `src/lib/utils/hptmap.ml` and `src/lib/utils/hptset.ml`
- `plugins/verified_eva_domains/**`
- All `8` upstream files patched by [`../eva_tail_v10_patch/README.md`](../eva_tail_v10_patch/README.md)
- All `dune` files across the Frama-C source tree

Sub-patch ownership:

1. [`./patches/rte_glue_v10.patch`](./patches/rte_glue_v10.patch) (`3` files): `src/kernel/services/ast_data/alarms.ml`, `plugins/rte/src/visit.ml`, `plugins/rte/src/rte.ml`.
2. [`./patches/wp_tac_glue_v10.patch`](./patches/wp_tac_glue_v10.patch) (`3` files): `plugins/wp/src/TacCompute.ml`, `plugins/wp/src/TacSplit.ml`, `plugins/wp/src/WpTac.ml`.
3. [`./patches/cil_acsl_glue_v10.patch`](./patches/cil_acsl_glue_v10.patch) (`3` files): `src/kernel/services/ast_queries/cil.ml`, `src/kernel/services/ast_queries/logic_utils.ml`, `src/kernel/internals/typing/cabs2cil.ml`.
4. [`./patches/kernel_180_fix.patch`](./patches/kernel_180_fix.patch) (`1` file): `src/kernel/internals/typing/translate_lightweight.ml`.
5. [`./patches/parser_v4_glue_v10.patch`](./patches/parser_v4_glue_v10.patch) (`1` file): `src/kernel/internals/parsing/logic_lexer.mll`.
6. [`./patches/kernelspec_fps_v4_glue_v10.patch`](./patches/kernelspec_fps_v4_glue_v10.patch) (`2` files): `src/kernel/services/ast_data/property_status.ml`, `plugins/pdg/src/ctrlDpds.ml`.
7. [`./patches/ksa_v6_glue_v10.patch`](./patches/ksa_v6_glue_v10.patch) (`1` file): `src/kernel/services/ast_transformations/variadic/standard.ml`.
8. [`./patches/taint_engine_glue_v10.patch`](./patches/taint_engine_glue_v10.patch) (`1` file): `plugins/eva/src/utils/engine_taint_hooks.ml`.

## 3. Anti-Dummy-Glue Static Enforcement

[`./glue_v10_report.py`](./glue_v10_report.py) (`check-composition`) and [`../tests/test_glue_v10_patch.py`](../tests/test_glue_v10_patch.py) statically enforce across all added lines of all `8` sub-patches:

- **Zero** `unit -> bool` constant probes.
- **Zero** hardcoded dummy witnesses or discarded `let _ = <core_rocq>` calls.
- **Zero** `ignore` calls on extracted Rocq outputs.
- **Zero** dead-coded branches (`then X else X`).
- **38/38** expected live Rocq symbols and hardened guards verified across all `8` sub-patches.

## 4. Live-Data Rocq Hook Traceability Matrix

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Issue / Target | Sub-patch | Upstream File & Function | Extracted Rocq Symbol(s) / Fix (Live Inputs) |
| :--- | :--- | :--- | :--- |
| `#192` (typedef `float_to_int`) | `rte_glue_v10` | `plugins/rte/src/visit.ml`, `plugins/rte/src/rte.ml` | `Rte_core_rocq.api_cast_node`, `api_f2i`, `ik_bits`, `api_f64_of_bits`, `api_f32_of_bits` (passes un-unrolled `TNamed` and bitfield width directly to Rocq) |
| `#193` (`TEnum` `float_to_int`) | `rte_glue_v10` | `plugins/rte/src/visit.ml`, `plugins/rte/src/rte.ml` | `Rte_core_rocq.api_cast_node`, `api_f2i` (dispatches `TEnum` and typedef-wrapped `TEnum` through Rocq) |
| `#194` (rounded `Float_to_int` predicate) | `rte_glue_v10` | `src/kernel/services/ast_data/alarms.ml` | `Rte_core_rocq.api_create_pred` (passes live `AFloatToInt (re, n, rb)` and decodes returned `PRel` into `Logic_const.prel`) |
| `#195` (zero-length array `mem_access`) | `rte_glue_v10` | `plugins/rte/src/rte.ml` | `Rte_core_rocq.api_lval_assertion` (translates live `lv`, `Kernel.SafeArrays.get ()`, and `remove_trivial` as sole authority for `Alarms.Memory_access`) |
| `#231` (`TacCompute` ITE split) | `wp_tac_glue_v10` | `plugins/wp/src/TacCompute.ml` | `Wp_vc_core_rocq.api_tac_compute_ite` (encodes live `(c, a, b)` with `F.lc_closed` + live slot IDs; decodes returned `(guard, repl)` branches into `Tactical.rewrite`) |
| `#232` (`TacSplit` XOR split) | `wp_tac_glue_v10` | `plugins/wp/src/TacSplit.ml` | `Wp_vc_core_rocq.api_tac_split` (encodes live `FXor (x, y)` and decodes all 3 returned subgoals `Or`/`Necessity`/`Sufficiency` into `Tactical.split`, preserving v4 `#300`) |
| `#233` (`WpTac` `s_cnf_xor`) | `wp_tac_glue_v10` | `plugins/wp/src/WpTac.ml` | `Wp_vc_core_rocq.api_tac_nf_xor` (encodes live `FXor (p, q)` and decodes both returned CNF clauses directly in `s_cnf_xor`) |
| `#199` (signed overflow constant folding) | `cil_acsl_glue_v10` | `src/kernel/services/ast_queries/cil.ml` | `Cil_core_rocq.eval_unop`, `eval_binop` (live `Cil_core_rocq.machdep` from `Machine.Sizeof`/`Alignof`/`char_is_unsigned`/`little_endian`) |
| `#200` (UB-absorbing folds) | `cil_acsl_glue_v10` | `src/kernel/services/ast_queries/cil.ml` | `Cil_core_rocq.fold_strict`, `never_ub` (live `0 * e`, `e * 0`, `0 << e`, `0 & e`, `e & 0`, `e && 0`, `e \|\| nonzero` over live translated `Cil_core_rocq.expr`) |
| `#210` (`LAnd`/`LOr` boolean normalization) | `cil_acsl_glue_v10` | `src/kernel/services/ast_queries/cil.ml` | `Cil_core_rocq.fold_bin`, `never_ub`, `conv_ik` (`IBool`) for `LAnd`/`LOr` folding, short-circuiting, UB preservation, and `0`/`1` normalization |
| `#236` (float-literal-to-`Lreal` cast stripping) | `cil_acsl_glue_v10` | `src/kernel/services/ast_queries/logic_utils.ml` | `Acsl_typing_core_rocq.api_numeric_coerce`, `q_of_mant_exp`, `dec_value`, `inject_Z` (live `lreal` from `r.r_literal` and IEEE-754 bounds via `api_numeric_coerce ToReal (CTCastF (rfk, lr))`) |
| `#239` (`is_same_behavior` `b_allocation`) | `cil_acsl_glue_v10` | `src/kernel/services/ast_queries/logic_utils.ml` | `Acsl_typing_core_rocq.api_is_same_behavior` (interns live `b_name`/`b_assumes`/`b_requires`/`b_post_cond`/`b_assigns`/`b_allocation` into `AT.behavior`) |
| `#243` (conditional `ASet` target-type forwarding) | `cil_acsl_glue_v10` | `src/kernel/internals/typing/cabs2cil.ml` | `Cil_transform_core_rocq.api_lower`, `api_collapse` (encodes live `(lvt, tresult, t2, t3)` into `CT.ikind` including `KBits`, lowers `RCond`, checks `api_collapse`) |
| `#180` (`__attribute__((private))`/`((public))` on formal) | `kernel_180_fix` | `src/kernel/internals/typing/translate_lightweight.ml` (`find_matching_predicate`) | Upstream kernel fix: skips 0-ary non-predicate logic constants registered by Eva's `Taint_domain` while preserving valid declspec predicates and `-eva-secure-flow` qualifiers |
| `#339` (`pop_lex_state` single-frame pop) | `parser_v4_glue_v10` | `src/kernel/internals/parsing/logic_lexer.mll` | Removes manual `pop_one_state` workaround; routes `(`, `)`, `{`, `}`, `[`, `]`, `[\|`, `\|]` directly through `step_pc_state PC.ATokLParen` / `PC.ATokRParen` -> fixed `Parser_core_rocq.pop_lex_state` |
| `#212` (cyclic property graph consolidation) | `kernelspec_fps_v4_glue_v10` | `src/kernel/services/ast_data/property_status.ml` (`ks_consolidate_small`) | Raises `KS.api_consolidate` cap from `64` to `1024` nodes with hypothesis deduplication and branching-excess guard (`<= 64` unconditional, `65..1024` when `branch_excess <= 14`) |
| `bug_stale_status_after_tuning_revert` | `kernelspec_fps_v4_glue_v10` | `src/kernel/services/ast_data/property_status.ml:65` (`Emitter_with_properties.hash`) | Replaces mutable structural `Caml_hashtbl.hash x.emitter` with immutable `Usable_emitter.hash x.emitter`, restoring OCaml `Hashtbl` invariants on tuning-parameter revert |
| `#316` (CFG predecessors beyond 500 stmts) | `kernelspec_fps_v4_glue_v10` | `plugins/pdg/src/ctrlDpds.ml` (`build_preds_tbl`) | Removes `500`-stmt unverified fallback entirely; uses full-CFG `Fps_rocq.api_cfg_preds` up to `2048` stmts and O(N+E) target-bucketed `Fps_rocq.api_cfg_preds` above `2048` |
| `#412` (symbolic variadic ACSL plans) | `ksa_v6_glue_v10` | `src/kernel/services/ast_transformations/variadic/standard.ml` | Routes `%.*s`/`%.Ns` preconditions through `Kernel_stdlib_aux_core_rocq.api_var_printf_s_precond_plan` and `scanf` return-guarded `\initialized` postconditions (excluding `%n`) through `api_var_scanf_init_plan` |
| `#34` / `#48` (taint cache-key & conservative merge) | `taint_engine_glue_v10` | `plugins/eva/src/utils/engine_taint_hooks.ml` (`must_merge`) | Formally proves `#34` `Mem_exec` cache-key extension invariant in `TaintEngineHooks.v` and hardens `Kernel_function.find_from_sid` `Not_found` in `must_merge` to return `true` (always sound conservative merge) |
<!-- END GENERATED: hooks-1 -->

## 5. Residual Unverified Adapter Trust Assumptions

- **AST/type/term/graph marshaling at each OCaml call site.** Each upgraded call site translates live Frama-C AST, type, term, or graph inputs into the algebraic types of the corresponding extracted Rocq core and consumes the returned decision or symbolic plan directly without ignoring outputs or falling back to constant probes.
- **Kernel crash `#180` (`translate_lightweight.ml`) and `bug_stale_status_after_tuning_revert` (`property_status.ml:65`).** Both fixes resolve OCaml kernel invariant violations (`Assert_failure` on 0-ary `Logic_builtin` constants and mutable-field `Hashtbl` hashing of `Usable_emitter`) and are validated by paired native-vs-patched C reproducers plus full upstream `ptests`.
