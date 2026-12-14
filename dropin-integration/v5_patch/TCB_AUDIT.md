# Trusted Computing Base Audit: Unified Drop-In v5 Layer

This audit documents the trusted computing base (TCB), verified-core call-site routing, C runtime theorem correspondences, file boundaries, and candid limitations of `dropin-integration/v5_patch/`, which wires three additional Rocq-verified cores (`Eacsl_core`, `EacslExt_core`, and `SpecializedPlugins_core`) into Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) on top of [`../kernel_patch/`](../kernel_patch/verified-kernel.patch), [`../engine_patch/`](../engine_patch/README.md), [`../non_eva_patch/`](../non_eva_patch/README.md), and [`../v4_patch/`](../v4_patch/README.md) to form a single **28-core unified Frama-C build**.

Detailed per-subsystem call-site and runtime audits live in:
- [`./notes/eacsl_tcb.md`](./notes/eacsl_tcb.md)
- [`./notes/eacsl_ext_tcb.md`](./notes/eacsl_ext_tcb.md)
- [`./notes/specialized_aorai_inst_imp_tcb.md`](./notes/specialized_aorai_inst_imp_tcb.md)
- [`./notes/specialized_analysis_tcb.md`](./notes/specialized_analysis_tcb.md)

## 1. Rocq-Verified Cores Linked in `frama-c.verified_v5_cores`

Three extracted OCaml cores and one byte-identical `zarith_shim.ml` (copied read-only from `fval-verified/rocq/zarith_shim.ml`) are installed into `src/verified_v5_cores/` by [`./apply_v5_patch.sh`](./apply_v5_patch.sh) and compiled as `(public_name frama-c.verified_v5_cores)` ([`./verified_v5_cores.dune`](./verified_v5_cores.dune)), re-exported through `frama-c.fclib` alongside `frama-c.verified_non_eva_cores` and `frama-c.verified_v4_cores` via [`./patches/lib_reexport.patch`](./patches/lib_reexport.patch). None of the three v5 cores references `Float_shim`, so `frama-c.verified_v5_cores` introduces zero C stubs and zero linker symbol collisions with `frama-c.verified_cores`.

| Stage | Extracted module | Issues fixed | Proved statements | `Admitted` |
| :--- | :--- | :--- | ---: | ---: |
| [`../../eacsl-verified/`](../../eacsl-verified/README.md) | `eacsl_core_rocq` | 10 (`#182`--`#191`) | 256 | 0 |
| [`../../eacsl-ext-verified/`](../../eacsl-ext-verified/README.md) | `eacsl_ext_core_rocq` | 28 (`#254`--`#281`) | 146 | 0 |
| [`../../specialized-plugins-verified/`](../../specialized-plugins-verified/README.md) | `specialized_plugins_core_rocq` | 36 (`#342`--`#377`) | 416 | 0 |
| **Total (`v5_patch`)** | **3 cores** | **74 live issues** | **818** | **0** |

All three extracted cores are audited in their stage directories for zero `Admitted`, zero custom axioms, zero `Obj.magic`, zero `assert false`, zero physical equality (`==`), and zero mutable references.

## 2. Pairwise File-Disjoint Sub-Patches & Footprint

`dropin-integration/v5_patch/` is composed of five strictly pairwise file-disjoint sub-patches with **0 file overlap** among themselves and **0 overlap** with `kernel_patch`, `engine_patch`, `non_eva_patch`, or `v4_patch` outside the single sequentially layered `src/lib/dune`:

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Sub-patch | Upstream surface | Files | Delta | Routed Rocq symbols / runtime theorems |
| :--- | :--- | ---: | :--- | :--- |
| [`./patches/lib_reexport.patch`](./patches/lib_reexport.patch) | `src/lib/dune` | 1 | `+1/-1` | Re-exports `frama-c.verified_v5_cores` |
| [`./patches/eacsl_ocaml.patch`](./patches/eacsl_ocaml.patch) | `plugins/e-acsl/src/*` | 26 | `+543/-82` | 27 `Eacsl_core_rocq` + 41 `Eacsl_ext_core_rocq` symbols (`68` total) |
| [`./patches/eacsl_runtime.patch`](./patches/eacsl_runtime.patch) | `plugins/e-acsl/share/e-acsl/*` | 12 | `+288/-100` | 12 C runtime defect fixes with 1-to-1 Rocq theorem correspondence (`#183`, `#190`, `#254`, `#273`--`#281`) |
| [`./patches/specialized_aorai_inst_imp.patch`](./patches/specialized_aorai_inst_imp.patch) | `plugins/{aorai,instantiate,acsl-importer}/src/*` | 21 | `+400/-119` | 71 `Specialized_plugins_core_rocq` symbols |
| [`./patches/specialized_analysis.patch`](./patches/specialized_analysis.patch) | `plugins/{inout,callgraph,loop_analysis,nonterm,volatile,security_slicing,constant_propagation}/src/*` | 20 | `+392/-87` | 65 `Specialized_plugins_core_rocq` symbols |
| **Total** | **5 pairwise disjoint sub-patches** | **80** | **`+1,624/-389`** | **`200` distinct Rocq symbols + 12 C runtime theorem correspondences** |
<!-- END GENERATED: hooks-1 -->

### 2.1 Issue Rows of `./patches/eacsl_ocaml.patch` (`#182`, `#260`--`#262`)

Each row names the upstream functions the patch changes for one issue, as a reading of the patch's hunks finds them. `../../tools/ledger/ablation_tier2.py` locates an issue's hunks from these rows; a function the patch adds is marked new.

<!-- BEGIN GENERATED: hooks-2 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Extracted Rocq Symbol(s) |
| :--- | :--- | :--- |
| `#182` | `plugins/e-acsl/src/code_generator/translate_terms.ml` (`constant_to_exp_old`, new helper `verified_kfloat`), `plugins/e-acsl/src/interlang/interlang_trans.ml` (`compile_context_insensitive`) | `Eacsl_core_rocq.api_emit_literal`, `Eacsl_core_rocq.api_c_feq` |
| `#260` | `plugins/e-acsl/src/code_generator/logic_functions.ml` (`Gen_functions` and its `Params_and_ret_ty` key, `function_to_exp`, `app_to_exp`) | `Eacsl_ext_core_rocq.select_body_ty`, `Eacsl_ext_core_rocq.logic_fn_body_ty_verified`, `Eacsl_ext_core_rocq.c_arith_ty_eqb` |
| `#261` | `plugins/e-acsl/src/analyses/inductive.ml` (`solve` in `mk_var_subst`) | `Eacsl_ext_core_rocq.mode_invert_complete_verified` |
| `#262` | `plugins/e-acsl/src/analyses/inductive.ml` (`flush_conds` in `extract_ctor`, its new `eqs_first` order) | `Eacsl_ext_core_rocq.eval_ctor_verified` |
<!-- END GENERATED: hooks-2 -->

## 3. Syntactic Plumbing & Candid TCB Boundaries

Everything outside the three extracted Rocq modules remains in the unverified TCB and is explicitly audited below:

1. **OCaml marshaling adapters:** Thin conversion glue between Frama-C AST/CIL/ACSL/Eva/PDG/Alarms data structures and the pure Rocq representations (`Z.t`, algebraic AST/predicate/range/graph projections).
2. **Dune library declarations:** Adding `frama-c.verified_v5_cores` to `(libraries ...)` in `src/lib/dune` (via `re_export`) and the 11 v5 plugin `src/dune` files (`e-acsl`, `aorai`, `instantiate`, `acsl-importer`, `inout`, `callgraph`, `loop_analysis`, `nonterm`, `volatile`, `security_slicing`, `constant_propagation`).
3. **E-ACSL C runtime (`eacsl_runtime.patch`):** C source and header changes under `plugins/e-acsl/share/e-acsl/` are not extracted from Rocq; each fix is audited 1-to-1 against its corresponding `refute_buggy_*` / `fixed_*_satisfies_spec` theorem pair and validated live on both `segment` and `bittree` memory models under `gcc`, `gcc -fsanitize=undefined`, and `clang`.
4. **E-ACSL OCaml boundaries (`eacsl_ocaml.patch`):**
   - `code_generator/env.{ml,mli}` preserves upstream LIFO `post_stmts` ordering by default and introduces `?(append=false)` used strictly by `temporal.ml` (`#271`) so temporal post-statements execute after `store_block`.
   - `analyses/inductive.ml` (`#261`) rejects integer-division inversion cleanly with a warning rather than generating unsound checks.
5. **Specialized plugin boundaries (`specialized_aorai_inst_imp.patch`, `specialized_analysis.patch`):**
   - `aorai/src/aorai_utils.ml` provides a local `make_binop` wrapper for Aorai's pure transition guards so Aorai still folds `cmp && 0 -> 0` and `cmp || 1 -> 1` to prune dead transitions (`declared_function.0`, `floats.0`, `logical_operators.0`, `serial.0`, `test_recursion5.0`) while `non_eva_patch/verified-non-eva.patch` soundly leaves `LAnd(e1, 0)` and `LOr(e1, nonzero)` unfolded for general non-trivial `e1` per `Cil_core`.
   - `constant_propagation/src/api.ml` scopes Eva alarm refusal (`#377`) to alarms matching sub-expressions/lvalues of the folded candidate, and emits C99 hex float literals (`%h`) only when `%.12g` fails to round-trip bit-identically (`#376`).
   - `loop_analysis/src/region_analysis.ml` (`#368`) pairs `N.Set.mem pred tset` with `visited`/`visiting` cycle guards so unreachable loops terminate cleanly without stack overflow.
6. **Toolchain and external provers:** OCaml `5.5.2`, `ocamllex`, `menhir`, Zarith `1.14`, shared `zarith_shim.ml` (121 LoC), Dune, `gcc 14.2.0`, `clang 19.1.7`, GMP, Why3, Alt-Ergo, Z3, and all unpatched Frama-C kernel/plugin code remain in the TCB.
