# Unified Drop-In v4: `WpBackend_core` Wiring & TCB Audit

This document audits the wiring and trusted computing base (TCB) of [`../patches/wpbackend.patch`](../patches/wpbackend.patch), which connects the Rocq-verified [`../../../wp-backend-verified/`](../../../wp-backend-verified/) core (`WpBackend_core`, Stage 42, issues `#299`--`#310`) into Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) layered cleanly on top of [`../../non_eva_patch/`](../../non_eva_patch/) and [`../patches/lib_reexport.patch`](../patches/lib_reexport.patch).

## 1. Linked Verified Core & File Boundary

- **Core module:** `Frama_c_verified_v4_cores.Wp_backend_core_rocq` copied verbatim (read-only) from [`../../../wp-backend-verified/rocq/extracted/wp_backend_core_rocq.ml`](../../../wp-backend-verified/rocq/extracted/wp_backend_core_rocq.ml) and [`../../../wp-backend-verified/rocq/extracted/wp_backend_core_rocq.mli`](../../../wp-backend-verified/rocq/extracted/wp_backend_core_rocq.mli) into `src/verified_v4_cores/` by [`../apply_v4_patch.sh`](../apply_v4_patch.sh).
- **Proof guarantees:** 281 proved Rocq 9.2 statements (138 theorems, 143 lemmas), 0 `Admitted`, 0 custom axioms, CompCert 3.18 bridge, zero `Obj.magic` / `assert false` / `==` / mutable references in extracted OCaml (see [`../../../wp-backend-verified/TCB_AUDIT.md`](../../../wp-backend-verified/TCB_AUDIT.md)).
- **Patched upstream files (15 files total, strictly inside allowed boundary):**
  - `src/lib/qed/dune`, `src/lib/qed/symbol.ml`
  - `plugins/wp/src/dune`, `plugins/wp/src/ProverScript.ml`, `plugins/wp/src/TacSplit.ml`, `plugins/wp/src/LogicUsage.ml`, `plugins/wp/src/ExportWhy3.ml`, `plugins/wp/src/Cfloat.ml`, `plugins/wp/src/wpo.ml`, `plugins/wp/src/ProofSession.ml`, `plugins/wp/src/cfgInfos.ml`, `plugins/wp/src/cfgCalculus.ml`, `plugins/wp/src/cfgInit.ml`, `plugins/wp/src/cfgInit.mli`, `plugins/wp/src/StmtSemantics.ml`
- **Zero-overlap guarantee:** Zero overlap with `kernel_patch/`, `engine_patch/`, `patches/{parser,kernelspec,fps}.patch`, `src/kernel/dune`, `src/lib/dune`, `src/kernel/internals/typing/cfg.ml`, or `plugins/wp/share/why3/`. All v3 `non_eva_patch` fixes in `Cfloat.ml` (`#162`), `ProverScript.ml` (`#235`), `TacSplit.ml` (`#232`), `cfgWP.ml` (`#221`), and `plugins/wp/src/dune` are preserved verbatim.

## 2. Issue-by-Issue Routing Table (`#299`--`#310`)

| Issue | Defect ID | Patched File(s) | Routed `Wp_backend_core_rocq` Symbol(s) | Adapter Summary |
|---|---|---|---|---|
| `#299` | `tac_nested_step_global` | `plugins/wp/src/ProverScript.ml` | `api_tac_rewrite`, `api_tac_absurd`, `api_tac_contrapose` | Encodes `Conditions.sequence` nesting (`Branch`/`Either`/leaf) into `Wp_backend_core_rocq.seq` and rejects `Wp.TacRewrite.{Left,Right}`, `Wp.absurd`, `Wp.contrapose` on non-top-level step IDs before `tactical#select`. |
| `#300` | `tac_split_forall_if` | `plugins/wp/src/TacSplit.ml` | `api_tac_split_forall_if` | Queries `api_tac_split_forall_if` on canonical `FAll`/`FIf` sequent (bound vs. unbound condition) to select `Qed.Logic.Forall` instead of `Exists` when splitting `forall x. (c ? p : q)`. |
| `#301` | `logic_overload_collision` | `plugins/wp/src/LogicUsage.ml` | `api_why3_name` | Formats overloaded logic symbol names via `api_why3_name` (`base'k` separator impossible in ACSL identifiers), eliminating collisions with user symbols such as `f_1_`. |
| `#302` | `why3_builtin_theory_clash` | `src/lib/qed/symbol.ml`, `src/lib/qed/dune` | `use_qualified` | Tracks qualified theory paths (`thy.th_path @ [thy.th_name.id_string]`) through `use_qualified` and opens path-qualified scopes (`use'int'MinMax` vs. `use'real'MinMax`). |
| `#303` | `why3_trigger_set_typo` | `plugins/wp/src/ExportWhy3.ml` | `set_symbol_fixed`, `get_symbol` | Replaces hardcoded `"mapMap.set"` in `cc_trigger` with `set_symbol_fixed` (`"map.Map.set"`) and `"map.Map.get"` with `get_symbol`. |
| `#304` | `why3_trigger_unbound_var` | `plugins/wp/src/ExportWhy3.ml` | `api_export_triggers` | Encodes each trigger AST and bound variable set from `env.locals` and filters via `api_export_triggers`, dropping triggers referencing `TgAny` or variables removed by simplification. |
| `#305` | `cfloat_hex_literal` | `plugins/wp/src/Cfloat.ml` | `api_parse_literal` | Delegates exact rational parsing in `parse_literal` (used by `-wp-model real` and exact ACSL literals) to `api_parse_literal`, handling both C99 hexadecimal and decimal floating constants. |
| `#306` | `multi_behavior_shared_proof` | `plugins/wp/src/wpo.ml` | `api_status` | Aggregates all peer WPOs and required `for`-clause behaviors / subproofs / parts for a shared `Property.t` and checks completion via `api_status` in `set_result` and `get_proof`. |
| `#307` | `session_script_json_crash` | `plugins/wp/src/ProofSession.ml` | `api_load_script` | Catches `Fclib.Json.Error` and `Sys_error` in `ProofSession.load`, routes fallback handling through `api_load_script`, warns, and returns `` `Null `` instead of aborting Frama-C. |
| `#308` | `cfg_asm_goto_edges` | `plugins/wp/src/cfgInfos.ml`, `plugins/wp/src/cfgCalculus.ml` | `KAsmGoto`, `cfg_of`, `succ_fixed`, `closure`, `api_dead` | Builds `Wp_backend_core_rocq` CFG including `KAsmGoto` label targets; routes dead-code reachability in `cfgInfos.ml` through `api_dead` (and `closure (succ_fixed ...)` for large CFGs `n > 64`), and merges `asm_gotos` target WPs in `cfgCalculus.ml`. |
| `#309` | `cfg_goto_cycle_terminates` | `plugins/wp/src/cfgInfos.ml` | `api_terminates` | Guards `set_trivially_terminates` with `api_terminates` over the CFG (splitting natural variant-checked `Loop` headers to a sink); emits `Property_status.Dont_know` instead of `True` when any reachable non-natural cycle exists. |
| `#310` | `cfg_init_constructor` | `plugins/wp/src/cfgInit.ml`, `plugins/wp/src/cfgInit.mli`, `plugins/wp/src/StmtSemantics.ml` | `api_init_hyp` | Scans `__attribute__((constructor))` functions (transitively over static callees, conservatively over pointer/asm/unknown writes) and filters `main`'s global initializer assumptions via `api_init_hyp`. |

## 3. Candid TCB & Integration Boundaries

- **JSON parser compatibility (`#307`):** Frama-C's `Fclib.Json` accepts legacy WP script syntax outside strict RFC 8259 (for example, trailing-dot floats such as `0.` and unescaped `\F` in footprint patterns such as `"\F<0$c"`). `ProofSession.load` therefore invokes `Json.load_file` first so all valid upstream session scripts replay unchanged, and catches `Json.Error` / `Sys_error` to invoke `Wp_backend_core_rocq.api_load_script` and fall back cleanly to `` `Null ``.
- **CIL `cfg.ml` vs. `ghost_cfg.ml` invariant (`#308`):** `src/kernel/internals/typing/ghost_cfg.ml` (`checkGhostCFG`, lines 147--149) hardcodes that any statement other than `If`, `Switch`, or `Loop` has at most one successor in `s.succs`, aborting Frama-C with `[kernel:ghost:bad-use] Ghost code breaks CFG` if `cfg.ml` adds `asm goto` labels to `Instr.succs`. Because WP's reachability and WP calculus consume `Interpreted_automata` (`cfg.graph` and `cfg.stmt_table`), `#308` is wired entirely inside `plugins/wp/src/{cfgInfos.ml,cfgCalculus.ml}` via `Wp_backend_core_rocq.{KAsmGoto,succ_fixed,closure,api_dead}`, leaving `src/kernel/internals/typing/cfg.ml` untouched and completely avoiding any conflict with `ghost_cfg.ml` (owned by `kernelspec.patch`).
- **Natural loops with variants (`#309`):** When `infos.no_variant_loops = Sset.empty` and the function contains syntactic `Loop` statements (all variant-annotated), `cfgInfos.ml` redirects edges entering `Loop` headers to a fresh `KReturn` sink and invokes `api_terminates` from `entry` and from every `Loop` header. This is an exact iff test for reachable cycles avoiding `Loop` headers: every backward `goto` cycle (outside or inside a loop body) is rejected, while natural variant-checked loops retain their conditional trivial termination proof with `terminates_deps`.
- **Constructor write over-approximation (`#310`):** Static analysis of `__attribute__((constructor))` functions checks direct global assignments and transitive static calls; any undefined constructor, indirect call, inline `asm`, or pointer-dereference write (`Mem _`) conservatively marks all non-`const` globals as written before calling `api_init_hyp`. This is sound (may drop initializer assumptions on globals a constructor did not actually modify through pointers, losing precision only).
- **Remaining TCB:** OCaml 5.5.2 compiler/runtime, Zarith 1.14, `zarith_shim.ml` (121 LoC), Dune, Why3 and external SMT solvers (Alt-Ergo, Z3, CVC5), unpatched Frama-C kernel/WP code, and the thin OCaml marshaling adapters listed above.

## 4. Offline Docker Verification Results (`--network=none`)

All verification ran offline inside `framac-dropin-src:local` (`438c6df4c2`) using ephemeral `--network=none` containers with `-wp-cache none` and scratch copies of session directories:

1. **Live Reproducers & Paired Controls ([`../reproducers/wpbackend/check_wpbackend.py`](../reproducers/wpbackend/check_wpbackend.py)):**
   - **Baseline (`framac-dropin-src:local`):** `0/19` defect cases sound (all 12 issues `#299`--`#310` reproduce; 1 uncaught `Fclib.Json.Error` crash on `#307`), `14/14` paired controls sound.
   - **Patched (`non_eva_patch` + `v4_patch --only wpbackend`):** `19/19` defect cases sound (12/12 issues fixed, 0 crashes, 0 timeouts), `14/14` paired controls sound.
2. **v3 `non_eva_patch` Non-Regression (`non_eva_report.py replay`):**
   - **Patched:** `34/34` v3 cases sound, `0` crashes, `0` failures (all v3 RTE, ACSL typing, CIL, CilTransform, and WP/Qed/Why3 reproducers pass).
3. **Clean Patch Application (`apply_non_eva_patch.sh` + `apply_v4_patch.sh --only wpbackend`):**
   - Applied cleanly from scratch with `git apply --check`, built with `dune build @install`, and installed with `dune install --release --prefix /home/opam/.opam/5.5` with zero errors.
4. **5 Upstream WP `ptests` Suites (Native vs. Patched):**
   - `plugins/wp/tests/wp_acsl`: `411/411` text result files byte-identical (`0` changed).
   - `plugins/wp/tests/wp_bytes`: `45/45` text result files byte-identical (`0` changed).
   - `plugins/wp/tests/wp_typed`: `228/228` text result files byte-identical (`0` changed).
   - `plugins/wp/tests/wp_bts`: `183/183` text result files byte-identical (`0` changed).
   - `plugins/wp/tests/wp_tip`: `67/68` text result files byte-identical (`1` changed: `plugins/wp/tests/wp_tip/result/split.0.res.log`).
   - **Diff classification (`split.0.res.log`):** Both diff hunks are strictly intended verified fixes -- (a) lines 453--466 reflect `#300` (`TacSplit` `forall`/`if` preserving `forall i : Z` instead of skolemized `exists i`), and (b) lines 647--662 reflect v3 `non_eva_patch` `#232` (`TacSplit` XOR emitting the required `L_LP \/ L_LQ` subgoal).
   - **Total:** `934/935` (`99.89%`) text result files identical across all 5 suites; **0 unexpected regressions**.
