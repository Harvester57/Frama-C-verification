# Trusted Computing Base Audit: Unified Drop-In v4 Layer

This audit documents the trusted computing base (TCB), verified-core call-site routing, file boundaries, and candid limitations of `dropin-integration/v4_patch/`, which wires four additional Rocq-verified cores (`Parser_core`, `KernelSpec_core`, `WpBackend_core`, and `FromPdgSlicing_core`) into Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) on top of [`../non_eva_patch/`](../non_eva_patch/README.md).

Detailed per-core call-site audits live in:
- [`./notes/parser_tcb.md`](./notes/parser_tcb.md)
- [`./notes/kernelspec_tcb.md`](./notes/kernelspec_tcb.md)
- [`./notes/wpbackend_tcb.md`](./notes/wpbackend_tcb.md)
- [`./notes/fps_tcb.md`](./notes/fps_tcb.md)

## 1. Rocq-Verified Cores Linked in `frama-c.verified_v4_cores`

Four extracted OCaml cores and one byte-identical `zarith_shim.ml` are copied read-only into `src/verified_v4_cores/` by [`./apply_v4_patch.sh`](./apply_v4_patch.sh) and compiled as `(public_name frama-c.verified_v4_cores)` ([`./verified_v4_cores.dune`](./verified_v4_cores.dune)), re-exported through `frama-c.fclib` alongside `frama-c.verified_non_eva_cores` via [`./patches/lib_reexport.patch`](./patches/lib_reexport.patch):

| Stage | Extracted module | Issues fixed | Proved statements | `Admitted` |
| :--- | :--- | :--- | ---: | ---: |
| [`../../parser-verified/`](../../parser-verified/README.md) | `parser_core_rocq` | 11 (`#331`--`#341`) | 264 | 0 |
| [`../../kernel-spec-verified/`](../../kernel-spec-verified/README.md) | `kernel_spec_core_rocq` | 9 (`#212`--`#215`, `#222`--`#226`) | 135 | 0 |
| [`../../wp-backend-verified/`](../../wp-backend-verified/README.md) | `wp_backend_core_rocq` | 12 (`#299`--`#310`) | 281 | 0 |
| [`../../from-pdg-slicing-verified/`](../../from-pdg-slicing-verified/README.md) | `from_pdg_slicing_core_rocq` | 20 (`#311`--`#330`) | 195 | 0 |
| **Total (`v4_patch`)** | **4 cores** | **52 live issues** | **875** | **0** |

All four extracted cores are audited in their stage directories for zero `Admitted`, zero custom axioms, zero `Obj.magic`, zero `assert false`, zero physical equality (`==`), and zero mutable references.

## 2. Pairwise File-Disjoint Sub-Patches & Footprint

`dropin-integration/v4_patch/` is composed of five strictly pairwise file-disjoint sub-patches with **0 file overlap** with [`../kernel_patch/`](../kernel_patch/verified-kernel.patch) and [`../engine_patch/`](../engine_patch/verified-engine.patch):

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Sub-patch | Upstream surface | Files | Delta | Routed Rocq symbols |
| :--- | :--- | ---: | :--- | ---: |
| [`./patches/lib_reexport.patch`](./patches/lib_reexport.patch) | `src/lib/dune` | 1 | `+1/-1` | Re-exports `frama-c.verified_v4_cores` |
| [`./patches/parser.patch`](./patches/parser.patch) | `src/kernel/internals/parsing/*` | 8 | `+842/-323` | 34 `Parser_core_rocq` symbols |
| [`./patches/kernelspec.patch`](./patches/kernelspec.patch) | `src/kernel/{services/ast_data,internals/typing}/*`, `plugins/{report,reduc}/src/*` | 9 | `+617/-178` | 10 `Kernel_spec_core_rocq` symbols |
| [`./patches/wpbackend.patch`](./patches/wpbackend.patch) | `src/lib/qed/*`, `plugins/wp/src/*` | 15 | `+521/-81` | 19 `Wp_backend_core_rocq` symbols |
| [`./patches/fps.patch`](./patches/fps.patch) | `plugins/{from,pdg,slicing,sparecode,impact,scope}/src/*` | 24 | `+877/-287` | 30 `From_pdg_slicing_core_rocq` symbols |
| **Total** | **5 pairwise disjoint sub-patches** | **57** | **`+2,858/-870`** | **93 distinct Rocq core symbols** |
<!-- END GENERATED: hooks-1 -->

Five of the 57 files (`src/lib/dune`, `plugins/wp/src/{dune,Cfloat.ml,ProverScript.ml,TacSplit.ml}`) cleanly layer on top of [`../non_eva_patch/verified-non-eva.patch`](../non_eva_patch/verified-non-eva.patch), preserving all 29 v3 Non-Eva fixes intact; the remaining 52 files are untouched by any earlier patch layer. Neither `src/kernel/dune` nor `src/kernel/services/ast_queries/logic_const.ml` nor `src/kernel/internals/typing/cfg.ml` is modified by `v4_patch`.

### 2.1 Issue Rows of `From_pdg_slicing_core_rocq` (`#312`, `#314`)

Each row names the upstream functions the patch changes for one issue, as a reading of the patch's hunks finds them. `../../tools/ledger/ablation_tier2.py` locates an issue's hunks from these rows; a function the patch adds is marked new.

<!-- BEGIN GENERATED: hooks-2 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Extracted Rocq Symbol(s) |
| :--- | :--- | :--- |
| `#312` | `plugins/from/src/from_compute.ml` (`compute_using_prototype_for_state`, new helper `rocq_proto_is_sure`) | `From_pdg_slicing_core_rocq.api_from_prototype` |
| `#314` | `plugins/from/src/from_compute.ml` (`bind_locals`, `lval_to_precise_loc_with_deps`, new helpers `base_is_volatile`, `zone_has_volatile`, `zone_remove_volatile`, `rocq_eff_exact`), `plugins/pdg/src/build.ml` (`get_lval_infos`, new helper `rocq_pdg_eff_exact`); Sparecode is not changed | `From_pdg_slicing_core_rocq.api_from_bind`, `From_pdg_slicing_core_rocq.pdg_state_write_one` |
<!-- END GENERATED: hooks-2 -->

## 3. Syntactic Plumbing & Candid TCB Boundaries

Everything outside the four extracted Rocq modules remains in the unverified TCB and is explicitly audited below:

1. **OCaml marshaling adapters:** Thin conversion glue between Frama-C AST/CFG/zone/status/term structures and the pure Rocq representations (`Z.t` byte strings, interned integer IDs, algebraic AST projections).
2. **Dune library declarations:** Adding `frama-c.verified_v4_cores` to `(libraries ...)` in `src/lib/dune` (via `re_export`), `src/lib/qed/dune`, `plugins/{report,reduc,wp,from,pdg,slicing,sparecode,impact,scope}/src/dune`, and `plugins/pdg/src/pdg_types/dune`.
3. **Parser syntactic/lexer plumbing (`parser.patch`):**
   - `clexer.mll` (`#331`): `annot_one_line_logic` routes oneline-ghost termination through `Parser_core_rocq.api_step_oneline_ghost` and rewinds `\n` only when exiting an active one-line ghost annotation, preserving exact upstream column numbers on ordinary `//@` comments.
   - `logic_lexer.mll` (`#339`): routes `?`, `:`, `;`, and opening brackets through `Parser_core_rocq.step_state_verified`, pops one frame on closing brackets (working around an extracted precedence quirk in `pop_lex_state` while keeping `parser-verified/` read-only), and resets `at_header := true` when a top-level `}` closes an `axiomatic`/`inductive` block so following `check lemma` declarations merge cleanly.
   - `logic_parser.mly` (`#341`): represents verified `AEUnop (AUPlus, _)` as `PLbinop (0, Badd, $2)` so `sizeof(+c)` is not erased while keeping `logic_typing.ml` outside `parser.patch`.
4. **KernelSpec boundaries (`kernelspec.patch`):**
   - `#225` is fixed directly inside `plugins/reduc/src/value2acsl.ml` using exact dyadic rationals from `Kernel_spec_core_rocq.api_value2acsl` so `src/kernel/services/ast_queries/logic_const.ml` stays untouched.
   - `#212` gates small cyclic consolidation graphs (`<= 64` nodes) via `api_consolidate` and eliminates cycle-tainted cache writes across all graph sizes via `api_reduce` and `hconj_v` (with `hconj_up` restricted strictly to `"Call Preconditions"` `IPPropertyInstance` edges).
   - Deliberate upstream design choices (`infer_assigns.ml`, `populate_spec.ml`, `asm_contracts.ml`) remain unchanged by design.
5. **WpBackend boundaries (`wpbackend.patch`):**
   - `#307` (`ProofSession.ml`): invokes `Fclib.Json.load_file` first for legacy WP script syntax compatibility, catching `Fclib.Json.Error` / `Sys_error` and routing fallback handling through `Wp_backend_core_rocq.api_load_script`.
   - `#308` (`cfgInfos.ml`, `cfgCalculus.ml`): wired entirely inside WP via `Wp_backend_core_rocq.{KAsmGoto,succ_fixed,closure,api_dead}` so `src/kernel/internals/typing/cfg.ml` preserves `ghost_cfg.ml`'s single-successor `Instr` invariant.
   - `#310` (`cfgInit.ml`, `StmtSemantics.ml`): conservatively over-approximates constructor writes through pointers, indirect calls, or inline `asm` before filtering `main` initializer assumptions via `api_init_hyp`.
6. **From/PDG/Slicing/Sparecode/Impact/Scope boundaries (`fps.patch`):**
   - Soundness of the six dependent plugins remains conditional on sound points-to, reachability, and callgraph results from Eva and Inout (covered by `kernel_patch`, `engine_patch`, and `non_eva_patch`).
   - `Pdg` (`ctrlDpds.ml`, `#316`) runs `api_cfg_preds` directly on functions up to 500 statements and uses an identical exact linear-time transpose above that bound.
7. **Toolchain and external solvers:** OCaml `5.5.2`, `ocamllex`, `menhir`, Zarith `1.14`, shared `zarith_shim.ml` (121 LoC), Dune, `gcc -E`, Why3, Alt-Ergo, Z3, and all unpatched Frama-C kernel/plugin code remain in the TCB.
