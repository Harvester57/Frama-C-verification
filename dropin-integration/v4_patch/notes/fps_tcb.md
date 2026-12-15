# Unified Drop-In v4: `FromPdgSlicing_core` Wiring & TCB Audit (`fps.patch`)

This document audits the trusted computing base (TCB), Rocq-core routing, and upstream `ptests` verification of [`../patches/fps.patch`](../patches/fps.patch), which links the extracted Rocq `9.2` + CompCert `3.18` core [`../../../from-pdg-slicing-verified/rocq/extracted/from_pdg_slicing_core_rocq.ml`](../../../from-pdg-slicing-verified/rocq/extracted/from_pdg_slicing_core_rocq.ml) (`Frama_c_verified_v4_cores.From_pdg_slicing_core_rocq`) into Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) across the six coupled plug-ins: **`From`**, **`Pdg`** (`Pdg_types`), **`Sparecode`**, **`Slicing`**, **`Impact`**, and **`Scope`**.

## 1. Upstream File Boundary & Build Integration

[`../patches/fps.patch`](../patches/fps.patch) touches **24 files**, strictly confined to `plugins/{from,pdg,slicing,sparecode,impact,scope}/src/*` with zero overlap with `kernel_patch/`, `engine_patch/`, `non_eva_patch/`, `src/lib/dune`, `src/kernel/*`, `plugins/eva/*`, `plugins/wp/*`, `plugins/report/*`, or `plugins/reduc/*`:

- **Dune wiring (7 files)**: Adds `frama-c.verified_v4_cores` to `(libraries ...)` in `plugins/from/src/dune`, `plugins/pdg/src/dune`, `plugins/pdg/src/pdg_types/dune`, `plugins/slicing/src/dune`, `plugins/sparecode/src/dune`, `plugins/impact/src/dune`, and `plugins/scope/src/dune`.
- **OCaml adapter & fix files (17 files)**:
  - `plugins/from/src/{from_compute.ml,functionwise.ml,callwise.ml}`
  - `plugins/pdg/src/{ctrlDpds.ml,build.ml,sets.ml}` and `plugins/pdg/src/pdg_types/pdgIndex.ml`
  - `plugins/sparecode/src/transform.ml`
  - `plugins/slicing/src/{fct_slice.ml,slicingCmds.ml,slicingTransform.ml,api.ml}`
  - `plugins/impact/src/{compute_impact.ml,pdg_aux.ml}`
  - `plugins/scope/src/{datascope.ml,zones.ml,defs.ml}`

## 2. Routed `From_pdg_slicing_core_rocq` Symbols (20 Issues: `#311`--`#330`)

Every confirmed defect (`FPS-01` .. `FPS-20`, GitHub issues `#311` .. `#330`) was wired, when this layer was built, to its corresponding Rocq-verified decision or algorithm in `Frama_c_verified_v4_cores.From_pdg_slicing_core_rocq`. Since then the dummy-glue call sites that `ledger/wiring_audit.json` flags have been removed from the patch: each row lists the symbols the patch still uses, and a row whose symbols were all removed reads "none: fix informed by a verified model".

| Defect | Issue | Plugin / File(s) | Routed Rocq Symbol(s) | Thin OCaml Adapter / Plumbing Outside Rocq |
| --- | --- | --- | --- | --- |
| `FPS-01` | `#311` | `From` (`from_compute.ml`) | `api_from_bind` (volatile/exact guard); zero-before-explicit ordering matching `api_from_array_init` | Executes `transfer_assign ~init:true lv Eva.Deps.bottom acc` before `Cil.foldLeftCompound ~implicit:false` over Frama-C's `Lmap_bitwise` memory table. |
| `FPS-02` | `#312` | `From` (`from_compute.ml`) | `api_from_prototype` | Two-pass simultaneous prototype `assigns` merge: weak-binds all `output.over` clauses into `Eva.Assigns.Memory.t`, then upgrades non-volatile `output.under \ d_zone` entries to strong bindings via `api_from_prototype`. |
| `FPS-03` | `#313` | `From` (`from_compute.ml`, `functionwise.ml`) | `api_from_recursive` | Bounded Kleene fixpoint (8 iterations) over recursive `call_stack` cycles with `rec_active` guard in `Functionwise.To_Use.memo` preventing intermediate caching; non-converging cycles fall back to `Eva.Assigns.top` via `api_from_recursive true`. |
| `FPS-04` | `#314` | `From` (`from_compute.ml`), `Pdg` (`build.ml`) | `api_from_bind`, `pdg_state_write_one` | Extracts volatility from `Ast_types.C.is_volatile (Cil.typeOfLval lv)` and `Base.typeof` across target zones; skips strong local initialization for volatile locals in `bind_locals`. |
| `FPS-05` | `#315` | `From` (`callwise.ml`, `from_compute.ml`) | `api_callwise_return` | Keys `Callwise.from_state.table_for_calls` per `(Kernel_function.t * kinstr)` (matching `api_callwise_indirect_merge` per-callee substitution) and checks per-callsite reachability via `To_Use.stmt_request` (`Cvalue.Model.equal bottom`) rather than global `Eva.Results.is_reachable`. |
| `FPS-06` | `#316` | `Pdg` (`ctrlDpds.ml`) | `api_cfg_preds` | Builds the exact transpose predecessor table of `PdgPostdom.succs` via `api_cfg_preds` on functions up to 500 statements (and exact linear transpose above) so nested loops preserve outer-loop entry edges. |
| `FPS-07` | `#317` | `Pdg` (`build.ml`) | `api_pdg_write_range`, `pdg_state_write_one` | Registers full compound lvalue `lv` via `create_lval_node` on `Key.stmt_key stmt` before folding explicit `CompoundInit` elements so implicitly zeroed array elements stay linked to the initializer statement. |
| `FPS-08` | `#318` | `Pdg` (`build.ml`) | `api_pdg_call_ctrl_edges` | Resolves `func_dpds` (`address_deps`) and `func_decl` (`extract_varinfos_from_lval`) on indirect calls and attaches the `DAddr`/`DData` edges returned by `api_pdg_call_ctrl_edges` directly to `call_ctrl_node`. |
| `FPS-09` | `#319` | `Pdg` (`build.ml`) | none: fix informed by a verified model | Selects pre-`assigns` `state` instead of post-`assigns` `new_state` when creating the `\result` output node for spec-only functions in `finalize_pdg`. |
| `FPS-10` | `#320` | `Pdg` (`sets.ml`) | `api_pdg_nodes_at_stmt` | Collects exit successors leaving `Block b` (via `collect_block_exit_succs` over `b`'s enclosed statements, plus `get_last_state` on enclosed `Return`) when `~before:false`. |
| `FPS-11` | `#321` | `Pdg_types` (`pdgIndex.ml`) | `pdg_sig_merge` | Interns `Memory_zone.t` keys to `Z.t` IDs, merges both `outputs` and `implicit_inputs` through polymorphic `pdg_sig_merge`, and removes the `assert (implicit_inputs = [])` crash. |
| `FPS-12` | `#322` | `Sparecode` (`transform.ml`) | `can_prune_params` | Populates `fun_sig_flags` (`vaddrof`, `not is_definition`, C99 `main(int, char**)` signature, `use_spec_instead_of_definition`) to protect ABI parameters and return types in `param_visible` / `result_visible`. |
| `FPS-13` | `#323` | `Sparecode` (`transform.ml`) | `api_sparecode_annot_visible`, `can_prune_params` | Honors `Sparecode_params.Annot.get ()` (while preserving slice directives) in `annotation_visible` and sets `body_visible` to `not (use_spec_instead_of_definition kf)`. |
| `FPS-14` | `#324` | `Slicing` (`fct_slice.ml`) | `api_slicing_propagate_inimpl` | Passes `get_all_input_marks` in `apply_change_call` and joins per-call C inputs (`over_inputs` at `call`) with ACSL-only implicit inputs (`z' \ global_over_inputs`) via `api_slicing_propagate_inimpl` in `marks_for_caller_inputs`. |
| `FPS-15` | `#325` | `Slicing` (`slicingCmds.ml`, `slicingTransform.ml`, `api.ml`) | `api_slice_rd_zone`, `api_postcond_visible`, `api_mark_make`, `api_mark_is_data`, `api_mark_is_addr` | Adds `Return (Some exp, _)` to `get_rw_zone`, drops `NoDataInfo` postconditions in `fun_postcond_visible`, and fixes swapped `Mark.is_data`/`Mark.is_addr` via `to_rocq_mark`. |
| `FPS-16` | `#326` | `Impact` (`compute_impact.ml`) | `api_impact_filter` | Allows `Signature.InCtrl` in `filter` via `api_impact_filter (INK_InCtrl ...)` and handles `InCtrl` cleanly in `downward_one_call_node` instead of `assert false`. |
| `FPS-17` | `#327` | `Impact` (`compute_impact.ml`, `pdg_aux.ml`) | `api_impact_downward_inimpl` | Registers reachable callsites of newly impacted callers once (`wl.downward_scanned`) in `downward_calls_inputs`, and uses `over_inputs` (instead of `over_inputs_if_termination`) in `all_call_input_nodes`. |
| `FPS-18` | `#328` | `Impact` (`compute_impact.ml`, `pdg_aux.ml`) | `api_impact_add_todo`, `todo_find` | Merges `cur.init && init` and `Memory_zone.join cur.zone zone` in `add_to_do_aux` instead of overwriting `cur.zone`; catches `Not_found | PdgTypes.Pdg.Bottom` in `all_call_out_nodes` for non-terminating callees. |
| `FPS-19` | `#329` | `Scope` (`datascope.ml`) | `api_datascope_rm_asserts` | Checks `AAssert (beh_src, _)` vs `AAssert (beh_dst, _)` behavior implication in `check_stmt_annots` via `beh_list_implies` / `api_datascope_rm_asserts`, and registers inline `Asm` `asm_outputs` and `"memory"` clobbers in `register_modified_zones`. |
| `FPS-20` | `#330` | `Scope` (`datascope.ml`, `zones.ml`, `defs.ml`) | `api_datascope_transfer`, `api_zones_process_call`, `api_zones_combine`, `z_mem`, `z_add` | Routes `Datascope.State.transfer` through `api_datascope_transfer` and applies it to non-`Instr` statements in `BackwardScope`; separates return-value and post-call memory handling in `Zones.process_one_call`; enforces monotone join in `Zones.combineStmtStartData`; threads `acc` right-to-left over `CompoundInit` in `Zones.doInstr`; adds visited guards to `Defs.add_callee_nodes` and `Defs.add_caller_nodes`. |

## 3. Reproducer Verification (`check_fps.py`)

Verified offline (`--network=none`) on `framac-dropin-src:local` (`438c6df4c2`) via [`../reproducers/fps/check_fps.py`](../reproducers/fps/check_fps.py) covering all 20 defects (`#311`--`#330`) and all 20 paired controls (`40` cases total):

- **Native Frama-C `35.0~~dev`**: `0/20` defects sound (20/20 defects reproduce live), `20/20` controls sound.
- **Patched Frama-C (`non_eva_patch` + `v4_patch --only fps`)**: `20/20` defects sound (`0` crashes, `0` timeouts), `20/20` controls sound.
- Note on `FPS-06` (`#316`): [`../reproducers/fps/bug_fps06.c`](../reproducers/fps/bug_fps06.c) uses the canonical nested `while (1)` reproducer from GitHub issue `#316` (where native Frama-C deletes `if (cond)` completely and miscompiles `f(1,1,1)` from `0` to `1`; patched Frama-C preserves `if (! cond) y = 1;`).

## 4. Upstream Plugin `ptests` Comparison (Native vs. Patched)

All 5 upstream plugin `ptests` suites were executed offline (`--network=none`) before and after applying `non_eva_patch` + `v4_patch --only fps` (`15.52s` native vs. `15.28s` patched; `986` text result files total):

| Suite | Text Files | Identical | Changed | Changed Files & Root Cause |
| --- | --- | --- | --- | --- |
| `plugins/scope/tests/scope` | 19 | 19 | 0 | None (100% byte-identical) |
| `plugins/sparecode/tests/sparecode` | 79 | 78 | 1 | `bts334.2.res.log`: adds `[from] Non-terminating function process (no dependencies)` from `FPS-05` per-callsite reachability. |
| `plugins/pdg/tests/pdg` | 136 | 133 | 3 | `bts1194.0.res.log`: adds `[from] Non-terminating function g (no dependencies)` (`FPS-05`). `multiple_calls.{0,1}.res.log`: adds missing `DData`/`DAddr` `func_dpds`/`VarDecl` edges onto indirect-call `CallCtrl` nodes (`FPS-08`). |
| `plugins/impact/tests/impact` | 54 | 51 | 3 | `depend4.0.res.log`: computes PDG of `g1` during downward callsite scan (`FPS-17`; impacted statement set unchanged). `loop2.0.res.log`, `variadic.0.res.log`: propagates control-flow impact into conditionally called functions via `InCtrl` (`FPS-16`). |
| `plugins/slicing/tests/slicing` | 698 | 692 | 6 | `bts1248.0.res.log`: `-slice-rd x` now preserves `int x = 0; return x;` instead of slicing `f` to `void f(void) { return; }` (`FPS-15`, directly fixing upstream `bts1248`). `adpcm.1.res.log`, `bts283.0.res.log`, `ocode_0_bts283.i`, `bts344.0.res.log`, `ocode_0_bts344.i`: drops `ensures` postconditions whose data dependencies returned `NoDataInfo` instead of keeping unsound postconditions on sliced-away variables (`FPS-15`). |
| **Total** | **986** | **973 (98.7%)** | **13** | **0 unexpected regressions, 0 crashes, 0 timeouts** (32 `.cmti`/`exe-*` files are recompiled OCaml test harness binaries). |

## 5. Remaining TCB & Candid Boundaries

- **Extracted core & runtime**: `from_pdg_slicing_core_rocq.{ml,mli}` (83/87 theorems closed under the global context; 4 CompCert 3.18 bridge theorems; 0 `Admitted`, 0 custom axioms), `zarith_shim.ml` (121 LoC), OCaml `5.5.2` compiler/runtime, Zarith `1.14`, and Dune.
- **Unboxed Frama-C data structures**: Frama-C's `Memory_zone.t`, `Eva.Assigns.Memory.t` (`Lmap_bitwise`), `Cvalue.Model.t`, `PdgTypes.Pdg.t`, and `Cil_types.file` AST/CFG are not formally mechanized in Rocq; the OCaml adapters marshal boolean/zone/graph projections into `From_pdg_slicing_core_rocq` and apply the verified decisions back onto Frama-C's native structures.
- **Upstream `Eva`/`Inout`/CIL dependencies**: Soundness of the six plugins remains conditional on sound points-to, reachability, and callgraph results from `Eva` and `Inout` (addressed separately by `kernel_patch/`, `engine_patch/`, and `non_eva_patch/`).
