# Per-Core TCB Audit: `SpecializedPlugins_core` Part 2 (`Inout`, `Callgraph`, `Loop Analysis`, `Nonterm`, `Volatile`, `Security Slicing`, `Constant Propagation`, `#359`--`#377`)

This note audits the live Frama-C wiring of Part 2 of [`../../../specialized-plugins-verified/README.md`](../../../specialized-plugins-verified/README.md) (`416` proved statements across the combined core: `212` Theorems + `204` Lemmas, `0` `Admitted`, `0` custom axioms) inside [`../patches/specialized_analysis.patch`](../patches/specialized_analysis.patch).

## 1. OCaml Call-Site Routing (`patches/specialized_analysis.patch`)

All 19 defects (`SP-18`--`SP-36`, `#359`--`#377`) route directly through `Frama_c_verified_v5_cores.Specialized_plugins_core_rocq` (`65` distinct Rocq symbols across `20` files in `plugins/{inout,callgraph,loop_analysis,nonterm,volatile,security_slicing,constant_propagation}/src/`):

| Issue | Defect ID | Plugin & file(s) | Routed `Specialized_plugins_core_rocq` symbol(s) |
| :--- | :--- | :--- | :--- |
| `#359` | `SP-18` | `inout/src/operational_inputs.ml` | `api_inout_nonterm_subcall`, `os_over_in`, `os_nonterm_in`, `z_mem` |
| `#360` | `SP-19` | `inout/src/operational_inputs.ml` | `api_inout_compound_init`, `if_target`, `os_over_in`, `z_mem` |
| `#361` | `SP-20` | `inout/src/operational_inputs.ml` | `api_inout_add_out`, `api_inout_asm`, `os_under_out`, `asm_outs`, `z_mem` |
| `#362` | `SP-21` | `inout/src/derefs.ml` | `api_inout_derefs`, `DSReadMem`, `z_mem` |
| `#363` | `SP-22` | `callgraph/src/subgraph.{ml,mli}`, `services.ml` | `api_cg_subgraph`, `api_cg_service_roots`, `dg_nodes`, `z_mem` |
| `#364` | `SP-23` | `callgraph/src/uses.ml`, `register.ml` | `api_cg_nb_calls`, `dg_nodes` |
| `#365` | `SP-24` | `loop_analysis/src/loop_analysis.ml` | `api_loop_not_cond`, `RLt`, `RLe`, `RGt`, `RGe` |
| `#366` | `SP-25` | `loop_analysis/src/loop_analysis.ml` | `api_loop_store_transfer`, `vi_id`, `LICall`, `ACAffine`, `ACUnknown` |
| `#367` | `SP-26` | `loop_analysis/src/loop_analysis.ml` | `api_loop_bound_compute`, `ls_width`, `W32`, `RGt` |
| `#368` | `SP-27` | `loop_analysis/src/region_analysis.ml` | `api_region_compile_preds`, `api_region_compile_fuel`, `dg_nodes` |
| `#369` | `SP-28` | `nonterm/src/nonterm_run.ml` | `api_nonterm_analyze`, `ntn_id`, `NTGoto`, `nt_nodes` |
| `#370` | `SP-29` | `nonterm/src/nonterm_run.ml` | `api_nonterm_call_status`, `NTCNonTerm` |
| `#371` | `SP-30` | `volatile/src/register.ml` | `api_vol_match_lpath`, `VPVar`, `VPDeref`, `VBTInt`, `vqt_const`, `vb_path` |
| `#372` | `SP-31` | `volatile/src/register.ml` | `api_vol_rewrite_instr`, `VILocalInitAssign`, `VRHookWrite` |
| `#373` | `SP-32` | `security_slicing/src/components.ml` | `api_sec_slice_fwd`, `api_sec_slice_bwd`, `ipdg_nodes`, `PdgExact`, `ie_src`, `EDAddr`, `z_mem` |
| `#374` | `SP-33` | `security_slicing/src/components.ml` | `api_sec_handle_top`, `PdgTop`, `SecSlice` |
| `#375` | `SP-34` | `constant_propagation/src/api.ml` | `api_cp_fold_expr`, `CPEVar`, `CPEConst`, `CPInt` |
| `#376` | `SP-35` | `constant_propagation/src/api.ml` | `api_cp_format_float`, `CFLHexExact`, `CFLDecTrunc`, `CFLInvalidInf` |
| `#377` | `SP-36` | `constant_propagation/src/api.ml` | `api_cp_guard_fold`, `CPNoFold`, `CPInt` |

## 2. TCB Boundaries

- Thin OCaml adapters connect Frama-C's Eva/PDG/CIL/Alarms APIs to `Specialized_plugins_core_rocq`.
- `constant_propagation/src/api.ml` scopes Eva alarm checks (`Alarms.find` on `Annotations.code_annot stmt`) to alarms whose offending sub-expression or lvalue appears inside the candidate `expr`, preventing UB-hiding constant folding (`#377`) while preserving sound folding of unrelated sub-expressions on the same statement.
- `constant_propagation/src/api.ml` preserves decimal float literals when `%.12g` round-trips bit-identically and switches to exact C99 hex float literals (`%h` / `%hf` / `%hL`) whenever `%.12g` loses precision (`#376`), refusing non-finite values (`inf` / `NaN`).
- `loop_analysis/src/region_analysis.ml` tracks `visited` and `visiting` node sets inside `compile_region_after` alongside checking `N.Set.mem pred tset` so unreachable CFG cycles terminate cleanly without stack overflow (`#368`).
- Soundness of `inout`, `nonterm`, `security_slicing`, and `constant_propagation` remains conditional on sound points-to and reachability results from Eva and PDG (covered by `kernel_patch`, `engine_patch`, `non_eva_patch`, and `v4_patch`).
