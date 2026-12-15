# Additive Verified Glue Upgrade Layer (`glue_v10_patch`, Layer v10b on 50-Core Stack)

This directory extends the 14-layer 50-core verified Frama-C stack (`kernel_patch` + `engine_patch` + `non_eva_patch` + `v4_patch` + `v5_patch` + `hptmap_kernel_patch` + `v6_patch` + [`../eva_ext_patch/README.md`](../eva_ext_patch/README.md) + [`../eva_core_v7_patch/README.md`](../eva_core_v7_patch/README.md) + [`../wp_full_v8_patch/README.md`](../wp_full_v8_patch/README.md) + [`../cil_acsl_full_v8_patch/README.md`](../cil_acsl_full_v8_patch/README.md) + [`../wp_gap_v9_patch/README.md`](../wp_gap_v9_patch/README.md) + [`../eva_gap_v9_patch/README.md`](../eva_gap_v9_patch/README.md) + [`../eva_tail_v10_patch/README.md`](../eva_tail_v10_patch/README.md)) as Layer v10b.

`glue_v10_patch` introduces **no** new `src/verified_*_cores/` directory and modifies **no** `dune` files. Instead, it upgrades existing upstream call sites across `8` pairwise file-disjoint sub-patches (`15` upstream files total) so they delegate live Frama-C inputs directly to already-linked verified Rocq cores (`frama-c.verified_non_eva_cores`, `frama-c.verified_v4_cores`, `frama-c.verified_v6_cores`, and `frama-c.verified_engine_cores`), fixes kernel crash `#180` in `translate_lightweight.ml` and `bug_stale_status_after_tuning_revert` in `property_status.ml`, and picks up updated extracted Rocq artifacts from:

- [`../../parser-verified/README.md`](../../parser-verified/README.md) (`213` Theorems, `+2`; fixed `pop_lex_state` single-frame pop for `#339`)
- [`../../taint-verified/README.md`](../../taint-verified/README.md) (`287` Theorems, `+10`; proved `#34` `Mem_exec` cache-key extension invariant + negative witness and `#48` conservative merge)
- [`../../kernel-stdlib-aux-verified/README.md`](../../kernel-stdlib-aux-verified/README.md) (`412` Theorems, `+6`; `203` `api_*` ops, `+2`; added verified symbolic ACSL formula-plan builders for `#412`)

## Scope of Layer v10b (`8` Pairwise-Disjoint Sub-Patches)

1. **RTE (`#192`--`#195`, [`./patches/rte_glue_v10.patch`](./patches/rte_glue_v10.patch)):** Upgrades the `4` structural fixes in `alarms.ml`, `visit.ml`, and `rte.ml` to delegate live Frama-C AST/type/lval/size inputs directly to `Rte_core_rocq.{api_cast_node,api_f2i,ik_bits,api_f64_of_bits,api_f32_of_bits,api_create_pred,api_lval_assertion}`.
2. **WP Tacticals (`#231`--`#233`, [`./patches/wp_tac_glue_v10.patch`](./patches/wp_tac_glue_v10.patch)):** Upgrades the `3` structural tactical fixes in `TacCompute.ml`, `TacSplit.ml` (preserving v4 `#300`), and `WpTac.ml` to delegate live tactical inputs directly to `Wp_vc_core_rocq.{api_tac_compute_ite,api_tac_split}` (`#233` is a fix informed by a verified model).
3. **CIL / ACSL Typing / CIL Transform (`#199`, `#200`, `#210`, `#236`, `#239`, `#243`, [`./patches/cil_acsl_glue_v10.patch`](./patches/cil_acsl_glue_v10.patch)):** Upgrades the remaining `6` structural fixes in `cil.ml`, `logic_utils.ml`, and `cabs2cil.ml` to delegate live inputs directly to `Cil_core_rocq.{eval_unop,eval_binop,fold_strict,never_ub,fold_bin,conv_ik}` and `Acsl_typing_core_rocq.{api_numeric_coerce,q_of_mant_exp,dec_value,api_is_same_behavior}` (the rational zero that `inject_Z` built is now a literal, and `#243` is a fix informed by a verified model; completing all `13/13` `non_eva_patch` structural upgrades).
4. **Kernel Crash `#180` ([`./patches/kernel_180_fix.patch`](./patches/kernel_180_fix.patch)):** Fixes the `Assertion failed` crash in `src/kernel/internals/typing/translate_lightweight.ml` (`find_matching_predicate`) when `__attribute__((private))` or `__attribute__((public))` is attached to a formal parameter or return type, keeping `-eva-secure-flow` and valid lightweight `__declspec` predicates intact.
5. **Parser (`#339`, [`./patches/parser_v4_glue_v10.patch`](./patches/parser_v4_glue_v10.patch)):** Removes the manual `pop_one_state` workaround in `src/kernel/internals/parsing/logic_lexer.mll` and routes `(`, `)`, `{`, `}`, `[`, `]`, `[|`, `|]` directly through `step_pc_state PC.ATokLParen` / `PC.ATokRParen` backed by the fixed `LogicLexerCore.pop_lex_state`.
6. **KernelSpec (`#212`, `bug_stale_status_after_tuning_revert`) and FromPdgSlicing (`#316`, [`./patches/kernelspec_fps_v4_glue_v10.patch`](./patches/kernelspec_fps_v4_glue_v10.patch)):** Raises `ks_consolidate_small` from `64` to `1024` nodes with hypothesis deduplication and branching-excess guard in `property_status.ml`; fixes `Emitter_with_properties.hash` to use `Usable_emitter.hash x.emitter` (eliminating `bug_stale_status_after_tuning_revert`); and removes the `500`-stmt unverified fallback in `plugins/pdg/src/ctrlDpds.ml` (full CFG `Fps_rocq.api_cfg_preds` up to `2048` stmts, O(N+E) target-bucketed `Fps_rocq.api_cfg_preds` above `2048`).
7. **KernelStdlibAux (`#412`, [`./patches/ksa_v6_glue_v10.patch`](./patches/ksa_v6_glue_v10.patch)):** Replaces hand-written `#412` guard branches in `src/kernel/services/ast_transformations/variadic/standard.ml` with symbolic ACSL plan lowering via `Kernel_stdlib_aux_core_rocq.{api_var_printf_s_precond_plan,api_var_scanf_init_plan}`.
8. **Taint Engine (`#34`, `#48`, [`./patches/taint_engine_glue_v10.patch`](./patches/taint_engine_glue_v10.patch)):** Hardens `Kernel_function.find_from_sid` `Not_found` in `plugins/eva/src/utils/engine_taint_hooks.ml` (`must_merge`) from `false` to `true` (always sound conservative merge).

## Architecture & Files

| File | Role |
| :--- | :--- |
| [`./apply_glue_v10_patch.sh`](./apply_glue_v10_patch.sh) | Applies all `8` pairwise-disjoint sub-patches cleanly on top of the 14-layer 50-core stack (supports `--only <subpatch>`, strips `\r`, runs `git apply --check` + `git apply`, touches zero `dune` files) |
| [`./glue_v10_report.py`](./glue_v10_report.py) | CLI with `check-composition`, `replay`, and `report`: verifies disjointness, forbidden-path compliance, anti-dummy-glue hygiene (`38/38` live symbols/guards), and 10-core hygiene; replays `4` paired CLI cases, `3` CLI smoke controls, `2` `.cmxs` probes, and `2` standalone OCaml probes; aggregates non-regression suites (`non_eva_patch`, `v4_patch`, `v6_patch`, `engine_patch`, `eva_tail_v10_patch`) and `ptests` into [`./glue_v10_dropin_report.json`](./glue_v10_dropin_report.json) |
| [`./run_glue_v10_dropin.sh`](./run_glue_v10_dropin.sh) | Strictly offline (`--network=none`) end-to-end 50-core + Layer v10b validation runner inside `framac-dropin-src:local` |
| [`./ptests_classification.json`](./ptests_classification.json) | Generated by [`../../tools/ledger/attribution.py`](../../tools/ledger/attribution.py) from the ablation records: the upstream `ptests` outputs that change at this layer's step, each with its attribution and category ([`../../docs/TEST_ORACLE_ATTRIBUTION.md`](../../docs/TEST_ORACLE_ATTRIBUTION.md)); the report reads it through [`../ptests_allowlist.py`](../ptests_allowlist.py) |
| [`./glue_v10_dropin_report.json`](./glue_v10_dropin_report.json) | Full offline 50-core + Layer v10b verification report (`passed: true`, build + install `55.319s`) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Complete live-data Rocq hook traceability matrix, anti-dummy-glue audit, 10-core hygiene summary, and residual adapter trust assumptions |

## Reproducers & Dynamic Probes

| Artifact | Kind | Coverage |
| :--- | :--- | :--- |
| [`./reproducers/rte_wp/rte_wp_glue_probe.ml`](./reproducers/rte_wp/rte_wp_glue_probe.ml) | Standalone OCaml probe | Live `Rte_core_rocq` (`#192`--`#195`) + `Wp_vc_core_rocq` (`#231`--`#233`) (`RTE_WP_GLUE_7_OF_7=OK`) |
| [`./reproducers/cil_acsl_180/cil_acsl_glue_probe.ml`](./reproducers/cil_acsl_180/cil_acsl_glue_probe.ml) | `.cmxs` Frama-C probe | Live `Cil_core_rocq` (`#199`, `#200`, `#210`), `Acsl_typing_core_rocq` (`#236`, `#239`), `Cil_transform_core_rocq` (`#243`) (`6/6_ok`) |
| [`./reproducers/cil_acsl_180/180_formal_private_crash.c`](./reproducers/cil_acsl_180/180_formal_private_crash.c) | CLI defect (`#180`) | `__attribute__((private))` on formal parameter (`-eva -eva-secure-flow`) |
| [`./reproducers/cil_acsl_180/180_formal_public_crash.c`](./reproducers/cil_acsl_180/180_formal_public_crash.c) | CLI defect (`#180`) | `__attribute__((public))` on formal + `__attribute__((private))` return + `__declspec` predicate |
| [`./reproducers/cil_acsl_180/ctl_180_global_local_declspec.c`](./reproducers/cil_acsl_180/ctl_180_global_local_declspec.c) | CLI control (`#180`) | Global/local `private`/`public` + valid `__declspec` predicate |
| [`./reproducers/v4_v6_engine/repro_stale_status.c`](./reproducers/v4_v6_engine/repro_stale_status.c) | CLI defect + control | `bug_stale_status_after_tuning_revert` (`Usable_emitter.hash` fix) |
| [`./reproducers/v4_v6_engine/412_printf_prec_and_scanf_init.c`](./reproducers/v4_v6_engine/412_printf_prec_and_scanf_init.c) | CLI defect (`#412`) | `printf %.*s`/`%.3s` and `scanf %d %n %d` symbolic plan lowering |
| [`./reproducers/v4_v6_engine/339_nested_parens_ternary.c`](./reproducers/v4_v6_engine/339_nested_parens_ternary.c) | CLI smoke (`#339`) | Nested parentheses inside ACSL ternary expressions |
| [`./reproducers/v4_v6_engine/316_large_cfg_nested_loop.c`](./reproducers/v4_v6_engine/316_large_cfg_nested_loop.c) | CLI smoke (`#316`) | `>500`-stmt nested-loop CFG under `-pdg` |
| [`./reproducers/v4_v6_engine/34_partial_array_taint.c`](./reproducers/v4_v6_engine/34_partial_array_taint.c) | CLI smoke (`#34`) | Partial-array `Mem_exec` taint preservation control |
| [`./reproducers/v4_v6_engine/v4_v6_engine_glue_probe.ml`](./reproducers/v4_v6_engine/v4_v6_engine_glue_probe.ml) | Standalone OCaml probe | Live `Parser_core`, `KernelSpec_core`, `FromPdgSlicing_core`, `KernelStdlibAux_core`, `Taint_core` (`ALL 16 CHECKS PASSED`) |
| [`./reproducers/v4_v6_engine/v4_v6_engine_framac_probe.ml`](./reproducers/v4_v6_engine/v4_v6_engine_framac_probe.ml) | `.cmxs` Frama-C probe | Live 100-node cyclic `Property_status` (`#212`) + `Eva__Engine_taint_hooks.must_merge` `Not_found -> true` (`#48`) |

## Offline Validation Results (50-Core Unified Stack + Layer v10b)

All `8` sub-patches, all `12` reproducer/probe artifacts, all `5` prior-layer non-regression suites, and all `17` upstream `ptests` suites were verified strictly offline inside `framac-dropin-src:local` (`--network=none`) in [`./glue_v10_dropin_report.json`](./glue_v10_dropin_report.json) (full 50-core + Layer v10b rebuild and install in `55.319s`):

- **Composition & anti-dummy-glue hygiene:** `8` pairwise-disjoint sub-patches touching `15` upstream files, `0` `dune` files modified, strictly disjoint from `hptmap.ml`, `hptset.ml`, `plugins/verified_eva_domains/**`, and all `8` `eva_tail_v10_patch` files; `38/38` live Rocq symbols/guards verified; `0` anti-dummy-glue violations; all `10` extracted cores `0/0/0/0` hygiene-clean.
- **Layer v10b replay:** **`4/4` native CLI defects reproduced**, **`6/6` patched cases fixed** (`4/4` CLI defects + `2/2` `.cmxs` probes `cil_acsl_glue_probe` `6/6_ok` and `v4_v6_engine_framac_probe` `2/2`), **`6/6` controls passing**, **`2/2` standalone OCaml dynamic probes passing** (`rte_wp_glue_probe` `7/7` + `v4_v6_engine_glue_probe` `16/16`), **`3/3` CLI smoke controls passing**, **`0` crashes**.
- **Non-regression (`5/5` suites green on the unified 50-core + Layer v10b binary):**
  - `non_eva_patch`: **`29/29` defect issues sound** (`36/36` cases, **`13/13` upgraded structural issues sound**, `0` unsound, `0` crashes)
  - `v4_patch`: **`52/52` defect issues sound** (`144/144` cases, `0` unsound, `0` crashes)
  - `v6_patch`: **`38/38` defect issues sound** (`76/76` cases, `6/6` printer roundtrips, `scanf %n` regression passed, `0` crashes)
  - `engine_patch`: **`47/47` cases green** (`0` unsound `#34`/`#48`, `0` mismatches, `0` crashes)
  - `eva_tail_v10_patch`: **`12/12` defects fixed**, **`12/12` controls**, **`1/1` bitwise CLI smoke**, `0` crashes
- **Upstream `ptests` (`1358` tests total across `17` suites):** **`1297/1358` byte-identical**, **`46` classified `soundness_fix`**, **`15` classified `precision`**, and **`0` unexpected regressions** (`0` regressions introduced by `glue_v10_patch`):
  - `plugins/eva/tests/secure_flow`: `71/76` identical, `5` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/pdg/tests/pdg`: `49/53` identical, `4` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/report/tests/report`: `10/12` identical, `2` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/rte/tests/basic`: `68/73` identical, `5` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/rte/tests/manual`: `13/14` identical, `1` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/wp/tests/wp_acsl`: `101/105` identical, `2` `soundness_fix`, `2` `precision`, `0` unexpected
  - `plugins/wp/tests/wp_bts`: `46/46` identical, `0` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/wp/tests/wp_bytes`: `12/12` identical, `0` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/wp/tests/wp_tip`: `9/10` identical, `1` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/wp/tests/wp_typed`: `55/64` identical, `7` `soundness_fix`, `2` `precision`, `0` unexpected
  - `tests/cil`: `31/31` identical, `0` `soundness_fix`, `0` `precision`, `0` unexpected
  - `tests/spec`: `219/230` identical, `10` `soundness_fix`, `1` `precision`, `0` unexpected
  - `tests/syntax`: `560/563` identical, `1` `soundness_fix`, `2` `precision`, `0` unexpected
  - `tests/variadic/declared`: `16/16` identical, `0` `soundness_fix`, `0` `precision`, `0` unexpected
  - `tests/variadic/defined`: `17/17` identical, `0` `soundness_fix`, `0` `precision`, `0` unexpected
  - `tests/variadic/erroneous`: `11/12` identical, `0` `soundness_fix`, `1` `precision`, `0` unexpected
  - `tests/variadic/known`: `9/24` identical, `8` `soundness_fix`, `7` `precision`, `0` unexpected

## Reproducing Offline

Run [`./run_glue_v10_dropin.sh`](./run_glue_v10_dropin.sh) inside an ephemeral `--network=none` `framac-dropin-src:local` container using `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (never `-v` host bind mounts on OneDrive).
