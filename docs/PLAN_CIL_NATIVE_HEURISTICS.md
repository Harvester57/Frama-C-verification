# CIL-Native Per-Function Verified-Domain and Partitioning Heuristics

> **Status: Phase 2 in execution.** The Alignment Freeze recorded in [`../AGENTS.md`](../AGENTS.md) Section 7 and [`./ALIGNMENT_PLAN.md`](./ALIGNMENT_PLAN.md) was lifted on `2026-12-16` after Phases 0-7 merged on `main` (PRs `#472` and `#473`). **Phase 1** (in-process 24-feature OCaml CIL extractor, Tier 0 static CIL rules, Tier 1 pure-OCaml GBDT ensemble, and Frama-C proxy plugin in [`../dropin-integration/eva_plugins/verified_heuristics/NOTES.md`](../dropin-integration/eva_plugins/verified_heuristics/NOTES.md)) is implemented and evaluated on all 19 targets of [`../realworld-benchmark/corpus_manifest.json`](../realworld-benchmark/corpus_manifest.json). **Phase 2** (32-feature schema, joint domain-conditioned partitioning, complexity and program-wide budget guards, sparse-label expansion, and Tier 2 CFG+WTO GNN ablation) is now in execution.

## 1. Motivation and Design Lesson from Heurix (SAS 2026)

Our critical assessment of **Heurix** (Mattar et al., SAS 2026) highlighted a strong architectural match with `Frama-C-Verification` alongside four engineering flaws we must not copy:

1. **Untrusted heuristics + formally verified domains:** In abstract interpretation, domain selection and trace-partitioning choices affect precision and termination, never soundness, provided the underlying domains and partitioning engine are formally proved sound. Because our extracted Eva domains carry a measurable overhead when all eight are activated globally (see [`../realworld-benchmark/README.md`](../realworld-benchmark/README.md)), selective activation is even more valuable on `frama-c-verified` than on stock Frama-C.
2. **Avoid Joern (`98s`/program) and heuristic C parsing:** Frama-C already parses preprocessed C99 into an exact typed `Cil_types.file` with CFG, Bourdoncle weak topological ordering (WTO), and optional PDG. Re-parsing C with Joern adds heavy multi-runtime fragility and wall-clock latency that dwarfs analysis time on small-to-medium codebases.
3. **Avoid cost-blind and unsoundness-blind labeling:** Raw alarm minimization without a wall-time cost term or coverage-drop guard rewards slow configurations and can reward soundness bugs that suppress alarms via silent path cuts (such as `#198` in [`../eva-glue-verified/README.md`](../eva-glue-verified/README.md)).
4. **Avoid coarse whole-program binary domain selection:** Global activation of `verified-multidim` or `verified-equality` causes blowups on large multi-module targets (`oscs_chrony`, `oscs_microstrain`, `oscs_x509_parser`). Frama-C/Eva supports per-function domain activation (`-eva-domains-function` / `Domain_mode`), which is the primary control lever.

## 2. Soundness-by-Construction Boundary (Zero TCB Expansion)

```mermaid
flowchart LR
    C["Preprocessed C99<br/>(CIL AST + CFG + WTO)"] --> FE["In-Process OCaml<br/>CIL Feature Extractor<br/>(milliseconds)"]
    FE --> Pred["Untrusted Heuristic Model<br/>(pure OCaml inference:<br/>Tier 0 rules / Tier 1 GBDT)"]
    Pred -->|"per-function Domain_mode<br/>+ budgeted CIL partitioning"| Eva["frama-c-verified Eva Engine"]
    subgraph TCB_Verified["Rocq 9.2 Verified Cores (S1 + S2 + Partitioning)"]
        V1["Eva Value Stack<br/>(Ival, Fval, Offsetmap,<br/>Cvalue, Model, Hptmap)"]
        V2["Built-In Verified Domains<br/>(sign, equality, taint,<br/>symbolic-locs, octagon,<br/>gauges, bitwise, multidim)"]
        V3["Partitioning_core<br/>(unroll, split, merge, WTO<br/>proved vs CompCert 3.18)"]
    end
    Eva --- TCB_Verified
```

- **Trusted Computing Base (TCB) property:** The feature extractor and predictor sit strictly outside the soundness TCB. Any misprediction can only produce extra false alarms or slower convergence; it cannot induce an unsound `Valid` verdict when all active domains and partitioning directives execute through Rocq-proved cores ([`../partitioning-verified/README.md`](../partitioning-verified/README.md), [`../domain-product-verified/README.md`](../domain-product-verified/README.md), and the Phase 4 S1/S2 shortlist in [`./ALIGNMENT_PLAN.md`](./ALIGNMENT_PLAN.md)).
- **Fail-closed safety caps:** Every predicted per-statement unroll factor, slevel budget, per-function domain count, and program-wide domain count is clamped by deterministic upper bounds and falls back to `cvalue` when complexity or budget caps are exceeded.

## 3. Phase 1 Measured Baseline and Wave 0 Forensics

All Phase 1 figures below are measured directly from [`../realworld-benchmark/reports/cil_heuristics_eval_report.json`](../realworld-benchmark/reports/cil_heuristics_eval_report.json) (offline `--network=none` run on `framac-realworld-corpus:local`, fork commit `8ee6814ae9`, end-to-end process wall time including CIL extraction, OCaml inference, and Eva analysis) and [`../realworld-benchmark/reports/cil_heuristics_dataset.json`](../realworld-benchmark/reports/cil_heuristics_dataset.json).

### 3.1 19-Target Evaluation Summary (Phase 1)

On the 13 targets where `full-domains-eva` completes (`full_domains_total_alarm_reduction = 229`), `tier1-apply` achieved a `2.37x` median speedup (`3.701x` geometric-mean speedup) over `full-domains-eva`, retained `93.89%` capped (`102.62%` raw) of its alarm reductions, and recorded `0` OOMs and `0` unexplained coverage drops with alarm drops (all Phase 1 exit gates passed). Heuristic overhead remained in the low-millisecond range (`7.84 ms` median extraction, `0.08 ms` median inference, `18.63 ms` median total, `98.31 ms` max total for `tier1-apply`).

| Config | Completed | Timeouts | OOMs | Median Wall (all 19, s) | Median Wall (13 full-comp., s) | Total Wall (all 19, s) | Alarm Red. (13 full-comp. raw / capped) | Retention vs Full (raw / capped, %) | Total Alarm Red. (completed) | Unexplained Cov. Drops | Median / Max Heur. Total (ms) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `cvalue` | `19/19` | `0` | `0` | `3.35` | `2.64` | `341.50` | `0 / 0` | `0.00 / 0.00` | `0` | `0` | `n/a` |
| `eva-precision-1` | `19/19` | `0` | `0` | `5.66` | `4.00` | `307.14` | `476 / 225` | `207.86 / 98.25` | `3571` | `11` | `n/a` |
| `eva-precision-2` | `18/19` | `1` | `0` | `8.73` | `5.77` | `935.71` | `545 / 229` | `237.99 / 100.00` | `3637` | `11` | `n/a` |
| `eva-precision-3` | `18/19` | `1` | `0` | `10.06` | `6.74` | `1296.91` | `842 / 229` | `367.69 / 100.00` | `3946` | `11` | `n/a` |
| `full-domains-eva-no-multidim` | `17/19` | `2` | `0` | `12.36` | `5.58` | `1251.90` | `121 / 121` | `52.84 / 52.84` | `156` | `3` | `n/a` |
| `full-domains-eva` | `13/19` | `6` | `0` | `23.57` | `18.39` | `2861.33` | `229 / 229` | `100.00 / 100.00` | `229` | `3` | `n/a` |
| `tier0-apply` | `17/19` | `2` | `0` | `7.93` | `4.59` | `1536.19` | `154 / 133` | `67.25 / 58.08` | `188` | `0` | `22.69 / 115.36` |
| `tier1-apply` | `18/19` | `1` | `0` | `5.05` | `3.88` | `1291.52` | `235 / 215` | `102.62 / 93.89` | `296` | `0` | `18.63 / 98.31` |
| `tier1-combine` | `17/19` | `2` | `0` | `4.97` | `3.76` | `1482.12` | `277 / 223` | `120.96 / 97.38` | `943` | `0` | `18.89 / 90.82` |

### 3.2 Phase 1 Training Dataset Label Distribution

[`../realworld-benchmark/reports/cil_heuristics_dataset.json`](../realworld-benchmark/reports/cil_heuristics_dataset.json) (`schema_version: "1.0"`) contains `2,748` function samples across `19` targets (`19` projects), `24` function features, and `61` total positive domain labels:

| Verified Domain | Positive Samples | Positive Rate (%) | Phase 1 Status |
| :--- | :---: | :---: | :--- |
| `gauges` | `17` | `0.62` | Trained (threshold `0.29`, high FP rate on complex functions) |
| `octagon` | `15` | `0.55` | Trained (threshold `0.60`) |
| `multidim` | `13` | `0.47` | Trained (threshold `0.32`, high FP rate on large drivers) |
| `symbolic-locs` | `10` | `0.36` | Trained (threshold `0.50`) |
| `equality` | `6` | `0.22` | Trained (threshold `0.19`, high FP rate) |
| `bitwise` | `0` | `0.00` | Zero positives in Phase 1 corpus |
| `sign` | `0` | `0.00` | Zero positives in Phase 1 corpus |
| `taint` | `0` | `0.00` | Zero positives (not an RTE alarm-reduction domain) |

### 3.3 Wave 0 Root-Cause Forensics (Five Phase 1 Failure Modes)

Wave 0 forensics against [`../realworld-benchmark/reports/cil_heuristics_eval_report.json`](../realworld-benchmark/reports/cil_heuristics_eval_report.json), [`../realworld-benchmark/reports/cil_heuristics_dataset.json`](../realworld-benchmark/reports/cil_heuristics_dataset.json), and [`../dropin-integration/eva_plugins/verified_heuristics/heuristic_model.ml`](../dropin-integration/eva_plugins/verified_heuristics/heuristic_model.ml) / [`../dropin-integration/eva_plugins/verified_heuristics/verified_heuristics.ml`](../dropin-integration/eva_plugins/verified_heuristics/verified_heuristics.ml) identified five specific root causes to address in Phase 2:

1. **Timeout #1 (`oscs_miniz`, `300s` cap) in both `tier1-apply` (`300.02s`, `rc=124`) and `tier1-combine` (`300.03s`, `rc=124`):**
   - Baseline `cvalue` completes in `61.05s` (`2,405` alarms) and `eva-precision-1` completes in `1.53s` (`27` alarms, `-2,378` alarms via `-3,071` dead-path statements pruned).
   - Phase 1 `tier1-apply` enabled `29` per-function domain assignments (with `slevels=0`) due to missing complexity/budget caps in `domain_is_safe_for_func`, no program-wide domain budget, and low calibrated thresholds (`gauges=0.29`, `equality=0.19`, `multidim=0.32`).
   - Specifically, `Gauges` had no statement, loop, nesting-depth, or cyclomatic-complexity cap and activated on `tinfl_decompress` (`stmts=1,127`, `cyc=229`, `loops=54`, `depth=8`, `ptr_derefs=197`, `bit_ops=201`), `tdefl_start_dynamic_block` (`stmts=399`, `cyc=55`, `loops=20`), `tdefl_flush_block` (`stmts=324`, `cyc=55`, `loops=16`), and `tdefl_compress_fast` (`stmts=262`, `cyc=41`, `depth=3`). Meanwhile, `Multidim` fired on four `tdefl_*` functions even though `oscs_miniz` has only one positive ground-truth label in the dataset (`tdefl_calculate_minimum_redundancy: octagon`).
2. **Timeout #2 (`oscs_chrony`, `600s` cap) in `tier1-combine` (`600.02s`, `rc=124`) and `29.5x` slowdown on `tweetnacl_crypto`:**
   - On `oscs_chrony`, `tier1-apply` succeeded in `253.02s` (`-40` alarms, `89` vs `129`, beating `eva-precision-1`'s `-13` while `eva-precision-2`/`3` and `full-domains-eva` timed out at `600s`), whereas `tier1-combine` timed out at `600.02s`. On `tweetnacl_crypto`, `tier1-apply` took `3.89s` (`-54` alarms) while `tier1-combine` took `114.89s` (`-71` alarms, `29.5x` slower).
   - Root cause in [`../dropin-integration/eva_plugins/verified_heuristics/verified_heuristics.ml`](../dropin-integration/eva_plugins/verified_heuristics/verified_heuristics.ml): `combine` mode computed `max_pred_unroll` across all functions in the file (e.g., `514` functions in `oscs_chrony`, where the `14`-statement helper `allocate_tqe` produced a large unroll value) and wrote that unclamped maximum to global `Eva.Parameters.AutoLoopUnroll`, forcing aggressive unrolling inside `Multidim+Gauges+Octagon` hot functions and bypassing per-loop joint coupling.
3. **Near-timeout and false-positive slowdowns on `oscs_microstrain`, `oscs_libspng`, and `oscs_jsmn`:**
   - `oscs_microstrain` (`600s` cap) took `505.52s` in `tier1-apply` (`-4` alarms) vs `151.04s` in `cvalue`, `227.68s` (`-649` alarms) in `tier1-combine`, and `31.78s` (`-657` alarms) in `eva-precision-1`. Root cause: `oscs_microstrain::main` (`stmts=1,788`, `cyc=285`, `loops=156`, `fanout=591`, `float_ops=570`, `0` positive labels) received false-positive `Multidim` and `Gauges` assignments because `domain_is_safe_for_func` lacked cyclomatic-complexity, loop-count, and fan-out caps.
   - Similarly, `oscs_libspng` slowed from `22.55s` (`cvalue`) to `91.62s` (`tier1-apply`, `0` alarm reduction) due to false-positive domain stacks on `read_chunks_before_idat` (`stmts=655`, `cyc=146`, `fanout=29`) and `spng_decode_image` (`stmts=427`, `cyc=107`, `depth=3`, `fanout=20`), and `oscs_jsmn` took `61.38s` (`-11` alarms) vs `12.75s` (`-22` alarms) in `eva-precision-1`.
4. **Zero positive labels for `bitwise`, `sign`, and `taint`:**
   - All `61` positive labels in the Phase 1 dataset fell into `gauges`, `octagon`, `multidim`, `symbolic-locs`, and `equality`, leaving `bitwise`, `sign`, and `taint` completely untrained (`0` positives).
5. **Dead `slevel` predictor and static-bound-only loop unrolling:**
   - `predict_fn_slevel` required `selected_domains <> []` and `split_count >= 2`, yielding `slevels = 0` on `13/19` targets in `tier1-apply`. Functions needing trace partitioning without expensive relational domains received zero `slevel` and zero splits.
   - `predict_loop_unroll` gated on `lp_static_bound_detectable` (compile-time constant bounds only), missing dynamically or struct-bounded loops handled by `UnrollAuto`: `oscs_microstrain` had only `6/255` statically bounded loops, `oscs_genann` had `2/32` (`tier1-apply` `-18` alarms in `5.05s` vs `eva-precision-1` `-163` alarms in `9.21s`), and `musl_string` had `0/28` (`tier1-apply` `-1` alarm in `0.75s` vs `eva-precision-1` `-33` alarms in `0.68s`). Across all completed targets, this partitioning gap explains why `tier1-apply` reduced `296` alarms vs `3,571` for `eva-precision-1` (and `943` for `tier1-combine`).

## 4. Phase 2 Architecture and Wave 1 Interface Contract

Phase 2 upgrades all four components along a shared, zero-conflict interface contract between [`../dropin-integration/eva_plugins/verified_heuristics/cil_features.ml`](../dropin-integration/eva_plugins/verified_heuristics/cil_features.ml), [`../dropin-integration/eva_plugins/verified_heuristics/heuristic_model.ml`](../dropin-integration/eva_plugins/verified_heuristics/heuristic_model.ml), [`../dropin-integration/eva_plugins/verified_heuristics/verified_heuristics.ml`](../dropin-integration/eva_plugins/verified_heuristics/verified_heuristics.ml), [`../realworld-benchmark/domain_heuristics.py`](../realworld-benchmark/domain_heuristics.py), [`../realworld-benchmark/train_heuristics.py`](../realworld-benchmark/train_heuristics.py), and the new Tier 2 ablation script `realworld-benchmark/ablate_tier2_gnn.py`.

### 4.1 32-Feature Native CIL Schema (`schema_version: "2.0"`) and Optional CFG+WTO Graph Export

Indices `0..23` (`CIL_FUNCTION_FEATURE_NAMES_V1`) are preserved verbatim for backward compatibility with `"1.0"` datasets and existing tests. Indices `24..31` are appended in fixed canonical order in both `cil_features.ml` and Python (`domain_heuristics.py`, `train_heuristics.py`):

| Index | Feature Name | Type | Purpose |
| :---: | :--- | :---: | :--- |
| `0..23` | Phase 1 canonical features | float | Preserved verbatim (`stmt_count` through `const_bounded_loops`) |
| `24` | `max_loop_stmt_count` | int -> float | Largest WTO loop body statement count in the function (cost proxy) |
| `25` | `max_loop_inner_branches` | int -> float | Maximum inner branch count across the function's WTO loops |
| `26` | `unbounded_loop_count` | int -> float | Natural loops with `not lp_static_bound_detectable` (`UnrollAuto` / `slevel` signal) |
| `27` | `branch_count` | int -> float | Total `If` and `Switch` statements in the function |
| `28` | `post_merge_deref_branches` | int -> float | Branches with `br_post_merge_derefs >= 2` (conditional split signal) |
| `29` | `callgraph_depth_from_entry` | int -> float | BFS hops from `Kernel.MainFunction` (`-1` if unreachable; `0` if entry point is unresolved) |
| `30` | `callgraph_transitive_callees` | int -> float | Distinct transitively reachable defined callees (separates leaf kernels from giant drivers) |
| `31` | `estimated_cost_score` | float | Deterministic static cost proxy: `stmt_count * (1.0 + 0.5 * max_loop_nesting_depth) + 10.0 * loop_count + 2.0 * cyclomatic_complexity` |

Additional `"2.0"` extractor records and flags:
- **Loop record additions (`loop_features`):** `lp_is_in_switch : bool` and `lp_has_bitop : bool` (capturing state-machine and bitwise loops such as `tinfl_decompress`).
- **Branch record additions (`branch_features`):** `br_cond_has_bitwise : bool` and `br_cond_has_signed : bool`.
- **Optional CFG+WTO graph export:** CLI flag `-verified-heuristic-dump-graph` (boolean, default `false`) enables emitting per-function `"cfg_wto_graph": {"nodes": [{"sid": int, "kind": str, "wto_depth": int, "derefs": int}], "edges": [[src_sid, dst_sid]], "wto_heads": [sid]}` during feature JSON dumps so the Tier 2 GNN ablation consumes native CIL CFG+WTO graphs with zero overhead during normal Eva runs.

### 4.2 Joint Domain-Conditioned Partitioning

Phase 2 replaces decoupled, domain-gated partitioning heuristics with joint domain-conditioned models over a **40-element conditioning vector** `[32 CIL features; 8 predicted domain bits]` where indices `32..39` follow `all_domains` order (`Sign`, `Equality`, `Symbolic_locs`, `Taint`, `Octagon`, `Gauges`, `Bitwise`, `Multidim`):

- **Dataset schema additions (`partitioning_labels` per sample in `domain_heuristics.py`):**
  - `slevel_bucket` in `{0, 1, 2, 3}` mapping to slevel `{0, 8, 16, 32}`,
  - `unroll_bucket` in `{0, 1, 2, 3}` mapping to `UnrollAuto` / `UnrollAmount` cap `{0, 8, 16, 32}`,
  - `split_enabled` in `{0, 1}` (conditional split toggle for eligible post-merge dereference branches),
  - `conditioned_on_domains` (`list[str]`), `partitioning_alarm_delta` (`int`), and `partitioning_wall_delta_s` (`float`).
- **Cost-aware, coverage-safe partitioning labeler:** Accepts a partitioning step only when `exit_code == 0`, wall time stays within `max_wall_s`, `is_coverage_drop_with_alarm_drop` is false (or verified dead-path pruning), and `alarms_total + cost_weight * wall_s` improves. Redundant large loop unrolling is suppressed when `gauges` or `multidim` already discharges loop alarms.
- **Pure-OCaml Tier 1 partitioning heads and codegen contract:** `train_heuristics.py` trains using out-of-fold predicted domain bits (zero target leakage) and writes exclusively between `(* BEGIN GENERATED TIER1 GBDT MODEL *)` and `(* END GENERATED TIER1 GBDT MODEL *)` in [`../dropin-integration/eva_plugins/verified_heuristics/heuristic_model.ml`](../dropin-integration/eva_plugins/verified_heuristics/heuristic_model.ml):
  - `tier1_model_version : string` and `tier1_gbdt_heads : gbdt_head array` (8 domain heads in `priority_order`),
  - `tier1_slevel_head : part_bucket_head` over `pb_classes = [| 0; 8; 16; 32 |]` (`pb_heads : binary_gbdt_head array`, falling back cleanly to Tier 0 rules when empty),
  - `tier1_unroll_head : part_bucket_head` over `pb_classes = [| 0; 8; 16; 32 |]` (driving `ld_auto : bool` for `UnrollAuto` vs `UnrollAmount`),
  - `tier1_split_head : binary_gbdt_head` for conditional branch splitting.
- **Decoupling from `selected_domains <> []`:** Bounded reachable functions receive predicted `slevel`, `UnrollAuto` on bounded/semi-bounded natural loops, and conditional `split` directives even when `fp_domains = []`, closing the Phase 1 precision gap on `oscs_miniz`, `oscs_microstrain`, `oscs_genann`, and `musl_string` without activating expensive relational domains.

### 4.3 Complexity Caps, Program-Wide Budget Guards, and `combine`-Mode Fix

To prevent timeout regressions and high-cost false positives in both inference and training:

1. **Unreachable-function gate:** Any function with `fn_callgraph_depth_from_entry < 0` is gated to `false` for all verified domains and partitioning directives (if the entry point cannot be resolved, depth defaults safely to `0` so single-function library runs are not suppressed).
2. **Tightened per-domain caps in `domain_is_safe_for_func`:**
   - `Multidim`: `not is_recursive && not has_indirect_call && stmt_count <= 400 && cyclomatic_complexity <= 50 && loop_count <= 20 && max_loop_nesting_depth <= 4 && callgraph_fan_out <= 30`.
   - `Gauges`: `not is_recursive && stmt_count <= 500 && cyclomatic_complexity <= 60 && loop_count <= 25 && max_loop_nesting_depth <= 4 && callgraph_fan_out <= 40`.
   - `Octagon`: `stmt_count <= 400 && cyclomatic_complexity <= 50 && loop_count <= 15`.
   - `Equality | Symbolic_locs`: `stmt_count <= 600 && cyclomatic_complexity <= 80 && loop_count <= 25`.
   - `Bitwise | Sign | Taint`: `stmt_count <= 1200`.
3. **Program-wide domain budget (`max_total_domains`):** New CLI flag `-verified-heuristic-max-total-domains` (default `24`). `predict_file` ranks candidate `(fn, domain)` pairs by `confidence / (1.0 + log1p(max(0.0, estimated_cost_score)))` and retains at most `max_total_domains` across the translation unit before running joint partitioning inference.
4. **Bounded `combine`-mode unrolling (`max_auto_unroll_combine`):** New CLI flag `-verified-heuristic-max-combine-unroll` (default `16`). `verified_heuristics.ml` no longer copies an unclamped single-function `max_pred_unroll` to global `Eva.Parameters.AutoLoopUnroll`; global `AutoLoopUnroll` is clamped to `min caps.max_auto_unroll_combine 16` (and further bounded to `<= 8` when `Multidim` is active in the file), resolving the `oscs_chrony` timeout and `tweetnacl_crypto` slowdown.
5. **Cost-penalized CV threshold calibration (`train_heuristics.py`):** During 5-fold cross-project CV threshold selection, false positives on high-cost functions (`estimated_cost_score`, `stmt_count`, `loop_count`, `cyclomatic_complexity`) carry explicit cost penalties so threshold calibration favors high precision on complex drivers rather than permissive low thresholds.

### 4.4 Sparse-Label Expansion and Strict Cross-Project CV Isolation

To resolve the `0`-positive gap for `bitwise` and `sign` without leaking project files across cross-validation folds:

- **Strict `project_id` split key:** Every sample carries a canonical `project_id`. All 5-fold cross-project CV splits in `train_heuristics.py` and `ablate_tier2_gnn.py` group strictly by `project_id`, keeping the 19 [`../realworld-benchmark/corpus_manifest.json`](../realworld-benchmark/corpus_manifest.json) projects intact and isolated from every expansion source.
- **Bitwise and sign expansion sources:**
  1. **VerKer Linux kernel routines** ([`../realworld-benchmark/verker_manifest.json`](../realworld-benchmark/verker_manifest.json) in `framac-verker-corpus:local`), grouped together under a single `project_id = "verker_linux"`: word-at-a-time bitmask and string/memory routines (`strscpy.c`, `memchr_inv.c`, `ctype.c`, `hex2bin.c`, `kstrtobool.c`, and Eva-passing mem/string routines).
  2. **Repository verified crypto case studies** (one distinct `project_id` per study, zero overlap with `corpus_manifest.json`): [`../aes128-case-study/c/aes128.c`](../aes128-case-study/c/aes128.c) (`case_aes128`), [`../sha3-kdf-case-study/c/sha3_keccak.c`](../sha3-kdf-case-study/c/sha3_keccak.c) (`case_sha3_kdf`), [`../mlkem1024-case-study/c/mlkem1024_codec.c`](../mlkem1024-case-study/c/mlkem1024_codec.c) and [`../mlkem1024-case-study/c/mlkem1024_ntt.c`](../mlkem1024-case-study/c/mlkem1024_ntt.c) (`case_mlkem1024`), [`../ecgdsa-case-study/c/bp256_field.c`](../ecgdsa-case-study/c/bp256_field.c) (`case_ecgdsa`), and [`../p384-case-study/c/p384_field.c`](../p384-case-study/c/p384_field.c) (`case_p384`).
  3. **Targeted oracle probes:** [`../bitwise-offsm-verified/diff/c99_bitwise_offsm_oracle.c`](../bitwise-offsm-verified/diff/c99_bitwise_offsm_oracle.c) (`probe_bitwise_oracle`) and [`../inout-sign-verified/diff/c99_inout_sign_oracle.c`](../inout-sign-verified/diff/c99_inout_sign_oracle.c) (`probe_sign_oracle`).
- **Honest structural boundary for `verified-taint`:** `verified-taint` is a data/control-taint propagation and secure-flow domain (`-eva-domains verified-taint` / ACSL `\taint` predicates), not an RTE alarm-reduction domain. Standard RTE alarm-delta labeling yields `0` positives on targets without taint annotations, and Phase 2 does **not** fabricate synthetic RTE labels for `taint`. Instead, `taint` is either labeled strictly on taint-annotated harnesses under [`../taint-verified/diff/live`](../taint-verified/diff/live) (`project_id = "probe_taint_live"`) via taint/secure-flow precision checks, or its RTE head remains explicitly inactive (`base_score = -4.0`) so zero false-positive `taint` activations pollute RTE runs.

### 4.5 Tier 2 CFG+WTO Message-Passing GNN Ablation (Gate 3)

`realworld-benchmark/ablate_tier2_gnn.py` (Python stdlib-only, deterministic) evaluates a compact 2-layer GraphSAGE/GCN-style message-passing GNN operating directly on the native CIL `cfg_wto_graph` exported by `-verified-heuristic-dump-graph`, on the exact same 5-fold cross-project `project_id` splits as `train_heuristics.py`, writing `realworld-benchmark/reports/cil_heuristics_tier2_ablation.json`:

- **Gate 3 promotion rule (`PROMOTE` vs `ARCHIVE_NO_GO`):** Tier 2 is promoted to OCaml runtime integration **only** if it strictly beats Tier 1 GBDT on **both** (1) cross-project cost-penalized utility across the 5 folds **and** (2) end-to-end wall time including CFG+WTO graph extraction, serialization, and model inference. Otherwise, the ablation is recorded as `ARCHIVE_NO_GO` with concrete quantitative metrics and Tier 1 remains the sole deployed predictor.

## 5. Mandatory Evaluation and Exit Gates

Before Phase 2 plugin updates are synchronized to `../frama-c-verified`:

1. **Offline reproducibility (`--network=none`):** All re-labeling, training, ablation, fork builds, and 19-target evaluations execute strictly offline in ephemeral Docker containers (`docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f`, never `-v` bind mounts on OneDrive).
2. **End-to-end wall accounting:** Every reported wall time includes CIL feature extraction, optional graph export, model inference, AST directive injection, and Eva analysis time.
3. **19-target corpus gates ([`../realworld-benchmark/corpus_manifest.json`](../realworld-benchmark/corpus_manifest.json)):**
   - **Zero soundness regressions:** `0` unexplained `coverage_drop_with_alarm_drop` anomalies across all 19 targets.
   - **Zero OOMs and zero timeouts target:** `0` OOMs (`exit 137`), strictly fewer timeouts than `full-domains-eva`, and Phase 2 target of `0` timeouts in both `tier1-apply` and `tier1-combine` (specifically resolving `oscs_miniz` and `oscs_chrony`).
   - **Speedup and precision retention:** Median wall time on the 13 `full-domains-eva`-completing targets strictly faster than `full-domains-eva` while retaining at least `80%` of its verified alarm reductions, and improving total completed-target alarm reduction over Phase 1's `296` (`tier1-apply`) via joint domain-conditioned partitioning.
   - **Tier 2 Gate 3:** Explicit `PROMOTE` or `ARCHIVE_NO_GO` verdict recorded in `realworld-benchmark/reports/cil_heuristics_tier2_ablation.json`.
   - **Zero external runtime dependencies:** `frama-c-verified` retains zero Python/JVM/external shared-library runtime dependencies and passes `audit_manifest.py` and `run_fork_assessment.py --ptests`.

## 6. Phase 2 Results (Wave 2 Placeholder — Pending Offline Execution)

> **Pending Wave 2 execution.** The placeholder tables below are reserved for Wave 2 to populate verbatim from the committed offline JSON reports once Wave 2 completes re-labeling (`cil_heuristics_dataset.json` `schema_version: "2.0"`), Tier 1 joint retraining, Tier 2 CFG+WTO GNN ablation (`cil_heuristics_tier2_ablation.json`), and the 19-target evaluation (`cil_heuristics_eval_report.json`). Do not fill with estimates.

### 6.1 Phase 2 Dataset and Sparse-Label Summary (`schema_version: "2.0"`)

| Metric / Domain | Phase 1 Baseline (`v1.0`) | Phase 2 Re-Labeled (`v2.0`) | Source Report |
| :--- | :---: | :---: | :--- |
| Total function samples / projects | `2,748` / `19` | `TBD (Wave 2)` | `cil_heuristics_dataset.json` |
| Feature count | `24` | `32` | `cil_heuristics_dataset.json` |
| `gauges` positives | `17` | `TBD (Wave 2)` | `cil_heuristics_dataset.json` |
| `octagon` positives | `15` | `TBD (Wave 2)` | `cil_heuristics_dataset.json` |
| `multidim` positives | `13` | `TBD (Wave 2)` | `cil_heuristics_dataset.json` |
| `symbolic-locs` positives | `10` | `TBD (Wave 2)` | `cil_heuristics_dataset.json` |
| `equality` positives | `6` | `TBD (Wave 2)` | `cil_heuristics_dataset.json` |
| `bitwise` positives | `0` | `TBD (Wave 2)` | `cil_heuristics_dataset.json` |
| `sign` positives | `0` | `TBD (Wave 2)` | `cil_heuristics_dataset.json` |
| `taint` positives (taint-mode / RTE-mode) | `0` / `0` | `TBD (Wave 2)` | `cil_heuristics_dataset.json` |
| Partitioning labeled functions (`slevel` / `unroll` / `split`) | `n/a` | `TBD (Wave 2)` | `cil_heuristics_dataset.json` |

### 6.2 Phase 2 19-Target Evaluation Summary

| Config | Completed | Timeouts | OOMs | Median Wall (all 19, s) | Median Wall (13 full-comp., s) | Total Wall (all 19, s) | Retention vs Full (raw / capped, %) | Total Alarm Red. (completed) | Unexplained Cov. Drops | Median / Max Heur. Total (ms) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `tier0-apply` (Phase 2) | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` |
| `tier1-apply` (Phase 2) | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` |
| `tier1-combine` (Phase 2) | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` |

### 6.3 Phase 2 Targeted Forensics Regression Check

| Target | Phase 1 `tier1-apply` (wall / delta) | Phase 1 `tier1-combine` (wall / delta) | Phase 2 `tier1-apply` (wall / delta) | Phase 2 `tier1-combine` (wall / delta) |
| :--- | :---: | :---: | :---: | :---: |
| `oscs_miniz` | `TO 300.02s` | `TO 300.03s` | `TBD (Wave 2)` | `TBD (Wave 2)` |
| `oscs_chrony` | `253.02s / -40` | `TO 600.02s` | `TBD (Wave 2)` | `TBD (Wave 2)` |
| `oscs_microstrain` | `505.52s / -4` | `227.68s / -649` | `TBD (Wave 2)` | `TBD (Wave 2)` |
| `tweetnacl_crypto` | `3.89s / -54` | `114.89s / -71` | `TBD (Wave 2)` | `TBD (Wave 2)` |
| `oscs_genann` | `5.05s / -18` | `4.97s / -2` | `TBD (Wave 2)` | `TBD (Wave 2)` |
| `musl_string` | `0.75s / -1` | `0.75s / -1` | `TBD (Wave 2)` | `TBD (Wave 2)` |

### 6.4 Tier 2 CFG+WTO GNN Ablation Summary (Gate 3)

| Model | 5-Fold Cross-Project Macro F1 | Cost-Penalized Utility | Median Extraction + Inference (ms/file) | Gate 3 Verdict |
| :--- | :---: | :---: | :---: | :---: |
| Tier 1 Pure-OCaml GBDT (32-feat) | `TBD (Wave 2)` | `TBD (Wave 2)` | `TBD (Wave 2)` | Baseline |
| Tier 2 Compact CFG+WTO GNN | `TBD (Wave 2)` | `TBD (Wave 2)` | `TBD (Wave 2)` | `TBD (PROMOTE / ARCHIVE_NO_GO)` |
