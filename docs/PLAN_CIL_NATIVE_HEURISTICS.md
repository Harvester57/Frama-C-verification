# CIL-Native Per-Function Verified-Domain and Partitioning Heuristics

> **Status: Phase 2 complete (Option A strictly out-of-sample evaluation & honest retention verdict).** The Alignment Freeze recorded in [`../AGENTS.md`](../AGENTS.md) Section 7 and [`./ALIGNMENT_PLAN.md`](./ALIGNMENT_PLAN.md) was lifted on `2026-12-16` after Phases 0-7 merged on `main` (PRs `#472` and `#473`). **Phase 2** implemented the 32-feature native CIL schema (`schema_version: "2.0"`), CFG-dominance and immediate-post-dominator static extraction fixes (`collect_loop_init_consts`, `count_post_merge_derefs`), tightened complexity and program-wide budget guards (`max_total_domains=24`, `max_combine_unroll=16`), per-domain semantic feature allowlists, leak-free nested inner-CV threshold calibration, joint domain-conditioned partitioning, and symmetric strictly out-of-sample 19-target evaluation. **Tier 2 GNN was formally cancelled (`ARCHIVE_NO_GO` upfront).** Under strictly out-of-sample evaluation, `tier1-apply` and `tier1-combine` resolved all timeouts (`19/19` completed, `0` timeouts, `0` OOMs, `0` unexplained coverage drops, `3.993x` median speedup over `full-domains-eva`, `2,585` / `2,656` total alarm reductions), **but did not clear the `80%`/`95%` capped alarm-reduction retention gate (`37.50%` / `56.67%` OOS) or beat `-eva-precision 1` (`3,571` reductions, `0` timeouts, `327.71s` total)** due to extreme positive-label scarcity (`62` domain positives across `2,869` functions / `24` projects). Consequently, `-verified-heuristic-mode off` (with `suggest` / `tier0` for opt-in advisory use) remains the recommended default while preserving all Phase 2 safety guards and static extraction fixes.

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

### 3.1 19-Target Evaluation Summary (Phase 1 Historical Snapshot — In-Sample Caveat)

> **Methodological caveat identified by pre-Wave-2 adversarial audit:** Phase 1's `tier1-apply` (`93.89%` capped retention, `2.37x` median speedup) and `tier1-combine` (`97.38%`) numbers below were evaluated **in-sample** on the same 19 targets used to train `trained-2748fn-33139c2b`, while Phase 1's 5-fold cross-project CV micro-precision was only `10.7%` (`26 TP / 218 FP`), trees memorized unrelated corpus artifacts (`Multidim` splitting on `float_op_count`; `Gauges` splitting on `bitwise_op_count`), and `coverage_drop_triage` was left `null` on `eva-precision-1/2/3`. Phase 2 (Sections 4 and 6) corrects all four flaws and reports strictly out-of-sample, symmetrically triaged results.

On the 13 targets where `full-domains-eva` completed in Phase 1 (`full_domains_total_alarm_reduction = 229`), in-sample `tier1-apply` recorded a `2.37x` median speedup (`3.701x` geometric-mean speedup) over `full-domains-eva`, `93.89%` capped (`102.62%` raw) retention, `0` OOMs, and `0` unexplained coverage drops (`7.84 ms` median extraction, `0.08 ms` median inference, `18.63 ms` median total, `98.31 ms` max total):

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

## 4. Phase 2 Architecture and Option A Methodological Fixes

Phase 2 upgrades all four components along a shared, zero-conflict interface contract between [`../dropin-integration/eva_plugins/verified_heuristics/cil_features.ml`](../dropin-integration/eva_plugins/verified_heuristics/cil_features.ml), [`../dropin-integration/eva_plugins/verified_heuristics/heuristic_model.ml`](../dropin-integration/eva_plugins/verified_heuristics/heuristic_model.ml), [`../dropin-integration/eva_plugins/verified_heuristics/verified_heuristics.ml`](../dropin-integration/eva_plugins/verified_heuristics/verified_heuristics.ml), [`../realworld-benchmark/domain_heuristics.py`](../realworld-benchmark/domain_heuristics.py), and [`../realworld-benchmark/train_heuristics.py`](../realworld-benchmark/train_heuristics.py).

### 4.1 32-Feature Native CIL Schema (`schema_version: "2.0"`) and CFG Static Extraction Fixes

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

Additional `"2.0"` extractor records and static CFG correctness fixes:
- **Loop record additions (`loop_features`):** `lp_is_in_switch : bool` and `lp_has_bitop : bool` (capturing state-machine and bitwise loops such as `tinfl_decompress`).
- **Branch record additions (`branch_features`):** `br_cond_has_bitwise : bool` and `br_cond_has_signed : bool`.
- **CFG must-constant propagation for loop initializers (`compute_reaching_const_outs` / `collect_loop_init_consts`):** Replaces the Phase 1 `fundec.sallstmts` scan (which ignored CFG order, reassignments, branch conflicts, address-taken variables, and defaulted missing initializers to `0`). A loop induction variable is now statically bounded only when a unique constant value reaches every non-loop entry predecessor of the WTO head.
- **Immediate post-dominator merge detection (`compute_ipdom` / `count_post_merge_derefs`):** Replaces the Phase 1 blind 4-hop forward BFS (which miscounted dereferences inside `then`/`else` arms as post-merge derefs). Computes Cooper-Harvey-Kennedy immediate post-dominators over the reversed CFG with a virtual `EXIT` sink, excludes all statements inside the branch arms (`arm_sids`), verifies at least two distinct outgoing CFG successors reach the merge statement, and counts dereferences strictly within 3 forward hops starting at the merge point. Both fixes were verified live on 9 C regression cases inside `framac-realworld-corpus:local`.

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
5. **Per-domain semantic feature allowlists (`DOMAIN_ALLOWED_FEATURES`) and leak-free nested inner-CV threshold calibration (`train_heuristics.py`):**
   - Each of the 8 domains is restricted during GBDT and linear training to physically relevant semantic features plus the common complexity/callgraph gating features (preventing `multidim` from splitting on `float_op_count` and `gauges` from splitting on `bitwise_op_count` / `bitwise_density`).
   - Decision thresholds are calibrated strictly inside each training fold via nested inner cross-project CV (`calibrate_thresholds_nested_inner`), never touching held-out outer test labels. `--emit-fold-models-dir` emits the 5 strictly out-of-sample per-fold OCaml models and `fold_manifest.json` so every corpus target is evaluated strictly out-of-sample.

### 4.4 Sparse-Label Expansion and Strict Cross-Project CV Isolation

To address the `0`-positive gap for `bitwise` and `sign` without leaking project files across cross-validation folds:

- **Strict `project_id` split key:** Every sample carries a canonical `project_id`. All 5-fold cross-project CV splits in [`../realworld-benchmark/train_heuristics.py`](../realworld-benchmark/train_heuristics.py) group strictly by `project_id`, keeping the 19 [`../realworld-benchmark/corpus_manifest.json`](../realworld-benchmark/corpus_manifest.json) projects intact and isolated from every expansion source.
- **Bitwise and sign expansion sources:**
  1. **VerKer Linux kernel routines** ([`../realworld-benchmark/verker_manifest.json`](../realworld-benchmark/verker_manifest.json) in `framac-verker-corpus:local`), grouped together under a single `project_id = "verker_linux"` (`88` extracted function samples).
  2. **Verified crypto case studies** (migrated to [Harvester57/Frama-C-case-studies](https://github.com/Harvester57/Frama-C-case-studies); one distinct `project_id` per study, zero overlap with `corpus_manifest.json`): [`aes128-case-study/c/aes128.c`](https://github.com/Harvester57/Frama-C-case-studies/blob/main/aes128-case-study/c/aes128.c), [`sha3-kdf-case-study/c/sha3_keccak.c`](https://github.com/Harvester57/Frama-C-case-studies/blob/main/sha3-kdf-case-study/c/sha3_keccak.c), [`mlkem1024-case-study/c/mlkem1024_codec.c`](https://github.com/Harvester57/Frama-C-case-studies/blob/main/mlkem1024-case-study/c/mlkem1024_codec.c), [`ecgdsa-case-study/c/bp256_field.c`](https://github.com/Harvester57/Frama-C-case-studies/blob/main/ecgdsa-case-study/c/bp256_field.c), and [`p384-case-study/c/p384_field.c`](https://github.com/Harvester57/Frama-C-case-studies/blob/main/p384-case-study/c/p384_field.c) (`case_p384` completed within budget and yielded partitioning positives on `p384_sc_mont_mul` and `p384_fe_get_bit`).
  3. **Targeted oracle probes:** [`../bitwise-offsm-verified/diff/c99_bitwise_offsm_oracle.c`](../bitwise-offsm-verified/diff/c99_bitwise_offsm_oracle.c) (`probe_bitwise_oracle`) and [`../inout-sign-verified/diff/c99_inout_sign_oracle.c`](../inout-sign-verified/diff/c99_inout_sign_oracle.c) (`probe_sign_oracle`, yielding `1` genuine `sign` positive on `main`).
- **Honest structural boundary for `verified-taint` and `verified-bitwise`:** `verified-taint` is a data/control-taint propagation and secure-flow domain (`-eva-domains verified-taint` / ACSL `\taint` predicates), not an RTE alarm-reduction domain. All 6 harnesses under [`../taint-verified/diff/live`](../taint-verified/diff/live) (`project_id = "probe_taint_live"`) were probed via taint-assertion precision checks rather than fabricating RTE labels (`0` positives). Likewise, `verified-bitwise` yielded `0` genuine alarm-reducing positives across the 24 probed projects because `cvalue`'s bitmask propagation already resolves simple masks on these harnesses; its head remains honestly inactive (`[]` splits).

### 4.5 Tier 2 CFG+WTO Message-Passing GNN Status (`ARCHIVE_NO_GO` Upfront)

Tier 2 CFG+WTO GNN ablation (`ablate_tier2_gnn.py` and `-verified-heuristic-dump-graph` / `cfg_wto_graph` export) was **formally cancelled (`ARCHIVE_NO_GO` upfront)** prior to Wave 2 offline execution and removed from the codebase for four concrete technical reasons:

1. **Information-starved undirected CFG representation:** A 4-field node encoding (`sid`, `kind`, `wto_depth`, `derefs`) over undirected edges strips expression semantics, lvalue/type structure, and dataflow direction needed to distinguish abstract domains.
2. **128-node truncation on real C functions:** Truncating graphs at `128` nodes discards the majority of statements in the large complex functions (`300-1,800` statements) where domain selection and timeout avoidance actually matter.
3. **Extreme positive-label scarcity:** With only `6-17` positive labels per domain across `24` C projects, a learned message-passing GNN cannot generalize reliably across projects and amplifies overfitting risk relative to allowlist-constrained low-depth trees.
4. **Non-representative static latency proxy:** Estimating end-to-end Gate 3 wall time from a fabricated `10 ms` per-false-positive penalty constant does not reflect real Eva multi-domain runtime variance (`1s` to `600s` timeouts).

## 5. Mandatory Evaluation and Exit Gates

Before any heuristic predictor mode is promoted as a default in `../frama-c-verified`:

1. **Offline reproducibility (`--network=none`):** All re-labeling, training, fork builds, and 19-target evaluations execute strictly offline in ephemeral Docker containers (`docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f`, never `-v` bind mounts on OneDrive).
2. **End-to-end wall accounting & strictly out-of-sample protocol:** Every reported wall time includes CIL feature extraction, pure-OCaml inference, AST directive injection, and Eva analysis time. Each of the 19 corpus targets must be evaluated under the fold model whose training set and nested threshold calibration strictly excluded that target's `project_id`; any full-corpus evaluation is labeled explicitly as `in_sample_reference_only` and excluded from generalization gates.
3. **Symmetric `coverage_drop_triage` and `-eva-precision 1` baseline:** Every configuration with `coverage_drop_with_alarm_drop` (including `eva-precision-1..3` and `full-domains-eva*`) is triaged symmetrically against vanilla domains or stock upstream Frama-C. `-eva-precision 1` serves as the primary practical baseline alongside `cvalue` and `full-domains-eva`.
4. **19-target corpus exit gates ([`../realworld-benchmark/corpus_manifest.json`](../realworld-benchmark/corpus_manifest.json)):**
   - **Zero soundness regressions:** `0` unexplained `coverage_drop_with_alarm_drop` anomalies across all 19 targets.
   - **Zero OOMs and zero timeouts:** `0` OOMs (`exit 137`) and `0` timeouts in strictly out-of-sample `tier1-apply` and `tier1-combine`.
   - **Speedup and precision retention:** Median wall time strictly faster than `full-domains-eva` while retaining at least `80%` (Phase 2 stretch bar: `95%`) of its capped verified alarm reductions, and beating or matching `-eva-precision 1` cleanly out-of-sample before changing the plugin default from `off`.
   - **Zero external runtime dependencies:** `frama-c-verified` retains zero Python/JVM/external shared-library runtime dependencies.

## 6. Phase 2 Measured Results (Strictly Out-of-Sample, Symmetric Triage)

All Phase 2 figures below are copied verbatim from [`../realworld-benchmark/reports/cil_heuristics_dataset.json`](../realworld-benchmark/reports/cil_heuristics_dataset.json) (`schema_version: "2.0"`) and [`../realworld-benchmark/reports/cil_heuristics_eval_report.json`](../realworld-benchmark/reports/cil_heuristics_eval_report.json) (`schema_version: "2.0"`, offline `--network=none` on `framac-realworld-corpus:local`, fork commit `fc5438d974`).

### 6.1 Phase 2 Dataset and Strict 5-Fold Cross-Project CV Summary (`schema_version: "2.0"`)

| Metric / Domain | Phase 1 (`v1.0`) | Phase 2 (`v2.0`) | OOS 5-Fold CV (`TP / FP / FN`) | OOS Precision / Recall / F1 | OOS ROC-AUC | High-Cost FP | Nested Median Threshold |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Total samples / projects | `2,748` / `19` | `2,869` / `24` | `2 / 10 / 60` (micro) | `16.67%` / `3.23%` / `5.41%` | `0.8474` (macro) | `4` | nested inner CV |
| Feature count | `24` | `32` | `n/a` | `n/a` | `n/a` | `n/a` | allowlist-constrained |
| `gauges` | `17` | `17` | `0 / 7 / 17` | `0.00%` / `0.00%` / `0.00%` | `0.8077` | `3` | `0.85` |
| `octagon` | `15` | `15` | `1 / 2 / 14` | `33.33%` / `6.67%` / `11.11%` | `0.8912` | `1` | `0.61` |
| `multidim` | `13` | `13` | `0 / 0 / 13` | `0.00%` / `0.00%` / `0.00%` | `0.8434` | `0` | `0.68` |
| `symbolic-locs` | `10` | `10` | `1 / 1 / 9` | `50.00%` / `10.00%` / `16.67%` | `0.8684` | `0` | `0.85` |
| `equality` | `6` | `6` | `0 / 0 / 6` | `0.00%` / `0.00%` / `0.00%` | `0.7952` | `0` | `0.85` |
| `sign` | `0` | `1` | `0 / 0 / 1` | `0.00%` / `0.00%` / `0.00%` | `0.8785` | `0` | `0.85` |
| `bitwise` | `0` | `0` | `0 / 0 / 0` | `n/a` | `n/a` | `0` | `0.50` (inactive) |
| `taint` | `0` | `0` | `0 / 0 / 0` | `n/a` | `n/a` | `0` | `0.50` (inactive) |
| Partitioning `slevel` (`>0`) | `n/a` | `22` | `4 TP / 33 FP` (bucket `8`) | `acc 98.19%` / `macro F1 0.3829` | `n/a` | `n/a` | `5/5` folds trained |
| Partitioning `unroll` (`>0`) | `n/a` | `21` | `4 TP / 7 FP` (bucket `8`) | `acc 98.95%` / `macro F1 0.4866` | `n/a` | `n/a` | `5/5` folds trained |
| Partitioning `split` (`=1`) | `n/a` | `8` | `0 / 3 / 8` | `acc 99.62%` / `F1 0.0000` | `n/a` | `n/a` | `5/5` folds trained |

Linear baseline OOS 5-fold CV for comparison: `micro_precision = 7.14%`, `micro_recall = 6.45%`, `micro_f1 = 6.78%`, `macro_roc_auc = 0.8676`, `52` total FP (`42` high-cost FP, utility `-929.33` vs GBDT `-60.89`). Inspecting the generated trees in [`../dropin-integration/eva_plugins/verified_heuristics/heuristic_model.ml`](../dropin-integration/eva_plugins/verified_heuristics/heuristic_model.ml) verified `0` disallowed feature splits across all 8 domains (`float_op_count` never appears in `Multidim`, `bitwise_op_count`/`bitwise_density` never appear in `Gauges`).

### 6.2 Phase 2 19-Target Symmetric Strictly Out-of-Sample Evaluation Summary

All 10 configurations ran on `19` targets (`15` completing `full-domains-eva`, `full_domains_total_alarm_reduction = 240`). `coverage_drop_triage` ran symmetrically on every config (`verified-heuristic-no-use-verified-domains` on the same OOS fold for heuristic configs; stock upstream Frama-C `35.0~~dev` for `eva-precision-1..3` and `full-domains-eva*`):

| Config | Split Protocol | Completed | Timeouts | OOMs | Median Wall (all 19, s) | Median Wall (15 full-comp., s) | Total Wall (all 19, s) | Alarm Red. (15 full-comp. raw / capped) | Retention vs Full (raw / capped, %) | Total Alarm Red. (completed) | Cov. Drops (total / unexp.) | Median / Max Heur. Total (ms) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `cvalue` | `baseline_or_tier0` | `19/19` | `0` | `0` | `3.77` | `3.41` | `219.14` | `0 / 0` | `0.00 / 0.00` | `0` | `0 / 0` | `n/a` |
| `eva-precision-1` | `baseline_or_tier0` | `19/19` | `0` | `0` | `6.56` | `6.37` | `327.71` | `513 / 236` | `213.75 / 98.33` | `3571` | `11 / 2` | `n/a` |
| `eva-precision-2` | `baseline_or_tier0` | `18/19` | `1` | `0` | `7.83` | `6.77` | `937.13` | `588 / 240` | `245.00 / 100.00` | `3637` | `11 / 1` | `n/a` |
| `eva-precision-3` | `baseline_or_tier0` | `18/19` | `1` | `0` | `11.30` | `9.55` | `1340.28` | `896 / 240` | `373.33 / 100.00` | `3946` | `11 / 0` | `n/a` |
| `full-domains-eva-no-multidim` | `baseline_or_tier0` | `17/19` | `2` | `0` | `12.84` | `7.33` | `1159.01` | `132 / 132` | `55.00 / 55.00` | `156` | `3 / 1` | `n/a` |
| `full-domains-eva` | `baseline_or_tier0` | `15/19` | `4` | `0` | `19.22` | `17.00` | `2386.76` | `240 / 240` | `100.00 / 100.00` | `240` | `4 / 2` | `n/a` |
| `tier0-apply` | `baseline_or_tier0` | `17/19` | `2` | `0` | `9.87` | `9.77` | `1438.80` | `451 / 196` | `187.92 / 81.67` | `3486` | `8 / 0` | `29.82 / 175.59` |
| `tier1-apply` | **`strictly_out_of_sample`** | **`19/19`** | **`0`** | **`0`** | **`4.07`** | **`2.94`** | **`244.69`** | `190 / 90` | `79.17 / 37.50` | **`2585`** | **`7 / 0`** | **`13.85 / 179.03`** |
| `tier1-combine` | **`strictly_out_of_sample`** | **`19/19`** | **`0`** | **`0`** | **`4.22`** | **`4.05`** | **`304.22`** | `261 / 136` | `108.75 / 56.67` | **`2656`** | **`7 / 0`** | **`12.57 / 200.62`** |
| `tier1-apply-in-sample` | `in_sample_reference_only` | `19/19` | `0` | `0` | `5.55` | `4.73` | `240.38` | `243 / 133` | `101.25 / 55.42` | `2637` | `6 / 0` | `25.04 / 206.10` |

*(Note on `eva-precision-1` `11 / 2` stock triage: `9/11` coverage drops matched stock upstream Frama-C identically; the remaining `2` were minor upstream-vs-fork statement differences on `oscs_qlz` (`116` vs `117` stmts, identical `17` alarms) and `sqlite_core_50k` (`1587` vs `1577` stmts — `frama-c-verified` reached `+10` more statements than stock Frama-C).)*

### 6.3 Phase 2 Targeted Forensics Regression Check (vs. Phase 1 and `-eva-precision 1`)

| Target | Phase 1 `tier1-apply` (in-sample) | Phase 1 `tier1-combine` (in-sample) | Phase 2 `eva-precision-1` | Phase 2 `tier0-apply` | Phase 2 `tier1-apply` (OOS) | Phase 2 `tier1-combine` (OOS) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `oscs_miniz` | `TO 300.02s` | `TO 300.03s` | `1.68s / -2378` | `1.78s / -2378` | **`1.89s / -2378`** | **`1.91s / -2378`** |
| `oscs_chrony` | `253.02s / -40` | `TO 600.02s` | `125.05s / -13` | `TO 600.10s` | **`98.97s / -1`** | **`159.44s / -1`** |
| `oscs_microstrain` | `505.52s / -4` | `227.68s / -649` | `28.71s / -657` | `123.43s / -657` | **`58.93s / -16`** | **`58.43s / -16`** |
| `tweetnacl_crypto` | `3.89s / -54` | `114.89s / -71` | `4.08s / -58` | `4.65s / -34` | **`2.30s / -15`** | **`2.32s / -15`** |
| `oscs_genann` | `5.05s / -18` | `4.97s / -2` | `10.28s / -163` | `9.77s / -156` | **`2.75s / -93`** | **`5.04s / -93`** |
| `musl_string` | `0.75s / -1` | `0.75s / -1` | `0.80s / -33` | `0.63s / -41` | **`0.89s / -10`** | **`0.84s / -10`** |
| `oscs_libspng` | `91.62s / +0` | `22.55s / +0` | `32.61s / -15` | `21.76s / -6` | **`7.78s / +0`** | **`7.18s / +0`** |
| `oscs_jsmn` | `61.38s / -11` | `12.75s / -22` | `13.97s / -22` | `84.88s / -19` | **`24.72s / -1`** | **`23.51s / -11`** |
| `mbedtls_core` | `6.81s / -89` | `4.59s / -123` | `6.37s / -120` | `7.53s / -119` | **`6.06s / -53`** | **`5.38s / -114`** |

### 6.4 Honest Phase 2 Exit Verdict and Recommended Default

- **Gates passed (strictly OOS `tier1-apply`):** `zero_ooms = true`, `zero_timeouts_tier1_apply = true` (`19/19` completed vs `15/19` for `full-domains-eva`), `zero_unexplained_coverage_drop_with_alarm_drop = true` (`0` unexplained across `tier0-apply`, `tier1-apply`, `tier1-combine`, and `tier1-apply-in-sample`), `median_wall_faster_than_full_domains = true` (`3.993x` median speedup, `4.180x` geomean speedup on the 15 `full-domains-eva`-completing targets), total wall time `244.69s` (faster than `-eva-precision 1`'s `327.71s`), and total completed alarm reductions jumped `8.7x` over Phase 1 (`296 -> 2,585` OOS `tier1-apply`, `943 -> 2,656` OOS `tier1-combine`).
- **Gates NOT passed (strictly OOS `tier1-apply`):** `retains_at_least_80pct_alarm_reductions = false` (`37.50%` capped retention on the 15 `full-domains-eva`-completing targets; `56.67%` for OOS `tier1-combine`; `55.42%` even for `tier1-apply-in-sample`). Head-to-head against **`-eva-precision 1`**: OOS `tier1-apply` was faster on `13/19` targets (`244.69s` vs `327.71s` total), but produced more alarms on `17/19` targets (`0` fewer, `2` tied, `17` more; `2,585` vs `3,571` total reductions). `tier0-apply` achieved `81.67%` capped retention and `3,486` total reductions (`2` wins / `4` ties / `11` losses vs `-eva-precision 1`), at the cost of `2` timeouts (`1,438.80s` total).
- **Root cause & decision:** With only `62` positive domain labels across `2,869` functions (`0.2%-0.6%` prevalence per domain), once in-sample evaluation leakage, pooled-CV threshold leakage, and spurious corpus-artifact feature splits are removed, nested-inner-CV thresholds stay conservative (`0.54-0.85`, `2 TP / 10 FP` OOS) so most relational domains stay off on unseen projects while the learned/decoupled partitioning drives the bulk of the `2,585` alarm reductions. **Per Option A discipline, we do NOT weaken exit gates or tune on test targets:**
  1. Keep **`-verified-heuristic-mode off`** as the default in `frama-c-verified`, recommending **`-eva-precision 1`** as the primary practical baseline for users and **`suggest` / `tier0`** for opt-in advisory inspection.
  2. Retain all Phase 2 safety guards, complexity/budget caps, `combine` unroll clamp, allowlist-constrained leak-free trainer, and CFG static extraction fixes (`collect_loop_init_consts`, `count_post_merge_derefs`).
  3. Record **Tier 2 GNN** permanently as **`ARCHIVE_NO_GO`**.
  4. Any future Phase 3 promotion of `tier1-apply` requires expanding cross-project labeled training data by an order of magnitude (hundreds of positive per-function relational domain labels across dozens of independent C projects) rather than model complexity increases.
