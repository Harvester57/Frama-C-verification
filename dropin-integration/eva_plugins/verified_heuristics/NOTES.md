# CIL-Native Verified Eva Heuristics Plugin

In-process OCaml CIL feature extractor, pure-OCaml Tier 0 / Tier 1 joint domain-and-partitioning predictor, and Frama-C proxy plugin implementing Components B, C, and D of [`../../../docs/PLAN_CIL_NATIVE_HEURISTICS.md`](../../../docs/PLAN_CIL_NATIVE_HEURISTICS.md).

## Soundness Boundary

All three modules sit strictly outside the verification Trusted Computing Base (TCB):

- [`./cil_features.ml`](./cil_features.ml): read-only pass over `Cil_types.file`, `Globals.Functions`, `Kernel_function`, `Loop`, and `Wto_statement` (Bourdoncle WTO), plus Tarjan SCC recursion analysis, entry-point callgraph reachability BFS (with address-taken callback awareness and safe depth-0 fallback when no defined entry point exists), transitive callee counts, forward must-constant propagation for CFG-dominating loop initializers (`compute_reaching_const_outs` / `collect_loop_init_consts`), and Cooper-Harvey-Kennedy immediate post-dominator merge detection for strictly post-merge dereference counting (`compute_ipdom` / `count_post_merge_derefs`).
- [`./heuristic_model.ml`](./heuristic_model.ml): pure-OCaml Tier 0 static CIL predicate rules and Tier 1 compiled GBDT ensemble evaluator (`tier1_gbdt_heads`, `tier1_slevel_head`, `tier1_unroll_head`, `tier1_split_head`) with fail-closed complexity gates, unreachable-function gating, program-wide domain budget ranking, and decoupled joint partitioning over the 40-element vector `[32 CIL features; 8 domain bits]`.
- [`./verified_heuristics.ml`](./verified_heuristics.ml): Frama-C plugin registering `-verified-heuristic-*` CLI flags, configuring `Eva.Parameters.DomainsFunction` / `SlevelFunction` / `AutoLoopUnroll` prior to `Eva.Analysis.compute ()`, and injecting bounded `Eva.Eva_annotations` (`UnrollAuto`, `UnrollAmount`, `FlowSplit`) directives via `Visitor.frama_c_inplace`.

Any misprediction can affect only precision or convergence time; soundness remains guaranteed by the Rocq-proved Eva value stack, built-in verified domains, and partitioning core.

## Feature Schema v2.0 (32 Function Features)

[`./cil_features.ml`](./cil_features.ml) emits `"schema_version": "2.0"` JSON preserving indices `0..23` verbatim from v1.0 and appending indices `24..31` in canonical order:

| Index | Feature Name | Meaning |
| :--- | :--- | :--- |
| `0..23` | `stmt_count` .. `const_bounded_loops` | Preserved verbatim from v1.0. |
| `24` | `max_loop_stmt_count` | Largest WTO loop body statement count in the function. |
| `25` | `max_loop_inner_branches` | Maximum inner branch count across WTO loops in the function. |
| `26` | `unbounded_loop_count` | Count of natural loops with `not lp_static_bound_detectable`. |
| `27` | `branch_count` | Total `If` and `Switch` statements in the function. |
| `28` | `post_merge_deref_branches` | Count of branches with `br_post_merge_derefs >= 2`. |
| `29` | `callgraph_depth_from_entry` | BFS hops from `Kernel.MainFunction` entry point (`-1` if unreachable; `0` if entry point is undefined so library/single-function runs are not gated out). |
| `30` | `callgraph_transitive_callees` | Distinct transitively reachable defined callees in the file. |
| `31` | `estimated_cost_score` | `stmt_count * (1.0 + 0.5 * max_loop_nesting_depth) + 10.0 * loop_count + 2.0 * cyclomatic_complexity`. |

Per-loop JSON additionally records `is_in_switch` and `has_bitop`; per-branch JSON additionally records `cond_has_bitwise` and `cond_has_signed`. Loop static-bound estimation requires a CFG-verified constant initializer reaching every non-loop entry predecessor of the loop head (never defaulting missing initializers to `0`, and excluding address-taken/global/reassigned variables). Branch `post_merge_derefs` counts dereferences strictly in the immediate post-dominator merge region outside the `then`/`else` (or `switch`) arms, requiring at least two distinct outgoing CFG successors to reach the merge point.

> **Tier 2 GNN status (`ARCHIVE_NO_GO` upfront):** Optional CFG+WTO graph export (`-verified-heuristic-dump-graph`) and the Tier 2 GNN ablation were formally cancelled before Wave 2 execution due to information-starved undirected CFG nodes, 128-node truncation on large C functions, extreme label scarcity (~6-30 positives per domain), and non-representative static latency proxies. See [`../../../docs/PLAN_CIL_NATIVE_HEURISTICS.md`](../../../docs/PLAN_CIL_NATIVE_HEURISTICS.md).

## CLI Options

| Flag | Values / Default | Behavior |
| :--- | :--- | :--- |
| `-verified-heuristic-mode` | `off` (default), `suggest`, `combine`, `apply` | `off` is a complete no-op (zero AST work or parameter writes); `suggest` logs recommended flags; `combine` enables budgeted per-function domains, bounded per-function slevel, per-loop `UnrollAuto`, and clamped global `-eva-auto-loop-unroll`; `apply` activates budgeted per-function domains, bounded per-function slevel, and in-memory `UnrollAuto` / `UnrollAmount` / `FlowSplit` AST directives. |
| `-verified-heuristic-tier` | `tier0` (default), `tier1` | Selects deterministic CIL rules (`tier0`) or the compiled pure-OCaml GBDT ensemble (`tier1`). |
| `-verified-heuristic-dump-features` | `<path>` (default `""`) | Writes deterministic schema v2.0 JSON containing the 32-element function feature vectors, callgraph edges, loop features, and branch features consumed by [`../../../realworld-benchmark/domain_heuristics.py`](../../../realworld-benchmark/domain_heuristics.py) and [`../../../realworld-benchmark/train_heuristics.py`](../../../realworld-benchmark/train_heuristics.py). |
| `-verified-heuristic-max-unroll` | `0..256` (default `64`) | Fail-closed upper bound on injected loop unroll factors. |
| `-verified-heuristic-max-slevel` | `0..256` (default `64`) | Fail-closed upper bound on per-function slevel overrides. |
| `-verified-heuristic-max-domains` | `0..8` (default `4`) | Fail-closed cap on extra domains enabled per function. |
| `-verified-heuristic-max-total-domains` | `0..256` (default `24`) | Fail-closed program-wide budget on total `(function, domain)` assignments, ranked by `confidence / (1.0 + log1p(max(0, estimated_cost_score)))`. |
| `-verified-heuristic-max-combine-unroll` | `0..64` (default `16`) | Fail-closed upper bound on global `-eva-auto-loop-unroll` set in `combine` mode (clamped to `<= min(max_combine_unroll, 16)`, and further to `<= 8` whenever any function activates `Multidim`). |
| `-verified-heuristic-use-verified-domains` | boolean (default `true`) | Targets `verified-*` domains when true, or vanilla Eva domain names when false (`-verified-heuristic-no-use-verified-domains`). |

## Safety Gates, Budget Guards & Joint Partitioning Contract

- **Unreachable-function gating**: functions with `fn_callgraph_depth_from_entry < 0` receive zero domains and zero partitioning directives.
- **Tightened per-domain complexity gates (`domain_is_safe_for_func`)**:
  - `Multidim`: `not is_recursive && not has_indirect_call && stmt_count <= 400 && cyclomatic <= 50 && loop_count <= 20 && max_loop_nesting_depth <= 4 && callgraph_fan_out <= 30`.
  - `Gauges`: `not is_recursive && stmt_count <= 500 && cyclomatic <= 60 && loop_count <= 25 && max_loop_nesting_depth <= 4 && callgraph_fan_out <= 40`.
  - `Octagon`: `stmt_count <= 400 && cyclomatic <= 50 && loop_count <= 15`.
  - `Equality | Symbolic_locs`: `stmt_count <= 600 && cyclomatic <= 80 && loop_count <= 25`.
  - `Bitwise | Sign | Taint`: `stmt_count <= 1200`.
- **Program-wide domain budget (`predict_file`)**: all surviving `(fn, domain)` candidates across the file are ranked by `confidence / (1.0 + log1p(max(0.0, estimated_cost_score)))` and capped at `max_total_domains`. Joint partitioning decisions are computed afterwards conditioned on each function's final budgeted domain set.
- **Joint domain-conditioned partitioning (decoupled from `selected_domains <> []`)**:
  - Evaluates the 40-element vector `[32 CIL features; 8 domain bits in all_domains order: Sign; Equality; Symbolic_locs; Taint; Octagon; Gauges; Bitwise; Multidim]` on `tier1_slevel_head`, `tier1_unroll_head`, and `tier1_split_head` when `tier = Tier1` and trained; falls back cleanly to improved Tier 0 rules when `pb_heads` / `bh_trees` are empty.
  - Bounded natural loops without calls or enclosing switches receive `UnrollAmount` (when statically bounded) or `UnrollAuto` (`ld_auto = true`, conservatively capped at `<= 16`, or `<= 8` on nested/relational loops) even when `selected_domains = []`.
  - `apply_per_function_slevel` never downgrades a function below an explicit global `-eva-slevel`.

## Fork `dune` & Sync Integration (`plugins/verified_eva_domains/`)

The three `.ml` files drop directly into `plugins/verified_eva_domains/src/` in `../frama-c-verified` with no new opam or external library dependencies (only `unix` in `libraries` if not already linked transitively via `frama-c.kernel`):

1. **Copy sources in `verified/scripts/sync_from_verification.py`**:
   Copy `cil_features.ml`, `heuristic_model.ml`, and `verified_heuristics.ml` from `dropin-integration/eva_plugins/verified_heuristics/` into `plugins/verified_eva_domains/src/` and record them in `VERIFIED_MANIFEST.json` with `"kind": "adapter"`, `"layer": "eva_domains"`.
2. **Dune stanza (`plugins/verified_eva_domains/src/dune`)**:
   Ensure `unix` is listed in `(libraries ...)` alongside `frama-c.kernel`, `frama-c-eva.core`, `frama-c-verified-eva.cores`, `frama-c.verified_engine_cores`, and `zarith` (since `verified_heuristics.ml` uses `Unix.gettimeofday` for end-to-end timing instrumentation). No other dune changes are needed because Dune compiles all `.ml` modules in `src/` into `verified_eva_domains`.
3. **Force linking in `plugins/verified_eva_domains/src/verified_eva_domains_init.ml`**:
   Append `ignore Verified_heuristics.registered` to the top-level `let () = ...` block in `VERIFIED_EVA_INIT_ML` so Frama-C links and registers the `-verified-heuristic-*` CLI options whenever `verified_eva_domains` loads.
4. **Tier 1 GBDT updates**:
   Regenerating the compiled Tier 1 trees updates only the delimited `(* BEGIN GENERATED TIER1 GBDT MODEL *)` ... `(* END GENERATED TIER1 GBDT MODEL *)` block inside [`./heuristic_model.ml`](./heuristic_model.ml), which defines `tier1_model_version`, `tier1_gbdt_heads`, `tier1_slevel_head`, `tier1_unroll_head`, and `tier1_split_head`.
