# Verified Termination Plugin (`verified_termination` / `GaugesTerm_core`)

This directory contains the Frama-C 35.0~~dev drop-in plugin [`./verified_termination.ml`](./verified_termination.ml) that wires Eva's `verified-gauges` domain ([`../verified_gauges/verified_gauges.ml`](../verified_gauges/verified_gauges.ml)) directly to all 14 extracted Rocq-verified operations of `GaugesTerm_core` ([`../../../gauges-term-verified/rocq/extracted/gauges_term_core_rocq.mli`](../../../gauges-term-verified/rocq/extracted/gauges_term_core_rocq.mli)).

## CLI Options

- `-eva-verified-termination` (boolean, default `false`): Enables the Rocq-verified termination pass over `verified-gauges` counter states, Bourdoncle weak topological orderings (WTO), and the reachable callgraph. When disabled, the Eva abstractions hook is a zero-cost identity.
- `-eva-verified-termination-out <path>` (string, default `""`): Writes a structured JSON report containing callgraph acyclicity, per-loop verdicts, certified bounds, emitted variant expressions, per-function verdicts, and nested-loop worst-case step budgets (`Prod (M_i + 1)`).
- `-eva-termination-emit-variants` (boolean, default `false`): Synthesizes ACSL `loop variant` annotations from `api_term_emit_loop_variant` (`VE_SubBoundCounter (m, l)`) and attaches them to C `Loop` statements via `Annotations.add_code_annot` immediately upon Eva completion, so downstream `-wp` consumes and verifies them in the same invocation.

## Offline Build & Usage

Build both `vg_bundle.cmxs` and `verified_termination.cmxs` offline inside `framac-dropin-src:local` or `framac-realworld-corpus:local` using [`./build_verified_termination.sh`](./build_verified_termination.sh):

```bash
bash dropin-integration/eva_plugins/verified_termination/build_verified_termination.sh <repo_root> <out_dir>
```

Run termination analysis with Eva + `verified-gauges`:

```bash
frama-c \
  -load-module <out_dir>/vg_bundle.cmxs,<out_dir>/verified_termination.cmxs \
  -eva -eva-domains cvalue,verified-gauges \
  -eva-verified-termination \
  -eva-verified-termination-out report.json \
  input.c
```

Run end-to-end Eva + automatic ACSL `loop variant` emission + WP verification (example on [`./wp_variant_smoke.c`](./wp_variant_smoke.c)):

```bash
frama-c \
  -load-module <out_dir>/vg_bundle.cmxs,<out_dir>/verified_termination.cmxs \
  -eva -eva-domains verified-gauges \
  -eva-verified-termination \
  -eva-termination-emit-variants \
  -wp -wp-rte -wp-prover alt-ergo \
  -wp-fct sum_up_to_10,sum_countdown_10,nested_grid \
  dropin-integration/eva_plugins/verified_termination/wp_variant_smoke.c
```

## Live `GaugesTerm_core` Operations (14 / 14)

Every exported `api_term_*` entry point in [`../../../gauges-term-verified/rocq/extracted/gauges_term_core_rocq.mli`](../../../gauges-term-verified/rocq/extracted/gauges_term_core_rocq.mli) is invoked on live program data with its return value propagated in [`./verified_termination.ml`](./verified_termination.ml):

| # | `GaugesTerm_core` Operation | Role in [`./verified_termination.ml`](./verified_termination.ml) |
| :--- | :--- | :--- |
| 1 | `api_term_wto_heads` | Extracts all WTO component head SIDs from each analyzed function's converted `Eva__Eva_automata` WTO partition. |
| 2 | `api_term_wto_is_well_formed` | Checks WTO partition well-formedness (`NoDup` SIDs/heads); fails closed to `UR_UnreducedGuard` if malformed. |
| 3 | `api_term_cg_is_acyclic` | Certifies whole-program reachable callgraph acyclicity. |
| 4 | `api_term_cg_recursive_nodes` | Computes all functions in or reaching a callgraph cycle via leaf peeling. |
| 5 | `api_term_extract_iter_bound` | Extracts verified non-negative upper bounds from converted `iter_info` at back-edges and assignment reductions. |
| 6 | `api_term_extract_loop_bound` | Extracts verified loop upper bounds from converted `gstate_ext` at `incr_loop_counter`. |
| 7 | `api_term_merge_bound` | Soundly merges observed bounds across multiple back-edge / callstack observations. |
| 8 | `api_term_classify_loop` | Classifies each reachable WTO loop enforcing recursion/partial, `Nonterm`-first, and overflow-taint guards. |
| 9 | `api_term_join_verdict` | Joins verdicts across multiple observations and summarizes per-function loop verdicts. |
| 10 | `api_term_verdict_is_terminates` | Tests whether loop and function verdicts are `TV_Terminates`. |
| 11 | `api_term_verdict_bound` | Reads certified finite bounds `M` from `TV_Terminates M` verdicts. |
| 12 | `api_term_eval_function` | Computes bottom-up per-function termination verdicts from loop verdicts and callee verdicts. |
| 13 | `api_term_emit_loop_variant` | Produces `VE_SubBoundCounter (m, l)` for every terminating loop, logged in JSON and lowered to ACSL `loop variant` when `-eva-termination-emit-variants` is set. |
| 14 | `api_term_wto_max_steps` | Computes the mixed-radix nested-loop step budget `Prod (M_i + 1)` for every terminating function. |

## Validation Summary

Full machine-readable results are recorded in [`./plugin_validation_report.json`](./plugin_validation_report.json) (all runs executed offline with `--network=none` + `docker cp` on Frama-C `35.0~~dev (Bromine)`):

1. **Build hygiene:** `vg_bundle.cmxs` and `verified_termination.cmxs` compile cleanly with `0` warnings under `-w +a-4-9-40-41-42-44-45-70 -warn-error +a-4-9-40-41-42-44-45-70`, `0` unsafe casts, and `0` unreachable-branch aborts.
2. **Test 1 — WP `loop variant` integration (`framac-dropin-src:local`, [`./wp_variant_smoke.c`](./wp_variant_smoke.c)):** `4/4` loops and `4/4` functions certified `Terminates`, `4/4` ACSL `loop variant` annotations auto-emitted (`11 - i`, `i - (-1)`, `4 - i`, `5 - j`), and **`32 / 32` WP goals proved** (`-wp -wp-rte -wp-prover alt-ergo`, `0` timeouts, `0` failures).
3. **Test 2 — 30 adversarial non-terminating controls (`framac-dropin-src:local`):** **`0 / 30` false `Terminates`**, `0` errors (`22` `NonTerminating`, `6` `Unknown_recursive` with `callgraph_acyclic=false`, `2` `Unknown_unreduced_guard`).
4. **Test 3 — 19-target real-world S1 benchmark (`framac-realworld-corpus:local`, [`../../../realworld-benchmark/corpus_manifest.json`](../../../realworld-benchmark/corpus_manifest.json)):**
   - **`19 / 19` targets OK** (`0` errors, `0` timeouts)
   - **`358 / 775` (`46.19%`)** reachable WTO loops proved `Terminates` (`1387 / 1644` reachable functions certified `Terminates`)
   - **Median wall-time overhead: `1.0067x`** (mean `0.9989x`, min `0.8474x`, max `1.0381x`) vs. baseline `verified-gauges`.

See [`./NOTES.md`](./NOTES.md) for the TCB boundary table and implementation audit notes.
