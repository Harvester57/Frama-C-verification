# Plugin Audit Notes: `verified_termination` (`GaugesTerm_core`)

This file audits the thin OCaml Frama-C plugin [`./verified_termination.ml`](./verified_termination.ml) connecting Eva + `verified-gauges` ([`../verified_gauges/verified_gauges.ml`](../verified_gauges/verified_gauges.ml)) to the Rocq-verified core [`../../../gauges-term-verified/rocq/extracted/gauges_term_core_rocq.ml`](../../../gauges-term-verified/rocq/extracted/gauges_term_core_rocq.ml) (see [`../../../gauges-term-verified/rocq/TermApi.v`](../../../gauges-term-verified/rocq/TermApi.v) and [`../../../gauges-term-verified/rocq/TermWTO.v`](../../../gauges-term-verified/rocq/TermWTO.v)).

## (a) Boundary Table (Verified Core vs. Plugin Glue)

| Responsibility | Computed by | Notes |
| :--- | :--- | :--- |
| WTO head enumeration and partition well-formedness (`NoDup` SIDs/heads) | `GaugesTerm_core` (`api_term_wto_heads`, `api_term_wto_is_well_formed`, `TermTypes.v`, `TermWTO.v`) | Automaton non-head vertices map to negative unique IDs (`-1 - vertex_key`), disjoint from positive `stmt.sid` heads; malformed WTOs fail closed to `UR_UnreducedGuard` |
| Callgraph acyclicity and recursive/reaching-cycle node discovery | `GaugesTerm_core` (`api_term_cg_is_acyclic`, `api_term_cg_recursive_nodes`, `TermTypes.v`) | Operates over the reachable callgraph (`Callgraph.Cg` + direct/Eva-resolved `EA.Call` edges); `Analyzed Partial`, `NoResults`, and unresolved indirect calls are propagated backward into `is_rec_or_partial` |
| Loop counter upper-bound extraction and multi-observation bound merging | `GaugesTerm_core` (`api_term_extract_iter_bound`, `api_term_extract_loop_bound`, `api_term_merge_bound`, `TermTypes.v`) | Converts `Gauges_core_rocq.gstate_ext` / `iter_info` via structural projection over `Gauges_core_rocq.api_state_loops` with zero unsafe casts; `api_term_extract_iter_bound` also tracks assignment-driven counter reductions |
| Sound loop classification (`Nonterm`-first, recursion/partial, overflow-taint guards) and verdict join | `GaugesTerm_core` (`api_term_classify_loop`, `api_term_join_verdict`, `api_term_verdict_is_terminates`, `api_term_verdict_bound`, `TermTypes.v`) | Enforces recursion/partial check -> unreachable-exit `TV_NonTerm` check -> overflow-taint rejection -> certified non-negative bound `TV_Terminates m` |
| Bottom-up interprocedural function termination verdict and mixed-radix step budget | `GaugesTerm_core` (`api_term_eval_function`, `api_term_wto_max_steps`, `TermWTO.v`) | Combines per-loop and callee verdicts over the acyclic callgraph and computes `Prod (M_i + 1)` in arbitrary-precision `Z.t` |
| Verified loop variant witness emission (`VE_SubBoundCounter (m, l)`) | `GaugesTerm_core` (`api_term_emit_loop_variant`, `TermWTO.v`) | Always recorded in JSON (`variant_expr`); lowered to a C-level ACSL `AVariant` term on `Cil_types.Loop` statements when `-eva-termination-emit-variants` is set |
| Eva observer hook, WTO outgoing-edge reachability query, guard-scoped overflow-alarm check, ACSL `AVariant` lowering, logging, and JSON serialization | Plugin (`./verified_termination.ml`) | Zero-cost identity hook when `-eva-verified-termination` is off; executes on `Eva.Analysis.Computed` so downstream `-wp` consumes emitted `AVariant` annotations immediately; does not invoke `Loop_analysis` |

## (b) Soundness Invariants Maintained in the Adapter

1. **Nonterm-first ordering:** Reachability of all outgoing edges leaving each WTO component is checked via `Eva.Results.is_reachable` / `Eva.Results.before` / `Eva.Results.at_end_of` and passed as `all_exits_unreachable` to `api_term_classify_loop` before any finite `gb_hi` is accepted.
2. **Recursion, partial analysis, and indirect calls:** Direct self-calls, mutual recursion cycles, unresolved indirect calls (`Eva.Results.callee = []`), and `Eva.Analysis.Analyzed (Partial | NoResults)` are detected via `api_term_cg_recursive_nodes` plus backward propagation and force `is_rec_or_partial = true`.
3. **Guard-scoped overflow-taint rejection:** Unproved `Alarms.Overflow` alarms inside a WTO component taint the candidate bound `m` if (a) an assignment statement with an unproved overflow alarm reduced `gb_hi` from `None` to `Some am` with `m >= am`, or (b) an unproved overflow alarm on a guard edge, guard-variable write, or pure guard-variable expression cannot be verified safe over `lambda in [0 .. m + 1]` using the loop's observed affine relations (including enclosing outer-loop shifts). Unrelated body accumulators are not spuriously tainted.
4. **WP-compatible ACSL `loop variant` lowering:** When `-eva-termination-emit-variants` is set, `attach_acsl_loop_variant` selects an outer-loop-independent integral induction variable appearing in the loop's exit guards (falling back to `0` when `m = 0`), offsets by `m + 1` so the variant remains non-negative at the loop-head exit test, skips statements that already carry an `AVariant`, and attaches the annotation only on `Cil_types.Loop` statements.

## (c) Build & Linking Hygiene

- [`./build_verified_termination.sh`](./build_verified_termination.sh) verifies byte-equality between [`../../../gauges-term-verified/rocq/zarith_shim.ml`](../../../gauges-term-verified/rocq/zarith_shim.ml) and [`../../../gauges-verified/rocq/zarith_shim.ml`](../../../gauges-verified/rocq/zarith_shim.ml), links `Zarith_shim` once inside `vg_bundle.cmxs`, and links `Gauges_term_core_rocq` + `Verified_termination` into `verified_termination.cmxs` to avoid duplicate module loading under `Dynlink`.
- [`./verified_termination.ml`](./verified_termination.ml) compiles with `-w +a-4-9-40-41-42-44-45-70 -warn-error +a-4-9-40-41-42-44-45-70` (zero warnings), zero `Obj.magic`, and zero `assert false`.

## (d) Validation Artifacts

All offline validation metrics (WP smoke test `32/32` goals proved, `0/30` false `Terminates` on adversarial non-terminating controls, and `19/19` real-world S1 targets proving `358/775` WTO loops at `1.0067x` median overhead) are archived in [`./plugin_validation_report.json`](./plugin_validation_report.json).
