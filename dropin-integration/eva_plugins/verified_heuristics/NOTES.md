# CIL-Native Verified Eva Heuristics Plugin

In-process OCaml CIL feature extractor, pure-OCaml Tier 0 / Tier 1 predictor, and Frama-C proxy plugin implementing Components B, C, and D of [`../../../docs/PLAN_CIL_NATIVE_HEURISTICS.md`](../../../docs/PLAN_CIL_NATIVE_HEURISTICS.md).

## Soundness Boundary

All three modules sit strictly outside the verification Trusted Computing Base (TCB):

- [`./cil_features.ml`](./cil_features.ml): read-only pass over `Cil_types.file`, `Globals.Functions`, `Kernel_function`, `Loop`, and `Wto_statement` (Bourdoncle WTO), plus Tarjan SCC recursion analysis over the static callgraph.
- [`./heuristic_model.ml`](./heuristic_model.ml): pure-OCaml Tier 0 static CIL predicate rules and Tier 1 compiled GBDT ensemble evaluator with fail-closed safety caps (maximum domains per function, loop unroll bound, split count, slevel cap, and recursion gate blocking `verified-multidim` on recursive functions).
- [`./verified_heuristics.ml`](./verified_heuristics.ml): Frama-C plugin registering `-verified-heuristic-*` CLI flags, configuring `Eva.Parameters.DomainsFunction` / `SlevelFunction` / `AutoLoopUnroll` prior to `Eva.Analysis.compute ()`, and injecting bounded `Eva.Eva_annotations` directives via `Visitor.frama_c_inplace`.

Any misprediction can affect only precision or convergence time; soundness remains guaranteed by the Rocq-proved Eva value stack, built-in verified domains, and partitioning core.

## CLI Options

| Flag | Values / Default | Behavior |
| :--- | :--- | :--- |
| `-verified-heuristic-mode` | `off` (default), `suggest`, `combine`, `apply` | `off` is a complete no-op (zero AST work or parameter writes); `suggest` logs recommended flags; `combine` enables per-function domains and gates `-eva-auto-loop-unroll` / `UnrollAuto`; `apply` activates per-function domains, bounded per-function slevel, and in-memory loop-unroll / conditional-split AST directives. |
| `-verified-heuristic-tier` | `tier0` (default), `tier1` | Selects deterministic CIL rules (`tier0`) or the compiled pure-OCaml GBDT ensemble (`tier1`). |
| `-verified-heuristic-dump-features` | `<path>` (default `""`) | Writes deterministic JSON containing the exact 24-element function feature vectors, callgraph edges, loop features, and branch features consumed by [`../../../realworld-benchmark/domain_heuristics.py`](../../../realworld-benchmark/domain_heuristics.py) and [`../../../realworld-benchmark/train_heuristics.py`](../../../realworld-benchmark/train_heuristics.py). |
| `-verified-heuristic-max-unroll` | `0..256` (default `64`) | Fail-closed upper bound on injected loop unroll factors. |
| `-verified-heuristic-max-slevel` | `0..256` (default `64`) | Fail-closed upper bound on per-function slevel overrides. |
| `-verified-heuristic-max-domains` | `0..8` (default `4`) | Fail-closed cap on extra domains enabled per function. |
| `-verified-heuristic-use-verified-domains` | boolean (default `true`) | Targets `verified-*` domains when true, or vanilla Eva domain names when false (`-verified-heuristic-no-use-verified-domains`). |

## Fork `dune` & Sync Integration (`plugins/verified_eva_domains/`)

The three `.ml` files drop directly into `plugins/verified_eva_domains/src/` in `../frama-c-verified` with no new opam or external library dependencies (only `unix` in `libraries` if not already linked transitively via `frama-c.kernel`):

1. **Copy sources in `verified/scripts/sync_from_verification.py`**:
   Copy `cil_features.ml`, `heuristic_model.ml`, and `verified_heuristics.ml` from `dropin-integration/eva_plugins/verified_heuristics/` into `plugins/verified_eva_domains/src/` and record them in `VERIFIED_MANIFEST.json` with `"kind": "adapter"`, `"layer": "eva_domains"`.
2. **Dune stanza (`plugins/verified_eva_domains/src/dune`)**:
   Ensure `unix` is listed in `(libraries ...)` alongside `frama-c.kernel`, `frama-c-eva.core`, `frama-c-verified-eva.cores`, `frama-c.verified_engine_cores`, and `zarith` (since `verified_heuristics.ml` uses `Unix.gettimeofday` for end-to-end timing instrumentation). No other dune changes are needed because Dune compiles all `.ml` modules in `src/` into `verified_eva_domains`.
3. **Force linking in `plugins/verified_eva_domains/src/verified_eva_domains_init.ml`**:
   Append `ignore Verified_heuristics.registered` to the top-level `let () = ...` block in `VERIFIED_EVA_INIT_ML` so Frama-C links and registers the `-verified-heuristic-*` CLI options whenever `verified_eva_domains` loads.
4. **Tier 1 GBDT updates**:
   Regenerating the compiled Tier 1 trees updates only the delimited `(* BEGIN GENERATED TIER1 GBDT MODEL *)` ... `(* END GENERATED TIER1 GBDT MODEL *)` block inside [`./heuristic_model.ml`](./heuristic_model.ml).
