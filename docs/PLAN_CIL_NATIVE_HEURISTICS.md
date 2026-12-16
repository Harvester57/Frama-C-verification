# Post-Freeze Blueprint: CIL-Native Per-Function Verified-Domain and Partitioning Heuristics

> **Status: Post-freeze design blueprint only.** Deferred under the Alignment Freeze recorded in [`../AGENTS.md`](../AGENTS.md) Section 7 and [`./ALIGNMENT_PLAN.md`](./ALIGNMENT_PLAN.md). No new verified stage, bridge, or fork drop-in layer is created under this document until the Alignment Freeze is lifted and Phase 4 S1/S2 gates are met.

## 1. Motivation and Design Lesson from Heurix (SAS 2026)

Our critical assessment of **Heurix** (Mattar et al., SAS 2026) highlighted a strong architectural match with `Frama-C-Verification` alongside four engineering flaws we must not copy:

1. **Untrusted heuristics + formally verified domains:** In abstract interpretation, domain selection and trace-partitioning choices affect precision and termination, never soundness, provided the underlying domains and partitioning engine are formally proved sound. Because our extracted Eva domains carry a measurable overhead when all eight are activated globally (see [`../realworld-benchmark/README.md`](../realworld-benchmark/README.md)), selective activation is even more valuable on `frama-c-verified` than on stock Frama-C.
2. **Avoid Joern (`98s`/program) and heuristic C parsing:** Frama-C already parses preprocessed C99 into an exact typed `Cil_types.file` with CFG, Bourdoncle weak topological ordering (WTO), and optional PDG. Re-parsing C with Joern adds heavy multi-runtime fragility and wall-clock latency that dwarfs analysis time on small-to-medium codebases.
3. **Avoid cost-blind and unsoundness-blind labeling:** Raw alarm minimization without a wall-time cost term or coverage-drop guard rewards slow configurations and can reward soundness bugs that suppress alarms via silent path cuts (such as `#198` in [`../eva-glue-verified/README.md`](../eva-glue-verified/README.md)).
4. **Avoid coarse whole-program binary domain selection:** Global activation of `verified-multidim` or `verified-equality` causes blowups on large multi-module targets (`oscs_chrony`, `oscs_microstrain`, `oscs_x509_parser`). Frama-C/Eva supports per-function domain activation (`-eva-domains-function` / `Domain_mode`), which should be the primary control lever.

## 2. Soundness-by-Construction Boundary (Zero TCB Expansion)

```mermaid
flowchart LR
    C["Preprocessed C99<br/>(CIL AST + CFG + WTO)"] --> FE["In-Process OCaml<br/>CIL Feature Extractor<br/>(milliseconds)"]
    FE --> Pred["Untrusted Heuristic Model<br/>(pure OCaml inference:<br/>rules / GBDT / linear)"]
    Pred -->|"per-function Domain_mode<br/>+ CIL AST partitioning directives"| Eva["frama-c-verified Eva Engine"]
    subgraph TCB_Verified["Rocq 9.2 Verified Cores (S1 + S2 + Partitioning)"]
        V1["Eva Value Stack<br/>(Ival, Fval, Offsetmap,<br/>Cvalue, Model, Hptmap)"]
        V2["Built-In Verified Domains<br/>(sign, equality, taint,<br/>symbolic-locs, octagon,<br/>gauges, bitwise, multidim)"]
        V3["Partitioning_core<br/>(unroll, split, merge, WTO<br/>proved vs CompCert 3.18)"]
    end
    Eva --- TCB_Verified
```

- **Trusted Computing Base (TCB) property:** The feature extractor and predictor sit strictly outside the soundness TCB. Any bad prediction can only produce extra false alarms or slower convergence; it cannot induce an unsound `Valid` verdict when all active domains and partitioning directives execute through Rocq-proved cores ([`../partitioning-verified/README.md`](../partitioning-verified/README.md), [`../domain-product-verified/README.md`](../domain-product-verified/README.md), and the Phase 4 S1/S2 shortlist in [`./ALIGNMENT_PLAN.md`](./ALIGNMENT_PLAN.md)).
- **Fail-closed safety cap:** Every predicted per-statement unroll factor or slevel budget is clamped by deterministic upper bounds and falls back to `cvalue` when per-function domain budgets are exceeded.

## 3. Architecture of the Four Post-Freeze Components

### 3.1 Component A: Offline Cost-Aware & Coverage-Safe Labeler
- Builds directly on [`../realworld-benchmark/domain_heuristics.py`](../realworld-benchmark/domain_heuristics.py) (`cost_aware_decremental_search`, `cost_aware_incremental_search`, `minimize_failure_subset`, `compute_pareto_frontier`).
- Runs strictly offline (`--network=none`) against `frama-c-verified` (never unpatched domains known to suppress alarms unsoundly).
- **Per-function labeling granularity:** Extends `domain_heuristics.py` from whole-program `-eva-domains` subsets to per-function `-eva-domains-function <fn>:<domain>` passes, prioritizing functions that actually emit baseline `cvalue` alarms or feed alarmed callers via the callgraph.
- **Labeling objective:** Accepts a domain or partitioning activation only when:
  - `exit_code == 0` within a hard per-target wall budget `max_wall_s`,
  - `alarms_total + cost_weight * wall_s` improves (or $\Delta\alpha / \max(\Delta t, 0.01) \ge \tau$), and
  - `is_coverage_drop_with_alarm_drop` is false (or verified as genuine dead-path pruning via `check_c99_concrete_oracle` under GCC ASan+UBSan).

### 3.2 Component B: In-Process OCaml CIL Feature Extractor
Implemented as a small read-only OCaml module inside `plugins/verified_eva_domains/` (in `../frama-c-verified`) using Frama-C's native AST APIs (`Globals.Functions`, `Cil_types`, `Kernel_function`, `Loop`, and Bourdoncle WTO):

| Level | Target Entity | Native CIL Features (Deterministic, No External Parser) |
| :--- | :--- | :--- |
| **Function-level** | `Kernel_function.t` | Statement count, cyclomatic complexity, max loop nesting depth, array subscript count (1D vs multi-D), struct/union copy count, pointer arithmetic & deref density, affine induction-variable candidates, bitwise operator density, float op count, global variable read/write count, callgraph fan-in/fan-out and recursion/SCC membership (gating `multidim` off recursive functions, as observed on OSCS `gnugo` and `stmr`), baseline `cvalue` alarm categories |
| **Loop-level** | WTO loop head `stmt` | Nesting depth, static constant bound detectability (from `LoopUnroll` criteria), inner branch count, array/pointer writes inside loop body, loop-carried dependency count, integer wraparound risk flags |
| **Branch-level** | `If` / `Switch` `stmt` | Condition expression shape (equality vs range vs pointer null check), post-merge pointer/array dereferences, distance to nearest enclosing loop head |

Expected extraction overhead: milliseconds per translation unit (avoiding Joern's external JVM/CPG pipeline and C-macro line-mapping drift).

### 3.3 Component C: Pure-OCaml Lightweight Predictor (Zero Python Runtime at Inference)
To keep `frama-c-verified` self-contained, deterministic, and deployable in air-gapped containers:
- **Offline training (Python, host/container dev only):** Trains and compares three model families with strict cross-project splits (never mixing files from the same C project across train and test):
  1. **Tier 0 (Deterministic baseline):** Hand-tuned static CIL predicate rules (e.g., enable `verified-multidim` on functions with multi-dimensional array indexing + bounded loops; `verified-bitwise` on bitwise-heavy functions; `verified-gauges` on affine loop-counter patterns).
  2. **Tier 1 (Primary candidate):** Compact gradient-boosted decision trees (GBDT) or regularized logistic/linear multi-label classifier over the CIL feature vectors, compiled to pure static OCaml tables/trees (~tens of KB, microsecond inference, zero external shared libraries).
  3. **Tier 2 (Optional ablation):** Small message-passing GNN over the exported CIL CFG+WTO graph, justified only if it beats Tier 1 on **end-to-end wall time including extraction and inference**.
- **Joint decision coupling:** Function-level domain predictions are passed as conditioning features to statement-level partitioning predictions (or trained jointly) so the heuristic does not redundantly unroll loops already solved by `verified-gauges` or `verified-multidim`.

### 3.4 Component D: OCaml Proxy Plugin (Adopted from Heurix Module 4)
- **Domain activation:** Applies predicted per-function domains directly via Frama-C's `Eva.Parameters` / `-eva-domains-function` API before `Analysis.compute ()`.
- **Partitioning directive injection:** Uses a `Cil.frama_c_inplace` visitor to attach loop-unroll and split/merge directives directly to CIL `stmt` AST nodes (adopting Heurix's clean AST-injection mechanism without modifying source files on disk).
- **Hybrid fallback mode:** Exposes `-verified-heuristic-mode {off,suggest,combine,apply}` where `suggest` prints recommended CLI flags for human/CI audit, `combine` gates Frama-C's built-in `-eva-auto-loop-unroll`, and `apply` activates both per-function verified domains and bounded statement directives.

## 4. Mandatory Evaluation and Exit Gates (Post-Freeze)

Before any heuristic plugin can be merged into `frama-c-verified`:

1. **Prerequisites met:** Alignment Freeze lifted; Phase 4 S1 (`Ival_core`, `Fval_core`, `Offsetmap_core`, `Cvalue_core`, `Model_core`, `Hptmap_core`) at Class `A1` and S2 built-in Eva domains at Class `A2`.
2. **End-to-end accounting:** Every reported wall time includes CIL feature extraction + model inference + Eva analysis time (never omitting configuration overhead).
3. **Required baseline comparisons on all 19 targets of [`../realworld-benchmark/corpus_manifest.json`](../realworld-benchmark/corpus_manifest.json) (440 LoC to 52,650 LoC):**
   - `cvalue` baseline,
   - `-eva-precision 1..3`,
   - `full-domains-eva-no-multidim` and `full-domains-eva`,
   - Tier 0 deterministic CIL rules vs Tier 1 pure-OCaml GBDT vs Tier 2 GNN.
4. **Hard soundness & stability gates:**
   - Zero soundness regressions across all 19 targets (zero unexplained `coverage_drop_with_alarm_drop` anomalies),
   - Zero OOMs (`exit 137`) and strictly fewer timeouts than `full-domains-eva`,
   - Median wall-time ratio on `frama-c-verified` with selective verified domains strictly lower than global `full-domains-eva` while preserving at least `80%` of its verified alarm reductions,
   - Zero external runtime dependencies added to `frama-c-verified` Docker images (`--network=none` reproducible).
