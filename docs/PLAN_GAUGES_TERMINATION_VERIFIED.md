# Plan: Rocq-Verified Loop-Counter Termination Analysis (`GaugesTerm_core`) over `Gauges_core`

> **Status: Proposed design and swarm execution plan.** Open under [`../AGENTS.md`](../AGENTS.md) Section 7 (post-alignment). Execution starts with a strict time-boxed **Phase 0 Prototype and Go/No-Go Benchmark** to measure how many real-world and SV-COMP loops gain finite termination proofs beyond Frama-C's existing syntactic loop bounds before committing to a full Rocq stage.

---

## 1. Motivation and Scope Boundary

Frama-C currently has two ends of loop-termination tooling:
- `Nonterm` (modeled in [`../specialized-plugins-verified/rocq/SpNontermMisc.v`](../specialized-plugins-verified/rocq/SpNontermMisc.v)) detects **definite non-termination** (loops whose exit statements are unreachable in Eva), and
- `WP` proves termination only when a human supplies manual `loop variant` annotations.

Eva has **no automatic, sound loop-termination prover**. Yet this repository already ships a verified affine loop-counter domain, [`../gauges-verified/README.md`](../gauges-verified/README.md) (`Gauges_core`, running at `1.013x` standalone wall overhead in [`../realworld-benchmark/README.md`](../realworld-benchmark/README.md)), whose `iter_info` record ([`../gauges-verified/rocq/GaugesTypes.v`](../gauges-verified/rocq/GaugesTypes.v)) tracks per-loop iteration counters $\lambda_h$ and affine variable invariants $v = c + \sum_h a_h \lambda_h$, alongside a verified Bourdoncle weak topological ordering (WTO) model in [`../partitioning-verified/README.md`](../partitioning-verified/README.md).

Mopsa-C (SV-COMP 2026, following Halbwachs 1979 and Goblint 2024) proved `1,010` SV-COMP termination tasks simply by maintaining loop iteration counters (extended to backward `goto`s) and checking whether the forward abstract invariant bounds each counter from above.

### Soundness Principle and C99 Traps to Guard Against

For every WTO component head $h$ (covering structured `for`/`while`/`do` loops and irreducible backward-`goto` cycles uniformly), associate a ghost counter $\lambda_h \in \mathbb{N}$ initialized to $0$ on component entry and incremented by $1$ on each back-edge targeting $h$. If the sound forward fixpoint state at the back-edge of $h$ proves $\lambda_h \le M_h$ for some finite $M_h \in \mathbb{N}$, then no UB-free concrete execution can take $h$'s back-edge more than $M_h$ times. Combined with an acyclic reachable call graph (no direct or mutual recursion), finite bounds on every WTO head imply **definite termination of every UB-free execution**.

Four C99 soundness traps must be handled explicitly (and become negative witnesses in Rocq):

1. **No wrapping C integer counters:** Ghost counters $\lambda_h$ MUST live in unbounded mathematical $\mathbb{Z}$ (Zarith), never modulo $2^{32}$/$2^{64}$, otherwise wraparound creates a spurious finite upper bound. (`Gauges_core` already stores counters over `Z`.)
2. **Exit-guard backward reduction of $\lambda_h$:** Widening drives $\lambda_h$ to $[0, +\infty)$. Proving a finite upper bound requires sound backward reduction of $\lambda_h$ against the loop continuation condition (e.g., `i < n` with $i = i_0 + a \cdot \lambda_h$ and $a > 0$ implies $\lambda_h \le \lfloor (n - 1 - i_0) / a \rfloor$, and symmetrically for countdown loops $a < 0$, `i != n` with congruence step, and pointer offsets `p < end`).
3. **Irreducible CFGs / backward `goto`s:** Tracking only CIL `Loop` AST nodes misses loops formed by `goto` statements. Every WTO component head (any back-edge in Bourdoncle WTO) must carry a counter, or irreducible components must report `Unknown` (fail-closed).
4. **Recursion and nested-loop counter reset:** A function can only be declared `Terminates` if every reachable callee in its call-graph SCC is non-recursive and itself `Terminates`, and nested loop counters reset strictly at inner component entry without corrupting enclosing outer counters.

---

## 2. Phase 0: Time-Boxed Prototype and Go/No-Go Benchmark Gate

**Budget:** 1 swarm session (pure OCaml plugin + Python offline benchmark, zero Rocq proofs, zero edits to `main`, `gauges-verified/`, `ledger/`, or `../frama-c-verified`).
**Worktree:** Dedicated isolated worktree `../Frama-C-Verification-proto-gauges-term` on branch `proto/gauges-term-bench`.
**Execution environment:** Strictly offline (`--network=none` + `docker cp`) inside `framac-dropin-src:local` and `framac-realworld-corpus:local`.

### 2.1 Prototype Architecture (`proto_gauges_term`)

A compact OCaml Frama-C plugin (~400–600 LoC) running alongside `verified-gauges` (`-eva -eva-domains gauges`) with two modes to isolate where precision comes from:

- **Mode A (Baseline `verified-gauges` inspection only):** Queries existing `Gauges_core` `iter_info` bounds at every WTO back-edge + checks Frama-C's existing `Loop_analysis` static bounds for comparison.
- **Mode B (Enhanced affine backward-guard reduction + WTO backward-`goto` counters):** Adds prototype backward reduction of $\lambda_h$ from linear continuation guards (`<`, `<=`, `>`, `>=`, `!=` with exact step divisibility) and instruments WTO back-edges (including backward `goto`s), plus call-graph SCC acyclicity checking.

### 2.2 Phase 0 Benchmark Suite

Run offline on two complementary corpora and log per-loop verdicts (`Terminates`, `Unknown_non_affine`, `Unknown_pointer_sentinel`, `Unknown_data_dependent`, `Unknown_unreduced_guard`, `Unknown_recursive`, `NonTerminating_by_Nonterm`):

| Slice | Source | Size | Purpose |
| :--- | :--- | :--- | :--- |
| **S1: Real-world C corpus** | All 19 targets of [`../realworld-benchmark/corpus_manifest.json`](../realworld-benchmark/corpus_manifest.json) (`440` LoC to `52,650` LoC) | All WTO loops across all 19 targets | Measure marginal termination proofs gained by Mode A and Mode B over syntactic `Loop_analysis` and wall-time overhead |
| **S2: SV-COMP Termination + adversarial controls** | Offline sample from SV-COMP `Termination-MainControlFlow`, `BitVectors`, `Other` (60 terminating + 30 definite non-terminating controls, including backward `goto`s, unsigned wraparound infinite loops, and recursive non-terminating loops) | 90 tasks (60 term + 30 non-term controls) | Validate soundness (`0` false `Terminates` on non-terminating controls!) and calibrate precision against Mopsa-C's loop-counter approach |

### 2.3 Hard Go / Scope-Adjust / No-Go Decision Gate

The coordinator evaluates `proto/reports/phase0_gauges_term_report.json` before authorizing Wave 1:

- **GO (Proceed to Full Rocq Stage):**
  - `0` unsound `Terminates` verdicts on all 30 non-terminating controls in S2 (including wraparound and backward-`goto` controls);
  - Mode A or Mode B proves `>= 40%` of the 60 terminating tasks in S2 **or** increases the number of proved-terminating loops across S1 (`realworld-benchmark`) by `>= 20%` over Frama-C's built-in syntactic `Loop_analysis`;
  - Median wall-time overhead `< 1.15x` over `frama-c -eva -eva-domains gauges`.
- **SCOPE ADJUST (Keep Small / Targeted):**
  - If Mode A already matches Mode B within `5%`, build the Rocq termination certificate checker purely as a thin consumer of existing `Gauges_core` `iter_info` bounds (skipping new guard-reduction transfer functions).
  - Conversely, if Mode B dramatically beats Mode A (`>= +15%` loops proved), include `TermCounterReduce.v` in Wave 1.
- **NO-GO (Abort & Archive):**
  - Mode B adds `< 5%` proved-terminating loops over existing `Loop_analysis` on S1 **and** proves `< 20%` on S2 (indicating real-world and benchmark loops are dominated by non-affine/sentinel/data-dependent exits where gauges cannot bound $\lambda_h$).
  - Action: Archive Phase 0 report, clean up prototype worktree, and do not start Rocq proofs.

---

## 3. Full Verified Stage Design (Executed Only If Phase 0 = GO)

### 3.1 Stage Placement and Theory Dependencies

- **New Stage:** `gauges-term-verified/` (`GaugesTerm_core`), unified Track B base image (`FROM ${TRACK_B_BASE}`), zero custom axioms, zero `Admitted`. Building as a dedicated sibling stage avoids editing `gauges-verified/` on a feature branch (preserving zero file overlap per [`../AGENTS.md`](../AGENTS.md) Section 5).
- **Read-only sibling dependencies:** `GaugesVerified` ([`../gauges-verified/README.md`](../gauges-verified/README.md)), `PartitioningVerified` ([`../partitioning-verified/README.md`](../partitioning-verified/README.md)), `IvalVerified` ([`../ival-verified/README.md`](../ival-verified/README.md)), `HptmapVerified`, `compcert` (`3.18`).
- **Modular Rocq file layout (every `.v` file strictly `< 1,200` LoC):**

| File | Responsibility | Key Theorems |
| :--- | :--- | :--- |
| `rocq/TermTypes.v` | WTO component tree, ghost counter map ($\text{head\_id} \to \mathbb{N}$), termination verdict lattice (`TV_Terminates | TV_Unknown | TV_NonTerm`), call-graph adjacency + SCC acyclicity predicate | Well-formedness of WTO counter nesting and verdict lattice order |
| `rocq/TermCounterReduce.v` | Sound backward reduction of affine gauge counter $\lambda_h$ from linear continuation guards (`<`, `<=`, `>`, `>=`, `!=` with exact step divisibility) over `GaugesTypes.gstate`, with explicit C99 signed/unsigned overflow guards | `reduce_counter_guard_sound`: every concrete state satisfying the gauge invariant and continuation guard has $\lambda_h \le M_h$ |
| `rocq/TermWTO.v` | Lexicographic well-founded measure over nested WTO component counter vectors (`Lex_WTO`), proving that finite upper bounds $M_h$ on every WTO head imply no infinite sequence of back-edge transitions | `wto_bounded_counters_wf`: well-foundedness of the induced step relation; `interproc_acyclic_term`: acyclic callgraph composition |
| `rocq/TermCompCertBridge.v` | Direct bridge to upstream `compcert.cfrontend.Clight` / `compcert.common.Smallstep` (`forever_silent` / `forever_N` refutation) | `clight_gauges_bounded_no_forever`: no infinite silent execution trace exists in CompCert `Clight` when all WTO heads satisfy verified counter bounds and no UB occurs |
| `rocq/NegativeWitnesses.v` | Refutations of termination soundness traps: 32-bit wrapping counter pretending an infinite loop terminates, ignoring backward `goto` edges, missing mutual-recursion SCC check, unsound `!=` step bound when step does not divide `(n - i0)` | `refute_buggy_*` / `fixed_*_satisfies_spec` pairs |
| `rocq/TermApi.v` | Non-dependent extraction facade (`api_term_*`), plus optional verified ACSL `loop variant` expression builder (`M_h - k_h`) for WP cooperation | Top-level discrete soundness wrappers |
| `rocq/Extract.v` | `Print Assumptions` audit on every top-level theorem + Zarith extraction directives + `gauges_term_core_rocq.{ml,mli}` | Audited via `tools/ledger/check_extraction.py` and `realization_probe.py` |

### 3.2 Drop-In Integration (`dropin-integration/` and `../frama-c-verified`)

- New Eva plugin `dropin-integration/eva_plugins/verified_termination/` registering `-eva-verified-termination` (reusing `verified-gauges` states + Bourdoncle WTO + callgraph acyclicity).
- Reports per-loop and per-function termination verdicts (`Terminates (bound <= M)`, `Unknown (reason)`, or cross-referenced `NonTerminating` when `Nonterm` reports unreachable exit), with optional `-eva-termination-emit-variants` emitting ACSL `loop variant` annotations consumable by WP / [`../kernel-spec-verified/README.md`](../kernel-spec-verified/README.md).

---

## 4. Swarm Execution Architecture

### 4.1 Dependency Graph

```mermaid
flowchart TD
    subgraph W0["Wave 0: Prototype & Go/No-Go Gate (No Rocq)"]
        T_RES["researcher<br/>(inherit, read-only)<br/>Inspect verified-gauges + WTO + Loop_analysis"]
        T_PROTO["proto-dev<br/>(share)<br/>OCaml proto_gauges_term (Mode A + B)"]
        T_BENCH["bench-runner<br/>(share)<br/>S1 (19 realworld) + S2 (90 SV-COMP/controls)"]
        T_RES --> T_PROTO
        T_RES --> T_BENCH
        T_PROTO --> T_GATE["Coordinator Gate:<br/>GO / SCOPE-ADJUST / NO-GO"]
        T_BENCH --> T_GATE
    end

    subgraph W1["Wave 1: Rocq Termination Core & CompCert Bridge (if GO)"]
        R_TYPES["rocq-reduce<br/>(share)<br/>TermTypes.v + TermCounterReduce.v"]
        R_WTO["rocq-wto<br/>(share)<br/>TermWTO.v + TermApi.v"]
        R_BRIDGE["rocq-bridge<br/>(share)<br/>TermCompCertBridge.v + NegativeWitnesses.v"]
        R_TYPES --> R_WTO
        R_WTO --> R_BRIDGE
    end

    subgraph W2["Wave 2: Extraction, Diff Oracle & Hygiene"]
        E_EXT["extractor<br/>(share)<br/>Extract.v + verify.sh + realization_probe"]
        E_DIFF["diff-oracle<br/>(share)<br/>diff/ 4-way C99 + non-term controls + pytest"]
        R_BRIDGE --> E_EXT
        R_BRIDGE --> E_DIFF
    end

    subgraph W3["Wave 3: Fork Integration & Ledger Closure"]
        F_PLUG["plugin-integrator<br/>(share)<br/>dropin-integration/eva_plugins/verified_termination"]
        F_SYNC["Coordinator:<br/>sync_from_verification + fork assessment<br/>+ wiring_audit + coverage_run + ledger"]
        E_EXT --> F_PLUG
        E_DIFF --> F_PLUG
        F_PLUG --> F_SYNC
    end

    T_GATE -->|"GO"| R_TYPES
```

### 4.2 Strict Zero-Overlap File Ownership Matrix

| Wave | Worker Roster Name | Workspace Mode | Exclusive File Ownership |
| :--- | :--- | :--- | :--- |
| **Wave 0** | `researcher` | `inherit` (read-only) | None (inspects `gauges-verified/`, `dropin-integration/eva_plugins/verified_gauges/`, `plugins/loop_analysis/`, Eva WTO API) |
| **Wave 0** | `proto-dev` | `share` | `proto/gauges_term/plugin/*.ml`, `proto/gauges_term/plugin/dune` |
| **Wave 0** | `bench-runner` | `share` | `proto/gauges_term/bench/*`, `proto/gauges_term/reports/*` |
| **Wave 1** | `rocq-reduce` | `share` | `gauges-term-verified/docker/Dockerfile.rocq`, `gauges-term-verified/rocq/{dune,dune-project,TermTypes.v,TermCounterReduce.v}` |
| **Wave 1** | `rocq-wto` | `share` | `gauges-term-verified/rocq/{TermWTO.v,TermApi.v}` |
| **Wave 1** | `rocq-bridge` | `share` | `gauges-term-verified/rocq/{TermCompCertBridge.v,NegativeWitnesses.v}` |
| **Wave 2** | `extractor` | `share` | `gauges-term-verified/rocq/{Extract.v,verify.sh,zarith_shim.ml,extracted/*}` |
| **Wave 2** | `diff-oracle` | `share` | `gauges-term-verified/diff/*`, `gauges-term-verified/tests/*`, `gauges-term-verified/{README.md,TCB_AUDIT.md}` |
| **Wave 3** | `plugin-integrator` | `share` | `dropin-integration/eva_plugins/verified_termination/*` |
| **Wave 3** | `coordinator` | `inherit` (`main` + `../frama-c-verified`) | `ledger/*`, root `README.md` (via `render_docs.py`), `../frama-c-verified` sync |

### 4.3 Ready-to-Use Swarm Worker Briefs

- **`@researcher` (Wave 0, `workspace: "inherit"`):**
  > Inspect [`../gauges-verified/rocq/GaugesTypes.v`](../gauges-verified/rocq/GaugesTypes.v), [`../gauges-verified/rocq/GaugesTransfer.v`](../gauges-verified/rocq/GaugesTransfer.v), `dropin-integration/eva_plugins/verified_gauges/`, and Frama-C's `Loop_analysis` and WTO modules inside `framac-dropin-src:local`. Post a memo documenting: (1) how `verified-gauges` exposes `iter_info` bounds per loop statement, (2) whether `GaugesTransfer.backward_loop` currently tightens `iter_info` on `i < n`, `i > 0`, and `i != n` loops, and (3) how to enumerate all WTO back-edges (including backward `goto`s) and callgraph SCCs in Frama-C `35.0~~dev`. Done when posted.

- **`@proto-dev` (Wave 0, `workspace: "share"`):**
  > Using `@researcher`'s memo, build `proto/gauges_term/plugin/` supporting Mode A (reading existing `verified-gauges` `iter_info` bounds + comparing with `Loop_analysis`) and Mode B (adding affine backward-guard reduction for $\lambda_h$ + WTO backward-`goto` counter tracking + SCC acyclicity check). Build offline inside `framac-dropin-src:local` (`--network=none` + `docker cp`). Done when both modes run cleanly and emit per-loop JSON verdicts.

- **`@bench-runner` (Wave 0, `workspace: "share"`):**
  > Run `@proto-dev`'s Mode A and Mode B offline against S1 (all 19 targets in [`../realworld-benchmark/corpus_manifest.json`](../realworld-benchmark/corpus_manifest.json)) and S2 (60 terminating + 30 non-terminating SV-COMP/adversarial controls, verifying `0` false `Terminates` claims on non-terminating controls). Categorize every `Unknown` loop by blocker type and write `proto/gauges_term/reports/phase0_gauges_term_report.json` with wall-time ratios vs. `verified-gauges`. Done when report and Go/Scope-Adjust/No-Go summary are posted.

- **`@rocq-reduce` (Wave 1, `workspace: "share"`, launched only after GO):**
  > Create `gauges-term-verified/docker/Dockerfile.rocq` (thin `FROM ${TRACK_B_BASE}` shim) and formalize `TermTypes.v` and `TermCounterReduce.v` over `GaugesVerified` and `IvalVerified`. Prove `reduce_counter_guard_sound` with explicit C99 overflow guards and zero `Admitted` / zero custom axioms using `.\tools\rocq_dev.ps1` (90s timeout guard). Done when both `.vo` files compile cleanly.

- **`@rocq-wto` (Wave 1, `workspace: "share"`):**
  > Formalize `TermWTO.v` (well-founded lexicographic WTO counter measure + acyclic callgraph composition) and `TermApi.v` (non-dependent `api_term_*` facade + optional verified `loop variant` emitter). Done when `TermWTO.vo` and `TermApi.vo` compile with zero `Admitted`.

- **`@rocq-bridge` (Wave 1, `workspace: "share"`):**
  > Formalize `TermCompCertBridge.v` (direct upstream CompCert `3.18` `Clight` / `Smallstep` finite-trace theorem) and `NegativeWitnesses.v` (at least 4 `refute_buggy_*` / `fixed_*` pairs covering 32-bit wraparound counters, missed backward `goto`s, mutual recursion, and non-divisible `!=` steps). Done when both `.vo` files compile and pass `Print Assumptions`.

- **`@extractor` & `@diff-oracle` (Wave 2, parallel `workspace: "share"`):**
  > `@extractor`: Author `Extract.v` (`Print Assumptions` + Zarith directives) and `verify.sh`, run offline (`--network=none`), verify zero extraction hygiene issues, and pass `check_extraction.py` / `realization_probe.py`.
  > `@diff-oracle`: Build `diff/` (4-way `gcc`/`clang` runtime iteration-count oracle confirming every concrete execution stays within the certified bound $M_h$, plus all 30 non-terminating controls rejecting false `Terminates`) and `tests/test_gauges_term_verified.py` (`pytest`, `ruff`, `mypy`, LF clean).

- **`@plugin-integrator` (Wave 3, `workspace: "share"`):**
  > Wire `gauges_term_core_rocq` into `dropin-integration/eva_plugins/verified_termination/`, validate offline against `framac-dropin-src:local` (including a WP `loop variant` integration smoke test), and measure final overhead across S1.

---

## 5. Mandatory Verification and Merge Gates (Post-Wave 3)

1. `gauges-term-verified/rocq/verify.sh` passes offline (`0` `Admitted`, `0` custom axioms, `0` extraction hygiene violations).
2. `python tools/ledger/check_extraction.py` and `realization_probe.py` pass offline.
3. `python tools/ledger/replay_stage.py --record gauges-term-verified` and `--diff --record` pass offline; stage registered in `ledger/stages.toml` and `ledger/scope.toml`.
4. `../frama-c-verified` synchronization per [`../AGENTS.md`](../AGENTS.md) Section 6 (`sync_from_verification.py`, `audit_manifest.py`, offline `dune build @install` + `run_fork_assessment.py --ptests`, `render_readme.py --check`, `wiring_audit.py fork`, `coverage_run.py` + `live_coverage.py --import`).
5. `python tools/ledger/ratchet.py --check --base-ref origin/main`, `build_ledger.py`, `render_docs.py --check`, and full host `pytest` / `ruff` / `mypy` pass cleanly.
