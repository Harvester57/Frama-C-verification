# Plan: Rocq-Verified Backward Under-Approximation (`Underapprox_core`) for Must-Alarm Witness Synthesis

> **Status: Archived (`NO-GO` at Phase 0 / 0.5 Gate, 2026-12-17).** Executed offline under [`../AGENTS.md`](../AGENTS.md) Section 7 (post-alignment). Wave 1 Rocq formalization was aborted with zero Rocq proof effort after Phase 0 and Phase 0.5 empirical evaluation reproduced `0 / 215` real-world `S3` alarms (see Section 6).

---

## 1. Motivation and Scope Boundary

Frama-C Eva's existing backward transfer functions (`Cvalue_backward` in [`../cvalue-verified/rocq/CvalForwardBackward.v`](../cvalue-verified/rocq/CvalForwardBackward.v) and `EvalTransfer_core`) are strictly **over-approximating**: given a post-state guard, they compute a superset of pre-states that can satisfy it. Consequently, Eva can prove the absence of undefined behavior (UB), or report a *possible* alarm, but cannot synthesize a concrete input that *must* reach an alarm (outside trivial singleton states).

Mopsa-C (SV-COMP 2026, building on Miné 2014 and Milanese & Miné VMCAI/SAS 2024) demonstrated both the promise and the sharp practical limit of backward under-approximating abstract interpretation over C:

- **Promise:** Pairing backward under-approximating intervals with deterministic C sanitizer execution (`ASan`/`UBSan`) validated `1,473` of `3,680` `NoOverflows` and `1,035` of `2,156` `MemSafety` false tasks.
- **Risk (why Phase 0 is mandatory):** On `ReachSafety` the same interval-only backward analysis validated only `137` of `3,076` tasks, and on `SoftwareSystems` only `15` of `1,568` tasks.

**Design objective:** Build a fail-fast prototype first to measure actual concrete witness yield on Frama-C Eva workloads. Proceed to a Rocq `9.2` + CompCert `3.18` verified stage (`underapprox-verified/`, `Underapprox_core`) **only if** Phase 0 proves that interval/Cvalue backward under-approximation produces material value on real C alarms rather than collapsing on relational guards.

### Soundness Invariant (Dual to Over-Approximation)

Let $T \subseteq \Sigma \times (\Sigma \cup \{\mathsf{err}\})$ be the concrete C99 transition relation. Starting from an alarm postcondition $Q^\flat$ whose concretization contains *only* states that definitely trigger UB at the alarm point ($\gamma(Q^\flat) \subseteq \Sigma_{\mathsf{err}}$), a backward under-approximating transformer $\overleftarrow{T}_\flat$ produces an abstract precondition $P^\flat$ satisfying the **weakest liberal precondition (WLP) under-approximation**:

$$\forall \sigma \in \gamma(P^\flat), \quad \text{executing from } \sigma \text{ either reaches } \mathsf{err} \text{ or diverges.}$$

Two subtleties govern the design:

1. **Forward states are heuristic guidance only, never a soundness assumption.** Intersecting $P^\flat$ with an over-approximating forward invariant $S_{\text{fwd}}$ does not weaken the WLP property on remaining states ($\sigma \in \gamma(P^\flat) \cap \gamma(S_{\text{fwd}}) \implies \sigma \in \gamma(P^\flat)$), **provided** backward propagation continues all the way to program/function entry inputs (`main` arguments, globals, or `__VERIFIER_nondet_*` / Eva `-lib-entry` sources). Forward states guide branch choice and partition splitting to keep $P^\flat$ non-empty along feasible paths.
2. **Concrete sanitizer replay discharges divergence.** Because WLP permits divergence (e.g., an infinite loop before the alarm), extracting a concrete input vector $\sigma_0 \in \gamma(P^\flat_{\text{entry}})$ and executing the compiled C program under `gcc`/`clang` with `-fsanitize=address,undefined` (strictly offline inside our container) turns a liberal precondition into a concrete, deterministic reproduction witness.

---

## 2. Phase 0: Time-Boxed Prototype and Go/No-Go Benchmark Gate

**Budget:** 1–2 swarm sessions (zero Rocq proofs, zero edits to `main`, `README.md`, `ledger/`, or `../frama-c-verified`).
**Worktree:** Dedicated isolated worktree `../Frama-C-Verification-proto-underapprox` on branch `proto/underapprox-bench`.
**Execution environment:** Strictly offline (`--network=none` + `docker cp`) inside `framac-dropin-src:local` and `framac-realworld-corpus:local` per [`../AGENTS.md`](../AGENTS.md) Section 2 and [`./DOCKER_REPRODUCTION.md`](./DOCKER_REPRODUCTION.md).

### 2.1 Prototype Architecture (`proto_underapprox`)

A standalone OCaml Frama-C plugin (~600–900 LoC) + Python offline benchmark harness (`proto_bench.py`) implementing:

1. **Alarm harvesting:** Runs `frama-c -eva` (`cvalue` baseline) and extracts emitted alarms in five target categories: `signed_overflow`, `division_by_zero`, `shift`, `index_bound`, and `mem_access` (out-of-bounds offset within a known stack/global base).
2. **Backward inner-interval engine (pure OCaml prototype):**
   - Exact inner-arithmetic operators over `Z` intervals (Kaucher/modal inner projections for `+`, `-`, `*`, `/`, `%`, shifts, comparisons, casts, and negation): e.g., for $x + y \in [c, d]$, choose sub-boxes $[a_1, b_1] \times [a_2, b_2]$ such that $[a_1 + a_2, b_1 + b_2] \subseteq [c, d]$ guided by forward `Ival` centers.
   - Branch choice heuristic at `if (c) S1 else S2`: try the branch whose forward state reaches the alarm; if both are non-empty, keep the one with larger box volume or explore up to $B=4$ disjunctive branches.
   - Bounded loop unrolling ($K \in \{0, 1, 2, 4, 8\}$) for strict finite-trace preconditions plus simple lower-widening for unbounded loops.
   - Simple base-offset cell map for stack/global arrays (no full dynamically-typed recency heap in Phase 0; measure how many real alarms fail specifically because of missing heap/pointer modeling).
3. **Concrete witness harness generator + sanitizer verifier:**
   - Picks concrete inputs from $P^\flat_{\text{entry}}$ (lower bound, midpoint, and upper bound candidates).
   - Generates a C driver wrapping the entry function / `__VERIFIER_nondet_*` stubs, compiles with `gcc -O0 -fsanitize=address,undefined -fno-sanitize-recover=all`, runs under a 5s timeout, and records whether the exact target alarm line fires.

### 2.2 Phase 0 Benchmark Suite

Run offline across three stratified slices and log every failure reason (`non_interval_relation`, `heap_or_pointer_aliasing`, `loop_bound_exceeded`, `interprocedural_call`, `diverged_in_replay`, `false_alarm_in_eva`):

| Slice | Source | Size | Purpose |
| :--- | :--- | :--- | :--- |
| **S1: Eva ptests + false-alarm controls** | Stock Eva `tests/value/` alarm cases + 20 hand-crafted safe programs that emit Eva false alarms | 50 alarmed + 20 safe controls | Verify prototype soundness (`0` bogus witnesses on safe controls) and baseline accuracy |
| **S2: SV-COMP overflow/mem-safety sample** | Offline subset of `NoOverflows` and `MemSafety` false C tasks | 80 tasks (40 + 40) | Calibrate directly against Mopsa-C's reported sweet spot |
| **S3: Real-world C slice** | Alarmed functions from [`../realworld-benchmark/corpus_manifest.json`](../realworld-benchmark/corpus_manifest.json) (`oscs_2048`, `oscs_jsmn`, `oscs_khash`, `oscs_libspng`, `oscs_libyaml`, `musl_math`) | All entry-reachable functions with `cvalue` alarms in the 6 targets | Measure real-world yield and diagnose dominant precision blockers |

### 2.3 Hard Go / Pivot / No-Go Decision Gate

The coordinator evaluates `proto/reports/phase0_underapprox_report.json` against these fixed thresholds before authorizing Wave 1:

- **GO (Proceed to Full Rocq Stage):**
  - `0` unsound/bogus witnesses on all 20 safe false-alarm controls;
  - Sanitizer-reproduced witness yield `>= 35%` on Slice S2 (`NoOverflows` + `MemSafety`) **and** `>= 10` distinct real-world or Eva-ptest alarms reproduced across S1 + S3;
  - Median wall-time overhead `< 1.5x` over baseline `frama-c -eva` (`cvalue`) on S1 and S3.
- **PIVOT (Do Not Formalize Interval-Only; Upgrade Prototype First):**
  - Yield on S2 + S3 is between `10%` and `35%`, and failure attribution shows `> 50%` of misses come from a single fixable gap (either linear two-variable relations like `x < y` needing octagonal/polyhedral under-approximation, or missing interprocedural call summaries). Re-run a 1-day targeted prototype patch before deciding GO/NO-GO.
- **NO-GO (Abort & Archive):**
  - Yield on S3 is `< 5%` **and** yield on S2 is `< 20%`, **or** median runtime exceeds `3.0x` baseline Eva even with bounded unrolling ($K \le 4$).
  - Action: Commit the Phase 0 empirical report as an appendix to this plan, delete the prototype worktree, and spend zero Rocq proof effort.

---

## 3. Full Verified Stage Design (Executed Only If Phase 0 = GO)

### 3.1 Stage Placement and Theory Dependencies

- **New Stage:** `underapprox-verified/` (`Underapprox_core`), unified Track B base image (`FROM ${TRACK_B_BASE}`), zero custom axioms, zero `Admitted`.
- **Read-only sibling dependencies:** `HptmapVerified` ([`../hptmap-verified/README.md`](../hptmap-verified/README.md)), `IvalVerified` ([`../ival-verified/README.md`](../ival-verified/README.md)), `CvalueVerified` ([`../cvalue-verified/README.md`](../cvalue-verified/README.md)), `compcert` (`3.18`).
- **Modular Rocq file layout (every `.v` file strictly `< 1,500` LoC):**

| File | Responsibility | Key Theorems |
| :--- | :--- | :--- |
| `rocq/UATypes.v` | Inner interval `ua_itv` (empty or `[lo, hi]` with `lo <= hi`), `ua_state` (`HptmapVerified.ptree` over base/cell IDs), alarm kind enum, concretization `gamma_ua_itv` / `gamma_ua_state` | Well-formedness preservation, concretization monotonicity |
| `rocq/UAInterval.v` | Exact inner projections for `+`, `-`, `*`, C99 truncating `/` and `%`, shifts, unary `-`, comparisons (`==`, `!=`, `<`, `<=`), integer casts/wraparound | `ua_bwd_*_sound`: every concrete pair in output inner box maps into target post-interval (and obeys C99 definedness/alarm condition) |
| `rocq/UAState.v` | Box-environment lattice (inner meet/choice, subset inclusion, forget/havoc, cell update, concrete witness extraction `ua_pick_witness`) | `ua_pick_witness_in_gamma`: non-empty `ua_state` yields a concrete valuation inside `gamma_ua_state` |
| `rocq/UATransfer.v` | Statement-level backward transformers: alarm postcondition seeds (`Q_err` for signed overflow, div-by-zero, shift, OOB index), assignment, conditional guard + forward-guided branch choice, bounded loop unroll, lower widening | `ua_eval_stmt_wlp_sound`: WLP under-approximation theorem over small-step/big-step core IR |
| `rocq/UACompCertBridge.v` | Direct bridge to upstream `compcert.lib.Integers`, `compcert.common.Values`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` | `clight_ua_witness_triggers_ub_or_diverges`: concrete input extracted by `ua_pick_witness` either triggers CompCert stuck/UB state at the alarm or diverges |
| `rocq/NegativeWitnesses.v` | Refutations of classic under-approximation bugs: using over-approx `Ival` backward ops as under-approx, intersecting branches unsoundly, ignoring C99 integer wraparound in inner subtraction, unsound loop widening | `refute_buggy_*` / `fixed_*_satisfies_spec` pairs |
| `rocq/UAApi.v` | Non-dependent OCaml extraction facade (`api_ua_*`), zero `Obj.magic` / `assert false` / `==` / mutable refs | Top-level discrete soundness wrappers |
| `rocq/Extract.v` | `Print Assumptions` audit on every top-level theorem + Zarith extraction directives + `underapprox_core_rocq.{ml,mli}` | Audited via `tools/ledger/check_extraction.py` and `realization_probe.py` |

### 3.2 Drop-In Integration (`dropin-integration/` and `../frama-c-verified`)

- New Eva plugin `dropin-integration/eva_plugins/verified_underapprox/` registering `-eva-underapprox-witness` (opt-in post-pass after Eva finishes, zero overhead when disabled).
- Outputs structured JSON (`witness_report.json`) mapping each Eva alarm ID to `{status: "witness_found" | "unknown", precondition_box, concrete_inputs, optional_harness_c}`.
- Optional external validation script runs the emitted C harness under `gcc -fsanitize=address,undefined` offline to check termination and alarm reproduction.

---

## 4. Swarm Execution Architecture

### 4.1 Dependency Graph

```mermaid
flowchart TD
    subgraph W0["Wave 0: Prototype & Go/No-Go Gate (No Rocq)"]
        P_RES["researcher<br/>(inherit, read-only)<br/>Map Eva alarm API + CIL CFG"]
        P_PROTO["proto-dev<br/>(share)<br/>OCaml proto_underapprox plugin"]
        P_BENCH["bench-runner<br/>(share)<br/>S1/S2/S3 corpus + ASan/UBSan harness"]
        P_RES --> P_PROTO
        P_RES --> P_BENCH
        P_PROTO --> P_GATE["Coordinator Gate:<br/>GO / PIVOT / NO-GO"]
        P_BENCH --> P_GATE
    end

    subgraph W1["Wave 1: Rocq Core & CompCert Bridge (if GO)"]
        R_CORE["rocq-arith<br/>(share)<br/>UATypes.v + UAInterval.v + UAState.v"]
        R_TRANS["rocq-transfer<br/>(share)<br/>UATransfer.v + UAApi.v"]
        R_BRIDGE["rocq-bridge<br/>(share)<br/>UACompCertBridge.v + NegativeWitnesses.v"]
        R_CORE --> R_TRANS
        R_TRANS --> R_BRIDGE
    end

    subgraph W2["Wave 2: Extraction, Diff Oracle & Hygiene"]
        E_EXT["extractor<br/>(share)<br/>Extract.v + verify.sh + realization_probe"]
        E_DIFF["diff-oracle<br/>(share)<br/>diff/ 4-way C99 + ASan/UBSan + pytest"]
        R_BRIDGE --> E_EXT
        R_BRIDGE --> E_DIFF
    end

    subgraph W3["Wave 3: Fork Integration & Ledger Closure"]
        F_PLUG["plugin-integrator<br/>(share)<br/>dropin-integration/eva_plugins/verified_underapprox"]
        F_SYNC["Coordinator:<br/>sync_from_verification + fork assessment<br/>+ wiring_audit + coverage_run + ledger"]
        E_EXT --> F_PLUG
        E_DIFF --> F_PLUG
        F_PLUG --> F_SYNC
    end

    P_GATE -->|"GO"| R_CORE
```

### 4.2 Strict Zero-Overlap File Ownership Matrix

| Wave | Worker Roster Name | Workspace Mode | Exclusive File Ownership |
| :--- | :--- | :--- | :--- |
| **Wave 0** | `researcher` | `inherit` (read-only) | None (inspects `plugins/eva/src/alarms/`, `CvalForwardBackward.v`, `realworld-benchmark/`) |
| **Wave 0** | `proto-dev` | `share` | `proto/underapprox/plugin/*.ml`, `proto/underapprox/plugin/dune` |
| **Wave 0** | `bench-runner` | `share` | `proto/underapprox/bench/*`, `proto/underapprox/reports/*` |
| **Wave 1** | `rocq-arith` | `share` | `underapprox-verified/docker/Dockerfile.rocq`, `underapprox-verified/rocq/{dune,dune-project,UATypes.v,UAInterval.v,UAState.v}` |
| **Wave 1** | `rocq-transfer` | `share` | `underapprox-verified/rocq/{UATransfer.v,UAApi.v}` |
| **Wave 1** | `rocq-bridge` | `share` | `underapprox-verified/rocq/{UACompCertBridge.v,NegativeWitnesses.v}` |
| **Wave 2** | `extractor` | `share` | `underapprox-verified/rocq/{Extract.v,verify.sh,zarith_shim.ml,extracted/*}` |
| **Wave 2** | `diff-oracle` | `share` | `underapprox-verified/diff/*`, `underapprox-verified/tests/*`, `underapprox-verified/{README.md,TCB_AUDIT.md}` |
| **Wave 3** | `plugin-integrator` | `share` | `dropin-integration/eva_plugins/verified_underapprox/*` |
| **Wave 3** | `coordinator` | `inherit` (`main` + `../frama-c-verified`) | `ledger/{stages.toml,scope.toml,extraction_probe.json,replay.json,wiring_audit.json,live_coverage.json}`, root `README.md` (via `render_docs.py`), `../frama-c-verified` sync |

### 4.3 Ready-to-Use Swarm Worker Briefs

- **`@researcher` (Wave 0, `workspace: "inherit"`):**
  > Inspect Eva's alarm API (`Alarms.t`, `Property_status`, `Db.Value.get_stmt_state`) inside `framac-dropin-src:local` and [`../cvalue-verified/rocq/CvalForwardBackward.v`](../cvalue-verified/rocq/CvalForwardBackward.v). Post a concise interface memo specifying exact OCaml API calls to iterate emitted alarms (`signed_overflow`, `division_by_zero`, `shift`, `index_bound`, `mem_access`), map each alarm to its enclosing `Cil_types.stmt`, query forward `Cvalue.Model.t` at that statement, and identify function entry inputs. Done when the memo is posted on the board.

- **`@proto-dev` (Wave 0, `workspace: "share"`):**
  > Wait for `@researcher`'s memo, then implement the standalone OCaml prototype plugin `proto_underapprox` under `proto/underapprox/plugin/`. Implement exact inner-interval backward operators (`+`, `-`, `*`, `/`, `%`, shifts, casts, comparisons), forward-guided branch choice (up to 4 disjunctive branches), bounded loop unrolling ($K \le 8$), and JSON witness export (`alarm_id`, `precondition_box`, `candidate_inputs`). Build offline inside `framac-dropin-src:local` (`--network=none` + `docker cp`, never `-v`). Done when the plugin compiles cleanly and passes a 5-case smoke test.

- **`@bench-runner` (Wave 0, `workspace: "share"`):**
  > Build the offline benchmark driver `proto/underapprox/bench/run_phase0.py` covering slices S1 (50 Eva ptests + 20 safe false-alarm controls), S2 (80 SV-COMP `NoOverflows`/`MemSafety` tasks), and S3 (6 targets from [`../realworld-benchmark/corpus_manifest.json`](../realworld-benchmark/corpus_manifest.json)). For every candidate witness from `@proto-dev`'s plugin, compile with `gcc -O0 -fsanitize=address,undefined -fno-sanitize-recover=all` inside `--network=none` container, execute with a 5s timeout, verify the target alarm line triggers, classify every miss (`non_interval_relation`, `heap_or_pointer_aliasing`, `loop_bound_exceeded`, `interprocedural_call`, `diverged_in_replay`, `false_alarm_in_eva`), and write `proto/underapprox/reports/phase0_underapprox_report.json`. Done when the report and Go/Pivot/No-Go summary table are posted.

- **`@rocq-arith` (Wave 1, `workspace: "share"`, launched only after Coordinator posts GO):**
  > Create `underapprox-verified/docker/Dockerfile.rocq` (thin `FROM ${TRACK_B_BASE}` shim matching sibling stages) and formalize `UATypes.v`, `UAInterval.v`, and `UAState.v` over `HptmapVerified` and `IvalVerified`. Prove all inner-arithmetic and `ua_pick_witness_in_gamma` theorems with zero `Admitted` and zero custom axioms. Iterate incrementally using `.\tools\rocq_dev.ps1` with 90s timeout guards; keep each `.v` file under 1,200 LoC. Done when all three `.vo` files compile cleanly with zero warnings.

- **`@rocq-transfer` (Wave 1, `workspace: "share"`):**
  > Starting from `@rocq-arith`'s committed interface, implement `UATransfer.v` and `UAApi.v`: alarm postcondition constructors (`Q_err`), backward statement/guard/branch-choice/loop-unroll/lower-widening transformers, and the `api_ua_*` non-dependent facade. Prove `ua_eval_stmt_wlp_sound`. Iterate via `.\tools\rocq_dev.ps1` with 90s timeout guards. Done when `UATransfer.vo` and `UAApi.vo` compile with zero `Admitted`.

- **`@rocq-bridge` (Wave 1, `workspace: "share"`):**
  > Implement `UACompCertBridge.v` (linking directly to upstream `compcert.cfrontend.Clight` / `ClightBigstep` with zero CompCert mirrors) and `NegativeWitnesses.v` (minimum 4 `refute_buggy_*` / `fixed_*` pairs covering over-approx-as-under-approx misuse, C99 wraparound, and invalid branch intersection). Done when both `.vo` files compile cleanly and pass `Print Assumptions` with only closed or `Stdlib.Reals` / CompCert `Events` assumptions.

- **`@extractor` & `@diff-oracle` (Wave 2, parallel `workspace: "share"`):**
  > `@extractor`: Write `Extract.v` (`Print Assumptions` on every top-level theorem + Zarith directives), `verify.sh` (6 gates), run offline verification (`--network=none`), ensure `0` `Obj.magic`/`assert false`/`==`/mutable refs, and run `python tools/ledger/check_extraction.py` + `realization_probe.py`.
  > `@diff-oracle`: Build `diff/` (4-way `gcc`/`clang` `-O0`/`-O2` + ASan/UBSan concrete witness oracle, safe false-alarm controls, randomized inner-interval property sweeps) and `tests/test_underapprox_verified.py` (LF endings, hygiene, report parity, `ruff` + `mypy` clean).

- **`@plugin-integrator` (Wave 3, `workspace: "share"`):**
  > Wire `underapprox_core_rocq` into `dropin-integration/eva_plugins/verified_underapprox/` with `-eva-underapprox-witness`, validate offline inside `framac-dropin-src:local`, and measure overhead on the Phase 0 S1/S3 benchmarks.

---

## 5. Mandatory Verification and Merge Gates (Post-Wave 3)

1. `underapprox-verified/rocq/verify.sh` passes offline (`0` `Admitted`, `0` custom axioms, `0` extraction hygiene violations).
2. `python tools/ledger/check_extraction.py` passes (with refreshed `ledger/extraction_probe.json` if any new Zarith/Stdlib realization is added).
3. `python tools/ledger/replay_stage.py --record underapprox-verified` and `--diff --record` pass offline; register stage in `ledger/stages.toml` and `ledger/scope.toml`.
4. `../frama-c-verified` synchronization per [`../AGENTS.md`](../AGENTS.md) Section 6: `sync_from_verification.py`, `audit_manifest.py`, offline `dune build @install` + `run_fork_assessment.py --ptests`, `render_readme.py --check`, `wiring_audit.py fork`, `coverage_run.py` + `live_coverage.py --import`.
5. `python tools/ledger/ratchet.py --check --base-ref origin/main`, `python tools/ledger/build_ledger.py`, `python tools/ledger/render_docs.py --check`, and full host `pytest` / `ruff` / `mypy` pass with LF line endings and zero `.lia.cache` files.

---

## 6. Appendix: Phase 0 / Phase 0.5 Empirical Gate Outcome (`NO-GO`)

**Final Decision:** **`NO-GO` (Abort & Archive; zero Rocq proof effort spent).**

The fail-fast OCaml prototype (`proto_underapprox`) and offline ASan/UBSan concrete witness verification harness (`gcc 14.2.0 -O0 -fsanitize=address,undefined -fno-sanitize-recover=all -g`, 5s timeout, `k_max = 8`, Frama-C `35.0~~dev`, `--network=none` inside `framac-realworld-corpus:local`) were evaluated in two iterations before archiving the prototype worktree:

1. **Phase 0 (scalar intervals + flat stack arrays):** Achieved `0` bogus witnesses on `20` safe false-alarm controls (`32` Eva alarms), `63 / 80` (`78.8%`) on a curated offline unit-regression suite (`S2`, synthetic substitute since no SV-COMP archive was cached locally), and `1.016x` median wall overhead, but **`0 / 215` (`0.0%`) on real-world `S3`**. An audit further found that `S1a` (`50` Eva ptests) only reproduced `5` genuinely sound straight-line sites (after removing double-counted `i >= 0` / `i < N` bounds on 3 lines and `3` unsound `volatile` witnesses on `clean_abort.i:28` and `deps_mixed.i:22`).
2. **Phase 0.5 (scoped pivot & anti-gaming re-gate):** Fixed `volatile` soundness (failing closed on constrained volatile reads/globals), expanded safe controls to `30` (adding `10` volatile/struct/pointer-aliasing/heap/`Frama_C_make_unknown`/callee controls), added honest `(task_id, file, line)` site deduplication and split replay failure modes (`timeout_diverged` vs `terminated_no_ub` vs `hit_other_line`), and implemented struct field paths, pointer parameters (`deref <= 2`), local pointer aliasing checks, `Frama_C_make_unknown` byte buffers, bounded backward callee traversal (`depth <= 3`), WLP-sound irrelevant-loop bypass, and wired `lower_widen` + per-alarm time budgets.

### Phase 0 vs. Phase 0.5 Empirical Summary

| Metric | Phase 0 | Phase 0.5 | Phase 0.5 Anti-Gaming Gate | Result |
| :--- | :--- | :--- | :--- | :--- |
| **`S1b` Safe false-alarm controls** | `0` bogus / `20` controls (`32` alarms) | `0` bogus / `30` controls (`43` alarms) | `0` bogus across `30` controls | PASS |
| **`S1a` Distinct sound exact sites** `(task_id, file, line)` | `5` sound (`7` raw incl. `volatile`) | `10` sound exact sites (`12` alarms, `0` volatile) | `>= 10` sound sites | PASS |
| **`S1a + S3` `terminated_no_ub`** | `1` (`diverged_in_replay`) | `1` (`overflow.i:31` GCC `-O0` dead-`if` fold quirk) | `0` unexplained | Explained |
| **`S3` Real-world distinct exact sites** | `0 / 215` (`0` targets) | `0 / 215` (`0` targets) | `>= 10` sites, `>= 3` targets (`< 5` or `< 2` = `NO-GO`) | **FAIL (`NO-GO`)** |
| **`S2` Unit-regression sanity check** *(excluded from GO gate)* | `63 / 80` (`78.8%`) | `63 / 80` (`78.8%`: `34/40` NoOverflows, `29/40` MemSafety) | Sanity check only | Preserved |
| **Wall overhead (`S1a + S3`, vs. baseline Eva)** | `1.016x` median | `1.010x` median (`1.008x` S1a, `1.027x` S3), `1.286x` max | `< 1.5x` median, `< 3.0x` max | PASS |

### Failure Attribution Shift (`S1a + S3`, `333` Non-Reproduced Alarms in Phase 0.5)

| Failure Bucket | `S1a` (P0 -> P0.5) | `S3` (P0 -> P0.5) | Combined `S1a + S3` P0.5 | Share |
| :--- | ---: | ---: | ---: | ---: |
| `heap_or_pointer_aliasing` | `49 -> 41` | `149 -> 150` | `191` | `57.4%` |
| `unsupported_construct` | `9 -> 41` *(volatile fail-closed)* | `27 -> 26` | `67` | `20.1%` |
| `interprocedural_call` | `18 -> 15` | `16 -> 16` | `31` | `9.3%` |
| `loop_bound_exceeded` | `20 -> 8` | `18 -> 18` | `26` | `7.8%` |
| `non_interval_relation` | `11 -> 5` | `5 -> 5` | `10` | `3.0%` |
| `empty_postcondition` | `5 -> 5` | `0 -> 0` | `5` | `1.5%` |
| `false_alarm_in_eva` | `7 -> 2` | `0 -> 0` | `2` | `0.6%` |
| `terminated_no_ub` | `0 -> 1` | `0 -> 0` | `1` | `0.3%` |

### Root-Cause Diagnosis

1. **Corpus ground truth (`S3` Eva alarms are predominantly false alarms on clean C):** Native `gcc -O0 -fsanitize=address,undefined` execution confirmed that the deterministic drivers of `oscs_khash` (`9` alarms), `oscs_jsmn` (`25` alarms), and `oscs_libyaml` (`63` alarms) run with `0` UB / memory errors (`97` Eva false alarms where any sound under-approximator must emit `0` witnesses). Likewise, `oscs_2048` (`4` alarms) and `musl_math` (`50` alarms) consist of unreachable Eva precision-loss alarms on clean code, and `oscs_libspng` (`64` alarms) parses PNG files via `fopen(argv[1], "rb")` with internal `spng.c` alarms guarded by `check_ihdr` / `check_plte` / length checks.
2. **Algorithmic memory-model wall:** Even after adding struct field paths, pointer parameters (`deref <= 2`), aliasing checks, `Frama_C_make_unknown` byte buffers, bounded backward callee traversal, and loop-frame bypass (which doubled sound `S1a` yield from `5` to `10` distinct sites: adding `abs.i:9`, `access_path.i:2`, `buffer_overflow.i:18`, `call_simple.i:15`, and `inout_diff.i:18`), `heap_or_pointer_aliasing` remained `150 / 215` (`69.8%`) on `S3` due to dynamically-resized heap struct lists, pointer arithmetic over heap/string buffers, IEEE-754 bit reinterpretation, and file/stdlib I/O. Contrary to the initial hypothesis, `non_interval_relation` was only `3.0%` of `S1a + S3` misses (`2.3%` on `S3`).

Per the Section 2.3 and Phase 0.5 gates, Wave 1 (`underapprox-verified/`) is aborted and the prototype worktree has been removed with zero Rocq formalization effort spent.
