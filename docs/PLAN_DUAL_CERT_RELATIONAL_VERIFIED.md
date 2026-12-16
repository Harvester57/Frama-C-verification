# Plan: Rocq-Verified Farkas and Lagrangian Dual Certificate Checker (`DualCert_core`) for Relational Transformers

> **Status: Archived (Phase 0 No-Go on 2026-12-16).** Prototype and offline benchmark completed on branch `proto/dualcert-bench`; Wave 1 Rocq formalization is deferred unless real Apron or PPLite backends are shipped in `frama-c-verified`. See Section 6 for the recorded Phase 0 benchmark results.

---

## 1. Motivation and Scope Boundary

Two complementary boundaries currently exist in our verified relational stack:

1. [`../octagons-verified/README.md`](../octagons-verified/README.md) (`Octagons_core`) is formally verified and runs at `1.03x` wall overhead, but its expression tree intentionally excludes multiplication, general multi-variable affine assignments ($z = 2x + 3y$), and multi-statement block reasoning.
2. [`../apron-glue-verified/README.md`](../apron-glue-verified/README.md) (`ApronGlue_core`) verifies the C-expression translation and domain wrapper parameterized over an abstract `ApronManager`, **leaving the actual C numerical libraries (`octMPQ`, `polkaMPQ`, or `PPLite`) completely unverified inside the TCB** (see [`./TCB_AND_BRIDGES.md`](./TCB_AND_BRIDGES.md)).

Our assessment of **AbsEvolve** (Gomber et al., PLDI 2026) concluded that its PyTorch/AGG floating-point gradient-descent runtime and unguarded real-number block flattening are unsuitable for a formally verified C99 analyzer—**but its UPOSE weak-duality parameterization yields a clean, solver-independent certification idea**:

- Separate **untrusted witness generation** (any external LP solver, Apron/PPLite duals, or lightweight OCaml heuristic—zero trust) from a **small, Rocq-verified certificate checker (`DualCert_core`)** executing in exact rational arithmetic (`Zarith.Q`) or Flocq directed rounding.
- Given input relational constraints $A v \le b$, tight box bounds $v \in [l, u]$ (from `Ival_core`/`Fval_core`), a C99 expression or straight-line block $(\sigma, \mathcal{G})$, a template row $T_i$, and an untrusted dual witness $\theta = (\lambda, S, D)$:
  1. **C99 Overflow & Definedness Pre-Check (fixing AbsEvolve's C99 hole):** Verify from `[l, u]` that every intermediate sub-expression of $\sigma$ stays strictly within the C99 integer type bounds (no signed UB, no silent unsigned wraparound; or explicitly model exact wraparound where applicable).
  2. **Exact Feasibility Check ($\theta \in \Theta$, fixing AbsEvolve's FP and equality-constraint holes):** Check $\lambda_j \ge 0$ and all unbounded-coordinate sign/equality constraints ($c_k \ge 0$, $c_k \le 0$, or $c_k = 0$) in exact rational arithmetic (`Q`), with zero floating-point tolerance slack.
  3. **Exact Certified Bound Evaluation ($L(\theta)$):** Evaluate the box-peeled dual lower bound in exact `Q` and round downward (`Q.floor` for integers, Flocq downward rounding for `binary64`).
  4. **Fail-Closed Fallback:** If the witness is invalid, infeasible, or weaker than interval relaxation ($\theta = 0$), reject it and fall back cleanly to `verified-octagon` / `Ival_core`.

```mermaid
flowchart LR
    IN["Input State:<br/>Box [l, u] + Rel Av <= b<br/>+ C99 Expr / Guard"] --> UNTR["Untrusted Witness Oracle<br/>(OCaml heuristic / Apron / PPLite / LP)<br/>OUTSIDE TCB"]
    UNTR -->|"Candidate bound c_i<br/>+ sparse dual theta = (lambda, S, D)"| CHK["Rocq-Verified DualCert_core<br/>(Exact Zarith Q / Flocq)"]
    IN --> CHK
    CHK -->|"1. C99 overflow guard<br/>2. theta in Theta (exact Q)<br/>3. c_cert = floor(L(theta))"| DEC{"Certificate Valid<br/>& Tighter?"}
    DEC -->|"Yes"| OUT["Certified Relational Bound<br/>(Zero Trust in Oracle)"]
    DEC -->|"No (Fail-Closed)"| FB["Fallback to verified-octagon / Ival_core"]
```

Crucially, the exact same linear Farkas core also certifies **polyhedral/octagon inclusion and implication queries** ($P_1 \sqsubseteq P_2$, join/widening post-checks, and linear ACSL assertions), enabling a certified wrapper around untrusted `ApronManager` backends (`octMPQ`, `polkaMPQ`, `PPLite`).

---

## 2. Phase 0: Time-Boxed Prototype and Go/No-Go Benchmark Gate

**Budget:** 1–2 swarm sessions (pure OCaml exact `Zarith.Q` checker + untrusted witness generator + offline benchmark, zero Rocq proofs, zero edits to `main`, `octagons-verified/`, `apron-glue-verified/`, `ledger/`, or `../frama-c-verified`).
**Worktree:** Dedicated isolated worktree `../Frama-C-Verification-proto-dualcert` on branch `proto/dualcert-bench`.
**Execution environment:** Strictly offline (`--network=none` + `docker cp`) inside `framac-dropin-src:local` and `framac-realworld-corpus:local`.

### 2.1 Prototype Architecture (`proto_dualcert`)

Build two modular OCaml components (~700–1,000 LoC total):

1. **Exact `Zarith.Q` Certificate Checker (`proto_checker.ml`):**
   - **Linear mode:** Sparse box-peeled Farkas checker ($\lambda \ge 0$, exact `Q` dot products, unbounded-box sign/equality checks, `Q.floor` bound extraction) + C99 intermediate overflow pre-check over `Ival`.
   - **Quadratic mode (optional toggle):** Adds exact `Q` evaluation of 1D quadratic and 2D bilinear box minimizations with sparse split parameters $(S, D)$ so Phase 0 can measure **Linear-Only vs. Linear+Quadratic** directly!
   - **Apron implication/transfer certification mode:** Given an untrusted Apron/PPLite output constraint $T_i v' \ge c_i$, checks a Farkas witness proving it is implied by the input polyhedron + assignment/guard.
2. **Untrusted Witness Generator (`proto_oracle.ml`):**
   - Pure-OCaml sparse dual-simplex / coordinate-ascent witness finder over small variable packs (pack size $\le 16$, keeping sparse representation compatible with `Hptmap_core` octagons), plus an optional offline LP/Apron dual extractor on benchmarks.

### 2.2 Phase 0 Benchmark Suite

Evaluate strictly offline across three slices, measuring **actual proved Eva alarms** (never just tighter intermediate invariants), certificate acceptance rate, C99 overflow-guard rejection rate, and microsecond-per-check latency:

| Slice | Source | Size | Purpose |
| :--- | :--- | :--- | :--- |
| **S1: Relational Eva + Apron ptests** | Upstream `plugins/eva/tests/octagon/` and `plugins/eva/tests/apron/` suites | All runnable relational test cases | Measure how many Apron/Octagon linear transfer and inclusion queries are certified in exact `Q` and whether any extra alarms are proved |
| **S2: NLA-Digbench C99 slice (with C99 overflow checks ON)** | Offline subset of SV-COMP NLA-Digbench C programs (AbsEvolve's own benchmark family) | 30–57 programs | Directly test how often C99 overflow guards block QGO block merging, and compare Linear-Only vs. Linear+Quadratic alarm discharge |
| **S3: Numeric real-world C targets** | Numeric/array-heavy targets from [`../realworld-benchmark/corpus_manifest.json`](../realworld-benchmark/corpus_manifest.json) (`oscs_genann`, `oscs_microstrain`, `oscs_chrony`, `oscs_papabench`, `musl_math`, `tweetnacl_crypto`) | 6 targets | Measure real-world alarm reduction beyond `verified-octagon + verified-gauges` and end-to-end wall-time multiplier |

### 2.3 Hard Go / Narrow-Scope / No-Go Decision Gate

The coordinator evaluates `proto/reports/phase0_dualcert_report.json` against these thresholds before authorizing Wave 1:

- **GO (Full Linear + Quadratic Rocq Stage):**
  - `0` soundness violations against the 4-way `gcc`/`clang` C99 oracle across S1–S3;
  - Certifies `>= 90%` of Apron/Octagon linear transfer/inclusion bounds on S1 **or** proves `>= 10%` additional numeric/array alarms on S1 + S2 + S3 beyond `verified-octagon + verified-gauges`;
  - Quadratic splitting adds `>= 5%` additional proved alarms over Linear-Only (after C99 overflow guards);
  - Pure checker latency `< 0.5 ms` per sparse variable pack and end-to-end wall time `< 2.0x` over `verified-octagon`.
- **NARROW TO LINEAR FARKAS ONLY (Recommended Fast Path if Quadratic Underperforms):**
  - Linear Farkas certification achieves `>= 90%` certification of Apron/Octagon linear bounds or `>= 5%` extra alarms at `< 0.1 ms` per check, while quadratic splitting adds `< 5%` extra alarms (or is routinely blocked by C99 overflow guards).
  - Action: Drop `DualCertQuad.v` entirely and build a lean, ultra-fast **Linear Farkas Certificate Checker** (`DualCert_core`) certifying Apron/PPLite/Octagon linear transfers, joins, and inclusions!
- **NO-GO (Abort & Archive):**
  - Even Linear Farkas adds `< 2%` proved alarms on S1 + S3 and cannot certify `>= 75%` of Apron linear bounds cleanly, **or** end-to-end overhead exceeds `4.0x` over `verified-octagon`.
  - Action: Archive Phase 0 report, clean up prototype worktree, and spend zero Rocq proof effort.

---

## 3. Full Verified Stage Design (Executed Only If Phase 0 = GO or NARROW)

### 3.1 Stage Placement and Theory Dependencies

- **New Stage:** `dual-cert-verified/` (`DualCert_core`), unified Track B base image (`FROM ${TRACK_B_BASE}`), zero custom axioms, zero `Admitted`.
- **Read-only sibling dependencies:** `HptmapVerified`, `IvalVerified`, `FvalVerified`, `OctagonsVerified` ([`../octagons-verified/README.md`](../octagons-verified/README.md)), `ApronGlueVerified` ([`../apron-glue-verified/README.md`](../apron-glue-verified/README.md)), `compcert` (`3.18`).
- **Modular Rocq file layout (every `.v` file strictly `< 1,200` LoC):**

| File | Responsibility | Key Theorems |
| :--- | :--- | :--- |
| `rocq/DualCertQ.v` | Exact rational representation (`qc_rat = (Z, positive)`), exact arithmetic, `qc_le`, `qc_floor`, `qc_ceil`, optional `Zarith.Q` extraction directives (every new stdlib/Zarith realization audited by `realization_probe.py`) | Ring/order soundness of `qc_*` w.r.t. Rocq `QArith.Q` and `Z` |
| `rocq/DualCertLinear.v` | Sparse box-peeled Farkas checker (`check_farkas_bound`, `check_poly_inclusion`): verifies $\lambda \ge 0$, sparse linear combination $c + A'^\top \lambda$, unbounded-box finiteness sign/equality guards, exact `Q` lower bound | `check_farkas_bound_sound`: weak duality theorem over `Q`/`Z` — if checker returns `Some b`, every concrete point $v \in [l, u]$ with $A' v \le b'$ satisfies $T_i v' \ge b$; `check_poly_inclusion_sound` |
| `rocq/DualCertQuad.v` | *(Included only if Phase 0 = Full GO; omitted under Narrow-to-Linear)* 1D quadratic and 2D bilinear box minimization with sparse split parameters $(S, D)$ in exact `Q` | `check_quad_split_sound`: $\hat{g}(\lambda, S, D) \le g(\lambda) \le o_{\min}$ over exact `Q`/`Z` |
| `rocq/DualCertC99Guard.v` | C99 overflow-freedom side-condition checker for affine/quadratic expressions and merged straight-line blocks using `IvalVerified` bounds + direct `compcert.lib.Integers` / `compcert.cfrontend.Cop` bridge | `c99_block_eum_sound_no_overflow`: guarded block flattening equals step-by-step CompCert `Clight` semantics with zero UB/wraparound discrepancy |
| `rocq/DualCertApronBridge.v` | Certified wrapper around `ApronDomain.ApronManager` ([`../apron-glue-verified/rocq/ApronDomain.v`](../apron-glue-verified/rocq/ApronDomain.v)): accepts an untrusted relational backend's output + dual certificate and falls back to `BoxManager` / `Ival` on check failure | `certified_apron_manager_sound`: satisfies `ApronManager` soundness contract with **zero soundness axioms on the external solver** |
| `rocq/NegativeWitnesses.v` | Refutations of AbsEvolve / uncertified-solver traps: floating-point rounding in $L(\theta)$ yielding an unsound bound, unguarded C99 signed overflow during block flattening, forged negative multiplier $\lambda_j < 0$, and dropped equality constraint on unbounded coordinates | `refute_buggy_*` / `fixed_*_satisfies_spec` pairs |
| `rocq/DualCertApi.v` | Non-dependent extraction facade (`api_dc_*`), zero `Obj.magic` / `assert false` / `==` / mutable refs | Top-level discrete soundness wrappers |
| `rocq/Extract.v` | `Print Assumptions` audit on every top-level theorem + Zarith extraction directives + `dual_cert_core_rocq.{ml,mli}` | Audited via `tools/ledger/check_extraction.py` and `realization_probe.py` |

### 3.2 Drop-In Integration (`dropin-integration/` and `../frama-c-verified`)

- Opt-in Eva domain / refinement plugin `dropin-integration/eva_plugins/verified_dualcert/` (`-eva-domains verified-dualcert` or `-eva-apron-certified`), pairing the untrusted pure-OCaml witness generator (or external Apron/PPLite backend) with `dual_cert_core_rocq`.
- Zero Python/PyTorch runtime dependencies; runs strictly offline in pure OCaml + Zarith inside `framac-dropin-src:local`.

---

## 4. Swarm Execution Architecture

### 4.1 Dependency Graph

```mermaid
flowchart TD
    subgraph W0["Wave 0: Prototype & Go/Narrow/No-Go Gate (No Rocq)"]
        D_RES["researcher<br/>(inherit, read-only)<br/>Inspect Octagons_core + ApronGlue_core + Apron/PPLite"]
        D_CHK["proto-checker<br/>(share)<br/>Exact Zarith.Q linear+quad checker + C99 guard"]
        D_ORC["proto-oracle<br/>(share)<br/>Untrusted OCaml sparse witness generator + S1/S2/S3 bench"]
        D_RES --> D_CHK
        D_RES --> D_ORC
        D_CHK --> D_GATE["Coordinator Gate:<br/>GO / NARROW-LINEAR / NO-GO"]
        D_ORC --> D_GATE
    end

    subgraph W1["Wave 1: Rocq Checker & Bridges (if GO or NARROW)"]
        R_Q["rocq-q-linear<br/>(share)<br/>DualCertQ.v + DualCertLinear.v"]
        R_QUAD["rocq-quad-opt<br/>(share, optional)<br/>DualCertQuad.v"]
        R_C99["rocq-c99-apron<br/>(share)<br/>DualCertC99Guard.v + DualCertApronBridge.v"]
        R_NEG["rocq-api-neg<br/>(share)<br/>NegativeWitnesses.v + DualCertApi.v"]
        R_Q --> R_QUAD
        R_Q --> R_C99
        R_QUAD --> R_NEG
        R_C99 --> R_NEG
    end

    subgraph W2["Wave 2: Extraction, Diff Oracle & Hygiene"]
        E_EXT["extractor<br/>(share)<br/>Extract.v + verify.sh + realization_probe"]
        E_DIFF["diff-oracle<br/>(share)<br/>diff/ 4-way C99 + forged-cert adversarial tests + pytest"]
        R_NEG --> E_EXT
        R_NEG --> E_DIFF
    end

    subgraph W3["Wave 3: Fork Integration & Ledger Closure"]
        F_PLUG["plugin-integrator<br/>(share)<br/>dropin-integration/eva_plugins/verified_dualcert"]
        F_SYNC["Coordinator:<br/>sync_from_verification + fork assessment<br/>+ wiring_audit + coverage_run + ledger"]
        E_EXT --> F_PLUG
        E_DIFF --> F_PLUG
        F_PLUG --> F_SYNC
    end

    D_GATE -->|"GO / NARROW"| R_Q
```

### 4.2 Strict Zero-Overlap File Ownership Matrix

| Wave | Worker Roster Name | Workspace Mode | Exclusive File Ownership |
| :--- | :--- | :--- | :--- |
| **Wave 0** | `researcher` | `inherit` (read-only) | None (inspects `octagons-verified/`, `apron-glue-verified/`, `plugins/eva/src/domains/apron/`, `realworld-benchmark/`) |
| **Wave 0** | `proto-checker` | `share` | `proto/dualcert/checker/*.ml`, `proto/dualcert/checker/dune` |
| **Wave 0** | `proto-oracle` | `share` | `proto/dualcert/oracle/*`, `proto/dualcert/bench/*`, `proto/dualcert/reports/*` |
| **Wave 1** | `rocq-q-linear` | `share` | `dual-cert-verified/docker/Dockerfile.rocq`, `dual-cert-verified/rocq/{dune,dune-project,DualCertQ.v,DualCertLinear.v}` |
| **Wave 1** | `rocq-quad-opt` | `share` (spawned only on Full GO) | `dual-cert-verified/rocq/DualCertQuad.v` |
| **Wave 1** | `rocq-c99-apron` | `share` | `dual-cert-verified/rocq/{DualCertC99Guard.v,DualCertApronBridge.v}` |
| **Wave 1** | `rocq-api-neg` | `share` | `dual-cert-verified/rocq/{NegativeWitnesses.v,DualCertApi.v}` |
| **Wave 2** | `extractor` | `share` | `dual-cert-verified/rocq/{Extract.v,verify.sh,zarith_shim.ml,extracted/*}` |
| **Wave 2** | `diff-oracle` | `share` | `dual-cert-verified/diff/*`, `dual-cert-verified/tests/*`, `dual-cert-verified/{README.md,TCB_AUDIT.md}` |
| **Wave 3** | `plugin-integrator` | `share` | `dropin-integration/eva_plugins/verified_dualcert/*` |
| **Wave 3** | `coordinator` | `inherit` (`main` + `../frama-c-verified`) | `ledger/*`, root `README.md` (via `render_docs.py`), `../frama-c-verified` sync |

### 4.3 Ready-to-Use Swarm Worker Briefs

- **`@researcher` (Wave 0, `workspace: "inherit"`):**
  > Inspect [`../octagons-verified/rocq/OctTransfer.v`](../octagons-verified/rocq/OctTransfer.v), [`../apron-glue-verified/rocq/ApronDomain.v`](../apron-glue-verified/rocq/ApronDomain.v), and `plugins/eva/src/domains/apron/` inside `framac-dropin-src:local`. Post a memo specifying: (1) whether `apron` / `PPLite` is installed in `framac-dropin-src:local` or `framac-realworld-corpus:local`, (2) the exact sparse representation of relational constraints and box bounds exposed by `verified-octagon` and `apron_domain.ml`, and (3) how Eva invokes relational assignment/guard/inclusion queries. Done when posted.

- **`@proto-checker` (Wave 0, `workspace: "share"`):**
  > Implement `proto/dualcert/checker/` in pure OCaml + `Zarith.Q`: (1) C99 intermediate overflow-freedom pre-checker over `Ival` bounds, (2) sparse box-peeled Linear Farkas checker ($\lambda \ge 0$, exact `Q` feasibility including unbounded-coordinate equality checks, `Q.floor` bound extraction, plus polyhedral inclusion check), and (3) toggleable quadratic 1D/2D box-splitting checker. Include a 10-case adversarial unit test confirming forged/rounded witnesses are rejected. Done when compiling and passing offline inside `framac-dropin-src:local`.

- **`@proto-oracle` (Wave 0, `workspace: "share"`):**
  > Build the untrusted pure-OCaml sparse witness generator (small-pack dual simplex / coordinate ascent over variable packs $\le 16$, plus Apron linear-constraint dual extraction if Apron is present in the image) and run the offline benchmark across S1 (relational Eva/Apron ptests), S2 (NLA-Digbench C99 slice with overflow guards ON), and S3 (6 numeric targets from [`../realworld-benchmark/corpus_manifest.json`](../realworld-benchmark/corpus_manifest.json)). Measure Linear-Only vs. Linear+Quadratic proved-alarm delta, overflow-guard rejection rate, acceptance rate, and checking latency (`us`/check). Write `proto/dualcert/reports/phase0_dualcert_report.json` and post the Go/Narrow/No-Go summary.

- **`@rocq-q-linear` (Wave 1, `workspace: "share"`, launched only after GO or NARROW):**
  > Create `dual-cert-verified/docker/Dockerfile.rocq` (thin `FROM ${TRACK_B_BASE}` shim) and formalize `DualCertQ.v` and `DualCertLinear.v`. Prove `check_farkas_bound_sound` and `check_poly_inclusion_sound` with zero `Admitted` and zero custom axioms using `.\tools\rocq_dev.ps1` (90s timeout guard). Keep each file under 1,200 LoC. Done when both `.vo` files compile cleanly.

- **`@rocq-quad-opt` (Wave 1, `workspace: "share"`, launched only on Full GO):**
  > Formalize `DualCertQuad.v` over `DualCertQ.v`: exact `Q` 1D quadratic (convex/concave) and 2D bilinear box minimizations + coefficient splitting relaxation proof `check_quad_split_sound`. Done when `DualCertQuad.vo` compiles with zero `Admitted`.

- **`@rocq-c99-apron` (Wave 1, `workspace: "share"`):**
  > Formalize `DualCertC99Guard.v` (overflow-free expression/block guard + CompCert `3.18` `Integers`/`Cop`/`Clight` bridge) and `DualCertApronBridge.v` (certified `ApronManager` wrapper over [`../apron-glue-verified/rocq/ApronDomain.v`](../apron-glue-verified/rocq/ApronDomain.v) with fail-closed `BoxManager` fallback). Done when both `.vo` files compile cleanly.

- **`@rocq-api-neg` (Wave 1, `workspace: "share"`):**
  > Formalize `NegativeWitnesses.v` (at least 4 `refute_buggy_*` / `fixed_*` pairs: FP rounding unsoundness in $L(\theta)$, unguarded C99 signed overflow block flattening, negative dual multiplier forgery, and dropped unbounded-variable equality guard) and `DualCertApi.v` (`api_dc_*` facade). Done when both `.vo` files compile and pass `Print Assumptions`.

- **`@extractor` & `@diff-oracle` (Wave 2, parallel `workspace: "share"`):**
  > `@extractor`: Author `Extract.v` (`Print Assumptions` + Zarith directives, auditing every new realization with `python tools/ledger/realization_probe.py`), `verify.sh`, and run offline (`--network=none`). Ensure `0` `Obj.magic`/`assert false`/`==`/mutable refs.
  > `@diff-oracle`: Build `diff/` (4-way `gcc`/`clang` C99 oracle + randomized valid/forged certificate adversarial tests verifying zero false accepts and zero soundness misses) and `tests/test_dual_cert_verified.py` (`pytest`, `ruff`, `mypy`, LF clean).

- **`@plugin-integrator` (Wave 3, `workspace: "share"`):**
  > Wire `dual_cert_core_rocq` into `dropin-integration/eva_plugins/verified_dualcert/` (coupling the untrusted OCaml witness generator to the verified checker with fail-closed fallback), validate offline inside `framac-dropin-src:local`, and measure overhead on S1 + S3.

---

## 5. Mandatory Verification and Merge Gates (Post-Wave 3)

1. `dual-cert-verified/rocq/verify.sh` passes offline (`0` `Admitted`, `0` custom axioms, `0` extraction hygiene violations).
2. `python tools/ledger/check_extraction.py` passes (and if `DualCertQ.v` adds any new Stdlib/Zarith extraction realization, `python tools/ledger/realization_probe.py --image <Track B image>` is run offline and refreshed `ledger/extraction_probe.json` is committed).
3. `python tools/ledger/replay_stage.py --record dual-cert-verified` and `--diff --record` pass offline; stage registered in `ledger/stages.toml` and `ledger/scope.toml`.
4. `../frama-c-verified` synchronization per [`../AGENTS.md`](../AGENTS.md) Section 6 (`sync_from_verification.py`, `audit_manifest.py`, offline `dune build @install` + `run_fork_assessment.py --ptests`, `render_readme.py --check`, `wiring_audit.py fork`, `coverage_run.py` + `live_coverage.py --import`).
5. `python tools/ledger/ratchet.py --check --base-ref origin/main`, `build_ledger.py`, `render_docs.py --check`, and full host `pytest` / `ruff` / `mypy` pass cleanly.

---

## 6. Phase 0 Benchmark Record and No-Go Decision (2026-12-16)

An offline Phase 0 prototype (`proto_checker` in exact `Zarith.Q` + `proto_oracle` over `ocplib-simplex 0.5.1` + Frama-C Eva plugin `proto-dualcert`) was executed on `framac-dropin-src:local` and `framac-realworld-corpus:local` (`--network=none`) against baseline `cvalue,verified-octagon,verified-gauges`.

### Observed Results

| Slice | Baseline Alarms | Linear-Only Delta | Linear+Quad Delta over Linear | Wall-Time Multiplier (Linear) | Checker Mean Latency |
| :--- | ---: | :--- | :--- | ---: | ---: |
| **S1: 90 Frama-C relational tests** | `490` | `-21` (`4.29%`) | `0` (`0.0%`) | `1.06x` | `0.86 us` |
| **S2: 35 NLA-Digbench C99 programs** | `113` | `-4` (`3.54%`) | `-5` (`4.59%`) | `1.05x` | `1.05 us` |
| **S3: 6 real-world C targets** (`oscs_genann`, `oscs_microstrain`, `oscs_chrony`, `oscs_papabench`, `musl_math`, `tweetnacl_crypto`) | `1,925` | `-4` (`0.21%`) | `0` (`0.0%`) | `1.22x` (`1.80x` max on `oscs_chrony`) | `1.08 us` |
| **Combined (S1 + S2 + S3)** | `2,528` | `-29` (`1.15%`) | `-5` (`0.20%`) | `1.16x` | `1.05 us` |

- **Soundness oracle:** `0` violations across `35` C99 programs (`140` 4-way `gcc`/`clang` `-O0`/`-O2` runs). C99 overflow guards rejected `7.4%`–`13.2%` of checks across slices.
- **Apron / PPLite status:** Neither `apron` nor `PPLite` is installed in `framac-dropin-src:local` or `framac-realworld-corpus:local`. Although the simulated exact-rational simplex harness certified `93,582 / 93,582` recorded S1 linear queries at `0.44 us` mean latency (triggering the automated `NARROW-TO-LINEAR` rule), there is no shipped unverified Apron/PPLite library in `frama-c-verified` requiring certification.

### Decision

- **Quadratic splitting:** Rejected (`0` additional alarms on S1 and S3; `< 5%` even on synthetic S2).
- **Standalone Linear Farkas domain:** Rejected (`-4 / 1,925` alarms = `0.21%` on real C code for `+22%` wall time is insufficient return for a full Rocq stage).
- **Re-open condition:** Revisit Linear-Only `DualCert_core` only if `frama-c-verified` later adopts and ships real Apron or PPLite relational domains and benchmarks show substantial real-world alarm reduction from them.
- **Cleanup:** Prototype worktree `../Frama-C-Verification-proto-dualcert` and branch `proto/dualcert-bench` removed on 2026-12-16.
