# Post-Freeze Blueprint: Proof-Checked WP / Why3 Solver and Tactical Selector

> **Status: Post-freeze design blueprint only.** Deferred under the Alignment Freeze recorded in [`../AGENTS.md`](../AGENTS.md) Section 7 and [`./ALIGNMENT_PLAN.md`](./ALIGNMENT_PLAN.md). No changes to [`../wp-why3-proofcheck/`](../wp-why3-proofcheck/README.md), `wp-*-verified/`, or case studies are made under this document until the Alignment Freeze is lifted.

## 1. Why Heurix's Pipeline Generalizes Even Better to Frama-C/WP

Adapting Heurix's 4-stage architecture (differential labeling, structural feature extraction, lightweight classifier, analyzer proxy) to **Frama-C/WP** and [`../wp-why3-proofcheck/`](../wp-why3-proofcheck/README.md) avoids every methodological pitfall identified in Heurix's Eva evaluation:

1. **Exact ground truth (no noisy proxy):** Each WP verification condition (VC) yields an exact binary outcome (`Proved` vs `Timeout`/`Unknown`) and an exact discharge wall time (`wall_ms`), with zero coverage-drop ambiguity.
2. **Absolute zero-TCB guarantee:** Unlike black-box SMT portfolios, [`../wp-why3-proofcheck/smt_cert/wp_certify.py`](../wp-why3-proofcheck/smt_cert/wp_certify.py) enforces a fail-closed Wave 1 `mlw_sync` SHA-256 pre-flight gate over the 12 realized `frama_c_wp/*.mlw` theories, followed by either **Tier 1 direct Rocq 9.2 kernel replay** (`vc_to_rocq.py`, checking `__wp_target_invariance`, zero `Admitted`, clean `Print Assumptions`) or **Tier 2 independent proof-DAG checking** (`smt_proof_checker.py` for CVC5 ALF/CPC and Z3 proof certificates). A mispredicted solver or tactical schedule can never produce an uncertified `Valid` result.
3. **Zero external parser overhead:** Every emitted WP VC is already an exact `.smt2` S-expression parsed in pure Python by [`../wp-why3-proofcheck/smt_cert/sexpr.py`](../wp-why3-proofcheck/smt_cert/sexpr.py), avoiding external tools like Joern.

```mermaid
flowchart LR
    VC["Emitted WP VC (.smt2)<br/>(post mlw_sync SHA-256 gate)"] --> S["sexpr.py AST<br/>Feature Extractor"]
    S --> Sel["Untrusted Strategy Selector<br/>(Ranked Schedule + Timeouts)"]
    Sel -->|"1st choice"| T1["Tier 1: Rocq 9.2 Replay<br/>(lia / nia / bv / flocq tactic script)"]
    Sel -->|"fallback / parallel"| T2["Tier 2: Proof-Producing SMT<br/>(CVC5 ALF / Z3 S-expr +<br/>smt_proof_checker.py)"]
    T1 --> Gate["Fail-Closed Certification<br/>(Kernel + Assumptions / Proof DAG)"]
    T2 --> Gate
```

## 2. Decision Space (Target Actions)

Rather than running every Tier 1 tactic script and every Tier 2 proof-producing SMT backend sequentially with uniform `10s` timeouts (see `CertificationConfig` in [`../wp-why3-proofcheck/smt_cert/wp_certify.py`](../wp-why3-proofcheck/smt_cert/wp_certify.py)), the selector predicts an ordered **strategy schedule** `[(backend, tactic_or_flags, budget_ms), ...]` per VC:

| Strategy Family | Concrete Action | Typical Strength |
| :--- | :--- | :--- |
| **Tier 1 Rocq (Zero SMT Trust)** | `rocq_lia` (`intros; lia`) | Linear integer bounds, loop invariants, `cint`, `memaddr` separation |
| **Tier 1 Rocq (Zero SMT Trust)** | `rocq_cdiv_nia` (`cdiv` lemmas + `nia`) | Division, modulo, non-linear bounds (`05_div_mod_bounds.c`, `06_avg_floor_div.c`) |
| **Tier 1 Rocq (Zero SMT Trust)** | `rocq_cbits` (`cbits` realization + `Z.testbit`/bitwise automation) | Bitmasks, alignment, cryptographic shifts (`cbits.mlw`, AES/P-384 lemmas) |
| **Tier 1 Rocq (Zero SMT Trust)** | `rocq_flocq` (`WpWhy3FloatMath` + Flocq bounds) | IEEE-754 `cfloat` / `cmath` VCs (`10_float_clamp_finite.c`..`12_pid_output_clamp.c`) |
| **Tier 1 Rocq (Zero SMT Trust)** | `rocq_mem` (`WpWhy3IntMem` frame/disjointness automation) | Pointer separation, struct field framing, `membytes_le`/`membytes_be` |
| **Tier 2 Proof-Checked SMT** | `cvc5_alf` (`--produce-proofs --proof-format-mode=alf`) | Complex quantified or mixed bitvector/array VCs where Tier 1 exceeds fast budget |
| **Tier 2 Proof-Checked SMT** | `z3_proof` (`(set-option :produce-proofs true)`) | Complementary SMT theory strengths when CVC5 ALF hits trust steps or timeout |
| **WP Pre-Splitting** | `-wp-split` / `-wp-auto` / `-wp-model Typed` vs `Typed+ref` | Program- or function-level configuration before VC emission |

## 3. Four-Stage Architecture (Grounded in `wp-why3-proofcheck`)

### 3.1 Stage 1: Exact Cost-Aware Differential Labeling
- **Corpus:** Combine the 19 positive benchmarks in `wp-why3-proofcheck/bench/positive/`, the verified cryptographic VCs from [`aes128-case-study`](https://github.com/Harvester57/Frama-C-case-studies/blob/main/aes128-case-study/README.md) and [`p384-case-study`](https://github.com/Harvester57/Frama-C-case-studies/blob/main/p384-case-study/README.md) (in [Harvester57/Frama-C-case-studies](https://github.com/Harvester57/Frama-C-case-studies)), and external stress benchmarks via [`../wp-why3-proofcheck/smt_cert/external_stress.py`](../wp-why3-proofcheck/smt_cert/external_stress.py) (`verker`, `svcomp`, run strictly offline inside `framac-certc:local`).
- **Label record per VC `v` and strategy `s`:**
  - `certified: bool` (must pass full Rocq kernel / `smt_proof_checker.py` validation — unverified `unsat` without a valid proof certificate is labeled `False`),
  - `tier: 1 | 2` (Tier 1 Rocq preferred over Tier 2 SMT on ties to minimize trust assumptions),
  - `wall_ms: float`,
  - `assumptions_class: closed | stdlib_reals | smt_cert`.
- **Objective:** Rank strategies by lexicographic preference `(tier_penalty, wall_ms)` among certified discharges, yielding exact per-VC ranking labels and optimal timeout budgets (no greedy approximation needed when `|S| <= 8`).

### 3.2 Stage 2: Native `sexpr.py` Feature Extraction
Extracts deterministic structural features directly from the parsed SMT2 AST in [`../wp-why3-proofcheck/smt_cert/sexpr.py`](../wp-why3-proofcheck/smt_cert/sexpr.py) in `<1ms` per VC:
- **Size & shape:** Total AST nodes, max nesting depth, number of assertions, goal term size, quantifier counts (`forall`/`exists`), `let`-binding depth, `ite` count.
- **Theory signature counts (mapped to the 12 realized `.mlw` files):**
  - `cint` / `cdiv` (`div`, `mod`, `to_uint*`, `to_sint*`, `is_uint*`, `is_sint*`),
  - `cbits` (`land`, `lor`, `lxor`, `lsl`, `lsr`, `bit_testb`),
  - `cfloat` / `cmath` (`is_finite_f32`, `is_finite_f64`, `of_f32`, `of_f64`, `add_f*`, `mul_f*`),
  - `memaddr` / `memory` / `membytes_*` (`shift`, `separated`, `region`, `havoc`, `memcpy`, `select`, `store`),
  - `sequence` / `vlist` / `vset` symbols.
- **Non-linearity indicators:** Variable-by-variable multiplication count, nested division/modulo, mixed integer-real coercions.

### 3.3 Stage 3: Lightweight Pure-Python Selector
- Trains a compact deterministic decision tree / linear ranker (exportable to pure Python/JSON weights with zero runtime ML library dependencies, preserving `pyproject.toml`'s zero-runtime-dependency discipline).
- Supports explicit policy knob `--prefer-tier1` (always attempts top-ranked Tier 1 Rocq tactic within a short budget before invoking Tier 2 SMT proof checkers, preserving our zero-SMT-trust default while accelerating hard external VCs from `verker`/`svcomp`).

### 3.4 Stage 4: Integration Point in `wp_certify.py`
- Adds an optional `StrategySelector` hook to `CertificationConfig` in [`../wp-why3-proofcheck/smt_cert/wp_certify.py`](../wp-why3-proofcheck/smt_cert/wp_certify.py) (default `None` to keep deterministic static scheduling as the reference baseline).
- Records `predicted_schedule`, `winning_strategy`, `selector_overhead_ms`, and `fallback_count` in the certification JSON report alongside existing cryptographic bindings.

## 4. Mandatory Evaluation and Exit Gates (Post-Freeze)

1. **Zero-TCB invariant preserved:** All adversarial negative cases in `wp-why3-proofcheck/bench/negative/` (currently 8/8 rejected) continue to fail closed under every selector policy.
2. **Tier-1 rate preserved or improved:** Zero regression in Tier 1 direct Rocq 9.2 discharge rate across `bench/positive/`, `aes128-case-study`, and `p384-case-study`.
3. **Measured end-to-end speedup:** On `external_stress.py` (`verker` / `svcomp`) and large case studies (`p384-case-study`), total certification wall time (including `sexpr.py` feature extraction and prediction) improves measurably over fixed sequential scheduling, evaluated under strict cross-file train/test splits.
4. **Zero new runtime dependencies:** Inference runs in stdlib-only Python inside offline `framac-certc:local` (`--network=none`).
