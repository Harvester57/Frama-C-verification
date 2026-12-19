# Trusted Computing Base (TCB) Audit — `wp-why3-proofcheck`

This document provides an honest, explicit accounting of what trust assumptions `wp-why3-proofcheck` eliminates, what trust assumptions are bounded and measured, and what components remain in the Trusted Computing Base (TCB) of Frama-C WP verification.

## 1. Summary of Trust Reduction

| Verification Layer | Standard Frama-C WP | `wp-why3-proofcheck` Tier 1 (`108/108` bench, `202/1,789` VerKer) | `wp-why3-proofcheck` Tier 2 (`ethos 0.3.0` CPC checker, `1,542/1,789` VerKer) |
|---|---|---|---|
| `frama_c_wp/*.mlw` axioms & lemmas (`1,102` obligations) | **Trusted** (unproved axioms/lemmas; contained `#282` and `#441`) | **Eliminated** (100% realized & proved in Rocq `9.2.1`; `1,291` theorems audited) | **Eliminated** (same pre-flight verified `12` `.mlw` theories) |
| `.mlw` file drift / silent axiom injection | **Unchecked** | **Eliminated** (fail-closed SHA-256 + AST fingerprint pre-flight gate) | **Eliminated** (same pre-flight gate) |
| SMT solver soundness (Alt-Ergo / Z3 / CVC5) | **Fully trusted** (black-box `unsat` verdict) | **Eliminated (ZERO SMT trust)** — VC replayed directly in Rocq `9.2.1` kernel | **Eliminated wrt solver trust on Ethos-passed CPC proofs** — `cvc5 1.5.0` `--proof-format-mode=cpc --proof-granularity=dsl-rewrite` certificates independently verified fail-closed by `ethos 0.3.0` (`--require-proof-of-false`) with `0` `:rule trust` steps allowed + structural DAG / assumption-binding audit |
| Why3-to-SMT2 driver translation | **Trusted** | **Bypassed for proof soundness** (VC goal re-proved in Rocq); syntactic fidelity of `;; Goal "wp"` extraction remains in TCB | **Trusted** for SMT2 goal emission from Why3 task |
| Frama-C CIL / ACSL parser & WP VC generator | **Trusted** | **Remains in TCB** (C99 semantics -> ACSL -> WP weakest precondition + Qed trivial goals) | **Remains in TCB** |
| Proof kernel / checker | N/A | **Rocq `9.2.1` kernel** (+ `4` standard `Stdlib.Reals` axioms on `6` float VCs only) | **`ethos 0.3.0`** against upstream `Cpc.eo` + `CpcExpert.eo` + [smt_proof_checker.py](./smt_cert/smt_proof_checker.py) assumption-binding & scope gate |

## 2. Trust Eliminated

### 2.1 Background Why3 Theories (`12 / 12` `.mlw` Files)

All 12 `frama_c_wp/*.mlw` files (`cbits`, `cdiv`, `cfloat`, `cint`, `cmath`, `memaddr`, `membytes_be`, `membytes_le`, `memory`, `sequence`, `vlist`, `vset`) are formally realized in Rocq `9.2.1` ([rocq/](./rocq/)):
- **1,102 / 1,102** Why3 obligations (`170` axioms including `6` `algebra.AC` clones, `930` lemmas, `2` goals) proved across **1,291** audited theorems.
- **1,229** discrete theorems are strictly `Closed under the global context` (zero classical axioms, zero `Reals`).
- **62** float/math theorems depend solely on the 4 standard `Stdlib.Reals` axioms (`ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic`, `FunctionalExtensionality.functional_extensionality_dep`) over Flocq `4.2.2` (`IEEE754.BinarySingleNaN`).
- **0 `Admitted`**, **0 custom axioms**.
- Realization uncovered and eliminated a live upstream soundness defect (`#441`: unguarded `real_0_is_zero_f32`/`f64` in `cfloat.mlw`, witnessed in [CfloatNegativeWitnesses.v](./rocq/realizations_float_math/CfloatNegativeWitnesses.v)) and enforces the `#282` `membytes_{le,be}.mlw` `memcpy` fix.

### 2.2 Fail-Closed Pre-Flight `.mlw` Integrity Gate

Before certifying any benchmark, [wp_certify.py](./smt_cert/wp_certify.py) executes [mlw_sync/drift_auditor.py](./mlw_sync/drift_auditor.py) against both [mlw_manifest.json](./mlw_sync/mlw_manifest.json) (strict SHA-256 + structural fingerprint) and the Rocq realization files under [rocq/](./rocq/). Any modified constant, reverted `#282`/`#441` fix, byte-order swap, missing theorem, `Admitted`, or injected `.mlw` axiom halts the pipeline with `0` VCs accepted (verified live by `neg_injected_mlw_axiom` and [test_smt_cert.py](./tests/test_smt_cert.py)).

### 2.3 Zero-SMT-Trust Tier 1 Rocq `9.2.1` VC Replay (`108 / 108` Benchmark VCs = `100.0%`, `202 / 1,789` Real-World VerKer VCs = `11.29%`)

On the 19-benchmark suite (`266` total WP goals: `158` trivial CFG/Qed goals + `108` emitted VCs), **108 / 108 (100.0%)** of emitted VCs (including 100% of `cbits`, `cint`, `cdiv`, `cfloat`, `memaddr`/`memory`, loops, [18_showcase_ring_buffer.c](./bench/positive/18_showcase_ring_buffer.c), and [19_showcase_mem_primitives.c](./bench/positive/19_showcase_mem_primitives.c)) discharge directly inside the Rocq `9.2.1` kernel with **zero SMT solver trust**:
- [vc_to_rocq.py](./smt_cert/vc_to_rocq.py) translates the exact `;; Goal "wp"` formula (without weakening) into a Rocq `9.2.1` `.v` theorem importing precompiled `WpWhy3IntMem` and (for float/real VCs only) `WpWhy3FloatMath`. Supports `int`/`mem`/`float`/`bits`/monomorphized `memcpy\d*`/`eqmem\d*`, conservative Class 1 (`define-fun`) & acyclic Class 2 (`'def`/`_def` equation) user ACSL `P_*`/`L_*` preamble definitions (rejecting Class 3 unverified recursive/non-strict definitional equations and arbitrary user `Q_*` axioms fail-closed in Tier 1, routing recursive definitions to Tier 2), and bounded two-stage solver replay (`first [ solve [ Stage A ] | Stage B ].`).
- Abstract/uninterpreted WP symbols (`region`, `linked`, `sconst`, `binit`, `addr_le`, `addr_lt`, `addr_le_bool`, `addr_lt_bool`, `static_malloc`, `int_of_addr`, `addr_of_int`, and division-by-zero oracles `div0`, `mod0`, `cdiv0`, `cmod0`) are **universally quantified** as theorem parameters accompanied only by the exact `memaddr.mlw` axioms rather than instantiated to concrete consistency-model witnesses, preventing model-overfitting unsoundness. SMT-LIB2 `div`/`mod` uses exact Euclidean division (`EuclideanDivision.smt_ediv_safe`/`smt_emod_safe`).
- Every replayed `.v` file passes static hygiene auditing (forbidding `Admitted`, `admit`, `Axiom`, `Parameter`, `Conjecture`, `Notation`, `Ltac`, `Ltac2`, `Load`, `Declare ML Module`, `Hint`, unauthorized `Import`/`Instance`), checks syntactic target-type immutability live in Rocq via `Definition __wp_target_before : Prop` + `Lemma __wp_target_invariance` (`constr_eq` after helper blocks, exercised by `neg_shadowed_vc_target`), compiles under `coqc 9.2.1`, and passes `Print Assumptions` auditing (`102` strictly `Closed under the global context`, `6` `Stdlib.Reals`-only).

On the unfiltered 35-target real-world Linux kernel `evdenis/verker` stress suite ([verker_stress_report.json](./reports/verker_stress_report.json)), extending [vc_to_rocq.py](./smt_cert/vc_to_rocq.py) (with Class-3 recursive definitions strictly rejected fail-closed and abstract `memaddr.mlw` / Euclidean division semantics enforced) lifted Tier-1 Rocq `9.2.1` replay from the `max_vcs_per_file=20` baseline (`56 / 641` = `8.74%`) to **`202 / 1,789` (`11.29%`)** across all emitted VCs (`96` VCs conservatively inlining acyclic Class-1/2 ACSL preamble definitions, `0` Class-3 recursive assumptions, `1,494` VCs with Class-3 recursive or uninterpreted user ACSL symbols routed cleanly to Tier-2 `ethos 0.3.0`).

## 3. Tier 2 Independent CPC Proof Checking (`cvc5 1.5.0` + `ethos 0.3.0`)

When a VC uses features outside [vc_to_rocq.py](./smt_cert/vc_to_rocq.py) (for example existential string quantifiers or uninterpreted user sorts like `RingBuf`) or exceeds the bounded `coqc` timeout, Tier 2 replaces black-box SMT trust with independent CPC proof checking.

### 3.1 Why `cvc5 1.5.0` + `ethos 0.3.0` CPC (and Not `carcara` / CVC5 `1.1.2` ALF)

- **`carcara` is not installed** in the offline `framac-certc:local` container image, and CVC5 `--proof-format-mode=alethe` crashes on Skolem terms in quantified WP VCs.
- Stock Debian `cvc5 1.1.2` (kept at `/usr/bin/cvc5` for Why3 `1.8.2` prover detection) only emits legacy ALF proofs without standalone CPC checker parity and left `:rule trust` / theory-lemma steps unchecked by an independent checker.
- `framac-certc:local` pins the matching upstream Coopers/CPC release pair verified by SHA-256 at build time ([Dockerfile](../cil-clight-bridge/fc_certc/Dockerfile)):
  - **CVC5 `1.5.0`** (`/opt/cvc5-cpc/bin/cvc5`, `cvc5-Linux-x86_64-static.zip` SHA-256 `1627d6a1debbb64d1f7ae3659233d8e14e1ac53db22c1f4e5663da8972ddd6a6`) invoked with `--produce-proofs --dump-proofs --proof-format-mode=cpc --proof-granularity=dsl-rewrite --check-proofs`, plus upstream `proofs/eo/cpc/` signatures (`cvc5-1.5.0.tar.gz` SHA-256 `3a3b2de68c7600acafa5cb11af441f0055c6d338c97ac1266a48fd4e7da9b57f`) installed under `/opt/ethos/cpc/`.
  - **Ethos `0.3.0`** (`/opt/ethos/bin/ethos`, `ethos-linux-x86_64.zip` SHA-256 `b275223b2823b30117c9ad8a8080470634d48920c13d5b807f338c919242dcf8`) invoked with `--require-proof-of-false` on every unwrapped `.cpc` proof prefixed with `Cpc.eo` and `expert/CpcExpert.eo`.

### 3.2 What Tier 2 Verifies Fail-Closed

For every Tier-2 VC, [smt_proof_checker.py](./smt_cert/smt_proof_checker.py) and [wp_certify.py](./smt_cert/wp_certify.py) require ALL of the following fail-closed:
1. Strict `unsat` verdict and zero `(error ...)` solver responses.
2. **Independent `ethos 0.3.0` CPC verification (`correct`)**: every inference rule, rewrite rule, theory step, and `(assume ...)` premise typing is re-checked against upstream `Cpc.eo` + `CpcExpert.eo` under `--require-proof-of-false`. Any `incomplete` verdict (such as `:rule trust` macros), `error`, timeout, or missing `ethos` installation **fails closed** (Z3 never overrides an Ethos failure). Verified by adversarial tamper Cases 6d (corrupted inference rule -> `error`) and 6e (injected `:rule trust` -> `incomplete`) inside `neg_tampered_smt_cert`.
3. **Exact `.smt2` assumption binding & DAG hygiene**: [smt_proof_checker.py](./smt_cert/smt_proof_checker.py) verifies acyclic step order, lexical hypothesis scoping across `assume-push`/`step-pop`, final derivation of `false`, and alpha-equivalent matching of every CPC `(assume ...)` against the input `.smt2` assertions / `(@var ...)`-normalized universal `define-fun` equations (rejecting forged assumptions fail-closed).
4. Z3 `4.13.3` S-expression proof checking (`check_z3_proof`) runs as read-only cross-check telemetry (`allow_z3_fallback=False` under strict certification).

### 3.3 Measured Offline `ethos 0.3.0` Telemetry

- **19-Benchmark Cross-Check** ([wp_proofcheck_report.json](./reports/wp_proofcheck_report.json)): All 108/108 VCs already discharge in Tier-1 Rocq (`0` Tier-2 fallbacks needed). In independent cross-check across the 108 VCs, `cvc5 1.5.0` produced `104` CPC proofs: `ethos 0.3.0` passed **`98 / 104`** with **`0` uncertified `:rule trust` steps**, flagged **`6`** (`ethos_incomplete=6`, `84` `:rule trust` steps on those incomplete proofs) which were fail-closed rejected as `ethos_rejected=10` (the `6` incomplete proofs plus `4` CVC5 `1.5.0` timeouts/unknowns), while Z3 `4.13.3` passed `102 / 108` and Alt-Ergo `2.6.4` returned `Valid` on `108 / 108`.
- **Full 35-Target VerKer Stress Run (`1,789` VCs)** ([verker_stress_report.json](./reports/verker_stress_report.json), executed offline in [runner.py](./verker_stress/runner.py)):
  - **`202 / 1,789` (`11.29%`)** discharged in Tier-1 Rocq `9.2.1` (zero SMT trust, strictly Class 1/2).
  - **`1,542 / 1,789` (`86.19%`)** discharged in Tier-2 via `ethos 0.3.0` (`1,542 / 1,542` CPC proofs accepted by both `ethos` and the hardened Python assumption-binding audit with **`0` `:rule trust` steps** and **`0` `ethos_incomplete`**; `45` VCs timed out or returned non-`unsat` under `cvc5 1.5.0` -> `uncertified_vcs=45`, `0` Z3-only fallbacks accepted). Combined certified rate across all `1,789` VCs: **`1,744 / 1,789` (`97.48%`)** fail-closed without trust steps.

## 4. Components Remaining in the TCB

Even with Tier-1 Rocq `9.2.1` replay and Tier-2 `ethos 0.3.0` CPC proof checking, the following components remain in the TCB:

1. **Frama-C Kernel, CIL Front-End, and ACSL Parser**: Translating C99 source + ACSL annotations into Frama-C's typed AST and RTE guards (`-wp-rte`). (Cross-layer C99 AST-to-Clight translation and `fc-certc --wp` orchestration are audited in [../cil-clight-bridge/TCB_AUDIT.md](../cil-clight-bridge/TCB_AUDIT.md).)
2. **Frama-C WP Weakest-Precondition VC Generator & Qed Trivial Goals**: Generating Why3 proof obligations from C/ACSL and discharging trivial CFG/tautological goals inside Qed (`158 / 266` trivial goals on the 19 benchmarks even with `-wp-no-qed`, and `4,919` non-emitted goals out of `6,713` total WP goals across VerKer).
3. **Why3 Task-to-SMT2 Printer & `vc_to_rocq.py` Translator**: Extracting `;; Goal "wp"` from the Why3-emitted `.smt2` file and translating SMT-LIB2 terms + conservative Class 1/2 user `P_*`/`L_*` preamble definitions (no unverified Class 3 recursive assumptions) into Rocq `9.2.1` referencing `WpWhy3IntMem` and `WpWhy3FloatMath`. While [vc_to_rocq.py](./smt_cert/vc_to_rocq.py) is unit-tested in [test_smt_cert.py](./tests/test_smt_cert.py) and target-type-checked by Rocq `constr_eq` (`__wp_target_before`), the translator itself is Python code outside Rocq.
4. **Rocq `9.2.1` Proof Kernel & `Stdlib.Reals` Axioms (Tier 1) / `ethos 0.3.0` + `Cpc.eo` Checker & `smt_proof_checker.py` (Tier 2)**: Typechecking all `1,291` Wave 1 library theorems and all Tier-1 VC theorems (with the 4 standard `Stdlib.Reals` axioms on float VCs), and checking CPC proofs and `.smt2` assumption bindings on Tier-2 VCs.
5. **Host / Container Runtime**: OCaml `5.5.2` runtime, Linux kernel, and SHA-256 hashing utilities inside the offline `framac-certc:local` container.
