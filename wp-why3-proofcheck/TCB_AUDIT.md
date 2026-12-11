# Trusted Computing Base (TCB) Audit — `wp-why3-proofcheck`

This document provides an honest, explicit accounting of what trust assumptions `wp-why3-proofcheck` eliminates, what trust assumptions are bounded and measured, and what components remain in the Trusted Computing Base (TCB) of Frama-C WP verification.

## 1. Summary of Trust Reduction

| Verification Layer | Standard Frama-C WP | `wp-why3-proofcheck` (Tier 1: 88/108 VCs) | `wp-why3-proofcheck` (Tier 2: 20/108 VCs) |
|---|---|---|---|
| `frama_c_wp/*.mlw` axioms & lemmas (1,102 obligations) | **Trusted** (unproved axioms/lemmas; contained `#282` and `#441`) | **Eliminated** (100% realized & proved in Rocq 9.2; 1,280 theorems audited) | **Eliminated** (same pre-flight verified 12 `.mlw` theories) |
| `.mlw` file drift / silent axiom injection | **Unchecked** | **Eliminated** (fail-closed SHA-256 + AST fingerprint pre-flight gate) | **Eliminated** (same pre-flight gate) |
| SMT solver soundness (Alt-Ergo / Z3 / CVC5) | **Fully trusted** (black-box `unsat` verdict) | **Eliminated (ZERO SMT trust)** — VC replayed directly in Rocq 9.2 kernel | **Bounded** — CVC5 ALF/CPC & Z3 proof DAGs + exact assumption bindings independently checked; solver `trust`/`th-lemma` steps explicitly counted |
| Why3-to-SMT2 driver translation | **Trusted** | **Bypassed for proof soundness** (VC goal re-proved in Rocq); syntactic fidelity of `;; Goal "wp"` extraction remains in TCB | **Trusted** for SMT2 goal emission from Why3 task |
| Frama-C CIL / ACSL parser & WP VC generator | **Trusted** | **Remains in TCB** (C99 semantics -> ACSL -> WP weakest precondition) | **Remains in TCB** |
| Proof kernel | N/A | **Rocq 9.2.0 kernel** (+ 4 standard `Stdlib.Reals` axioms on 6 float VCs only) | **Python DAG checker** ([smt_proof_checker.py](./smt_cert/smt_proof_checker.py)) + solver theory/trust rules |

## 2. Trust Eliminated

### 2.1 Background Why3 Theories (`12 / 12` `.mlw` Files)

All 12 `frama_c_wp/*.mlw` files (`cbits`, `cdiv`, `cfloat`, `cint`, `cmath`, `memaddr`, `membytes_be`, `membytes_le`, `memory`, `sequence`, `vlist`, `vset`) are formally realized in Rocq 9.2 ([rocq/](./rocq/)):
- **1,102 / 1,102** Why3 obligations (170 axioms including 6 `algebra.AC` clones, 930 lemmas, 2 goals) proved across **1,280** audited theorems.
- **1,218** discrete theorems are strictly `Closed under the global context` (zero classical axioms, zero `Reals`).
- **62** float/math theorems depend solely on the 4 standard `Stdlib.Reals` axioms (`ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic`, `FunctionalExtensionality.functional_extensionality_dep`) over Flocq 4.2.2 (`IEEE754.BinarySingleNaN`).
- **0 `Admitted`**, **0 custom axioms**.
- Realization uncovered and eliminated a live upstream soundness defect (`#441`: unguarded `real_0_is_zero_f32`/`f64` in `cfloat.mlw`, witnessed in [CfloatNegativeWitnesses.v](./rocq/realizations_float_math/CfloatNegativeWitnesses.v)) and enforces the `#282` `membytes_{le,be}.mlw` `memcpy` fix.

### 2.2 Fail-Closed Pre-Flight `.mlw` Integrity Gate

Before certifying any benchmark, [wp_certify.py](./smt_cert/wp_certify.py) executes [mlw_sync/drift_auditor.py](./mlw_sync/drift_auditor.py) against both [mlw_manifest.json](./mlw_sync/mlw_manifest.json) (strict SHA-256 + structural fingerprint) and the Rocq realization files under [rocq/](./rocq/). Any modified constant, reverted `#282`/`#441` fix, byte-order swap, missing theorem, `Admitted`, or injected `.mlw` axiom halts the pipeline with `0` VCs accepted (verified live by `neg_injected_mlw_axiom` and [test_smt_cert.py](./tests/test_smt_cert.py)).

### 2.3 Zero-SMT-Trust Tier 1 Rocq 9.2 VC Replay (`88 / 108` VCs, `81.48%`)

For 88 of the 108 emitted VCs (including 100% of `cbits`, 100% of `cfloat`, 100% of `memaddr`/`memory`, and 27/27 VCs of [18_showcase_ring_buffer.c](./bench/positive/18_showcase_ring_buffer.c)), no SMT solver verdict is trusted at all:
- [vc_to_rocq.py](./smt_cert/vc_to_rocq.py) translates the exact `;; Goal "wp"` formula (without weakening) into a Rocq 9.2 `.v` theorem importing precompiled `WpWhy3IntMem` and (for float/real VCs only) `WpWhy3FloatMath`.
- Uninterpreted WP symbols (`region`, `linked`, `sconst`, `binit`) are **universally quantified** as theorem parameters rather than instantiated to concrete consistency-model constants (e.g., `region := fun _ => 0`), preventing model-overfitting unsoundness.
- Every replayed `.v` file passes static hygiene auditing (zero `Admitted`/`admit`/`Axiom`/`Parameter`/`Abort`), compiles under `coqc` 9.2.0, and passes `Print Assumptions` auditing (`82` strictly `Closed under the global context`, `6` `Stdlib.Reals`-only).

## 3. Bounded Trust on Tier 2 SMT-Proof-Checked VCs (`20 / 108` VCs, `18.52%`)

Twenty complex VCs (non-linear division/modulo with memory updates and quantified loop invariants across `03_midpoint_no_overflow`, `05_div_mod_bounds`, `06_avg_floor_div`, `16_array_max_loop`, `17_array_fill_loop`, and `19_showcase_mem_primitives`) did not close automatically in Tier 1 Rocq replay and are certified under Tier 2.

### 3.1 Why ALF/CPC + Z3 Proof-DAG Checking (Not `carcara` / Alethe)

- **`carcara` is not installed** in the offline `framac-certc:local` container image.
- **CVC5 1.1.2 `--proof-format-mode=alethe` crashes on Skolem terms** when dumping proofs for quantified Frama-C WP VCs.
- Consequently, Tier 2 uses **CVC5 1.1.2** with `--produce-proofs --dump-proofs --proof-format-mode=alf --check-proofs` (internal self-check + AletheLF/CPC certificate dump) paired with **Z3 4.13.3** `(set-option :produce-proofs true)` + `(get-proof)` S-expression proof trees, plus **Alt-Ergo 2.6.4** cross-agreement.

### 3.2 What `smt_proof_checker.py` Verifies vs. What It Still Trusts

For every Tier-2 certificate, [smt_proof_checker.py](./smt_cert/smt_proof_checker.py) verifies fail-closed:
1. Strict `unsat` verdict and absence of solver `(error ...)` responses.
2. Acyclic, well-formed proof DAG (no forward/dangling premise IDs, no malformed steps, no unknown proof rules).
3. Sound natural-deduction hypothesis scoping (`assume-push`/`step-pop` in CVC5 ALF; `hypothesis`/`lemma` in Z3) proving zero local hypotheses leak into the root `false` derivation.
4. **Exact assumption binding**: every top-level `(assume ...)` in CVC5 ALF and every `(asserted ...)` leaf in Z3 matches an assertion or `define-fun` from the input `.smt2` file under alpha-canonicalization, `let` expansion, bitvector literal normalization (`#b...` <-> `(_ bvN W)`), and curried-implication normalization. Forged assumptions are rejected fail-closed (`neg_tampered_smt_cert`).
5. Explicit derivation of `false` at the final step in the empty assumption scope.

**Explicitly bounded residual trust on Tier-2 VCs**:
- [smt_proof_checker.py](./smt_cert/smt_proof_checker.py) checks DAG structure, scope discipline, assumption binding, and rule classification, but does **not** re-check the algebraic validity of individual SMT theory lemmas or CVC5 `:rule trust` macro steps (`MACRO_SR_PRED_TRANSFORM`, `MACRO_RESOLUTION_TRUST`, `MACRO_ARITH_SCALE_SUM_UB`, Z3 `(_ th-lemma arith ...)`).
- Across all 108 cross-checked VCs in [wp_proofcheck_report.json](./reports/wp_proofcheck_report.json), those steps are measured transparently rather than hidden:
  - CVC5 ALF/CPC (`98/108` passed): `7,258` syntactic steps, `333` theory steps, `2,806` labeled solver `:rule trust` steps.
  - Z3 S-expr (`102/108` passed): `5,808` syntactic steps, `2,262` rewrite/quantifier steps, `678` `th-lemma` steps.
- Of the 20 VCs relying on Tier 2 for certification, **16 / 20** are independently certified by **both** CVC5 ALF/CPC and Z3 S-expr proof checkers, **1 / 20** by CVC5 ALF/CPC, and **3 / 20** by Z3 S-expr, with Alt-Ergo 2.6.4 agreeing `Valid` on all 20.
- Full elimination of Tier-2 theory-lemma trust would require either installing an independent ALF/CPC checker (e.g., `ethos`) or extending the Tier-1 Rocq 9.2 tactic engine (or `SMTCoq` / `Verit` / `Carcara` replay) to close quantified loop and division VCs inside the Rocq kernel.

## 4. Components Remaining in the TCB

Even for Tier-1 Rocq-replayed VCs (zero SMT trust), the following components remain part of the TCB:

1. **Frama-C Kernel, CIL Front-End, and ACSL Parser**: Translating C99 source + ACSL annotations into Frama-C's typed AST and RTE guards (`-wp-rte`). (Cross-layer C99 AST-to-Clight translation is separately audited in [cil-clight-bridge/](../cil-clight-bridge/).)
2. **Frama-C WP Weakest-Precondition VC Generator & Qed Trivial Goals**: Generating the Why3 proof obligations from the C AST and discharging trivial CFG/tautological `Prove: true` goals (`158` trivial goals out of `266` total WP goals across the 19 benchmarks, even with `-wp-no-qed`).
3. **Why3 Task-to-SMT2 Printer & `vc_to_rocq.py` Translator**: Extracting `;; Goal "wp"` from the Why3-emitted `.smt2` file and translating SMT-LIB2 syntax into Rocq 9.2 terms referencing `WpWhy3IntMem` and `WpWhy3FloatMath`. While [vc_to_rocq.py](./smt_cert/vc_to_rocq.py) is small (~650 LOC of translation logic), strictly typed, and unit-tested in [test_smt_cert.py](./tests/test_smt_cert.py), it is not itself formally verified in Rocq.
4. **Rocq 9.2.0 Proof Kernel & `Stdlib.Reals` Axioms**: Typechecking all 1,280 Wave 1 library theorems and all 88 Tier-1 VC theorems, plus the 4 standard `Stdlib.Reals` axioms on the 6 float VCs that use Flocq `B2R`.
5. **Host / Container Runtime**: OCaml 5.5.2 runtime, Linux kernel, and SHA-256 hashing utilities inside the offline `framac-certc:local` container.
