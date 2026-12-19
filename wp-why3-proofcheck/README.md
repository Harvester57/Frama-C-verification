# Proof-Checked Frama-C WP / Why3 Verification (`wp-why3-proofcheck`)

Offline, fail-closed certification of Frama-C WP verification conditions (VCs) and the complete 12-file `frama_c_wp` Why3 theory library (`plugins/wp/share/why3/frama_c_wp/*.mlw`) on Unified Track B (**Rocq 9.2.1**, **Flocq 4.2.2**, **CompCert 3.18**, **Why3 1.8.2**, **CVC5 1.1.2 / 1.5.0 CPC**, **Ethos 0.3.0**, **Z3 4.13.3**, **Alt-Ergo 2.6.4**).

## Overview

Standard Frama-C WP verification trusts three unverified components:
1. The 12 `frama_c_wp/*.mlw` Why3 background theories containing 170 axioms (including 6 `algebra.AC` clones), 930 lemmas, and 2 goals (1,102 obligations total).
2. Consistency between the `.mlw` theories loaded by Frama-C WP at runtime and their formal proofs (preventing silent drift or unverified axiom injection).
3. Black-box `Valid` / `unsat` verdicts returned by external SMT solvers (Alt-Ergo, Z3, CVC5).

`wp-why3-proofcheck` replaces blind trust across all three layers with a verified two-wave architecture:
- **Wave 1 — Theory Realization & Fail-Closed Drift Gate** ([mlw_sync/](./mlw_sync/), [rocq/](./rocq/)):
  - Proves 100% (12/12 `.mlw` files, 1,102/1,102 Why3 obligations) in Rocq 9.2 across 1,291 individually audited theorems (1,229 strictly `Closed under the global context` — 1,224 in [WpWhy3IntMem](./rocq/realizations_int_mem/) and 5 in [WpWhy3FloatMath](./rocq/realizations_float_math/) — and 62 `Stdlib.Reals`-only in [WpWhy3FloatMath](./rocq/realizations_float_math/) over Flocq 4.2.2), with zero `Admitted` and zero custom axioms ([rocq_report.json](./rocq/rocq_report.json)).
  - Enforces a fail-closed structural and SHA-256 pre-flight auditor ([drift_auditor.py](./mlw_sync/drift_auditor.py)) against [mlw_manifest.json](./mlw_sync/mlw_manifest.json) and the Rocq realizations before any VC is accepted.
- **Wave 2 — Two-Tier Proof-Checked WP VC Certification** ([smt_cert/](./smt_cert/), [bench/](./bench/), [reports/wp_proofcheck_report.json](./reports/wp_proofcheck_report.json)):
  - **Pre-flight Gate**: Audits the active `.mlw` directory against the canonical manifest and Rocq realizations; fails closed immediately with 0 VCs accepted if any drift or custom axiom is present.
  - **Tier 1 — Direct Rocq 9.2 VC Replay (Primary, zero SMT trust)**: Translates emitted WP VCs ([vc_to_rocq.py](./smt_cert/vc_to_rocq.py)) into self-contained Rocq 9.2 `.v` proof obligations importing precompiled `WpWhy3IntMem` and `WpWhy3FloatMath`, discharges them inside the Rocq `9.2.1` kernel, enforces syntactic `constr_eq` target-type invariance (`__wp_target_before` / `__wp_target_invariance`), and audits every VC for zero `Admitted` and clean `Print Assumptions`.
  - **Tier 2 — Independent Ethos `0.3.0` CPC Proof Checking (Secondary & Cross-Check)**: Runs **CVC5 `1.5.0`** (`--produce-proofs --dump-proofs --proof-format-mode=cpc --proof-granularity=dsl-rewrite --check-proofs`) verified independently by **Ethos `0.3.0`** (`--require-proof-of-false` against `Cpc.eo` + `CpcExpert.eo`, rejecting any `incomplete` / `:rule trust` proof fail-closed), paired with [smt_proof_checker.py](./smt_cert/smt_proof_checker.py) assumption-binding & scope checks plus **Z3 `4.13.3`** and **Alt-Ergo `2.6.4`** cross-check telemetry.
- **Wire-In to `fc-certc --wp`** ([fc_certc.py](../cil-clight-bridge/fc_certc/fc_certc.py)): Replaces `fc-certc --wp` raw Alt-Ergo trust with fail-closed pre-flight `.mlw` gating and Tier-1 Rocq + Tier-2 Ethos certification across all emitted VCs before binary emission.

## Realized `frama_c_wp` Why3 Theories (12 / 12, 100%)

All 12 canonical `.mlw` files live in [mlw_sync/canonical_mlw/](./mlw_sync/canonical_mlw/) (directory SHA-256: `3c35124c6d2c150a943dac8abfbd9641118f3ef210129187ae16c8f9494cd2cf`) and are injected into Frama-C WP via `-wp-share` during offline certification:

| `.mlw` Theory | Rocq 9.2 Realization | Axioms | Lemmas | Goals | Obligations | Assumption Class |
|---|---|---:|---:|---:|---:|---|
| [cbits.mlw](./mlw_sync/canonical_mlw/cbits.mlw) | [CbitsRealization.v](./rocq/realizations_int_mem/CbitsRealization.v) | 125 | 36 | 0 | 161 | `closed` |
| [cdiv.mlw](./mlw_sync/canonical_mlw/cdiv.mlw) | [CdivRealization.v](./rocq/realizations_int_mem/CdivRealization.v) | 0 | 5 | 0 | 5 | `closed` |
| [cfloat.mlw](./mlw_sync/canonical_mlw/cfloat.mlw) | [CfloatRealization.v](./rocq/realizations_float_math/CfloatRealization.v) | 18 | 2 | 0 | 20 | `stdlib_reals` |
| [cint.mlw](./mlw_sync/canonical_mlw/cint.mlw) | [CintRealization.v](./rocq/realizations_int_mem/CintRealization.v) | 0 | 37 | 0 | 37 | `closed` |
| [cmath.mlw](./mlw_sync/canonical_mlw/cmath.mlw) | [CmathRealization.v](./rocq/realizations_float_math/CmathRealization.v) | 12 | 19 | 0 | 31 | `stdlib_reals` |
| [memaddr.mlw](./mlw_sync/canonical_mlw/memaddr.mlw) | [MemAddrRealization.v](./rocq/realizations_int_mem/MemAddrRealization.v) | 8 | 8 | 0 | 16 | `closed` |
| [membytes_be.mlw](./mlw_sync/canonical_mlw/membytes_be.mlw) | [MemBytesBERealization.v](./rocq/realizations_int_mem/MemBytesBERealization.v) | 0 | 390 | 0 | 390 | `closed` |
| [membytes_le.mlw](./mlw_sync/canonical_mlw/membytes_le.mlw) | [MemBytesLERealization.v](./rocq/realizations_int_mem/MemBytesLERealization.v) | 0 | 390 | 0 | 390 | `closed` |
| [memory.mlw](./mlw_sync/canonical_mlw/memory.mlw) | [MemoryRealization.v](./rocq/realizations_int_mem/MemoryRealization.v) | 0 | 5 | 0 | 5 | `closed` |
| [sequence.mlw](./mlw_sync/canonical_mlw/sequence.mlw) | [SequenceRealization.v](./rocq/realizations_int_mem/SequenceRealization.v) | 0 | 4 | 2 | 6 | `closed` |
| [vlist.mlw](./mlw_sync/canonical_mlw/vlist.mlw) | [VlistRealization.v](./rocq/realizations_int_mem/VlistRealization.v) | 7 | 34 | 0 | 41 | `closed` |
| [vset.mlw](./mlw_sync/canonical_mlw/vset.mlw) | [VsetRealization.v](./rocq/realizations_int_mem/VsetRealization.v) | 0 | 0 | 0 | 0 | `closed` |
| **Total** | **12 realizations (1,291 audited theorems)** | **170** | **930** | **2** | **1,102** | **0 Admitted, 0 custom axioms** |

## Confirmed Soundness Defects Addressed (`#282` and `#441`)

1. **Issue `#282` (`membytes_le.mlw` / `membytes_be.mlw`)**: Upstream `membytesgen.ml` generated `to_seq msrc[psrc.base] psrc.offset size` instead of `psrc.offset + size` in `memcpy`. Canonical snapshots in [mlw_sync/canonical_mlw/](./mlw_sync/canonical_mlw/) carry the regenerated 104,041 B fixed theories and are structurally locked by [mlw_manifest.json](./mlw_sync/mlw_manifest.json).
2. **Issue `#441` (`cfloat.mlw`, lines 115-116)**: Unproved Why3 lemmas `real_0_is_zero_f32` and `real_0_is_zero_f64` omitted `is_finite_f32` / `is_finite_f64` guards, allowing Frama-C WP to derive `(real)NaN != 0.0` and `(real)(+/-inf) != 0.0` (contradicting Flocq's `B2R`, where `B2R NaN = B2R (+/-inf) = 0`, proved in [CfloatNegativeWitnesses.v](./rocq/realizations_float_math/CfloatNegativeWitnesses.v)). Our canonical [cfloat.mlw](./mlw_sync/canonical_mlw/cfloat.mlw) adds the `is_finite` guards and is live-tested by [neg_float_nan_unsound.c](./bench/negative/neg_float_nan_unsound.c).

## Live Offline Certification Results (`framac-certc:local`, `--network=none`)

All metrics below are directly measured by running [run_wp_proofcheck.sh](./smt_cert/run_wp_proofcheck.sh) offline inside `framac-certc:local` and persisted in [wp_proofcheck_report.json](./reports/wp_proofcheck_report.json):

- **Pre-flight `.mlw` Gate**: `PASSED` (12/12 files, 0 manifest errors, 0 Rocq realization errors)
- **Wave 1 Rocq library precompile**: `26.124 s` (`WpWhy3IntMem` + `WpWhy3FloatMath`)
- **Total offline pipeline runtime**: `311.225 s`
- **Benchmarks certified**: **19 / 19 (100.0%)**
- **Emitted non-trivial WP VCs**: **108 / 108 certified (100.0%)**, `0` uncertified (plus 158 trivial CFG/Qed goals across 266 total WP goals)
  - **Tier 1 — Direct Rocq `9.2.1` Replay (zero SMT trust)**: **108 / 108 (100.0%)** (`102` strictly `Closed under the global context`, `6` `Stdlib.Reals`-only; `0` `Admitted`, `0` unexpected axioms, every VC kernel-checked for syntactic `constr_eq` target-type invariance via `__wp_target_before` / `__wp_target_invariance`)
  - **Tier 2 — Independent Ethos CPC Fallback**: **0 / 108 (0.0%)** (all 108 VCs discharged directly in Tier 1; Tier 2 still runs across all 108 VCs as an independent cross-check)
- **Independent Tier-2 Cross-Check across all 108 VCs**:
  - **Ethos `0.3.0` + CVC5 `1.5.0` CPC**: `98 / 104` generated CPC proofs independently verified `correct` (`0` `:rule trust` steps allowed fail-closed; `6` `ethos_incomplete` + `4` CVC5 timeouts rejected fail-closed; `92 / 108` passed both Ethos CPC and structural assumption-binding audit)
  - **Z3 `4.13.3` S-expr**: `102 / 108` certificates passed DAG audit (`8,748` steps: `5,808` syntactic, `2,262` rewrite/quantifier, `678` theory-lemma steps; telemetry only)
  - **Alt-Ergo `2.6.4`**: `108 / 108` `Valid`
- **Adversarial Negative Cases**: **8 / 8 rejected (100.0% fail-closed)**

### Real-World Linux `verker` Corpus Stress Suite (`verker_stress`)

Evaluated offline without vendoring GPL code using [run_verker_stress.sh](./verker_stress/run_verker_stress.sh) and [runner.py](./verker_stress/runner.py) across all 35 `evdenis/verker` targets (`6,713` total WP goals, **`1,789 / 1,789`** emitted non-trivial VCs with `max_vcs_per_file=None`, persisted in [verker_stress_report.json](./reports/verker_stress_report.json)):

- **Tier 1 — Direct Rocq `9.2.1` Replay (zero SMT trust)**: **`202 / 1,789` (`11.29%`)**, up from **`56 / 641` (`8.74%`)** on the baseline `max_vcs_per_file=20` slice (`96` VCs conservatively translated acyclic Class-1/2 user ACSL `P_*`/`L_*` preamble definitions; `0` Class-3 unverified recursive definitions accepted; `1,494` VCs with Class-3 recursive or uninterpreted user ACSL symbols routed fail-closed to Tier 2, `91` `coqc_proof_failed`, `2` `coqc_timeout`).
- **Tier 2 — Independent `ethos 0.3.0` CPC**: **`1,542 / 1,789` (`86.19%`)** fail-closed certified (`1,542 / 1,542` generated CPC proofs passed both `ethos 0.3.0` and the hardened `.smt2` assumption-binding audit with **`0` `ethos_incomplete`** and **`0` `:rule trust` steps**; `45` VCs had non-`unsat`/timed-out CVC5 `1.5.0` runs -> `uncertified_vcs=45`, **`0` Z3-only fallbacks accepted**).
- **Combined Fail-Closed Certified VCs**: **`1,744 / 1,789` (`97.48%`)** (`35/35` targets with zero unsound Frama-C WP diagnostics; `835.01s` total with `--jobs 8`).

### Per-Benchmark Breakdown

| Benchmark | Domain | WP Goals | Emitted VCs | Tier 1 Rocq (Zero SMT Trust) | Tier 2 SMT Fallback | Uncertified | Status |
|---|---|---:|---:|---:|---:|---:|---|
| [01_abs_safe.c](./bench/positive/01_abs_safe.c) | `cint` | 7 | 2 | 2 (2 closed) | 0 | 0 | Certified |
| [02_clamp_int.c](./bench/positive/02_clamp_int.c) | `cint` | 9 | 4 | 4 (4 closed) | 0 | 0 | Certified |
| [03_midpoint_no_overflow.c](./bench/positive/03_midpoint_no_overflow.c) | `cint` | 9 | 5 | 5 (5 closed) | 0 | 0 | Certified |
| [04_saturating_add_u32.c](./bench/positive/04_saturating_add_u32.c) | `cint` | 7 | 3 | 3 (3 closed) | 0 | 0 | Certified |
| [05_div_mod_bounds.c](./bench/positive/05_div_mod_bounds.c) | `cdiv` | 15 | 5 | 5 (5 closed) | 0 | 0 | Certified |
| [06_avg_floor_div.c](./bench/positive/06_avg_floor_div.c) | `cdiv` | 8 | 4 | 4 (4 closed) | 0 | 0 | Certified |
| [07_bitmask_ops.c](./bench/positive/07_bitmask_ops.c) | `cbits` | 8 | 2 | 2 (2 closed) | 0 | 0 | Certified |
| [08_align_pow2.c](./bench/positive/08_align_pow2.c) | `cbits` | 8 | 2 | 2 (2 closed) | 0 | 0 | Certified |
| [09_chacha_quarter_mask.c](./bench/positive/09_chacha_quarter_mask.c) | `cbits` | 8 | 2 | 2 (2 closed) | 0 | 0 | Certified |
| [10_float_clamp_finite.c](./bench/positive/10_float_clamp_finite.c) | `cfloat` | 9 | 3 | 3 (1 closed, 2 reals) | 0 | 0 | Certified |
| [11_double_lerp_bounds.c](./bench/positive/11_double_lerp_bounds.c) | `cfloat` | 7 | 2 | 2 (2 reals) | 0 | 0 | Certified |
| [12_pid_output_clamp.c](./bench/positive/12_pid_output_clamp.c) | `cfloat` | 7 | 2 | 2 (2 reals) | 0 | 0 | Certified |
| [13_swap_separated.c](./bench/positive/13_swap_separated.c) | `memaddr`/`memory` | 10 | 3 | 3 (3 closed) | 0 | 0 | Certified |
| [14_struct_field_frame.c](./bench/positive/14_struct_field_frame.c) | `memaddr`/`memory` | 9 | 4 | 4 (4 closed) | 0 | 0 | Certified |
| [15_disjoint_copy_pair.c](./bench/positive/15_disjoint_copy_pair.c) | `memaddr`/`memory` | 10 | 5 | 5 (5 closed) | 0 | 0 | Certified |
| [16_array_max_loop.c](./bench/positive/16_array_max_loop.c) | `loops` | 19 | 10 | 10 (10 closed) | 0 | 0 | Certified |
| [17_array_fill_loop.c](./bench/positive/17_array_fill_loop.c) | `loops` | 16 | 6 | 6 (6 closed) | 0 | 0 | Certified |
| [18_showcase_ring_buffer.c](./bench/positive/18_showcase_ring_buffer.c) | `showcase` | 59 | 27 | 27 (27 closed) | 0 | 0 | Certified |
| [19_showcase_mem_primitives.c](./bench/positive/19_showcase_mem_primitives.c) | `showcase` | 41 | 17 | 17 (17 closed) | 0 | 0 | Certified |
| **Total (19 benchmarks)** | **All 7 domains** | **266** | **108** | **108 (100.0%)** | **0 (0%)** | **0 (0%)** | **19/19 Certified** |

The two showcase benchmarks mirror the ACSL contracts from [ring_buffer.c](../cil-clight-bridge/showcase/04_ring_buffer_pool/ring_buffer.c) and [mem_primitives.c](../cil-clight-bridge/showcase/05_c99_mem_primitives/mem_primitives.c).

### Adversarial Negative Cases (8 / 8 Rejected, 100% Fail-Closed)

| Negative Case | Category | Rejection Mechanism | Outcome |
|---|---|---|---|
| [neg_unsound_contract.c](./bench/negative/neg_unsound_contract.c) | Unsound ACSL contract | WP left 1/4 goals unproved; rejected by both Rocq 9.2 and CVC5/Z3 cert checkers | Rejected |
| [neg_signed_overflow.c](./bench/negative/neg_signed_overflow.c) | Missing overflow precondition | WP left 2/6 goals unproved; rejected by both Rocq 9.2 and CVC5/Z3 cert checkers | Rejected |
| [neg_float_nan_unsound.c](./bench/negative/neg_float_nan_unsound.c) | Unsound `(real)NaN != 0.0` (`#441`) | Rejected under canonical `#441`-guarded `cfloat.mlw` by WP, Rocq 9.2, and SMT cert checkers | Rejected |
| `neg_mutated_vc_goal` | Post-WP VC tampering | SHA-256 binding mismatch + rejected by Rocq 9.2 and CVC5/Z3 cert checkers | Rejected |
| `neg_tampered_rocq_proof` | Rocq proof tampering | Static hygiene gate (`Admitted`/`Axiom`) + live `Print Assumptions` caught `cheat_false` | Rejected |
| `neg_tampered_smt_cert` | SMT certificate tampering | Independent CVC5 CPC/`ethos 0.3.0` and Z3 DAG checkers rejected forged assumptions, non-`false` conclusions, tampered inference rules (`error`), and injected `:rule trust` (`incomplete`) fail-closed | Rejected |
| `neg_injected_mlw_axiom` | `.mlw` theory tampering | Wave 1 `mlw_sync` pre-flight gate rejected injected `axiom bogus_injected_hole : false` before any VC ran | Rejected |
| `neg_shadowed_vc_target` | Rocq helper target shadowing | Expanded static hygiene gate rejected injected `Notation`, and live Rocq 9.2 `constr_eq` in `__wp_target_invariance` rejected predicate shadowing even when `Qed.` succeeded | Rejected |

## Reproducing Offline

### 1. Run Host Unit, Adversarial, and Report Audits

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest wp-why3-proofcheck/tests
ruff check wp-why3-proofcheck
ruff format --check wp-why3-proofcheck
mypy wp-why3-proofcheck/mlw_sync wp-why3-proofcheck/smt_cert
```

### 2. Re-run Full Offline Docker Certification (`framac-certc:local`)

Use `docker create --network=none` + `docker cp` (never `-v` bind mounts on OneDrive):

```powershell
$cid = docker create --network=none framac-certc:local bash -lc "cp -r /tmp/src /tmp/work && chmod -R u+w /tmp/work && bash /tmp/work/smt_cert/run_wp_proofcheck.sh /tmp/work/wp_proofcheck_report.json"
docker cp wp-why3-proofcheck "${cid}:/tmp/src"
docker start -a $cid
docker cp "${cid}:/tmp/work/wp_proofcheck_report.json" wp-why3-proofcheck/reports/wp_proofcheck_report.json
docker rm -f $cid
```

### 3. External Corpus Stress-Test Harness (`stress-external`)

Evaluate any local directory of annotated C99/ACSL files (including an external checkout of `AutoRocq-bench` `source_programs/verker` and `source_programs/svcomp`, without vendoring third-party GPL code) through the same fail-closed pre-flight + Tier 1/Tier 2 pipeline using [external_stress.py](./smt_cert/external_stress.py) and [run_external_stress.sh](./smt_cert/run_external_stress.sh):

```bash
bash /tmp/work/smt_cert/run_external_stress.sh /tmp/external_corpus /tmp/work/ext_stress_report.json --subset all --limit 10
```

## Further Documentation

- Trusted Computing Base analysis: [TCB_AUDIT.md](./TCB_AUDIT.md)
- Wave 1 Rocq verification report: [rocq_report.json](./rocq/rocq_report.json)
- Wave 2 live certification report: [wp_proofcheck_report.json](./reports/wp_proofcheck_report.json)
- Offline VerKer stress report: [verker_stress_report.json](./reports/verker_stress_report.json) ([runner.py](./verker_stress/runner.py), [run_verker_stress.sh](./verker_stress/run_verker_stress.sh))
- Test suites: [test_mlw_sync.py](./tests/test_mlw_sync.py), [test_smt_cert.py](./tests/test_smt_cert.py), [test_external_stress.py](./tests/test_external_stress.py), [test_verker_stress.py](./tests/test_verker_stress.py)
