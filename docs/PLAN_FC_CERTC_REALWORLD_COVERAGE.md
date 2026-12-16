# Plan: Lifting `fc-certc` Real-World C99 Corpus Certification Coverage

> **Status: Approved swarm execution plan.** Scope locked on 2026-12-16: Option 1 (companion CompCert-compilable real-world suite + per-TU library object certification alongside unchanged unfiltered denominators), Tier A C99 expansion only, Phase 1 wiring of already-proved Rocq `api_lower_clight_function`, and target exit bar (`>= 6 / 19` real-world targets, `>= 50%` CompCert-eligible real-world library TUs, `>= 2x` certified `ptests`, `0` adversarial regressions).

---

## 1. Baseline and Root Causes

Recorded baseline in [`../cil-clight-bridge/reports/certc_corpus_rate.json`](../cil-clight-bridge/reports/certc_corpus_rate.json):

- **Overall:** `25 / 645` (`3.9%`; `23` `CertifiedEva`)
- **Upstream `ptests`:** `25 / 626` (`4.0%`; `328` preprocess/include errors from unfiltered scraping, `108` `ub_or_acsl_unproved`, `65` Frama-C parse/analysis errors, `31` `parse_clight_error`, `28` `export_cil_error`, `23` `compcert_ccomp_unsupported`, `16` `bridge_validator_*`)
- **`realworld-benchmark`:** `0 / 19` targets (`147` TUs, `0.0%`, `2` timeouts):
  - `compcert_ccomp_unsupported`: `9` (`tweetnacl_crypto`, `oscs_genann`, `musl_math`, `oscs_miniz`, `oscs_mini_gmp`, `oscs_papabench`, `oscs_libyaml`, `freertos_kernel`, `oscs_microstrain`)
  - `ub_or_acsl_unproved`: `4` (`oscs_2048`, `oscs_khash`, `oscs_jsmn`, `musl_string`)
  - `export_cil_error`: `3` (`oscs_qlz`, `oscs_libspng`, `mbedtls_core`)
  - `timeout` (`60s`): `2` (`oscs_x509_parser`, `sqlite_core_50k`)
  - `framac_preprocess_or_include_error`: `1` (`oscs_chrony`)

Primary causes:

1. **Harness & toolchain lag:** `realworld-benchmark` drivers call `Frama_C_interval` (`#include "__fc_builtin.h"`), which stock `ccomp` cannot compile; [`../cil-clight-bridge/scripts/measure_corpus_rate.py`](../cil-clight-bridge/scripts/measure_corpus_rate.py) drops target `fc_flags` (`-main`, `-warn-special-float`, `-I` flags) and runs plain `cvalue -eva-slevel 64` without verified relational/array/bitwise domains; `framac-certc:local` still runs the older 38-core snapshot instead of the current 50-core `frama-c-verified` stack with `Hptmap_core`.
2. **Tier A C99 gaps:** [`../cil-clight-bridge/fc_certc/parse_clight.ml`](../cil-clight-bridge/fc_certc/parse_clight.ml) rejects string literal expressions (`TStrLit`) and benign non-ABI attributes; [`../cil-clight-bridge/fc_certc/export_cil_sexp.ml`](../cil-clight-bridge/fc_certc/export_cil_sexp.ml) rejects non-zero-offset global pointer initializers, incomplete `extern` array declarations, and `union` initializers; [`../cil-clight-bridge/rocq/MultiTuIdExtern.v`](../cil-clight-bridge/rocq/MultiTuIdExtern.v) whitelists only 11 libc `extern` functions.
3. **Unwired Rocq lowering seam:** [`../cil-clight-bridge/rocq/CertifiedEvaLower.v`](../cil-clight-bridge/rocq/CertifiedEvaLower.v) (`api_lower_clight_function`) is proved and extracted but not yet wired into [`../cil-clight-bridge/fc_certc/cil_clight_validator.ml`](../cil-clight-bridge/fc_certc/cil_clight_validator.ml).

---

## 2. Locked Scope & Strict Anti-Gaming Rules

- **No denominator gaming:** Keep the unfiltered `626` `ptests` and `19` `realworld-benchmark` Eva-harness metrics intact in `certc_corpus_rate.json`. Add companion transparent metrics:
  1. `realworld_benchmark.compcert_suite`: deterministic C99 entry harnesses (zero `__fc_builtin.h` calls) paired with verbatim upstream `.c` library TUs from [`../realworld-benchmark/corpus_manifest.json`](../realworld-benchmark/corpus_manifest.json).
  2. `realworld_benchmark.compcert_eligible_tus`: per-TU `--compile-only` bridge certification across all `147` upstream library TUs.
  3. `ptests.preprocess_clean_rate_pct`: certification rate among `ptests` files that pass preprocessing.
- **Tier A C99 scope only:** Read-only string literals, global pointer-offset & `union` initializers, incomplete `extern` arrays, benign non-ABI attributes, and expanded Stage 48 libc `extern` table. Indirect function-pointer calls and `-fstruct-passing` (Tier B) are deferred out of scope.
- **Zero soundness relaxation:** Preserve fail-closed rejection of `__int128`, `long double`, variadics, `TBuiltin_va_list`, inline `asm`, `packed`/ABI-altering attributes, bit-fields, duplicate strong symbols, forged ID collisions, and unlisted externs. Update adversarial case `bridge_14_strlit_clight` to test a *mismatched/malformed* string literal once valid read-only string literals are verified in Rocq.

---

## 3. Phased Swarm Execution Architecture

```mermaid
flowchart TD
    P0["Wave 0: Read-Only Per-TU Blocker Audit<br/>audit_corpus_blockers.py -> certc_blocker_audit.json<br/>(19 targets / 147 TUs + 107 non-preprocess ptests)"]
    P0 --> P1A["Wave 1: infra-sync<br/>Rebuild framac-certc:local on 50-core fork<br/>+ fc_certc.py (--eva-domains, --compile-only, -main)<br/>+ measure_corpus_rate.py + CompCert harnesses"]
    P0 --> P1B["Wave 1: lower-wirer<br/>Wire Rocq api_lower_clight_function into<br/>cil_clight_validator.ml + TCB_AUDIT.md"]

    P1A --> P2A
    P1B --> P2A

    subgraph P2["Wave 2: Rocq-Verified Tier A C99 Expansion"]
        P2A["rocq-core<br/>CilBridgeTypes.v, ClightEmbedding.v,<br/>CilClightValidator.v, ValidatorSoundness.v"]
        P2B["rocq-extern-neg<br/>MultiTuIdExtern.v, MultiTuLink.v,<br/>NegativeWitnesses.v, Extract.v"]
        P2C["glue-dev<br/>export_cil_sexp.ml, parse_clight.ml,<br/>bridge_14 + new adversarial cases"]
        P2A --> P2B
        P2A --> P2C
    end

    P2B --> P3["Wave 3: verifier<br/>verify.sh + run_showcase.sh + measure_corpus_rate.py<br/>+ pytest / ruff / mypy + ledger check"]
    P2C --> P3
```

### Zero-Overlap File Ownership Matrix

| Wave | Worker | Workspace | Exclusive Ownership |
| :--- | :--- | :--- | :--- |
| **Wave 0** | `auditor` | `inherit` | `cil-clight-bridge/scripts/audit_corpus_blockers.py`, `cil-clight-bridge/reports/certc_blocker_audit.json` |
| **Wave 1** | `infra-sync` | `share` | `cil-clight-bridge/fc_certc/{Dockerfile,fc_certc.py}`, `cil-clight-bridge/scripts/measure_corpus_rate.py`, `cil-clight-bridge/showcase/realworld_compcert/*` |
| **Wave 1** | `lower-wirer` | `share` | `cil-clight-bridge/fc_certc/cil_clight_validator.ml`, `cil-clight-bridge/TCB_AUDIT.md` |
| **Wave 2** | `rocq-core` | `share` | `cil-clight-bridge/rocq/{CilBridgeTypes.v,ClightEmbedding.v,CilClightValidator.v,ValidatorSoundness.v}` |
| **Wave 2** | `rocq-extern-neg` | `share` | `cil-clight-bridge/rocq/{MultiTuIdExtern.v,MultiTuLink.v,NegativeWitnesses.v,CilClightBridgeApi.v,Extract.v}` |
| **Wave 2** | `glue-dev` | `share` | `cil-clight-bridge/fc_certc/{export_cil_sexp.ml,parse_clight.ml}`, `cil-clight-bridge/showcase/adversarial/*` |
| **Wave 3** | `verifier` | `inherit` | `cil-clight-bridge/rocq/verify.sh` replay, `cil-clight-bridge/showcase/run_showcase.sh`, `cil-clight-bridge/reports/*`, `cil-clight-bridge/tests/test_cil_clight_bridge.py`, `cil-clight-bridge/README.md` |

---

## 4. Target Exit Bar and Verification Gates

All commands execute strictly offline (`--network=none` + `docker cp`, never `-v` bind mounts on OneDrive, cleaning up every temporary Docker container before handoff):

1. **Rocq Proof & Extraction Gate:** `cil-clight-bridge/rocq/verify.sh` passes `6/6` gates (`0` `Admitted`, `0` unexpected axioms across `Print Assumptions`, `0` `Obj.magic`/`assert false`/`==`/mutable refs); `python tools/ledger/check_extraction.py` passes.
2. **Showcase, Cross-Arch & Adversarial Suite:** `cil-clight-bridge/showcase/run_showcase.sh` passes `5/5` flagship (`30/30` `CertifiedEvaRelChecker`), `3/3` real-world showcase (`29/29`), `2/2` Multi-TU (`25/25`), `12/12` cross-arch (`x86_64`/`aarch64`/`riscv64`), and `>= 35/35` adversarial rejections with `0` emitted binaries.
3. **Target Coverage Bar (`certc_corpus_rate.json`):**
   - `>= 6 / 19` real-world targets certified end-to-end (CompCert-compilable real-world suite),
   - `>= 50%` of Phase 0-measured CompCert-compilable real-world library TUs certified (`--compile-only`),
   - `>= 2x` certified `ptests` (`>= 50 / 626` unfiltered),
   - `0` crashes (`errors == 0`) and `0` adversarial regressions.
4. **Host QA & Ledger Checks:** `pytest cil-clight-bridge/tests/test_cil_clight_bridge.py`, `ruff check`, `ruff format --check`, `mypy`, `python tools/ledger/build_ledger.py`, and `python tools/ledger/render_docs.py --check` all pass with LF line endings and zero `.lia.cache` files.
