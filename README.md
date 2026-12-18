# Frama-C Formal Verification

<!-- BEGIN GENERATED: headline (python tools/ledger/render_docs.py) -->
Rocq `9.2` models of [Frama-C](https://frama-c.com/) (`34.0` / `35.0~~dev`) components in **51 staged theories**: proved against their own specifications, extracted to OCaml and compared with live Frama-C by differential tests. In [Harvester57/Frama-C-verified-fork](https://github.com/Harvester57/Frama-C-verified-fork), `21` patch layers add calls to the extracted code to Frama-C; the row *Use inside Frama-C* says what a measurement of the fork found of their use. Every figure in this block is recomputed from files committed in this repository by [`./tools/ledger/render_docs.py`](./tools/ledger/render_docs.py); a figure that no committed file reproduces is not printed.

| Metric | Value | Computed from |
| :--- | :--- | :--- |
| **Verified stages** | `51` | [`./ledger/stages.toml`](./ledger/stages.toml) ([index](#verified-stages-51)) |
| **Exported operations** | `2,815` extraction roots: `2,350` stage operations + `465` models of upstream behaviour (name contains `upstream` or `buggy`). The stages' own reports state other counts in `28` stages ([list](./docs/TCB_AND_BRIDGES.md#counts-stated-by-the-stage-reports)) | `Extraction` command of each stage's `rocq/Extract.v` |
| **Use inside Frama-C** | Measured on `2026-12-18` on commit `fc5438d974` of the [verified fork](https://github.com/Harvester57/Frama-C-verified-fork), the head of its published branch `verified-main` in the checkout that was measured, while its own assessment and the upstream test suites ran. Of the `2,350` stage operations: `419` class A1 (called by analyses in the default configuration, with no hand-written result beside the extracted one in the calling function), `209` class A2 (the same inside a verified Eva domain that an analysis must ask for), `174` class B (called by analyses, next to hand-written logic or from a flagged call site), `1,408` class C (not called by any analysis across their module's interface, or only with constants; their stage has a differential report) and `0` class D. `140` have no class: constants, which a call counter cannot see. The classes describe what those suites exercise ([method, limits and per-stage table](./docs/TCB_AND_BRIDGES.md#use-of-the-extracted-code-inside-the-verified-fork)) | [`./ledger/live_coverage.json`](./ledger/live_coverage.json), [`./ledger/wiring_audit.json`](./ledger/wiring_audit.json) |
| **Class A ratchet** | Status `passing`: `628` Class A (`A1` + `A2`) operations against watermark `403` (zero unwaived `A1`/`A2` -> `B`/`C`/`D` regressions; raw extraction roots are not ratcheted); `0` active waivers | [`./ledger/ratchet_baseline.json`](./ledger/ratchet_baseline.json), [`./ledger/ratchet_waivers.toml`](./ledger/ratchet_waivers.toml) |
| **Proved statements** | `16,648` in the stage directories: `9,303` Theorems + `7,312` Lemmas + `33` Corollaries, Examples and Remarks. `1,776` (`10.7%`) have no quantifier or binder in their statement; that is a text heuristic, which does not see assumptions taken from an enclosing section. Separately, the stages' own reports say they passed `9,497` statements to `Print Assumptions` (relayed, not recomputed) | Stage `.v` sources; `rocq_report.json` of each stage ([TCB](./docs/TCB_AND_BRIDGES.md)) |
| **Proof hygiene** | `0` `Admitted` and `0` `Axiom`/`Parameter`/`Conjecture` commands in `408,634` lines of `.v`. `21` `Hypothesis`, `69` `Variable` and `7` `Context` commands introduce section-scoped assumptions, which become premises of the theorems that use them; they are not reviewed yet | Stage `.v` sources |
| **Defect reports** | `463` catalog rows citing `443` distinct issues; `444` GitHub issues (`440` open), `152` labelled `soundness` (snapshot `2026-12-16`). Classes are this project's own labels. Of the `491` rows of the defect ledger, the ledger ran the reproducer and the control of `355` on stock Frama-C with each meeting an output its stage commits; `7` rest on a replay of their stage's script and `129` have no tier ([evidence](./docs/DEFECT_CATALOG.md#evidence-on-record)) | [Defect Catalog](./docs/DEFECT_CATALOG.md) |
| **Replay of the stage scripts** | Last offline replay: `51` of `51` proof scripts passed (`0` changed since, `0` not replayed); `51` of `51` differential scripts passed against stock Frama-C `35.0~~dev (Bromine)` (`0` changed since, `0` not replayed) | [`./ledger/replay.json`](./ledger/replay.json) ([details](./docs/TCB_AND_BRIDGES.md#replay-of-the-stage-scripts)) |
| **Upstream regression suites** | The fork rebuilt one layer at a time on its upstream base: `272` cases have result logs that differ from upstream at the last step, and the step that changes each is measured; `30` of them are credited by no layer's list. The per-layer comparison reports are not aggregated | [Test-oracle attribution](./docs/TEST_ORACLE_ATTRIBUTION.md), [`./ledger/ablation.json`](./ledger/ablation.json) |

Claims printed at tag `baseline-2026-12` and withdrawn here until a committed file reproduces them: "3,955 exported operations (3,409 verified + 546 upstream models)"; "15,982 machine-checked statements"; "463 confirmed live defects"; "48 extracted cores wired live, eliminating 438 GitHub issues"; "3,041 / 3,313 upstream ptests byte-identical (+218 soundness fixes, +54 precision)"; "100.0% of 264.2k soundness-critical upstream lines verified and live (coverage dashboard)". The plan that restores or retires each one is [`./docs/ALIGNMENT_PLAN.md`](./docs/ALIGNMENT_PLAN.md).
<!-- END GENERATED: headline -->

---

## Live Integration, Compiler Bridge & Benchmarks

<!-- BEGIN GENERATED: integration (python tools/ledger/render_docs.py) -->
- **Drop-In Integration and Verified Fork** ([`./dropin-integration/README.md`](./dropin-integration/README.md)): `21` patch layers (`90` patch files) add calls to extracted code to Frama-C `35.0~~dev`. The patches and the hand-written adapters name an extracted module of `48` of the `51` stages (all but `Multidim_core`, `RichEngine_core`, `SubdividedEval_core`). That is a fact about their text. What the fork does with each operation is measured (row *Use inside Frama-C* above); which tracked issues the patches fix is not. The patched tree is published as a directly compilable fork with Docker images at [Harvester57/Frama-C-verified-fork](https://github.com/Harvester57/Frama-C-verified-fork).
<!-- END GENERATED: integration -->
- **Built-in Eva Domains** ([`./dropin-integration/README.md`](./dropin-integration/README.md)): the Eva domains `sign`, `equality`, `taint`, `symbolic-locs`, `octagon`, `gauges`, `bitwise` and `multidim`, built on `Hptmap_core` from the stages' `*Cexp.v` modules and hand-written OCaml adapters. The adapters are not covered by a proof. Overhead measurements are in the drop-in README.
<!-- BEGIN GENERATED: companions (python tools/ledger/render_docs.py) -->
- **CompCert `3.18` Translation Validator (`fc-certc`)** ([`./cil-clight-bridge/README.md`](./cil-clight-bridge/README.md)): connects `frama-c-verified` to stock CompCert `3.18` (`x86_64`, `aarch64`, `riscv64`) through `CilClightBridge_core`: a `Clight -> CFG` lowering proved in Rocq (`CertifiedEvaLower*.v`) and composed with `CertifiedEvaRelChecker`, a cross-translation-unit identifier bijection, a typed extern-specification table, and fail-closed OCaml glue (`export_cil_sexp.ml`, `parse_clight.ml`, `cil_clight_validator.ml`). Relayed from the committed report named, not recomputed by the ledger: [`./cil-clight-bridge/reports/certc_report.json`](./cil-clight-bridge/reports/certc_report.json): status `passed`; modules passed: showcase `5` of `5`, real-world `3` of `3`, multi-translation-unit `2` of `2`; cross-architecture matrix `12` of `12`; adversarial cases passed `47` of `47`; functions counted as `certified_eva_functions` out of `total_functions_validated`: showcase `30` of `30`, real-world `29` of `29`, multi-translation-unit `25` of `25`. [`./cil-clight-bridge/reports/certc_corpus_rate.json`](./cil-clight-bridge/reports/certc_corpus_rate.json): corpus certification rate: overall `45` of `645` (`7.0`%, `33` CertifiedEva); upstream `ptests` `45` of `626` (`7.2`%, preprocess-clean denominator `298` at `15.1`%, `33` CertifiedEva); `realworld-benchmark` `0` of `19` targets (`147` translation units, `0.0`%, `2` timeouts); CompCert-compilable real-world suite `10` of `13` (`52.6`% of `19`); per-TU `--compile-only` `14` of `98` CompCert-eligible TUs (`13` of `81` upstream library TUs).
- **Proof-Checked WP / Why3 Certification (`wp-why3-proofcheck`)** ([`./wp-why3-proofcheck/README.md`](./wp-why3-proofcheck/README.md)): Rocq realizations of the `frama_c_wp/*.mlw` Why3 background theories, a digest and AST drift gate on those theories, and replay of WP benchmark verification conditions either in Rocq or through checked CVC5 and Z3 proofs. Relayed from the committed report named, not recomputed by the ledger: [`./wp-why3-proofcheck/rocq/rocq_report.json`](./wp-why3-proofcheck/rocq/rocq_report.json): status `passed`; `.mlw` theories covered `12` of `12`; Why3 obligations `1,102`; statements audited with `Print Assumptions` `1,280`, of which `1,218` closed under the global context and `62` resting on `Stdlib.Reals` axioms only; `Admitted` `0`. [`./wp-why3-proofcheck/reports/wp_proofcheck_report.json`](./wp-why3-proofcheck/reports/wp_proofcheck_report.json): status `passed`; benchmarks certified `19` of `19`; verification conditions emitted `108`, replayed in Rocq `108`, checked through an SMT proof `0`, uncertified `0`; negative cases rejected `8` of `8`.
- **Real-World C Benchmark** ([`./realworld-benchmark/README.md`](./realworld-benchmark/README.md)): offline comparison of vanilla and verified Frama-C on open-source C codebases, per analysis profile. A ratio is the verified figure divided by the vanilla one. A property flip in the *soundness direction* is a property or alarm that only the verified build emits, or a weaker status on the verified build; the *reverse direction* is the opposite. The report counts flips and does not classify them. Relayed from the committed report named, not recomputed by the ledger: [`./realworld-benchmark/reports/realworld_bench_v5_stagec_report.json`](./realworld-benchmark/reports/realworld_bench_v5_stagec_report.json): targets `19`; paired runs `68`, skipped `8`; pairs with a flip in the soundness direction, more alarms or more reachable statements on the verified build `34` (`919` flips); pairs with a reverse flip, fewer alarms or fewer reachable statements `19` (`632` flips); runs ending with a non-zero exit code: vanilla `3`, verified `11`, of which `8` where the vanilla run succeeded; median wall-time and memory ratios over completed pairs: `core-eva-rte` `0.9595` and `1.0638` (`19` pairs), `full-domains-eva` `1.9549` and `1.1183` (`13` pairs), `full-domains-eva-no-multidim` `1.3471` and `1.1392` (`17` pairs), `wp-and-slicing` `0.9682` and `1.0627` (`8` pairs).
- **AES-128 Case Study (`aes128-case-study`)** ([`./aes128-case-study/README.md`](./aes128-case-study/README.md)): replicates and extends TrustInSoft's AES-128 case study from the same pinned NSA Foundation `spark-v1.0` commit: Rocq theorems about the cipher's algebra, Frama-C WP and RTE goals on the verified fork and on upstream Frama-C, adversarial mutants, known-answer builds with CompCert `3.18`, GCC and Clang, and `fc-certc` certificates. Relayed from the committed report named, not recomputed by the ledger: [`./aes128-case-study/reports/aes128_case_study_report.json`](./aes128-case-study/reports/aes128_case_study_report.json): status `passed`; Rocq theorems audited `34`, `Admitted` `0`; WP goals valid `726` of `726` in the JSON report and `744` of `744` in the log; mutants `7`, rejected by WP `7` and by the known-answer tests `7`; known-answer builds passed `7` of `7`; `fc-certc` runs passed `3` of `3`. [`./aes128-case-study/reports/wp_upstream_cross_replay_report.json`](./aes128-case-study/reports/wp_upstream_cross_replay_report.json): replay on upstream Frama-C: status `passed`; WP goals valid `726` of `726`.
- **P-384 ECDSA Case Study (`p384-case-study`)** ([`./p384-case-study/README.md`](./p384-case-study/README.md)): an ISO C implementation of NIST P-384 arithmetic and pre-hashed ECDSA signing and verification, with parameters, routines and test vectors traced to a pinned commit of NSA's Foundation Cryptol specification: Rocq theorems about the field, the group law and ECDSA, Frama-C WP and RTE goals on the verified fork and on upstream Frama-C, adversarial mutants, known-answer builds with CompCert `3.18` and GCC on three architectures and Clang on one, and `fc-certc` certificates. Relayed from the committed report named, not recomputed by the ledger: [`./p384-case-study/reports/p384_case_study_report.json`](./p384-case-study/reports/p384_case_study_report.json): status `passed`; Rocq theorems audited `75`, `Admitted` `0`; WP goals valid `4,624` of `4,624` in the JSON report and `4,668` of `4,668` in the log; mutants `7`, rejected by WP `7` and by the known-answer tests `7`; known-answer builds passed `7` of `7`; `fc-certc` runs passed `3` of `3`. [`./p384-case-study/reports/wp_upstream_cross_replay_report.json`](./p384-case-study/reports/wp_upstream_cross_replay_report.json): replay on upstream Frama-C: status `passed`; WP goals valid `4,624` of `4,624`.
- **SHA-3 / SHAKE, SHA-384, HMAC & HKDF Case Study (`sha3-kdf-case-study`)** ([`./sha3-kdf-case-study/README.md`](./sha3-kdf-case-study/README.md)): an ISO C implementation of SHA-3, SHAKE, SHA-384, HMAC-SHA-384 and HKDF-SHA-384, anchored to a pinned commit of NSA's Foundation Cryptol specification and NIST/RFC test vectors: Rocq theorems about the sponge, compression, MAC and KDF layers, Frama-C WP and RTE goals on the verified fork and on upstream Frama-C, adversarial mutants, known-answer builds with CompCert `3.18`, GCC and Clang, and `fc-certc` certificates. Relayed from the committed report named, not recomputed by the ledger: [`./sha3-kdf-case-study/reports/sha3_kdf_case_study_report.json`](./sha3-kdf-case-study/reports/sha3_kdf_case_study_report.json): status `passed`; Rocq theorems audited `53`, `Admitted` `0`; WP goals valid `1,257` of `1,257` in the JSON report and `1,295` of `1,295` in the log; mutants `8`, rejected by WP `8` and by the known-answer tests `8`; known-answer builds passed `7` of `7`; `fc-certc` runs passed `3` of `3`. [`./sha3-kdf-case-study/reports/wp_upstream_cross_replay_report.json`](./sha3-kdf-case-study/reports/wp_upstream_cross_replay_report.json): replay on upstream Frama-C: status `passed`; WP goals valid `1,257` of `1,257`.
- **ML-KEM-1024 Case Study (`mlkem1024-case-study`)** ([`./mlkem1024-case-study/README.md`](./mlkem1024-case-study/README.md)): an ISO C implementation of NIST ML-KEM-1024 composing the SHA-3/SHAKE sponge from `sha3-kdf-case-study`, anchored to pinned NIST ACVP test vectors: Rocq theorems about the NTT, compression, codecs and KEM layers, Frama-C WP and RTE goals on the verified fork and on upstream Frama-C, adversarial mutants, known-answer builds with CompCert `3.18`, GCC and Clang, and `fc-certc` certificates. Relayed from the committed report named, not recomputed by the ledger: [`./mlkem1024-case-study/reports/mlkem1024_case_study_report.json`](./mlkem1024-case-study/reports/mlkem1024_case_study_report.json): status `passed`; Rocq theorems audited `44`, `Admitted` `0`; WP goals valid `1,934` of `1,934` in the JSON report and `1,984` of `1,984` in the log; mutants `8`, rejected by WP `8` and by the known-answer tests `8`; known-answer builds passed `7` of `7`; `fc-certc` runs passed `3` of `3`. [`./mlkem1024-case-study/reports/wp_upstream_cross_replay_report.json`](./mlkem1024-case-study/reports/wp_upstream_cross_replay_report.json): replay on upstream Frama-C: status `passed`; WP goals valid `1,934` of `1,934`.
- **BrainpoolP256r1 ECGDSA Case Study (`ecgdsa-case-study`)** ([`./ecgdsa-case-study/README.md`](./ecgdsa-case-study/README.md)): an ISO C implementation of BSI ECGDSA over the `brainpoolP256r1` elliptic curve: Rocq theorems about the prime fields, general-`a` elliptic curve group law and ECGDSA signing and verification, Frama-C WP and RTE goals on the verified fork and on upstream Frama-C, adversarial mutants, known-answer builds with CompCert `3.18`, GCC and Clang, and `fc-certc` certificates. Relayed from the committed report named, not recomputed by the ledger: [`./ecgdsa-case-study/reports/ecgdsa_case_study_report.json`](./ecgdsa-case-study/reports/ecgdsa_case_study_report.json): status `passed`; Rocq theorems audited `101`, `Admitted` `0`; WP goals valid `4,939` of `4,939` in the JSON report and `4,981` of `4,981` in the log; mutants `8`, rejected by WP `8` and by the known-answer tests `8`; known-answer builds passed `7` of `7`; `fc-certc` runs passed `3` of `3`. [`./ecgdsa-case-study/reports/wp_upstream_cross_replay_report.json`](./ecgdsa-case-study/reports/wp_upstream_cross_replay_report.json): replay on upstream Frama-C: status `passed`; WP goals valid `4,939` of `4,939`.
<!-- END GENERATED: companions -->

---

## How It Works: Four-Layer Verification Architecture

```text
  [1. Formal Domain Proofs]      wf (invariants) + gamma (concretization soundness)
              |                  proved offline in Rocq 9.2 (+ Cameleer/Why3 on Ival_core)
              v
  [2. Negative Witnesses]        Encode buggy Frama-C logic and formally prove it
              |                  CANNOT satisfy the spec (guards against vacuous specs)
              v
  [3. CompCert 3.18 C99 Bridge]  Link abstract theorems directly to upstream CompCert 3.18
              |                  Integers / Floats / Values / Memory / Cop / ClightBigstep
              v
  [4. Extraction + Live Diff     Extract to pure OCaml 5.5 + audited shims ->
      + C99 gcc/clang Oracle]    compare live vs. Frama-C and four-way gcc/clang C99 executions
```

1. **Concretization-based proofs:** each stage states a well-formedness invariant (`wf`) and a concretization (`gamma`) and proves its operations sound against them. Whether every exported operation has such a theorem is not checked mechanically yet; [`./docs/ALIGNMENT_PLAN.md`](./docs/ALIGNMENT_PLAN.md) plans that check.
2. **Formal negative witnesses:** where a stage reports a Frama-C defect, it models the reported behaviour in Rocq and proves that the model violates the specification (`refute_buggy_*`), next to a proof that the corrected model satisfies it (`fixed_*_satisfies_spec`). How closely each model follows the upstream OCaml is not measured yet.
3. **Direct CompCert `3.18` bridges:** proofs import upstream `coq-compcert.3.18` instead of mirroring its definitions (see [`./docs/TCB_AND_BRIDGES.md`](./docs/TCB_AND_BRIDGES.md)).
4. **Native OCaml extraction & live oracles:** each stage's `verify.sh` and host tests reject `Obj.magic`, `assert false`, `==` and mutable references in extracted code, which is then compared with live Frama-C and with C99 executions under `gcc` and `clang`, with and without optimization and sanitizers.

> Stage `Ival_core` was first proved twice, with Cameleer/Why3 (Track A) and with Rocq (Track B); the project then standardized on Track B. The comparison, with timings and axiom counts, is in [`./ival-verified/COMPARISON.md`](./ival-verified/COMPARISON.md).

---

<!-- BEGIN GENERATED: stage-index (python tools/ledger/render_docs.py) -->
## Verified Stages (51)

| Pillar | Stages | Cores |
| :--- | ---: | :--- |
| **Eva Value, Memory, Initialization, and Builtins** | `11` | `Ival_core`, `Fval_core`, `Offsetmap_core`, `Cvalue_core`, `Model_core`, `BitwiseOffsm_core`, `BuiltinsMem_core`, `InitScoping_core`, `BuiltinsFloat_core`, `InoutSign_core`, `Numerors_core` |
| **Eva Relational, Symbolic, Array, Taint, Trace, Concurrency, and Apron Domains** | `11` | `Octagons_core`, `Gauges_core`, `Equality_core`, `Multidim_core`, `MultidimGlue_core`, `Taint_core`, `SymbolicLocs_core`, `Traces_core`, `Mthread_core`, `ApronGlue_core`, `GaugesTerm_core` |
| **Eva Interpreter, Partitioning, Interprocedural, ACSL, and Infrastructure** | `12` | `Engine_core`, `RichEngine_core`, `MemExec_core`, `SubdividedEval_core`, `LogicEval_core`, `Partitioning_core`, `DomainProduct_core`, `EvalTransfer_core`, `LogicEvalExt_core`, `EvaInfra_core`, `EvaGlue_core`, `EvaGap_core` |
| **WP, E-ACSL, CIL Front End, RTE, Dependence/Slicing, and Kernel Services** | `17` | `WpQed_core`, `Eacsl_core`, `Cil_core`, `Rte_core`, `KernelSpec_core`, `WpVc_core`, `WpRegionWhy3_core`, `AcslTyping_core`, `CilTransform_core`, `WpBackend_core`, `FromPdgSlicing_core`, `EacslExt_core`, `Parser_core`, `SpecializedPlugins_core`, `Hptmap_core`, `KernelStdlibAux_core`, `WpGap_core` |

<details>
<summary>Full index of the 51 stages (operations, proved statements, catalog rows and per-stage documents)</summary>

Ops: extraction roots, with models of upstream behaviour in parentheses. Classes: stage operations of class A1 / A2 / B / C in the verified fork, as defined in the row *Use inside Frama-C* (`-` where no class is computed). Statements: Theorems + Lemmas (+ other kinds). Catalog rows: rows of the defect catalog that name the core.

### Eva Value, Memory, Initialization, and Builtins

| # | Core | Scope | Ops | Classes | Statements | Catalog rows | Links |
| :-: | :--- | :--- | ---: | :-: | ---: | ---: | :--- |
| 1 | **`Ival_core`** | Integer congruence intervals (`Int_interval`, Track A & B) | 34 | 4 / 0 / 0 / 29 | 176 + 193 + 1 | 4 | [README](./ival-verified/README.md) · [Comparison](./ival-verified/COMPARISON.md) |
| 2 | **`Fval_core`** | IEEE-754 `binary32`/`binary64` intervals (`Float_interval`) | 55 | 42 / 0 / 0 / 10 | 313 + 277 | 4 | [README](./fval-verified/README.md) · [TCB](./fval-verified/TCB_AUDIT.md) |
| 3 | **`Offsetmap_core`** | Bit-level periodic memory slices (`V_Offsetmap`, LE & BE) | 55 | 44 / 0 / 0 / 8 | 278 + 324 | 4 | [README](./offsetmap-verified/README.md) · [TCB](./offsetmap-verified/TCB_AUDIT.md) |
| 4 | **`Cvalue_core`** | Unified `Ival`, `Cvalue.V`, forward/backward transfer | 91 | 76 / 0 / 0 / 10 | 670 + 323 + 7 | 10 | [README](./cvalue-verified/README.md) · [TCB](./cvalue-verified/TCB_AUDIT.md) |
| 6 | **`Model_core`** | Whole-program `Memory_zone`, `Locations`, `Lmap`, `Cvalue.Model` | 57 | 51 / 0 / 0 / 6 | 473 + 404 | 11 | [README](./model-verified/README.md) · [TCB](./model-verified/TCB_AUDIT.md) |
| 14 | **`BitwiseOffsm_core`** | `Hptmap_core` bit-level offsetmap domain (`bitwise`) | 55 | 6 / 28 / 3 / 10 | 170 + 79 | 7 | [README](./bitwise-offsm-verified/README.md) · [TCB](./bitwise-offsm-verified/TCB_AUDIT.md) |
| 17 | **`BuiltinsMem_core`** | `memcpy`/`memmove`/`memset`, string search, `malloc`/`free` | 49 | 7 / 0 / 0 / 41 | 148 + 273 + 12 | 8 | [README](./builtins-mem-verified/README.md) · [TCB](./builtins-mem-verified/TCB_AUDIT.md) |
| 20 | **`InitScoping_core`** | Global/`-lib-entry` initialization and escaping-local scoping | 44 | 7 / 0 / 6 / 25 | 109 + 128 | 6 | [README](./init-scoping-verified/README.md) · [TCB](./init-scoping-verified/TCB_AUDIT.md) |
| 25 | **`BuiltinsFloat_core`** | Float/transcendental/split/watch builtins, `IEEE754.ml` | 36 (3) | 12 / 0 / 1 / 19 | 89 + 188 | 5 | [README](./builtins-float-verified/README.md) · [TCB](./builtins-float-verified/TCB_AUDIT.md) |
| 27 | **`InoutSign_core`** | `Sign` (`Hptmap_core`), `Simple_memory`, `Inout`, `Hcexprs` | 42 | 8 / 26 / 0 / 4 | 228 + 112 | 4 | [README](./inout-sign-verified/README.md) · [TCB](./inout-sign-verified/TCB_AUDIT.md) |
| 30 | **`Numerors_core`** | Floating-point rounding-error domain (`numerors`) | 51 (6) | 12 / 0 / 1 / 30 | 89 + 114 | 10 | [README](./numerors-verified/README.md) · [TCB](./numerors-verified/TCB_AUDIT.md) |

### Eva Relational, Symbolic, Array, Taint, Trace, Concurrency, and Apron Domains

| # | Core | Scope | Ops | Classes | Statements | Catalog rows | Links |
| :-: | :--- | :--- | ---: | :-: | ---: | ---: | :--- |
| 5 | **`Octagons_core`** | Relational octagons (`Hptmap_core`) over `Ival` and `binary64` | 40 | 0 / 33 / 0 / 2 | 307 + 211 | 3 | [README](./octagons-verified/README.md) · [TCB](./octagons-verified/TCB_AUDIT.md) |
| 8 | **`Gauges_core`** | Affine loop-counter gauges domain (`Hptmap_core`) | 35 | 0 / 21 / 1 / 6 | 384 + 310 + 3 | 2 | [README](./gauges-verified/README.md) · [TCB](./gauges-verified/TCB_AUDIT.md) |
| 10 | **`Equality_core`** | Symbolic expression equality (`Hptmap_core` reverse index + recursion) | 33 | 0 / 25 / 0 / 4 | 323 + 236 | 5 | [README](./equality-verified/README.md) · [TCB](./equality-verified/TCB_AUDIT.md) |
| 11 | **`Multidim_core`** | Multidimensional array & structure segmentations | 63 | 0 / 0 / 0 / 63 | 124 + 267 + 9 | 10 | [README](./multidim-verified/README.md) · [TCB](./multidim-verified/TCB_AUDIT.md) |
| 13 | **`MultidimGlue_core`** | `Hptmap_core` multi-base `multidim` glue & bounds invariants | 33 | 0 / 25 / 0 / 5 | 194 + 108 | 0 | [README](./multidim-glue-verified/README.md) · [TCB](./multidim-glue-verified/TCB_AUDIT.md) |
| 16 | **`Taint_core`** | `Hptmap_core` data/control taint domain & engine hooks | 42 | 2 / 22 / 1 / 11 | 296 + 129 | 6 | [README](./taint-verified/README.md) · [TCB](./taint-verified/TCB_AUDIT.md) |
| 18 | **`SymbolicLocs_core`** | `Hptmap_core` symbolic locations domain (`symbolic-locations`) | 34 | 0 / 22 / 5 / 3 | 227 + 202 | 5 | [README](./symbolic-locs-verified/README.md) · [TCB](./symbolic-locs-verified/TCB_AUDIT.md) |
| 22 | **`Traces_core`** | Trace graph & loop-stack domain (`traces`) | 111 (16) | 5 / 0 / 0 / 70 | 172 + 25 | 10 | [README](./traces-verified/README.md) · [TCB](./traces-verified/TCB_AUDIT.md) |
| 23 | **`Mthread_core`** | Concurrent `-mthread` interference engine and domain | 111 (13) | 6 / 0 / 3 / 68 | 164 + 47 | 9 | [README](./mthread-verified/README.md) · [TCB](./mthread-verified/TCB_AUDIT.md) |
| 28 | **`ApronGlue_core`** | Apron numerical glue, `Locations_product`, `Context_product` | 43 | 0 / 0 / 0 / 41 | 78 + 58 | 5 | [README](./apron-glue-verified/README.md) · [TCB](./apron-glue-verified/TCB_AUDIT.md) |
| 51 | **`GaugesTerm_core`** | Loop-counter termination over `Gauges_core`, WTO lexicographic measure, callgraph acyclicity, ACSL `loop variant` | 14 | 0 / 7 / 7 / 0 | 110 + 93 | 0 | [README](./gauges-term-verified/README.md) · [TCB](./gauges-term-verified/TCB_AUDIT.md) |

### Eva Interpreter, Partitioning, Interprocedural, ACSL, and Infrastructure

| # | Core | Scope | Ops | Classes | Statements | Catalog rows | Links |
| :-: | :--- | :--- | ---: | :-: | ---: | ---: | :--- |
| 7 | **`Engine_core`** | `Alarmset`, evaluation, transfer, and loop fixpoint solver | 11 | 9 / 0 / 0 / 0 | 175 + 457 | 2 | [README](./engine-verified/README.md) · [TCB](./engine-verified/TCB_AUDIT.md) |
| 9 | **`RichEngine_core`** | Proof-only interpreter/bridge model (pointers, floats, calls) | 18 | 0 / 0 / 0 / 18 | 104 + 234 | 0 | [README](./rich-engine-verified/README.md) · [TCB](./rich-engine-verified/TCB_AUDIT.md) |
| 12 | **`MemExec_core`** | Interprocedural call cache (`mem_exec.ml`) and recursion | 35 (3) | 2 / 0 / 1 / 24 | 76 + 45 | 3 | [README](./memexec-verified/README.md) · [TCB](./memexec-verified/TCB_AUDIT.md) |
| 15 | **`SubdividedEval_core`** | Non-linear expression subdivision and enumeration guards | 35 | 0 / 0 / 0 / 33 | 78 + 67 | 1 | [README](./subdivided-eval-verified/README.md) · [TCB](./subdivided-eval-verified/TCB_AUDIT.md) |
| 19 | **`LogicEval_core`** | ACSL term/predicate evaluation and specification transfer | 64 (14) | 3 / 0 / 10 / 33 | 151 + 69 | 13 | [README](./logic-eval-verified/README.md) · [TCB](./logic-eval-verified/TCB_AUDIT.md) |
| 21 | **`Partitioning_core`** | State partitioning (`slevel`), loop unrolling, `split-return`, WTO | 6 | 6 / 0 / 0 / 0 | 162 + 111 | 4 | [README](./partitioning-verified/README.md) · [TCB](./partitioning-verified/TCB_AUDIT.md) |
| 24 | **`DomainProduct_core`** | Reduced domain/value product, `Restrict`, `Domain_mode` | 48 (4) | 3 / 0 / 0 / 40 | 96 + 37 | 2 | [README](./domain-product-verified/README.md) · [TCB](./domain-product-verified/TCB_AUDIT.md) |
| 26 | **`EvalTransfer_core`** | `Valuation`-cached forward/backward evaluator & stmt transfer | 29 | 0 / 0 / 0 / 27 | 40 + 148 | 3 | [README](./eval-transfer-verified/README.md) · [TCB](./eval-transfer-verified/TCB_AUDIT.md) |
| 29 | **`LogicEvalExt_core`** | Extended ACSL floats, lifetimes, labels, per-behavior specs | 59 (7) | 3 / 0 / 4 / 45 | 84 + 50 | 7 | [README](./logic-eval-ext-verified/README.md) · [TCB](./logic-eval-ext-verified/TCB_AUDIT.md) |
| 31 | **`EvaInfra_core`** | AST/CFG automata, `Eval_typ`, `Widen`, queries, dispatch | 63 (23) | 0 / 0 / 0 / 32 | 107 + 14 | 14 | [README](./eva-infra-verified/README.md) · [TCB](./eva-infra-verified/TCB_AUDIT.md) |
| 36 | **`EvaGlue_core`** | Eva top-level glue, `Eval` monads, `-eva-precision`, adapter invariants | 54 (6) | 3 / 0 / 0 / 41 | 95 + 60 | 4 | [README](./eva-glue-verified/README.md) · [TCB](./eva-glue-verified/TCB_AUDIT.md) |
| 50 | **`EvaGap_core`** | Remaining Eva/kernel/`Mthread`/WTO gaps & 24 pure glue replacements | 148 (13) | 8 / 0 / 28 / 99 | 295 + 118 | 10 | [README](./eva-gap-verified/README.md) · [TCB](./eva-gap-verified/TCB_AUDIT.md) |

### WP, E-ACSL, CIL Front End, RTE, Dependence/Slicing, and Kernel Services

| # | Core | Scope | Ops | Classes | Statements | Catalog rows | Links |
| :-: | :--- | :--- | ---: | :-: | ---: | ---: | :--- |
| 32 | **`WpQed_core`** | Qed core, WP arith/bitwise/float (`cfloat.mlw`), `Typed` memory | 27 | 11 / 0 / 8 / 8 | 353 + 95 | 26 | [README](./wp-qed-verified/README.md) · [TCB](./wp-qed-verified/TCB_AUDIT.md) |
| 33 | **`Eacsl_core`** | E-ACSL typing, RAC translation, segment memory, float literals | 68 (14) | 0 / 0 / 2 / 52 | 168 + 88 | 10 | [README](./eacsl-verified/README.md) · [TCB](./eacsl-verified/TCB_AUDIT.md) |
| 34 | **`Cil_core`** | CIL front end: C99 typing, layout/bit-fields, const folding | 47 (11) | 1 / 0 / 6 / 29 | 121 + 109 | 13 | [README](./cil-verified/README.md) · [TCB](./cil-verified/TCB_AUDIT.md) |
| 35 | **`Rte_core`** | RTE alarm generation, `Alarms` predicates, trivial-alarm elision | 45 (10) | 6 / 0 / 1 / 26 | 80 + 192 + 1 | 6 | [README](./rte-verified/README.md) · [TCB](./rte-verified/TCB_AUDIT.md) |
| 37 | **`KernelSpec_core`** | Property status/`-report`, ghost non-interference, `Reduc` | 35 (10) | 9 / 0 / 0 / 16 | 82 + 92 | 9 | [README](./kernel-spec-verified/README.md) · [TCB](./kernel-spec-verified/TCB_AUDIT.md) |
| 38 | **`WpVc_core`** | WP CFG calculus, `\at` labels, `assigns` frames, tacticals | 65 (13) | 4 / 0 / 3 / 45 | 81 + 110 | 12 | [README](./wp-vc-verified/README.md) · [TCB](./wp-vc-verified/TCB_AUDIT.md) |
| 39 | **`WpRegionWhy3_core`** | WP Why3 theories (149 axioms), `-region`, `-alias` analyses | 55 (18) | 5 / 0 / 3 / 29 | 153 + 62 | 16 | [README](./wp-region-why3-verified/README.md) · [TCB](./wp-region-why3-verified/TCB_AUDIT.md) |
| 40 | **`AcslTyping_core`** | Kernel ACSL typechecker & logic elaboration | 47 (8) | 1 / 0 / 3 / 35 | 109 + 53 | 8 | [README](./acsl-typing-verified/README.md) · [TCB](./acsl-typing-verified/TCB_AUDIT.md) |
| 41 | **`CilTransform_core`** | `cabs2cil`, `-ulevel`, `-simplify-cfg`, `oneret`, `-inline-calls` | 42 (10) | 1 / 0 / 3 / 28 | 72 + 145 | 11 | [README](./cil-transform-verified/README.md) · [TCB](./cil-transform-verified/TCB_AUDIT.md) |
| 42 | **`WpBackend_core`** | WP nested-sequent tacticals, Why3 export, sessions, CFG facts | 47 (15) | 9 / 0 / 3 / 20 | 138 + 143 | 12 | [README](./wp-backend-verified/README.md) · [TCB](./wp-backend-verified/TCB_AUDIT.md) |
| 43 | **`FromPdgSlicing_core`** | `From`, `Pdg`, `Slicing`, `Sparecode`, `Impact`, and `Scope` | 75 (28) | 6 / 0 / 13 / 28 | 87 + 108 | 20 | [README](./from-pdg-slicing-verified/README.md) · [TCB](./from-pdg-slicing-verified/TCB_AUDIT.md) |
| 44 | **`EacslExt_core`** | Extended E-ACSL contracts, labels, temporal validity, C runtimes | 72 (29) | 0 / 0 / 2 / 41 | 130 + 15 | 28 | [README](./eacsl-ext-verified/README.md) · [TCB](./eacsl-ext-verified/TCB_AUDIT.md) |
| 45 | **`Parser_core`** | C & ACSL lexers, parsers, `-pp-annot`, `lexerhack` | 93 (37) | 7 / 0 / 24 / 24 | 213 + 53 | 11 | [README](./parser-verified/README.md) · [TCB](./parser-verified/TCB_AUDIT.md) |
| 46 | **`SpecializedPlugins_core`** | `Aorai`, `ACSL-Importer`, `Instantiate`, `Inout`, `Volatile`, `Loop`, `SecSlicing`, `Callgraph`, `ConstProp`, `Nonterm` | 116 (52) | 1 / 0 / 10 / 53 | 212 + 204 | 36 | [README](./specialized-plugins-verified/README.md) · [TCB](./specialized-plugins-verified/TCB_AUDIT.md) |
| 47 | **`Hptmap_core`** | Canonical Patricia tree maps/sets (`Hptmap`/`Hptset`) with `O(1)` sharing | 32 | 32 / 0 / 0 / 0 | 133 + 61 | 4 | [README](./hptmap-verified/README.md) · [TCB](./hptmap-verified/TCB_AUDIT.md) |
| 48 | **`KernelStdlibAux_core`** | Kernel `variadic/`, `analysis/`, `cil_printer`, and `share/libc/` | 203 (87) | 5 / 0 / 20 / 89 | 413 + 104 | 38 | [README](./kernel-stdlib-aux-verified/README.md) · [TCB](./kernel-stdlib-aux-verified/TCB_AUDIT.md) |
| 49 | **`WpGap_core`** | Remaining WP/Why3/Region/tactical/`Sigma`/`Caveat` frontiers | 48 (15) | 2 / 0 / 2 / 28 | 173 + 167 | 8 | [README](./wp-gap-verified/README.md) · [TCB](./wp-gap-verified/TCB_AUDIT.md) |

</details>
<!-- END GENERATED: stage-index -->

---

<!-- BEGIN GENERATED: defects (python tools/ledger/render_docs.py) -->
## Reported Defects

The [defect catalog](./docs/DEFECT_CATALOG.md) has `463` rows; `444` cite a GitHub issue (`443` distinct issues) and `19` cite none. On GitHub (`Harvester57/Frama-C-verification`, snapshot `2026-12-16`) there are `444` issues, `440` of them open: `152` labelled `soundness`, `107` `upstream-filed` and `337` `upstream-drafted`. `1` of these issues are cited by no catalog row.

The failure class is the label this project gave each row. `upstream-filed` records that a report was packaged or filed upstream and says nothing about its acceptance.

The ledger grades the rows of the stages' differential reports, which are not the catalog rows, and the rows written from a case of the package runs for an issue that no report lists (`2`). A row is `cli` when the ledger itself ran its reproducer and its control on stock Frama-C and each met an output that the stage commits, one of them being something the output must show. A row is `probe` when its stage's script was replayed, gave no source file to `frama-c`, and computes the mark of the row in a file that was read. An impact (soundness, crash, precision) and a reachability are computed for `193` rows, from the runs of [`ledger/package_runs.json`](./ledger/package_runs.json) for their issue; no other row has one.

| Evidence on record | Rows of the ledger |
| :--- | ---: |
| Tier `cli` | `355` |
| Tier `probe` | `7` |
| No tier | `129` |

`356` rows have a command line the ledger ran, and `328` have a call that their stage's own script made on a file only they name; the two are counted apart in the [evidence section](./docs/DEFECT_CATALOG.md#evidence-on-record) of the catalog.

| Catalog label | Rows |
| :--- | ---: |
| Soundness | `356` |
| Crash or undefined behaviour | `69` |
| Non-termination | `7` |
| Precision or functional | `24` |
| Rejects valid code | `4` |
| Other label | `3` |

See [`./docs/DEFECT_CATALOG.md`](./docs/DEFECT_CATALOG.md) for the complete catalog and [`./docs/verification_map.html`](./docs/verification_map.html) for an interactive map of the stages.
<!-- END GENERATED: defects -->

---

## Toolchain, TCB, and Scope Boundaries

- **Unified Track B stack:** Rocq `9.2.1`, `rocq-stdlib 9.2.0`, Flocq `4.2.2`, upstream CompCert `3.18`, OCaml `5.5.2`, Zarith `1.14`, GCC `14.2.0`, Clang `19.1.7`, and Python `>=3.14` (`pytest`, `ruff`, `mypy`).
<!-- BEGIN GENERATED: tcb-summary (python tools/ledger/render_docs.py) -->
- **Axiom discipline:** `0` `Admitted` and `0` `Axiom`/`Parameter`/`Conjecture` commands in the stage sources (computed). The stages' own `Print Assumptions` reports, relayed here and not recomputed, class `7,984` of `9,497` audited statements as closed under the global context, `1,310` as resting on `Stdlib.Reals` axioms only and `203` as resting on those axioms and CompCert `Events` parameters, with `0` unexpected axioms. `0` of the `51` reports do not match the committed sources, and some stages also accept `ProofIrrelevance.proof_irrelevance`. The per-stage table is in [`./docs/TCB_AND_BRIDGES.md`](./docs/TCB_AND_BRIDGES.md).
- **Extraction realizations:** `7,808` extraction directives replace Rocq definitions by unchecked OCaml text. Of `199` distinct realizations, `4` do not compute their Rocq definition on every argument; `0` uses of them reach committed extracted OCaml (stages concerned: `0`), and `0` further cases are not settled. See [`./docs/TCB_AND_BRIDGES.md`](./docs/TCB_AND_BRIDGES.md#extraction-realizations).
<!-- END GENERATED: tcb-summary -->
- **Audited shims:** hand-written OCaml and C files are linked with the extracted code (Zarith bindings, and IEEE-754 operations through `<fenv.h>` for the stages that compute on floats). Their sizes, digests and the stages sharing each file are in [`./docs/TCB_AND_BRIDGES.md`](./docs/TCB_AND_BRIDGES.md).
- **Use inside Frama-C and remaining TCB:** what the verified fork does with each extracted operation is measured over its own test suites only (row *Use inside Frama-C* of the table at the top). No proof covers the patched Frama-C wiring sites, the hand-written OCaml domain adapters, the optional `apron` opam packaging, RTE's Eva-based alarm filtering, unpatched Frama-C code, or external SMT solvers.

Full per-stage axiom counts, CompCert bridges, and caveats live in [`./docs/TCB_AND_BRIDGES.md`](./docs/TCB_AND_BRIDGES.md). Workspace rules live in [`./AGENTS.md`](./AGENTS.md), and stage design plans live under [`./docs/`](./docs/PLAN_DROPIN_INTEGRATION.md).

---

## Quick Start (Windows PowerShell)

### 1. Host Unit Tests & Linters

Validates all checked-in proof/diff reports, Rocq/OCaml source hygiene, LF line endings, and Markdown relative links across all stages, `dropin-integration`, `cil-clight-bridge`, `wp-why3-proofcheck`, `realworld-benchmark`, `aes128-case-study`, `p384-case-study`, `sha3-kdf-case-study`, `mlkem1024-case-study`, and `ecgdsa-case-study`:

```powershell
$env:PYTHONIOENCODING = "utf-8"
python -m pytest -n auto
$tests = (Resolve-Path "*-verified/tests","dropin-integration/tests","cil-clight-bridge/tests","wp-why3-proofcheck/tests","realworld-benchmark/tests","aes128-case-study/tests","p384-case-study/tests","sha3-kdf-case-study/tests","mlkem1024-case-study/tests","ecgdsa-case-study/tests").Path
python -m ruff check $tests
python -m ruff format --check $tests
python -m mypy $tests
```

### 2. Offline Proof Replay & Live Frama-C Differential Suites

All proof and differential runs execute offline (`--network=none`) via `docker create` + `docker cp` + `docker start -a` + `docker rm -f` (no `-v` bind mounts on OneDrive). See [`./docs/DOCKER_REPRODUCTION.md`](./docs/DOCKER_REPRODUCTION.md) for image build commands, multi-theory staging recipes, and `$env:FRAMAC_DOCKER_TESTS="1"` integration replay.
