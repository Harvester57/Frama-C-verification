# Frama-C Formal Verification of Abstract Domains

Machine-checked formal verification of core abstract domains, builtins, interpreter/engine layers, WP/Qed/Why3/Region/Alias, VC tacticals, and WP backend export/pipeline/CFG services, the E-ACSL runtime assertion checker, the C/ACSL lexer/parser and CIL front end plus kernel AST transformations, the RTE alarm generator, the Eva top-level glue, kernel ACSL typing/specification services, hash-consed Patricia maps/sets (`Hptmap`/`Hptset`), kernel variadic translation, shared analyses, AST printing, and `share/libc` ACSL contracts, the `From`/`Pdg`/`Slicing`/`Sparecode`/`Impact`/`Scope` dependence-and-slicing plug-ins, and ten specialized analysis and transformation plug-ins (`Aorai`, `ACSL-Importer`, `Instantiate`, `Inout`, `Volatile`, `Loop Analysis`, `Security Slicing`, `Callgraph`, `Constant Propagation`, and `Nonterm`) from [Frama-C](https://frama-c.com/) (`34.0~beta` / `35.0~~dev`) across **48 staged theories**. Every stage is proved sound in Rocq `9.2` with zero `Admitted` and zero custom axioms, bridged directly to upstream CompCert `3.18` C99/`Clight` semantics (and pure `O(changed)` Patricia trees on Stage 47), extracted to native OCaml `5.5`, and cross-checked against live Frama-C and four-way `gcc`/`clang` C99 ground-truth oracles.

| Metric | Value | Reference |
| :--- | :--- | :--- |
| **Verified stages** | `48` (`32` Eva + `4` WP + `2` E-ACSL + `2` CIL + `1` RTE + `5` Kernel + `2` Analysis/Slicing Plugins) | [Verified Domains](#verified-domains-48-stages) |
| **Exported operations** | `3,470` (`2,952` verified + `518` `_upstream`/`_buggy` models) | Per-stage `rocq_report.json` |
| **Machine-checked statements** | `14,243` (`7,776` Theorems + `6,467` Lemmas; `+ 13` Corollaries) | `0` `Admitted`, `0` custom axioms ([TCB](./docs/TCB_AND_BRIDGES.md)) |
| **Confirmed live defects** | `439` (`338` soundness, `65` crash/UB, `7` hangs, `25` precision/functional, `4` valid C99 rejected) | [Defect Catalog](./docs/DEFECT_CATALOG.md) |
| **Live drop-in fixes** | `203` distinct live issues eliminated end-to-end on one 28-core unified v5 build (`34` Eva + `14` kernel-probe + `29` Non-Eva + `52` v4 + `74` v5; `0` crashes, `0` regressions) | [Unified v5 report](./dropin-integration/v5_patch/README.md) |
| **Upstream regression suites** | `2,483 / 2,581` upstream tests identical across `45` Frama-C suites (`+91` soundness fixes, `+7` precision, `0` unexpected regressions) | [Unified v4](./dropin-integration/reports/unified_dropin_report.json) · [Unified v5](./dropin-integration/reports/v5_dropin_report.json) |

---

## Drop-In Integration in Live Frama-C

Beyond standalone verified cores, [`./dropin-integration/`](./dropin-integration/README.md) runs **28 extracted Rocq-verified OCaml cores** inside live Frama-C `35.0~~dev` (`438c6df4c2`) across six strictly composable layers culminating in the **Unified v5** binary ([`./dropin-integration/v5_patch/README.md`](./dropin-integration/v5_patch/README.md)), eliminating **203 distinct live GitHub issues** with `0` crashes and `0` unexpected regressions across `2,581` upstream `ptests` cases (`45` suites):

- **Track 1 — Zero-fork Eva domain plugins** ([`./dropin-integration/README.md`](./dropin-integration/README.md)): Eight plugins (`verified-sign`, `verified-equality` with the `#198` `Alarmset.all` fix, `verified-taint`, `verified-symbolic-locs`, `verified-octagon`, `verified-gauges`, `verified-bitwise`, and `verified-multidim`) load via `-load-module` as first-class `-eva-domains`. They eliminate **30 live Eva issues** (plus `2` native `multidim` crashes), pass `11/11` upstream domain tests (`octagon`, `gauges`, `bitwise`, `multidim`), and keep per-domain median overhead at `1.01x`–`1.03x` (`verified-multidim`, `verified-bitwise`, `verified-equality`, `verified-sign`, `verified-gauges`, and `verified-octagon` are backed by `Hptmap_core` canonical Patricia trees with weak hash-consing and verified O(1) `(==)` subtree sharing).
- **Track 2 — Source-level kernel replacement** ([`./dropin-integration/kernel_patch/`](./dropin-integration/kernel_patch/verified-kernel.patch)): A 13-file patch routes `Int_interval`, `Int_val`, `Ival`, `Fval` (`Float_interval`), `Cvalue.V_Or_Uninitialized`, `Offsetmap`, `Locations`, `Lmap`, `Lmap_bitwise`, and `Base` to `Ival_core`, `Fval_core`, `BuiltinsFloat_core`, `Cvalue_core`, `Offsetmap_core`, and `Model_core`. All `23/23` kernel probes pass (`0` unsound), `#4` and `#106` are fixed at the Eva level, and `668/671` upstream `plugins/eva/tests/{value,float,builtins}` are byte-identical (`+3` classified `#7` soundness fixes on `offsetmap.{0,1,2}`, `0` unexpected regressions).
- **Non-Eva verified subsystem patch** ([`./dropin-integration/non_eva_patch/`](./dropin-integration/non_eva_patch/README.md)): A strictly disjoint 23-file patch linking `frama-c.verified_non_eva_cores` (`Rte_core`, `AcslTyping_core`, `Cil_core`, `CilTransform_core`, `WpQed_core`, `WpVc_core`, `WpRegionWhy3_core`) fixes **29/29** targeted RTE (`#192`–`#197`), ACSL (`#236`–`#240`, `#298`), CIL/CilTransform (`#199`–`#202`, `#210`, `#211`, `#243`–`#245`), and WP/Qed/Why3 (`#162`/`#164`, `#165`, `#221`, `#231`–`#233`, `#235`, `#282`) issues (`0` control regressions; `318/324` upstream RTE + WP tests byte-identical + `6` classified soundness fixes, `0` unexpected regressions).
- **Eva engine hooks & Unified v3/v4 stack** ([`./dropin-integration/engine_patch/`](./dropin-integration/engine_patch/README.md), [`./dropin-integration/unified_patch/`](./dropin-integration/unified_patch/README.md), [`./dropin-integration/v4_patch/`](./dropin-integration/v4_patch/README.md)): The 8-file engine patch (`#34`, `#48` via `Taint_core`) plus `v4_patch` (`frama-c.verified_v4_cores`: `Parser_core`, `KernelSpec_core`, `WpBackend_core`, `FromPdgSlicing_core`) compose read-only into a 25-core binary eliminating **129 distinct live GitHub issues** (`34` Eva + `14` kernel-probe + `29` Non-Eva + `52` v4 across `#212`–`#215`, `#222`–`#226`, `#299`–`#341`), passing `107/107` simultaneous 8-domain cross-layer cases, `2,147/2,207` upstream tests across `19` suites byte-identical (`+54` soundness fixes, `+6` precision, `0` unexpected regressions), and `0/768` C99 corpus soundness misses.
- **Unified Drop-In v5 layer (`Eacsl_core`, `EacslExt_core`, `SpecializedPlugins_core`)** ([`./dropin-integration/v5_patch/README.md`](./dropin-integration/v5_patch/README.md), [`./dropin-integration/v5_patch/TCB_AUDIT.md`](./dropin-integration/v5_patch/TCB_AUDIT.md)): Layers `frama-c.verified_v5_cores` read-only on top of Unified v4 (`28` wired cores in one `50.5 s` rebuild; `200` routed Rocq symbols + 12 C runtime theorem correspondences), eliminating **74 additional live GitHub issues** (`#182`–`#191`, `#254`–`#281`, `#342`–`#377`, bringing the unified total to **203 live issues**) across E-ACSL OCaml + `segment`/`bittree` C runtimes (`gcc`/UBSan/`clang`), `Aorai`, `Instantiate`, `ACSL-Importer`, `Inout`, `Callgraph`, `Loop Analysis`, `Nonterm`, `Volatile`, `Security Slicing`, and `Constant Propagation` (`88/88` defect witnesses sound, `77/77` controls sound, `144/144` v4 compatibility checks passing, `336/374` upstream tests identical across `26` suites + `37` soundness fixes + `1` precision, `0` unexpected regressions).
- **Full-stack C99 verification & CompCert 3.18 compilation (`cil-clight-bridge` / `fc-certc`)** ([`./cil-clight-bridge/README.md`](./cil-clight-bridge/README.md), [`./cil-clight-bridge/TCB_AUDIT.md`](./cil-clight-bridge/TCB_AUDIT.md)): Connects Unified Drop-In (`frama-c-verified`) directly to stock CompCert `3.18` (`ccomp`, zero forks) through the Rocq `9.2` extracted `CilClightBridge_core` translation validator and verified AST normalizers (`22` exported ops, `283` proved statements: `89` Theorems + `194` Lemmas, `0` `Admitted`, `0` custom axioms, `9` adversarial divergence witnesses, `-130` LoC OCaml normalizer TCB removed, plus the post-fixpoint `CertifiedEvaChecker` over `Clight`). Certifies `5/5` flagship C99 reference modules (ChaCha20, binary TLV parser, IEEE-754 flight PID controller, WP-verified ring buffer, WP-verified `memset`/`memmove`/`memcmp`/`strnlen`: `30/30` validated functions, `20/30` TCB-reduced via `CertifiedEvaChecker`) plus `3/3` verbatim real-world open-source C modules (TweetNaCl, musl `string`, OSCS PowerWindow: `29/29` validated functions), with `0` unproved alarms, `100%` bit-exact 4-way `gcc`/`clang` oracle parity, JSON + offline HTML Assurance Certificates, and fail-closed adversarial rejections (`0` binaries emitted).
- **Real-world C benchmark campaign (`realworld-benchmark`)** ([`./realworld-benchmark/README.md`](./realworld-benchmark/README.md), [`./realworld-benchmark/SOUNDNESS_TRIAGE.md`](./realworld-benchmark/SOUNDNESS_TRIAGE.md), [`./realworld-benchmark/SCALING_PROFILE.md`](./realworld-benchmark/SCALING_PROFILE.md)): Reproducible offline head-to-head benchmark comparing vanilla Frama-C `35.0~~dev` against Unified Drop-In across **19 real-world open-source C codebases** (`440` to `52,650` LoC; `270,260` raw LoC, `76,024` CIL statements, `2,802` functions). Demonstrates `1.0445x` median wall overhead (`1.0244x` RSS) on `core-eva-rte` (`19/19`) and `1.0193x` on `wp-and-slicing` (`8/8`), confirms real-world live fixes (`#192` restoring 229 dropped `float_to_int` checks, `#194`, `#198`, `#212`/`#214`, `#243`, `#59`), and produced the per-domain scaling profile that motivated the `Hptmap_core` Stage B/C migrations.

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
      + C99 gcc/clang Oracle]    compare live vs. Frama-C and 4-way gcc/clang C99 executions
```

1. **Concretization-only proofs:** Every exported operation preserves canonical well-formedness (`wf`) and soundness (`gamma`) with zero `Admitted` and automated `Print Assumptions` audits.
2. **Formal negative witnesses:** Every confirmed live bug is paired with a closed Rocq refutation (`refute_buggy_*`) and verified fix (`fixed_*_satisfies_spec`).
3. **Direct CompCert `3.18` bridges:** Zero manual CompCert mirrors — proofs import upstream `coq-compcert.3.18` directly (details in [`./docs/TCB_AND_BRIDGES.md`](./docs/TCB_AND_BRIDGES.md)).
4. **Native OCaml extraction & live oracles:** Extracted code is checked for zero `Obj.magic`, `assert false`, `==`, and mutable references, then tested against live Frama-C and four-way (`gcc`/`clang`, `-O0`/`-O2`, ASan/UBSan) C99 oracles.

> On Stage 1 (`Ival_core`), we compared Cameleer/Why3 (Track A: `18` math axioms, `638s`) head-to-head against Rocq `9.2` (Track B: `0` axioms, `29s`, tighter bitwise/shift precision) and standardized on Track B; see [`./ival-verified/COMPARISON.md`](./ival-verified/COMPARISON.md).

---

## Verified Domains (48 Stages)

### Eva Value, Memory, Initialization, and Builtins

| # | Core | Scope | Ops | Statements | Defects | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 1 | **`Ival_core`** | Integer congruence intervals (`Int_interval`, Track A & B) | 32 | 294 | 3 | [README](./ival-verified/README.md) · [Comparison](./ival-verified/COMPARISON.md) |
| 2 | **`Fval_core`** | IEEE-754 `binary32`/`binary64` intervals (`Float_interval`) | 45 | 433 | 3 | [README](./fval-verified/README.md) · [TCB](./fval-verified/TCB_AUDIT.md) |
| 3 | **`Offsetmap_core`** | Bit-level periodic memory slices (`V_Offsetmap`, LE & BE) | 66 | 471 | 4 | [README](./offsetmap-verified/README.md) · [TCB](./offsetmap-verified/TCB_AUDIT.md) |
| 4 | **`Cvalue_core`** | Unified `Ival`, `Cvalue.V`, forward/backward transfer | 106 | 637 | 9 | [README](./cvalue-verified/README.md) · [TCB](./cvalue-verified/TCB_AUDIT.md) |
| 6 | **`Model_core`** | Whole-program `Memory_zone`, `Locations`, `Lmap`, `Cvalue.Model` | 116 | 695 | 11 | [README](./model-verified/README.md) · [TCB](./model-verified/TCB_AUDIT.md) |
| 14 | **`BitwiseOffsm_core`** | `Hptmap_core` bit-level offsetmap domain (`-eva-domains bitwise`) | 63 | 225 | 7 | [README](./bitwise-offsm-verified/README.md) · [TCB](./bitwise-offsm-verified/TCB_AUDIT.md) |
| 17 | **`BuiltinsMem_core`** | `memcpy`/`memmove`/`memset`, string search, `malloc`/`free` | 48 | 421 | 8 | [README](./builtins-mem-verified/README.md) · [TCB](./builtins-mem-verified/TCB_AUDIT.md) |
| 20 | **`InitScoping_core`** | Global/`-lib-entry` initialization and escaping-local scoping | 43 | 237 | 6 | [README](./init-scoping-verified/README.md) · [TCB](./init-scoping-verified/TCB_AUDIT.md) |
| 25 | **`BuiltinsFloat_core`** | Float/transcendental/split/watch builtins, `IEEE754.ml` | 35 | 271 | 5 | [README](./builtins-float-verified/README.md) · [TCB](./builtins-float-verified/TCB_AUDIT.md) |
| 27 | **`InoutSign_core`** | `Sign` (`Hptmap_core` backed), `FMapAVL` `Simple_memory`, `Inout`, and `Hcexprs` | 103 | 324 | 4 | [README](./inout-sign-verified/README.md) · [TCB](./inout-sign-verified/TCB_AUDIT.md) |
| 30 | **`Numerors_core`** | Floating-point rounding-error domain (`-eva-domains numerors`) | 50 | 203 | 10 | [README](./numerors-verified/README.md) · [TCB](./numerors-verified/TCB_AUDIT.md) |

### Eva Relational, Symbolic, Array, Taint, Trace, Concurrency, and Apron Domains

| # | Core | Scope | Ops | Statements | Defects | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 5 | **`Octagons_core`** | Relational octagons (`Hptmap_core` backed) over `Ival` and `binary64` floats | 137 | 510 | 3 | [README](./octagons-verified/README.md) · [TCB](./octagons-verified/TCB_AUDIT.md) |
| 8 | **`Gauges_core`** | Affine loop-counter gauges domain (`Hptmap_core` backed; `gauges_domain.ml`) | 125 | 689 | 2 | [README](./gauges-verified/README.md) · [TCB](./gauges-verified/TCB_AUDIT.md) |
| 10 | **`Equality_core`** | Symbolic expression equality (`Hptmap_core` Patricia + `EqCexp`, recursion) | 126 | 514 | 5 | [README](./equality-verified/README.md) · [TCB](./equality-verified/TCB_AUDIT.md) |
| 11 | **`Multidim_core`** | Multidimensional array & structure segmentations | 63 | 391 | 10 | [README](./multidim-verified/README.md) · [TCB](./multidim-verified/TCB_AUDIT.md) |
| 13 | **`MultidimGlue_core`** | `Hptmap_core` multi-base `multidim` glue, bounds, and referer invariants | 94 | 265 | — | [README](./multidim-glue-verified/README.md) · [TCB](./multidim-glue-verified/TCB_AUDIT.md) |
| 16 | **`Taint_core`** | Data/control taint domain, recursion, and Eva engine hooks | 100 | 270 | 6 | [README](./taint-verified/README.md) · [TCB](./taint-verified/TCB_AUDIT.md) |
| 18 | **`SymbolicLocs_core`** | Symbolic locations domain (`-eva-domains symbolic-locations`) | 85 | 289 | 5 | [README](./symbolic-locs-verified/README.md) · [TCB](./symbolic-locs-verified/TCB_AUDIT.md) |
| 22 | **`Traces_core`** | Trace graph & loop-stack domain (`-eva-domains traces`) | 111 | 197 | 10 | [README](./traces-verified/README.md) · [TCB](./traces-verified/TCB_AUDIT.md) |
| 23 | **`Mthread_core`** | Concurrent `-mthread` interference engine and domain | 111 | 211 | 9 | [README](./mthread-verified/README.md) · [TCB](./mthread-verified/TCB_AUDIT.md) |
| 28 | **`ApronGlue_core`** | Apron numerical glue, `Locations_product`, `Context_product` | 43 | 136 | 5 | [README](./apron-glue-verified/README.md) · [TCB](./apron-glue-verified/TCB_AUDIT.md) |

### Eva Interpreter, Partitioning, Interprocedural, ACSL, and Infrastructure

| # | Core | Scope | Ops | Statements | Defects | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 7 | **`Engine_core`** | `Alarmset`, evaluation, transfer, and loop fixpoint solver | 64 | 628 | 2 | [README](./engine-verified/README.md) · [TCB](./engine-verified/TCB_AUDIT.md) |
| 9 | **`RichEngine_core`** | Pointer/float memory, calls, `switch`, composites, octagon product | 12 | 338 | 0 | [README](./rich-engine-verified/README.md) · [TCB](./rich-engine-verified/TCB_AUDIT.md) |
| 12 | **`MemExec_core`** | Interprocedural call cache (`mem_exec.ml`) and recursion unrolling | 34 | 121 | 3 | [README](./memexec-verified/README.md) · [TCB](./memexec-verified/TCB_AUDIT.md) |
| 15 | **`SubdividedEval_core`** | Non-linear expression subdivision and finite-enumeration guards | 34 | 145 | 1 | [README](./subdivided-eval-verified/README.md) · [TCB](./subdivided-eval-verified/TCB_AUDIT.md) |
| 19 | **`LogicEval_core`** | ACSL term/predicate evaluation and specification transfer | 64 | 220 | 13 | [README](./logic-eval-verified/README.md) · [TCB](./logic-eval-verified/TCB_AUDIT.md) |
| 21 | **`Partitioning_core`** | State partitioning (`slevel`), loop unrolling, `split-return`, WTO | 60 | 273 | 4 | [README](./partitioning-verified/README.md) · [TCB](./partitioning-verified/TCB_AUDIT.md) |
| 24 | **`DomainProduct_core`** | Reduced domain/value product, `Restrict`, `Domain_mode` | 47 | 133 | 2 | [README](./domain-product-verified/README.md) · [TCB](./domain-product-verified/TCB_AUDIT.md) |
| 26 | **`EvalTransfer_core`** | `Valuation`-cached forward/backward evaluator & stmt transfer | 28 | 188 | 3 | [README](./eval-transfer-verified/README.md) · [TCB](./eval-transfer-verified/TCB_AUDIT.md) |
| 29 | **`LogicEvalExt_core`** | Extended ACSL floats, lifetimes, labels, per-behavior specs | 59 | 134 | 7 | [README](./logic-eval-ext-verified/README.md) · [TCB](./logic-eval-ext-verified/TCB_AUDIT.md) |
| 31 | **`EvaInfra_core`** | AST/CFG automata, `Eval_typ`, `Widen`, queries, results, dispatch | 63 | 121 | 14 | [README](./eva-infra-verified/README.md) · [TCB](./eva-infra-verified/TCB_AUDIT.md) |
| 36 | **`EvaGlue_core`** | Eva top-level glue: `Alarmset`, `Eval` monads and alarm emission, domain product, `Equality_domain.coop_eval`, `-eva-precision`; drop-in adapter invariants and the verified `#198` fix | 54 | 155 | 4 | [README](./eva-glue-verified/README.md) · [TCB](./eva-glue-verified/TCB_AUDIT.md) |

### WP, E-ACSL, CIL Front End, RTE, Dependence/Slicing, and Kernel Services

| # | Core | Scope | Ops | Statements | Defects | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 32 | **`WpQed_core`** | Qed core, WP arith/bitwise/float (`cfloat.mlw`), `Typed`/`Typed+ref`/`Typed+cast` | 148 | 448 | 26 | [README](./wp-qed-verified/README.md) · [TCB](./wp-qed-verified/TCB_AUDIT.md) |
| 33 | **`Eacsl_core`** | E-ACSL typing, RAC translation, segment memory, float literals | 68 | 256 | 10 | [README](./eacsl-verified/README.md) · [TCB](./eacsl-verified/TCB_AUDIT.md) |
| 34 | **`Cil_core`** | CIL front end: C99 typing, layout and bit-fields, constant folding, initializers, `const` substitution | 47 | 230 | 13 | [README](./cil-verified/README.md) · [TCB](./cil-verified/TCB_AUDIT.md) |
| 35 | **`Rte_core`** | RTE plug-in alarm generation and `Alarms` predicates: soundness, exactness, flag monotonicity, trivial-alarm elision | 45 | 272 | 6 | [README](./rte-verified/README.md) · [TCB](./rte-verified/TCB_AUDIT.md) |
| 37 | **`KernelSpec_core`** | Property-status consolidation and `-report`, ghost-code non-interference, generated contracts (`populate_spec`, `infer_assigns`, asm), Reduc `value2acsl` | 34 | 135 | 9 | [README](./kernel-spec-verified/README.md) · [TCB](./kernel-spec-verified/TCB_AUDIT.md) |
| 38 | **`WpVc_core`** | WP CFG calculus, `\at` label normalization and `assigns` frames, sequent simplifiers, WP tacticals | 65 | 191 | 12 | [README](./wp-vc-verified/README.md) · [TCB](./wp-vc-verified/TCB_AUDIT.md) |
| 39 | **`WpRegionWhy3_core`** | WP Why3 standard theories (11 files, 149 axioms), Region analysis (`-region`, `-wp-model region`/`zeroalias`/`eva`), Alias analysis (`-alias`) | 55 | 190 | 16 | [README](./wp-region-why3-verified/README.md) · [TCB](./wp-region-why3-verified/TCB_AUDIT.md) |
| 40 | **`AcslTyping_core`** | Kernel ACSL typechecker & logic elaboration (`logic_typing`, `logic_utils`, `logic_const`, `logic_env`, `logic_builtin`) | 47 | 162 | 7 | [README](./acsl-typing-verified/README.md) · [TCB](./acsl-typing-verified/TCB_AUDIT.md) |
| 41 | **`CilTransform_core`** | CIL lowering (`cabs2cil`), `-ulevel` loop unfolding, `-simplify-cfg`, `oneret`, `mergecil`/`rmtmps`, `-inline-calls`, `contract_special_float`, `clone`/`filter` | 42 | 217 | 11 | [README](./cil-transform-verified/README.md) · [TCB](./cil-transform-verified/TCB_AUDIT.md) |
| 42 | **`WpBackend_core`** | WP back end: nested-sequent step selection & tacticals, Why3 export (overloads, builtin theory scopes, triggers, `-wp-model real` C99 float literals), multi-behavior status, session JSON, prover cache, `asm goto`/`goto`-cycle/constructor CFG facts | 47 | 281 | 12 | [README](./wp-backend-verified/README.md) · [TCB](./wp-backend-verified/TCB_AUDIT.md) |
| 43 | **`FromPdgSlicing_core`** | `From` (`-deps`/`-calldeps`), `Pdg` (post-dominators, ctrl/data/addr edges), `Slicing`, `Sparecode`, `Impact`, and `Scope` (`Datascope`/`Zones`/`Defs`) | 75 | 195 | 20 | [README](./from-pdg-slicing-verified/README.md) · [TCB](./from-pdg-slicing-verified/TCB_AUDIT.md) |
| 44 | **`EacslExt_core`** | Extended E-ACSL: contracts, `\at` labels, exit points/injector, logic functions/arrays, inductive predicates, `interlang`, memory tracking, temporal validity, Patricia-trie/`bittree` & libc runtimes | 72 | 146 | 28 | [README](./eacsl-ext-verified/README.md) · [TCB](./eacsl-ext-verified/TCB_AUDIT.md) |
| 45 | **`Parser_core`** | C & ACSL lexer/parser front end (`clexer`, `cparser`, `logic_preprocess` `-pp-annot`, `logic_lexer`, `logic_parser`, `errorloc`, `lexerhack`, `parse_env`) | 93 | 264 | 11 | [README](./parser-verified/README.md) · [TCB](./parser-verified/TCB_AUDIT.md) |
| 46 | **`SpecializedPlugins_core`** | Ten specialized plug-ins: `Aorai` (Buchi/YA-to-ACSL, `Bool3`, guard simplification), `ACSL-Importer`, `Instantiate` (`memcpy`/`memmove`/`memset`/`memcmp`/`calloc`), `Inout`, `Volatile`, `Loop Analysis`, `Security Slicing`, `Callgraph`, `Constant Propagation`, and `Nonterm` | 116 | 416 | 36 | [README](./specialized-plugins-verified/README.md) · [TCB](./specialized-plugins-verified/TCB_AUDIT.md) |
| 47 | **`Hptmap_core`** | Canonical big-endian Patricia tree map and set core (`Hptmap`/`Hptset`) with zig-zag `Z` keys, parametric `fast_eq` `O(1)` subtree sharing, weak-table hash-consed OCaml adapter, and `O(changed)` scaling | 94 | 191 | 4 | [README](./hptmap-verified/README.md) · [TCB](./hptmap-verified/TCB_AUDIT.md) |
| 48 | **`KernelStdlibAux_core`** | Kernel variadic AST translator (`variadic/`), shared kernel analyses (`analysis/`, `filecheck.ml`), C/ACSL AST printer (`ast_printing/`), and Frama-C `share/libc/` ACSL contracts & stubs (232 files, 43.5k LoC) | 201 | 510 | 38 | [README](./kernel-stdlib-aux-verified/README.md) · [TCB](./kernel-stdlib-aux-verified/TCB_AUDIT.md) |

*Note: `MultidimGlue_core` upgrades 8 of `Multidim_core`'s 10 defects to full exported-op theorems without double-counting; `Equality_core` includes `#181` surfaced during drop-in integration (plus kernel crash `#180` counted separately in the 439-defect total); `EvaGlue_core` includes `#198`, surfaced by the unified drop-in full-stack check; `AcslTyping_core` lists the `7` defects replayed in its `diff_report.json` (`#236`–`#242`), while its live occurs-check hang `#298` (filed during audit hardening and ruled out by `AcslUnify.occurs_no_unifier`) is counted in the 439-defect total.*

---

## Concrete Payoff: 439 Confirmed Live Defects

Across all 48 stages and live drop-in integration, formal specification and differential testing uncovered and reproduced **439 unique live defects** in Frama-C (`34.0~beta` / `35.0~~dev`), each tracked on GitHub (`Harvester57/Frama-C-verification`) and refuted by a Rocq negative-witness or unification-soundness theorem:

| Failure Class | Count | Representative Examples |
| :--- | ---: | :--- |
| **Soundness** | `338` | `Ival.c_rem` returns `Bottom` (`#2`); `Fval.backward_cast` drops `+/-inf` (`#4`); `Fval.pow` drops `pow(NaN, 0) = 1` (`#106`); `Taint` `Mem_exec`/`slevel` drops taint (`#34`, `#48`); `Wp.Cfloat` collapses `-0.0` to `+0.0` (`#162`) and `cfloat.mlw` derives `False` on `NaN` (`#165`); `WP` `membytes` `memcpy` passes end index as length (`#282`), `Region` separates `&s.a` from `s.a` (`#283`), drops global initializers/uintptr/bytecopy pointers (`#285`–`#287`), `MemVal` turns Eva may-facts into must-facts (`#289`), `Alias` drops struct copies, union members, global summaries, and depth-2 loop joins (`#293`–`#297`), and `WpBackend` applies nested branch hypotheses globally (`#299`), collides overloaded logic names (`#301`), parses hex floats as `0` under `-wp-model real` (`#305`), consolidates multi-behavior goals on one proved behavior (`#306`), omits `asm goto` CFG edges (`#308`), marks backward `goto` cycles trivially terminating (`#309`), and ignores constructor writes before `main` (`#310`); `ACSL` `numeric_coerce` strips `(double)0.1` (`#236`) and `(_Bool)2` (`#240`), and `pxor` reduces `\true ^^ q` to `\true` (`#237`); `CIL` `?:` drops `tresult` conversion (`#243`), `-simplify-cfg` mis-dispatches `default` (`#245`), `-ulevel` skips `LoopEntry`/invariants (`#246`, `#250`), `-inline-calls` misbinds `Pre` and drops `requires` (`#247`, `#253`), and `contract_special_float` drops NaN behaviors/assigns (`#248`, `#249`); `Parser` `/*@*/` and `#line "foo\\"` silently delete C code/ACSL (`#331`), `Cparser` misparses `int (T)` as `int T` (`#333`), default `-pp-annot` enables `//@ ... */` comment-to-code injection (`#336`) and `__FC_UTF8_` sentinel rewriting/`-P` line drops (`#337`), `Logic_lexer` splits `\x041` to `1025` (`#338`) and eats `requires` after `check` (`#339`), and `Logic_parser` drops `loop assigns` / unloaded-extension contracts (`#340`) and erases unary `+` in `sizeof(+c)` (`#341`); `E-ACSL` truncates float literals (`#182`), drops `\exists` conjuncts (`#191`), returns uninitialized `pt_lookup` (`#274`), omits bittree bounds (`#275`), and launders dangling pointers (`#272`); `From`/`Pdg`/`Slicing`/`Sparecode`/`Impact`/`Scope` array `CompoundInit` (`#311`, `#317`), nested-loop `-slice-return` miscompilation (`#316`), indirect-call undeclared `p` (`#318`), `Sparecode` ABI/`-sparecode-no-annot` (`#322`–`#323`), `Impact` callee `InCtrl`/`InImpl`/zone overwrite (`#326`–`#328`), and `-eva-remove-redundant-alarms` false-`Valid` on behavior-guarded asserts and `Asm` (`#329`); `SpecializedPlugins` `Aorai` `swap_rel`/`simplifyClauses` XNOR/inverted init inequalities/nested-loop exit (`#342`–`#350`), `Instantiate` `memmove` missing `\old` (`#351`), `memset` `char[N]` alignment & `_Bool` (`#352`), `memcmp` padding/float (`#353`), `calloc` count (`#354`), `ACSL-Importer` `for`-`continue` unroll & `\at(x, Pre/Init)` scoping (`#356`–`#357`), `Inout` non-terminating subcall/array `CompoundInit`/volatile (`#359`–`#362`), `Loop Analysis` `not_cond`/wraparound/`do-while` (`#365`–`#367`), `Nonterm` `goto` loops/`-nonterm-dead-code` (`#369`–`#370`), `Volatile` `L_PATH` conflation (`#371`–`#372`), `Security Slicing` dropped `E_addr`/`InCtrl`/`Top` (`#373`–`#374`), and `Constant Propagation` volatile/12-digit float/UB/heap folding (`#375`–`#377`); `Hptmap` `replace` breaks Patricia canonicality (`is_empty=false` and `intersects=true` on empty maps, `#416`) and `replace_key` hardcodes `~symmetric:true ~idempotent:true` (`#417`); `KernelStdlibAux` `variadic` scanset/mutable-string/negative-precision/ghost `va_start`/`%zd` (`#410`–`#412`, `#414`–`#415`), `analysis` `destructors` switch-label steal / `undefined_sequence` `faddrof` / `bit_utils` / `exn_flow` / `logic_deps` (`#390`–`#392`, `#394`–`#395`), `cil_printer` dangling-else / dropped `(real)` cast / deleted goto contract / `Asm` decimal escapes (`#400`, `#402`, `#404`, `#406`), and `share/libc` `frexp`/`fmod`/`sqrt`/`memset`/`strlen`/`strftime`/`pthread` unsound contracts deriving `\false` (`#378`–`#389`, `#396`–`#399`, `#401`, `#403`, `#405`, `#407`). |
| **Fatal crashes / Why3 / E-ACSL UB** | `65` | `Fval.backward_add` `NaN` abort (`#5`); `Symbolic_locs` Mem_exec crash (`#58`); `WP` Why3 ill-typed float `if(x)` (`#167`), `switch` case `Z.Overflow` (`#221`), `-wp-model zeroalias` `p[0]` crash (`#291`), `Qed.Symbol.use` `int.MinMax`/`real.MinMax` scope clash (`#302`), `mapMap.set` trigger typo (`#303`), unbound trigger variable (`#304`), and uncaught session JSON `Fclib.Json.Error` (`#307`); `Region` and `Alias` uncaught exceptions (`#290`, `#292`); `ACSL` `constFoldTermToInt` uncaught `Division_by_zero` (`#238`); Kernel crash on `__attribute__((private))` formal (`#180`); `PdgIndex.Signature.merge` `Assert_failure` on `merge_slices` (`#321`); `E-ACSL` unguarded `?:` NULL deref (`#184`), `INT_MIN % -1` SIGFPE (`#189`), `\numof` `Assert_failure` (`#263`), array equality SIGSEGV (`#264`), and dropped array-comparison RTE SIGILL (`#269`); `RTE` uncaught `Z.Overflow` (`#197`); `ACSL-Importer` duplicate `terminates`/`decreases` & leaked C-label WP crash (`#358`); `Hptmap.Make` `initial_values` `Assert_failure` on lists of length `>= 2` (`#418`); `Service_graph` `update_vertex` `edge_invariant` crash on cyclic callgraph (`#393`). |
| **Non-termination hangs** | `7` | Partitioning/Traces/Numerors fixpoint hangs (`#69`, `#70`, `#76`, `#134`); `Logic_typing.partial_unif` missing occurs-check loop on `\let x = \Nil; x == [| x |]` (`#298`); `Loop Analysis` `region_analysis.ml:163` typo `N.Set.mem n tset` infinite recursion on unreachable loops (`#368`; plus dual soundness/non-termination `#330` in `Scope` counted under soundness); `Variadic` `format_parser.ml` `Buffer.get` infinite loop on wide char `> 255` (`#413`). |
| **Precision / functional** | `25` | `Int_val.forward_comp` `intersects i2 i2` typo (`#11`); `Alarmset.combine` non-canonical empty (`#18`); annotation codec collision (`#146`); `RTE` reports `INT_MAX << 0` as guaranteed error (`#196`); `-eva-precision` overrides explicit `-then` option (`#216`); `ACSL` contract merge drops `allocation` (`#239`), non-positive inductive accepted (`#241`), incompatible `p - q` accepted (`#242`); `-ulevel` printed-code name capture (`#251`) and dangling loop `goto` label (`#252`); `WP` `TacSplit` re-binding `forall x. (c ? p : q)` with `exists` (`#300`); `E-ACSL` false aborts on valid inductive `!P(0, 2)` (`#262`), non-NUL `strncat` (`#279`), and overlapping `memcmp` (`#281`); `Hptmap.pretty_prefix` drops valid leaf prefixes `(id, -1)` (`#419`); `cil_printer` ghost `/* sequence */` comment closure (`#408`) and ACSL/attribute round-trip syntax bugs (`#409`). |
| **Valid C99 rejected** | `4` | Union initializer with two designators (`#206`); `sizeof` of a VLA type containing a call (`#207`); `!1 || 0` in an enumerator (`#208`); `Lexerhack`/`Cparser` typedef-context shadowing & `for`-init leaks (`#335`). |

See the complete defect tables in [`./docs/DEFECT_CATALOG.md`](./docs/DEFECT_CATALOG.md), [`./hptmap-verified/README.md`](./hptmap-verified/README.md), and [`./kernel-stdlib-aux-verified/README.md`](./kernel-stdlib-aux-verified/README.md).

---

## Toolchain, TCB, and Scope Boundaries

- **Unified Track B stack:** Rocq `9.2.0`, `rocq-stdlib 9.2.0`, Flocq `4.2.2`, upstream CompCert `3.18`, OCaml `5.5.2`, Zarith `1.14`, GCC `14.2.0`, Clang `19.1.7`, and Python `>=3.14` (`pytest`, `ruff`, `mypy`).
- **Axiom discipline:** `0` `Admitted` and `0` custom axioms across all 48 stages. Every top-level theorem (and every proved statement in Stage 42) is audited by `Print Assumptions` into at most three classes: closed under the global context, the 4 standard `Stdlib.Reals` axioms (Flocq/CompCert floats/memory), and CompCert's 2 `Events` parameters (`Clight`/`ClightBigstep` bridge theorems only).
- **Audited shims:** Stages use either the byte-identical `121`-LoC `zarith_shim.ml` or the `607`-LoC Zarith + IEEE-754 `<fenv.h>` shim from [`./fval-verified/rocq/`](./fval-verified/README.md).
- **Remaining gaps to full production adoption:** 20 of the 48 stages are standalone prototypes not yet wired into live Frama-C (28 cores now run inside the unified v5 drop-in build, covering all 6 soundness-critical pillars; Stage 47 `Hptmap_core` provides the verified `O(changed)` Patricia-tree foundation already live in 6 Eva domain plugins: `multidim`, `bitwise`, `equality`, `sign`, `gauges`, and `octagon`); the drop-in adapters remain unverified conversion glue (`EvaGlue_core` proves the invariants they must keep, not the adapter code itself), and RTE's Eva-based alarm filtering plus live kernel-level `Hptmap_core`, Stage 48 `KernelStdlibAux_core`, and remaining standalone Eva engine/builtin/mthread cores remain future integration work.

Full per-stage axiom counts, CompCert bridge details, shim audits, and domain caveats live in [`./docs/TCB_AND_BRIDGES.md`](./docs/TCB_AND_BRIDGES.md). An interactive offline coverage and remaining-surface dashboard lives at [`./docs/verification_map.html`](./docs/verification_map.html). Workspace rules and upstream bug-filing conventions live in [`./AGENTS.md`](./AGENTS.md). Individual stage design plans are under [`./docs/`](./docs/PLAN_DROPIN_INTEGRATION.md).

---

## Quick Start (Windows PowerShell)

### 1. Host Unit Tests & Linters

Validates all checked-in proof/diff reports, Rocq/OCaml source hygiene, LF line endings, and Markdown relative links across all 48 stages, `dropin-integration`, `cil-clight-bridge`, and `realworld-benchmark`:

```powershell
$env:PYTHONIOENCODING = "utf-8"
python -m pytest -n auto
$tests = (Resolve-Path "*-verified/tests","dropin-integration/tests","cil-clight-bridge/tests","realworld-benchmark/tests").Path
python -m ruff check $tests
python -m ruff format --check $tests
python -m mypy $tests
```

### 2. Offline Proof Replay & Live Frama-C Differential Suites

All proof and differential runs execute offline (`--network=none`) via `docker create` + `docker cp` + `docker start -a` + `docker rm -f` (no `-v` bind mounts on OneDrive). See [`./docs/DOCKER_REPRODUCTION.md`](./docs/DOCKER_REPRODUCTION.md) for all image build commands, multi-theory staging recipes, and `$env:FRAMAC_DOCKER_TESTS="1"` integration replay.
