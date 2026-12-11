# Frama-C Formal Verification

Machine-checked formal verification of [Frama-C](https://frama-c.com/) (`34.0~beta` / `35.0~~dev`) across **50 staged Rocq `9.2` theories**. Every stage is proved sound with zero `Admitted` and zero custom axioms, bridged directly to upstream CompCert `3.18` C99/`Clight` semantics, extracted to pure OCaml `5.5`, cross-checked against live Frama-C and four-way `gcc`/`clang` C99 oracles, and wired live into [Harvester57/Frama-C-verified-fork](https://github.com/Harvester57/Frama-C-verified-fork).

| Metric | Value | Reference |
| :--- | :--- | :--- |
| **Verified stages** | `50` (`33` Eva, `8` Kernel/CIL/Parser/ACSL/RTE, `5` WP/Qed/Region, `2` E-ACSL, `2` Slicing & Plugins) | [Verified Stages](#verified-stages-50) |
| **Exported operations** | `3,955` (`3,409` verified + `546` upstream/buggy models) | Per-stage `rocq_report.json` |
| **Machine-checked statements** | `15,982` (`8,870` Theorems + `7,112` Lemmas; `+ 13` Corollaries) | `0` `Admitted`, `0` custom axioms ([TCB](./docs/TCB_AND_BRIDGES.md)) |
| **Confirmed live defects** | `463` (`357` soundness, `69` crash/UB, `7` hangs, `26` precision, `4` valid C99 rejected) | [Defect Catalog](./docs/DEFECT_CATALOG.md) |
| **Live Frama-C integration** | `48` extracted cores wired live across `16` layers, eliminating `438` GitHub issues (`0` regressions) | [Drop-In Integration](./dropin-integration/README.md) · [Verified Fork](https://github.com/Harvester57/Frama-C-verified-fork) |
| **Upstream regression suites** | `3,041 / 3,313` upstream `ptests` byte-identical across `73` suites (`+218` soundness fixes, `+54` precision) | [Coverage Map](./docs/verification_map.html) |

---

## Live Integration, Compiler Bridge & Benchmarks

- **Live Drop-In Integration & Verified Fork** ([`./dropin-integration/README.md`](./dropin-integration/README.md)): Wires **48 extracted Rocq cores** across **16 layers** (including Layer 16 [`kernel_v11_patch`](./dropin-integration/kernel_v11_patch/README.md), expanding Track 2 `abstract_interp/` verified coverage from `72 -> 297` operations at `0.833x` wall median vs. Layer 15) into live Frama-C `35.0~~dev`, eliminating **438 confirmed live issues** (including `#441` `cfloat.mlw` `is_finite` guards, plus `bug_stale_status_after_tuning_revert` and `2` `Cvalue_core` forward/backward probe defects, with `0` residual structural glue across `eva_ext_patch` and `non_eva_patch`, `0` crashes, and `0` unexpected regressions across `73` upstream suites). Published as a directly compilable fork with Docker images at [Harvester57/Frama-C-verified-fork](https://github.com/Harvester57/Frama-C-verified-fork).
- **Built-in Verified Eva Domains** ([`./dropin-integration/README.md`](./dropin-integration/README.md)): Eight `Hptmap_core`-backed Eva domains (`sign`, `equality`, `taint`, `symbolic-locs`, `octagon`, `gauges`, `bitwise`, `multidim`) backed by verified `*Cexp.v` modules and thin adapters, running at `1.01x`–`1.03x` median per-domain overhead.
- **CompCert `3.18` Translation Validator (`fc-certc` v4)** ([`./cil-clight-bridge/README.md`](./cil-clight-bridge/README.md)): Connects `frama-c-verified` to stock CompCert `3.18` (`x86_64`, `aarch64`, `riscv64`) via `CilClightBridge_core` (`834` proved statements, `38` exported ops, including Rocq-verified `Clight -> CFG` lowering `CertifiedEvaLower*.v` composed directly with `CertifiedEvaRelChecker`, verified cross-TU ID bijection & audited typed extern-spec table, unified relational/list-pool `CertifiedEvaRelChecker` certifying `84/84` (100%) functions across flagship, real-world, and Multi-TU suites, fail-closed OCaml glue across `export_cil_sexp.ml`, `parse_clight.ml`, and `cil_clight_validator.ml`), with `35/35` fail-closed adversarial rejections.
- **Proof-Checked WP / Why3 Certification (`wp-why3-proofcheck`)** ([`./wp-why3-proofcheck/README.md`](./wp-why3-proofcheck/README.md)): Mechanically realizes all `12/12` `frama_c_wp/*.mlw` Why3 background theories in Rocq `9.2` (`1,102/1,102` Why3 obligations across `1,280` audited theorems, `0` `Admitted`, `0` custom axioms, uncovering live soundness defect `#441` in `cfloat.mlw`), enforces a fail-closed SHA-256 + AST drift gate, and certifies `19/19` WP benchmarks (`108/108` emitted VCs: `88/108` direct Rocq `9.2` replay with zero SMT trust + `20/108` CVC5 ALF/CPC & Z3 proof-DAG checked; `7/7` fail-closed adversarial rejections).
- **Real-World C Benchmark** ([`./realworld-benchmark/README.md`](./realworld-benchmark/README.md)): Offline comparison of vanilla vs. verified Frama-C across **19 open-source C codebases** (`270k` LoC). Canonical `Hptmap_core` trees eliminated all OOMs (`oscs_microstrain`: `32.8 GiB` OOM -> `569 MiB`), sped up `sqlite_core_50k` by `15.6x`, and brought `full-domains-eva` median overhead to `1.95x` (`1.12x` RSS) with `0` soundness regressions.
- **Verified AES-128 Case Study (`aes128-case-study`)** ([`./aes128-case-study/README.md`](./aes128-case-study/README.md)): Replicates and extends TrustInSoft's AES-128 case study from the exact same pinned NSA Foundation `spark-v1.0` commit (`502c5b39`, 502-file manifest) across 41 pointer-/heap-/loop-free C99 functions (encryption, decryption, and branchless constant-time algebraic S-Box/InvSBox): `34/34` Rocq `9.2` theorems `Closed under the global context` ($\mathrm{GF}(2^8)$ field laws, MDS invertibility, exhaustive 256-entry S-Box equivalence, and $2^{256}$ universal encrypt/decrypt invertibility), `726/726` JSON (`744/744` total) Frama-C WP + RTE goals `Valid` on both our verified fork (with `12/12` canonical proved `.mlw` theories) and upstream Frama-C, `7/7` adversarial mutants rejected, `7/7` CompCert `3.18` + GCC/Clang 3-architecture KAT builds bit-identical (`814d3058`), and `3/3` `fc-certc` Assurance Certificates (`x86_64`, `aarch64`, `riscv64`; `16/16` `CertifiedEvaChecker` functions) completed offline in `177.8s`.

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
3. **Direct CompCert `3.18` bridges:** Zero manual CompCert mirrors — proofs import upstream `coq-compcert.3.18` directly (see [`./docs/TCB_AND_BRIDGES.md`](./docs/TCB_AND_BRIDGES.md)).
4. **Native OCaml extraction & live oracles:** Extracted code is checked for zero `Obj.magic`, `assert false`, `==`, and mutable references, then tested against live Frama-C and four-way (`gcc`/`clang`, `-O0`/`-O2`, ASan/UBSan) C99 oracles.

> On Stage 1 (`Ival_core`), we compared Cameleer/Why3 (Track A: `18` math axioms, `638 s`) head-to-head against Rocq `9.2` (Track B: `0` axioms, `29 s`, tighter bitwise/shift precision) and standardized on Track B; see [`./ival-verified/COMPARISON.md`](./ival-verified/COMPARISON.md).

---

## Verified Stages (50)

| Pillar | Stages | Focus |
| :--- | ---: | :--- |
| **Eva Value, Memory & Builtins** | `11` | Intervals, floats, offsetmaps, `Cvalue`, `Model`, memory/float builtins, initialization, `Numerors` |
| **Eva Domains & Concurrency** | `10` | Octagons, gauges, equality, multidim, taint, symbolic locations, traces, `Mthread`, Apron glue |
| **Eva Engine & Infrastructure** | `12` | Fixpoint engine, `Mem_exec`, partitioning, ACSL evaluation, domain products, Eva glue & gaps |
| **Kernel, CIL, Parser, ACSL & RTE** | `8` | `Hptmap`/`Hptset`, C/ACSL parsing, CIL typing & transforms, ACSL typing, RTE, variadic, `share/libc` |
| **WP, E-ACSL & Analysis Plug-ins** | `9` | WP/Qed/Why3/Region/Alias, E-ACSL (+ C runtimes), From/PDG/Slicing/Impact/Scope, 10 specialized plug-ins |

<details>
<summary>Full index of all 50 verified stages (operations, proved statements, defects, and per-stage docs)</summary>

### Eva Value, Memory, Initialization, and Builtins

| # | Core | Scope | Ops | Statements | Defects | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 1 | **`Ival_core`** | Integer congruence intervals (`Int_interval`, Track A & B) | 45 | 367 | 4 | [README](./ival-verified/README.md) · [Comparison](./ival-verified/COMPARISON.md) |
| 2 | **`Fval_core`** | IEEE-754 `binary32`/`binary64` intervals (`Float_interval`) | 54 | 491 | 4 | [README](./fval-verified/README.md) · [TCB](./fval-verified/TCB_AUDIT.md) |
| 3 | **`Offsetmap_core`** | Bit-level periodic memory slices (`V_Offsetmap`, LE & BE) | 117 | 592 | 4 | [README](./offsetmap-verified/README.md) · [TCB](./offsetmap-verified/TCB_AUDIT.md) |
| 4 | **`Cvalue_core`** | Unified `Ival`, `Cvalue.V`, forward/backward transfer | 165 | 892 | 10 | [README](./cvalue-verified/README.md) · [TCB](./cvalue-verified/TCB_AUDIT.md) |
| 6 | **`Model_core`** | Whole-program `Memory_zone`, `Locations`, `Lmap`, `Cvalue.Model` | 166 | 808 | 11 | [README](./model-verified/README.md) · [TCB](./model-verified/TCB_AUDIT.md) |
| 14 | **`BitwiseOffsm_core`** | `Hptmap_core` bit-level offsetmap domain (`bitwise`) | 63 | 246 | 7 | [README](./bitwise-offsm-verified/README.md) · [TCB](./bitwise-offsm-verified/TCB_AUDIT.md) |
| 17 | **`BuiltinsMem_core`** | `memcpy`/`memmove`/`memset`, string search, `malloc`/`free` | 48 | 421 | 8 | [README](./builtins-mem-verified/README.md) · [TCB](./builtins-mem-verified/TCB_AUDIT.md) |
| 20 | **`InitScoping_core`** | Global/`-lib-entry` initialization and escaping-local scoping | 43 | 237 | 6 | [README](./init-scoping-verified/README.md) · [TCB](./init-scoping-verified/TCB_AUDIT.md) |
| 25 | **`BuiltinsFloat_core`** | Float/transcendental/split/watch builtins, `IEEE754.ml` | 35 | 271 | 5 | [README](./builtins-float-verified/README.md) · [TCB](./builtins-float-verified/TCB_AUDIT.md) |
| 27 | **`InoutSign_core`** | `Sign` (`Hptmap_core`), `Simple_memory`, `Inout`, `Hcexprs` | 113 | 340 | 4 | [README](./inout-sign-verified/README.md) · [TCB](./inout-sign-verified/TCB_AUDIT.md) |
| 30 | **`Numerors_core`** | Floating-point rounding-error domain (`numerors`) | 50 | 203 | 10 | [README](./numerors-verified/README.md) · [TCB](./numerors-verified/TCB_AUDIT.md) |

### Eva Relational, Symbolic, Array, Taint, Trace, Concurrency, and Apron Domains

| # | Core | Scope | Ops | Statements | Defects | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 5 | **`Octagons_core`** | Relational octagons (`Hptmap_core`) over `Ival` and `binary64` | 137 | 510 | 3 | [README](./octagons-verified/README.md) · [TCB](./octagons-verified/TCB_AUDIT.md) |
| 8 | **`Gauges_core`** | Affine loop-counter gauges domain (`Hptmap_core`) | 125 | 689 | 2 | [README](./gauges-verified/README.md) · [TCB](./gauges-verified/TCB_AUDIT.md) |
| 10 | **`Equality_core`** | Symbolic expression equality (`Hptmap_core` reverse index + recursion) | 131 | 542 | 5 | [README](./equality-verified/README.md) · [TCB](./equality-verified/TCB_AUDIT.md) |
| 11 | **`Multidim_core`** | Multidimensional array & structure segmentations | 63 | 391 | 10 | [README](./multidim-verified/README.md) · [TCB](./multidim-verified/TCB_AUDIT.md) |
| 13 | **`MultidimGlue_core`** | `Hptmap_core` multi-base `multidim` glue & bounds invariants | 108 | 283 | — | [README](./multidim-glue-verified/README.md) · [TCB](./multidim-glue-verified/TCB_AUDIT.md) |
| 16 | **`Taint_core`** | `Hptmap_core` data/control taint domain & engine hooks | 140 | 416 | 6 | [README](./taint-verified/README.md) · [TCB](./taint-verified/TCB_AUDIT.md) |
| 18 | **`SymbolicLocs_core`** | `Hptmap_core` symbolic locations domain (`symbolic-locations`) | 121 | 424 | 5 | [README](./symbolic-locs-verified/README.md) · [TCB](./symbolic-locs-verified/TCB_AUDIT.md) |
| 22 | **`Traces_core`** | Trace graph & loop-stack domain (`traces`) | 111 | 197 | 10 | [README](./traces-verified/README.md) · [TCB](./traces-verified/TCB_AUDIT.md) |
| 23 | **`Mthread_core`** | Concurrent `-mthread` interference engine and domain | 111 | 211 | 9 | [README](./mthread-verified/README.md) · [TCB](./mthread-verified/TCB_AUDIT.md) |
| 28 | **`ApronGlue_core`** | Apron numerical glue, `Locations_product`, `Context_product` | 43 | 136 | 5 | [README](./apron-glue-verified/README.md) · [TCB](./apron-glue-verified/TCB_AUDIT.md) |

### Eva Interpreter, Partitioning, Interprocedural, ACSL, and Infrastructure

| # | Core | Scope | Ops | Statements | Defects | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 7 | **`Engine_core`** | `Alarmset`, evaluation, transfer, and loop fixpoint solver | 64 | 632 | 2 | [README](./engine-verified/README.md) · [TCB](./engine-verified/TCB_AUDIT.md) |
| 9 | **`RichEngine_core`** | Proof-only interpreter/bridge model (pointers, floats, calls) | 12 | 338 | 0 | [README](./rich-engine-verified/README.md) · [TCB](./rich-engine-verified/TCB_AUDIT.md) |
| 12 | **`MemExec_core`** | Interprocedural call cache (`mem_exec.ml`) and recursion | 34 | 121 | 3 | [README](./memexec-verified/README.md) · [TCB](./memexec-verified/TCB_AUDIT.md) |
| 15 | **`SubdividedEval_core`** | Non-linear expression subdivision and enumeration guards | 34 | 145 | 1 | [README](./subdivided-eval-verified/README.md) · [TCB](./subdivided-eval-verified/TCB_AUDIT.md) |
| 19 | **`LogicEval_core`** | ACSL term/predicate evaluation and specification transfer | 64 | 220 | 13 | [README](./logic-eval-verified/README.md) · [TCB](./logic-eval-verified/TCB_AUDIT.md) |
| 21 | **`Partitioning_core`** | State partitioning (`slevel`), loop unrolling, `split-return`, WTO | 60 | 273 | 4 | [README](./partitioning-verified/README.md) · [TCB](./partitioning-verified/TCB_AUDIT.md) |
| 24 | **`DomainProduct_core`** | Reduced domain/value product, `Restrict`, `Domain_mode` | 47 | 133 | 2 | [README](./domain-product-verified/README.md) · [TCB](./domain-product-verified/TCB_AUDIT.md) |
| 26 | **`EvalTransfer_core`** | `Valuation`-cached forward/backward evaluator & stmt transfer | 28 | 188 | 3 | [README](./eval-transfer-verified/README.md) · [TCB](./eval-transfer-verified/TCB_AUDIT.md) |
| 29 | **`LogicEvalExt_core`** | Extended ACSL floats, lifetimes, labels, per-behavior specs | 59 | 134 | 7 | [README](./logic-eval-ext-verified/README.md) · [TCB](./logic-eval-ext-verified/TCB_AUDIT.md) |
| 31 | **`EvaInfra_core`** | AST/CFG automata, `Eval_typ`, `Widen`, queries, dispatch | 63 | 121 | 14 | [README](./eva-infra-verified/README.md) · [TCB](./eva-infra-verified/TCB_AUDIT.md) |
| 36 | **`EvaGlue_core`** | Eva top-level glue, `Eval` monads, `-eva-precision`, adapter invariants | 54 | 155 | 4 | [README](./eva-glue-verified/README.md) · [TCB](./eva-glue-verified/TCB_AUDIT.md) |
| 50 | **`EvaGap_core`** | Remaining Eva/kernel/`Mthread`/WTO gaps & 24 pure glue replacements | 148 | 413 | 10 | [README](./eva-gap-verified/README.md) · [TCB](./eva-gap-verified/TCB_AUDIT.md) |

### WP, E-ACSL, CIL Front End, RTE, Dependence/Slicing, and Kernel Services

| # | Core | Scope | Ops | Statements | Defects | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 32 | **`WpQed_core`** | Qed core, WP arith/bitwise/float (`cfloat.mlw`), `Typed` memory | 148 | 448 | 26 | [README](./wp-qed-verified/README.md) · [TCB](./wp-qed-verified/TCB_AUDIT.md) |
| 33 | **`Eacsl_core`** | E-ACSL typing, RAC translation, segment memory, float literals | 68 | 256 | 10 | [README](./eacsl-verified/README.md) · [TCB](./eacsl-verified/TCB_AUDIT.md) |
| 34 | **`Cil_core`** | CIL front end: C99 typing, layout/bit-fields, const folding | 47 | 230 | 13 | [README](./cil-verified/README.md) · [TCB](./cil-verified/TCB_AUDIT.md) |
| 35 | **`Rte_core`** | RTE alarm generation, `Alarms` predicates, trivial-alarm elision | 45 | 272 | 6 | [README](./rte-verified/README.md) · [TCB](./rte-verified/TCB_AUDIT.md) |
| 37 | **`KernelSpec_core`** | Property status/`-report`, ghost non-interference, `Reduc` | 34 | 135 | 9 | [README](./kernel-spec-verified/README.md) · [TCB](./kernel-spec-verified/TCB_AUDIT.md) |
| 38 | **`WpVc_core`** | WP CFG calculus, `\at` labels, `assigns` frames, tacticals | 65 | 191 | 12 | [README](./wp-vc-verified/README.md) · [TCB](./wp-vc-verified/TCB_AUDIT.md) |
| 39 | **`WpRegionWhy3_core`** | WP Why3 theories (149 axioms), `-region`, `-alias` analyses | 55 | 190 | 16 | [README](./wp-region-why3-verified/README.md) · [TCB](./wp-region-why3-verified/TCB_AUDIT.md) |
| 40 | **`AcslTyping_core`** | Kernel ACSL typechecker & logic elaboration | 47 | 162 | 7 | [README](./acsl-typing-verified/README.md) · [TCB](./acsl-typing-verified/TCB_AUDIT.md) |
| 41 | **`CilTransform_core`** | `cabs2cil`, `-ulevel`, `-simplify-cfg`, `oneret`, `-inline-calls` | 42 | 217 | 11 | [README](./cil-transform-verified/README.md) · [TCB](./cil-transform-verified/TCB_AUDIT.md) |
| 42 | **`WpBackend_core`** | WP nested-sequent tacticals, Why3 export, sessions, CFG facts | 47 | 281 | 12 | [README](./wp-backend-verified/README.md) · [TCB](./wp-backend-verified/TCB_AUDIT.md) |
| 43 | **`FromPdgSlicing_core`** | `From`, `Pdg`, `Slicing`, `Sparecode`, `Impact`, and `Scope` | 75 | 195 | 20 | [README](./from-pdg-slicing-verified/README.md) · [TCB](./from-pdg-slicing-verified/TCB_AUDIT.md) |
| 44 | **`EacslExt_core`** | Extended E-ACSL contracts, labels, temporal validity, C runtimes | 72 | 146 | 28 | [README](./eacsl-ext-verified/README.md) · [TCB](./eacsl-ext-verified/TCB_AUDIT.md) |
| 45 | **`Parser_core`** | C & ACSL lexers, parsers, `-pp-annot`, `lexerhack` | 93 | 266 | 11 | [README](./parser-verified/README.md) · [TCB](./parser-verified/TCB_AUDIT.md) |
| 46 | **`SpecializedPlugins_core`** | `Aorai`, `ACSL-Importer`, `Instantiate`, `Inout`, `Volatile`, `Loop`, `SecSlicing`, `Callgraph`, `ConstProp`, `Nonterm` | 116 | 416 | 36 | [README](./specialized-plugins-verified/README.md) · [TCB](./specialized-plugins-verified/TCB_AUDIT.md) |
| 47 | **`Hptmap_core`** | Canonical Patricia tree maps/sets (`Hptmap`/`Hptset`) with `O(1)` sharing | 94 | 191 | 4 | [README](./hptmap-verified/README.md) · [TCB](./hptmap-verified/TCB_AUDIT.md) |
| 48 | **`KernelStdlibAux_core`** | Kernel `variadic/`, `analysis/`, `cil_printer`, and `share/libc/` | 203 | 516 | 38 | [README](./kernel-stdlib-aux-verified/README.md) · [TCB](./kernel-stdlib-aux-verified/TCB_AUDIT.md) |
| 49 | **`WpGap_core`** | Remaining WP/Why3/Region/tactical/`Sigma`/`Caveat` frontiers | 48 | 330 | 8 | [README](./wp-gap-verified/README.md) · [TCB](./wp-gap-verified/TCB_AUDIT.md) |

*Note: `MultidimGlue_core` upgrades 8 of `Multidim_core`'s defects without double-counting. Five integration/proofcheck-level defects (`#180`, `#298`, `#420`, `#421`, `#441`) are included in the 463-defect total in [`./docs/DEFECT_CATALOG.md`](./docs/DEFECT_CATALOG.md).*

</details>

---

## Confirmed Live Defects (463)

Across all 50 stages, live drop-in integration, and `wp-why3-proofcheck`, formal specification and differential testing uncovered and reproduced **463 unique live defects** in Frama-C (`34.0~beta` / `35.0~~dev`), each tracked on GitHub (`Harvester57/Frama-C-verification`) and refuted by a Rocq negative-witness or unification-soundness theorem:

| Failure Class | Count | Representative Examples |
| :--- | ---: | :--- |
| **Soundness** | `357` | `Ival.c_rem` returns `Bottom` (`#2`); `Fc_float.of_integer` double-rounding (`#440`); `Int_interval.reduce_sign`/`link` (`#442`); `Ival.intersects` NaN/`Bottom` (`#444`); `WP` `cfloat.mlw` derives `False` on `NaN` (`#165`, `#441`); `Hptmap.replace` breaks Patricia canonicality (`#416`); `-pp-annot` comment-to-code injection (`#336`). |
| **Fatal crashes / UB** | `69` | `Fval.backward_add` `NaN` abort (`#5`); `Symbolic_locs` `Mem_exec` crash (`#58`); `Hptmap` `initial_values` abort (`#418`); `E-ACSL` `INT_MIN % -1` SIGFPE (`#189`). |
| **Non-termination hangs** | `7` | Partitioning/Traces/Numerors fixpoint hangs (`#69`, `#70`, `#76`, `#134`); `Logic_typing` occurs-check loop (`#298`); `Variadic` wide-char loop (`#413`). |
| **Precision / functional** | `26` | `Int_val.forward_comp` `intersects i2 i2` typo (`#11`); `RTE` flags `INT_MAX << 0` as error (`#196`); `Hptmap.pretty_prefix` drops valid leaves (`#419`). |
| **Valid C99 rejected** | `4` | Union initializer with two designators (`#206`); `sizeof` of a VLA containing a call (`#207`); `Cparser` typedef-context shadowing (`#335`). |

See [`./docs/DEFECT_CATALOG.md`](./docs/DEFECT_CATALOG.md) for the complete catalog and [`./docs/verification_map.html`](./docs/verification_map.html) for an interactive coverage dashboard.

---

## Toolchain, TCB, and Scope Boundaries

- **Unified Track B stack:** Rocq `9.2.0`, `rocq-stdlib 9.2.0`, Flocq `4.2.2`, upstream CompCert `3.18`, OCaml `5.5.2`, Zarith `1.14`, GCC `14.2.0`, Clang `19.1.7`, and Python `>=3.14` (`pytest`, `ruff`, `mypy`).
- **Axiom discipline:** `0` `Admitted` and `0` custom axioms across all 50 stages. Automated `Print Assumptions` audits classify theorems into at most three buckets: closed under the global context, the 4 standard `Stdlib.Reals` axioms (Flocq/CompCert floats/memory), and CompCert's 2 `Events` parameters (`Clight`/`ClightBigstep` bridges only).
- **Audited shims:** Stages share either the `121`-LoC `zarith_shim.ml` or the `607`-LoC Zarith + IEEE-754 `<fenv.h>` shim from [`./fval-verified/rocq/`](./fval-verified/README.md).
- **Live coverage & remaining TCB:** **48 of 50 stages** run live in the verified Frama-C stack (only the proof-only `RichEngine_core` model and superseded `Multidim_core` are unwired). Remaining unverified boundaries are the patched Frama-C wiring sites, thin `*Cexp.v`-backed OCaml domain adapters, optional `apron` opam packaging, RTE's Eva-based alarm filtering, unpatched Frama-C code, and external SMT solvers.

Full per-stage axiom counts, CompCert bridges, and caveats live in [`./docs/TCB_AND_BRIDGES.md`](./docs/TCB_AND_BRIDGES.md). Workspace rules live in [`./AGENTS.md`](./AGENTS.md), and stage design plans live under [`./docs/`](./docs/PLAN_DROPIN_INTEGRATION.md).

---

## Quick Start (Windows PowerShell)

### 1. Host Unit Tests & Linters

Validates all checked-in proof/diff reports, Rocq/OCaml source hygiene, LF line endings, and Markdown relative links across all 50 stages, `dropin-integration`, `cil-clight-bridge`, `wp-why3-proofcheck`, `realworld-benchmark`, and `aes128-case-study`:

```powershell
$env:PYTHONIOENCODING = "utf-8"
python -m pytest -n auto
$tests = (Resolve-Path "*-verified/tests","dropin-integration/tests","cil-clight-bridge/tests","wp-why3-proofcheck/tests","realworld-benchmark/tests","aes128-case-study/tests").Path
python -m ruff check $tests
python -m ruff format --check $tests
python -m mypy $tests
```

### 2. Offline Proof Replay & Live Frama-C Differential Suites

All proof and differential runs execute offline (`--network=none`) via `docker create` + `docker cp` + `docker start -a` + `docker rm -f` (no `-v` bind mounts on OneDrive). See [`./docs/DOCKER_REPRODUCTION.md`](./docs/DOCKER_REPRODUCTION.md) for image build commands, multi-theory staging recipes, and `$env:FRAMAC_DOCKER_TESTS="1"` integration replay.
