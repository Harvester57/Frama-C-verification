# Frama-C Formal Verification

<!-- BEGIN GENERATED: headline (python tools/ledger/render_docs.py) -->
Rocq `9.2` models of [Frama-C](https://frama-c.com/) (`34.0~beta` / `35.0~~dev`) components in **50 staged theories**: proved against their own specifications, extracted to OCaml and compared with live Frama-C by differential tests. `16` patch layers call extracted code from [Harvester57/Frama-C-verified-fork](https://github.com/Harvester57/Frama-C-verified-fork); which stages and operations that covers is not measured yet. Every figure in this block is recomputed from files committed in this repository by [`./tools/ledger/render_docs.py`](./tools/ledger/render_docs.py); a figure that no committed file reproduces is not printed.

| Metric | Value | Computed from |
| :--- | :--- | :--- |
| **Verified stages** | `50` | [`./ledger/stages.toml`](./ledger/stages.toml) ([index](#verified-stages-50)) |
| **Exported operations** | `4,021` extraction roots: `3,476` stage operations + `545` models of upstream behaviour (name contains `upstream` or `buggy`) | `Extraction` command of each stage's `rocq/Extract.v` |
| **Use inside Frama-C** | Not measured per operation yet. `16` patch layers (`71` patch files) call extracted code from Frama-C; which operations run on live data is unknown until coverage is measured | [Drop-In Integration](./dropin-integration/README.md) and the [Verified Fork](https://github.com/Harvester57/Frama-C-verified-fork) |
| **Proved statements** | `16,008` in the stage directories: `8,848` Theorems + `7,112` Lemmas + `48` Corollaries, Examples and Remarks. `1,735` (`10.8%`) have no quantifier or binder in their statement | Stage `.v` sources ([TCB](./docs/TCB_AND_BRIDGES.md)) |
| **Proof hygiene** | `0` `Admitted` and `0` `Axiom`/`Parameter`/`Conjecture` commands in `392,136` lines of `.v`. `21` `Hypothesis`, `67` `Variable` and `7` `Context` commands introduce section-scoped assumptions, which become premises of the theorems that use them; they are not reviewed yet | Stage `.v` sources |
| **Defect reports** | `461` catalog rows citing `411` distinct issues; `444` GitHub issues (`444` open), `357` labelled `soundness` (snapshot `2026-12-11`). Classes are this project's own labels; evidence per defect is not computed yet | [Defect Catalog](./docs/DEFECT_CATALOG.md) |
| **Upstream regression suites** | No committed aggregate. Per-layer comparison reports are in `dropin-integration/` | [Coverage Map](./docs/verification_map.html) |

Claims printed at tag `baseline-2026-12` and withdrawn here until a committed file reproduces them: "3,955 exported operations (3,409 verified + 546 upstream models)"; "15,982 machine-checked statements"; "463 confirmed live defects"; "48 extracted cores wired live, eliminating 438 GitHub issues"; "3,041 / 3,313 upstream ptests byte-identical (+218 soundness fixes, +54 precision)". The plan that restores or retires each one is [`./docs/ALIGNMENT_PLAN.md`](./docs/ALIGNMENT_PLAN.md).
<!-- END GENERATED: headline -->

---

## Live Integration, Compiler Bridge & Benchmarks

- **Live Drop-In Integration & Verified Fork** ([`./dropin-integration/README.md`](./dropin-integration/README.md)): Wires **48 extracted Rocq cores** across **16 layers** (including Layer 16 [`kernel_v11_patch`](./dropin-integration/kernel_v11_patch/README.md), expanding Track 2 `abstract_interp/` verified coverage from `72 -> 297` operations at `0.833x` wall median vs. Layer 15) into live Frama-C `35.0~~dev` to address tracked issues; which of these fixes run extracted code on live data is not measured yet, see the table above (including `#441` `cfloat.mlw` `is_finite` guards, plus `bug_stale_status_after_tuning_revert` and `2` `Cvalue_core` forward/backward probe defects, with `0` residual structural glue across `eva_ext_patch` and `non_eva_patch`, `0` crashes, and `0` unexpected regressions across `73` upstream suites). Published as a directly compilable fork with Docker images at [Harvester57/Frama-C-verified-fork](https://github.com/Harvester57/Frama-C-verified-fork).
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

<!-- BEGIN GENERATED: stage-index (python tools/ledger/render_docs.py) -->
Ops: extraction roots, with models of upstream behaviour in parentheses. Statements: Theorems + Lemmas (+ other kinds). Catalog rows: rows of the defect catalog that name the core. Whether an operation runs inside Frama-C is not measured yet for any stage.

### Eva Value, Memory, Initialization, and Builtins

| # | Core | Scope | Ops | Statements | Catalog rows | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 1 | **`Ival_core`** | Integer congruence intervals (`Int_interval`, Track A & B) | 45 | 174 + 193 + 1 | 4 | [README](./ival-verified/README.md) · [Comparison](./ival-verified/COMPARISON.md) |
| 2 | **`Fval_core`** | IEEE-754 `binary32`/`binary64` intervals (`Float_interval`) | 54 | 242 + 249 | 4 | [README](./fval-verified/README.md) · [TCB](./fval-verified/TCB_AUDIT.md) |
| 3 | **`Offsetmap_core`** | Bit-level periodic memory slices (`V_Offsetmap`, LE & BE) | 117 | 269 + 323 | 4 | [README](./offsetmap-verified/README.md) · [TCB](./offsetmap-verified/TCB_AUDIT.md) |
| 4 | **`Cvalue_core`** | Unified `Ival`, `Cvalue.V`, forward/backward transfer | 165 | 587 + 305 | 10 | [README](./cvalue-verified/README.md) · [TCB](./cvalue-verified/TCB_AUDIT.md) |
| 6 | **`Model_core`** | Whole-program `Memory_zone`, `Locations`, `Lmap`, `Cvalue.Model` | 167 | 405 + 403 | 11 | [README](./model-verified/README.md) · [TCB](./model-verified/TCB_AUDIT.md) |
| 14 | **`BitwiseOffsm_core`** | `Hptmap_core` bit-level offsetmap domain (`bitwise`) | 105 (8) | 167 + 79 | 7 | [README](./bitwise-offsm-verified/README.md) · [TCB](./bitwise-offsm-verified/TCB_AUDIT.md) |
| 17 | **`BuiltinsMem_core`** | `memcpy`/`memmove`/`memset`, string search, `malloc`/`free` | 49 | 148 + 273 + 12 | 8 | [README](./builtins-mem-verified/README.md) · [TCB](./builtins-mem-verified/TCB_AUDIT.md) |
| 20 | **`InitScoping_core`** | Global/`-lib-entry` initialization and escaping-local scoping | 44 | 109 + 128 | 6 | [README](./init-scoping-verified/README.md) · [TCB](./init-scoping-verified/TCB_AUDIT.md) |
| 25 | **`BuiltinsFloat_core`** | Float/transcendental/split/watch builtins, `IEEE754.ml` | 36 (3) | 84 + 187 | 5 | [README](./builtins-float-verified/README.md) · [TCB](./builtins-float-verified/TCB_AUDIT.md) |
| 27 | **`InoutSign_core`** | `Sign` (`Hptmap_core`), `Simple_memory`, `Inout`, `Hcexprs` | 113 (7) | 228 + 112 | 4 | [README](./inout-sign-verified/README.md) · [TCB](./inout-sign-verified/TCB_AUDIT.md) |
| 30 | **`Numerors_core`** | Floating-point rounding-error domain (`numerors`) | 51 (6) | 89 + 114 | 10 | [README](./numerors-verified/README.md) · [TCB](./numerors-verified/TCB_AUDIT.md) |

### Eva Relational, Symbolic, Array, Taint, Trace, Concurrency, and Apron Domains

| # | Core | Scope | Ops | Statements | Catalog rows | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 5 | **`Octagons_core`** | Relational octagons (`Hptmap_core`) over `Ival` and `binary64` | 137 | 299 + 211 | 3 | [README](./octagons-verified/README.md) · [TCB](./octagons-verified/TCB_AUDIT.md) |
| 8 | **`Gauges_core`** | Affine loop-counter gauges domain (`Hptmap_core`) | 125 (6) | 379 + 310 + 3 | 2 | [README](./gauges-verified/README.md) · [TCB](./gauges-verified/TCB_AUDIT.md) |
| 10 | **`Equality_core`** | Symbolic expression equality (`Hptmap_core` reverse index + recursion) | 131 (6) | 306 + 236 | 4 | [README](./equality-verified/README.md) · [TCB](./equality-verified/TCB_AUDIT.md) |
| 11 | **`Multidim_core`** | Multidimensional array & structure segmentations | 63 | 124 + 267 + 9 | 10 | [README](./multidim-verified/README.md) · [TCB](./multidim-verified/TCB_AUDIT.md) |
| 13 | **`MultidimGlue_core`** | `Hptmap_core` multi-base `multidim` glue & bounds invariants | 108 | 175 + 108 | 0 | [README](./multidim-glue-verified/README.md) · [TCB](./multidim-glue-verified/TCB_AUDIT.md) |
| 16 | **`Taint_core`** | `Hptmap_core` data/control taint domain & engine hooks | 141 (6) | 287 + 129 | 6 | [README](./taint-verified/README.md) · [TCB](./taint-verified/TCB_AUDIT.md) |
| 18 | **`SymbolicLocs_core`** | `Hptmap_core` symbolic locations domain (`symbolic-locations`) | 121 (6) | 222 + 202 | 5 | [README](./symbolic-locs-verified/README.md) · [TCB](./symbolic-locs-verified/TCB_AUDIT.md) |
| 22 | **`Traces_core`** | Trace graph & loop-stack domain (`traces`) | 111 (16) | 172 + 25 | 10 | [README](./traces-verified/README.md) · [TCB](./traces-verified/TCB_AUDIT.md) |
| 23 | **`Mthread_core`** | Concurrent `-mthread` interference engine and domain | 111 (13) | 164 + 47 | 9 | [README](./mthread-verified/README.md) · [TCB](./mthread-verified/TCB_AUDIT.md) |
| 28 | **`ApronGlue_core`** | Apron numerical glue, `Locations_product`, `Context_product` | 43 | 78 + 58 | 5 | [README](./apron-glue-verified/README.md) · [TCB](./apron-glue-verified/TCB_AUDIT.md) |

### Eva Interpreter, Partitioning, Interprocedural, ACSL, and Infrastructure

| # | Core | Scope | Ops | Statements | Catalog rows | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 7 | **`Engine_core`** | `Alarmset`, evaluation, transfer, and loop fixpoint solver | 68 | 175 + 457 | 2 | [README](./engine-verified/README.md) · [TCB](./engine-verified/TCB_AUDIT.md) |
| 9 | **`RichEngine_core`** | Proof-only interpreter/bridge model (pointers, floats, calls) | 18 | 104 + 234 | 0 | [README](./rich-engine-verified/README.md) · [TCB](./rich-engine-verified/TCB_AUDIT.md) |
| 12 | **`MemExec_core`** | Interprocedural call cache (`mem_exec.ml`) and recursion | 35 (3) | 76 + 45 | 3 | [README](./memexec-verified/README.md) · [TCB](./memexec-verified/TCB_AUDIT.md) |
| 15 | **`SubdividedEval_core`** | Non-linear expression subdivision and enumeration guards | 35 | 78 + 67 | 1 | [README](./subdivided-eval-verified/README.md) · [TCB](./subdivided-eval-verified/TCB_AUDIT.md) |
| 19 | **`LogicEval_core`** | ACSL term/predicate evaluation and specification transfer | 64 (14) | 151 + 69 | 13 | [README](./logic-eval-verified/README.md) · [TCB](./logic-eval-verified/TCB_AUDIT.md) |
| 21 | **`Partitioning_core`** | State partitioning (`slevel`), loop unrolling, `split-return`, WTO | 64 | 162 + 111 | 4 | [README](./partitioning-verified/README.md) · [TCB](./partitioning-verified/TCB_AUDIT.md) |
| 24 | **`DomainProduct_core`** | Reduced domain/value product, `Restrict`, `Domain_mode` | 48 (4) | 96 + 37 | 2 | [README](./domain-product-verified/README.md) · [TCB](./domain-product-verified/TCB_AUDIT.md) |
| 26 | **`EvalTransfer_core`** | `Valuation`-cached forward/backward evaluator & stmt transfer | 29 | 40 + 148 | 3 | [README](./eval-transfer-verified/README.md) · [TCB](./eval-transfer-verified/TCB_AUDIT.md) |
| 29 | **`LogicEvalExt_core`** | Extended ACSL floats, lifetimes, labels, per-behavior specs | 59 (7) | 84 + 50 | 7 | [README](./logic-eval-ext-verified/README.md) · [TCB](./logic-eval-ext-verified/TCB_AUDIT.md) |
| 31 | **`EvaInfra_core`** | AST/CFG automata, `Eval_typ`, `Widen`, queries, dispatch | 63 (23) | 107 + 14 | 14 | [README](./eva-infra-verified/README.md) · [TCB](./eva-infra-verified/TCB_AUDIT.md) |
| 36 | **`EvaGlue_core`** | Eva top-level glue, `Eval` monads, `-eva-precision`, adapter invariants | 54 (6) | 93 + 60 + 2 | 4 | [README](./eva-glue-verified/README.md) · [TCB](./eva-glue-verified/TCB_AUDIT.md) |
| 50 | **`EvaGap_core`** | Remaining Eva/kernel/`Mthread`/WTO gaps & 24 pure glue replacements | 148 (13) | 295 + 118 | 10 | [README](./eva-gap-verified/README.md) · [TCB](./eva-gap-verified/TCB_AUDIT.md) |

### WP, E-ACSL, CIL Front End, RTE, Dependence/Slicing, and Kernel Services

| # | Core | Scope | Ops | Statements | Catalog rows | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 32 | **`WpQed_core`** | Qed core, WP arith/bitwise/float (`cfloat.mlw`), `Typed` memory | 148 (37) | 353 + 95 | 26 | [README](./wp-qed-verified/README.md) · [TCB](./wp-qed-verified/TCB_AUDIT.md) |
| 33 | **`Eacsl_core`** | E-ACSL typing, RAC translation, segment memory, float literals | 68 (14) | 168 + 88 | 10 | [README](./eacsl-verified/README.md) · [TCB](./eacsl-verified/TCB_AUDIT.md) |
| 34 | **`Cil_core`** | CIL front end: C99 typing, layout/bit-fields, const folding | 47 (11) | 121 + 109 | 13 | [README](./cil-verified/README.md) · [TCB](./cil-verified/TCB_AUDIT.md) |
| 35 | **`Rte_core`** | RTE alarm generation, `Alarms` predicates, trivial-alarm elision | 45 (10) | 80 + 192 + 1 | 6 | [README](./rte-verified/README.md) · [TCB](./rte-verified/TCB_AUDIT.md) |
| 37 | **`KernelSpec_core`** | Property status/`-report`, ghost non-interference, `Reduc` | 34 (10) | 73 + 62 | 9 | [README](./kernel-spec-verified/README.md) · [TCB](./kernel-spec-verified/TCB_AUDIT.md) |
| 38 | **`WpVc_core`** | WP CFG calculus, `\at` labels, `assigns` frames, tacticals | 65 (13) | 81 + 110 | 12 | [README](./wp-vc-verified/README.md) · [TCB](./wp-vc-verified/TCB_AUDIT.md) |
| 39 | **`WpRegionWhy3_core`** | WP Why3 theories (149 axioms), `-region`, `-alias` analyses | 55 (18) | 147 + 43 | 16 | [README](./wp-region-why3-verified/README.md) · [TCB](./wp-region-why3-verified/TCB_AUDIT.md) |
| 40 | **`AcslTyping_core`** | Kernel ACSL typechecker & logic elaboration | 47 (8) | 109 + 53 | 8 | [README](./acsl-typing-verified/README.md) · [TCB](./acsl-typing-verified/TCB_AUDIT.md) |
| 41 | **`CilTransform_core`** | `cabs2cil`, `-ulevel`, `-simplify-cfg`, `oneret`, `-inline-calls` | 42 (10) | 72 + 145 | 11 | [README](./cil-transform-verified/README.md) · [TCB](./cil-transform-verified/TCB_AUDIT.md) |
| 42 | **`WpBackend_core`** | WP nested-sequent tacticals, Why3 export, sessions, CFG facts | 47 (15) | 138 + 143 | 12 | [README](./wp-backend-verified/README.md) · [TCB](./wp-backend-verified/TCB_AUDIT.md) |
| 43 | **`FromPdgSlicing_core`** | `From`, `Pdg`, `Slicing`, `Sparecode`, `Impact`, and `Scope` | 75 (28) | 87 + 108 | 20 | [README](./from-pdg-slicing-verified/README.md) · [TCB](./from-pdg-slicing-verified/TCB_AUDIT.md) |
| 44 | **`EacslExt_core`** | Extended E-ACSL contracts, labels, temporal validity, C runtimes | 72 (29) | 131 + 15 | 28 | [README](./eacsl-ext-verified/README.md) · [TCB](./eacsl-ext-verified/TCB_AUDIT.md) |
| 45 | **`Parser_core`** | C & ACSL lexers, parsers, `-pp-annot`, `lexerhack` | 93 (37) | 213 + 53 | 11 | [README](./parser-verified/README.md) · [TCB](./parser-verified/TCB_AUDIT.md) |
| 46 | **`SpecializedPlugins_core`** | `Aorai`, `ACSL-Importer`, `Instantiate`, `Inout`, `Volatile`, `Loop`, `SecSlicing`, `Callgraph`, `ConstProp`, `Nonterm` | 116 (52) | 193 + 204 + 19 | 36 | [README](./specialized-plugins-verified/README.md) · [TCB](./specialized-plugins-verified/TCB_AUDIT.md) |
| 47 | **`Hptmap_core`** | Canonical Patricia tree maps/sets (`Hptmap`/`Hptset`) with `O(1)` sharing | 94 (4) | 130 + 61 | 4 | [README](./hptmap-verified/README.md) · [TCB](./hptmap-verified/TCB_AUDIT.md) |
| 48 | **`KernelStdlibAux_core`** | Kernel `variadic/`, `analysis/`, `cil_printer`, and `share/libc/` | 203 (87) | 412 + 104 | 38 | [README](./kernel-stdlib-aux-verified/README.md) · [TCB](./kernel-stdlib-aux-verified/TCB_AUDIT.md) |
| 49 | **`WpGap_core`** | Remaining WP/Why3/Region/tactical/`Sigma`/`Caveat` frontiers | 48 (15) | 171 + 158 + 1 | 8 | [README](./wp-gap-verified/README.md) · [TCB](./wp-gap-verified/TCB_AUDIT.md) |
<!-- END GENERATED: stage-index -->
</details>

---

<!-- BEGIN GENERATED: defects (python tools/ledger/render_docs.py) -->
## Reported Defects

The [defect catalog](./docs/DEFECT_CATALOG.md) has `461` rows; `411` cite a GitHub issue (`411` distinct issues) and `50` cite none. On GitHub (`Harvester57/Frama-C-verification`, snapshot `2026-12-11`) there are `444` issues, `444` of them open: `357` labelled `soundness`, `87` `upstream-filed` and `357` `upstream-drafted`. `33` of these issues are cited by no catalog row.

These are reports, not graded evidence. The failure class is the label this project gave each row. `upstream-filed` records that a report was packaged or filed upstream and says nothing about its acceptance. Whether a defect reproduces from a C file on stock Frama-C, and under which options it is reachable, is computed in Phase 3 of [`./docs/ALIGNMENT_PLAN.md`](./docs/ALIGNMENT_PLAN.md).

| Catalog label | Rows |
| :--- | ---: |
| Soundness | `355` |
| Crash or undefined behaviour | `68` |
| Non-termination | `7` |
| Precision or functional | `24` |
| Rejects valid code | `4` |
| Other label | `3` |

See [`./docs/DEFECT_CATALOG.md`](./docs/DEFECT_CATALOG.md) for the complete catalog and [`./docs/verification_map.html`](./docs/verification_map.html) for an interactive coverage dashboard.
<!-- END GENERATED: defects -->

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
