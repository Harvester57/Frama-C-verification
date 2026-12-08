# Frama-C Formal Verification of Abstract Domains

Machine-checked formal verification of core abstract domains, builtins, interpreter/engine layers, WP/Qed simplifier rules and VC tacticals, the E-ACSL runtime assertion checker (core and extended subsystems), the CIL front-end core, the RTE alarm generator, the Eva top-level glue, and the kernel property-consolidation, ghost-code, generated-contract and Reduc services from [Frama-C](https://frama-c.com/) (`34.0~beta` / `35.0~~dev`) across **39 staged theories**. Every stage is proved sound in Rocq `9.2` with zero `Admitted` and zero custom axioms, bridged directly to upstream CompCert `3.18` C99/`Clight` semantics, extracted to native OCaml `5.5`, and cross-checked against live Frama-C and four-way `gcc`/`clang` C99 ground-truth oracles.

| Metric | Value | Reference |
| :--- | :--- | :--- |
| **Verified stages** | `39` (`32` Eva + `2` WP + `2` E-ACSL + `1` CIL + `1` RTE + `1` Kernel) | [Verified Domains](#verified-domains-39-stages) |
| **Exported operations** | `2,497` (`2,239` verified + `258` `_upstream` models) | Per-stage `rocq/rocq_report.json` |
| **Machine-checked statements** | `11,086` (`5,874` Theorems + `5,212` Lemmas; `+ 15` Corollaries) | `0` `Admitted`, `0` custom axioms ([TCB](./docs/TCB_AND_BRIDGES.md)) |
| **Confirmed live defects** | `283` (`207` soundness, `53` crash/UB, `4` hangs, `16` precision/functional, `3` valid C99 rejected) | [Defect Catalog](./docs/DEFECT_CATALOG.md) |
| **Live Eva drop-in fixes** | `19` catalogued bugs eliminated end-to-end on one unified build (`0` regressions) | [Unified report](./dropin-integration/unified_patch/README.md) |
| **Upstream Eva kernel suite** | `671 / 671` tests byte-identical to native (`0.99x` time) | [Track 2 report](./dropin-integration/reports/kernel_dropin_report.json) |

---

## Drop-In Integration in Live Frama-C Eva

Beyond standalone verified cores, [`./dropin-integration/`](./dropin-integration/README.md) runs extracted Rocq-verified OCaml inside real `frama-c -eva` whole-program analyses across three paths:

- **Track 1 — Zero-fork Eva domain plugins** ([`./dropin-integration/README.md`](./dropin-integration/README.md)): `verified-sign`, `verified-equality`, `verified-taint`, and `verified-symbolic-locs` load via `-load-module` into unmodified Frama-C `34.0~beta`. They eliminate **14 live defects** end-to-end at `1.01x`–`1.03x` median wall-clock overhead on the 20-program C99 corpus, and `FMapAVL`-backed trees bring 512-variable scaling from `5.04x`/`3.83x` down to `1.15x`/`1.04x`.
- **Track 2 — Source-level kernel replacement** ([`./dropin-integration/kernel_patch/`](./dropin-integration/kernel_patch/verified-kernel.patch)): A 6-file patch routes `Int_interval`, `Ival.backward_mult_int_left`, and `Float_interval` (`Fval`) to `Ival_core`, `Fval_core`, and `BuiltinsFloat_core` on Frama-C `master` (`438c6df4c2`). All **671 / 671** upstream `plugins/eva/tests/{value,float,builtins}` pass byte-identically (`0.99x` overhead) while fixing `#1`–`#4` and `#106`.
- **Eva engine hooks** ([`./dropin-integration/engine_patch/`](./dropin-integration/engine_patch/README.md)): An 8-file patch delegates Mem_exec logic-written base extension (`#34`) and tainted trace-partition merging (`#48`) to `Taint_core`, eliminating the last two engine-level taint bugs in both native `taint` and overlaid `verified-taint` (`47/47` cases pass, `625/630` `secure_flow`+`value` tests identical, `1` soundness fix `malloc3.0`, `4` precision diffs, `0` regressions).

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

## Verified Domains (39 Stages)

### Eva Value, Memory, Initialization, and Builtins

| # | Core | Scope | Ops | Statements | Defects | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 1 | **`Ival_core`** | Integer congruence intervals (`Int_interval`, Track A & B) | 32 | 294 | 3 | [README](./ival-verified/README.md) · [Comparison](./ival-verified/COMPARISON.md) |
| 2 | **`Fval_core`** | IEEE-754 `binary32`/`binary64` intervals (`Float_interval`) | 45 | 433 | 3 | [README](./fval-verified/README.md) · [TCB](./fval-verified/TCB_AUDIT.md) |
| 3 | **`Offsetmap_core`** | Bit-level periodic memory slices (`V_Offsetmap`, LE & BE) | 66 | 471 | 4 | [README](./offsetmap-verified/README.md) · [TCB](./offsetmap-verified/TCB_AUDIT.md) |
| 4 | **`Cvalue_core`** | Unified `Ival`, `Cvalue.V`, forward/backward transfer | 106 | 637 | 9 | [README](./cvalue-verified/README.md) · [TCB](./cvalue-verified/TCB_AUDIT.md) |
| 6 | **`Model_core`** | Whole-program `Memory_zone`, `Locations`, `Lmap`, `Cvalue.Model` | 116 | 695 | 11 | [README](./model-verified/README.md) · [TCB](./model-verified/TCB_AUDIT.md) |
| 14 | **`BitwiseOffsm_core`** | Bit-level offsetmap domain (`-eva-domains bitwise`) | 63 | 202 | 7 | [README](./bitwise-offsm-verified/README.md) · [TCB](./bitwise-offsm-verified/TCB_AUDIT.md) |
| 17 | **`BuiltinsMem_core`** | `memcpy`/`memmove`/`memset`, string search, `malloc`/`free` | 48 | 421 | 8 | [README](./builtins-mem-verified/README.md) · [TCB](./builtins-mem-verified/TCB_AUDIT.md) |
| 20 | **`InitScoping_core`** | Global/`-lib-entry` initialization and escaping-local scoping | 43 | 237 | 6 | [README](./init-scoping-verified/README.md) · [TCB](./init-scoping-verified/TCB_AUDIT.md) |
| 25 | **`BuiltinsFloat_core`** | Float/transcendental/split/watch builtins, `IEEE754.ml` | 35 | 271 | 5 | [README](./builtins-float-verified/README.md) · [TCB](./builtins-float-verified/TCB_AUDIT.md) |
| 27 | **`InoutSign_core`** | `Sign`, `FMapAVL` `Simple_memory`, `Inout`, and `Hcexprs` | 88 | 288 | 4 | [README](./inout-sign-verified/README.md) · [TCB](./inout-sign-verified/TCB_AUDIT.md) |
| 30 | **`Numerors_core`** | Floating-point rounding-error domain (`-eva-domains numerors`) | 50 | 203 | 10 | [README](./numerors-verified/README.md) · [TCB](./numerors-verified/TCB_AUDIT.md) |

### Eva Relational, Symbolic, Array, Taint, Trace, Concurrency, and Apron Domains

| # | Core | Scope | Ops | Statements | Defects | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 5 | **`Octagons_core`** | Relational octagons over `Ival` and `binary64` floats | 57 | 386 | 3 | [README](./octagons-verified/README.md) · [TCB](./octagons-verified/TCB_AUDIT.md) |
| 8 | **`Gauges_core`** | Affine loop-counter gauges domain (`gauges_domain.ml`) | 92 | 572 | 2 | [README](./gauges-verified/README.md) · [TCB](./gauges-verified/TCB_AUDIT.md) |
| 10 | **`Equality_core`** | Symbolic expression equality (`FMapAVL` deps, recursion) | 86 | 356 | 5 | [README](./equality-verified/README.md) · [TCB](./equality-verified/TCB_AUDIT.md) |
| 11 | **`Multidim_core`** | Multidimensional array & structure segmentations | 63 | 391 | 10 | [README](./multidim-verified/README.md) · [TCB](./multidim-verified/TCB_AUDIT.md) |
| 13 | **`MultidimGlue_core`** | Multi-base `multidim` glue, bounds, and referer invariants | 62 | 138 | — | [README](./multidim-glue-verified/README.md) · [TCB](./multidim-glue-verified/TCB_AUDIT.md) |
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
| 36 | **`EvaGlue_core`** | Eva top-level glue: `Alarmset`, `Eval` monads and alarm emission, domain product, `Equality_domain.coop_eval`, `-eva-precision`; drop-in adapter invariants and the verified `#198` fix | 54 | 141 | 4 | [README](./eva-glue-verified/README.md) · [TCB](./eva-glue-verified/TCB_AUDIT.md) |

### WP, E-ACSL, CIL Front End, RTE, and Kernel Services

| # | Core | Scope | Ops | Statements | Defects | Links |
| :-: | :--- | :--- | ---: | ---: | ---: | :--- |
| 32 | **`WpQed_core`** | Qed core, WP arith/bitwise/float (`cfloat.mlw`), `Typed`/`Typed+ref`/`Typed+cast` | 148 | 448 | 26 | [README](./wp-qed-verified/README.md) · [TCB](./wp-qed-verified/TCB_AUDIT.md) |
| 33 | **`Eacsl_core`** | E-ACSL typing, RAC translation, segment memory, float literals | 65 | 201 | 10 | [README](./eacsl-verified/README.md) · [TCB](./eacsl-verified/TCB_AUDIT.md) |
| 34 | **`Cil_core`** | CIL front end: C99 typing, layout and bit-fields, constant folding, initializers, `const` substitution | 47 | 165 | 13 | [README](./cil-verified/README.md) · [TCB](./cil-verified/TCB_AUDIT.md) |
| 35 | **`Rte_core`** | RTE plug-in alarm generation and `Alarms` predicates: soundness, exactness, flag monotonicity, trivial-alarm elision | 45 | 266 | 6 | [README](./rte-verified/README.md) · [TCB](./rte-verified/TCB_AUDIT.md) |
| 37 | **`KernelSpec_core`** | Property-status consolidation and `-report`, ghost-code non-interference, generated contracts (`populate_spec`, `infer_assigns`, asm), Reduc `value2acsl` | 34 | 131 | 9 | [README](./kernel-spec-verified/README.md) · [TCB](./kernel-spec-verified/TCB_AUDIT.md) |
| 38 | **`WpVc_core`** | WP CFG calculus, `\at` label normalization and `assigns` frames, sequent simplifiers, WP tacticals | 65 | 189 | 12 | [README](./wp-vc-verified/README.md) · [TCB](./wp-vc-verified/TCB_AUDIT.md) |
| 44 | **`EacslExt_core`** | Extended E-ACSL: contracts, `\at` labels, exit points/injector, logic functions/arrays, inductive predicates, `interlang`, memory tracking, temporal validity, Patricia-trie/`bittree` & libc runtimes | 72 | 146 | 28 | [README](./eacsl-ext-verified/README.md) · [TCB](./eacsl-ext-verified/TCB_AUDIT.md) |

*Note: `MultidimGlue_core` upgrades 8 of `Multidim_core`'s 10 defects to full exported-op theorems without double-counting; `Equality_core` includes `#181` surfaced during drop-in integration (plus kernel crash `#180` counted separately in the 283-defect total); `EvaGlue_core` includes `#198`, surfaced by the unified drop-in full-stack check; Stage 44 (`EacslExt_core`) retains its campaign stage number ahead of in-progress parallel stages.*

---

## Concrete Payoff: 283 Confirmed Live Defects

Across all 39 stages and live drop-in integration, formal specification and differential testing uncovered and reproduced **283 unique live defects** in Frama-C (`34.0~beta` / `35.0~~dev`), each tracked on GitHub (`Harvester57/Frama-C-verification`) and refuted by a Rocq negative-witness theorem:

| Failure Class | Count | Representative Examples |
| :--- | ---: | :--- |
| **Soundness** | `207` | `Ival.c_rem` returns `Bottom` (`#2`); `Fval.backward_cast` drops `+/-inf` (`#4`); `Fval.pow` drops `pow(NaN, 0) = 1` (`#106`); `Taint` `Mem_exec`/`slevel` drops taint (`#34`, `#48`); `Wp.Cfloat` collapses `-0.0` to `+0.0` (`#162`) and `cfloat.mlw` derives `False` on `NaN` (`#165`); `E-ACSL` truncates float literals to `%.12g` (`#182`), drops `\exists` conjuncts (`#191`), ignores behaviors past index 1 in `contract_partial_count_behaviors` (`#254`), returns uninitialized `res` in Patricia-trie `pt_lookup` (`#274`), omits bounds checks in bittree `eacsl_initialized` (`#275`), and launders dangling pointers through function pointers under `--temporal` (`#272`); `Cil.constFold` folds `INT_MAX + 1` to a wrapped constant under `-constfold` (`#199`); `RTE` drops `float_to_int` on typedef/enum targets (`#192`, `#193`); `Equality_domain.coop_eval` returns `Alarmset.none` (`#198`); `Property_status` caches cycle-assumed statuses (`#212`) and Reduc injects `assert \false` as `Valid` on NaN (`#224`); WP havocs guarded `loop assigns` (`#219`) and `Wp.lemma` accepts the goal's own lemma (`#235`). |
| **Fatal crashes / Why3 / E-ACSL UB** | `53` | `Fval.backward_add` `NaN` abort (`#5`); `Symbolic_locs` Mem_exec crash (`#58`); `WP` Why3 ill-typed float `if(x)` (`#167`); Kernel crash on `__attribute__((private))` formal (`#180`); `E-ACSL` unguarded `?:` NULL deref (`#184`), `INT_MIN % -1` SIGFPE (`#189`), `\numof` in logic function `Assert_failure` (`#263`), array equality `__gmpz_cmp(int, int)` SIGSEGV (`#264`), and dropped array-comparison RTE SIGILL (`#269`); `RTE` uncaught `Z.Overflow` (`#197`); `WP` uncaught `Z.Overflow` on `switch` case `>= 2^63` (`#221`). |
| **Non-termination hangs** | `4` | Partitioning/Traces/Numerors fixpoint hangs (`#69`, `#70`, `#76`, `#134`). |
| **Precision / functional** | `16` | `Int_val.forward_comp` `intersects i2 i2` typo (`#11`); `Alarmset.combine` non-canonical empty (`#18`); annotation codec collision (`#146`); `RTE` reports `INT_MAX << 0` as guaranteed error (`#196`); `-eva-precision` overrides explicit `-then` option (`#216`); `E-ACSL` false aborts on valid inductive `!P(0, 2)` (`#262`), non-NUL `strncat` (`#279`), and overlapping `memcmp` (`#281`). |
| **Valid C99 rejected** | `3` | Union initializer with two designators (`#206`); `sizeof` of a VLA type containing a call (`#207`); `!1 || 0` in an enumerator (`#208`). |

See the complete 283-defect tables in [`./docs/DEFECT_CATALOG.md`](./docs/DEFECT_CATALOG.md).

---

## Toolchain, TCB, and Scope Boundaries

- **Unified Track B stack:** Rocq `9.2.0`, `rocq-stdlib 9.2.0`, Flocq `4.2.2`, upstream CompCert `3.18`, OCaml `5.5.2`, Zarith `1.14`, GCC `14.2.0`, Clang `19.1.7`, and Python `>=3.14` (`pytest`, `ruff`, `mypy`).
- **Axiom discipline:** `0` `Admitted` and `0` custom axioms across all 39 stages. Every top-level theorem is audited by `Print Assumptions` into at most three classes: closed under the global context, the 4 standard `Stdlib.Reals` axioms (Flocq/CompCert floats), and CompCert's 2 `Events` parameters (`ClightBigstep` bridge theorems only).
- **Audited shims:** Stages use either the byte-identical `121`-LoC `zarith_shim.ml` or the `607`-LoC Zarith + IEEE-754 `<fenv.h>` shim from [`./fval-verified/rocq/`](./fval-verified/README.md).
- **Remaining gaps to full production adoption:** 32 stages are standalone prototypes not yet wired into live Frama-C; the drop-in adapters remain unverified conversion glue (`EvaGlue_core` proves the invariants they must keep, not the adapter code itself); `Equality_core` still lacks a base-to-expression reverse index for `eqs_kill_zone` and `FMapAVL` lacks subtree sharing; and the rest of Frama-C's CIL front end (beyond `Cil_core`'s typing, layout, folding, initializers and `const` substitution), RTE's Eva-based alarm filtering, the rest of the Eva forward evaluator (valuations, reductions, origins), and WP's `goto` and CFG reachability analysis, pointers and aliasing (its WP model has integer cells only), real numbers and inductive logic definitions remain outside current verified scope.

Full per-stage axiom counts, CompCert bridge details, shim audits, and domain caveats live in [`./docs/TCB_AND_BRIDGES.md`](./docs/TCB_AND_BRIDGES.md). Workspace rules and upstream bug-filing conventions live in [`./AGENTS.md`](./AGENTS.md). Individual stage design plans are under [`./docs/`](./docs/PLAN_DROPIN_INTEGRATION.md).

---

## Quick Start (Windows PowerShell)

### 1. Host Unit Tests & Linters

Validates all checked-in proof/diff reports, Rocq/OCaml source hygiene, LF line endings, and Markdown relative links across all 39 stages plus `dropin-integration`:

```powershell
$env:PYTHONIOENCODING = "utf-8"
python -m pytest -n auto
$tests = (Resolve-Path "*-verified/tests","dropin-integration/tests").Path
python -m ruff check $tests
python -m ruff format --check $tests
python -m mypy $tests
```

### 2. Offline Proof Replay & Live Frama-C Differential Suites

All proof and differential runs execute offline (`--network=none`) via `docker create` + `docker cp` + `docker start -a` + `docker rm -f` (no `-v` bind mounts on OneDrive). See [`./docs/DOCKER_REPRODUCTION.md`](./docs/DOCKER_REPRODUCTION.md) for all 39 image build commands, multi-theory staging recipes, and `$env:FRAMAC_DOCKER_TESTS="1"` integration replay.
