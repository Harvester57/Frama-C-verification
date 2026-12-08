# Trusted Computing Base Audit: `SpecializedPlugins_core`

Stage 46 formally verifies the core models of ten specialized Frama-C
`35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) plug-ins:
`Aorai`, `Instantiate`, `ACSL-Importer`, `Inout`, `Callgraph`,
`Loop Analysis`, `Nonterm`, `Volatile`, `Security Slicing`, and
`Constant Propagation`. This document candidly states what the formal proofs
rely on, what they prove, and what remains outside the formal boundary.

## 1. Proof Checker, CompCert Bridge, and Libraries

- **Track B stack**: Rocq `9.2.0` (`rocq-core`, `coq-core`), `rocq-stdlib`
  `9.2.0`, `coq-flocq` `4.2.2`, `coq-compcert` `3.18`, OCaml `5.5.2`,
  Zarith `1.14`, built from [./docker/Dockerfile.rocq](./docker/Dockerfile.rocq)
  with identical `RUN` layers before `LABEL` as sibling Track B domains
  ([../from-pdg-slicing-verified/docker/Dockerfile.rocq](../from-pdg-slicing-verified/docker/Dockerfile.rocq)).
- **Direct CompCert `3.18` bridge**:
  [./rocq/SpecializedPluginsCompCertBridge.v](./rocq/SpecializedPluginsCompCertBridge.v)
  imports upstream `compcert.lib.{Coqlib,Maps,Integers,Floats}`,
  `compcert.common.{AST,Values,Events,Memory,Globalenvs}`, and
  `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` directly with zero
  manual CompCert mirrors. It proves 12 top-level bridge theorems:
  - `compcert_aorai_cond_simplify_preserves_eval` and
    `compcert_aorai_trace_preservation` (Aorai guard simplification and
    synchronized automaton trace preservation over `Clight.eval_expr` and
    `ClightBigstep.exec_stmt`),
  - `compcert_mem_store_disjoint_load`,
    `compcert_instantiate_memmove_refinement`,
    `compcert_instantiate_memset_refinement`, and
    `compcert_instantiate_memcmp_float_witness` (disjoint memory framing,
    overlapping `memmove` and `memset` byte-level refinement over
    `Mem.loadbytes`/`Mem.storebytes`, and IEEE-754 `+0.0`/`-0.0` distinctness
    in `Floats.Float`),
  - `compcert_inout_noninterference` (two-execution relational non-interference
    for `SpInoutCallgraph.inout_eval` over `ClightBigstep.exec_stmt`),
  - `compcert_cp_preserves_exec` and `compcert_cp_verified_set_preserves_exec`
    (verified constant folding preservation over `ClightBigstep.exec_stmt`),
  - `compcert_nonterm_terminating_no_fp` (terminating Clight executions induce
    CFG return paths with zero false-positive cycle warnings), and
  - `compcert_loop_int_wraparound` and `compcert_int64_and_byte_wraparound`
    (exact modular wraparound equivalence between CompCert `Integers` and
    `SpLoopAnalysis.wrap_int`).
- **Zarith shim**: [./rocq/zarith_shim.ml](./rocq/zarith_shim.ml) is
  byte-identical to
  [../fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml)
  (verified by Gate 1 of [./rocq/verify.sh](./rocq/verify.sh)).

## 2. Axiom Audit

Gate 3 of [./rocq/verify.sh](./rocq/verify.sh) runs `Print Assumptions` on
every `Theorem` and `Corollary` across all 11 proof modules (212 top-level
theorems, recorded in [./rocq/axiom_coverage.json](./rocq/axiom_coverage.json)):

- **203 / 212 theorems** (100% of all 10 core/witness/API modules: `SpBase`,
  `SpAorai`, `SpAoraiProof`, `SpInstantiate`, `SpAcslImporter`,
  `SpInoutCallgraph`, `SpLoopAnalysis`, `SpNontermMisc`, `NegativeWitnesses`,
  `SpecializedPluginsApi`, plus 3 closed theorems in
  `SpecializedPluginsCompCertBridge`) are **Closed under the global context**
  (zero axioms).
- **4 / 212 theorems** (`compcert_aorai_cond_simplify_preserves_eval`,
  `compcert_mem_store_disjoint_load`,
  `compcert_instantiate_memcmp_float_witness`, `compcert_loop_int_wraparound`)
  depend only on upstream `Stdlib.Reals` / classical axioms pulled in by
  `compcert.common.Memory` / `compcert.lib.Floats` / `compcert.cfrontend.Clight`.
- **5 / 212 theorems** (`compcert_aorai_trace_preservation`,
  `compcert_inout_noninterference`, `compcert_cp_preserves_exec`,
  `compcert_cp_verified_set_preserves_exec`,
  `compcert_nonterm_terminating_no_fp`) depend only on upstream `Stdlib.Reals`
  / classical axioms plus upstream CompCert `Events` / `Clight` external-call
  parameters from `ClightBigstep`.
- **Zero custom axioms**, **zero `Admitted`**, **zero `admit`/`Abort`**,
  **zero top-level `Variable`/`Hypothesis`/`Context`**, **zero build warnings**,
  and **zero `Obj.magic`/`assert false`/`==`/mutable references** in extracted
  OCaml.

## 3. Modeling Scope and Honest Limitations

### 3.1 Core Plugin Models (`SpBase.v` .. `SpNontermMisc.v`)

- **Flat byte-addressed and location-indexed models**: Byte-level `memmove`,
  `memset`, `memcmp`, and `calloc` models (`SpInstantiate.v`) operate on a
  pure byte map `bmem := Z -> Z`; dataflow, inout, security-slicing, and
  constant-propagation models operate on finite integer-indexed `zone` lists
  and pure `store := loc -> Z` environments. Full C pointer provenance,
  concurrent threads, and arbitrary dynamic allocation aliasing are abstracted
  to explicit soundness preconditions (such as `ct_has_unique_repr`,
  `cp_eva_sound`, and `ipdg_sem_sound`).
- **Fuel-bounded execution & termination models**: Loop unrolling
  (`SpAcslImporter.v`), region compilation (`SpLoopAnalysis.v`), and graph
  reachability (`SpBase.v`, `SpInoutCallgraph.v`, `SpNontermMisc.v`) use
  structurally terminating fuel-bounded recursion proved complete above graph
  or rank size. Non-termination (`Nonterm`) is modeled over finite Eva-annotated
  CFGs with explicit closed-cycle and call-outcome rules rather than a
  coinductive trace semantics over arbitrary C code.
- **Standalone algebraic/relational verification vs. full CIL AST**: The
  plug-in algorithms (guard DNF simplification, init-time 3-valued evaluation,
  nested-loop exit composition, ACSL scoping/include resolution, volatile path
  matching and hook rewriting, callgraph subgraph/pruning, and constant folding
  guards) are mechanized in Rocq as standalone functional models. Full CIL AST
  parsing, Frama-C kernel project management, and emitted C pretty-printing
  are validated differentially against live Frama-C `35.0~~dev` in Parts B, C,
  and D rather than mechanized inside Rocq.

### 3.2 CompCert `3.18` Clight Bridge (`SpecializedPluginsCompCertBridge.v`)

- **Supported Clight fragment**: The `ClightBigstep.exec_stmt` bridge theorems
  cover pure temporary-variable expressions (`Econst_int`, `Etempvar`, integer
  `Ebinop`), `Sskip`, `Sset`, `Ssequence`, `Sifthenelse`, and structured
  `while` loops, while byte-level memory refinement (`memmove`, `memset`) and
  IEEE-754 `+0.0`/`-0.0` float equality are bridged directly against CompCert
  `Mem.loadbytes`/`Mem.storebytes`/`Mem.load_store_other` and `Floats.Float`.
  Arbitrary unstructured `Sgoto`/`Sswitch`, variadic calls, and C11 atomics
  are outside the mechanized Clight fragment.
- **Termination-sensitive vs. termination-insensitive properties**:
  `compcert_inout_noninterference`, `compcert_cp_preserves_exec`, and
  `compcert_aorai_trace_preservation` quantify over terminating Clight
  executions (`ClightBigstep.exec_stmt`); `compcert_nonterm_terminating_no_fp`
  specifically proves that terminating Clight executions cannot trigger false
  closed-cycle warnings.

### 3.3 Extraction and OCaml Runtime

- Rocq's OCaml extraction mechanism (`Stdlib.extraction.Extraction`), OCaml
  `5.5.2`, and Zarith `1.14` are part of the TCB.
- Extracted code maps `Z`, `positive`, and `N` to `Zarith_shim.z` (`Z.t`) and
  `nat` to OCaml `int` (63-bit signed integers on x86_64; all fuel parameters
  and counts in tests are small non-negative integers).
- Gate 4 of [./rocq/verify.sh](./rocq/verify.sh) mechanically verifies that
  fresh extraction is byte-identical to the committed
  [./rocq/extracted/specialized_plugins_core_rocq.ml](./rocq/extracted/specialized_plugins_core_rocq.ml)
  and
  [./rocq/extracted/specialized_plugins_core_rocq.mli](./rocq/extracted/specialized_plugins_core_rocq.mli)
  with zero `Obj.magic`, `assert false`, `==`, mutable refs, `Rdefinitions`, or
  `Classical`.

### 3.4 Differential Suite Scope (`diff/`)

- Live Frama-C testing targets `framac-dropin-src:local` (Frama-C `35.0~~dev`,
  commit `438c6df4c2`) strictly offline (`--network=none`).
- Part A validates 34 `KEY=VALUE` ground-truth C99 behaviors across 4 compiler
  configurations (`gcc`/`clang` x `-O0`/`-O2`) plus `gcc` ASan+UBSan.
- Part B reproduces all 36 confirmed live defects (`SP-01` .. `SP-36`, GitHub
  issues `#342` .. `#377`) with 36 paired controls via
  [./diff/live/partb_runner.py](./diff/live/partb_runner.py).
- Part C validates 36 seeded C99 programs (`seed=42`) across 6 families through
  `-aorai-automata`, `-instantiate`, `-inout`, `-volatile`, `-loop`, `-cg`,
  `-eva -nonterm`, and `-scf`, comparing 4-way compiled binaries (+ ASan/UBSan)
  of original, `-scf`, `-instantiate`, and `-aorai` outputs against the
  extracted Rocq model ([./diff/partc_model.ml](./diff/partc_model.ml)).
- Part D queries live Frama-C OCaml APIs (`Inout`, `Callgraph`,
  `LoopAnalysis`, `Constant_Propagation`, `Security_slicing`) in-process via
  `diff_probe_upstream.cmxs` on all 36 seeded programs.
- Part E exercises 100% of all 116 exported `api_*` functions (`64` verified +
  `52` `_upstream`), replays 100% of Part A's 34 oracle lines, validates all
  36 negative-witness pairs, runs 480 seeded property sweeps, and kills 100%
  of 16 injected mutants.
