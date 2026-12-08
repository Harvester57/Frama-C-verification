# Trusted Computing Base Audit: `FromPdgSlicing_core`

Stage 43 formally verifies the core dependency, PDG, slicing, sparecode,
impact, and scope analyses of Frama-C `35.0~~dev` (`framac-dropin-src:local`,
commit `438c6df4c2`). This document candidly states what the formal proofs
rely on, what they prove, and what remains outside the formal boundary.

## 1. Proof Checker, CompCert Bridge, and Libraries

- **Track B stack**: Rocq `9.2.0` (`rocq-core`, `coq-core`), `rocq-stdlib`
  `9.2.0`, `coq-flocq` `4.2.2`, `coq-compcert` `3.18`, OCaml `5.5.2`,
  Zarith `1.14`, built from [docker/Dockerfile.rocq](./docker/Dockerfile.rocq)
  with identical `RUN` layers before `LABEL` as sibling Track B domains.
- **Direct CompCert `3.18` bridge**:
  [rocq/FromPdgSlicingCompCertBridge.v](./rocq/FromPdgSlicingCompCertBridge.v)
  imports upstream `compcert.lib.{Integers,Maps}`,
  `compcert.common.{AST,Values,Events,Memory}`, and
  `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` directly with zero
  manual CompCert mirrors. It proves four top-level bridge theorems:
  - `compcert_from_noninterference` (two-execution relational
    non-interference over `ClightBigstep.exec_stmt`),
  - `compcert_slice_preserves_exec` (statement/variable slicing semantic
    preservation over `ClightBigstep.exec_stmt`),
  - `compcert_impact_sound` (forward impact soundness over concrete Clight
    mutations), and
  - `compcert_mem_store_disjoint_load` (frame preservation over CompCert
    `Mem.store` / `Mem.load`).
- **Zarith shim**: [rocq/zarith_shim.ml](./rocq/zarith_shim.ml) is
  byte-identical to
  [../fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml)
  (verified by Gate 1 of [rocq/verify.sh](./rocq/verify.sh)).

## 2. Axiom Audit

Gate 3 of [rocq/verify.sh](./rocq/verify.sh) runs `Print Assumptions` on every
`Theorem` and `Corollary` across all 9 proof modules (87 top-level theorems,
recorded in [rocq/axiom_coverage.json](./rocq/axiom_coverage.json)):

- **83 / 87 theorems** (100% of all 8 core modules: `FpsBase`, `FpsFrom`,
  `FpsFromProof`, `FpsPdg`, `FpsSlicing`, `FpsImpactScope`,
  `NegativeWitnesses`, `FromPdgSlicingApi`) are **Closed under the global
  context** (zero axioms).
- **1 / 87 theorems** (`FromPdgSlicingCompCertBridge.compcert_mem_store_disjoint_load`)
  depends only on upstream `Stdlib.Reals` / classical axioms pulled in by
  `compcert.common.Memory`.
- **3 / 87 theorems** (`compcert_from_noninterference`,
  `compcert_slice_preserves_exec`, `compcert_impact_sound`) depend only on
  upstream `Stdlib.Reals` / classical axioms plus upstream CompCert
  `Events` / `Clight` external-call parameters from `ClightBigstep`.
- **Zero custom axioms**, **zero `Admitted`**, **zero `admit`/`Abort`**,
  **zero top-level `Variable`/`Hypothesis`/`Context`**, and **zero
  `Obj.magic`/`assert false`/`==`/mutable references** in extracted OCaml.

## 3. Modeling Scope and Honest Limitations

### 3.1 Core Imperative IR (`FpsBase.v` .. `FpsImpactScope.v`)

- **Flat integer-indexed store + environment oracle**: Memory locations are
  modeled as `Z` identifiers (`loc := Z`) with a pure store `store := loc -> Z`
  and a separate volatile environment oracle `env : loc -> Z` for `is_vol l = true`
  reads. Byte-level sub-object aliasing, pointer provenance, struct padding,
  and dynamic heap allocation (`malloc`/`free`) are abstracted into over-approximated
  target zones (`SStore addr e targets` with soundness precondition
  `stmt_pts_ok` requiring the concrete written address to lie in `targets`).
- **Fuel-bounded big-step semantics (`exec_stmt`)**: Non-interference
  (`from_sound`), slicing preservation (`slice_sound`), and impact soundness
  (`impact_sound`) are proved for terminating executions (`exec_stmt fuel ... = Some s'`).
  Non-terminating executions are modeled explicitly for Callwise reachability
  (`callwise_nonterm_is_bottom`), Impact `all_call_out_nodes` safety
  (`impact_call_out_nonterm_safe`), and Sparecode preservation of non-terminating
  loops (`sparecode_sound`), rather than via a coinductive divergence semantics.
- **Interprocedural summaries and slicing**: Call-summary composition
  (`fm_compose`), recursion fallback (`from_recursive_summary`), per-callee
  Callwise indirect-call formal substitution (`callwise_indirect_merge`),
  PDG call-control wiring (`pdg_build_call_ctrl_edges`), interprocedural
  parameter/global pruning (`prune_call_params`, `prune_globals`), and
  `InImpl` propagation (`slicing_propagate_inimpl`) are verified as standalone
  algebraic and relational models; full whole-program CIL AST pretty-printing
  and type-checking of emitted C are validated differentially (Parts B and C)
  rather than mechanized in Rocq.
- **Unstructured CFG & PDG**: Post-dominator soundness (`postdom_sound`),
  control-dependence soundness (`pdg_ctrl_sound`), and backward/forward PDG
  reachability (`pdg_slice_closed`, `pdg_impact_sound`) are proved over
  general finite directed CFGs (`cfg`) including arbitrary cycles, nested loops,
  and unstructured jumps, independent of structured `stmt` syntax.

### 3.2 CompCert `3.18` Clight Bridge (`FromPdgSlicingCompCertBridge.v`)

- **Supported Clight fragment (`clight_stmt_ok`, `clight_expr_ok`)**:
  The end-to-end `ClightBigstep.exec_stmt` proofs cover pure temporary-variable
  expressions (`Econst_int`, `Etempvar`, `Ebinop` with `add`/`sub`/`mul`/`eq`/`lt`
  on `int32`), `Sskip`, `Sset`, `Ssequence`, `Sifthenelse`, and standard
  `while` loops (`Sloop (Ssequence (Sifthenelse a Sskip Sbreak) body) Sskip`).
  Clight memory loads/stores (`Ederef`/`Sassign`), function calls (`Scall`),
  `Sgoto`/`Sswitch`, and `volatile` memory events are NOT included in
  `clight_stmt_ok`; disjoint-memory framing is bridged separately via
  `compcert_mem_store_disjoint_load` against `Mem.load_store_other`.
- **Termination-insensitive Clight slicing**: `compcert_slice_preserves_exec`
  proves that whenever the original Clight statement terminates under
  `ClightBigstep.exec_stmt`, the sliced statement also terminates with matching
  values on all criterion temporaries. If the original program diverges,
  dropping a dead non-terminating loop would change termination behavior
  (which is why `FpsSlicing.sparecode_sound` separately guards non-terminating
  loops in the core model).

### 3.3 Extraction and OCaml Runtime

- Rocq's OCaml extraction mechanism (`Stdlib.extraction.Extraction`) and the
  OCaml `5.5.2` compiler + Zarith `1.14` C library are part of the TCB.
- Extracted code maps `Z`, `positive`, and `N` to `Zarith_shim.z` (`Z.t`) and
  `nat` to OCaml `int` (bounded to 63-bit signed integers on x86_64; all fuel
  parameters and array lengths in tests are small non-negative integers).
- Every extracted `.ml`/`.mli` file is mechanically audited by Gate 4 of
  [rocq/verify.sh](./rocq/verify.sh) for byte-identity against fresh extraction
  and absence of `Obj.magic`, `assert false`, `==`, mutable refs,
  `Rdefinitions`, and `Classical`.

### 3.4 Differential Suite Scope (`diff/`)

- Live Frama-C testing targets `framac-dropin-src:local` (Frama-C `35.0~~dev`,
  commit `438c6df4c2`) offline (`--network=none`).
- Part B reproducers and paired controls verify all 20 confirmed defects
  (`FPS-01` .. `FPS-20`, GitHub issues `#311` .. `#330`) directly against live
  Frama-C CLI and OCaml APIs, with C99 ASan+UBSan and `clang -O2` execution
  witnesses for runtime-observable miscompilations and false-Valid proofs.
- Part C validates 40 seeded C99 programs (`seed=42`) across `-deps`, `-pdg`,
  `-slice-return`, `-sparecode-analysis`, and `-impact-pragma`, comparing
  4-way compiled binaries (`gcc`/`clang` x `-O0`/`-O2` + UBSan) of original,
  sliced, and sparecode-pruned C programs alongside the extracted Rocq model.
- Part D queries live Frama-C OCaml APIs (`From`, `Pdg`, `Slicing`, `Scope`)
  in-process via `diff_probe_upstream.cmxs`.
- Part E exercises 100% of the 75 exported `api_*` functions (`47` verified +
  `28` `_upstream`), replays 100% of Part A's 4-way C99 oracle, runs 400
  seeded property tests, and catches 100% of 12 injected mutants.
