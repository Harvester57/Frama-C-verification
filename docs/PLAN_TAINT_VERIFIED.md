# Architecture & Verification Plan: Formally Verified `Taint_core` (`taint-verified/`)

> **Status: COMPLETED (Shipped in [`../taint-verified/README.md`](../taint-verified/README.md))**
>
> Target: Frama-C `34.0~beta` Eva `Taint` domain (`taint_domain.ml` / `taint_domain.mli`, `-eva-domains taint`), formalized on the unified Track B stack of [`../AGENTS.md`](../AGENTS.md) and composed read-only over `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified`.

---

## 1. Architecture (`taint-verified/`)

### 1.1 Unified Track B Stack & Composition

- **Prover & Extraction Stack:** Rocq `9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, OCaml `5.5.2`, `zarith.1.14`, `dune` (`(lang dune 3.21)`, `(using rocq 0.11)`).
- **Docker Layer Cache Sharing:** [`../taint-verified/docker/Dockerfile.rocq`](../taint-verified/docker/Dockerfile.rocq) keeps byte-identical `RUN` layers before `LABEL` relative to [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq), producing `taint-rocq:local`.
- **Read-Only Sibling Composition:** Theory `TaintVerified` (declared in [`../taint-verified/rocq/dune`](../taint-verified/rocq/dune) and [`../taint-verified/rocq/_CoqProject`](../taint-verified/rocq/_CoqProject)) composes read-only on:
  - `IvalVerified` ([`../ival-verified/README.md`](../ival-verified/README.md))
  - `FvalVerified` ([`../fval-verified/README.md`](../fval-verified/README.md))
  - `OffsetmapVerified` ([`../offsetmap-verified/README.md`](../offsetmap-verified/README.md))
  - `CvalueVerified` ([`../cvalue-verified/README.md`](../cvalue-verified/README.md))
  - `ModelVerified` ([`../model-verified/README.md`](../model-verified/README.md)) — specifically `ModelVerified.MemoryZone` and `ModelVerified.LmapBitwise`
- **No Float Shim Required:** Like `ModelVerified`, `TaintVerified` depends only on integer/zone/bit-offsetmap operations and uses the byte-identical [`../taint-verified/rocq/zarith_shim.ml`](../taint-verified/rocq/zarith_shim.ml) copied from [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml).

### 1.2 Upstream Domain Structure

Frama-C `34.0~beta`'s `Taint_domain` (`frama-c-eva/core/domains/taint_domain.ml`, `1,236` LoC; `taint_domain.mli`, `39` LoC) tracks per-namespace data-dependency and control-dependency taint over `Memory_zone.t`:

- **Single taint state (`taint_state`):** `{ locs_data : Memory_zone.t; locs_control : Memory_zone.t; assume_stmts : Stmt.Set.t; tainted_call : bool }`.
- **Multi-taint lattice (`LatticeMultiTaint`):** finite map from taint namespace strings (`"default"`, `"private"`, `"public"`, user-defined names) to `taint_state`, with `Top` / `Map` structure.
- **Public query API (`taint_domain.mli`):** `type taint = Direct | Indirect | Untainted`, `is_tainted`, `taint_names`, and `taint_names_by_kind`.
- **Domain transfer functions:** expression taint evaluation (value + indirect address/index taint), `assign` (strong vs weak updates, struct/union copies, imprecise locations), `assume` (control-dependency tracking via `assume_stmts` and control-dependence graph), ACSL `//@ taint` / `//@ untaint`, interprocedural `start_call` / `finalize_call` / `enter_scope` / `leave_scope`, and `Mem_exec` `relate` / `filter` / `reuse`.

---

## 2. Formalization Plan (`taint-verified/rocq/`)

| Module | Owner | Scope |
| :--- | :--- | :--- |
| `TaintTypes.v` | `rocq-core` | Taint lattice (`Untainted < Indirect < Direct`), per-name taint maps, bit-granular taint maps over `ModelVerified.LmapBitwise` and `ModelVerified.MemoryZone`, and relational two-execution non-interference concretization `gamma_taint` (cleanly distinguishing direct data taint from indirect control taint). |
| `TaintState.v` | `rocq-core` | Taint domain state (bit-granular taint store, active control-dependency stack/zones, named taint sets); well-formedness (`wf`) and soundness for `empty`, `top`, `is_included`, `join`, `widen`, `narrow`, `is_tainted`, `taint_names_by_kind`, strong vs weak taint updates (weak writes may taint, never untaint), and `relate` / `filter` / `reuse`. |
| `TaintDomain.v` | `rocq-core` | Soundness of expression taint evaluation (including `*p` / `a[i]` indirect address vs value taint), `assign` (strong/weak, struct copy, imprecise locations, bitfields), `assume` / branch-condition control-taint propagation, loop and early-exit (`return`/`break`) control-taint scoping, ACSL taint/untaint annotations, interprocedural `start_call` / `finalize_call` / `enter_scope` / `leave_scope` (including recursion and `memexec` `filter`/`reuse` fixes), plus faithful `_upstream` models for confirmed live defects. |
| `TaintApi.v` | `rocq-core` | Non-dependent OCaml extraction interface exporting `api_*` operations over `zarith_shim.ml`. |
| `TaintCompCertBridge.v` | `rocq-bridge` | Upstream CompCert `3.18` two-execution Clight non-interference bridge over `ClightBigstep.exec_stmt` (zero manual CompCert mirrors). |
| `NegativeWitnesses.v` | `rocq-core` | Closed refutation (`refute_buggy_*`) and fixed-spec (`fixed_*_satisfies_spec`) theorems for every confirmed Frama-C `34.0~beta` `Taint` defect (including `#33`, `#34`, and all newly discovered defects). |
| `Extract.v` | `rocq-core` | `Print Assumptions` audit directives covering every `Theorem` across all `Taint*.v` and `NegativeWitnesses.v` files, plus extraction to `extracted/taint_core_rocq.{ml,mli}`. |

---

## 3. CompCert `3.18` Two-Execution Non-Interference Bridge

`TaintCompCertBridge.v` imports upstream `coq-compcert.3.18` modules directly (`compcert.common.{Values,Memory,Globalenvs,Events}`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`) with zero manual CompCert mirrors.

- **Relational Non-Interference Property:** Given two initial Clight memories and environments `(e1, le1, m1)` and `(e2, le2, m2)` that agree on every byte/variable outside the tainted zone of an abstract taint state `s`, and two terminating `ClightBigstep.exec_stmt` executions of statement `stmt` yielding post-states `(le1', m1')` and `(le2', m2')`, every location marked `Untainted` in the abstract post-state `transfer(s, stmt)` agrees in `(le1', m1')` and `(le2', m2')`.
- **Statement Coverage:** `Sskip`, `Sset`, `Sassign`, `Ssequence`, `Sifthenelse` (both untainted and tainted branch conditions), `Sloop`, and `Scall` / `eval_funcall`.

---

## 4. Bug Hunt Scope (Frama-C `34.0~beta`)

The live bug hunt targets Frama-C `34.0~beta` Eva (`frama-c -eva -eva-domains taint`) inside `framac-analysis:latest` (executed strictly offline via `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f`).

### 4.1 Known Tracked Defects

- **Issue `#33`:** Recursion `leave_scope` taint loss / premature clearing of recursive local variables.
- **Issue `#34`:** `Mem_exec` + `Taint_domain.filter` interaction defect.

### 4.2 Systematic Audit Matrix

1. **Control-taint scoping:** `switch`, `goto`, `break`, `continue`, early `return`, nested loops, short-circuit `&&`/`||`, `assume_stmts` / `tainted_call` propagation and `top` / `is_included` handling.
2. **Indirect pointer and array-index taint:** `a[tainted_idx] = 0`, `*tainted_ptr = 0`, reading `a[tainted_idx]`, weak writes accidentally untainting, partial/bitfield/overlapping writes, struct/union copies.
3. **Direct vs Indirect classification:** data-dependent values misclassified as `Indirect` or `Untainted`.
4. **Multi-taint lattice interactions:** multiple named taints under `join`, `widen`, `narrow`, `is_included`, `filter`, and `reuse`.
5. **Specifications & reductions:** backward reduction (`assume`) under tainted conditions, `assigns` / function specs, ACSL `//@ taint` / `//@ untaint`, and `Lmap_bitwise` / `Memory_zone` edge cases.

Every newly confirmed defect is immediately tracked as a GitHub issue on `Harvester57/Frama-C-verification` (without duplicating existing issues) and refuted in `NegativeWitnesses.v`.

---

## 5. Differential Testing & Two-Execution Oracle (`taint-verified/diff/`)

- **Live Differential Probe (`diff_probe.ml` / `run_diff.sh`):** Compares extracted `Taint_core_rocq` against live Frama-C `34.0~beta` `Taint_domain` across lattice laws, single/multi-taint operations, strong/weak assignments, control-taint propagation, interprocedural scoping, `filter`/`reuse`, and regression witnesses.
- **Concrete Two-Execution C99 Oracle:** Compiles and executes C99 test programs under `gcc`/`clang` with paired inputs differing only in tainted sources, verifying that every location whose concrete value differs between paired executions is marked tainted (zero false negatives) by `Taint_core_rocq`, while surfacing any Frama-C soundness violations.
- **Offline Execution:** All Docker invocations use `--network=none` and `docker cp` into a writable `/tmp/work` directory (never `-v` bind mounts on OneDrive).

---

## 6. TCB Boundaries & Six-Gate Verification

[`../taint-verified/rocq/verify.sh`](../taint-verified/rocq/verify.sh) enforces six mandatory offline gates matching sibling `*-verified/` domains:

1. **Gate 1 (Proof Hygiene):** Comment-stripped scan across every `.v` file on disk verifying zero `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context`, or `Abort`; ASCII-only, LF line endings, zero tabs.
2. **Gate 2 (Clean Multi-Theory Build):** Isolated `dune build` in a temporary directory composing read-only copies of `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified` with `TaintVerified`; verifies zero `.lia.cache`/`.nia.cache`/`.nra.cache` pollution.
3. **Gate 3 (`Print Assumptions` Audit):** Every `Theorem` in every `Taint*.v` and `NegativeWitnesses.v` file must have a matching `Print Assumptions` directive in `Extract.v` with zero custom or unexpected axioms.
4. **Gate 4 (Extraction Hygiene):** Copies `extracted/taint_core_rocq.{ml,mli}` (LF) and enforces zero `Obj.magic`, zero `assert false`, zero `==`, and zero mutable references (`ref`, `:=`, `mutable`).
5. **Gate 5 (OCaml Native Compilation & Smoke Check):** Compiles `zarith_shim.ml` + `extracted/taint_core_rocq.{mli,ml}` + signature/witness smoke harness with `ocamlfind ocamlopt -package zarith -linkpkg` and executes it.
6. **Gate 6 (Machine-Readable Report):** Emits `taint-verified/rocq/rocq_report.json` with exact theorem/lemma/LoC counts, assumption audit results, and sibling composition metadata.

**Trusted Computing Base (TCB):** Rocq `9.2.0` kernel, OCaml `5.5.2` compiler and runtime, GMP / Zarith `1.14`, the audited `121`-LoC [`../taint-verified/rocq/zarith_shim.ml`](../taint-verified/rocq/zarith_shim.ml), and the formal specification of `gamma_taint` / Clight non-interference in `TaintTypes.v` and `TaintCompCertBridge.v`.
