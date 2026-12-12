# Trusted Computing Base Audit: `EacslExt_core`

Scope: [`./rocq/`](./rocq/) (Rocq 9.2 formalization and OCaml extraction) and [`./diff/`](./diff/) (5-part offline differential campaign) of Stage 44, validated against Frama-C `35.0~~dev (Bromine)` (`438c6df4c2`). Counts match [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

## 1. Proof Checker and Libraries

- Track B stack: Rocq 9.2.0 (`rocq-core`, `coq-core`, `rocq-stdlib` 9.2.0), Flocq 4.2.2, CompCert 3.18 (`coq-compcert`), OCaml 5.5.2, Zarith 1.14, installed by [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq), whose `RUN` layers before `LABEL` are byte-identical to `rte-verified/docker/Dockerfile.rocq` and the other Track B domains.
- [`./rocq/EacslExtCompCertBridge.v`](./rocq/EacslExtCompCertBridge.v) imports upstream `coq-compcert.3.18` directly (`compcert.lib.{Integers,Floats}`, `compcert.common.{Values,Memdata,Memory,Events,Globalenvs}`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`); zero manual CompCert mirrors exist.

## 2. Axiom Audit

- Gate 1 of [`./rocq/verify.sh`](./rocq/verify.sh) rejects `Admitted`, `Axiom`, `Axioms`, `Parameter`, `Parameters`, `Conjecture`, `Variable`, `Variables`, `Hypothesis`, `Hypotheses`, `Context`, and `Abort` across all comment-stripped `.v` sources: 0 occurrences found.
- Gate 3 executes `Print Assumptions` for all 130 Theorems ([`./rocq/Extract.v`](./rocq/Extract.v)) and enforces per-file assumption ceilings:
  - 123 Theorems are strictly `Closed under the global context` (100% of `EacslExtContract.v`, `EacslExtLogic.v`, `EacslExtTracking.v`, `EacslExtBittree.v`, `EacslExtApi.v`, and `NegativeWitnesses.v`, plus 11 of 18 Theorems in `EacslExtCompCertBridge.v`).
  - 5 Theorems in `EacslExtCompCertBridge.v` depend only on the four allowlisted `Stdlib.Reals` axioms pulled in by upstream CompCert `Floats`/`Memory`/`Cop`.
  - 2 Theorems in `EacslExtCompCertBridge.v` (`bridge_clight_continue_in_switch_exits_continue`, `bridge_clight_inductive_pattern_first_executes`) depend on those plus CompCert's `Events.external_functions_sem` and `Events.inline_assembly_sem`.
  - Unexpected axioms: 0.

## 3. Scope and Modeling Caveats

- Each of the four core modules (`EacslExtContract.v`, `EacslExtLogic.v`, `EacslExtTracking.v`, `EacslExtBittree.v`) models the core algorithmic invariants and data structures of the corresponding upstream Frama-C E-ACSL OCaml modules and C runtimes rather than a full CIL-to-C compiler pass.
- Upstream defect models (`*_upstream`) capture the exact root cause of each confirmed live defect (`#254`-`#281`) and are validated against both the live reproducer and the live control in Part B and Part E.
- In `EacslExtBittree.v`, the Patricia trie is modeled as a binary radix search tree with strict pivot ordering (`pt_wf`), abstracting away hardware `WORDBITS` mask lookup tables (`PT_MASKS`/`PT_EQ`/`PT_NEQ`) while faithfully capturing `pt_lookup`, `pt_find`, and `bt_contains_ptr`.
- In `EacslExtTracking.v`, `relevance_aliasing_sound` models backward propagation over finite pointer-alias edge graphs; dynamic function-pointer dispatch and `uintptr_t` integer-to-pointer roundtrips are modeled at the transfer-function level.
- The `ClightBigstep` theorems in `EacslExtCompCertBridge.v` are worked examples quantified over arbitrary CompCert environments `(fe, ge, e, le, m)` rather than a full compiler simulation theorem.

## 4. Extraction and OCaml Shims

- Extraction uses the Track B Zarith and float shims ([`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), [`./rocq/float_shim.ml`](./rocq/float_shim.ml), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c)), verified byte-identical to `fval-verified/rocq/` in Gate 1. The `Extract Inductive` and `Extract Inlined Constant` directives in [`./rocq/Extract.v`](./rocq/Extract.v) are part of the TCB.
- Gate 4 verifies that fresh extraction is byte-identical to committed [`./rocq/extracted/eacsl_ext_core_rocq.ml`](./rocq/extracted/eacsl_ext_core_rocq.ml) and `.mli` (ASCII, LF) with 0 `Obj.magic`, 0 `assert false`, 0 `==`, 0 mutable references, 0 `Rdefinitions`, and 0 `Classical`.
- Gate 5 compiles the shims and extracted module under OCaml 5.5.2, checks all 72 `api_*` exports against `EacslExtApi.v`, and runs the smoke test suite.

## 5. Differential Campaign Trust Assumptions

- Both verification (`verify.sh`) and differential testing (`run_diff.sh`) execute strictly offline (`--network=none`) inside ephemeral containers (`docker create` + `docker cp` + `docker start -a` + `docker rm -f`) with zero host bind mounts.
- Part A compiles [`./diff/c99_eacsl_ext_oracle.c`](./diff/c99_eacsl_ext_oracle.c) 4 ways (`gcc`/`clang` x `-O0`/`-O2`, `-Wall -Wextra -Werror`) and under `gcc` ASan+UBSan (`clang` sanitizer runtimes are not installed in `framac-dropin-src:local`).
- Part C runs 20 seeded programs x 20 non-blocking checks under both `-m segment` and `-m bittree` (800 live check outcomes). Part C's `classify` helper uses default-behavior `requires`/`ensures` rather than named behaviors so `-m bittree` does not crash in `contract_clean -> free -> pt_lookup` (Defect `#274`, tested separately in Part B).
