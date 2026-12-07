# Trusted Computing Base Audit: `Mthread_core`

This audit states what must be trusted for the soundness claims in [`./README.md`](./README.md) and what is checked mechanically by [`./rocq/verify.sh`](./rocq/verify.sh), [`./diff/run_diff.sh`](./diff/run_diff.sh), and [`./tests/test_mthread_verified.py`](./tests/test_mthread_verified.py).

---

## 1. Rocq Proof and Axiom Boundary

### 1.1 Toolchain and Composition

- **Stack:** Track B (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, OCaml `5.5.2`, Zarith `1.14`), pinned in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq).
- **Layer Cache Parity:** All `RUN` layers before `LABEL` in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) are byte-identical to [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq) (verified mechanically by [`./tests/test_mthread_verified.py`](./tests/test_mthread_verified.py)).
- **Read-Only Sibling Composition:** `MthreadVerified` composes read-only on `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified` (`MemoryZone`, `ModelTypes`) without modifying any sibling directory.
- **Offline Execution:** Every Docker build and test run uses `--network=none` and `docker cp` into a writable `/tmp/work` directory (never `-v` bind mounts on OneDrive).

### 1.2 Six-Gate Verification (`verify.sh`)

[`./rocq/verify.sh`](./rocq/verify.sh) enforces six gates:

1. **`source_hygiene`:** Comment-stripped scan across every `.v` file verifying zero `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context`, or `Abort`; LF line endings; pure ASCII; zero solver cache files (`.lia.cache`, `.nia.cache`, `.nra.cache`); shim parity with [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml).
2. **`clean_build`:** Isolated `dune build` of the five sibling theories and `MthreadVerified` from scratch.
3. **`assumption_audit`:** Every `Theorem` across all `Mthread*.v`, `LocksetDomain.v`, `Interferences.v`, and `NegativeWitnesses.v` files is audited with `Print Assumptions`. All `6` core modules (`MthreadTypes.v`, `LocksetDomain.v`, `Interferences.v`, `MthreadFixpoint.v`, `MthreadApi.v`, `NegativeWitnesses.v`) are 100% `Closed under the global context` (`146` Theorems, plus `1` closed Theorem in `MthreadCompCertBridge.v`, totaling `147` strictly closed Theorems). CompCert bridge theorems in `MthreadCompCertBridge.v` may only depend on the standard CompCert `Stdlib` axioms (`ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic`, `FunctionalExtensionality.functional_extensionality_dep`) and CompCert's `Events.external_functions_sem` / `Events.inline_assembly_sem` parameters. Zero custom axioms are permitted anywhere.
4. **`extraction_hygiene`:** Scans [`./rocq/extracted/mthread_core_rocq.ml`](./rocq/extracted/mthread_core_rocq.ml) and [`./rocq/extracted/mthread_core_rocq.mli`](./rocq/extracted/mthread_core_rocq.mli) for zero `Obj.magic`, zero `assert false`, zero physical equality (`==`), zero mutable references (`ref`, `:=`, `mutable`), and byte-identical reproducibility against committed extraction.
5. **`ocaml_compile_and_smoke`:** Compiles [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) and `mthread_core_rocq.{mli,ml}` with `ocamlfind ocamlopt -package zarith -linkpkg`, checks `111/111` `api_*` signature parity, and executes native smoke checks.
6. **`negative_witnesses_and_report`:** Audits negative witness theorems for all `9` confirmed live defects (`#95`-`#103`) and `2` design witnesses, cross-checks against [`./diff/diff_report.json`](./diff/diff_report.json), and writes [`./rocq/rocq_report.json`](./rocq/rocq_report.json).

### 1.3 Verified Proof Inventory

From [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (`38.415` s offline clean build):

| File | Lines | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/MthreadTypes.v`](./rocq/MthreadTypes.v) | 1,066 | 54 | 13 | Sorted sets, trilean, multiplicity, thread/mutex status lattices, abstract memory, `MemoryZone` footprints |
| [`./rocq/LocksetDomain.v`](./rocq/LocksetDomain.v) | 997 | 35 | 9 | Thread/mutex registers, weak-update transfers, `Top` unlock fallback, `Mt_domain` lattice and `Mem_exec`, mutual exclusion |
| [`./rocq/Interferences.v`](./rocq/Interferences.v) | 698 | 17 | 9 | Footprint-aware `interf_is_included`, delayed widening, self-replicated applicability, injection on read/write/unlock, RW+WW shared bases |
| [`./rocq/MthreadFixpoint.v`](./rocq/MthreadFixpoint.v) | 615 | 8 | 9 | Concrete SC interleaving semantics (`conc_sys_state`, `conc_step`, `conc_steps`), multi-thread fixpoint soundness (`mthread_fixpoint_sound`) |
| [`./rocq/MthreadApi.v`](./rocq/MthreadApi.v) | 368 | 9 | 0 | `111` exported `api_*` operations + faithful `_upstream` models for `#95`-`#103` and `2` design witnesses |
| [`./rocq/MthreadCompCertBridge.v`](./rocq/MthreadCompCertBridge.v) | 855 | 18 | 7 | Upstream CompCert `3.18` `Memory`/`Clight`/`ClightBigstep` interleaving bridge (`bridge_clight_interleaving_sound`) + `3` worked examples |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 514 | 23 | 0 | Closed refutation + fixed-spec theorems for all `9` live defects (`#95`-`#103`) and `2` design witnesses |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 398 | 0 | 0 | `Print Assumptions` audit (`164` Theorems) and extraction directives |
| **Total** | **5,511** | **164** | **47** | **`211` proved statements, `0` `Admitted`, `147` closed, `11` `Stdlib.Reals`-only, `6` `Stdlib.Reals + CompCert`, `0` unexpected axioms** |

### 1.4 CompCert `3.18` Interleaving Bridge Boundary

[`./rocq/MthreadCompCertBridge.v`](./rocq/MthreadCompCertBridge.v) imports upstream `coq-compcert.3.18` modules directly (`compcert.lib.{Coqlib,Maps,Integers}`, `compcert.common.{AST,Values,Memdata,Memory,Events,Globalenvs}`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`) with zero manual CompCert mirrors. Its soundness theorem (`bridge_clight_interleaving_sound`) covers sequentially-consistent interleavings of `ClightBigstep.exec_stmt` thread steps (`Sskip`, `Sset`, `Sassign`) with shared CompCert `Mem.mem`, mutex lock/unlock transitions, and thread spawn transitions (while thread `suspend` and `cancel` are proved at the register transfer level in [`./rocq/LocksetDomain.v`](./rocq/LocksetDomain.v); thread `join` is not modeled), plus `3` concrete end-to-end worked examples (mutex-protected no-interference, unprotected race capture, and self-replicated workers). Relaxed hardware memory models (TSO, ARM/POWER), compiler reordering across C11 data races, and non-terminating individual statement steps are outside the stated sequentially-consistent interleaving model.

---

## 2. OCaml Extraction and Shim Audit

- **Extracted Files:** [`./rocq/extracted/mthread_core_rocq.ml`](./rocq/extracted/mthread_core_rocq.ml) (`1,911` lines) and [`./rocq/extracted/mthread_core_rocq.mli`](./rocq/extracted/mthread_core_rocq.mli) (`677` lines), exporting `111` `api_*` operations.
- **Shim:** [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` lines) is SHA-256 identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) (checked mechanically by [`./rocq/verify.sh`](./rocq/verify.sh) and [`./tests/test_mthread_verified.py`](./tests/test_mthread_verified.py)). No float shim and no C FFI stubs are used.
- **Trusted Components:** Rocq `9.2.0` kernel and extraction mechanism, upstream CompCert `3.18` definitions, OCaml `5.5.2` compiler/runtime (`ocamlopt`), Zarith `1.14` / GMP, [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), and the faithfulness of the concrete SC interleaving semantics (`conc_step`, `gamma_mt_state`, `interf_covers_write`) and `_upstream` models to Frama-C `34.0~beta`'s Mthread and concurrency OCaml sources.
- **Outside the Proof TCB:** [`./diff/c99_mthread_oracle.c`](./diff/c99_mthread_oracle.c), [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), and [`./tests/test_mthread_verified.py`](./tests/test_mthread_verified.py) are independent checking harnesses; a bug in them cannot invalidate a Rocq theorem.

---

## 3. Differential Suite and C99 Oracle Audit

- **Part A (C99 POSIX `pthreads` + SC Interleaving Oracle):** [`./diff/c99_mthread_oracle.c`](./diff/c99_mthread_oracle.c) (`9` real POSIX `pthreads` deterministic-handshake counterexample witnesses matching `#95`-`#103` + `60` deterministic SC interleaving scenarios, `69` output lines) is compiled four ways (`gcc`/`clang`, `-O2`/`-O0`, `-std=c99 -Wall -Wextra -Werror -pthread`) plus `clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -pthread`. All five binaries produce byte-identical output with zero sanitizer diagnostics.
- **Part B (Live Frama-C `34.0~beta` Reproducers):** Live `frama-c -eva -mthread` replays all `9` confirmed soundness defects (`#95`-`#103`) on minimal C reproducers (`9/9` reproduced live) and verifies both sound controls (`-mt-write-races` for `#99` and plain Cvalue for `#101`).
- **Part C (Seeded Multithreaded Snippets):** `40` seeded multithreaded C99 snippets are analyzed under `default` and `-eva-slevel 8` (`80` runs total) with `0` timeouts and `0` soundness misses.
- **Part D (Direct OCaml Checks):** `10` direct OCaml probes against live `Eva__Mt_register.{Mutex,Thread}` verify lattice order, join upper bounds, the `narrow` non-GLB design witness, and the cardinality-2 strong-lock defect (`#95`) (`10/10` passed).
- **Part E (Extracted `Mthread_core_rocq`):** Exercises all `111/111` exported `api_*` operations, runs `86` lattice/algebraic law checks (`0` failures), `240` randomized concrete interleaving checks (`0` failures), confirms the `no_inject` mutant is caught (`240/240` failures), and contrasts all `9` extracted `_upstream` bug models against verified `Mthread_core_rocq` (`9/9` upstream models reproduce and verified operations fix).
