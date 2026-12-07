# Trusted Computing Base Audit: `Traces_core`

This audit states what must be trusted for the soundness claims in [`./README.md`](./README.md) and what is checked mechanically by [`./rocq/verify.sh`](./rocq/verify.sh), [`./diff/run_diff.sh`](./diff/run_diff.sh), and [`./tests/test_traces_verified.py`](./tests/test_traces_verified.py).

---

## 1. Rocq Proof and Axiom Boundary

### 1.1 Toolchain and Composition

- **Stack:** Track B (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, OCaml `5.5.2`, Zarith `1.14`), pinned in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq).
- **Layer Cache Parity:** All `RUN` layers before `LABEL` in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) are byte-identical to [`../fval-verified/docker/Dockerfile.rocq`](../fval-verified/docker/Dockerfile.rocq) (verified by [`./tests/test_traces_verified.py`](./tests/test_traces_verified.py)).
- **Read-Only Sibling Composition:** `TracesVerified` composes read-only on `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified` (`ModelTypes.base_set`) without modifying any sibling directory.
- **Offline Execution:** Every Docker build and test run uses `--network=none` and `docker cp` into a writable `/tmp/work` directory (never `-v` bind mounts on OneDrive).

### 1.2 Six-Gate Verification (`verify.sh`)

[`./rocq/verify.sh`](./rocq/verify.sh) enforces six gates:

1. **`source_hygiene`:** Comment-stripped scan across every `.v` file verifying zero `Admitted`, `Axiom`, `Axioms`, `Parameter`, `Parameters`, `Conjecture`, `Variable`, `Variables`, `Hypothesis`, `Hypotheses`, `Context`, or `Abort`; ASCII-only, LF line endings, zero tabs; zero solver cache files (`.lia.cache`, `.nia.cache`, `.nra.cache`); zero build artifacts; `zarith_shim.ml` byte-identical to `fval-verified`.
2. **`clean_build`:** Isolated `dune build` of the five sibling theories (`IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`) and `TracesVerified` from scratch.
3. **`assumption_audit`:** Every `Theorem` across all `Traces*.v` and `NegativeWitnesses.v` files is audited with `Print Assumptions`. Core theories (`TracesTypes.v`, `TracesGraph.v`, `TracesDomain.v`, `TracesApi.v`, `NegativeWitnesses.v`) are 100% `Closed under the global context` (`142/142`, zero axioms). CompCert bridge theorems in `TracesCompCertBridge.v` (`30/30`) depend only on the standard CompCert `Stdlib` axioms (`ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic`, `FunctionalExtensionality.functional_extensionality_dep`) and CompCert's `Events.external_functions_sem` / `Events.inline_assembly_sem` parameters. Zero custom axioms are permitted anywhere.
4. **`extraction_hygiene`:** Compares fresh extraction byte-for-byte against [`./rocq/extracted/traces_core_rocq.ml`](./rocq/extracted/traces_core_rocq.ml) and [`./rocq/extracted/traces_core_rocq.mli`](./rocq/extracted/traces_core_rocq.mli) and verifies zero `Obj.magic`, zero `assert false`, zero physical equality (`==`), and zero mutable references (`ref`, `:=`, `mutable`).
5. **`ocaml_compile_and_smoke`:** Verifies signature parity (`111` `api_*` values = `TracesApi.v` = extracted `.mli`), compiles [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) and `traces_core_rocq.{mli,ml}` with `ocamlfind ocamlopt -package zarith -linkpkg`, and runs native smoke checks.
6. **`negative_witnesses_and_report`:** Audits all `17` negative-witness entries (`10` `class=bug` cross-checked against [`./diff/diff_report.json`](./diff/diff_report.json) + `7` `class=design`) and writes [`./rocq/rocq_report.json`](./rocq/rocq_report.json).

### 1.3 Verified Proof Inventory

From [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (`29.599` s offline clean build):

| File | Lines | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/TracesTypes.v`](./rocq/TracesTypes.v) | 380 | 9 | 3 | Trace alphabet, transitions, loop stacks, abstract states, decidable equality |
| [`./rocq/TracesGraph.v`](./rocq/TracesGraph.v) | 1,078 | 33 | 7 | Path acceptance `graph_path`, `gamma_loops`, `gamma_trace`, graph ops, `trace_accept_state` |
| [`./rocq/TracesDomain.v`](./rocq/TracesDomain.v) | 1,320 | 51 | 2 | Lattice & Eva transfer soundness, `Mem_exec` hooks, `_upstream` defect models |
| [`./rocq/TracesApi.v`](./rocq/TracesApi.v) | 319 | 12 | 0 | `111` exported `api_*` operations + API soundness wrapper theorems |
| [`./rocq/TracesCompCertBridge.v`](./rocq/TracesCompCertBridge.v) | 1,446 | 30 | 8 | Upstream CompCert `3.18` `ClightBigstep` execution-trace bridge |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 657 | 37 | 5 | Closed refutation + fixed-spec theorems for `10` live defects (`#72`-`#81`) + `7` design defects |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 405 | 0 | 0 | `Print Assumptions` audit (`172` Theorems) and OCaml extraction directives |
| **Total** | **5,605** | **172** | **25** | **`197` proved statements, `0` `Admitted`, `142` closed, `30` CompCert/`Stdlib.Reals`-only, `0` unexpected axioms** |

### 1.4 CompCert `3.18` Bridge Boundary

[`./rocq/TracesCompCertBridge.v`](./rocq/TracesCompCertBridge.v) imports upstream `coq-compcert.3.18` modules directly (`compcert.lib.{Integers,Floats}`, `compcert.common.{Events,Values,Memory}`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`) with zero manual CompCert mirrors. Its instrumented trace semantics (`exec_stmt_tr`, `exec_sloop_tr`, `eval_funcall_tr`) is proved equivalent (projection and completeness) to `ClightBigstep.exec_stmt` / `eval_funcall` and covers terminating executions across `Sskip`, `Sbreak`, `Scontinue`, `Sreturn`, `Sset`, `Sassign`, `Sbuiltin`, `Ssequence`, `Sifthenelse`, `Sloop`, `Scall` / `eval_funcall` (internal, external/declared, finite-depth recursion), and `Mem_exec` replay. Non-terminating / coinductive infinite traces are outside the stated big-step claim.

### 1.5 Scope and Modeling Caveats

- **Primary vs safe companion exports:** `api_overwrite`, `api_start_call`, and `api_widen` retain upstream-compatible behavior while the verified defect fixes are exported as `api_overwrite_join`, `api_start_call_safe`, and `api_widen_bounded`.
- **`Mem_exec` replay scope:** `traces_filter` is the identity (`fun _ s => s`), so `bridge_memexec_call_replay_sound` and `bridge_memexec_scall_replay_sound` establish replay soundness for identical input trace states (`cur_in = prev_in`) rather than base-filtered projections.
- **Differential harness scope:** In Parts A and C, live Frama-C checks run full `Eva__Analysis.compute ()` NFA acceptance on the C99 programs, while extracted `Traces_core_rocq` checks verify trace-join and acceptance round-trips on the concrete oracle traces. In Part B, explicit sound controls are executed for `#72` and `#76`; the remaining 8 defects are checked directly via CLI or `Eva__Traces_domain.D`.

---

## 2. OCaml Extraction and Shim Audit

- **Extracted Files:** [`./rocq/extracted/traces_core_rocq.ml`](./rocq/extracted/traces_core_rocq.ml) (`2,187` lines) and [`./rocq/extracted/traces_core_rocq.mli`](./rocq/extracted/traces_core_rocq.mli) (`602` lines), exporting `111` `api_*` operations.
- **Shim:** [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` lines) is SHA-256 identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) (checked mechanically by both `verify.sh` and [`./tests/test_traces_verified.py`](./tests/test_traces_verified.py)). No float shim and no C FFI stubs are used.
- **Trusted Components:** Rocq `9.2.0` kernel and extraction mechanism, upstream CompCert `3.18` definitions, OCaml `5.5.2` compiler/runtime (`ocamlopt`), Zarith `1.14` / GMP, [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), and the faithfulness of `gamma_trace` and `_upstream` models to Frama-C `34.0~beta`'s `traces_domain.ml`.
- **Outside the Proof TCB:** [`./diff/c99_traces_oracle.c`](./diff/c99_traces_oracle.c), [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), and [`./tests/test_traces_verified.py`](./tests/test_traces_verified.py) are independent checking harnesses; a bug in them cannot invalidate a Rocq theorem.

---

## 3. Differential Suite and C99 Oracle Audit

- **Part A (4-Way C99 Trace Oracle):** [`./diff/c99_traces_oracle.c`](./diff/c99_traces_oracle.c) (`40` programs, `180` concrete traces) is compiled four ways (`gcc`/`clang`, `-O2`/`-O0`, `-std=c99 -Wall -Wextra -Werror`) plus `clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`. All five binaries produce byte-identical output with zero sanitizer diagnostics. Live Frama-C `-eva-domains traces` NFA acceptance passes `180/180` (`default`) and `102/102` each across `-eva-slevel 16`, `-eva-no-traces-unroll-loop`, and `-eva-traces-unify-loop`; extracted `Traces_core_rocq` passes `180/180`.
- **Part B (Live Defect Replay + Upstream Contrasts):** All `10` confirmed live Frama-C `34.0~beta` defects (`#72`-`#81`) reproduce live via CLI and/or `Eva__Traces_domain.D` (`10/10`), with matching `_upstream` models reproducing and verified `Traces_core_rocq` eliminating all `10/10`.
- **Part C (40 Seeded C99 Snippets):** `40` seeded UB-free snippets (`108` concrete traces, 4-way + ASan/UBSan clean) pass `108/108` on live Frama-C (`default` and `-eva-slevel 8`) and `108/108` on extracted `Traces_core_rocq`.
- **Part D (API Coverage, Lattice/Transfer Laws, Direct Eva):** Exercises `111/111` exported `api_*` operations (`0` missing/unexpected), `3,400` randomized lattice & transfer checks (`0` failures), and `12` direct `Eva__Traces_domain.D` checks (`0` failures).
- **Part E (Cross-Checks & Stress):** Validates `5/5` `-eva-traces-dot` Graphviz exports, `3/3` `-eva-traces-project` regenerations, `19/19` nested-loop / edge-case / latent-design stress checks (`0` failures), and negative-mutant detection.
