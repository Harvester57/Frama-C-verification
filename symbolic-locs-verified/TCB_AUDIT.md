# Trusted Computing Base Audit: `SymbolicLocs_core`

This audit states what has to be trusted for the claims of [`./README.md`](./README.md) and what was checked mechanically. Figures come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

---

## 1. Rocq Proof and Axiom Boundary

### 1.1 Toolchain

Rocq `9.2.0` (the report records "The Rocq Prover, version 9.2"), Flocq `4.2.2`, upstream `coq-compcert.3.18`, OCaml `5.5.2`, Zarith `1.14`, all pinned in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq). The layers of that file before `LABEL` are byte-identical to those of the `Engine_core` image (checked by the test suite). The build runs offline (`docker create --network=none`).

### 1.2 Gates of `verify.sh`

[`./rocq/verify.sh`](./rocq/verify.sh) passes 6/6 gates:

1. `source_hygiene`: no `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context` or `Abort` in the comment-stripped `.v` files; ASCII, LF, no tab; no solver cache; shim parity with `fval-verified`.
2. `clean_build`: `dune build` of the six sibling theories (`HptmapVerified`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`) and of `SymbolicLocsVerified` from scratch.
3. `assumption_audit`: every theorem is under `Print Assumptions` in `Extract.v` and falls in one of the three allowed classes; the CompCert parameters may appear in the bridge only.
4. `extraction_hygiene`: no `Obj.magic`, `assert false`, physical equality or mutable reference in the two extracted modules; both are identical to the committed files; `Extract.v` and `ExtractDiff.v` state the same directives and every block of `symbolic_locs_core_rocq` appears verbatim in `symbolic_locs_diff_rocq`.
5. `ocaml_compile_and_smoke`: both modules compile against the shims, the `34` values of `symbolic_locs_core_rocq` are checked against a typed signature, the `126` `api_*` values of `symbolic_locs_diff_rocq` against `SymLocApi.v`, and a smoke test runs, on `symbolic_locs_diff_rocq`, the verified operations and the upstream models of all five live defects.
6. `negative_witnesses_and_report`: the `WITNESS` catalogue of `NegativeWitnesses.v` is checked against the theorem names and against [`./diff/diff_report.json`](./diff/diff_report.json) (every entry of class `bug` must be confirmed live in the diff report), and [`./rocq/rocq_report.json`](./rocq/rocq_report.json) is written.

### 1.3 Files

| File | Lines | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/SymLocTypes.v`](./rocq/SymLocTypes.v) | 2,352 | 20 | 109 | Symbolic expressions, 30-bit hash, `HptmapVerified` `kmap`/`bmap`, concrete memory and evaluation, zones, key validity, concretization, frame theorems |
| [`./rocq/SymLocState.v`](./rocq/SymLocState.v) | 1,178 | 55 | 15 | State Patricia-tree maps and invariant, key insertion and O(log N) removal, zone invalidation, O(1)-sharing `_hc` lattice |
| [`./rocq/SymLocDomain.v`](./rocq/SymLocDomain.v) | 1,037 | 43 | 22 | Transfer functions, scopes, `free`, recursion, Mem_exec, and the `_upstream` models |
| [`./rocq/SymLocsCexp.v`](./rocq/SymLocsCexp.v) | 906 | 25 | 6 | Hash-consed `_hc` transfer suite, tagged CIL/Eva expression/lval lowering, bit-to-byte floor coarsening, canonical state comparison/hashing |
| [`./rocq/SymLocApi.v`](./rocq/SymLocApi.v) | 485 | 27 | 0 | Exported non-dependent `SYMBOLIC_LOCS_CORE` API (126 `api_*` values) and API-level theorems |
| [`./rocq/SymLocCompCertBridge.v`](./rocq/SymLocCompCertBridge.v) | 1,202 | 33 | 30 | Direct CompCert `3.18` `Clight` / `ClightBigstep` bridge |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 509 | 24 | 20 | 8 catalogued negative witnesses (5 live bugs, 2 preconditions, 1 candidate) |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 505 | 0 | 0 | Assumption audit, OCaml extraction directives, extraction of `symbolic_locs_core_rocq` (the 34 values Frama-C names) |
| [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) | 353 | 0 | 0 | Extraction of `symbolic_locs_diff_rocq` (the 131 roots of the differential harness), same directives |

Total: `8,527` lines, `227` Theorems, `202` Lemmas, `429` proved statements, `0` `Admitted`.

### 1.4 Axiom partition

All `227` theorems are audited; `unexpected_axioms` is empty.

| Class | Count | Where |
| :--- | ---: | :--- |
| Closed under the global context | `95` | `SymLocTypes.v` (`10`), `SymLocState.v` (`28`), `SymLocDomain.v` (`19`), `SymLocsCexp.v` (`18`), `SymLocApi.v` (`2`), `NegativeWitnesses.v` (`10`), bridge (`8`) |
| The 4 standard `Stdlib.Reals` axioms only | `117` | `SymLocTypes.v` (`10`), `SymLocState.v` (`27`), `SymLocDomain.v` (`24`), `SymLocsCexp.v` (`7`), `SymLocApi.v` (`25`), `NegativeWitnesses.v` (`14`), bridge (`10`) |
| Those 4 axioms plus CompCert's two `Events` parameters | `15` | Bridge theorems over `ClightBigstep.exec_stmt` (`bridge_stmt_*`, `bridge_sassign_frame`, the worked examples) |

The 4 axioms are `ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic` and `FunctionalExtensionality.functional_extensionality_dep`. This stage differs from `Equality_core` on one point: its core files are not axiom-free. A state binds keys to abstract values of `CvalueVerified`, whose concretization `CvalTypes.gamma_cval` goes through Flocq and the real numbers of the standard library; every theorem that mentions `gamma_state` inherits the 4 axioms from there. The theorems that are purely structural (order on expressions, sortedness, well-formedness of the maps, computed instances) are closed. The two parameters are `Events.external_functions_sem` and `Events.inline_assembly_sem`, declared by CompCert itself; the bridge uses no property of them. No axiom is declared in this directory.

### 1.5 CompCert bridge

`33` theorems and `30` lemmas over `compcert.lib.{Integers,Floats}`, `compcert.common.{Values,Memory}` and `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`, imported directly (no manual mirror; checked by the test suite). What has to be trusted here is the modelling choice stated in [`./rocq/SymLocCompCertBridge.v`](./rocq/SymLocCompCertBridge.v): big-step terminating executions (`ClightBigstep.exec_stmt`), scalar values, a bridge state that binds Clight expressions to abstract values (`clight_sl_state`) with the concretization `clight_gamma`, and non-aliasing preconditions on `Sassign` (`expr_disjoint_cell`). The determinism and store-frame lemmas of its Section 2 follow those of [`../equality-verified/rocq/EqCompCertBridge.v`](../equality-verified/rocq/EqCompCertBridge.v) and are proved again here; `EqualityVerified` is not a dependency.

### 1.6 Negative witnesses

8 entries and `24` theorems (`10` closed, `14` with the 4 `Stdlib.Reals` axioms). The class of an entry is one field of a `WITNESS` line, read by `verify.sh`:

| Class | Entries |
| :--- | :--- |
| `bug` (confirmed live by the differential probe) | `bug_memexec_stale_reuse` (`live_memexec_stale_reuse`), `bug_memexec_merge_crash` (`live_memexec_merge_crash`), `bug_free_dangling` (`live_free_dangling`), `bug_recursive_finalize_stale` (`live_recursive_finalize_stale`), `bug_recursive_start_stale` (`live_recursive_start_stale`) |
| `precond` (model-level soundness preconditions) | `precond_leave_scope_syntactic` (removal by base at scope exit), `precond_assign_self_reference` (guard of the weak update) |
| `cand` (candidate, not confirmed live) | `cand_widen_orphan_zone` (zone kept for a key whose value is dropped) |

A refutation is a statement about the transcription of the upstream code in the model (`sl_reuse_upstream`, `sl_free_upstream`, `sl_finalize_call_upstream`, `sl_start_call_upstream`, `sl_leave_scope_upstream`, `sl_widen_upstream`). That the transcription is faithful is trusted, supported for all five `bug` entries by live reproduction on Frama-C `34.0~beta` and by Part E of the differential probe. The crash entry models the failed `assert false` as `sl_reuse_upstream` returning `None`.

---

## 2. OCaml Extraction and Shim Audit

### 2.1 Extraction

[`./rocq/Extract.v`](./rocq/Extract.v) extracts the 34 values that a Frama-C file names (29 `SymLocApi.api_*` operations and the `SymLocTypes` functions `sym_expr_hash`, `aval_eqb`, `zone_eqb`, `klist_eqb` and `bkt_eqb`, which the adapter's hash-consing tables call) to [`./rocq/extracted/symbolic_locs_core_rocq.ml`](./rocq/extracted/symbolic_locs_core_rocq.ml) (`3,575` lines) and its `.mli` (`907` lines): this is the module Frama-C links. [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) states the same directives and extracts the `126` `SymLocApi.api_*` values and the same five functions (`131` roots) to [`./rocq/extracted/symbolic_locs_diff_rocq.ml`](./rocq/extracted/symbolic_locs_diff_rocq.ml) (`5,138` lines) and its `.mli` (`1,327` lines), which the differential harness links. Gate 4 and the test suite check the hygiene properties of both modules and that a fresh extraction is byte-identical to the committed files; gate 4 also checks that both files state the same directives and that every block of `symbolic_locs_core_rocq.{ml,mli}` appears verbatim in `symbolic_locs_diff_rocq.{ml,mli}`, so the code Frama-C links is code the harness runs.

### 2.2 Shims

[`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` lines), [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (`361` lines) and [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`125` lines) are byte-identical to the files of the same name in [`../fval-verified/rocq/`](../fval-verified/rocq/float_shim.ml) (checked by `verify.sh` and by the test suite). The extraction directives are those of `Cvalue_core`: integers go to Zarith through `Zarith_shim`, and the float operations of `FvalVerified` that abstract values need go to `Float_shim`. The symbolic locations model itself stores floats as IEEE-754 bit patterns and performs no float arithmetic.

### 2.3 Extraction realizations

- `Z`, `positive` and `N` are realized by Zarith integers through the shim; `nat` is realized by OCaml `int` (`0`, `Stdlib.succ`); `comparison` is realized by OCaml `int`. The `nat`-to-`int` realization is exact only below `max_int`; no proof bounds the `nat` values of the model, which is a trusted point of the extraction.
- `Extract.v` carries the realizations and inexact pruning stubs of `Cvalue_core` for standard-library helpers the model never calls (such as `Pos.size`, `Pos.iter`, `Z.even`, `Z.sqrtrem`). The test suite checks that none of the stub bodies is used in the two extracted `.ml` files: five of them do not occur at all, and the two whose text is also that of an ordinary case arm (`(fun _ -> false)`, `(fun _ -> Zarith_shim.z_zero)`) occur only as case arms of comparisons and of `N.land`, never applied to a value.

### 2.4 Trusted

The Rocq kernel and extractor, Flocq and CompCert definitions, `ocamlopt`, a C compiler for the float stubs, Zarith and GMP, the three shim files, and the five sibling theories as they are on `main`.

### 2.5 Not in the proof TCB

The Python test suite, `verify.sh` as a script, the differential probe and the C99 oracle are checking tools: an error in them can hide a problem but cannot make a Rocq theorem false.

---

## 3. C99 Oracle and Differential Probe Audit

### 3.1 Oracle

[`./diff/c99_symbolic_locs_oracle.c`](./diff/c99_symbolic_locs_oracle.c) is a UB-free C99 program that prints `26,268` lines: integer conversions to widths and bit-fields, wrapping binary and unary operations, IEEE-754 bit patterns and comparison facts, and `300` memory scenarios over four cells and two pointers. `run_diff.sh` builds it with `gcc` and `clang` at `-O2` and `-O0` under `-std=c99 -Wall -Wextra -Werror`, checks four-way byte-identical agreement, and runs `clang -fsanitize=address,undefined` cleanly. The oracle is hand-written and unverified.

### 3.2 Probe

[`./diff/diff_probe.ml`](./diff/diff_probe.ml) (unverified OCaml, loaded into Frama-C `34.0~beta` as a module) covers four further parts:

- **Part B.** The `5` reproducers, each run with `-eva -eva-domains symbolic-locations` and with the cvalue-only control (and with `-eva-no-memexec` for the two Mem_exec defects). A defect counts as reproduced on its own signature: a lost reachable point, exit code 125 with the `symbolic_locs.ml` assertion, an alarm of the control that is missing, or a true assertion with status invalid.
- **Part C.** `60` seeded snippets over imprecise array cells, pointers, calls, loops and local scopes; the concrete outputs (four compilers, ASan/UBSan) become ACSL assertions; `180` Frama-C runs, `0` unsound, `0` timeouts.
- **Part D.** `10` lattice laws on `Eva__Symbolic_locs.D.top` and `D.empty ()`.
- **Part E.** The extracted `Symbolic_locs_diff_rocq` (which holds every definition of `Symbolic_locs_core_rocq`, the module Frama-C links) against every oracle line: `4,800` width conversions, `14,348` binary and `1,500` unary operations, `214` float bit patterns; `300` scenarios replayed through `api_assign`, `api_update` and `api_extract` with an analyzer-like imprecise view of the pointers (`5,400` steps, `1,872` reads equal to C, `3,990` key checks, `0` failures). A mutant that skips the invalidation of direct writes is caught. The witness state of each of the `5` defects is replayed against the `_upstream` model and the verified function.

### 3.3 What the probe does not establish

- The differential campaign is finite and seeded.
- Part C checks whole-program results; it found nothing beyond the five catalogued defects, which came from a targeted hunt.
- Part D cannot build a non-trivial state of the installed domain.
- Per [`../AGENTS.md`](../AGENTS.md) Section 1, no upstream bug report is created in this repository; the defects are tracked as GitHub issues 57 to 61 of this repository.
