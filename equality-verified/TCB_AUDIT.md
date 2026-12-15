# Trusted Computing Base Audit: `Equality_core`

This audit states what has to be trusted for the claims of [`./README.md`](./README.md) and what was checked mechanically. Figures come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

---

## 1. Rocq Proof and Axiom Boundary

### 1.1 Toolchain

Rocq `9.2.0` (the report records "The Rocq Prover, version 9.2"), Flocq `4.2.2`, upstream `coq-compcert.3.18`, OCaml `5.5.2`, Zarith `1.14`, all pinned in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq). The layers of that file before `LABEL` are byte-identical to those of the `Engine_core` image (checked by the test suite). The build runs offline (`docker create --network=none`).

### 1.2 Gates of `verify.sh`

[`./rocq/verify.sh`](./rocq/verify.sh) passes 6/6 gates:

1. `source_hygiene`: no `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context` or `Abort` in the comment-stripped `.v` files; ASCII, LF, no tab; no solver cache; shim parity.
2. `clean_build`: `dune build` of the six sibling theories (`HptmapVerified`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`) and of `EqualityVerified` from scratch (about `110` seconds on the development machine; the equality theory emits two warnings, `extraction-default-directory`, one for `Extract.v` and one for `ExtractDiff.v`).
3. `assumption_audit`: every theorem is under `Print Assumptions` in `Extract.v` and falls in one of the three allowed classes.
4. `extraction_hygiene`: no `Obj.magic`, `assert false`, physical equality, mutable reference or float primitive in the two extracted modules; both are identical to the committed files; `Extract.v` and `ExtractDiff.v` state the same directives, every root of `Extract.v` is a root of `ExtractDiff.v`, and every block of `equality_core_rocq` appears verbatim in `equality_diff_rocq`.
5. `ocaml_compile_and_smoke`: both modules compile against the shim, the 36 values of `equality_core_rocq` are checked against a typed signature, the 138 `api_*` values of `equality_diff_rocq` against `EqApi.v`, and a smoke test runs on `equality_diff_rocq` across verified operations and all four upstream bug models.
6. `negative_witnesses_and_report`: the `WITNESS` catalogue of `NegativeWitnesses.v` is checked against the theorem names and against [`./diff/diff_report.json`](./diff/diff_report.json) (every entry of class `bug` must be confirmed live in the diff report), and [`./rocq/rocq_report.json`](./rocq/rocq_report.json) is written.

### 1.3 Files

| File | Lines | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/EqTypes.v`](./rocq/EqTypes.v) | 1,778 | 9 | 59 | Symbolic expressions, 30-bit hash, total order, bit-level `cval`, `HptmapVerified` `dep_map`/`eq_set`/`eq_rev_index`, `eq_hc_hooks`, frame theorem |
| [`./rocq/EqPartition.v`](./rocq/EqPartition.v) | 3,958 | 91 | 77 | Equivalence classes (`eq_class`), Patricia partitions (`eq_set`), reverse base-to-expression index (`eq_rev_index`), `O(|affected| log N)` indexed partition kill (`eqs_kill_zone_indexed_hc` proved equal to `eqs_kill_zone_hc`), parametric `*_hc`/`*_fast` lattice laws |
| [`./rocq/EqDomain.v`](./rocq/EqDomain.v) | 3,265 | 78 | 48 | Equality domain operations, single-pass `pt_generic_merge_hc` `rev_join_hc`, indexed `eqd_kill_zone_hc`, incremental `eqd_add_dep_hc` (re-indexing only affected base candidates on zone growth), `O(1)`/`post`-dep-preserving `eqd_concat_hc`, `eqd_prune_empty_deps`, call/scope/recursion lifecycle, `relate`, and 6 `_upstream` bug models |
| [`./rocq/EqCexp.v`](./rocq/EqCexp.v) | 955 | 11 | 13 | Typed `eq_cexp`/`eq_clval` AST, bit-exact float keying (#117), `AddrOf`/`StartOf` deps (#21), incremental `eq_register_deps_hc`, and scope sentinels |
| [`./rocq/EqApi.v`](./rocq/EqApi.v) | 1,075 | 75 | 0 | Exported non-dependent API (138 `api_*` values) and soundness/equivalence theorems |
| [`./rocq/EqCompCertBridge.v`](./rocq/EqCompCertBridge.v) | 1,755 | 42 | 38 | Direct CompCert `3.18` `Clight` / `ClightBigstep` bridge |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 668 | 17 | 1 | 7 catalogued negative witnesses (5 live bugs, 2 preconditions) |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 548 | 0 | 0 | Assumption audit, OCaml extraction directives, extraction of `equality_core_rocq` (the 36 values Frama-C names) |
| [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) | 313 | 0 | 0 | Extraction of `equality_diff_rocq` (145 roots: the 138 operations of the differential harness and the 7 other roots of `Extract.v`), same directives |

Total: `14,315` lines, `323` Theorems, `236` Lemmas, `559` proved statements, `0` `Admitted`.

### 1.4 Axiom partition

All `323` theorems are audited; `unexpected_axioms` is empty.

| Class | Count | Where |
| :--- | ---: | :--- |
| Closed under the global context | `291` | Every theorem of `EqTypes.v` (`9`), `EqPartition.v` (`91`), `EqDomain.v` (`78`), `EqCexp.v` (`11`), `EqApi.v` (`75`), `NegativeWitnesses.v` (`17`), and `10` bridge theorems |
| The 4 standard `Stdlib.Reals` axioms only | `20` | Bridge theorems over `Floats`, `Cop.sem_cmp`, `Mem.store` / `Mem.load`, and `Clight.eval_expr` |
| Those 4 axioms plus CompCert's two `Events` parameters | `12` | Bridge theorems over `ClightBigstep.exec_stmt` (`bridge_sassign_sound`, `bridge_stmt_*`, `bridge_example1_transitive_eq`, `bridge_example2_memory_sassign`) |

The 4 axioms are `ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic` and `FunctionalExtensionality.functional_extensionality_dep`. Upstream CompCert's `Floats`, `Cop` and `Clight.eval_expr` depend on them; the core domain itself (`EqTypes`, `EqPartition`, `EqDomain`, `EqApi`, `NegativeWitnesses`) declares no real-valued definition and is 100% closed under the global context. The two parameters are `Events.external_functions_sem` and `Events.inline_assembly_sem`, declared by CompCert itself; the bridge uses no property of them. No axiom is declared in this directory.

### 1.5 CompCert bridge

`42` theorems and `38` lemmas over `compcert.lib.{Coqlib,Maps,Integers,Floats}`, `compcert.common.{AST,Values,Memory,Events,Globalenvs}` and `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`, imported directly (no manual mirror; checked by the test suite). What has to be trusted here is the modelling choice stated in [`./rocq/EqCompCertBridge.v`](./rocq/EqCompCertBridge.v): big-step terminating executions (`ClightBigstep.exec_stmt`), scalar values (`Vint`, `Vlong`, `Vfloat`, `Vsingle`, `Vptr`), explicit IEEE-754 `-0.0` / integer-width / pointer-base preconditions on `Oeq` guards, and non-aliasing / chunk-compatibility preconditions on `Sassign`.

### 1.6 Negative witnesses

7 entries and `17` closed theorems. The class of an entry is one field of a `WITNESS` line, read by `verify.sh`:

| Class | Entries |
| :--- | :--- |
| `bug` (confirmed live) | `bug_stale_addrof_kill` (`live_addr_index_stale`), `bug_recursive_unscope_diff` (`live_rec_unscope_modified_zone`), `bug_union_partition_corrupt` (`union_breaks_partition_invariant`), `bug_choose_empty_dep_only` (`choose_returns_empty_and_crashes_mem`), `bug_recursive_subst_finalize` (`dropin_181_rec_substitution`, GH #181) |
| `precond` (model-level soundness preconditions) | `precond_float_signed_zero_eq` (IEEE-754 `+0.0 == -0.0` bit-level separation), `precond_volatile_non_equality` (volatile lvalue/expression guard) |

A refutation is a statement about the transcription of the upstream code in the model (`eqd_kill_zone_upstream`, `eqd_leave_scope_upstream`, `eqd_finalize_call_upstream`, `eqd_finalize_recursive_call_upstream`, `eqs_union_upstream`, `eqs_choose_upstream`). That the transcription is faithful is trusted, supported for all five `bug` entries by live reproduction on Frama-C `34.0~beta`.

---

## 2. OCaml Extraction and Shim Audit

### 2.1 Extraction

[`./rocq/Extract.v`](./rocq/Extract.v) extracts the 36 values that a Frama-C file names (29 `EqApi.api_*` operations, `EqTypes.unop_tag`, `EqTypes.binop_tag`, `IntIntervals.insert_itv`, `IntIntervals.itv_of_list`, `MemoryZone.z_bottom`, `MemoryZone.z_top` and `MemoryZone.z_join`) to [`./rocq/extracted/equality_core_rocq.ml`](./rocq/extracted/equality_core_rocq.ml) (`2,909` lines) and its `.mli` (`761` lines): this is the module Frama-C links. [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) states the same directives and extracts 145 roots, the 138 `EqApi.api_*` values and the 7 other roots of `Extract.v` (so every root of `Extract.v`), to [`./rocq/extracted/equality_diff_rocq.ml`](./rocq/extracted/equality_diff_rocq.ml) (`4,127` lines) and its `.mli` (`1,191` lines), which the differential harness links. Gate 4 and the test suite check the hygiene properties of both modules and that a fresh extraction is byte-identical to the committed one; gate 4 also checks that both files state the same directives, that every root of `Extract.v` is a root of `ExtractDiff.v`, and that every block of `equality_core_rocq.{ml,mli}` appears verbatim in `equality_diff_rocq.{ml,mli}`, so the code Frama-C links is code the harness runs.

### 2.2 Shim

[`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` lines) is byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) (checked by `verify.sh` and by the test suite). The extracted code (`equality_diff_rocq`; `equality_core_rocq` references a subset) references 24 names of it: `z`, `z_2p`, `z_2p1`, `z_add`, `z_compare`, `z_double`, `z_eqb`, `z_land`, `z_leb`, `z_log2`, `z_ltb`, `z_lxor`, `z_max`, `z_min`, `z_mul`, `z_n_case`, `z_one`, `z_opp`, `z_pos_case`, `z_pred_double`, `z_shiftl`, `z_shiftr`, `z_sub`, `z_zero`. The dependency maps, partitions, and reverse base index are backed by `HptmapVerified` canonical Patricia trees (`ptree`). There is no float shim and no C stub; floats are represented as exact IEEE-754 bit patterns (`Z`). The only direct standard-library reference of the extracted code is `Stdlib.succ`.

### 2.3 Extraction realizations

- `Z`, `positive`, and `N` are realized by Zarith integers through the shim; `nat` is realized by OCaml `int` (`0`, `Stdlib.succ`); `comparison` is realized by OCaml `int` (`0`, `-1`, `1`). The `nat`-to-`int` realization is exact only below `max_int`; no proof bounds the `nat` values of the model, which is a trusted point of the extraction.
- `Extract.v` also carries inexact pruning stubs for unreachable standard-library helpers (such as `Pos.sub_mask`, `Pos.size`, `Pos.iter`, `Z.sqrtrem`). The test suite checks that none of the stub bodies occurs in the extracted `.ml`.

### 2.4 Trusted

The Rocq kernel and extractor, Flocq and CompCert definitions, `ocamlopt`, Zarith and GMP, and [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml).

The concretization (`dep_map_sound`, and so `gamma_eq_domain`) describes the cells of non-negative bases only. That it describes every cell of the states the adapter builds rests on the base identifiers the adapter passes (Frama-C's `Base.id`) being non-negative, which is read from the Frama-C sources and not proved (see [`./README.md`](./README.md), *What the Theorems Claim (and Do Not Claim)*).

### 2.5 Not in the proof TCB

The Python test suite, `verify.sh` as a script, the differential probe and the C99 oracle are checking tools: an error in them can hide a problem but cannot make a Rocq theorem false.

---

## 3. C99 Oracle and Differential Probe Audit

### 3.1 Oracle

[`./diff/c99_equality_oracle.c`](./diff/c99_equality_oracle.c) holds `84` strictly UB-free C99 programs (Groups A to J) producing `5,355` output lines (`8,009` value checks). `run_diff.sh` builds it with `gcc` and `clang` at `-O2` and `-O0` under `-std=c99 -Wall -Wextra -Werror`, checks four-way byte-identical agreement, and runs `clang -fsanitize=address,undefined` cleanly. The oracle is hand-written and unverified.

### 3.2 Probe

[`./diff/diff_probe.ml`](./diff/diff_probe.ml) (unverified OCaml) drives Frama-C `34.0~beta` (`-eva -eva-domains equality` across `formals`, `all`, and `none` call modes plus a cvalue-only control run), runs `100` seeded C99 snippets (`10,000` concrete records, `0` dropped by ASan/UBSan), directly tests `Eva__Equality.Set` (`2,200` algebraic law checks plus deterministic reproducers of Bugs 3 and 4), and runs Part E compiling `zarith_shim.ml` + `equality_diff_rocq.{mli,ml}` with OCaml `5.5.2`:

- All four confirmed live bugs are fixed by the verified operations and reproduced by the `_upstream` variants, and both precondition guards pass (`precondition_guards_ok: true`).
- `4,200` randomized partition law checks on `api_eqs_*` (`0` failures) and `6,000` concrete C99 soundness checks across transfer/lattice/call sequences (`0` failures).

### 3.3 What the probe does not establish

- The differential campaign is finite and seeded.
- Per [`../AGENTS.md`](../AGENTS.md) Section 1, no upstream bug report is created in this repository.
