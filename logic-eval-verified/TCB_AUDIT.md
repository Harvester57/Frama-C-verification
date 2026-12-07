# Trusted Computing Base Audit: `LogicEval_core`

This audit states what has to be trusted for the claims of [`./README.md`](./README.md) and what was checked mechanically. Figures come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

---

## 1. Rocq Proof and Axiom Boundary

### 1.1 Toolchain

Rocq `9.2` (the report records "The Rocq Prover, version 9.2"), Flocq `4.2.2`, upstream `coq-compcert.3.18`, OCaml `5.5.2` and Zarith, all pinned in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq). The layers of that file before `LABEL` are byte-identical to those of [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq) (checked by the test suite), so the image shares its Docker layers with the sibling stages.

### 1.2 Gates of `verify.sh`

[`./rocq/verify.sh`](./rocq/verify.sh) passes 6 of 6 gates:

1. `source_hygiene`: no `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context` or `Abort` in the comment-stripped `.v` files; ASCII, LF, no tab; no solver cache and no build output; `zarith_shim.ml` identical to the one of `fval-verified`.
2. `clean_build`: `dune build` of the five sibling theories (`IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`) and of `LogicEvalVerified` in a scratch directory (about 35 seconds on the development machine).
3. `assumption_audit`: every theorem is under `Print Assumptions` in `Extract.v`. The seven files outside the bridge must be closed under the global context; the bridge may use the 4 `Stdlib.Reals` axioms and the two CompCert `Events` parameters.
4. `extraction_hygiene`: no `Obj.magic`, `assert false`, physical equality or mutable reference in the extracted code; the extraction is identical to the committed files.
5. `ocaml_compile_and_smoke`: the extraction compiles against the shim, its signature is checked against the 64 exported values of `LogicEvalApi.v`, and a smoke test runs the verified operations and the upstream model of each of the 13 defects.
6. `negative_witnesses_and_report`: the `WITNESS` catalogue of `NegativeWitnesses.v` is checked against the theorem names and against [`./diff/diff_report.json`](./diff/diff_report.json). The gate fails when an entry of class `bug` is not both reproduced on live Frama-C and replayed on the extracted code. Then [`./rocq/rocq_report.json`](./rocq/rocq_report.json) is written.

### 1.3 Files

| File | Lines | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/LogicTypes.v`](./rocq/LogicTypes.v) | 519 | 13 | 0 | Syntax, logic types, concrete memories and semantics |
| [`./rocq/MemPredicates.v`](./rocq/MemPredicates.v) | 706 | 13 | 17 | Statuses, abstract values and states, `\valid`, `\separated`, `\initialized` |
| [`./rocq/EvalTerms.v`](./rocq/EvalTerms.v) | 767 | 8 | 18 | Abstract evaluation of terms and predicates |
| [`./rocq/SpecTransfer.v`](./rocq/SpecTransfer.v) | 579 | 11 | 10 | Reduction, annotations, `assigns` zones, call transfer, behaviors |
| [`./rocq/UpstreamModels.v`](./rocq/UpstreamModels.v) | 501 | 13 | 2 | Local decisions: verified operations and `_upstream` transcriptions |
| [`./rocq/LogicEvalApi.v`](./rocq/LogicEvalApi.v) | 319 | 30 | 0 | Exported API (64 `api_*` values) and API-level theorems |
| [`./rocq/LogicCompCertBridge.v`](./rocq/LogicCompCertBridge.v) | 499 | 19 | 7 | Direct CompCert `3.18` bridge |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 515 | 44 | 15 | 13 catalogued negative witnesses |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 398 | 0 | 0 | Assumption audit and OCaml extraction directives |

Total: 4803 lines, 151 theorems, 69 lemmas, 220 proved statements, 0 `Admitted`.

### 1.4 Axiom partition

All 151 theorems are audited; `unexpected_axioms` is empty.

| Class | Count | Where |
| :--- | ---: | :--- |
| Closed under the global context | 143 | Every theorem of the seven files outside the bridge (132), and 11 bridge theorems |
| The 4 standard `Stdlib.Reals` axioms only | 4 | `bridge_view_load`, `bridge_valid_read_int_load`, `bridge_separated_store_load`, `bridge_initialized_load` |
| Those 4 axioms plus CompCert's two `Events` parameters | 4 | `bridge_annot_after_stmt`, `bridge_contract_transfer`, `bridge_example_store_satisfies`, `bridge_example_store_transfer` |

The 4 axioms are `ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic` and `FunctionalExtensionality.functional_extensionality_dep`. They enter through the CompCert memory model, whose values include floating-point numbers; the model itself has no floating-point term and its abstract values are integer intervals, which is why the files outside the bridge are closed. The two parameters `Events.external_functions_sem` and `Events.inline_assembly_sem` are parameters of CompCert's own development; they appear in every statement about `ClightBigstep.exec_stmt`.

### 1.5 CompCert bridge

19 theorems and 7 lemmas over `compcert.lib.Integers`, `compcert.common.{Values,Memory}` and `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`, imported directly (no manual mirror; checked by the test suite). Two modelling choices have to be trusted when reading these theorems:

- `mem_view nb M` reads a CompCert memory as the model's concrete memory: only cells at offsets that are multiples of 4, loaded with chunk `Mint32`, in blocks older than `nb`. Other chunks, pointers stored in memory and unaligned accesses are not visible through it.
- `match_validity env M` is a hypothesis, not a theorem: it says that a range the model's base validity declares valid has the corresponding CompCert permission. The bridge theorems about `\valid` hold under it. Nothing in this stage derives it from an allocation history.

`bridge_contract_transfer` is stated for a statement that satisfies its contract (`stmt_satisfies`), and `bridge_example_store_satisfies` proves that hypothesis for the Clight statement `*p = 7`. The bridge does not prove that an arbitrary function satisfies its contract. `bridge_annot_after_stmt` names `exec_stmt` in its statement but its proof does not use that premise: it restates the model-level soundness of annotations on the memory view of a final state. The results that depend on the execution are `bridge_contract_transfer` and the two theorems on `*p = 7`.

### 1.6 Negative witnesses

13 entries and 44 theorems, all closed under the global context. Every entry has class `bug`; the class is one field of a `WITNESS` line, read by `verify.sh`.

A refutation is a statement about a transcription of upstream code written in the model. Two kinds of transcription are used:

- `bnot_unsigned_etype` is refuted on the evaluator itself: `apred true` is the verified evaluator with the upstream treatment of `~`, and `refute_bnot_unsigned_etype` shows that it violates the specification `apred false` satisfies.
- The other 12 are refuted on a local decision of [`./rocq/UpstreamModels.v`](./rocq/UpstreamModels.v): a function of a few lines that isolates the upstream branch (for example `subset_upstream`, `cast_f2i_upstream`, `behavior_clause_status_upstream`), with a specification written for that decision alone. Two of them (`block_length_etype_crash`, `integer_var_real_narrow_crash`) model a crash as a partial function returning `None`.

That each transcription is faithful to the cited upstream lines is trusted. It is supported by a live reproducer per entry and by the replay of both operations on the extracted code, not by a proof about the OCaml source. A specification written for one decision is also trusted to say what that decision should guarantee; each is a few lines long and is stated next to the decision.

---

## 2. OCaml Extraction and Shim Audit

### 2.1 Extraction

[`./rocq/Extract.v`](./rocq/Extract.v) extracts exactly the 64 `LogicEvalApi.api_*` values to [`./rocq/extracted/logic_eval_core_rocq.ml`](./rocq/extracted/logic_eval_core_rocq.ml) (3,059 lines) and its `.mli` (778 lines). Gate 4 and the test suite check the hygiene properties and that a fresh extraction is byte-identical to the committed files.

### 2.2 Shim

[`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (121 lines) is byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) (checked by `verify.sh` and by the test suite). The model has no floating-point operation, so `float_shim.ml` and `float_shim_stubs.c` are not part of this stage and the extraction directives do not mention them.

### 2.3 Extraction realizations

- `Z`, `positive` and `N` are realized by Zarith integers through the shim; `nat` is realized by OCaml `int`; `comparison` is realized by OCaml `int`. The `nat`-to-`int` realization is exact only below `max_int`. The model uses `nat` for the de Bruijn index of a logic variable only.
- `Extract.v` carries the integer realizations of the sibling stages, including inexact pruning stubs for standard-library helpers the model never calls (such as `Pos.size`, `Pos.iter`, `Z.even`, `Z.sqrtrem`). The test suite checks that none of these stub bodies occurs in the extracted `.ml`.
- `IvalLattice.narrow` is defined by well-founded recursion; its accessibility argument is erased by the extraction and the extracted function is an ordinary recursive function.

### 2.4 Trusted

The Rocq kernel and extractor, the CompCert definitions, `ocamlopt`, Zarith and GMP, the shim file, and the five sibling theories as they are on `main`.

### 2.5 Not in the proof TCB

The Python test suite, `verify.sh` as a script, the differential probe and the C99 oracle are checking tools: an error in them can hide a problem but cannot make a Rocq theorem false.

---

## 3. C99 Oracle and Differential Probe Audit

### 3.1 Oracle

[`./diff/c99_logic_eval_oracle.c`](./diff/c99_logic_eval_oracle.c) is a C99 program with no undefined or implementation-defined behavior that prints 6728 lines: conversions to 8, 16 and 32-bit integer types, binary and unary operations computed without overflow, the 32-bit unsigned complement, relations, 400 validity facts and 400 separation facts. A range reported valid is written and read back byte by byte, and separation is decided by writing two patterns into one block, so both kinds of facts are observed and not only computed. `run_diff.sh` builds the oracle with `gcc` and `clang` at `-O2` and `-O0`, requires byte-identical outputs, and runs an ASan/UBSan build.

### 3.2 Probe

[`./diff/diff_probe.ml`](./diff/diff_probe.ml) (unverified OCaml, loaded into Frama-C `34.0~beta` as a module) covers four further parts:

- **Part B.** The 13 reproducers, each run with `frama-c -eva`. A defect counts as reproduced when the analyzer exits as expected (a non-zero code for the two crashes, zero otherwise) and every evidence string of the entry occurs in the log. Each reproducer is also compiled with `gcc -O0`, `clang -O2` and ASan/UBSan and must print the concrete facts its annotations talk about.
- **Part C.** 60 seeded snippets. Each computes an integer expression, a relation, a range validity and a range separation in C; the outputs (four compilers, ASan/UBSan) become ACSL checks over the same terms. 120 Frama-C runs, 0 unsound, 0 timeouts, 240 of 240 checks proved valid in each configuration.
- **Part D.** 10 direct checks on the installed `Ival` (lattice laws, the unsigned complement, and the two steps behind `integer_var_real_narrow_crash`: narrowing the top integer by a float gives a float, on which `add_int` fails its assertion), and 2400 comparisons of the extracted interval operations with the installed ones on plain ranges.
- **Part E.** The extracted `Logic_eval_core_rocq` against every oracle line: 7828 concrete checks, 4128 abstract term checks (4071 answers, each containing the C result), 5600 status checks (4228 decided), 1800 reduction checks; two mutants are caught (the upstream `~` on 300 of 300 lines, a reduction with the wrong polarity on 1506 of 1800); 13 transfer checks on annotations, `assigns` zones, calls and behaviors; and the 13 witness replays.

### 3.3 What the probe does not establish

- The differential campaign is finite and seeded.
- Part B shows that each defect exists on the installed build. The evidence strings are specific to the messages of `34.0~beta`; two entries (`float_to_int_cast_range`, `valid_label_ignored`) are recognized by the summary line of the analysis, which is sensitive to formatting.
- Part C found nothing beyond the 13 catalogued defects, which came from a targeted reading of the sources. Its snippets keep Eva precise, so it mainly guards against a regression of the harness.
- Part D calls the interval library, not the logic evaluator: `Eval_terms` cannot be called without a full analysis state.
