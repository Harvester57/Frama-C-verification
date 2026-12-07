# Trusted Computing Base Audit: `EvalTransfer_core`

This audit states what has to be trusted for the claims of [`./README.md`](./README.md) and what was checked mechanically. Figures come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

---

## 1. Rocq Proof and Axiom Boundary

### 1.1 Toolchain

Rocq `9.2`, `rocq-stdlib 9.2.0`, Flocq `4.2.2`, upstream `coq-compcert.3.18`, OCaml `5.5.2` and Zarith `1.14`, pinned in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq). Its layers before `LABEL` are byte-identical to those of [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq) (checked by the test suite).

### 1.2 Gates of `verify.sh`

[`./rocq/verify.sh`](./rocq/verify.sh) passes 6 of 6 gates, offline, in a scratch copy:

1. `source_hygiene`: no `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context` or `Abort` in the comment-stripped `.v` files; ASCII, LF, no tab; no solver cache; every `.v` file of the directory is audited.
2. `clean_build`: `dune build` of the six sibling theories (`IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`, `EngineVerified`) and of `EvalTransferVerified`.
3. `assumption_audit`: every `Theorem` has exactly one `Print Assumptions` directive in `Extract.v`; the five model files (`ValuationTypes.v`, `ForwardEval.v`, `BackwardEval.v`, `TransferStmt.v`, `EvalTransferApi.v`) must be closed under the global context, the bridge and `NegativeWitnesses.v` may use the 4 `Stdlib.Reals` axioms.
4. `extraction_hygiene`: no `Obj.magic`, `assert false`, physical equality or mutable reference in the fresh extraction, which is byte-identical to the committed [`./rocq/extracted/eval_transfer_core_rocq.ml`](./rocq/extracted/eval_transfer_core_rocq.ml) and `.mli`.
5. `ocaml_compile_and_smoke`: the extraction compiles with `zarith_shim.ml`, `float_shim.ml` and `float_shim_stubs.c`; the 29 values of `EVAL_TRANSFER_CORE` (28 operations and their count) are present; a smoke test exercises forward evaluation, the division reduction, the volatile guard, `assume`, bitfield truncation, struct copies and the overlap alarm, `switch`, calls with complete and incomplete written sets, and the statement interpreter.
6. `negative_witnesses_and_report`: the `WITNESS` lines of `NegativeWitnesses.v` match the `known_bugs` of [`./diff/diff_report.json`](./diff/diff_report.json), each reproduced live with `eval_transfer_core_sound`; every witness has a `refute_buggy_*` theorem; every `trap_*` theorem is documented.

### 1.3 Files

| File | Lines | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/ValuationTypes.v`](./rocq/ValuationTypes.v) | 650 | 1 | 26 | Syntax, concrete semantics, abstract memory, `Valuation`, invariant |
| [`./rocq/ForwardEval.v`](./rocq/ForwardEval.v) | 1319 | 1 | 66 | Forward evaluation and `fwd_sound` |
| [`./rocq/BackwardEval.v`](./rocq/BackwardEval.v) | 609 | 4 | 17 | Backward reduction, write-back, `reduce` |
| [`./rocq/TransferStmt.v`](./rocq/TransferStmt.v) | 859 | 6 | 22 | Assignments, struct copy, `switch`, calls |
| [`./rocq/EvalTransferApi.v`](./rocq/EvalTransferApi.v) | 393 | 3 | 6 | Interface, statement interpreter |
| [`./rocq/EvalTransferCompCertBridge.v`](./rocq/EvalTransferCompCertBridge.v) | 291 | 16 | 5 | CompCert `3.18` bridge |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 325 | 9 | 6 | Defect refutations, fixed specifications, traps |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 248 | 0 | 0 | Audit directives and extraction |

### 1.4 Axiom partition

30 of the 40 theorems are closed under the global context. The other 10 depend only on `ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic` and `FunctionalExtensionality.functional_extensionality_dep`, through CompCert's `Values`/`Memory`/`Clight` (8 bridge theorems) and Flocq's binary32 rounding (2 witnesses of `bug_f2u128_overflow`). No theorem uses `Events.external_functions_sem` or `Events.inline_assembly_sem`; no axiom is declared in this stage.

### 1.5 CompCert bridge

The bridge (soundness of the model is stated against its own concrete semantics; there is no `ClightBigstep.exec_stmt` theorem) reuses `IvalVerified.IvalCompCertBridge` (`compcert_int_signed_repr_eq_z_cast`, `compcert_int_unsigned_repr_eq_z_cast`, `compcert_int_zero_ext_eq_z_cast`) and proves, against upstream definitions only: `wrap` is `Int.signed (Int.repr _)` / `Int.unsigned (Int.repr _)`; a defined signed addition and division are `Int.add` / `Int.divs`; `Cop.sem_cmp` on `int` agrees with `eval_relb`; additions, comparisons and casts to `unsigned char` are the values of the corresponding `Clight.eval_expr` judgments; the case conversion agrees with `Cop.sem_switch_arg` for signed and unsigned controlling expressions and with `Clight.select_switch_case`; `bf_trunc` is `Cop.bitfield_normalize` and `Cop.store_bitfield` returns `1` for `s.u3 = 9`; `Clight.assign_loc` has no transition for a partially overlapping struct copy; `Clight.deref_loc` is deterministic.

### 1.6 Negative witnesses

`refute_buggy_eq_bitfield_trunc` / `fixed_eq_bitfield_trunc`, `refute_buggy_asm_written_formal` / `fixed_asm_written_formal` (the verified `TransferStmt.call` with an incomplete and a complete written set) and `refute_buggy_f2u128_overflow` / `fixed_f2u128_overflow` (Flocq binary32) refute the three live defects. The traps `trap_volatile_record_reduction`, `trap_narrow_cast_backward` and `trap_unconverted_case` show that dropping a volatile check, the injectivity check of backward casts, or the case conversion breaks soundness.

---

## 2. OCaml Extraction and Shim Audit

### 2.1 Extraction

[`./rocq/Extract.v`](./rocq/Extract.v) extracts the 29 values of `EvalTransferApi.v` and everything they reach (`fwd`, `bwd`, `update`, `reduce`, `assign`, `copy_struct`, `switch_cases`, `switch_default`, `call`, `exec`). Types are non-dependent; `expr_eq_dec` extracts to a boolean test through `ExtrOcamlBasic`.

### 2.2 Shims

`zarith_shim.ml`, `float_shim.ml` and `float_shim_stubs.c` are byte-identical copies of those of [`../fval-verified/README.md`](../fval-verified/README.md) (checked by the test suite). The extracted core uses only `zarith_shim.ml`; the float shim is compiled by gate 5 for parity with the sibling stages.

### 2.3 Extraction realizations

`positive`, `Z` and `N` are realized by Zarith integers and `nat` by OCaml `int` through the directive block of [`../logic-eval-verified/rocq/Extract.v`](../logic-eval-verified/rocq/Extract.v), reused verbatim. These realizations, the OCaml compiler and Zarith are trusted for the extracted code (not for the Rocq theorems).

### 2.4 Trusted

The Rocq kernel, the 4 `Stdlib.Reals` axioms (10 theorems), the extraction mechanism and its realizations, the OCaml toolchain and Zarith for the extracted code.

### 2.5 Not in the proof TCB

The differential suite (Python, OCaml probe, compilers, Frama-C) is evidence, not proof; the abstraction of the upstream code (the model's correspondence with `evaluation.ml` / `transfer_stmt.ml`) is checked by the direct checks of Part D and by the live comparison, not proved.

---

## 3. C99 Oracle and Differential Suite Audit

### 3.1 Oracle (Part A)

[`./diff/c99_eval_transfer_oracle.c`](./diff/c99_eval_transfer_oracle.c) prints 213 facts (conversions at 8, 16 and 32 bits, division and remainder, comparisons, logical negation, bitfield stores of 61 values in 3 fields, `switch` on `unsigned`, promoted `signed char` and `long long`, struct copies). `gcc -O2/-O0`, `clang -O2/-O0` and `clang` ASan/UBSan agree byte for byte.

### 3.2 Live reproducers (Part B)

[`./diff/repro/`](./diff/repro/bug_eq_bitfield_trunc.c) holds the three defect programs and a control (`control_asm_assign.c`). Each is run by `gcc -O0`, `clang -O2` and `clang` ASan/UBSan (identical output, no sanitizer report) and by Frama-C `34.0~beta`; a defect is reproduced when Eva drops a concrete value (or crashes) and the control keeps it.

### 3.3 Seeded snippets (Part C)

56 programs (seed `20261207`, 7 families: comparisons, guarded additions, narrowing casts, logical negation, division, bitfield guards, `switch` with converted labels) run on 747 concrete inputs with four compilers and ASan/UBSan (52 of the 56 snippets have at least one input reaching the probe; the other 4 check that Eva and the model keep an unreachable probe sound); Eva's value at the probe point contains every concrete value.

### 3.4 Direct checks (Part D)

14 checks read the installed upstream sources and require the transcribed fragments at the cited lines (`reductness`, `reduce_expr_recording`, `backward_reduction`, `backward_eval`, `truncate_float_bound`, `check_overlap`, `do_copy_at`, `filter_safe_arguments`, `reduce_arguments`, `written_formals`, `Cvalue_transfer.update`, `assign_eq`, `reduce_further`, `Cvalue_queries.extract_expr`).

### 3.5 Extracted core (Part E)

[`./diff/diff_probe.ml`](./diff/diff_probe.ml) replays the 213 oracle facts and the 56 snippets on the extracted core (every concrete value is in the model's result), and runs the model side of the defects: after `s.u3 = x` the guard `s.u3 == 1` keeps `x = 9`; a call keeps the caller's range with a complete written set and reproduces the upstream `{5}` with an incomplete one.

### 3.6 What the suite does not establish

It samples finitely many programs and inputs (4 snippets have no concrete input reaching the probe, so they only check that the result is well formed); it does not establish the correspondence between the model and the whole upstream evaluator, nor the absence of other defects.
