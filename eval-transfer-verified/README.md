# `EvalTransfer_core`: Formally Verified Model of Eva's Valuation-Based Evaluator and Statement Transfer

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A forward and backward evaluator over an integer expression type (constants, reads of a variable or memory cell, unary and binary operators, casts) that fills a cache of records holding an interval, a reductness, a volatile flag, alarms and candidate bases. Statement transfer covers assignment, block copy, assumption, sequence and conditional over an abstract memory that maps a base and a cell offset to an abstract cell.
>
> **Central types:** `expr` (inductive type, `6` constructors, [`ValuationTypes.v`](./rocq/ValuationTypes.v)); `vrecord` (record, `6` fields, [`ValuationTypes.v`](./rocq/ValuationTypes.v)); `amem` (definition, [`ValuationTypes.v`](./rocq/ValuationTypes.v)); `stmt` (inductive type, `6` constructors, [`EvalTransferApi.v`](./rocq/EvalTransferApi.v)).
>
> **Limits of the model:**
>
> - Expressions are integer-valued: there is no constructor for floating-point constants or operators, and a pointer is the integer identifier of a base. (`expr` in [`ValuationTypes.v`](./rocq/ValuationTypes.v))
> - A concrete cell is uninitialized or a mathematical integer. (`cval` in [`ValuationTypes.v`](./rocq/ValuationTypes.v))
> - The statement type has no loop and no call constructor; a call is a separate transfer taking a callee record whose body is an abstract summary function. (`stmt` in [`EvalTransferApi.v`](./rocq/EvalTransferApi.v))
> - An abstract cell holds an optional interval and a may-be-uninitialized flag; memory is indexed by base and cell offset. (`acell` in [`ValuationTypes.v`](./rocq/ValuationTypes.v))
>
> **Operations:** `29` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `16` class A1, `1` class B, `10` class C; `2` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `1` of the operations that analyses call received the same arguments in every counted call. Analyses also call `3` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The differential script passed on `2026-12-17` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

`EvalTransfer_core` is a Rocq model of the core of Frama-C `34.0~beta` Eva that evaluates expressions and transfers statements: the `Valuation` cache of [`engine/evaluation.ml`](https://git.frama-c.com/pub/frama-c) (forward evaluation with alarms, backward reduction, the `reductness` and volatile bookkeeping) and the assignment, assumption, `switch` and call transfer of `engine/transfer_stmt.ml`, with the write-back of `domains/cvalue/cvalue_transfer.ml`. It is proved sound against an explicit concrete semantics, bridged to upstream CompCert `3.18` (`Integers`, `Values`, `Memory`, `Ctypes`, `Cop`, `Clight`), extracted to OCaml, and validated offline against live Frama-C `34.0~beta` and a four-way `gcc`/`clang` C99 oracle.

Where [`../engine-verified/README.md`](../engine-verified/README.md) and [`../rich-engine-verified/README.md`](../rich-engine-verified/README.md) verify standalone abstract interpreters of a mini AST, this stage verifies Eva's own evaluation mechanics: the cache records and their `reductness` (`Unreduced`, `Reduced`, `Created`, `Dull`, the four constructors of 34.0~beta; there is no `Dumped`), the volatile flag that blocks every reduction, the forward reductions triggered by alarms, the backward propagation through operators, casts and memory reads, the write-back of reduced lvalues, `Copy` against `Assign`, and the back-propagation of formals to actual arguments after a call.

The verification found **3 live defects** in Frama-C `34.0~beta`, each tracked on GitHub, reproduced live in [`./diff/diff_report.json`](./diff/diff_report.json) and refuted in Rocq; no upstream bug report is created in this repository.

## File Index

| Path | Content |
| :--- | :--- |
| [`./rocq/ValuationTypes.v`](./rocq/ValuationTypes.v) | Integer kinds, the `Eva_ast` fragment, concrete memories and the relational concrete semantics (volatile reads are nondeterministic), abstract cells and memories, the `Valuation` cache, `reductness`, and the cache invariant `vsound` |
| [`./rocq/ForwardEval.v`](./rocq/ForwardEval.v) | The cached forward evaluation `fwd` (overflow and division alarms, forward reductions, validity reduction of pointers, initialization alarms) and `fwd_sound` |
| [`./rocq/BackwardEval.v`](./rocq/BackwardEval.v) | `backward_reduction`, the backward evaluation `bwd` (comparisons, signed arithmetic, negations, casts, `backward_loc`), the write-back `update` and `reduce` (`assume`), with `bwd_sound`, `update_sound`, `reduce_sound` |
| [`./rocq/TransferStmt.v`](./rocq/TransferStmt.v) | `assign` (`Copy` and `Assign`, bitfield truncation, strong and weak updates), `copy_struct` with the overlap alarm, `switch`, `call` with the argument back-reduction, and their soundness theorems |
| [`./rocq/EvalTransferApi.v`](./rocq/EvalTransferApi.v) | The `EVAL_TRANSFER_CORE` interface (28 operations) and a statement interpreter with `exec_sound` |
| [`./rocq/EvalTransferCompCertBridge.v`](./rocq/EvalTransferCompCertBridge.v) | Theorems against upstream CompCert `3.18` |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | Refutations of the 3 live defects, their fixed specifications, and 3 design traps |
| [`./rocq/Extract.v`](./rocq/Extract.v), [`./rocq/extracted/`](./rocq/extracted/eval_transfer_core_rocq.mli) | `Print Assumptions` audit and OCaml extraction |
| [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json) | Six-gate offline verification and its report |
| [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_check.py`](./diff/diff_check.py), [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/c99_eval_transfer_oracle.c`](./diff/c99_eval_transfer_oracle.c), [`./diff/repro/`](./diff/repro/bug_eq_bitfield_trunc.c) | Five-part differential suite and its report [`./diff/diff_report.json`](./diff/diff_report.json) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base |
| [`./tests/test_eval_transfer_verified.py`](./tests/test_eval_transfer_verified.py) | Host unit tests and Docker integration tests |
| [`../docs/PLAN_EVAL_TRANSFER_VERIFIED.md`](../docs/PLAN_EVAL_TRANSFER_VERIFIED.md) | Plan, deviations and shipped state |

## Semantics and Design Decisions

1. **Concrete semantics.** Values are mathematical integers read at an integer kind (size in bits, signedness). Signed overflow, division by zero, reads of invalid cells and reads of indeterminate cells are undefined; unsigned arithmetic and conversions wrap (the modulo choice of gcc and clang for implementation-defined signed conversions). Every read of a volatile cell returns any value of its kind, independently at each occurrence, so one expression may have several defined runs.
2. **Reductness.** Constants are `Dull`; lvalue reads are `Reduced` exactly when they emit an initialization alarm; other nodes are `Created`, because the Cvalue domain answers `top` for non-lvalue expressions (`Cvalue_queries.extract_expr`, `domains/cvalue/cvalue_queries.ml` lines 26-27, checked by Part D).
3. **Cache invariant.** A record of the cache holds every defined run of its expression, carries an alarm when a run is undefined, is deterministic when it is not volatile, and was evaluated on the path of the concrete state. Reductions caused by alarms (a divisor reduced to its non-zero part, a pointer reduced to its valid bases) are sound because they only touch non-volatile, hence deterministic, records.
4. **Abstract values** are the verified intervals with congruence of [`../ival-verified/README.md`](../ival-verified/README.md) (`IvalSpec.itv`, with the forward and backward operators of `IvalArith`, `IvalLattice` and `IvalBackward`); alarms reuse `EngineTypes.alarm_kind` of [`../engine-verified/README.md`](../engine-verified/README.md). Memory is a map from (base, cell) to an abstract cell (value and may-be-indeterminate flag); a pointer is the identifier of a base.
5. **Backward reduction** propagates a reduced value to operands only where the operation is injective on the operand's value: signed (non-wrapping) additions and subtractions, signed negation, comparisons, logical negation, and casts whose source fits in the target kind. Volatile records are never updated, but the descent continues through them.
6. **Write-back** follows `Cvalue_transfer.update`: only `Reduced`, non-volatile lvalue records with a single non-volatile location are written, as initialized cells.
7. **Assignments** evaluate the left location first, then either copy the right cell with its indeterminate flag (`Copy`, under `-eva-warn-copy-indeterminate` disabled, for a same-kind, non-bitfield right lvalue) or evaluate the right expression, write back its reductions and store the value (`Assign`), truncated to the bitfield width. A struct copy reads the whole source before writing and emits the overlap alarm on a possible partial overlap.
8. **`switch`** converts every case label to the kind of the (promoted) controlling expression (C99 6.8.4.2p5); the default branch assumes every `e != c`.
9. **Calls** bind the formals, apply a callee summary, reduce every actual variable whose formal and itself are outside the callee's written set by the final value of the formal, and copy the return value. The soundness of the reduction requires the written set to be complete, which is exactly what issue #112 breaks upstream.

## What the Theorems Claim (and Do Not Claim)

- `ForwardEval.fwd_sound`: for every concrete memory of the abstract memory and every sound cache, an undefined run of the expression makes the evaluation emit an alarm, and a defined run is in the (non-bottom) result while the new cache stays sound.
- `BackwardEval.bwd_sound`, `update_sound`, `reduce_sound`: no concrete run whose value satisfies the guard is dropped by the backward reduction, the write-back, or `assume`; `reduce_alarms`: an undefined guard emits an alarm.
- `TransferStmt.assign_sound`, `assign_alarms`, `copy_struct_sound` (including the overlap alarm), `switch_case_sound`, `switch_default_sound`, `call_sound`: every concrete successor state is in the abstract result.
- `EvalTransferApi.exec_sound`, `et_eval_sound`, `et_eval_alarms`: the interface and the statement interpreter are sound.
- The soundness theorems are stated against the stage's own concrete semantics (`ceval`, `cassign`, `cexec`), not against `ClightBigstep.exec_stmt`; the CompCert bridge links that semantics to upstream CompCert at the level of values, operators and single Clight steps (`Clight.eval_expr` for additions, comparisons and casts, `Cop.sem_cmp`, `Cop.sem_switch_arg`, `Clight.select_switch_case`, `Cop.store_bitfield`, `Clight.assign_loc`, `Clight.deref_loc`).
- The theorems do not claim precision, termination of whole-program analyses (there are no loops), or the soundness of the parts of Eva the model does not cover (other domains, the oracle and `reduce_further` of non-Cvalue domains, subdivision, the second forward pass, floats).

## Summary of Verified Results

- **4680 lines** of Rocq in 8 files: **40 theorems** and **148 lemmas**; 30 theorems closed under the global context and 10 depending only on the 4 standard `Stdlib.Reals` axioms (CompCert values and Flocq binary32); no axiom of our own, `0` `Admitted`.
- **28 operations** in the extracted `EVAL_TRANSFER_CORE` interface; the extraction has no `Obj.magic`, `assert false`, physical equality or mutable reference.
- **Differential suite**: **213 oracle lines** agreeing byte for byte across `gcc -O2/-O0`, `clang -O2/-O0` and `clang` ASan/UBSan and all confirmed on the extracted core; **56 snippets** (747 concrete runs, 52 of them reaching the probe) on which both live Eva and the extracted core contain every concrete value; 14 direct checks of the cited upstream source lines; the 3 live defects reproduced.

## Frama-C `34.0~beta` Findings

| Defect | Class | Upstream code | Issue |
| :--- | :--- | :--- | :--- |
| `bug_eq_bitfield_trunc` | soundness | `domains/equality/equality_domain.ml` `assign_eq` (386-400) records `s.f == rhs` for a bitfield although the stored value is truncated; `reduce_further` (202-212) and `backward_eval` (`engine/evaluation.ml` 1320-1337) then reduce `rhs` wrongly (`x = 9` dropped after `s.u3 = x; if (s.u3 == 1)`) | [#111](https://github.com/Harvester57/Frama-C-verification/issues/111) |
| `bug_asm_written_formal` | soundness | `utils/backward_formals.ml` `written_formals` (27-48) ignores `asm` outputs, so `gather_reduced_arguments` / `reduce_arguments` (`engine/transfer_stmt.ml` 337-374) reduce the caller's actual by an overwritten formal (`y` in `[0..9]` becomes `{5}`, or the caller becomes dead) | [#112](https://github.com/Harvester57/Frama-C-verification/issues/112) |
| `bug_f2u128_overflow` | crash | `engine/evaluation.ml` `truncate_float_bound` (727-745): `2^128` rounded to binary32 is `+inf`, and `Z.of_float` raises `Z.Overflow` on `(unsigned __int128)f` | [#113](https://github.com/Harvester57/Frama-C-verification/issues/113) |

Each defect has a refutation (`refute_buggy_*`) and a fixed specification (`fixed_*`) in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v); `bug_asm_written_formal` runs the verified `TransferStmt.call` with the incomplete written set (refutation) and with the complete one (fixed, through `call_sound`).

## Reproducible Commands (Windows PowerShell)

```powershell
# 1. Proof image: the Rocq layers are those of every Track B stage (tag an existing image when offline)
docker build -t eval-transfer-rocq:local -f eval-transfer-verified/docker/Dockerfile.rocq eval-transfer-verified/docker

# 2. Interactive proof iteration
.\tools\rocq_dev.ps1 init eval-transfer -Image eval-transfer-rocq:local
.\tools\rocq_dev.ps1 check eval-transfer ForwardEval.v -TimeoutSeconds 300
.\tools\rocq_dev.ps1 stop eval-transfer

# 3. Host tests and linters (the root pyproject.toml does not list this stage: name the path)
python -m pytest eval-transfer-verified/tests -q
python -m ruff check eval-transfer-verified
python -m ruff format --check eval-transfer-verified
python -m mypy eval-transfer-verified/tests eval-transfer-verified/diff/diff_check.py

# 4. Offline proof replay (verify.sh) and live differential suite (run_diff.sh) through the test suite
$env:FRAMAC_DOCKER_TESTS = "1"; python -m pytest eval-transfer-verified/tests -q -m integration
```

On the development machine `eval-transfer-rocq:local` was tagged from the identical-layer image `rich-engine-rocq:local` (the network build could not reuse the layer cache on a nearly full disk); its `RUN` layers are those of [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq), byte-identical to [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq) before `LABEL`.

## Limitations

- The model covers the Cvalue-like value abstraction of integers; floats, pointers with offsets inside a base, arrays, other abstract domains and the domain oracle (`reduce_further`) are not modelled. The equality-domain defect is therefore refuted on its transcribed rule, not on a verified equality domain.
- The second forward pass after a backward reduction (`second_forward_eval`) and `reduce_by_enumeration` are precision devices and are not modelled.
- Function calls are modelled with a callee summary and a written set, not by interprocedural analysis; arguments are evaluated by `Assign` (the default `-eva-warn-copy-indeterminate=@all`).
- The concrete semantics fixes the gcc/clang choice for implementation-defined conversions.
