# Architecture & Verification Plan: Formally Verified `EvalTransfer_core` (`eval-transfer-verified/`)

> **Status: COMPLETED (Shipped in [`../eval-transfer-verified/`](../eval-transfer-verified/README.md), branch `claude/eval-transfer-verified`)**
>
> Every phase below has been implemented, proved, audited and validated offline against live Frama-C `34.0~beta` Eva and a four-way `gcc`/`clang` C99 oracle. See [`../eval-transfer-verified/README.md`](../eval-transfer-verified/README.md) and [`../eval-transfer-verified/TCB_AUDIT.md`](../eval-transfer-verified/TCB_AUDIT.md) for the shipped report, and Section 4 for the deviations from this plan.

---

## 0. Goal

Verify the core of Eva that evaluates expressions and transfers statements, as Frama-C `34.0~beta` implements it in `framac-analysis:latest` (`/home/opam/.opam/5.5/lib/frama-c-eva/core/`):

1. `engine/evaluation.ml`: the `Valuation` cache (records with `reductness` `Unreduced | Reduced | Created | Dull`, the volatile flag, the alarms and the reduction kind `Neither | Forward | Backward`), the forward evaluation with its alarms and forward reductions, and the backward evaluation (`backward_reduction`, `backward_eval`, `backward_loc`, `reduce`, `assume`).
2. `engine/transfer_stmt.ml` with `domains/cvalue/cvalue_transfer.ml`: `assign` (`Copy` against `Assign`, bitfields, overlap), `assume` and the write-back of reductions, `switch` guards, calls with the back-propagation of formals to actuals and the return value.
3. A live bug hunt on these mechanics, with a GitHub issue, a Rocq refutation and a live reproduction for each confirmed defect.

## 1. Architecture

### 1.1 Design decisions

1. **Stack.** Theory `EvalTransferVerified` composing read-only over `(Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified EngineVerified)`; image `eval-transfer-rocq:local` with the Track B layers of [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq); shims copied from [`../fval-verified/README.md`](../fval-verified/README.md).
2. **Reuse.** Abstract integers are `IvalVerified.IvalSpec.itv` with its verified operators; alarms are `EngineVerified.EngineTypes.alarm_kind`; the CompCert integer bridge reuses `IvalVerified.IvalCompCertBridge`.
3. **Concrete semantics** relational in volatile reads (any value at each occurrence), with undefined behavior for signed overflow, division by zero, invalid and indeterminate reads.
4. **Cache invariant** `vsound`: each record holds every defined run, carries an alarm for undefined runs, is deterministic when not volatile, and was evaluated on the path. It justifies forward reductions on non-volatile records and the write-back.
5. **Transfer soundness** against big-step concrete statements, with the callee abstracted by a summary and a written set.

### 1.2 Proof stack

1. [`../eval-transfer-verified/rocq/ValuationTypes.v`](../eval-transfer-verified/rocq/ValuationTypes.v)
2. [`../eval-transfer-verified/rocq/ForwardEval.v`](../eval-transfer-verified/rocq/ForwardEval.v)
3. [`../eval-transfer-verified/rocq/BackwardEval.v`](../eval-transfer-verified/rocq/BackwardEval.v)
4. [`../eval-transfer-verified/rocq/TransferStmt.v`](../eval-transfer-verified/rocq/TransferStmt.v)
5. [`../eval-transfer-verified/rocq/EvalTransferApi.v`](../eval-transfer-verified/rocq/EvalTransferApi.v)
6. [`../eval-transfer-verified/rocq/EvalTransferCompCertBridge.v`](../eval-transfer-verified/rocq/EvalTransferCompCertBridge.v)
7. [`../eval-transfer-verified/rocq/NegativeWitnesses.v`](../eval-transfer-verified/rocq/NegativeWitnesses.v), [`../eval-transfer-verified/rocq/Extract.v`](../eval-transfer-verified/rocq/Extract.v), [`../eval-transfer-verified/rocq/verify.sh`](../eval-transfer-verified/rocq/verify.sh)

## 2. Differential validation

[`../eval-transfer-verified/diff/run_diff.sh`](../eval-transfer-verified/diff/run_diff.sh), offline in `framac-analysis:latest`: Part A, a C99 oracle of 213 oracle lines across four compilers and ASan/UBSan; Part B, live reproducers with controls; Part C, 56 snippets on 747 concrete runs against live Eva; Part D, 14 direct checks of the cited upstream lines; Part E, the extracted core on the oracle, the snippets and the model side of the defects.

## 3. Shipped state

- 4694 lines of Rocq, **40 theorems** and **148 lemmas** (30 closed under the global context, 10 on the 4 `Stdlib.Reals` axioms), `0` `Admitted`, no custom axiom; **28 operations** extracted; `verify.sh` 6/6 gates; `run_diff.sh` passed.
- **3 live defects**, tracked on GitHub (label `upstream-pending`):
  - `bug_eq_bitfield_trunc` ([#111](https://github.com/Harvester57/Frama-C-verification/issues/111)): the equality domain records `s.f == rhs` for a truncating bitfield store and `backward_eval` applies it.
  - `bug_asm_written_formal` ([#112](https://github.com/Harvester57/Frama-C-verification/issues/112)): `written_formals` ignores `asm` outputs; `reduce_arguments` reduces the caller's actual by an overwritten formal.
  - `bug_f2u128_overflow` ([#113](https://github.com/Harvester57/Frama-C-verification/issues/113)): `truncate_float_bound` crashes with `Z.Overflow` on a float to `unsigned __int128` cast.
- Hypotheses found sound on live Eva. Part C (committed, checked against gcc/clang on every input): comparisons, guarded additions, narrowing casts, logical negation, division, bitfield guards, `switch` with converted labels. The exploratory hunt (not committed; Eva compared with concrete gcc runs): conditions through narrowing casts, unsigned wrap, signed division and remainder, float comparisons with signed zeros and NaN, float to integer bounds, struct self-copy, aliasing copies, union and bitfield punning, `switch` on every integer kind. Checked by reasoning only, without a concrete run: volatile reads in conditions (a C program cannot change a volatile concretely) and arguments reduced after callees that write the actual through a global.

## 4. Deviations from the plan

1. **CompCert bridge scope.** The forward, backward, `assume`, `assign`, `switch` and call soundness theorems are stated against the stage's own concrete semantics (`ceval`, `cassign`, `cexec`), not against `ClightBigstep.exec_stmt` (the report lists no `exec_stmt` theorem). The bridge to CompCert `3.18` is at the level of values, operators and single Clight steps: `Clight.eval_expr` for additions, comparisons and casts, `Cop.sem_cmp`, `Cop.sem_switch_arg`, `Clight.select_switch_case`, `Cop.store_bitfield`, `Clight.assign_loc` and `Clight.deref_loc`.
2. **Model scope.** The model covers integer values in a Cvalue-like abstraction. Floats, offsets inside a base, arrays, other abstract domains and the domain oracle are not modelled; the equality-domain defect is refuted on its transcribed rule.
3. **Precision devices omitted.** `second_forward_eval` and `reduce_by_enumeration` are not modelled (they only refine results).
4. **Calls** are modelled with a callee summary and a written set rather than interprocedural fixpoints; actual arguments are evaluated by `Assign`.
5. **Image.** On the development machine the network rebuild of `eval-transfer-rocq:local` could not reuse the layer cache on a nearly full disk; the tag was created from the identical-layer `rich-engine-rocq:local` image.
6. **Upstream filing.** The three defects are tracked on GitHub only; packaging under `frama-c/docs/upstream/frama-c/` waits for the owner's decision.
