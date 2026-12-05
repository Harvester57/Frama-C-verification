# Architecture & Verification Plan: Formally Verified `Engine_core` (`engine-verified/`)

> **Status: COMPLETED (Shipped in [`../engine-verified/`](../engine-verified/README.md))**
>
> Every phase below has been implemented, formally proved, audited, and validated offline against live Frama-C `34.0~beta` Eva and a four-way `gcc`/`clang` C99 oracle. See [`../engine-verified/README.md`](../engine-verified/README.md) and [`../engine-verified/TCB_AUDIT.md`](../engine-verified/TCB_AUDIT.md) for the authoritative shipped report, and Section 3 below for the deviations from this plan and the final figures.

---

## 0. Goal

`Engine_core` is the capstone stage of the initiative: Frama-C `34.0~beta`'s Eva abstract interpreter core (`Alarmset`, expression and lvalue evaluation with backward reduction, `Cvalue_transfer` statement semantics, and the widening/narrowing fixpoint iteration for loops), composed on the verified sibling theories `IvalVerified` ([`../ival-verified/README.md`](../ival-verified/README.md)), `FvalVerified` ([`../fval-verified/README.md`](../fval-verified/README.md)), `OffsetmapVerified` ([`../offsetmap-verified/README.md`](../offsetmap-verified/README.md)), `CvalueVerified` ([`../cvalue-verified/README.md`](../cvalue-verified/README.md)) and `ModelVerified` ([`../model-verified/README.md`](../model-verified/README.md)) on the unified Track B stack of [`../AGENTS.md`](../AGENTS.md), and proved sound against upstream CompCert `3.18` `compcert.cfrontend.Clight` and `compcert.cfrontend.ClightBigstep` with zero manual Clight mirrors.

---

## 1. Architecture (`engine-verified/`)

### 1.1 Frozen design decisions (Phase 0, [`../engine-verified/rocq/EngineTypes.v`](../engine-verified/rocq/EngineTypes.v))

1. **Stack and staging.** [`../engine-verified/docker/Dockerfile.rocq`](../engine-verified/docker/Dockerfile.rocq) differs from the `Model_core` image only in its `LABEL`. The theory `EngineVerified` declares `(theories Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified)` and is built in an isolated staging workspace with unmodified copies of the five sibling theories. The shims `zarith_shim.ml`, `float_shim.ml` and `float_shim_stubs.c` are byte-identical copies of [`../fval-verified/rocq/`](../fval-verified/rocq/).
2. **Block and base convention.** A CompCert block `blk` is the base `Z.pos blk` (the convention of `ModelCompCertBridge`); `engine_bm` is the matching `CvalCompCertBridge.block_map`.
3. **Values.** Expression results and temporaries are `CvalTypes.cval`. `Vint`/`Vlong` are read signed exactly when the C type is signed (`sg_of_type`); each temporary records its signedness (`tval`), because Clight temporaries are untyped. `Vundef` belongs to the concretization of every expression result (`gamma_val`): Clight reads and copies uninitialized contents without getting stuck, and every defined value is constrained by `CvalCompCertBridge.gamma_cc_val`. A bound temporary always holds a defined value (`gamma_tval`): `Sset` binds a temporary only when the `AKInitialization` status of the assigned expression is `STTrue` (contract `ev_expr_defined`) and unbinds it otherwise.
4. **States.** `abs_state := ASBottom | ASState temps model alarms`. `abs_top` (no temporaries, `MTop`, `ASAllBut []`) concretizes to every Clight state; it is the sound fallback for calls, builtins, `switch`, `goto`, and exhausted fixpoint fuel. `gamma_mem` links `ModelTypes.model` to `Mem.mem` through `ModelCompCertBridge.match_cstate` / `match_env`; `MTop` describes every memory.
5. **Outcomes.** A statement returns an `abs_out`: one abstract state per `ClightBigstep.outcome` (`Out_normal`, `Out_break`, `Out_continue`, `Out_return`) plus the alarms accumulated by the whole statement.
6. **Static context.** `actx` carries the memory base environment, a static map from variable identifiers to bases (`ctx_ok` ties it to `Clight.env` and `Genv.find_symbol`), and the composite environment.
7. **Alarms.** An alarm is a kind at a site, encoded as one integer key (`alarm_key`); alarm sets are `ASJust m` (default `STTrue`) or `ASAllBut m` (default `STUnknown`) over the sorted association maps of `ModelTypes`. `as_holds` gives their concrete meaning against an interpretation of alarm keys.
8. **Parallel-phase seam.** The statement engine is generic over the evaluator record `eval_ops`; its soundness contract `eval_ops_sound` is stated in `EngineTypes.v` directly against `Clight.eval_expr`, `Clight.eval_lvalue`, `Cop.sem_cast` and `Cop.bool_val`.

### 1.2 Axiom footprint (measured in Phase 0)

Any statement that mentions `ClightBigstep.exec_stmt` depends on the two parameters declared by CompCert `3.18` itself (`Events.external_functions_sem`, `Events.inline_assembly_sem`, reached through `exec_Sbuiltin` / `exec_Scall`) in addition to the 4 standard `Stdlib.Reals` axioms; `Clight.eval_expr` alone needs the 4 `Stdlib.Reals` axioms. The audit therefore has three classes: `Closed under the global context` (every discrete theorem), `Stdlib.Reals`-only, and upstream-CompCert-parameters (only theorems stated over `Clight` / `ClightBigstep`). No axiom of our own is allowed.

### 1.3 What the alarm theorems claim

`ClightBigstep` derivations exist only for executions without undefined behaviour that terminate. Statement-level theorems therefore claim containment (every such execution ends in the abstract post-state). "No alarm implies no undefined behaviour" is stated at the expression level, as progress: when the alarm status is `STTrue`, the guarded operation is defined on every pair of operand values described by the abstract operands.

### 1.4 Modular proof stack

1. `AlarmsetSpec.v`: `Alarmset` operations, lattice laws, `wf` preservation, soundness against `as_holds`.
2. `EvalExprs.v`: abstract evaluation of `Clight.expr`, lvalues, casts, backward reduction; instance of `eval_ops`.
3. `TransferStmt.v`: statement transfer over `Clight.statement`, generic over `eval_ops`; `fixpoint_loop` with widening, fuel and narrowing; inductive prefixpoint soundness.
4. `EngineApi.v`: non-dependent `ENGINE_CORE` extraction API with a self-contained mini-AST translated to Clight.
5. `ClightBridge.v`: end-to-end theorems against `Clight.eval_expr`, `Clight.eval_lvalue` and `ClightBigstep.exec_stmt`.
6. `NegativeWitnesses.v`, `Extract.v`, `verify.sh`.

### 1.5 C99 oracle contract (shared by `oracle-builder` and `diff-hunter`)

[`../engine-verified/diff/c99_engine_oracle.c`](../engine-verified/diff/c99_engine_oracle.c) is one self-contained C99 file; its header comment is the authoritative contract, summarized here as shipped.

- **Program markers.** Each test program is a function `static void prog_<n>(...)` between the marker comments `/* PROG-BEGIN id=<n> name=<ident> */` and `/* PROG-END id=<n> */` (ids consecutive from 1, every program has at least one parameter). Inside the markers, each alone on its line: one `/* IN <param> <lo> <hi> */` per parameter (inclusive decimal range; for a `float` or `double` parameter, every integer-valued input of the range), zero or more `/* SPECIALS <param> */` (floating parameters only: the driver also passes `+0.0`, `-0.0`, `+infinity`, `-infinity` and a quiet NaN), an optional `/* ENDIAN little */` (the program accesses the bytes of an integer object through an `unsigned char` pointer), and one `/* OBS <name> <kind> */` per observed local variable with kind `int`, `uint`, `long`, `ulong`, `float` or `double`.
- **Body and epilogue.** Everything between the opening brace and the comment `/* EPILOGUE */` is the analyzable body; the function has a single exit at its end. The lines `OBSERVE(k, <name>);` after the epilogue belong to the driver and copy the k-th observed variable into file-scope arrays with plain assignments. Struct types used by bodies are declared once between the comments `TYPES-BEGIN` and `TYPES-END`.
- **Analyzable subset.** Integer types of 8 to 64 bits (never plain `char` or `long`), `float`, `double`, one-dimensional constant-size arrays, structs with integer fields, pointers to these; assignments, compound assignments, `++` / `--` as statements, `if` / `else`, `while`, `do`-`while`, `for`, `break`, `continue`, braced blocks. No function calls, no `switch`, no `goto`, no `return`, no comma or conditional operator, no `sizeof`, and no undefined or unspecified behaviour on any input of the declared ranges (special values included).
- **Output.** One line per concrete run: `R <id> <in0> ... <ink> | <name0>=<hex0> ... <namem>=<hexm>`. Inputs are printed in decimal, except the five special inputs of a `SPECIALS` parameter, printed as `0x` followed by the 16 lowercase hexadecimal digits of the bit pattern of the `double` value (`0x0000000000000000`, `0x8000000000000000`, `0x7ff0000000000000`, `0xfff0000000000000`, `0x7ff8000000000000`). Observed final values are exactly 16 lowercase hexadecimal digits: the value sign-extended (`int`, `long`) or zero-extended (`uint`, `ulong`) to 64 bits, the IEEE-754 bit pattern (`double`), or the bit pattern of the conversion to `double` (`float`); every NaN is printed as `7ff8000000000000`. A final line `TOTAL <runs>` closes the output.
- **Build contract.** The output must be byte-identical across `gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0` with `-std=c99 -Wall -Wextra -Werror`. The input enumeration is deterministic (full ranges when small, otherwise corners and samples from a fixed-seed generator).

---

## 2. Phased Execution (Swarm Topology)

| Phase | Worker | Files |
| :--- | :--- | :--- |
| 0 | coordinator | `docker/Dockerfile.rocq`, `rocq/dune`, `rocq/dune-project`, `rocq/EngineTypes.v`, shims, this plan |
| 1 | `alarm-eval-prover` | `rocq/AlarmsetSpec.v`, `rocq/EvalExprs.v` |
| 1 | `transfer-fixpoint-prover` | `rocq/TransferStmt.v`, `rocq/EngineApi.v` |
| 1 | `oracle-builder` | `diff/c99_engine_oracle.c` |
| 2 | `clight-bridge-prover` | `rocq/ClightBridge.v`, `rocq/Extract.v` |
| 2 | `diff-hunter` | `diff/diff_probe.ml`, `diff/run_diff.sh` |
| 3 | `witness-prover` | `rocq/NegativeWitnesses.v`, `rocq/verify.sh`, `rocq/rocq_report.json` |
| 3 | `qa-auditor` | `tests/test_engine_verified.py`, `README.md`, `TCB_AUDIT.md`, this plan, root `README.md`, `pyproject.toml` |

- **Gate 1:** offline Rocq build of Phase 1 and four-way C99 oracle agreement.
- **Gate 2:** offline build and extraction, live differential probe, defect catalog.
- **Final gate:** `verify.sh`, all host gates across the seven domains, and the offline Docker integration suite.

---

## 3. Deviations and Results

### 3.1 Deviations from the plan

1. **Two extra workers.** `eval-precision-prover` was added in Phase 1 for the precision of the evaluator in [`../engine-verified/rocq/EvalExprs.v`](../engine-verified/rocq/EvalExprs.v), and `write-alarm-prover` in Phase 2 for the write-validity alarm on assignments (`ts_write_status` in [`../engine-verified/rocq/TransferStmt.v`](../engine-verified/rocq/TransferStmt.v), `exec_assign_clight_no_alarm_progress` in [`../engine-verified/rocq/ClightBridge.v`](../engine-verified/rocq/ClightBridge.v)).
2. **Axiom-class decision.** The Phase 0 measurement of Section 1.2 was kept as the shipped rule: three audit classes (closed; the 4 `Stdlib.Reals` axioms; those plus CompCert's own `Events.external_functions_sem` and `Events.inline_assembly_sem`, only for theorems over `ClightBigstep.exec_stmt`). The third class comes with the upstream definition of `ClightBigstep.exec_stmt` (rules `exec_Scall` / `exec_Sbuiltin`), which is used unmodified under the zero-mirror rule of [`../AGENTS.md`](../AGENTS.md). `EngineVerified` declares no axiom and no parameter of its own.
3. **Oracle contract.** Section 1.5 was rewritten to the contract the oracle actually ships (`SPECIALS`, `ENDIAN`, `EPILOGUE` / `OBSERVE`, `TYPES-BEGIN` / `TYPES-END`, hexadecimal special inputs, no `return` in bodies).
4. **Differential probe in three parts.** The probe of [`../engine-verified/diff/run_diff.sh`](../engine-verified/diff/run_diff.sh) checks the `Alarmset` API (Part A), the oracle programs (Part B) and seeded generated snippets with sanitizer cross-checks (Part C), instead of a per-operation sweep; its report schema differs accordingly from the sibling domains.
5. **Extraction closure.** The extracted interface also declares two `CvalueVerified.CvalApi` values (`api_iv_inject_range`, `api_cv_inject_ival`) pulled in by `api_cv_range`; they are not counted among the 64 operations. `Extract.v` gives `B754_finite` a real meaning (see [`../engine-verified/TCB_AUDIT.md`](../engine-verified/TCB_AUDIT.md)), because CompCert floating-point constants are now reachable.

### 3.2 Final theorem counts

Counts of the seven proof files written in Phases 0 to 2 (`NegativeWitnesses.v` adds `588` LoC, `12` Theorems, all closed, and `14` Lemmas, for grand totals of `12,585` LoC, `171` Theorems and `457` Lemmas; the authoritative figures are in [`../engine-verified/rocq/rocq_report.json`](../engine-verified/rocq/rocq_report.json)):

| File | LoC | Theorems | Lemmas |
| :--- | ---: | ---: | ---: |
| `EngineTypes.v` | 424 | 0 | 9 |
| `AlarmsetSpec.v` | 895 | 61 | 21 |
| `EvalExprs.v` | 5,102 | 14 | 270 |
| `TransferStmt.v` | 2,726 | 21 | 118 |
| `EngineApi.v` | 1,078 | 31 | 10 |
| `ClightBridge.v` | 1,258 | 32 | 15 |
| `Extract.v` | 514 | 0 | 0 |
| **Total** | **11,997** | **159** | **443** |

`Print Assumptions` classes of these `159` theorems: `99` closed, `46` `Stdlib.Reals`-only, `14` `Stdlib.Reals` plus the two CompCert parameters. Zero `Admitted`. Headline theorems: `eval_expr_clight_sound`, `eval_lvalue_clight_sound`, `exec_stmt_clight_sound`, `analyze_stmt_zero_alarm_safe`, `exec_assign_clight_no_alarm_progress`.

### 3.3 Differential totals ([`../engine-verified/diff/diff_report.json`](../engine-verified/diff/diff_report.json), `seed=42`, `20.612s`)

| Part | Volume | `Engine_core` | Frama-C `34.0~beta` |
| :--- | :--- | :--- | :--- |
| A: `Alarmset` API | `19,511` cases | `0` wf / soundness / law failures, `0` crashes | `0` soundness / law failures; `573` precondition exceptions; `212` results of `bug_alarmset_combine_noncanonical` |
| B: C99 oracle | `92` programs, `17,251` records | `53,347` checks, `0` failures, `0` crashes, `0` timeouts | `53,347` + `106,694` checks, `0` failures |
| C: generated snippets | `608` snippets, `19,693` runs | `97,414` checks, `0` failures, `0` crashes | `411,987` checks, `0` failures |

### 3.4 Defect list

- **Live Frama-C `34.0~beta` defects (2):** `bug_stale_status_after_tuning_revert` (kernel property-status soundness; likely cause identified by source reading only, not confirmed by a patch) and `bug_alarmset_combine_noncanonical` (precision, `Alarmset` API level). Per Section 1 of [`../AGENTS.md`](../AGENTS.md) no upstream report is created in this repository; they are listed for later packaging.
- **Design assumptions (4):** `design_alarmset_combine_is_not_a_meet`, `design_alarmset_combine_closes_open_maps`, `design_alarmset_structural_equal_is_empty`, `design_eva_pointer_arithmetic_alarm_is_optional`.
- **Documented preconditions (2):** `precond_alarmset_combine_inconsistent`, `precond_alarmset_iter_fold_all_but`.
- **Rejected candidates (3):** `cand_alarmset_union_inter_unsound`, `cand_eva_transfer_functions_on_snippets`, `cand_eva_oracle_programs`.

### 3.5 Limitations

1. Statement theorems are containment results for terminating, UB-free `ClightBigstep` executions; "no alarm implies defined" is expression-level and assignment-level progress, with alignment and block liveness as premises.
2. Sound fallbacks to top: calls, builtins, `switch`, `goto`, exhausted fixpoint fuel; assignments are precise only for integer values on a non-top memory; the float-to-integer alarm is always `STUnknown`; floating-point loads are top and 64-bit (including pointer-typed) loads are top unless the content is surely initialized and holds no pointer fragment; pointer-minus-pointer subtraction and pointer comparisons are not evaluated precisely; the composite environment of the mini-AST API is empty.
3. The translation of C text to the mini-AST and the C99 oracle are unverified testing code.
4. Kernel evaluation (`vm_compute`) of configurations that run interval narrowing is stuck inside Rocq on an opaque accessibility proof of `IvalVerified` (`euclid_ext_aux` recurses on an `Acc` proof); those configurations are exercised on the extracted code only, which is unaffected.
5. Details: [`../engine-verified/README.md`](../engine-verified/README.md).
