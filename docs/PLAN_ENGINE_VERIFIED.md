# Architecture & Verification Plan: Formally Verified `Engine_core` (`engine-verified/`)

> **Status: IN PROGRESS (Phase 0 frozen)**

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

[`../engine-verified/diff/c99_engine_oracle.c`](../engine-verified/diff/c99_engine_oracle.c) is one self-contained C99 file. Each test program is a function between the marker comments `/* PROG-BEGIN id=<n> name=<ident> */` and `/* PROG-END id=<n> */`, written in the analyzable subset (scalar parameters and locals of integer and floating types, local arrays and structs, pointers to locals, `if`, `while`, `for`, `do`, `break`, `continue`, `return`; no calls, no `switch`, no `goto`, no undefined behaviour on the declared input ranges). Each parameter has a declared inclusive input range in a line `/* IN <param> <lo> <hi> */` inside the markers, and each observed variable is listed in a line `/* OBS <name> <kind> */` with kind `int`, `uint`, `long`, `ulong`, `float` or `double`. The binary prints one line per concrete run: `R <id> <in0> ... <ink> | <name0>=<hex0> ... <namem>=<hexm>`, inputs in decimal, observed final values as the 16-digit hexadecimal of their 64-bit two's-complement (integers, sign- or zero-extended according to their type) or IEEE-754 bit pattern (`float` printed as the bit pattern of its `double` conversion). A final line `TOTAL <runs>` closes the output. The output must be byte-identical across `gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0` with `-std=c99 -Wall -Wextra -Werror`.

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
