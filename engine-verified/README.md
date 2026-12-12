# Formally Verified `Engine_core` Prototype (Rocq 9.2 + Upstream CompCert 3.18 `Clight` / `ClightBigstep` + C99 Oracle)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** An abstract interpreter over a statement tree with typed expressions (constants, temporaries, variables, dereference, address-of, field, index, unary and binary operators, casts) and structured statements (assignment, sequence, conditional, loops, break, continue, return), translated to CompCert Clight. An abstract state is bottom or a triple of a temporaries map, a memory state and an alarm set.
>
> **Central types:** `mini_type` (inductive type, `13` constructors, [`EngineApi.v`](./rocq/EngineApi.v)); `mini_expr` (inductive type, `11` constructors, [`EngineApi.v`](./rocq/EngineApi.v)); `mini_stmt` (inductive type, `12` constructors, [`EngineApi.v`](./rocq/EngineApi.v)); `abs_state` (inductive type, `2` constructors, [`EngineTypes.v`](./rocq/EngineTypes.v)).
>
> **Limits of the model:**
>
> - The exported statement syntax has no constructor for a function call, switch, goto or label. (`mini_stmt` in [`EngineApi.v`](./rocq/EngineApi.v))
> - On Clight statements, the transfer function gives the top outcome for calls, builtins, switch and goto. (`transfer_stmt_g` in [`TransferStmt.v`](./rocq/TransferStmt.v))
> - The memory component is the memory state of the model stage, whose cells hold integer scalars; pointer and float contents of a memory cell have no constructor. (`abs_state` in [`EngineTypes.v`](./rocq/EngineTypes.v))
> - The composite environment of the exported analysis context is empty, so struct field accesses are outside the fragment the engine evaluates precisely. ([`EngineApi.v`](./rocq/EngineApi.v))
>
> **Operations:** `68` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `3` class B, `58` class C; `7` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `1` of the operations that analyses call received the same arguments in every counted call.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script did not pass on `2026-12-12` against stock Frama-C `35.0~~dev (Bromine)` (status `failed`); its committed report is from an earlier run ([details](../docs/TCB_AND_BRIDGES.md#replay-of-the-stage-scripts)). The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Isolated formal verification prototype of the interpreter core of Frama-C `34.0~beta`'s Eva plugin: `Alarmset`, forward evaluation of expressions and lvalues with backward reduction on conditions, the statement transfer functions of `Cvalue_transfer`, and the widening / narrowing fixpoint iteration for loops (**64 exported operations**). It is the capstone of the initiative: the theory `EngineVerified` is proved in **Rocq 9.2.0** with **zero `Admitted`** and **zero axioms of its own**, composed directly on the five sibling theories [`Ival_core`](../ival-verified/README.md), [`Fval_core`](../fval-verified/README.md), [`Offsetmap_core`](../offsetmap-verified/README.md), [`Cvalue_core`](../cvalue-verified/README.md) and [`Model_core`](../model-verified/README.md) (no proof duplication, no edits to sibling `.v` files), and proved sound against upstream **CompCert `3.18`** `compcert.cfrontend.Clight` (`eval_expr`, `eval_lvalue`) and `compcert.cfrontend.ClightBigstep` (`exec_stmt`) with zero manual Clight mirrors. It is extracted to native **OCaml 5.5.2** with the three audited shims of [`../fval-verified/rocq/`](../fval-verified/README.md) (byte-identical copies), and validated against live **Frama-C 34.0~beta** Eva and a 4-way C99 `gcc`/`clang` ground-truth oracle, with zero modifications to Frama-C itself.

---

## File Index

- **Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 Verification Image:** [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) (`engine-rocq:local`; byte-identical `ARG`/`FROM`/`RUN`/`ENV` layers before `LABEL` to [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq), so every layer is a Docker cache hit)
- **Rocq Formalization & Proofs.** The counts below are those of the seven files listed with numbers (`12,055` LoC, `606` proved statements = `163` Theorems + `443` Lemmas); the totals including [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (`12,632` LoC, `632` proved statements = `175` Theorems + `457` Lemmas) are recorded by [`./rocq/verify.sh`](./rocq/verify.sh) in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and checked against the sources by the host tests:
  - [`./rocq/dune`](./rocq/dune), [`./rocq/dune-project`](./rocq/dune-project): theory `EngineVerified` depending on `Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified`
  - [`./rocq/EngineTypes.v`](./rocq/EngineTypes.v): frozen Phase 0 foundation: alarm kinds, keys and sets (`alarmset`, `as_find`, `as_holds`), abstract states `abs_state` and outcomes `abs_out`, the static context `actx`, the concretizations `gamma_val`, `gamma_tval`, `gamma_mem`, `gamma_state`, `gamma_out` against `Clight` environments and `Mem.mem`, and the evaluator record `eval_ops` with its contract `eval_ops_sound` (`424` LoC, `0` Theorems, `9` Lemmas)
  - [`./rocq/AlarmsetSpec.v`](./rocq/AlarmsetSpec.v): `Alarmset` statuses and sets, canonical forms, lattice laws, soundness against `as_holds` (`895` LoC, `61` Theorems, `21` Lemmas)
  - [`./rocq/EvalExprs.v`](./rocq/EvalExprs.v): abstract evaluation of `Clight.expr`, verified bit-level `b64_to_flt`/`b32_to_flt` float constants, lvalues, casts, alarms, backward reduction; the instance `engine_eval_ops` and the expression-level progress theorems (`5,162` LoC, `18` Theorems, `270` Lemmas)
  - [`./rocq/TransferStmt.v`](./rocq/TransferStmt.v): state and outcome lattices, the post-fixpoint solver `fixpoint_loop`, the statement transfer over `Clight.statement`, generic over `eval_ops` (`2,726` LoC, `21` Theorems, `118` Lemmas)
  - [`./rocq/EngineApi.v`](./rocq/EngineApi.v): the 64-operation non-dependent `ENGINE_CORE` extraction API over a self-contained mini-AST translated to Clight, `api_exported_ops := 64` (`1,078` LoC, `31` Theorems, `10` Lemmas)
  - [`./rocq/ClightBridge.v`](./rocq/ClightBridge.v): end-to-end theorems against upstream `Clight.eval_expr`, `Clight.eval_lvalue`, `Cop.sem_cast`, `Cop.bool_val` and `ClightBigstep.exec_stmt` (`1,258` LoC, `32` Theorems, `15` Lemmas)
  - [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v): negative witnesses for the 2 catalogued Frama-C `34.0~beta` defects (one `WITNESS` line per `bug_*` id of [`./diff/diff_report.json`](./diff/diff_report.json)): a transcription of `Alarmset.combine` refuted against the specification that `as_combine` satisfies, and an abstract model of the likely cause of the stale property status (a model of unverified kernel code, see [`./TCB_AUDIT.md`](./TCB_AUDIT.md)); plus a theorem for the documented precondition `precond_alarmset_combine_inconsistent` (`590` LoC, `12` Theorems, `14` Lemmas)
  - [`./rocq/Extract.v`](./rocq/Extract.v): `Print Assumptions` on every top-level theorem and the OCaml extraction directives (`499` LoC)
- **Audited Shims, Extracted OCaml & Verification Driver:**
  - [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC), [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (`361` LoC), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`125` LoC): byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml), [`../fval-verified/rocq/float_shim.ml`](../fval-verified/rocq/float_shim.ml) and [`../fval-verified/rocq/float_shim_stubs.c`](../fval-verified/rocq/float_shim_stubs.c)
  - [`./rocq/extracted/engine_core_rocq.ml`](./rocq/extracted/engine_core_rocq.ml) (`13,143` LoC), [`./rocq/extracted/engine_core_rocq.mli`](./rocq/extracted/engine_core_rocq.mli) (`3,042` LoC)
  - [`./rocq/verify.sh`](./rocq/verify.sh) (6 gates), [`./rocq/rocq_report.json`](./rocq/rocq_report.json)
- **Differential Harness & C99 Oracle:**
  - [`./diff/c99_engine_oracle.c`](./diff/c99_engine_oracle.c) (`3,272` LoC, `92` programs), [`./diff/diff_probe.ml`](./diff/diff_probe.ml) (`3,514` LoC), [`./diff/run_diff.sh`](./diff/run_diff.sh) (`165` LoC), [`./diff/diff_report.json`](./diff/diff_report.json)
- **Trusted Computing Base Audit:** [`./TCB_AUDIT.md`](./TCB_AUDIT.md)
- **Host & Docker Test Suite:** [`./tests/test_engine_verified.py`](./tests/test_engine_verified.py)
- **Plan and swarm topology:** [`../docs/PLAN_ENGINE_VERIFIED.md`](../docs/PLAN_ENGINE_VERIFIED.md)
- **Reference Frama-C Container:** `framac-analysis:latest` (override via `FRAMAC_IMAGE`; Frama-C `34.0~beta`, OCaml `5.5.2`)

---

## Scope (64 Exported `ENGINE_CORE` Operations)

The extracted [`./rocq/extracted/engine_core_rocq.ml`](./rocq/extracted/engine_core_rocq.ml) exposes 64 `api_*` operations (counted by `api_exported_ops` in [`./rocq/EngineApi.v`](./rocq/EngineApi.v); zero `Obj.magic`, zero `assert false`, zero physical equality `==`, zero mutable references), plus the three total translators `mini_type_to_clight`, `mini_expr_to_clight` and `mini_stmt_to_clight`:

- **Context, initial states and state constants (9):** `api_menv`, `api_actx`, `api_sanitize`, `api_cv_range`, `api_init_temps`, `api_init_mem`, `api_init_state`, `api_state_bottom`, `api_state_top`
- **Statement transfer and fixpoint solver (9):** `api_transfer_stmt`, `api_analyze`, `api_transfer_set`, `api_transfer_assign`, `api_transfer_if`, `api_transfer_seq`, `api_transfer_loop`, `api_transfer_return`, `api_fixpoint_loop`
- **State and outcome lattice (7):** `api_st_join`, `api_st_widen`, `api_st_narrow`, `api_st_is_included`, `api_out_join`, `api_out_bottom`, `api_out_top`
- **Expression evaluation and backward reduction (4):** `api_eval_expr`, `api_eval_lvalue`, `api_eval_cast`, `api_reduce_by_cond`
- **`Alarmset` (16):** `api_as_none`, `api_as_all`, `api_as_is_empty`, `api_as_only_true`, `api_as_singleton`, `api_as_set`, `api_as_union`, `api_as_inter`, `api_as_combine`, `api_as_is_included`, `api_as_status_join`, `api_as_status_narrow`, `api_as_status_narrow_total`, `api_as_status_is_included`, `api_as_find`, `api_alarm_key`
- **Outcome, state and alarm queries (19):** `api_out_normal`, `api_out_break`, `api_out_continue`, `api_out_return`, `api_out_alarms`, `api_state_is_bottom`, `api_state_temp`, `api_state_alarms`, `api_state_mem_find`, `api_obs_cval`, `api_obs_temp`, `api_obs_cell`, `api_alarm_list`, `api_alarm_is_all_but`, `api_alarm_key_site`, `api_alarm_key_kind`, `api_state_is_top`, `api_mem_is_bottom`, `api_mem_is_top`

The extracted `.mli` also declares `api_iv_inject_range` and `api_cv_inject_ival`. They are values of `CvalueVerified.CvalApi` that enter the extraction closure through `api_cv_range`; they are not `Engine_core` operations and are not counted by `api_exported_ops`.

The API is not covered operation by operation: [`./rocq/EngineApi.v`](./rocq/EngineApi.v) has `31` theorems for `64` operations. They re-export the soundness and well-formedness results for the analysis entry points (`api_analyze`, `api_transfer_stmt`, `api_transfer_set`, `api_transfer_assign`), the fixpoint solver, the state lattice, the evaluator and three `Alarmset` operations; the query helpers, constants and the per-statement wrappers `api_transfer_if`, `api_transfer_seq`, `api_transfer_loop` and `api_transfer_return` have no theorem of their own on the API surface (their underlying definitions are covered by [`./rocq/TransferStmt.v`](./rocq/TransferStmt.v), [`./rocq/AlarmsetSpec.v`](./rocq/AlarmsetSpec.v) and [`./rocq/ClightBridge.v`](./rocq/ClightBridge.v)).

---

## Semantics and Design Decisions

1. **The concrete semantics is upstream CompCert, not a model of it.** Expressions and statements are `Clight.expr` and `Clight.statement`; soundness is stated against `Clight.eval_expr`, `Clight.eval_lvalue`, `Cop.sem_cast`, `Cop.bool_val` and `ClightBigstep.exec_stmt` of `coq-compcert.3.18`. `Archi.ptr64 = true` in this build (x86_64): pointers are 64-bit.
2. **Block and base convention.** A CompCert block `blk` is the base `Z.pos blk` of `ModelVerified` (the convention of `ModelCompCertBridge`).
3. **Values.** Expression results and temporaries are `CvalueVerified` values (`cval`). `Vint` / `Vlong` are read signed exactly when the C type is signed; each temporary records its signedness, because Clight temporaries are untyped. `Vundef` belongs to the concretization of every expression result: Clight reads and copies uninitialized contents without getting stuck. A bound temporary always holds a defined value: `Sset` binds a temporary only when the `AKInitialization` status of the assigned expression is `STTrue`, and unbinds it otherwise.
4. **States and outcomes.** `abs_state := ASBottom | ASState temps model alarms`; a statement returns one abstract state per `ClightBigstep.outcome` (`Out_normal`, `Out_break`, `Out_continue`, `Out_return`) plus the alarms accumulated by the whole statement. `abs_top` (no temporaries, `MTop`, `ASAllBut []`) concretizes to every Clight state.
5. **Alarms.** An alarm is a kind at a site, encoded as one integer key (`site * 16 + kind index`); the ten kinds are `AKDivisionByZero`, `AKSignedOverflow`, `AKShift`, `AKIndexOutOfBound`, `AKMemoryAccess`, `AKInitialization`, `AKDangling`, `AKFloatToInt`, `AKIsNanOrInfinite` and `AKPointerComparison`. Alarm sets are `ASJust m` (default `STTrue`) or `ASAllBut m` (default `STUnknown`) over the sorted association maps of `ModelTypes`. Sites are the positions of the statement tree (root `1`, sub-statements `2n` and `2n + 1`); no soundness result depends on the numbering.
6. **Signed overflow follows Clight.** Clight computes the wrapped result of signed `+ - *`, so the abstract value is the wrapped one and the `AKSignedOverflow` alarm is reported separately (`ev_progress_overflow_int`, `ev_progress_overflow_long`: when the alarm is `STTrue` the mathematical result is in range).
7. **`Alarmset` deviations from the OCaml code.** Every operation returns a canonical set; `as_combine` is total (where Frama-C calls `Self.fatal` on a `True` / `False` conflict, it answers `STUnknown` for that alarm); `as_is_included` has no OCaml counterpart.
8. **The statement engine is generic over the evaluator.** `transfer_stmt_g` takes an `eval_ops` record and is proved for every evaluator satisfying `eval_ops_sound`; `engine_eval_ops` ([`./rocq/EvalExprs.v`](./rocq/EvalExprs.v)) is the instance used by the API and by [`./rocq/ClightBridge.v`](./rocq/ClightBridge.v).
9. **Fixpoint iteration.** `fixpoint_loop` runs plain joins, then widening with thresholds (`hints`), bounded by a widening fuel, then a bounded number of narrowing rounds. When the fuel is exhausted the loop invariant is `abs_top`.
10. **Sanitized API.** Every statement- and expression-level `api_*` function first replaces a state rejected by the boolean well-formedness check with `abs_top`, so the API theorems have no well-formedness premise.

### Sound fallbacks (precision is given up, soundness is proved)

- `Scall`, `Sbuiltin`, `Sswitch` and `Sgoto` are analyzed to the top outcome; so is a loop whose widening fuel is exhausted.
- An assignment is precise only for integer values written into a non-top memory; other assignments are over-approximated, and every assignment from a top memory raises the write alarm.
- The `AKFloatToInt` alarm of a float-to-integer cast is always `STUnknown`.
- Loads of floating-point values return top (the memory model stores no floating-point content); 64-bit loads, which include pointer-typed cells, are precise only when the abstract content is surely initialized and holds no pointer fragment, and are top otherwise.
- Pointer-minus-pointer subtraction and pointer comparisons are not evaluated precisely (only the pointer-plus-integer and pointer-minus-integer cases of `Cop.sem_add` / `Cop.sem_sub` have a precise abstract counterpart); a pointer comparison raises the `AKPointerComparison` alarm as `STUnknown`.
- The composite environment of the mini-AST API is empty: struct types translate to `Tstruct`, but field accesses are outside the precise fragment (a client can encode them as byte offsets from the address of the variable).

---

## What the Theorems Claim (and Do Not Claim)

`ClightBigstep` derivations exist only for executions that terminate and have no undefined behaviour. Consequently:

- **Statement-level theorems are containment results.** `exec_stmt_clight_sound`: every terminating, UB-free `ClightBigstep.exec_stmt` execution started in a state described by the abstract pre-state ends in a state described by the abstract state of its outcome channel (`exec_stmt_clight_normal_sound`, `_break_`, `_continue_`, `_return_` are the per-outcome corollaries, `sloop_iterations_clight_sound` covers every loop-head state). They say nothing about diverging executions or executions that get stuck.
- **"No alarm implies defined" is expression-level and assignment-level progress.** `ev_progress_div_int`, `ev_progress_div_long`, `ev_progress_shift_int`, `ev_progress_shift_long`, `ev_progress_load`, `ev_progress_read_int32` and their Clight forms `eval_expr_clight_no_alarm_progress_div`, `eval_expr_clight_no_alarm_progress_shift`, `eval_expr_clight_no_alarm_progress_read_int32` show that when the alarm status is `STTrue` the guarded operation is defined on every pair of operand values described by the abstract operands. `exec_assign_clight_no_alarm_progress` turns the absence of the `AKMemoryAccess` alarm of an assignment into a defined `Mem.storev`.
- **Alignment and block liveness are premises, not tracked.** The memory model does not track them: the load and store progress theorems take `Mem.valid_block`, the alignment of the offset and the absence of offset overflow as hypotheses.
- **`analyze_stmt_zero_alarm_safe` is not a whole-program safety theorem.** Under an all-`STTrue` alarm set it gives containment, the absence of the top fallback of unsupported statements on abstractly reachable paths, and `alarm_free` in depth (every evaluated expression returned `STTrue` for every alarm). It does not prove that the Clight execution exists, and it does not exclude the top loop invariant of an exhausted fixpoint fuel (see the header of [`./rocq/ClightBridge.v`](./rocq/ClightBridge.v)).

---

## Summary of Verified Results

Proof metrics come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (written by [`./rocq/verify.sh`](./rocq/verify.sh) inside `engine-rocq:local`) and from the sources; differential metrics are copied from [`./diff/diff_report.json`](./diff/diff_report.json), produced offline (`--network=none`) inside `framac-analysis:latest`:

| Verification Layer | Result | Key Metric |
| :--- | :--- | :--- |
| **Rocq 9.2.0 Proof Suite** | PASS | `606` proved statements (`163` Theorems + `443` Lemmas) across `12,055` Rocq LoC in the seven files counted above, plus [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v); isolated multi-theory dune build of the five sibling theories and `EngineVerified`; **`0` `Admitted`**, **`0` own axioms** |
| **`Print Assumptions` Audit** | PASS | Every `Theorem` is audited. Of the `163` theorems of the seven files: `99` `Closed under the global context`, `50` depending only on the 4 standard `Stdlib.Reals` axioms, `14` (those stated over `ClightBigstep.exec_stmt`) depending on those 4 axioms plus the two parameters CompCert `3.18` itself declares, `Events.external_functions_sem` and `Events.inline_assembly_sem` |
| **Upstream CompCert `3.18` Clight Bridge** | PASS | `32` theorems + `15` lemmas in [`./rocq/ClightBridge.v`](./rocq/ClightBridge.v) over `Clight.eval_expr`, `Clight.eval_lvalue`, `Cop.sem_cast`, `Cop.bool_val`, `ClightBigstep.exec_stmt`, `Mem.storev`, `0` manual mirrors |
| **Extraction & Native OCaml 5.5.2 Build** | PASS | `extracted/engine_core_rocq.ml` (`13,143` LoC) + `.mli` (`3,042` LoC); **`0` `Obj.magic`**, **`0` `assert false`**, **`0` `==`**, **`0` mutable refs**, **`0` `Stdlib.ldexp` / `Q.*`**; compiles against the three byte-identical shims |
| **Part A: `Alarmset` API vs. Live Frama-C 34.0~beta** | PASS | `19,511` cases: `Engine_core` has `0` wf, `0` soundness, `0` law failures and `0` crashes; Frama-C has `0` soundness and `0` law failures, `573` exceptions (all attributed to the documented precondition `precond_alarmset_combine_inconsistent`) and `212` results attributed to `bug_alarmset_combine_noncanonical` |
| **Part B: C99 `gcc`/`clang` Oracle Programs** | PASS | `92` programs, `17,251` concrete records byte-identical across `gcc -O2/-O0` and `clang -O2/-O0`; `53,347` checks per analyzer with **`0` `Engine_core` soundness failures**, `0` crashes, `0` timeouts (Frama-C: `0` failures in the default configuration and in `106,694` checks of the two other configurations) |
| **Part C: Seeded Generated Snippets** | PASS | `608` snippets, `19,693` concrete runs (4-way `gcc`/`clang` agreement, `ubsan+asan+msan` cross-check); `97,414` `Engine_core` checks with **`0` soundness failures**, `0` crashes; `411,987` Frama-C checks with `0` value, `0` reachability, `0` missed-alarm failures |

The whole probe ran in `20.612s` (`seed=42`, `random_cases=150`, three Eva configurations, `6` Eva analyses).

---

## Frama-C 34.0~beta Findings

[`./diff/diff_report.json`](./diff/diff_report.json) catalogs 2 `known_bugs`, 4 `design_assumptions`, 2 `documented_preconditions` and 3 `rejected_candidates`. Only the 2 `bug_*` entries count as defects. They are listed here for later packaging: per the routing rule of [`../AGENTS.md`](../AGENTS.md) (Section 1), no upstream bug report is created in this repository.

### Confirmed defects (2)

1. **`bug_stale_status_after_tuning_revert`** (category `soundness`, kernel property-status layer, found by Part C). After a tuning parameter of Eva (here `-eva-slevel`) is set back to a value it had during an earlier analysis, the statuses emitted by that earlier analysis are neither replaced by later emissions nor removed when a correctness parameter (here `-main`) changes. An assertion that was dead code in the earlier analysis keeps the status "valid, but unreachable" although the last analysis reaches it and reports "assertion got status unknown" in its own log, and the assertion fails concretely. Reproducer (generated by the probe as `repro_stale_status.c`): `frama-c -no-unicode -eva -main m1 repro_stale_status.c -then -eva-slevel 40 -then -eva-slevel 0 -then -main m2 -then -report`. Frama-C: `Assertions 1 valid 0 unknown 0 invalid 1 total`, `1 Dead property`. Control (same file, no `-eva-slevel` round trip): `Assertions 0 valid 1 unknown 0 invalid 1 total`. Concrete run (`gcc -DREPRO_CONCRETE`): `concrete: assertion i != 3 fails in f for x = 3`. When the probe ran its configurations in an order that set `-eva-slevel` back to `0`, `325` concretely failing assertions of the generated snippets had the status valid (`seed=42`); with the order used now there is none (`proved_failing_assertions: 0`). **Likely cause, identified by source reading only:** `Emitter_with_properties.hash` (`property_status.ml:65`) is the structural hash of a record with mutable fields, and `emitter.ml:266-295` / `334-346` return an earlier usable emitter and assign it a new version; the line numbers are those of a local development checkout and were not compared with the `34.0~beta` sources, and the cause is not confirmed by a patch. `Engine_core` keeps no property status between analyses (`api_analyze` is a pure function), so the defect has no counterpart there.
2. **`bug_alarmset_combine_noncanonical`** (category `precision_defect`, `Alarmset` API level, `alarmset.ml:124-128`, found by Part A). `Alarmset.combine` can return a closed map (`Just`) with an alarm explicitly bound to `True`, its default status: such a set denotes the same statuses as `none`, but `is_empty` is `false` and `equal` with `none` is `false`, while `alarmset.mli` documents `is_empty` by the statuses. Witness: `combine (set a True all) none` with `a = Division_by_zero(0)`. Frama-C: `Just {{ Division_by_zero(0) -> valid }}`, `is_empty = false`, `equal none = false`. `Engine_core`: `api_as_combine (api_as_set k0 True api_as_all) api_as_none = Just {}`, `api_as_is_empty = true`. Live sweep: `212` attributed results. Shown on the `Alarmset` API only; no analysis of parts B and C was found to depend on it.

### Design assumptions (not defects)

- **`design_alarmset_combine_is_not_a_meet`** (`alarmset.ml:99-111`, `145-153`): `combine` keeps one-sided bindings without looking at the default status of the other side, so it is not the meet computed by `inter` (Frama-C returns a value on `1,871` cases whose operands have no meet; the verified `as_combine` is total as well and returns a value on `2,444` such cases).
- **`design_alarmset_combine_closes_open_maps`** (`alarmset.ml:112-132`, `alarmset.mli:64-68`): `combine` of an open map (`AllBut`) with a closed map (`Just`) is closed; `Engine_core` behaves the same (`as_combine_sound`). Whether an open map can reach `combine` with a closed map inside an analysis was not established.
- **`design_alarmset_structural_equal_is_empty`** (`alarmset.ml:65-74`): `equal` and `is_empty` are structural; they agree with `find` exactly on canonical maps.
- **`design_eva_pointer_arithmetic_alarm_is_optional`**: without `-warn-invalid-pointer` Eva emits no alarm for out-of-bounds pointer arithmetic that is not dereferenced (`63` such events in a run with default options); the probe now passes the option.

### Precondition assertions (not defects)

- **`precond_alarmset_combine_inconsistent`** (`alarmset.ml:145-153`): `combine` aborts with `Self.fatal` when both maps bind one alarm explicitly to `True` and `False` (`573` attributed exceptions). `Engine_core`: `Just {48->Unknown}`.
- **`precond_alarmset_iter_fold_all_but`** (`alarmset.ml:155-161`): `iter` and `fold` fail an assertion on `AllBut` maps; `alarmset.mli` states no precondition. Classified here because no analysis of parts B and C reaches it. `Engine_core`: `api_alarm_list` and `api_alarm_is_all_but` are total.

### Rejected candidates

- **`cand_alarmset_union_inter_unsound`**, **`cand_eva_transfer_functions_on_snippets`**, **`cand_eva_oracle_programs`**: hunted classes (lattice-law or status violations of `union` / `inter` / `set` / `find`; backward reduction on guards, loop widening and narrowing, assignments and alarms on the snippets; concrete oracle records outside Eva's final values). None was observed in any of the three Eva configurations.

---

## Precision Comparison vs. Live Frama-C 34.0~beta

Measured by [`./diff/run_diff.sh`](./diff/run_diff.sh) (`DIFF_SEED=42`, `DIFF_RANDOM_CASES=150`, `Engine_core` widening fuel `40`, narrowing fuel `2`). Soundness is decided from concrete executions (and, for Part A, from an independent reference model), never by calling the extracted code. `Engine_core` is compared with Eva's default configuration (`cvalue` domain, `slevel 0`).

| Part | Compared | Equal | `Engine_core` tighter | Frama-C tighter | Incomparable |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **A: `Alarmset` results** | 16,395 | 16,394 | 0 | 1 | 0 |
| **B: observed variables of the 92 oracle programs** | 268 | 164 | 17 | 87 | 0 |
| **C: observed variables of the 608 snippets** | 3,598 | 1,965 | 62 | 1,566 | 5 |

- **Part B by group:** loops `19` equal / `17` `Engine_core` tighter / `29` Frama-C tighter; branches `48` / `0` / `1`; integer and floating arithmetic and casts `87` / `0` / `9`; memory `10` / `0` / `48`.
- **Where `Engine_core` is tighter:** all `17` Part B cases are loop programs, where the widening hints (bounds of the integer types and every integer constant of the program with its neighbours) and the narrowing rounds bound a counter that Eva's default configuration widens to the type bound (for example `prog_1 loop_up_lt`: `i` is `[0..20]` for `Engine_core` and `[0..2147483647]` for Eva).
- **Where `Engine_core` is LESS precise:** `110` of the `268` observed variables of Part B are top for `Engine_core` (`integer_interval_equal_to_the_type_range` `76`, `unbound_temporary` `17`, `integer_temporary_bound_to_top_value` `13`, `floating_point_variable` `4`), and `956` of `3,598` in Part C. Memory programs are the weakest group (`48` of `58` Frama-C tighter), in line with the fallbacks listed above. Accumulators that can overflow are wrapped to the whole type range where Eva keeps the non-wrapped interval after its overflow alarm (same example: `s` is `[-2147483648..2147483647]` for `Engine_core` and `[0..2147483647]` for Eva).
- **False alarms on the UB-free oracle programs:** `115` alarms in `54` programs for `Engine_core`, `102` alarms in `42` programs for Eva (no oracle run has undefined behaviour, so every alarm counted there is a false alarm).

---

## Reproducible Commands (Windows PowerShell)

All offline Docker runs use `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (no `-v` bind mounts under Docker VMM on OneDrive). `verify.sh` needs the five sibling `rocq/` directories next to `engine-verified/`.

### 1. Build the Verification Image (One-Time)

```powershell
docker build -f engine-verified/docker/Dockerfile.rocq -t engine-rocq:local engine-verified
```

### 2. Replay the Proofs Offline (multi-theory staging)

```powershell
$stage = Join-Path $env:TEMP "engine-stage"
Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
New-Item -ItemType Directory $stage | Out-Null
Copy-Item -Recurse engine-verified "$stage/engine-verified"
foreach ($d in "ival", "fval", "offsetmap", "cvalue", "model") {
  New-Item -ItemType Directory -Force "$stage/$d-verified" | Out-Null
  Copy-Item -Recurse "$d-verified/rocq" "$stage/$d-verified/rocq"
}
$cid = docker create --network=none --entrypoint bash engine-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/engine-verified/rocq && bash verify.sh"
try {
  docker cp "$stage/." "${cid}:/tmp/src"
  docker start -a $cid
  # Optional: inspect the regenerated report outside the repository tree.
  # docker cp "${cid}:/tmp/work/engine-verified/rocq/rocq_report.json" "$stage/rocq_report.json"
} finally {
  docker rm -f $cid | Out-Null
}
```

### 3. Host Unit Tests, Linters & Offline Docker Integration Tests

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest engine-verified/tests -n auto
python -m ruff check engine-verified/tests
python -m ruff format --check engine-verified/tests
python -m mypy engine-verified/tests

# Replays rocq/verify.sh in engine-rocq:local and diff/run_diff.sh in framac-analysis:latest via docker cp:
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest engine-verified/tests -n 2
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

---

## Limitations

1. **Terminating, UB-free executions only.** Statement soundness is stated over `ClightBigstep`; diverging executions are not covered, and the absence of undefined behaviour is proved only as expression-level and assignment-level progress under explicit premises (see above).
2. **Unsupported statements go to top.** Function calls, builtins, `switch` and `goto` are not analyzed; there is no interprocedural analysis, no partitioning, no `slevel`, and only the `cvalue` domain.
3. **Memory precision.** Assignments are precise only for integer values on a non-top memory; floating-point and pointer loads are top; alignment and block liveness are not tracked; the composite environment of the API is empty.
4. **Loop termination and fuel.** The solver is bounded by fuel; an exhausted fuel yields the top invariant. Convergence of widening is not proved.
5. **Mini-AST translator and probe are unverified.** The translation of oracle programs and snippets to the mini-AST in [`./diff/diff_probe.ml`](./diff/diff_probe.ml) is testing code; the mini-AST-to-Clight translators of [`./rocq/EngineApi.v`](./rocq/EngineApi.v) are verified definitions, but nothing relates the mini-AST to C source text.
6. **Some `vm_compute` evaluations are stuck inside Rocq.** The closed examples of [`./rocq/EngineApi.v`](./rocq/EngineApi.v) (`api_analyze_demo_exact` and its neighbours) are evaluated by the kernel only for configurations without narrowing: kernel reduction of interval narrowing gets stuck on an opaque accessibility proof of `IvalVerified` (`euclid_ext_aux` in [`../ival-verified/rocq/IvalLattice.v`](../ival-verified/rocq/IvalLattice.v) recurses on an `Acc` proof). Configurations that run the narrowing phase are exercised on the extracted code only; extraction erases the `Acc` argument and the extracted code is unaffected.
7. **Not integrated into Frama-C.** As for the other domains, the extracted module is exercised in isolation and through the differential plugin, not wired into Eva.

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the axiom audit, the shim and extraction-realization review, and the oracle and probe audit.
