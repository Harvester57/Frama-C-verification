# `Rte_core`: Formally Verified Model of the Frama-C RTE Plug-in and `Alarms`

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A generator of alarms over expressions, lvalues, instructions and statements of a post-CIL C fragment, with an evaluator over a block memory whose result is a value, an undefined behaviour or stuck. Alarms are turned into guard predicates and inserted as assertions before the instructions and conditions they guard.
>
> **Central types:** `typ` (inductive type, `10` constructors, [`RteTypes.v`](./rocq/RteTypes.v)); `exp` (inductive type, `12` constructors, [`RteTypes.v`](./rocq/RteTypes.v)); `alarm` (inductive type, `13` constructors, [`RteTypes.v`](./rocq/RteTypes.v)); `stmt` (inductive type, `6` constructors, [`RteStmt.v`](./rocq/RteStmt.v)).
>
> **Limits of the model:**
>
> - Integer kind sizes and the pointer size are fixed constants for one machine description. (`ik_size` in [`RteTypes.v`](./rocq/RteTypes.v))
> - Statements are skip, instruction, sequence, conditional, loop and assertion; goto, switch, break, return and local declarations are not constructors. (`stmt` in [`RteStmt.v`](./rocq/RteStmt.v))
> - Callees are opaque: a call writes a default value to its return lvalue and changes nothing else in memory. (`exec_instr` in [`RteStmt.v`](./rocq/RteStmt.v))
> - Struct and union types carry a size and an alignment only; their field lists are not part of the type. (`typ` in [`RteTypes.v`](./rocq/RteTypes.v))
>
> **Operations:** `35` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `10` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `7` class B, `26` class C; `2` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). Analyses also call `1` function of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-14`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Stage 35 of the verification campaign. `Rte_core` formalizes the Frama-C RTE plug-in (generation of runtime-error alarms) and the kernel's `Alarms` predicates in Rocq 9.2 against upstream CompCert 3.18 and Flocq 4.2.2, proves that the generated alarms rule out the C99 undefined behaviors they guard, extracts the generator to OCaml 5.5.2, and checks it differentially against the live plug-in.

Upstream under test: Frama-C `35.0~~dev (Bromine)`, source tree `VERSION 35~dev`, git `438c6df2c` (2026-12-04), from the local image `framac-dropin-src:local`. The image `framac-analysis:latest` named in the stage brief is not present on this host; every defect below was observed on `35.0~~dev (Bromine)` only (see [`../docs/PLAN_RTE_VERIFIED.md`](../docs/PLAN_RTE_VERIFIED.md)).

Modeled upstream code:

1. Alarm generators: `plugins/rte/src/rte.ml` (`valid_index`, `lval_assertion` and the array-access fallback, `uminus`, `mult_sub_add`, `divmod`, `signed_div`, `shift`, `shift_overflow`, `downcast`, `float_to_int`, `finite_float`, `pointer_value`, `pointer_alignment`, `bool_value`), with the trivial-alarm tests and their `invalid` status.
2. Dispatch: `plugins/rte/src/visit.ml` (post-order visit of expressions, lvalue reads and writes, casts, calls through pointers) and `plugins/rte/src/flags.ml` (one flag per check, `-rte-trivial-annotations`, `-safe-arrays`, `-warn-special-float`).
3. Predicates: `src/kernel/services/ast_data/alarms.ml` (`create_predicate`, including the mathematical reading of overflowed operations).
4. Semantics: a C99 expression and statement semantics over a block memory with typed values, where every undefined behavior is explicit (`RteSem.res`: `Ok`, `Ub k`, `Stuck`); CIL's constant folding is modeled by `RteGen.cfold`.

## Verification Summary

| Item | Result |
| --- | --- |
| Rocq gates ([`./rocq/verify.sh`](./rocq/verify.sh)) | 6/6 passed, offline, [`./rocq/rocq_report.json`](./rocq/rocq_report.json) |
| Proved statements | 272 (80 Theorems + 192 Lemmas), 0 `Admitted` |
| Assumption audit (every Theorem) | 19 closed, 57 Stdlib.Reals only, 4 Stdlib.Reals + CompCert `Events` parameters (all in the bridge), 0 unexpected axioms |
| Rocq sources | 14 files, 6,283 lines (largest: [`./rocq/RteSound.v`](./rocq/RteSound.v), 1,219) |
| Extracted OCaml | [`./rocq/extracted/rte_core_rocq.ml`](./rocq/extracted/rte_core_rocq.ml) (6,328 lines) and `.mli` (1,445 lines); 45 `api_*` operations (35 verified + 10 `_upstream`) |
| Differential campaign ([`./diff/run_diff.sh`](./diff/run_diff.sh)) | 5/5 parts passed, offline, [`./diff/diff_report.json`](./diff/diff_report.json) |
| Live defects | 6 confirmed, issues #192 to #197 |

Main theorems:

- Soundness ([`./rocq/RteSound.v`](./rocq/RteSound.v)): `rte_exp_sound` and `rte_lval_read_sound`: on a well-formed expression and a state satisfying the memory invariants, if every alarm of the verified generator holds, evaluation has no undefined behavior whose check is enabled; `rte_exp_sound_all`: with every check on, no undefined behavior at all. [`./rocq/RteSoundStmt.v`](./rocq/RteSoundStmt.v) lifts this to instructions (`rte_instr_sound`) and to annotated statements (`annotate_sound`: an annotated program stops at a failing assertion before any enabled undefined behavior).
- Exactness, no false alarm ([`./rocq/RteAlarms.v`](./rocq/RteAlarms.v)): `div_pred_exact`, `index_pred_exact`, `shift_pred_exact`, `overflow_pred_exact`, `f2i_pred_exact`, `f2i_pred_exact32`, `finite_pred_exact64`, `finite_pred_exact32`, `nan_pred_exact64`, `nan_pred_exact32`, `pointer_value_pred_exact`, `bool_pred_exact`: each alarm predicate holds exactly when the guarded operation is defined (with non-raising raw evaluation `eval_raw` for special floats, pointer values, and `_Bool` loads, and float-to-int guards on the rounded IEEE value, C99 6.3.1.4p1).
- Flag monotonicity ([`./rocq/RteMono.v`](./rocq/RteMono.v)): `rte_exp_mono`, `rte_instr_mono`: enabling more checks only adds alarms.
- Trivial-alarm elision ([`./rocq/RteMono.v`](./rocq/RteMono.v)): `rte_exp_trivial_subset`, `rte_instr_trivial_subset`: with removal on, every emitted alarm is also emitted with `-rte-trivial-annotations`, so the soundness theorem, which holds for both settings, is not weakened by the removal; `invalid_implies_false` (= `shift_invalid_alarm_false`): a left-shift overflow alarm that the verified generator tags invalid never holds.
- Totality: `rte_verified_no_crash` ([`./rocq/RteGen.v`](./rocq/RteGen.v)): the verified generator never takes the path that raises `Z.Overflow` upstream.

Differential parts:

- Part A: C99 oracle [`./diff/c99_rte_oracle.c`](./diff/c99_rte_oracle.c), 2,609 lines (11 facts, 2,268 integer operations, 57 float-to-int conversions, 273 IEEE additions), byte-identical under gcc and clang at `-O0` and `-O2`, clean under gcc ASan+UBSan (clang's sanitizer runtimes are not installed in the image).
- Part B: 8 live defect reproducers and 6 controls in [`./diff/live/`](./diff/live/), each run through `frama-c -rte` (and WP for #194) with its `EXPECT` lines, and built with gcc ASan+UBSan as C99 ground truth; 8/8 reproduce the defect, 6/6 controls hold.
- Part C: 40 seeded programs ([`./diff/seeded_programs.py`](./diff/seeded_programs.py)), 1,000 statements, 320 runs: live alarms equal the extracted upstream model on 1,000/1,000 statements (and the verified model, as the programs avoid the defect shapes), invalid statuses agree; on the 248 runs with undefined behavior (gcc ASan+UBSan or the model) a verified guard fails exactly at the faulting statement, and on the 72 UB-free runs no verified guard fails (0 unsound, 0 false alarms; the driver requires at least 15% UB-free runs).
- Part D: a module loaded into live Frama-C ([`./diff/diff_probe_upstream.ml`](./diff/diff_probe_upstream.ml)) runs `RteGen.Visit.iter_stmt` and `Alarms.create_predicate` on the 19 statements of [`./diff/probe_cases.c`](./diff/probe_cases.c); 19/19 agree with the extracted upstream model (alarm kinds, `invalid` statuses, the `Z.Overflow` crash) and 6/6 structural signatures of the defects are present.
- Part E: [`./diff/diff_probe_extracted.ml`](./diff/diff_probe_extracted.ml) runs 2,643 checks over all 45 operations (2,598 oracle records replayed, strict-shift / wrap / float-to-int / soundness-and-precision sweeps); 5/5 intentional mutants caught.

## File Index

| File | Content |
| --- | --- |
| [`./rocq/RteTypes.v`](./rocq/RteTypes.v) | C types, kinds and ranges, expressions, alarms, ACSL terms and predicates, flags, undefined behaviors, upstream quirks |
| [`./rocq/RteFloat.v`](./rocq/RteFloat.v) | Exact rationals of IEEE floats, truncation (`zofb_qtrunc`), float-to-int range lemmas, rounding witnesses |
| [`./rocq/RteSem.v`](./rocq/RteSem.v) | Memory, typed values, C99 evaluation with explicit undefined behavior, well-formedness and state invariants |
| [`./rocq/RteAlarms.v`](./rocq/RteAlarms.v) | `create_predicate`, predicate evaluation, exactness theorems |
| [`./rocq/RteGen.v`](./rocq/RteGen.v) | Constant folding, node generators, dispatch (`rte_exp`, `rte_instr`), crash model |
| [`./rocq/RteStmt.v`](./rocq/RteStmt.v) | Statements, annotation, statement semantics, the lowered `&&` example |
| [`./rocq/RteSoundBase.v`](./rocq/RteSoundBase.v), [`./rocq/RteSound.v`](./rocq/RteSound.v), [`./rocq/RteSoundStmt.v`](./rocq/RteSoundStmt.v) | Soundness of the verified generator (expressions, lvalues, instructions, annotated statements) |
| [`./rocq/RteMono.v`](./rocq/RteMono.v) | Flag monotonicity, trivial-alarm subset, invalid left-shift alarms |
| [`./rocq/RteApi.v`](./rocq/RteApi.v) | 45 flat extractable operations |
| [`./rocq/RteCompCertBridge.v`](./rocq/RteCompCertBridge.v) | Bridges to CompCert `Integers`, `Floats`, `Memory`, `Cop`, `Clight`, `ClightBigstep` |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | `WITNESS` catalogue, `refute_buggy_*` / `fixed_*_satisfies_spec` pairs |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for all 80 Theorems, extraction |
| [`./diff/diff_driver.py`](./diff/diff_driver.py), [`./diff/partc_model.ml`](./diff/partc_model.ml) | Differential driver, Part C model runner |
| [`./tests/test_rte_verified.py`](./tests/test_rte_verified.py) | Host QA suite |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base and modeling caveats |

## Confirmed Live Defects (Frama-C `35.0~~dev (Bromine)`)

Every defect has live reproducers and a control (Part B), a live probe case and a structural signature (Part D), and a `refute_buggy_<stem>` / `fixed_<stem>_satisfies_spec` pair in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v). Labels: `bug`, `upstream-filed`, plus `soundness` where marked. Filed upstream as [`pub/frama-c!115`](https://git.frama-c.com/pub/frama-c/-/merge_requests/115) (`#192`-`#194`) and [`pub/frama-c!116`](https://git.frama-c.com/pub/frama-c/-/merge_requests/116) (`#195`-`#197`), indexed in [`pub/frama-c#2836`](https://git.frama-c.com/pub/frama-c/-/work_items/2836). On 2026-12-08, `@blanchard` triaged both MRs as `suggestion` and kept them open for testing without integrating the patches directly, because RTE is being rewritten into the kernel with a different generation mechanism.

| Issue | Defect ID | Class | Upstream location | Live symptom |
| --- | --- | --- | --- | --- |
| [#192](https://github.com/Harvester57/Frama-C-verification/issues/192) | `bug_f2i_typedef_dst` | Soundness | `plugins/rte/src/rte.ml:357-359` | no `float_to_int` alarm on `(int32_t)d`, `(uint8_t)d`, `(myint)d` |
| [#193](https://github.com/Harvester57/Frama-C-verification/issues/193) | `bug_f2i_enum_dst` | Soundness | `plugins/rte/src/visit.ml:318-343` | no `float_to_int` alarm on `(enum E)d` |
| [#194](https://github.com/Harvester57/Frama-C-verification/issues/194) | `bug_f2i_real_arith_pred` | Soundness | `src/kernel/services/ast_data/alarms.ml:591-606` | `a + 64.0f < 2147483648` read on reals; WP proves `(int)(a + 64.0f)` safe for `a = 2147483520.0f` |
| [#195](https://github.com/Harvester57/Frama-C-verification/issues/195) | `bug_zero_length_var_unguarded` | Soundness | `plugins/rte/src/rte.ml:24-53` | `a[i]` on `int a[0]`: only `0 <= i`, no `\valid_read` fallback |
| [#196](https://github.com/Harvester57/Frama-C-verification/issues/196) | `bug_shift_trivial_false_invalid` | Precision | `plugins/rte/src/rte.ml:309-314` | `INT_MAX << 0` reported as a guaranteed RTE (`>=` instead of `>`) |
| [#197](https://github.com/Harvester57/Frama-C-verification/issues/197) | `bug_shift_trivial_zoverflow_crash` | Crash | `plugins/rte/src/rte.ml:309-314`, `src/lib/zarith/z.ml:43` | `1LL << 0x7fffffffffffffffLL`: uncaught `Z.Overflow` |

## Reproducing Offline

```powershell
.\tools\rocq_dev.ps1 init rte -Image rte-rocq:local
```

The 6-gate verification runs `cd rte-verified/rocq && ./verify.sh` inside `rte-rocq:local` (built from [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) with `fval-verified/rocq` staged next to it for shim parity; the differential campaign runs `cd rte-verified/diff && ./run_diff.sh` inside `framac-dropin-src:local`. Both use `docker create --network=none`, `docker cp`, `docker start -a`, `docker cp`, `docker rm -f` (no bind mounts), as automated by the Docker-gated test:

```powershell
$env:FRAMAC_DOCKER_TESTS = "1"; pytest rte-verified/tests -n 0
```
