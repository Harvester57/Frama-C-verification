# Verification Plan: `Rte_core` (`rte-verified/`)

## 1. Objective

Formally verify the Frama-C RTE plug-in and the kernel's `Alarms` predicates against upstream CompCert `3.18` (`Integers`, `Floats`, `Values`, `Memdata`, `Memory`, `Cop`, `Clight`, `ClightBigstep`) on unified Track B (`Rocq 9.2.0`, `Flocq 4.2.2`, `CompCert 3.18`, `OCaml 5.5.2`, `Zarith 1.14`), extract it to OCaml, and run a live differential, C99 oracle and bug-hunting campaign against Frama-C `35.0~~dev (Bromine)`:

1. Alarm generators (`plugins/rte/src/rte.ml`): array indices, lvalue validity, arithmetic overflow, division, shifts, downcasts, float-to-int conversion, special floats, pointer values and alignment, `_Bool` values, with the trivial-alarm tests and their `invalid` status.
2. Dispatch and flags (`plugins/rte/src/visit.ml`, `plugins/rte/src/flags.ml`).
3. Predicates (`src/kernel/services/ast_data/alarms.ml`, `create_predicate`).
4. Soundness (every guarded undefined behavior is excluded when the alarms hold), exactness (no false alarm), flag monotonicity, and the trivial-alarm elision.

## 2. Module Decomposition

All modules under [`../rte-verified/rocq/`](../rte-verified/rocq/) stay below 1,250 lines:

1. `RteTypes.v`: C types and ranges, expressions, alarms, ACSL predicates, flags, undefined behaviors, upstream quirks.
2. `RteFloat.v`: exact rationals of IEEE floats and float-to-int range lemmas.
3. `RteSem.v`: block memory, typed values, C99 evaluation with explicit undefined behavior, well-formedness and state invariants.
4. `RteAlarms.v`: `create_predicate`, predicate evaluation and exactness theorems.
5. `RteGen.v`: constant folding, node generators, dispatch, crash model.
6. `RteStmt.v`: statements, annotation, statement semantics.
7. `RteSoundBase.v`, `RteSound.v`, `RteSoundStmt.v`: soundness of the verified generator.
8. `RteMono.v`: flag monotonicity, trivial-alarm subset, invalid left-shift alarms.
9. `RteApi.v`: 45 flat extractable operations (35 verified + 10 `_upstream`).
10. `RteCompCertBridge.v`: direct CompCert bridge with `ClightBigstep` worked examples.
11. `NegativeWitnesses.v`: `WITNESS` catalogue with paired refutations.
12. `Extract.v`: assumption audit of every Theorem and extraction.

## 3. Live Defects Refuted and Reproduced

Confirmed defects (GitHub issues on `Harvester57/Frama-C-verification`, labels `bug`, `upstream-pending`, and `soundness` where marked), all observed on Frama-C `35.0~~dev (Bromine)` (git `438c6df2c`):

1. `bug_f2i_typedef_dst` (#192, soundness): no `float_to_int` alarm when the destination is a typedef of an integer type (`plugins/rte/src/rte.ml:357-359`).
2. `bug_f2i_enum_dst` (#193, soundness): no `float_to_int` alarm on a cast to an enum type (`plugins/rte/src/visit.ml:318-343`).
3. `bug_f2i_real_arith_pred` (#194, soundness): the float-to-int predicate reads float arithmetic on reals, so WP proves an overflowing conversion safe (`src/kernel/services/ast_data/alarms.ml:591-606`).
4. `bug_zero_length_var_unguarded` (#195, soundness): an access to a zero-length array variable gets only the lower-bound alarm (`plugins/rte/src/rte.ml:24-53`).
5. `bug_shift_trivial_false_invalid` (#196): `INT_MAX << 0` is reported as a guaranteed runtime error (`plugins/rte/src/rte.ml:309-314`).
6. `bug_shift_trivial_zoverflow_crash` (#197): a huge constant shift count raises an uncaught `Z.Overflow` (`plugins/rte/src/rte.ml:309-314`, `src/lib/zarith/z.ml:43`).

Nothing was filed upstream; packaging follows the owner's decision.

## 4. Verification Gates

- [`../rte-verified/rocq/verify.sh`](../rte-verified/rocq/verify.sh): `source_hygiene`, `clean_build`, `assumption_audit`, `extraction_hygiene`, `ocaml_compile_and_smoke`, `negative_witnesses_and_report` (every `bug` witness must be `confirmed_live` in the differential report).
- [`../rte-verified/diff/run_diff.sh`](../rte-verified/diff/run_diff.sh): Parts A (C99 oracle), B (live reproducers and controls, with WP for #194 and gcc ASan+UBSan), C (seeded programs, live versus models versus sanitizers), D (module loaded into live Frama-C running `RteGen.Visit.iter_stmt` and `Alarms.create_predicate`), E (extracted harness with sweeps and mutants).
- [`../rte-verified/tests/test_rte_verified.py`](../rte-verified/tests/test_rte_verified.py): host checks of both reports, hygiene, shim and Dockerfile parity, witness catalogue, Markdown, and a Docker-gated offline replay.

All gates follow [`../AGENTS.md`](../AGENTS.md): offline containers without bind mounts, zero `Admitted`, zero custom axioms, byte-identical shims, LF line endings, explicit relative links, no emojis.

## 5. Shipped Results and Plan Deviations

- Rocq (`6/6` gates): 14 files, 6,036 lines, 266 proved statements (74 Theorems + 192 Lemmas), 0 `Admitted`; assumption classes 19 closed, 51 Stdlib.Reals only, 4 Stdlib.Reals + CompCert `Events` (bridge only), 0 unexpected. Metrics in [`../rte-verified/rocq/rocq_report.json`](../rte-verified/rocq/rocq_report.json).
- Differential (`5/5` parts): Part A 2,609 oracle lines; Part B 8/8 reproducers, 6/6 controls; Part C 40 programs, 1,000 statements, 320 runs (248 with undefined behavior, 72 UB-free), 0 unsound, 0 false alarms; Part D 19/19 probe cases, 6/6 structural signatures; Part E 2,643 checks, 5/5 mutants caught. Metrics in [`../rte-verified/diff/diff_report.json`](../rte-verified/diff/diff_report.json).
- Deviation, upstream version: the brief names `framac-analysis:latest`, which is absent on this host; the only local Frama-C image, `framac-dropin-src:local`, is `35.0~~dev (Bromine)` (git `438c6df2c`, 2026-12-04). All defects were observed on that version only.
- Deviation, sanitizers: clang's ASan/UBSan runtimes are missing in the image; gcc ASan+UBSan is the sanitizer ground truth. Part C falls back to the model's first undefined behavior when ASan misses a block overflow that lands in another object (0 such runs in the shipped report).
- Deviation, scope: `invalid_implies_false` covers the left-shift overflow test only; Eva-based alarm removal is not modeled; the `ClightBigstep` part consists of worked examples, not a general simulation. Details in [`../rte-verified/TCB_AUDIT.md`](../rte-verified/TCB_AUDIT.md).
