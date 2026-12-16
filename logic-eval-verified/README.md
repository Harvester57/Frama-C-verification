# `LogicEval_core`: Formally Verified Model of the Eva ACSL Logic Evaluation

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A syntax of logic terms and predicates (integer arithmetic, casts, pointer arithmetic, memory reads, relations, connectives, bounded quantifiers, validity, separation and initialization) with a concrete three-valued evaluator and an abstract evaluator. The abstract evaluator works on a list of cells bound to an integer interval, a list of bases with offset intervals, or uninitialized, and returns a value or a three-valued status.
>
> **Central types:** `term` (inductive type, `14` constructors, [`LogicTypes.v`](./rocq/LogicTypes.v)); `pred` (inductive type, `14` constructors, [`LogicTypes.v`](./rocq/LogicTypes.v)); `aval` (inductive type, `2` constructors, [`MemPredicates.v`](./rocq/MemPredicates.v)); `astate` (definition, [`MemPredicates.v`](./rocq/MemPredicates.v)).
>
> **Limits of the model:**
>
> - Terms have integer constants, bound variables, addresses, memory reads, unary and arithmetic binary operators, pointer addition, casts, base address, offset, block length, conditionals and label shifts; floating-point terms and logic function application are not constructors. (`term` in [`LogicTypes.v`](./rocq/LogicTypes.v))
> - Labels are the current state and the pre-state only. (`label` in [`LogicTypes.v`](./rocq/LogicTypes.v))
> - Set results, subset, comprehensions, alignment, casts from floating-point values and aggregate initialization are separate decision functions outside the term and predicate syntax. ([`UpstreamModels.v`](./rocq/UpstreamModels.v))
> - An abstract state is a list binding a pair of base and offset to an abstract value or to uninitialized. (`astate` in [`MemPredicates.v`](./rocq/MemPredicates.v))
>
> **Operations:** `50` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `14` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `1` class A1, `12` class B, `33` class C; `4` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `2` of the operations that analyses call received the same arguments in every counted call.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-14`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

`LogicEval_core` is a Rocq `9.2` model and verified implementation of the part of Frama-C `34.0~beta` Eva that evaluates ACSL terms and predicates and transfers specifications: `legacy/eval_terms.ml` (2,924 lines), `legacy/eval_annots.ml` (244), `legacy/logic_inout.ml` (336), `engine/transfer_logic.ml` (619) and `engine/transfer_specification.ml` (628) under `frama-c-eva/core/`. The model is composed read-only over `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified`, and bridged to upstream CompCert `3.18` with no mirror of any CompCert definition.

The proof and differential figures below come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (written by [`./rocq/verify.sh`](./rocq/verify.sh)) and [`./diff/diff_report.json`](./diff/diff_report.json) (written by [`./diff/run_diff.sh`](./diff/run_diff.sh)); [`./tests/test_logic_eval_verified.py`](./tests/test_logic_eval_verified.py) checks the headline figures against both reports.

The live bug hunt confirmed 13 live defects of Frama-C `34.0~beta`: 11 soundness defects and 2 analyzer crashes. Each has a GitHub issue, a closed refutation of its upstream code path, a verified counterpart, and a live reproducer (see [Frama-C `34.0~beta` Findings](#frama-c-340beta-findings)).

---

## File Index

| File | Role |
| :--- | :--- |
| [`./rocq/LogicTypes.v`](./rocq/LogicTypes.v) | Syntax of the ACSL fragment (`term`, `pred`), logic types (`etype`), concrete values and memories, logic labels, the concrete semantics `ceval` / `peval` (three-valued), `\valid` on ranges (`c_valid`), `\separated` (`c_separated`) |
| [`./rocq/MemPredicates.v`](./rocq/MemPredicates.v) | Statuses `STrue` / `SFalse` / `SUnknown` and their soundness relation, abstract values and states, abstract `\valid`, `\valid_read`, `\separated`, `\initialized` with their soundness theorems |
| [`./rocq/EvalTerms.v`](./rocq/EvalTerms.v) | Abstract evaluation of terms and predicates (`aeval`, `apred`), parameterized by one flag that selects the upstream treatment of `~`; soundness theorems `aeval_sound`, `apred_sound` |
| [`./rocq/SpecTransfer.v`](./rocq/SpecTransfer.v) | Backward reduction by a predicate (`reduce`), `assert` / `check` / `admit` transfer, `assigns` zones, call transfer for `requires` / `assumes` / `ensures` / `assigns`, `complete` and `disjoint behaviors` |
| [`./rocq/UpstreamModels.v`](./rocq/UpstreamModels.v) | Local decisions of the upstream evaluator that sit outside the fragment (set results, `\subset`, comprehensions, alignment, casts to `_Bool` and from floating point, aggregates, the label and const shortcut of `\valid`, behavior clauses): verified operation, soundness theorem, and `_upstream` transcription |
| [`./rocq/LogicEvalApi.v`](./rocq/LogicEvalApi.v) | Non-dependent `LOGIC_EVAL_CORE` API (64 exported `api_*` values) and 30 API-level theorems |
| [`./rocq/LogicCompCertBridge.v`](./rocq/LogicCompCertBridge.v) | Direct bridge to upstream CompCert `3.18` (`Integers`, `Values`, `Memory`, `Ctypes`, `Cop`, `Clight`, `ClightBigstep`) |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 13 catalogued negative witnesses (44 theorems), all confirmed live |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for every theorem (151 of 151), OCaml extraction directives |
| [`./rocq/extracted/logic_eval_core_rocq.ml`](./rocq/extracted/logic_eval_core_rocq.ml), [`./rocq/extracted/logic_eval_core_rocq.mli`](./rocq/extracted/logic_eval_core_rocq.mli) | Committed extraction (3,225 and 778 lines) |
| [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) | Zarith shim, byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml). No floating-point operation is extracted, so the float shims are not copied |
| [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json) | Six-gate offline verification and its report |
| [`./diff/c99_logic_eval_oracle.c`](./diff/c99_logic_eval_oracle.c) | C99 oracle: 6728 oracle lines, including 400 validity and 400 separation facts executed in real C |
| [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json) | Live differential probe (Parts A to E) and its report |
| [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) | Image `logic-eval-rocq:local` (layers before `LABEL` byte-identical to `Model_core`) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base audit |
| [`../docs/PLAN_LOGIC_EVAL_VERIFIED.md`](../docs/PLAN_LOGIC_EVAL_VERIFIED.md) | Architecture and verification plan (completed) |

There are 9 `.v` files: 8 proof files and `Extract.v`, 4789 lines in total, each under 800 lines.

---

## Scope: 64 Exported Operations

[`./rocq/LogicEvalApi.v`](./rocq/LogicEvalApi.v) exports 64 operations, all listed in [`./rocq/Extract.v`](./rocq/Extract.v) and present in [`./rocq/extracted/logic_eval_core_rocq.mli`](./rocq/extracted/logic_eval_core_rocq.mli):

| Group | Content |
| :--- | :--- |
| Intervals, values, states | `api_itv_{single,range,mem,bounds}`, `api_aval_{int,ptr}`, `api_cell_{val,uninit}`, `api_state_{empty,set,find}` |
| Environments | `api_base_{valid,invalid}`, `api_env_{make,here}`, `api_cenv_make` |
| Evaluation | `api_etype`, `api_eval_{term,pred}`, `api_concrete_{term,pred}` |
| Memory predicates | `api_valid`, `api_separated`, `api_initialized`, `api_concrete_{valid,separated}` |
| Reduction and specifications | `api_reduce`, `api_annot`, `api_locs_zone`, `api_in_zone`, `api_call`, `api_complete`, `api_disjoint` |
| Local decisions | `api_reduce_nexists`, `api_reduce_aligned`, `api_set_make`, `api_subset`, `api_comprehension`, `api_set_separated`, `api_reduce_not_initialized`, `api_cast_bool`, `api_int_only_res_type`, `api_block_length_etype`, `api_cast_f2i`, `api_narrow_by_real`, `api_num_add_int`, `api_valid_const`, `api_valid_at`, `api_behavior_clause`, `api_bottom_to_option` |
| Upstream models (differential only) | `api_eval_term_upstream`, `api_eval_pred_upstream`, `api_reduce_nexists_upstream`, `api_reduce_aligned_upstream`, `api_subset_upstream`, `api_comprehension_upstream`, `api_reduce_not_initialized_upstream`, `api_cast_bool_upstream`, `api_block_length_etype_upstream`, `api_cast_f2i_upstream`, `api_narrow_by_real_upstream`, `api_valid_const_upstream`, `api_valid_at_upstream`, `api_behavior_clause_upstream` |

The 14 `_upstream` values transcribe the upstream code paths, exported so Part E of [`./diff/diff_probe.ml`](./diff/diff_probe.ml) can compare them side by side against the verified operations. They carry no soundness theorem and are formally refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v).

---

## Semantics and Design Decisions

- **A deep-embedded fragment.** Terms are integer constants, logic variables bound by quantifiers, addresses, loads, `-` / `~` / `!`, `+ - * / %`, pointer shifts, casts to C integer types, logic coercions, `\base_addr`, `\offset`, `\block_length`, conditionals and `\at`. Predicates are relations, the propositional connectives, bounded `\forall` / `\exists`, `\valid` and `\valid_read` on ranges, `\separated`, `\initialized` and `\at`. The labels are `Here` and `Pre` (`\old`).
- **Concrete side.** `ceval` and `peval` return an option: `None` is an undefined term (division by zero, a load outside the memory, a comparison of pointers into two blocks). Arithmetic is on mathematical integers; `/` and `%` truncate as in C99; `~` is `-x - 1` whatever the C type of the operand; a cast to a C integer type wraps.
- **Abstract side.** An abstract value is an `IvalVerified` interval with congruence, or a list of bases with offset intervals. The evaluator answers `STrue`, `SFalse` or `SUnknown`; `status_sound` says that `STrue` and `SFalse` are only given for predicates that are defined and have that truth value.
- **Empty ranges.** `\valid(p + (l .. h))` with `h < l` is true and such a range is separated from everything, on both sides of the model (`valid_empty_range`).
- **Reduction never drops the concrete state.** `reduce A pos p` returns an abstract environment that still contains every concrete environment of `A` in which `p` has truth value `pos` (`reduce_sound`). A `check` never reduces (`annot_check_keeps_state`); an `assert` and an `admit` do.
- **Contracts.** `call_transfer` reduces by the `requires`, forgets the cells of the `assigns` zone, and reduces by each behavior according to the status of its `assumes`: reduction by the `ensures` only when the `assumes` is known to hold, no reduction when it is unknown.
- **One flag for the upstream evaluator.** `aeval` and `apred` take a boolean; `true` selects the upstream treatment of `~` on an unsigned operand type. The soundness theorems are stated for `false`; `refute_bnot_unsigned_etype` refutes `true`.

---

## What the Theorems Claim (and Do Not Claim)

**Claimed.**

- Soundness of the abstract evaluation of every term and predicate of the fragment against the concrete semantics (`aeval_sound`, `apred_sound`, `apred_true_holds`, `apred_false_fails`), and of each memory predicate taken alone (`a_valid_sound`, `a_separated_sound`, `a_initialized_sound`).
- Soundness of the backward reduction (`reduce_sound`, `reduce_bottom_sound`), of annotations (`annot_status_sound`, `annot_transfer_sound`, `annot_check_keeps_state`), of `assigns` zones (`locs_zone_sound`, `havoc_sound`), of the call transfer (`call_transfer_sound`, `call_requires_status_sound`), and of the `complete` / `disjoint behaviors` statuses.
- Soundness of each verified local decision of [`./rocq/UpstreamModels.v`](./rocq/UpstreamModels.v) against its own specification, and a closed refutation of the same specification for the upstream transcription ([`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v)).
- On the CompCert `3.18` side ([`./rocq/LogicCompCertBridge.v`](./rocq/LogicCompCertBridge.v)): a true `\valid` gives `Mem.range_perm` and a successful `Mem.store`; a true `\valid_read` and `\initialized` give a `Mem.load` that returns the modelled value; `\separated` gives the store/load frame; `\offset` and `\base_addr` agree with `Ptrofs` offsets and a valid range fits in `\block_length`; casts and `+ - * ~` agree with `Integers.Int` (wrapping stated explicitly); annotation transfer is sound on the memory view of the final state of an execution (`bridge_annot_after_stmt`; this is the model-level theorem restated on a CompCert memory, and its proof does not use the execution premise); a Clight statement that satisfies a contract is over-approximated by `call_transfer` (`bridge_contract_transfer`), instantiated on the statement `*p = 7` (`bridge_example_store_transfer`).

**Not claimed.**

- Nothing is proved directly about Frama-C's OCaml implementation; agreement with live Frama-C is tested differentially. The `_upstream` definitions are hand-written transcriptions of one decision each, not the upstream code.
- No completeness and no precision result: `SUnknown` is always sound.
- The fragment has no floating-point or real term, no `\dangling`, no bit-field, no garbled mix, no weak or dynamically allocated base, no `allocates` / `frees` clause, and no functional `\from` dependency (only the assigned zone). The defects found in those areas are modelled as local decisions in [`./rocq/UpstreamModels.v`](./rocq/UpstreamModels.v), not inside the evaluator.
- The CompCert bridge views a memory as aligned 32-bit integer cells of the blocks that exist at a given point (`mem_view`), under the hypothesis `match_validity` that relates the model's base validity to CompCert permissions. It covers terminating big-step executions only.
- **Axioms.** 143 closed under the global context: every theorem outside the bridge is closed. In the bridge, 4 theorems use the 4 standard `Stdlib.Reals` axioms that the CompCert memory model brings in, and 4 more also use the two CompCert `Events` parameters. There is no custom axiom.

---

## Summary of Verified Results

| Item | Value |
| :--- | :--- |
| Rocq sources | 9 files, 4789 lines |
| Proved statements | 151 theorems and 69 lemmas, 0 `Admitted` |
| Axiom audit | `Print Assumptions` on 151 of 151 theorems: 143 closed under the global context, 4 `Stdlib.Reals` only, 4 `Stdlib.Reals` and CompCert `Events` parameters (all 8 in the bridge), 0 custom axioms |
| Extraction | 64 operations, byte-identical to the committed files, 0 `Obj.magic`, 0 `assert false`, 0 `==`, 0 mutable references |
| Negative witnesses | 13, each with `refute_<stem>` and `fixed_<stem>_satisfies_spec`, all confirmed live |
| C99 oracle | 6728 oracle lines, `gcc` and `clang` at `-O2` and `-O0` byte-identical, ASan/UBSan clean |
| Live reproducers | 13 live defects reproduced on Frama-C `34.0~beta`, 13 of 13; each reproducer also runs under `gcc`, `clang` and ASan/UBSan |
| Seeded snippets | 60 snippets, 240 ACSL checks, analyzed twice (default and `-eva-precision 5`): 0 unsound, 240 of 240 proved valid in both runs |
| Installed `Ival` | 10 direct checks, and 2400 comparisons of the extracted interval operations with the installed ones, 0 mismatches |
| Extracted core replay | 7828 concrete checks, 4128 abstract term checks, 5600 status checks, 1800 reduction checks, 0 failures; the upstream `~` is caught on 300 of 300 lines and a wrong-polarity reduction on 1506 of 1800 |
| Verification gates | 6 of 6 |

---

## Frama-C `34.0~beta` Findings

All 13 defects were confirmed on the installed `34.0~beta` (image `framac-analysis:latest`, `frama-c -eva`). Following the repository rules, each one is tracked by a GitHub issue and no upstream bug report is created in this repository. Nothing has been filed upstream.

| Stem | Class | Upstream lines | Observed on live Frama-C | Issue |
| :--- | :--- | :--- | :--- | :--- |
| `bnot_unsigned_etype` | Soundness | `eval_terms.ml:1115-1123,1191-1199,524-534` | `~(u + 0) < 0` with `u` unsigned gets status invalid and stops the propagation | [#82](https://github.com/Harvester57/Frama-C-verification/issues/82) |
| `nexists_positive_reduce` | Soundness | `eval_terms.ml:2388-2397` | after `assert !(\exists integer i; x == 1)`, the true `check x == 0` is invalid | [#83](https://github.com/Harvester57/Frama-C-verification/issues/83) |
| `not_aligned_reduce` | Soundness | `eval_terms.ml:2331-2347` | after `assert !\aligned(p, 4)`, only the aligned address is kept | [#84](https://github.com/Harvester57/Frama-C-verification/issues/84) |
| `subset_maybe_empty` | Soundness | `eval_terms.ml:2772-2788,1129-1176` | two true `\subset` checks on a possibly empty range are invalid | [#85](https://github.com/Harvester57/Frama-C-verification/issues/85) |
| `not_initialized_aggregate` | Soundness | `eval_terms.ml:2357-2377`, `eval_op.ml:70-117` | after `assert !\initialized(&s)` on a half-initialized struct, the function is non-terminating | [#86](https://github.com/Harvester57/Frama-C-verification/issues/86) |
| `bool_cast_noop` | Soundness | `eval_terms.ml:1178-1189,548-563,567-591` | `(_Bool)c == 1` with `c == 2` is invalid | [#87](https://github.com/Harvester57/Frama-C-verification/issues/87) |
| `block_length_etype_crash` | Crash | `eval_terms.ml:1322,524-534`, `cvalue_forward.ml:483-492` | `\block_length(p) % sizeof(int)` aborts the analyzer | [#88](https://github.com/Harvester57/Frama-C-verification/issues/88) |
| `float_to_int_cast_range` | Soundness | `eval_terms.ml:777-799` | `(int)d >= 0` with `d` in `[0 .. 3e9]` is valid, with no alarm | [#89](https://github.com/Harvester57/Frama-C-verification/issues/89) |
| `integer_var_real_narrow_crash` | Crash | `eval_terms.ml:1881-1883,2124-2129` | `\forall integer i; i == 0.5 ==> i + 1 > 0` aborts the analyzer in `ival.ml` | [#90](https://github.com/Harvester57/Frama-C-verification/issues/90) |
| `valid_const_empty` | Soundness | `eval_terms.ml:2509-2512` | `\valid(p + (1 .. 0))` with `p` a pointer to const is invalid | [#91](https://github.com/Harvester57/Frama-C-verification/issues/91) |
| `valid_label_ignored` | Soundness | `eval_terms.ml:2498-2501,2319-2326` | `\valid{L}(&y)` is valid although `y` is not in scope at `L` | [#92](https://github.com/Harvester57/Frama-C-verification/issues/92) |
| `inactive_behavior_invalid` | Soundness | `transfer_logic.ml:398-402,417-445,450-499` | the postcondition of a behavior that is never active is invalid | [#125](https://github.com/Harvester57/Frama-C-verification/issues/125) (filed as [#93](https://github.com/Harvester57/Frama-C-verification/issues/93), closed as its duplicate) |
| `comprehension_under_separated` | Soundness | `eval_terms.ml:1350-1357,2660-2695` | `\separated` of an empty set comprehension is invalid | [#94](https://github.com/Harvester57/Frama-C-verification/issues/94) |

For each stem, [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) proves `refute_<stem>` (the upstream transcription does not satisfy the specification) and `fixed_<stem>_satisfies_spec` (the verified operation does); [`./diff/diff_report.json`](./diff/diff_report.json) holds the entry `live_<stem>` with the log evidence, and Part E replays both operations on the extracted code.

One lead is not filed: `1.0 / d != 0.5` with `d == 0.0` is reported valid. Whether that is a defect depends on the ACSL reading of a real division by zero, which this stage does not model.

---

## Reproducible Commands (Windows PowerShell)

Run from the repository root. Docker runs offline; nothing is bind-mounted.

```powershell
# 1. Build the proof image (one time)
docker build -t logic-eval-rocq:local -f logic-eval-verified/docker/Dockerfile.rocq logic-eval-verified/docker

# 2. Replay the proofs offline: stage the domain next to its five sibling theories
$stage = Join-Path $env:TEMP "logic-eval-stage"
Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
New-Item -ItemType Directory -Force $stage | Out-Null
Copy-Item -Recurse logic-eval-verified (Join-Path $stage "logic-eval-verified")
foreach ($d in "ival-verified", "fval-verified", "offsetmap-verified", "cvalue-verified", "model-verified") {
  New-Item -ItemType Directory -Force (Join-Path $stage $d) | Out-Null
  Copy-Item -Recurse (Join-Path $d "rocq") (Join-Path $stage "$d/rocq")
}
$cid = docker create --network=none --entrypoint bash logic-eval-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/logic-eval-verified/rocq && bash verify.sh"
try {
  docker cp "$stage/." "${cid}:/tmp/src"
  docker start -a $cid
  docker cp "${cid}:/tmp/work/logic-eval-verified/rocq/rocq_report.json" logic-eval-verified/rocq/rocq_report.json
} finally {
  docker rm -f $cid | Out-Null
}

# 3. Live differential probe against Frama-C 34.0~beta
$cid = docker create --network=none --entrypoint bash framac-analysis:latest -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/diff && bash run_diff.sh"
try {
  docker cp "logic-eval-verified/." "${cid}:/tmp/src"
  docker start -a $cid
  docker cp "${cid}:/tmp/work/diff/diff_report.json" logic-eval-verified/diff/diff_report.json
} finally {
  docker rm -f $cid | Out-Null
}

# 4. Host tests and linters (the root pyproject.toml does not list this stage: name the path)
$env:PYTHONIOENCODING="utf-8"
python -m pytest logic-eval-verified/tests -n auto
python -m ruff check logic-eval-verified/tests
python -m ruff format --check logic-eval-verified/tests
python -m mypy logic-eval-verified/tests

# 5. Offline proof replay and live differential probe through the test suite
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest logic-eval-verified/tests -m integration
```

Gate 6 of `verify.sh` reads `../diff/diff_report.json`: run step 3 before step 2 when the reproducers change. For proof iteration, `.\tools\rocq_dev.ps1 check logic-eval <File.v>` compiles one file in a warm offline container.

---

## Limitations

- The verified evaluator covers the fragment listed above. Floating-point and real terms, `\dangling`, bit-fields, garbled mixes, weak and dynamic bases, `allocates` / `frees` and functional `\from` dependencies are outside it.
- The upstream transcriptions are short and local. Their faithfulness rests on reading the cited upstream lines and on the live reproducers, not on a proof about the OCaml code.
- The seeded snippets found no defect beyond the 13 catalogued ones. They exercise integer arithmetic, casts, relations, `\valid` and `\separated` on small value sets, where Eva is precise.
- The stage is not listed in the root `pyproject.toml` or the root `README.md`: the branch does not edit files outside `logic-eval-verified/` and the plan document.
