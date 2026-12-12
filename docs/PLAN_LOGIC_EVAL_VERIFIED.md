# Architecture & Verification Plan: Formally Verified `LogicEval_core` (`logic-eval-verified/`)

> **Status: COMPLETED (Shipped in [`../logic-eval-verified/`](../logic-eval-verified/README.md))**
>
> Isolated on branch `claude/logic-eval-verified` in worktree `../Frama-C-Verification-logic-eval`, cut from `main`. No existing `*-verified/` directory, root `README.md` or root `pyproject.toml` is modified.

---

## 0. Goal

Build a formally verified stage for the ACSL logic evaluation and specification transfer of Frama-C `34.0~beta` Eva (`frama-c-eva/core/`):

- `legacy/eval_terms.ml` (2,924 lines): evaluation of terms, predicates, lvalues and ranges, memory predicates, logic labels, backward reduction by a predicate;
- `legacy/eval_annots.ml` (244) and `legacy/logic_inout.ml` (336): statuses of annotations, zones of `assigns` clauses;
- `engine/transfer_logic.ml` (619) and `engine/transfer_specification.ml` (628): `requires`, `assumes`, behaviors, `ensures`, `assigns`, and `check` against `assert`.

The stage has two outputs: a verified model with a bridge to upstream CompCert `3.18`, and a hunt for live soundness defects and crashes in the installed analyzer, each tracked by a GitHub issue.

---

## 1. Architecture (`logic-eval-verified/`)

### 1.1 Design Decisions ([`../logic-eval-verified/rocq/LogicTypes.v`](../logic-eval-verified/rocq/LogicTypes.v))

- **Deep embedding of a fragment.** Integer and pointer terms, relations, connectives, bounded quantifiers, `\valid` / `\valid_read` on ranges, `\separated`, `\initialized`, `\base_addr`, `\offset`, `\block_length`, casts to C integer types, logic coercions, and the labels `Here` and `Pre`.
- **Three-valued concrete semantics.** `ceval` and `peval` return an option; an undefined term makes the predicates that use it undefined, and a status is sound when `STrue` and `SFalse` are given only for defined predicates with that value.
- **Abstract values from the sibling stages.** Integer values are `IvalVerified` intervals with congruence; pointers are lists of bases with offset intervals; base validity comes from `ModelVerified`.
- **Upstream code paths as data.** The upstream treatment of `~` is one flag of the evaluator. Decisions of upstream that sit outside the fragment are isolated as local functions in [`../logic-eval-verified/rocq/UpstreamModels.v`](../logic-eval-verified/rocq/UpstreamModels.v), each next to its verified counterpart and its specification.

### 1.2 Modular Proof Stack

| File | Content |
| :--- | :--- |
| [`../logic-eval-verified/rocq/LogicTypes.v`](../logic-eval-verified/rocq/LogicTypes.v) | Syntax and concrete semantics |
| [`../logic-eval-verified/rocq/MemPredicates.v`](../logic-eval-verified/rocq/MemPredicates.v) | Statuses, abstract states, memory predicates |
| [`../logic-eval-verified/rocq/EvalTerms.v`](../logic-eval-verified/rocq/EvalTerms.v) | Abstract evaluator and its soundness |
| [`../logic-eval-verified/rocq/SpecTransfer.v`](../logic-eval-verified/rocq/SpecTransfer.v) | Reduction, annotations, contracts, behaviors |
| [`../logic-eval-verified/rocq/UpstreamModels.v`](../logic-eval-verified/rocq/UpstreamModels.v) | Local decisions, verified and upstream |
| [`../logic-eval-verified/rocq/LogicEvalApi.v`](../logic-eval-verified/rocq/LogicEvalApi.v) | Extracted API |
| [`../logic-eval-verified/rocq/LogicCompCertBridge.v`](../logic-eval-verified/rocq/LogicCompCertBridge.v) | CompCert `3.18` bridge |
| [`../logic-eval-verified/rocq/NegativeWitnesses.v`](../logic-eval-verified/rocq/NegativeWitnesses.v) | Refutations and fixed-specification theorems |
| [`../logic-eval-verified/rocq/Extract.v`](../logic-eval-verified/rocq/Extract.v) | Axiom audit and extraction |

Theory `LogicEvalVerified` composes read-only over `Stdlib`, `Flocq`, `compcert`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified`. `EngineVerified` was not needed.

### 1.3 Bug-Hunting Targets and Outcome

The upstream sources were read inside `framac-analysis:latest` (offline), candidates were written as small C programs, and each candidate was run on the installed analyzer before being catalogued.

| Target | Outcome |
| :--- | :--- |
| Memory predicates on empty ranges, const pointers, labels, aggregates | `valid_const_empty`, `valid_label_ignored`, `not_initialized_aggregate`, `not_aligned_reduce` |
| Mathematical integers against C types, casts, floats | `bnot_unsigned_etype`, `bool_cast_noop`, `float_to_int_cast_range`, `block_length_etype_crash`, `integer_var_real_narrow_crash` |
| Backward reduction dropping reachable states | `nexists_positive_reduce`, `not_aligned_reduce`, `not_initialized_aggregate` |
| Sets and `\separated` | `subset_maybe_empty`, `comprehension_under_separated` |
| Behaviors with unknown `assumes` | `inactive_behavior_invalid` |

13 live defects were confirmed: 11 soundness defects and 2 crashes. They are tracked by issues 82 to 94 of `Harvester57/Frama-C-verification`, listed with links in [`../logic-eval-verified/README.md`](../logic-eval-verified/README.md#frama-c-340beta-findings). Nothing was filed upstream. The hunt confirmed no defect in `check` against `assert` reduction, in `complete` / `disjoint behaviors`, in `assigns \nothing`, or in `\old` and `\result`; that is not evidence of their absence.

---

## 2. Execution

1. Worktree and branch from `main`; image `logic-eval-rocq:local` from a Dockerfile whose layers before `LABEL` are byte-identical to the one of `model-verified`.
2. Audit of the five upstream files and live confirmation of the candidates; one GitHub issue per confirmed defect, opened at confirmation time after a duplicate search.
3. Rocq development with `.\tools\rocq_dev.ps1` in a warm offline container, with a timeout on every compilation.
4. Extraction, then the differential suite on live Frama-C, then the six gates of `verify.sh`.
5. Documentation and host tests.

Every Docker run is offline (`--network=none`) and uses `docker create`, `docker cp`, `docker start -a`, `docker cp`, `docker rm -f`; nothing is bind-mounted.

---

## 3. Final Shipped Results

| Item | Value |
| :--- | :--- |
| Rocq sources | 9 files, 4789 lines, the largest has 767 lines |
| Proved statements | 151 theorems and 69 lemmas, 0 `Admitted` |
| Axiom audit | 143 closed under the global context, 4 with the `Stdlib.Reals` axioms, 4 with those and the CompCert `Events` parameters; the 8 that are not closed are in the bridge; 0 custom axioms |
| Extraction | 64 operations, byte-identical to the committed files, no `Obj.magic`, `assert false`, `==` or mutable reference |
| Negative witnesses | 13, each with a refutation and a fixed-specification theorem |
| Verification | 6 of 6 gates of [`../logic-eval-verified/rocq/verify.sh`](../logic-eval-verified/rocq/verify.sh) |
| C99 oracle | 6728 oracle lines, four compiler configurations byte-identical, ASan/UBSan clean |
| Live reproducers | 13 live defects, 13 reproduced on Frama-C `34.0~beta` |
| Snippets | 60 snippets, 240 checks, two analysis configurations, 0 unsound |
| Installed `Ival` | 10 direct checks, 2400 comparisons with the extracted operations, 0 mismatches |
| Extracted core replay | 7828 concrete checks, 4128 abstract term checks, 5600 status checks, 1800 reduction checks, 0 failures, 2 mutants caught, 13 witness replays |
| Host tests | [`../logic-eval-verified/tests/test_logic_eval_verified.py`](../logic-eval-verified/tests/test_logic_eval_verified.py): `pytest`, `ruff check`, `ruff format --check` and `mypy` pass |

Catalogued stems: `bnot_unsigned_etype`, `nexists_positive_reduce`, `not_aligned_reduce`, `subset_maybe_empty`, `not_initialized_aggregate`, `bool_cast_noop`, `block_length_etype_crash`, `float_to_int_cast_range`, `integer_var_real_narrow_crash`, `valid_const_empty`, `valid_label_ignored`, `inactive_behavior_invalid`, `comprehension_under_separated`.

---

## 4. Deviations from the Initial Plan

- **Floats are not extracted.** The model has no floating-point or real term, so only `zarith_shim.ml` is copied from `fval-verified`; `float_shim.ml` and `float_shim_stubs.c` are absent. The two defects that involve floats are modelled on integer intervals (the truncated values) and on a two-constructor number type.
- **One more module than the suggested list.** `UpstreamModels.v` was added between `SpecTransfer.v` and `LogicEvalApi.v` to hold the local decisions and their upstream transcriptions.
- **Fragment narrower than the upstream evaluator.** `\dangling`, bit-fields, zero-size objects, `Base.null`, garbled mixes, weak and dynamic bases, `allocates` / `frees`, shifts, and the functional part of `\from` are not in the verified evaluator. The live hunt did look at these areas; the defects it found there are modelled as local decisions.
- **CompCert bridge on integer cells.** The bridge reads a CompCert memory as aligned 32-bit integer cells and takes the agreement between the model's base validity and CompCert permissions as a hypothesis (`match_validity`). Contract transfer is proved for any statement that satisfies its contract and instantiated on one Clight statement; `Floats` is not used.
- **Part D calls `Ival`, not `Eval_terms`.** The installed logic evaluator cannot be called without a full analysis state, so the direct checks target the interval library it is built on.
- **Gate 6 is stricter than in the sibling stages.** It fails, instead of printing a note, when a `bug` entry is not confirmed by the differential report.
- **One lead is not filed.** `1.0 / d != 0.5` with `d == 0.0` is reported valid; whether this is a defect depends on the ACSL reading of a real division by zero.
- **Root files untouched.** The stage is not registered in the root `pyproject.toml` or `README.md`; tests and linters are run by naming the path.
