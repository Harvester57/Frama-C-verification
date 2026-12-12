# Architecture & Verification Plan: Formally Verified `LogicEvalExt_core` (`logic-eval-ext-verified/`)

> **Status: COMPLETED (Shipped in [`../logic-eval-ext-verified/`](../logic-eval-ext-verified/README.md))**
>
> Isolated on branch `feat/logic-eval-ext-verified` in worktree `../Frama-C-Verification-logic-eval-ext`, cut from `main`. No existing `*-verified/` directory, root `README.md` or root `pyproject.toml` is modified.

---

## 0. Goal

Extend [`../logic-eval-verified/`](../logic-eval-verified/README.md) to the parts of the Frama-C `34.0~beta` Eva logic evaluation that it leaves out, without duplicating issues 82 to 94:

- `legacy/eval_terms.ml`: floating-point and real terms, `\dangling`, `\allocable`, `\freeable`, `\fresh`, `\initialized` on bit-fields, unions and indeterminate memory, `\at` with every label, extremum quantifiers;
- `legacy/eval_op.ml`: the under-approximation of reads, `wrap_size_t`;
- `legacy/eval_annots.ml` and `legacy/logic_inout.ml`: loop annotations, `assigns \from` checks;
- `engine/transfer_logic.ml`, `engine/transfer_specification.ml`, `utils/active_behaviors.ml`, `utils/library_functions.ml`: active behaviors, statuses of behavior clauses, `-eva-use-spec`, the value of `\result` of a function without body.

---

## 1. Architecture (`logic-eval-ext-verified/`)

### 1.1 Design Decisions

- **One file per upstream concern.** Each file states the concrete semantics of its fragment, the abstract operation of Eva, its soundness theorem, and, next to it, the transcription of the upstream code path when a live defect was found there.
- **Statuses as data.** A status is sound for a set of states ([`../logic-eval-ext-verified/rocq/ExtCommon.v`](../logic-eval-ext-verified/rocq/ExtCommon.v)); behavior clauses and annotations get the status of the implication `assumes ==> clause`.
- **Floats from `FvalVerified`, reals as rationals.** Classification predicates reuse the verified float intervals and their soundness theorems; reals are rational intervals with optional bounds, exact for the real value of every finite float.
- **Composition.** Theory `LogicEvalExtVerified` composes read-only over `Stdlib`, `Flocq`, `compcert`, `IvalVerified` and `FvalVerified`. `OffsetmapVerified`, `CvalueVerified`, `ModelVerified` and `LogicEvalVerified` were not needed.

### 1.2 Modular Proof Stack

| File | Content |
| :--- | :--- |
| [`../logic-eval-ext-verified/rocq/ExtCommon.v`](../logic-eval-ext-verified/rocq/ExtCommon.v) | Statuses, connectives, consolidation with hypotheses |
| [`../logic-eval-ext-verified/rocq/FloatReal.v`](../logic-eval-ext-verified/rocq/FloatReal.v) | Float classification and reductions, reals, extremum |
| [`../logic-eval-ext-verified/rocq/Lifetime.v`](../logic-eval-ext-verified/rocq/Lifetime.v) | Lifetime predicates, bytes, `frees` |
| [`../logic-eval-ext-verified/rocq/EvalOpUnder.v`](../logic-eval-ext-verified/rocq/EvalOpUnder.v) | Under-approximation of reads, `wrap_size_t` |
| [`../logic-eval-ext-verified/rocq/Labels.v`](../logic-eval-ext-verified/rocq/Labels.v) | Labels, loop invariants, loop assigns |
| [`../logic-eval-ext-verified/rocq/SpecExt.v`](../logic-eval-ext-verified/rocq/SpecExt.v) | Behaviors, `-eva-use-spec`, `\from` checks, library fallback |
| [`../logic-eval-ext-verified/rocq/LogicEvalExtApi.v`](../logic-eval-ext-verified/rocq/LogicEvalExtApi.v) | Extracted API |
| [`../logic-eval-ext-verified/rocq/LogicExtCompCertBridge.v`](../logic-eval-ext-verified/rocq/LogicExtCompCertBridge.v) | CompCert `3.18` and Flocq `4.2.2` bridge |
| [`../logic-eval-ext-verified/rocq/NegativeWitnesses.v`](../logic-eval-ext-verified/rocq/NegativeWitnesses.v) | Refutations and fixed-specification theorems |
| [`../logic-eval-ext-verified/rocq/Extract.v`](../logic-eval-ext-verified/rocq/Extract.v) | Axiom audit and extraction |

### 1.3 Bug-Hunting Targets and Outcome

Three read-only hunts covered the target areas in parallel; every candidate was run on the installed `34.0~beta` and on master `438c6df4`, with a control, and re-run independently before it was catalogued.

| Target | Outcome |
| :--- | :--- |
| Floats and reals: signed zeros, NaN, infinities, casts, `-warn-special-float`, reductions, extremum | `extremum_real_empty_range_crash`; `offsm_under_interval_misaligned` (in `eval_op.ml`, not float-specific) |
| Lifetime and indeterminate memory, labels, loop annotations | `freeable_ignores_free` |
| Behaviors, specification transfer, library fallback | `from_verify_under_assigns_zone`, `use_spec_post_valid_without_hyps`, `per_behavior_unknown_assumes_active`, `for_behavior_annot_raw_status` |

7 live defects were confirmed: 6 soundness defects and 1 crash, tracked by issues 123 to 129 of `Harvester57/Frama-C-verification` with label `upstream-pending`. Two of them (`per_behavior_unknown_assumes_active`, `for_behavior_annot_raw_status`) are in the family of issue 93, on code paths its proposed fix does not reach. Nothing was filed upstream.

---

## 2. Execution

1. Worktree and branch from `main`; image `logic-eval-ext-rocq:local` from a Dockerfile whose layers before `LABEL` are byte-identical to those of `logic-eval-verified`.
2. Upstream sources copied out of `framac-analysis:latest` and `framac-master-audit:438c6df4`; three parallel hunts; each confirmed defect re-run, then filed as a GitHub issue at confirmation time after a duplicate search over the existing issues and the filing directory of the `frama-c` repository.
3. Rocq development with `.\tools\rocq_dev.ps1` in a warm offline container, with a timeout on every compilation.
4. Extraction, the differential suite on live Frama-C, then the six gates of `verify.sh`.
5. Documentation and host tests.

Every Docker run is offline (`--network=none`) and uses `docker create`, `docker cp`, `docker start -a`, `docker cp`, `docker rm -f`; nothing is bind-mounted.

---

## 3. Final Shipped Results

| Item | Value |
| :--- | :--- |
| Rocq sources | 10 files, 2909 lines, the largest has 728 lines |
| Proved statements | 84 theorems and 50 lemmas, 0 `Admitted` |
| Axiom audit | 81 closed under the global context, 3 with the `Stdlib.Reals` axioms and the CompCert `Events` parameters, all in the bridge; 0 custom axioms |
| Extraction | 59 operations, byte-identical to the committed files, no `Obj.magic`, `assert false`, `==` or mutable reference; Zarith and float shims byte-identical to `fval-verified` |
| Negative witnesses | 7, each with a `refute_buggy_*` and a `fixed_*_satisfies_spec` theorem |
| Verification | 6 of 6 gates of [`../logic-eval-ext-verified/rocq/verify.sh`](../logic-eval-ext-verified/rocq/verify.sh) |
| C99 oracle | 75 oracle lines, four compiler configurations byte-identical, ASan/UBSan clean; 155 comparisons with the extracted classification, 0 mismatches |
| Live reproducers | 7 of 7 defects reproduced on Frama-C `34.0~beta` with their controls and variants; 14 of 14 native runs as expected |
| Snippets | 60 snippets (floats, memory, loops, contracts), 690 checks, two analysis configurations, 0 unsound; 3 contract snippets reach issue 93 and are attributed to it |
| Installed `Fval` and `Ival` | 3200 comparisons with the extracted operations, 0 mismatches |
| Extracted core replay | 23930 checks, 0 failures, 2 mutants caught, 7 witness replays |
| Host tests | [`../logic-eval-ext-verified/tests/test_logic_eval_ext_verified.py`](../logic-eval-ext-verified/tests/test_logic_eval_ext_verified.py): `pytest`, `ruff check`, `ruff format --check` and `mypy` pass |

Catalogued stems: `freeable_ignores_free`, `extremum_real_empty_range_crash`, `offsm_under_interval_misaligned`, `from_verify_under_assigns_zone`, `use_spec_post_valid_without_hyps`, `per_behavior_unknown_assumes_active`, `for_behavior_annot_raw_status`.

---

## 4. Deviations from the Initial Plan

- **Composition narrower than suggested.** Only `IvalVerified` and `FvalVerified` are imported; listing `OffsetmapVerified`, `CvalueVerified`, `ModelVerified` or `LogicEvalVerified` in `dune` without using them would have overstated the composition.
- **Reals are rationals.** The Eva representation of reals (`Fval.Real`, double bounds rounded outward) is not modeled; the rational model is exact on every value the reproducers use.
- **Refutation names.** Refutations are named `refute_buggy_<stem>` as requested, so gate 6 of `verify.sh` looks for that prefix instead of `refute_` in `logic-eval-verified`.
- **Hunt findings outside the requested files.** `freeable_ignores_free` is rooted in `domains/cvalue/builtins_malloc.ml`, reached from `eval_terms.ml`; the `\from` check is reached only through `-from-verify-assigns` (From plugin).
- **Part B and Part C in Python.** The live reproducers and the seeded snippets are driven by [`../logic-eval-ext-verified/diff/diff_runner.py`](../logic-eval-ext-verified/diff/diff_runner.py); Parts D and E stay in OCaml, loaded into `frama-c`, because they call the installed `Fval` and `Ival`.
- **Not covered.** `\round_float`, `\round_double`, loop variants, `terminates`, `exits`, `allocates`, `reinterpret`, `do_promotion` and `backward_comp_left_from_type` are listed in [`../logic-eval-ext-verified/TCB_AUDIT.md`](../logic-eval-ext-verified/TCB_AUDIT.md) as outside the model; the hunt looked at `\round_float`, `\round_double` (Unknown upstream) and `allocates` / `frees` (warnings upstream).
- **Snippet options.** The float snippets compute infinities on purpose and run with `-warn-special-float none`; under the default, Eva treats a non-finite result as an alarm and continues with finite values only, which made the infinity checks unreachable. Invalid statuses that a snippet reaches through issue 93 are attributed to it in the report instead of being counted as new.
- **Root files untouched.** The stage is not registered in the root `pyproject.toml` or `README.md`; tests and linters are run by naming the path.
