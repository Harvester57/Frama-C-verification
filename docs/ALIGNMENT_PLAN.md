# Plan: align Frama-C-Verification with its claims

> **Status: approved by the owner on 2026-12-11. In progress.** Phase 0 and the parts of Phase 1 that
> touch no stage directory are on branch `align/phase-0-1`. Changes made after approval are listed
> under [Amendments after approval](#amendments-after-approval); where they differ from the text
> below, the amendment wins.

## Context

The assessment of this repository (11 Dec 2026, HEAD `8918692`) found that the proofs are real and reproducible, but the public claims say more than the evidence establishes.

What was checked directly:

- **Proofs hold.** 18,076 proved statements in 562 `.v` files, no `Admitted`/`Axiom`/`Parameter`. `kernel-spec-verified` replayed offline: `verify.sh` 6/6 gates, `run_diff.sh` 5/5 parts with 12/12 reproducers. Host pytest: 812 passed, 75 Docker-gated tests skipped.
- **Model fidelity varies.** `Ival.c_rem` is a transcription that replaces the upstream function. `Parser_core` is a five-constructor expression parser while Menhir still parses. `constant_propagation_sound` assumes `cp_eva_sound`, which is essentially its conclusion.
- **"Wired live" is thin in places.** `api_transfer_stmt`, `api_analyze` and `api_parse_c_expr` have no call site in the fork. The fork head still calls the callgraph core on a hard-coded graph and uses the result to gate hand-written OCaml (`plugins/callgraph/src/uses.ml:94`, `services.ml:30`). A grep estimate puts direct call sites at roughly 683 of 3,400 exported `api_` operations (estimate only; no build-derived figure exists).
- **The repo already knows this failure mode but checks it only locally.** `dropin-integration/glue_v10_patch/glue_v10_report.py:459` (`audit_anti_dummy_glue`) rejects "dummy glue" by regex, per layer, on added patch lines. It does not resolve module aliases (the callgraph sites use `SP.`) and does not look at constant arguments. The per-layer "Live-Data Rocq Hook Traceability Matrix" tables exist in Markdown only.
- **The headline totals cannot be recomputed.** Summing `exported_operations_count` over the stage reports gives 3,612 from 45 reports (four reports lack the field) against the README's 3,955; no report lists operation names. No generator exists for `README.md`, `docs/DEFECT_CATALOG.md` or `docs/verification_map.html`, and up to 70 test files reference those documents (the two opened pin literal figures).
- **"Confirmed" is self-assigned.** All 444 issues are open; issue #5 is labelled soundness for a function with no callers upstream; the README cites `#5` and `#11` for defects those issues do not describe; about 50 catalog rows have no issue. 22 of 50 `diff_report.json` files have no `live_defects` key and the other 28 use differing keys.
- **No CI on this repository.** The fork's scheduled upstream re-assessment has failed since 10 Dec at the step "Enforce re-assessment verdict".

Decisions taken with the owner:

1. Narrow every claim to its measured class now; raise a shortlist (the Eva value stack first).
2. Freeze new stages and case studies; let the three in-flight branches finish.
3. Corrections on public surfaces (GitHub issues, upstream merge requests) are in scope, each batch gated on owner go-ahead.
4. Specification review is automated only; no human sign-off step.

Intended outcome: every public number or adjective is generated from measured evidence, CI recomputes it, and a gate fails when the two diverge.

## Guiding rules

- **Computed, not declared.** An operation's assurance class, a defect's evidence tier and every headline count come from a tool run, never from prose.
- **No self-grading.** Gates recompute from sources; expectations are not hand-written; any waiver is printed in the generated README.
- **Truth first.** Corrections that need no new tooling ship before anything else.

## Definitions

**Exported operation.** A `val` of a stage's extracted core interface selected by that stage's rule in a new `ledger/stage_rules.toml` (prefix `api_` for most stages; an explicit name list for the cores without that prefix, such as `Ival_core`, `Fval_core`, `Offsetmap_core`, `Hptmap_core`, `EvalTransfer_core`). Names ending in `_upstream` are models of upstream logic and are reported separately, never as verified operations.

**Assurance class**, per exported operation:

| Class | Meaning | Decided by |
| :--- | :--- | :--- |
| **A - Replaces upstream** | Extracted code computes the result on live data; the native body is deleted | executed in the fork's test suites, not flagged as dummy glue, native body absent |
| **B - Consulted live** | Extracted code runs on live data, but hand-written OCaml still carries part of the decision | executed, not flagged, native body present |
| **C - Tested model** | Not live (absent from the fork, fed constants, or result discarded); tied to upstream by differential tests only | not executed or flagged, `diff_report.json` present |
| **D - Proof-only** | No executable link to Frama-C | none of the above |

Classes reflect what the fork's test suites exercise, and the rendered docs say so. Operations with no arguments, or legitimately called on a single value, are classified on execution alone and marked "single input".

## Constraints

- `AGENTS.md` Section 5 (zero file overlap): cross-stage edits need the `align/<phase>` exception added in Phase 0.
- In-flight branches `feat/p384-case-study`, `feat/verified-clight-cfg-lowering`, `fix/cil-clight-glue-hardening` belong to other sessions and all touch `cil-clight-bridge/`. Phases 0-3 do not edit that directory and wait for those branches before any cross-stage edit.
- `AGENTS.md` Section 6: every patch change is followed by fork sync, `audit_manifest.py`, offline build, `run_fork_assessment.py --ptests`, and a green `Verified Fork CI`.
- `AGENTS.md` Section 2: container runs are offline via `docker create` + `docker cp` + `docker start -a` + `docker rm -f`; Rocq builds run under a `timeout`.
- Public surfaces: no `gh issue edit`, no GitLab action, without owner approval of that batch.

## Phase 0 - Freeze, rules, inventory

1. Wait for the three in-flight branches; start no new stage.
2. Tag `baseline-2026-12` on `main` and on the fork's `verified-main`.
3. Amend the rules now, so no agent keeps working under the old ones:
   - **`AGENTS.md` Section 1:** "confirmed" means a reproducer executed on stock Frama-C with its control passing; until Phase 3 lands, new findings are filed with an `unconfirmed` label and no severity label.
   - **`AGENTS.md` Section 5:** `align/<phase>` branches may make mechanical cross-stage edits while no feature branch is open.
4. Write `ledger/claims_inventory.json`: every quantitative or categorical claim on every surface, with its location and either a source formula or "unsupported". Surfaces: root `README.md`, the stage `README.md`/`TCB_AUDIT.md` files, `docs/DEFECT_CATALOG.md`, `docs/TCB_AND_BRIDGES.md`, `docs/verification_map.html` (data block at line 569; for example line 682, "100% ... wired live"), `dropin-integration/README.md`, the fork `README.md`, GitHub labels, filed upstream package texts.

**Exit gate:** tag exists; rule amendments merged; the inventory has no entry without a formula or an "unsupported" mark.

## Phase 1 - Truth-first release from existing data

No new measurement tooling; only data already in the repository.

1. `tools/ledger/census.py` (promoted from the assessment's census): counts theorems audited by `Print Assumptions`, supporting lemmas and closed examples separately.
2. `tools/ledger/render_docs.py` regenerates, between `<!-- BEGIN GENERATED -->` markers: the root `README.md` headline table and stage index, the `SYNCED DATA` block of `docs/verification_map.html`, section 2 of `docs/TCB_AND_BRIDGES.md` (a table replaces 50 prose bullets), and a scope box at the top of each stage `README.md`.
3. Content changes in this release:
   - Statement counts split into theorems, lemmas, examples.
   - Operation counts taken from `ledger/stage_rules.toml`; the difference from the old README totals is stated.
   - Every operation's class shown as "unmeasured"; adjectives marked unsupported in the inventory ("100% wired live", "eliminating", "confirmed") are removed or replaced by the plain fact.
   - Known traceability errors fixed (README `#5`/`#11`; catalog header 463 against its rows and the 444 issues).
   - Each thin stage's scope box states what its model covers (for example "expression parser with five constructors; Menhir still parses").
4. Replace pinned doc strings in tests. Pattern, applied once per affected `*/tests/test_*.py`: delete assertions of the form `assert "<number>" in readme`, keep report-versus-source assertions, add one shared `tools/ledger/testing.py::assert_docs_in_sync()` call. Representative files: `gauges-verified/tests/test_gauges_verified.py:1427-1486`, `dropin-integration/tests/test_dropin_integration.py:404`.
5. Minimal CI for this repository (`.github/workflows/ci.yml`): host pytest, ruff, mypy and `render_docs.py --check` on every push; required on `main`.
6. `.agents/skills/merge-verified-domain/SKILL.md` Section 3: replace manual synchronisation with `render_docs.py`.

**Exit gate (CI):** `render_docs.py --check` is byte-identical on a clean checkout; a grep gate finds no hand-pinned headline figure in any test; the inventory has zero "unsupported" entries left on rendered surfaces.

## Phase 2 - Measure liveness, publish classes

1. **Live coverage (fork).** Add `(instrumentation (backend bisect_ppx))` to the dune stanzas of the extracted-core libraries (for example `src/verified_cores/dune`; written by `verified/scripts/sync_from_verification.py` and the layer apply scripts), reuse upstream's `dev/dune-workspace.cover` and `dev/test.sh --coverage-json`, and add `bisect_ppx` to `framac-dropin-src` (absent today). Instrumentation is active only in the audit build. `run_fork_assessment.py --ptests --coverage` writes `live_coverage.json`: hit count per extracted function.
2. **Static wiring audit.** Generalise `audit_anti_dummy_glue` into `tools/ledger/wiring_audit.ml` (OCaml `compiler-libs`, shipped with the compiler), run over the whole patched tree with module aliases resolved. It keeps the existing rules (constant `unit -> bool` probes, discarded or ignored core results, `then X else X`) and adds core calls whose arguments are all literals or constructors, and shadowed native bodies that are still present.
3. **Hook matrix as data.** Convert the per-layer traceability tables (for example `dropin-integration/glue_v10_patch/TCB_AUDIT.md` Section 4) into `ledger/hooks.json` (issue, upstream file and function, core symbol); the Markdown tables are then generated from it.
4. **Ledger build.** `tools/ledger/build_ledger.py` joins, per stage, operation names (`ledger/stage_rules.toml` applied to the extracted `.mli`), theorem and assumption classes (`rocq_report.json`), `diff_report.json`, `live_coverage.json` and the wiring audit into `ledger/stages/<stage>.json`.
5. Re-render the docs with measured classes.

To confirm at the start of this phase, with fallbacks:

- Whether `bisect_ppx` builds against OCaml 5.5.2 in the image. Fallback: a generated logging wrapper per core interface that counts calls.
- How this repository obtains the fork's `live_coverage.json`. Preferred: a fork CI artifact keyed by source commit. Fallback: produced locally in the offline image and committed with the image digest.

**Exit gate:** `live_coverage.json` has an entry for every extracted function listed in `verified/VERIFIED_MANIFEST.json`; for every stage whose report has `exported_operations_count`, the ledger count equals it or the difference is listed; the wiring audit reproduces the existing detector's verdicts on its own test cases (`dropin-integration/tests/test_glue_v10_patch.py:149-157`) and flags the two callgraph sites.

## Phase 3 - Defect ledger and public corrections

1. **One schema** (`ledger/schema/defect.json`): issue, stage, upstream site (file, function, line, commit), impact, evidence tier, reachability, reproducer (path, command, stock result, verified result, oracle), executed run (image digest, date), root-cause group, Rocq references (refutation, fix, model fidelity: transcription / paraphrase / toy), upstream state.
2. **Migrate** the 28 `live_defects` variants and the 22 stages without that key through per-stage adapters, then make each `diff/run_diff.sh` emit a fragment in the common schema.
3. **Compute the evidence.** `tools/ledger/run_reproducers.py` executes every reproducer on the stock image and on the verified image (offline protocol). Tiers: `cli` (C file and command line on stock Frama-C), `probe` (OCaml probe calling the function directly), `proof` (Rocq only).
4. **Rules.** "Confirmed" is tier `cli`, executed, control passing. Reachability is one of default options, non-default option, API-only, dead code. Counts are reported as distinct root causes (one per upstream code site) and as symptom rows.
5. **"Soundness" needs an oracle that fits the plug-in.** This table is fixed before any relabel batch is drafted:

   | Family | Evidence required on stock Frama-C |
   | :--- | :--- |
   | Eva, RTE, value domains, builtins | a concrete gcc/clang execution outside the reported values, or reaching a state reported unreachable or alarm-free |
   | WP calculus and tactics | a goal reported `Valid` together with a concrete execution violating the property |
   | WP Why3 theories | a prover-checked derivation of a concretely false statement from the shipped theory |
   | From, PDG, Slicing, Impact, taint | two concrete executions differing only in an input the analysis reported as irrelevant, with different observed outputs |
   | E-ACSL | an instrumented run that accepts an execution violating the annotation |
   | Parser, CIL transforms, printer | the normalised or re-printed program behaves differently from the source under gcc/clang, or an annotation is attached to different code |
   | Kernel property status | a status `Valid` for a property with a concrete counterexample |
   | libc contracts | an `ensures` contradicted by a conforming implementation's concrete behaviour |

   Anything else is crash, hang, precision, rejects valid code, specification disagreement or cosmetic.
6. **Test-oracle attribution.** Replace the prose allowlists in `dropin-integration/*/ptests_classification.json` by ablation: for each layer, the set of oracle changes it introduces must equal the set attributed to it; for any issue credited with five or more oracle changes (for example #243, #127, #402), revert that issue's hunks (located through `ledger/hooks.json`) and confirm the changes disappear. Categories come from the defect's ledger impact.
7. **Public corrections, per batch after owner go-ahead.**
   - GitHub: add `evidence:*`, `reach:*`, `impact:*` labels; drop `soundness` where rule 5 fails; open issues for confirmed catalog rows that lack one; append a generated evidence block to each body.
   - Upstream: a table of every filed package and merge request with filed against measured severity and a drafted action (keep, amend, withdraw, merge duplicates), prepared with the `/upstream-bug-report` skill in `../frama-c`. No new filing until the existing ones are triaged.
8. Generate `docs/DEFECT_CATALOG.md` from the ledger; finish the `AGENTS.md` Section 1 text (label taxonomy, no catalog row without an issue, root-cause dedup, upstream pacing).

**Exit gate (scheduled run):** every ledger defect has an executed-run record with an image digest; after the approved batches, the `soundness` label count on GitHub equals the ledger count; every non-identical test oracle is attributed by ablation or listed publicly as unattributed.

## Phase 4 - Raise the shortlist

Everything not on the shortlist keeps its measured class. Its dummy-glue call sites are removed from the patches, and the hand-written fix that remains is described as "fix informed by a verified model".

| Step | Scope | Target |
| :--- | :--- | :--- |
| S1 | Eva value stack: `Ival_core`, `Fval_core`, `Offsetmap_core`, `Cvalue_core`, `Model_core`, `Hptmap_core` (the `abstract_interp/` files and `hptmap.ml`) | every exported operation class A or pruned |
| S2 | Eight built-in Eva domains and their adapters under `dropin-integration/eva_plugins/` | class A; adapter work items fixed after the Phase 2 inventory |
| S3 | `cil-clight-bridge` certificate checker (after its in-flight branches merge) | end-to-end claim stated as a measured certification rate over ptests and the real-world corpus |

Work per S1 core:

1. **Coverage closure.** Each exported operation with no live execution is wired as a replacement, exercised by a new test, or removed from the exported set.
2. **Delete shadowed native bodies** (for example `forward_eq_int` still sits at fork `int_val.ml:551-554` although `forward_comp` is shadowed at line 1194), so class A is checkable by absence.
3. **Conversions.** Where representations coincide, make the Frama-C type an alias of the extracted type so `to_v`/`of_v` disappear. Where they differ, state the relation in Rocq and property-test round trips in-process through the existing `diff/` harness.
4. **Remaining native paths** on the same data (for example the small-set path in `int_set.ml`) are replaced or listed as a named limitation.
5. **Spec strength** as measured in Phase 5; add optimality lemmas only where upstream is precise and a "return top" mutant survives.

**Exit gate per core:** 100% of exported operations class A in the rebuilt ledger; zero flagged sites in the wiring audit; fork CI green with no unexpected ptest regression; `realworld-benchmark` overhead not worse than at the baseline tag.

## Phase 5 - Automated specification review

1. **Tautology and circularity scan** (`tools/specreview/scan.py`, extends the census): statements true of any function, hypotheses that restate the conclusion, concretisation branches that are `True` by default (for example `gamma_mem MTop`), closed examples counted as theorems. Each hit is fixed, reclassified as an example, or recorded as a limitation.
2. **Mutation testing of specifications** (`tools/specreview/mutate.py`): mutate an exported operation's Rocq definition (return top, return an argument, swap a comparison, shift a bound, drop a guard), rebuild with `tools/rocq_dev.ps1 check` under a timeout, record which mutants the theorems reject. Pilot on `ival-verified` first to measure rebuild cost; then the S1 cores, in full if the pilot cost allows and by sample otherwise; a 10% sample elsewhere. A surviving "return top" mutant marks the operation "soundness-only".
3. **Positive witnesses.** For each top-level soundness theorem on the shortlist, a generated `Example` instantiates all hypotheses on a concrete input from the recorded differential cases, showing the hypotheses are jointly satisfiable.
4. **Independent agent digests (advisory).** Per stage, a fresh session with read-only access to the `.v` files and upstream OCaml writes `SPEC_DIGEST.md` from a fixed template; a second fresh session tries to falsify it. Findings go to `ledger/review/<stage>.json` and are printed in the generated README. They inform the classes but are not a gate.

**Exit gate:** the scan has zero unclassified hits; a mutation report exists for every S1 operation covered by the pilot's budget, with the coverage stated; positive witnesses compile.

## Phase 6 - Ratchet and scheduled recomputation

- **`AGENTS.md` Section 3:** headline counts are generated; theorems, lemmas and examples are counted separately; a core call must receive live data (enforced by the wiring audit).
- **Scheduled recomputation:** each stage's `verify.sh` and `run_diff.sh`, then a from-scratch ledger that must equal the committed one. To confirm: whether the 4.9 GB Track B image runs on hosted runners. Fallback: a scheduled local run that uploads the reports with image digests.
- **Fork CI:** coverage build and wiring audit as jobs; repair the failing `upstream-reassess` verdict step.
- **Ratchet:** a class count may not fall between `main` commits without a waiver entry; waivers are rendered in the README.

**Exit gate:** three consecutive scheduled runs reproduce the committed ledger; the three negative tests in the verification section fail CI as intended.

## Phase 7 - Maintainability

- Fold the 52 `*/rocq/verify.sh` scripts (43,000 lines) into `tools/verify/` plus a per-stage `stage.toml` that also carries the operation rule; each stage keeps a short shim. Delete an old script only after old and new produce an identical `rocq_report.json`.
- One published Track B base image replaces the per-stage image builds.
- Keep extracted `.ml`/`.mli` committed (the fork sync and the "identical to committed" gate need them) and mark them `linguist-generated`; move bulky JSON logs to release assets with hashes in the ledger.
- Root `README.md` under 150 lines; stage READMEs follow one template with the generated scope box first.

**Exit gate:** report equivalence on all 50 stages; host pytest and the scheduled run unchanged.

## Order of work

Phases 0, 1, 2 are sequential. Phases 3 and 5 start once Phase 2 lands and run in parallel. Phase 4 starts after Phase 2. Phase 6 follows Phase 3. Phase 7 is last.

## Stage table

"Today" is the grep estimate from the assessment (functions referenced from hand-written fork code / exported `api_` operations); Phase 2 replaces it with measured classes. "Measured" means: publish the computed class, remove dummy-glue call sites, no raising work.

| # | Core | Today (estimate) | Target |
| ---: | :--- | :--- | :--- |
| 1 | `Ival_core` | 34 fns | A (S1) |
| 2 | `Fval_core` | 55 fns | A (S1) |
| 3 | `Offsetmap_core` | 55 fns | A (S1) |
| 4 | `Cvalue_core` | 91 / 165 | A (S1) |
| 5 | `Octagons_core` | 38 / 137 | A (S2) |
| 6 | `Model_core` | 57 / 167 | A (S1) |
| 7 | `Engine_core` | 6 / 67 | Measured; interpreter is C |
| 8 | `Gauges_core` | 35 / 125 | A (S2) |
| 9 | `RichEngine_core` | not in fork | D, stated |
| 10 | `Equality_core` | 36 / 131 | A (S2) |
| 11 | `Multidim_core` | not in fork | D, superseded |
| 12 | `MemExec_core` | 5 / 34 | Measured |
| 13 | `MultidimGlue_core` | not measured | A (S2) |
| 14 | `BitwiseOffsm_core` | not measured | A (S2) |
| 15 | `SubdividedEval_core` | not measured | Measured |
| 16 | `Taint_core` | 36 / 141 | A (S2) |
| 17 | `BuiltinsMem_core` | 8 / 49 | Measured |
| 18 | `SymbolicLocs_core` | 33 / 121 | A (S2) |
| 19 | `LogicEval_core` | 16 / 64 | Measured |
| 20 | `InitScoping_core` | 18 / 43 | Measured |
| 21 | `Partitioning_core` | 1 / 78 | Measured |
| 22 | `Traces_core` | 10 / 111 | Measured |
| 23 | `Mthread_core` | 11 / 111 | Measured |
| 24 | `DomainProduct_core` | 5 / 48 | Measured |
| 25 | `BuiltinsFloat_core` | 14 / 36 | Measured |
| 26 | `EvalTransfer_core` | 5 fns | Measured |
| 27 | `InoutSign_core` | 43 / 113 | A (S2, sign) |
| 28 | `ApronGlue_core` | 8 / 43 | Measured |
| 29 | `LogicEvalExt_core` | 7 / 59 | Measured |
| 30 | `Numerors_core` | 14 / 51 | Measured |
| 31 | `EvaInfra_core` | 32 / 63 | Measured |
| 32 | `WpQed_core` | 30 / 148 | Measured |
| 33 | `Eacsl_core` | 11 / 68 | Measured |
| 34 | `Cil_core` | 16 / 47 | Measured |
| 35 | `Rte_core` | 9 / 45 | Measured |
| 36 | `EvaGlue_core` | 4 / 54 | Measured |
| 37 | `KernelSpec_core` | 10 / 34 | Measured |
| 38 | `WpVc_core` | 13 / 65 | Measured; calculus is C |
| 39 | `WpRegionWhy3_core` | 16 / 55 | Measured |
| 40 | `AcslTyping_core` | 12 / 47 | Measured |
| 41 | `CilTransform_core` | 14 / 42 | Measured |
| 42 | `WpBackend_core` | 18 / 47 | Measured |
| 43 | `FromPdgSlicing_core` | 31 / 75 | Measured |
| 44 | `EacslExt_core` | 25 / 72 | Measured |
| 45 | `Parser_core` | 37 / 93 | Measured; parser is C |
| 46 | `SpecializedPlugins_core` | 47 / 116 | Measured |
| 47 | `Hptmap_core` | 36 fns | A (S1) |
| 48 | `KernelStdlibAux_core` | 31 / 203 | Measured; libc is C |
| 49 | `WpGap_core` | 13 / 48 | Measured |
| 50 | `EvaGap_core` | 43 / 148 | Measured |

## Existing pieces to reuse

- Per-stage `rocq/verify.sh` gates and `rocq_report.json` (`Print Assumptions` classes via `Extract.v`).
- Per-stage `diff/run_diff.sh` five-part harness, including its mutant check in Part E.
- `tools/rocq_dev.ps1` for incremental, time-bounded Rocq rebuilds.
- `dropin-integration/glue_v10_patch/glue_v10_report.py::audit_anti_dummy_glue` and its tests as the seed and regression cases for the wiring audit.
- The per-layer hook traceability matrices in `dropin-integration/*/TCB_AUDIT.md` as the source for `ledger/hooks.json`.
- `dropin-integration/*/ptests_classification.json` as the starting list for ablation.
- Fork: `verified/scripts/sync_from_verification.py`, `audit_manifest.py`, `run_fork_assessment.py`, `verified/VERIFIED_MANIFEST.json`; upstream's `dev/dune-workspace.cover` and `dev/test.sh --coverage-json`.
- `docs/verification_map.html` already has a `SYNCED DATA` block to generate into.
- `/upstream-bug-report` skill and `tools/upstream_audit/file_upstream.py check` in `../frama-c` for upstream packages.

## Verification

Commands already run successfully during the assessment, to be re-run after each phase:

- Offline proof replay of a stage: `docker create --network=none <stage>-rocq:local bash -lc "cp -r /tmp/src /tmp/work && cd /tmp/work/<stage>/rocq && timeout 1500 bash ./verify.sh"`, then `docker cp`, `docker start -a`, `docker rm -f` (expected: `VERIFY PASSED: 6/6 gates`).
- Offline live differential of a stage: same protocol in `framac-dropin-src:local` with `./run_diff.sh` (expected: `5/5 parts passed`).
- Host suite: `python -m pytest -n auto` (baseline: 812 passed, 75 skipped).

New end-to-end checks:

- `python tools/ledger/build_ledger.py && python tools/ledger/render_docs.py --check` on a clean checkout.
- Fork: `python3 verified/scripts/run_fork_assessment.py --ptests --coverage`, then the wiring audit reports zero flagged sites for S1 cores.
- `python tools/ledger/run_reproducers.py --image official` and `--image verified`; compare with the ledger.
- `python tools/specreview/mutate.py --stage ival-verified` produces a mutation report.
- Negative tests for the gates themselves: hand-edit one README number, re-point one core call at a constant, and relabel one probe-only defect as soundness; each must make CI fail.

## Amendments after approval

1. **Operation rule (Definitions, Phase 1).** An exported operation is an identifier named in a
   stage's `Extraction "..."` command in `rocq/Extract.v`. This one rule covers all 50 stages, so
   no per-stage name list is written and `ledger/stage_rules.toml` is not created. The stage
   registry is `ledger/stages.toml`; it names stages and carries no measurement.
2. **Phase 1 step 4 is smaller than planned.** Stage tests read their own stage's `README.md`.
   Only `gauges-verified/tests/test_gauges_verified.py` reads the root documents, and the generated
   blocks keep the strings it checks. No stage test was edited.
3. **Figures with no committed source are not printed.** The baseline totals for confirmed defects,
   issues eliminated and identical upstream tests are withdrawn from the generated blocks (listed
   in `ledger/claims_inventory.json`) until Phases 2 and 3 compute them.
4. **Phase 2 wiring audit.** Add a rule for synthetic arguments: core calls fed by
   `List.map (fun _ -> ...)`, `List.init n (fun _ -> ...)`, `Option.map (fun _ -> ...)`, records
   mixing one live field with literals, or identifiers named `dummy*`. Also treat as discarded a
   typed `let _ : T = <core call>` and a `match` on a core result whose arms are identical. Report
   per call site, on the fork's final files. A reviewer's hand classification of the patch call
   sites supplies expected-flag fixtures; it is not a published measurement.
5. **Patch count.** There are 71 tracked `.patch` files in 16 layers (the assessment said 72).
6. **Phase 5 scan also covers `Extract Constant` realizations.** Example to check:
   `Z.sqrtrem => "(fun a -> (a, a))"` is declared in 23 `Extract.v` files; it does not occur in any
   extracted `.ml` today, so it is unused, but it is not a correct realization.
7. **Where freshness is enforced.** The ledger and generated-block checks run on `main` and on
   `align/*` branches only. Feature branches may not edit root files, so they could not refresh
   the blocks; the merge to `main` rebuilds, renders and checks.
8. **Phase 0 gate is not met yet.** The three feature branches are still open and the claims
   inventory covers the generated blocks only.
