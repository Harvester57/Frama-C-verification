# Plan: align Frama-C-Verification with its claims

> **Status: completed; Alignment Freeze lifted by the owner on 2026-12-16.** Phases 0 through 7
> are merged on `main` (Phase 4 PRs `#466`/`#469`/`#470`, Phase 5 PRs `#460`/`#461`/`#471`,
> Phase 6 PR `#472` at `d8b93b6`, Phase 7 PR `#473` at `6faff74`). The freeze in
> [`../AGENTS.md`](../AGENTS.md) Section 7 is lifted while keeping all computed-claim,
> extraction-realization, and Class A ratchet gates permanently enforced.
> Post-approval revisions are recorded under [Amendments after approval](#amendments-after-approval)
> and integrated directly into the sections below.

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

**Exported operation.** An identifier named in a stage's `Extraction "..."` command in `rocq/Extract.v` (covering all 50 stages uniformly via `ledger/stages.toml`; no per-stage name-list file is needed). Names containing `upstream` or `buggy` are models of upstream logic and are reported separately, never as verified operations. In Phase 4, test-only or proof-bridge helpers used solely by a stage's differential harness may be moved to a separate extraction command (e.g., `rocq/ExtractDiff.v`) so Frama-C-facing API exports are cleanly separated from differential-test helpers.

**Assurance class**, per exported operation:

| Class | Meaning | Decided by |
| :--- | :--- | :--- |
| **A1 - Replaces upstream** | Extracted code computes the result on live data in default Frama-C; native body is deleted and patched site is a thin marshaling adapter with no domain fallback branch | executed in the fork's test suites, not flagged by wiring audit, native body and fallback branches absent |
| **A2 - Opt-in verified domain/plugin** | Extracted code computes the full transfer logic of an opt-in built-in verified domain/plugin (e.g., `-eva-domains verified-*`) with no native fallback, while upstream's native domain remains selectable side-by-side | executed in the fork's test suites (including the `verified-*` domain harness), not flagged by wiring audit, no native fallback branch |
| **B - Consulted live** | Extracted code runs on live data, but hand-written OCaml still carries part of the decision or a domain fallback branch | executed, not flagged as dummy glue, native logic or fallback present |
| **C - Tested model** | Not live (absent from the fork, fed constants/synthetic data, or result discarded); tied to upstream by differential tests only | not executed or flagged as dummy glue, `diff_report.json` present |
| **D - Proof-only** | No executable link to Frama-C | none of the above |

Classes reflect what the fork's combined test suites (upstream `ptests` plus the `verified-*` domain test harness) exercise, and the rendered docs say so. Operations with no arguments, or legitimately called on a single value, are classified on execution alone and marked "single input".

## Constraints

- [`../AGENTS.md`](../AGENTS.md) Section 5 (zero file overlap): cross-stage edits use `align/<phase>` branches once no feature branch is open.
- In-flight branches: `fix/cil-clight-glue-hardening` and `feat/verified-clight-cfg-lowering` are merged and synced; `feat/p384-case-study` is the sole remaining open branch. Phases 0-3 do not edit `p384-case-study/` and wait for `feat/p384-case-study` to merge before mechanical cross-stage edits.
- [`../AGENTS.md`](../AGENTS.md) Section 6: every patch change is followed by fork sync, `audit_manifest.py`, offline build, `run_fork_assessment.py --ptests`, and a green `Verified Fork CI`.
- [`../AGENTS.md`](../AGENTS.md) Section 2: container runs are offline via `docker create` + `docker cp` + `docker start -a` + `docker rm -f`; Rocq builds run under a `timeout`.
- **Cross-repo provenance (no commit-SHA cycle):** coverage and wiring-audit artifacts produced on `../frama-c-verified` and consumed by `tools/ledger/build_ledger.py` must be keyed by the **content hash of the extracted cores and `dropin-integration/` patches** (e.g., the SHA-256 digest of `VERIFIED_MANIFEST.json`'s core/patch entries), never by `Frama-C-Verification` `HEAD`. Otherwise committing the artifact advances `HEAD` and invalidates `source_commit` in the fork.
- Public surfaces: no `gh issue edit`, no GitLab action, without owner approval of that batch.

## Phase 0 - Freeze, rules, inventory

1. Wait for `feat/p384-case-study` to merge (`fix/cil-clight-glue-hardening` and `feat/verified-clight-cfg-lowering` are merged); start no new stage.
2. Tag `baseline-2026-12` on `main` and on the fork's `verified-main` *(done)*.
3. Amend the rules now, so no agent keeps working under the old ones *(done on `main`)*:
   - **[`../AGENTS.md`](../AGENTS.md) Section 1:** "confirmed" means a reproducer executed on stock Frama-C with its control passing; until Phase 3 lands, new findings are filed with an `unconfirmed` label and no severity label.
   - **[`../AGENTS.md`](../AGENTS.md) Section 5:** `align/<phase>` branches may make mechanical cross-stage edits while no feature branch is open.
4. Complete `ledger/claims_inventory.json`: every quantitative or categorical claim on **every** public surface—not just generated blocks—with its location and either a source formula or "unsupported". Surfaces: root [`../README.md`](../README.md) (including prose outside generated blocks and non-stage pillars `cil-clight-bridge`, `wp-why3-proofcheck`, `realworld-benchmark`, `aes128-case-study`, `p384-case-study`), the stage `README.md`/`TCB_AUDIT.md` files, [`./DEFECT_CATALOG.md`](./DEFECT_CATALOG.md) (header and prose), [`./TCB_AND_BRIDGES.md`](./TCB_AND_BRIDGES.md), [`./verification_map.html`](./verification_map.html) (`SYNCED DATA` block at line 574), [`../dropin-integration/README.md`](../dropin-integration/README.md), the fork `README.md`, GitHub labels, and filed upstream package texts.

**Exit gate:** `feat/p384-case-study` merged (no open feature branches); `baseline-2026-12` tag exists on both repos; rule amendments merged; `ledger/claims_inventory.json` has empty `surfaces_not_inventoried` and no entry without a formula or an "unsupported" mark.

## Phase 1 - Truth-first release from existing data

No new measurement tooling; only data already committed in the repository.

1. **Statement census & assumption reporting** (`tools/ledger/ledgerlib.py`): report both the `.v` source keyword census (Theorems, Lemmas, other kinds, plus section-scoped `Hypothesis`/`Variable`/`Context` counts) and the `Print Assumptions`-audited counts recorded in `rocq_report.json` separately, noting that `no_quantifier_or_binder` is a text heuristic that does not detect section-scoped assumptions.
2. **Complete generated rendering** (`tools/ledger/render_docs.py`): regenerate between `<!-- BEGIN GENERATED -->` markers across all remaining public surfaces—not only root [`../README.md`](../README.md) headline/stage-index/defects and [`./DEFECT_CATALOG.md`](./DEFECT_CATALOG.md) header, but also:
   - the prose sections of root [`../README.md`](../README.md) outside the current generated blocks (removing or qualifying stale claims at lines 23, 27, 49, and 173, and backing non-stage pillar metrics for `cil-clight-bridge`, `wp-why3-proofcheck`, `realworld-benchmark`, and case studies from committed JSON reports),
   - the `SYNCED DATA` block of [`./verification_map.html`](./verification_map.html),
   - Section 2 of [`./TCB_AND_BRIDGES.md`](./TCB_AND_BRIDGES.md) (a generated table replaces prose bullets),
   - a scope box at the top of each stage `README.md`, and
   - the headline and verification summary of `../frama-c-verified/README.md` (withdrawing unmeasured "438 confirmed live GitHub issues" and unablated ptest counts during fork sync).
3. Content changes in this release:
   - Statement counts split into theorems, lemmas, and other kinds, with `Print Assumptions` totals and section-assumption counts shown alongside.
   - Operation counts taken from `rocq/Extract.v` roots; differences from self-reported `rocq_report.json` totals (21 stages) are listed explicitly.
   - Every operation's class shown as "unmeasured"; adjectives marked unsupported in the inventory ("100% wired live", "eliminating", "confirmed") are removed or replaced by the plain fact.
   - Known traceability errors fixed (README `#5`/`#11`; catalog header vs. rows vs. the 444 issues; prose counts like `211-defect total` in [`./DEFECT_CATALOG.md`](./DEFECT_CATALOG.md)).
   - Each thin stage's scope box states what its model covers (for example "expression parser with five constructors; Menhir still parses").
4. **Test cleanup:** keep report-versus-source assertions, ensure no test pins a hand-typed root headline figure, and call `tools/ledger/testing.py::assert_docs_in_sync()` where root documents are checked.
5. **Host CI & early TCB hygiene gate** ([`../.github/workflows/ci.yml`](../.github/workflows/ci.yml)):
   - Host pytest, ruff, mypy, `build_ledger.py --check`, and `render_docs.py --check` on every push and PR; required on `main`.
   - Fix the `pull_request` guard so freshness checks run on PRs targeting `main` from `align/*` branches (`github.head_ref` on PRs, matching `tools/ledger/testing.py::enforced_here()`, not just `github.ref_name`).
   - **Promote `Extract Constant` / `Extract Inlined Constant` / `Extract Inductive` allowlist audit to Phase 1 CI:** scan every `*/rocq/Extract.v` (plus `cil-clight-bridge`) against a central allowlist, flagging bogus or unreviewed realizations (such as `Z.sqrtrem => "(fun a -> (a, a))"` currently present in 23 `Extract.v` files) and failing CI if any unallowlisted realization is used in an extracted `.ml`.
6. `.agents/skills/merge-verified-domain/SKILL.md` Section 3: replace manual synchronisation with `build_ledger.py` + `render_docs.py`.

**Exit gate (CI):** `build_ledger.py --check` and `render_docs.py --check` are byte-identical on a clean checkout and actually fire on `align/*` PRs; `Extract Constant` allowlist check passes with zero unallowlisted realizations; a grep gate finds no hand-pinned root headline figure in any test; `ledger/claims_inventory.json` has zero "unsupported" entries left on rendered surfaces (including non-generated prose in root `README.md`, `verification_map.html`, and the fork `README.md`).

## Phase 2 - Measure liveness, publish classes

1. **Live coverage (fork) across all 14 core directories and both test harnesses.**
   - In `../frama-c-verified`, extracted `*_rocq.ml` modules live across **14 directories** (`plugins/verified_eva_domains/cores`, `src/lib/utils/verified_hptmap_kernel`, the 11 `src/verified_*_cores` directories, and `verified/fc_certc`), and **two modules are duplicated in two libraries each** (`bitwise_offsm_rocq.ml`, `inout_sign_core_rocq.ml`). Coverage collection must instrument all 14 directories and map `(library, module, symbol)` back to canonical stage operations (deduplicating or reporting per-callsite library clearly).
   - **Primary mechanism (preferred):** a generated per-`.mli` call-counting wrapper in the audit build (generated by `verified/scripts/sync_from_verification.py`). It is compiler-version-agnostic on OCaml 5.5.2, maps 1-to-1 to exported operations, avoids `bisect_ppx` expression-point and module-initialization noise on curried Rocq extractions, and can record **input diversity** (distinct argument hashes / single-input vs. multi-input calls) dynamically.
   - **Secondary option:** `(instrumentation (backend bisect_ppx))` via upstream's `dev/dune-workspace.cover` and `dev/test.sh --coverage-json` if `bisect_ppx` builds cleanly on OCaml 5.5.2 and adds line-level detail.
   - Instrumentation is active only in the audit build. `run_fork_assessment.py --ptests --coverage` must run **both** upstream `ptests` **and** the fork's `verified-*` Eva domain test harness (otherwise opt-in S2 domains record zero hits) and emit `live_coverage.json` with hit counts and input-diversity counts per canonical extracted function.
2. **Static wiring audit (`Typedtree` via `.cmt`).** Generalise `audit_anti_dummy_glue` into `tools/ledger/wiring_audit.ml` using OCaml `compiler-libs` (`Cmt_format.read_cmt` over Dune-generated `.cmt` files, not raw `Parsetree`), run over the whole patched fork tree so module aliases (`SP.`), `open`, `include`, and functors resolve to exact `Path.t` symbols. It keeps and extends the existing rules:
   - constant `unit -> bool` probes, discarded or ignored core results (including typed `let _ : T = <core call>` and `match` with identical arms), `then X else X`,
   - constant-argument and synthetic-argument calls (`List.map (fun _ -> ...)`, `List.init n (fun _ -> ...)`, `Option.map (fun _ -> ...)`, records mixing one live field with literals, identifiers named `dummy*`),
   - shadowed native bodies still present, and **Class A thin-adapter verification** (flagging patched sites that retain a domain fallback branch such as `if cond then Core.f x else native_fallback x` as Class B rather than A).
   - Report per call site on the fork's final files; a hand classification of patch call sites serves only as expected-flag regression fixtures.
3. **Hook matrix as data.** Convert the per-layer traceability tables (for example `dropin-integration/glue_v10_patch/TCB_AUDIT.md` Section 4) into `ledger/hooks.json` (issue, upstream file and function, core symbol); generate the Markdown tables from it.
4. **Ledger build (cycle-free provenance).** `tools/ledger/build_ledger.py` joins, per stage, operation names (`rocq/Extract.v`), theorem and assumption classes (`rocq_report.json`), `diff_report.json`, `live_coverage.json`, and the wiring audit into `ledger/stages/<stage>.json`. Coverage and wiring-audit inputs are keyed by the **content hash of the extracted cores + patches** (fork `VERIFIED_MANIFEST.json` core/patch digest), never by `Frama-C-Verification` `HEAD`.
5. **Re-render the docs** (both this repo and `../frama-c-verified/README.md`) with measured `A1`/`A2`/`B`/`C`/`D` classes.
6. **Repair fork scheduled CI early.** Diagnose and fix the failing `Enforce re-assessment verdict` step in `../frama-c-verified/.github/workflows/upstream-reassess.yml` (moved up from Phase 6 so fork CI is green before Phases 3-4).

To confirm at the start of this phase:

- How this repository obtains the fork's `live_coverage.json` and wiring-audit JSON. Preferred: a fork CI artifact keyed by manifest content hash. Fallback: produced locally in the offline image and committed with both the image digest and the manifest content hash.

**Exit gate:** `live_coverage.json` covers all 14 core directories (with the 2 duplicated modules mapped cleanly) and has an entry for every extracted function listed in `verified/VERIFIED_MANIFEST.json`; coverage includes the `verified-*` domain harness; for every stage whose report has `exported_operations_count`, the ledger count equals it or the difference is listed; `wiring_audit.ml` reproduces the existing detector's verdicts on its regression fixtures (`dropin-integration/tests/test_glue_v10_patch.py:149-157`) and flags the two callgraph sites; `upstream-reassess.yml` is diagnosed and green.

## Phase 3 - Defect ledger and public corrections

1. **Priority track: triage the 87 already-filed `upstream-filed` issues first.** Before migrating all 50 internal `diff_report.json` schemas, audit the 87 issues labelled `upstream-filed` against the rules below and produce a draft triage table (keep, amend, withdraw, merge duplicates) for owner review using the `/upstream-bug-report` skill in `../frama-c`. No new upstream filing occurs until existing filed reports are triaged.
2. **One schema** (`ledger/schema/defect.json`): issue, stage, upstream site (file, function, line, commit), impact, evidence tier, reachability, reproducer (path, command, stock result, verified result, oracle, UB-clean check), executed run (image digest, date), root-cause group, Rocq references (refutation, fix, model fidelity: transcription / paraphrase / toy), upstream state.
3. **Migrate** the 28 `live_defects` variants and the 22 stages without that key through per-stage adapters, then make each `diff/run_diff.sh` emit a fragment in the common schema.
4. **Compute the evidence.** `tools/ledger/run_reproducers.py` executes every reproducer on the stock image and on the verified image (offline protocol). Tiers: `cli` (C file and command line on stock Frama-C), `probe` (OCaml probe calling the function directly), `proof` (Rocq only).
5. **Rules & unambiguous labeling.**
   - "Confirmed" is tier `cli`, executed, control passing.
   - Reachability is one of `default`, `non-default`, `api-only`, `dead-code`.
   - Counts are reported as distinct root causes (one per upstream code site) and as symptom rows.
   - Internal library invariant defects with no CLI trigger (for example `Ival.narrow` or `Lmap.merge` demonstrated via OCaml probe) are labelled `evidence:probe` + `reach:api-only` + `impact:api-invariant` (never `soundness`).
6. **"Soundness" needs a UB-free oracle that fits the plug-in.** Every concrete C execution cited below must be **UB-free ISO C** (passing `gcc`/`clang` with `-fsanitize=undefined,address` clean; UB-dependent findings such as `soundness_outside_iso_c` are classified separately). This table is fixed before any relabel batch is drafted:

   | Family | Evidence required on stock Frama-C |
   | :--- | :--- |
   | Eva, RTE, value domains, builtins | a UB-free concrete gcc/clang execution outside the reported values, or reaching a state reported unreachable or alarm-free |
   | WP calculus and tactics | a goal reported `Valid` together with a UB-free concrete execution violating the property |
   | WP Why3 theories | a prover-checked derivation of a concretely false statement from the shipped theory |
   | From, PDG, Slicing, Impact, taint | two UB-free concrete executions differing only in an input the analysis reported as irrelevant, with different observed outputs |
   | E-ACSL | an instrumented run that accepts a UB-free execution violating the annotation |
   | Parser, CIL transforms, printer | the normalised or re-printed program behaves differently from the UB-free source under gcc/clang, or an annotation is attached to different code |
   | Kernel property status | a status `Valid` for a property with a concrete counterexample |
   | libc contracts | an `ensures` contradicted by a conforming implementation's concrete behaviour |

   Anything else is `crash`, `hang`, `precision`, `rejects-valid-code`, `api-invariant`, `spec-disagreement`, or `cosmetic`.

   Owner clarifications of 2026-12-13, applied to every relabel batch:
   - **Proved false statements.** A false closed statement or lemma, or `ensures \false` under a
     satisfiable precondition, proved on a sound WP or kernel model is soundness evidence even when
     no program can run it. Options the WP manual documents as unsound (`Typed+cast`) do not count,
     and neither do tool or Why3 errors: a Why3 type mismatch is `crash`.
   - **Missing alarms.** For an analyzer that emits alarms (RTE, Eva, CIL constant folding), a
     missing alarm on undefined behaviour is a soundness defect. The evidence is one concrete run
     whose prefix is free of UB, whose first UBSan, ASan or MSan report is genuine ISO C UB at the
     targeted operation, and at whose site Frama-C emits no alarm. These rows are not
     `soundness_outside_iso_c`.
   - **Floating point.** Float witnesses on x86_64 follow IEC 60559 (C11 Annex F). A witness that
     needs an opt-in option is `reach:non-default`.
   - **Falsity by argument.** A proved statement whose falsity follows from the ACSL definitions,
     with a run that prints the facts the argument uses, meets the first rule; the ledger records
     it as shown by argument. A statement on the order of pointers to distinct objects does not:
     C11 6.5.8p5 leaves that order undefined, so such a proof is an ACSL inconsistency, not ISO C
     soundness (#173).
   - **Extensions.** A missing alarm on undefined behaviour inside a GNU extension stays
     `soundness_outside_iso_c` (#195).
7. **Test-oracle attribution (staged ablation).** Replace the prose allowlists in `dropin-integration/*/ptests_classification.json` by ablation in two tiers:
   - **Tier 1 (layer-level, mandatory):** for each of the 16 patch layers, verify that the set of ptest oracle changes it introduces equals the set attributed to it.
   - **Tier 2 (issue-level, selective):** for any issue credited with five or more oracle changes (for example `#243`, `#127`, `#402`), revert that issue's hunks (located through `ledger/hooks.json`) when cleanly separable and confirm the changes disappear. Where an issue shares overlapping hunks across layers (for example `plugins/wp/src/Cfloat.ml`, `src/lib/dune`, `plugins/wp/src/dune`), record it explicitly as `layer-attributed (entangled hunks)` rather than forcing broken partial reverts. Categories come from the defect's ledger impact.
8. **Public corrections, per batch after owner go-ahead.**
   - Deduplicate root causes **first** (closing/merging duplicate GitHub issues) before opening new issues for confirmed catalog rows that currently lack one, so the backlog shrinks rather than inflates.
   - GitHub: add `evidence:*`, `reach:*`, `impact:*` labels; drop `soundness` where step 6 fails; append a generated evidence block to each body.
   - Upstream: execute the owner-approved actions from step 1's triage table for all filed packages and merge requests, then triage drafted packages (`upstream-drafted`) in cohesive module-level batches.
9. Generate [`./DEFECT_CATALOG.md`](./DEFECT_CATALOG.md) from the ledger; finish [`../AGENTS.md`](../AGENTS.md) Section 1 (label taxonomy, no catalog row without an issue, root-cause dedup, upstream pacing).

**Exit gate (scheduled run):** all 87 `upstream-filed` issues triaged with owner sign-off; every ledger defect has an executed-run record with an image digest; after approved batches, the `soundness` label count on GitHub equals the ledger count; every non-identical test oracle is attributed by layer/issue ablation or listed publicly as unattributed.

## Phase 4 - Raise the shortlist

Everything not on the shortlist keeps its measured class. Its dummy-glue call sites are removed from the patches, and the hand-written fix that remains is described as "fix informed by a verified model".

| Step | Scope | Target |
| :--- | :--- | :--- |
| S1 | Eva value stack: `Ival_core`, `Fval_core`, `Offsetmap_core`, `Cvalue_core`, `Model_core`, `Hptmap_core` (the `abstract_interp/` files and `hptmap.ml`) | every Frama-C-facing exported operation Class `A1` (diff-only helpers split out or pruned) |
| S2 | Eight built-in Eva domains and their adapters under `dropin-integration/eva_plugins/` | Class `A2` (opt-in verified domains with zero native fallback), or `A1` if promoted to replace native domains; adapter work items fixed after the Phase 2 inventory |
| S3 | `cil-clight-bridge` certificate checker (`feat/verified-clight-cfg-lowering` and `fix/cil-clight-glue-hardening` already merged) | end-to-end claim stated as a measured certification rate over ptests and the real-world corpus |

Input for S1 from Phase 3 Step 7: in the Tier 1 ablation run of 2026-12-14 ([`./TEST_ORACLE_ATTRIBUTION.md`](./TEST_ORACLE_ATTRIBUTION.md)), the ptests time rises at `hptmap_kernel_patch`, a step that changes no test output, and stays at that level at most later steps (the per-step times are in its Tier 1 table). The cause is not investigated; S1 measures it before changing `Hptmap_core`.

Work per S1 core:

1. **API split and coverage closure.** Separate Frama-C-facing operations (`rocq/Extract.v`) from differential-test/proof-bridge helpers (moved to `rocq/ExtractDiff.v` so stage diff tests remain intact without inflating the Class A denominator). Every Frama-C-facing exported operation with no live execution is wired as a replacement, exercised by a new test, or pruned.
2. **Delete shadowed native bodies and fallback branches** (for example `forward_eq_int` still sits at fork `int_val.ml:551-554` although `forward_comp` is shadowed at line 1194), so Class `A1` is checkable mechanically by absence of native logic and fallback branches.
3. **Conversions & Frama-C runtime invariants.** Where representations coincide without breaking Frama-C's `Datatype.S_with_collections`, `Structural_descr` (`-save`/`-load` project marshaling), or weak-table hash-consing, alias the Frama-C type to the extracted type so `to_v`/`of_v` disappear. Where Frama-C runtime metadata requires distinct representations, keep thin conversions, state the relation in Rocq, and property-test round trips in-process through the existing `diff/` harness.
4. **Remaining native paths** on the same data (for example the small-set path in `int_set.ml`) are replaced or listed as a named limitation.
5. **Spec strength** as measured in Phase 5; add optimality lemmas only where upstream is precise and a "return top" mutant survives.

**Exit gate per core:** 100% of Frama-C-facing exported operations Class `A1` (or `A2` for opt-in S2 domains) in the rebuilt ledger; zero flagged sites in the wiring audit; fork CI green with no unexpected ptest regression; `-save`/`-load` project marshaling tests pass; `realworld-benchmark` wall-time and RSS overhead not worse than at `baseline-2026-12`.

## Phase 5 - Automated specification review

1. **Tautology, circularity, and section-assumption leakage scan** (`tools/specreview/scan.py`, extends the census): statements true of any function, hypotheses that restate the conclusion, concretisation branches that are `True` by default (for example `gamma_mem MTop`), closed examples counted as theorems, and **section-scoped `Hypothesis`/`Variable`/`Context` assumptions** (currently 21/67/7 commands) that leak as uninstantiated premises into exported soundness theorems (which `Print Assumptions` does not flag). Each hit is fixed, reclassified as an example, or recorded as a limitation. (`Extract Constant` realization auditing is already enforced in Phase 1 CI.)
2. **Mutation testing of specifications** (`tools/specreview/mutate.py`): mutate an exported operation's Rocq definition across two distinct mutant classes, rebuild with `tools/rocq_dev.ps1 check` under a timeout, and record which mutants the theorems reject:
   - **Soundness-breaking mutants** (return bottom, shift a bound off by one, swap a comparison, drop a guard): a surviving soundness-breaking mutant signals a **vacuous or circular specification** and fails the check until fixed or explained.
   - **Precision mutants** (return top, return an argument unchanged): a surviving "return top" mutant does not violate soundness and marks the operation **"soundness-only"** (informational).
   - Pilot on `ival-verified` first to measure rebuild cost; then the S1 cores (in full if the pilot budget allows, otherwise stratified sample), and a 10% sample elsewhere.
3. **Positive witnesses.** For each top-level soundness theorem on the shortlist, a generated `Example` instantiates all hypotheses on a concrete input from the recorded differential cases, showing the hypotheses are jointly satisfiable.
4. **Independent agent digests (advisory, shortlist-scoped).** For each stage on the **Phase 4 shortlist (S1, S2, S3)** first (expanding beyond the shortlist only if high-value), a fresh session with read-only access to the `.v` files and upstream OCaml writes `SPEC_DIGEST.md` from a fixed template; a second fresh session tries to falsify it. Findings go to `ledger/review/<stage>.json` and are printed in the generated README. They inform the classes but are not a gate.

**Exit gate:** the scan has zero unclassified hits (including section-assumption leaks); zero unexplained surviving soundness-breaking mutants on S1; a mutation report exists for every S1 operation covered by the pilot's budget, with coverage stated; positive witnesses compile; shortlist `SPEC_DIGEST.md` reviews completed.

## Phase 6 - Shared base image, ratchet, and scheduled recomputation

- **Prerequisite — unified Track B base image (moved up from Phase 7):** publish one shared Track B Docker base image replacing the 50 per-stage image builds, so scheduled multi-stage replay fits within runner disk and time budgets (via a sharded or per-stage matrix).
- **[`../AGENTS.md`](../AGENTS.md) Section 3:** headline counts are generated; theorems, lemmas, and examples are counted separately; a core call must receive live data (enforced by the wiring audit).
- **Scheduled recomputation:** each stage's `verify.sh` and `run_diff.sh` (sharded across the shared Track B image), then a from-scratch ledger that must equal the committed one. To confirm: runner disk/minute budget for the 4.9 GB Track B image on hosted runners. Fallback: a scheduled local run that uploads the reports with image digests.
- **Fork CI:** coverage build and wiring audit as required jobs (building on the `upstream-reassess.yml` repair done in Phase 2).
- **Ratchet:** gate on **Class A (`A1` + `A2`) operation count** and **zero regressions from A -> B/C/D** between `main` commits without a waiver entry (never ratchet raw total extraction roots, so intentional pruning in Phase 4 is allowed); waivers are rendered in the README.

**Exit gate:** three consecutive scheduled runs reproduce the committed ledger; the negative tests in the verification section fail CI as intended.

## Phase 7 - Maintainability

- Fold the 52 `*/rocq/verify.sh` scripts (43,000 lines) into `tools/verify/` plus a per-stage `stage.toml`; each stage keeps a short shim. Delete an old script only after old and new produce an identical `rocq_report.json`.
- Keep extracted `.ml`/`.mli` committed (the fork sync and the "identical to committed" gate need them) and mark them `linguist-generated`; move bulky JSON logs to release assets with hashes in the ledger.
- Root [`../README.md`](../README.md) under 150 lines; stage READMEs follow one template with the generated scope box first.

**Exit gate:** report equivalence on all 50 stages; host pytest and the scheduled run unchanged.

## Order of work

Phases 0, 1, and 2 are sequential (with `Extract Constant` allowlist gating in Phase 1 and `upstream-reassess.yml` repair in Phase 2). Phases 3 (starting with triage of the 87 `upstream-filed` issues), 4, and 5 start once Phase 2 lands and can run in parallel. The unified Track B base image precedes Phase 6; Phase 6 follows Phase 3; Phase 7 is last.

## Stage table

"Today" is the grep estimate from the assessment (functions referenced from hand-written fork code / exported `api_` operations); Phase 2 replaces it with measured classes. "Measured" means: publish the computed class, remove dummy-glue call sites, no raising work.

| # | Core | Today (estimate) | Target |
| ---: | :--- | :--- | :--- |
| 1 | `Ival_core` | 34 fns | A1 (S1) |
| 2 | `Fval_core` | 55 fns | A1 (S1) |
| 3 | `Offsetmap_core` | 55 fns | A1 (S1) |
| 4 | `Cvalue_core` | 91 / 165 | A1 (S1) |
| 5 | `Octagons_core` | 38 / 137 | A2/A1 (S2) |
| 6 | `Model_core` | 57 / 167 | A1 (S1) |
| 7 | `Engine_core` | 6 / 67 | Measured; interpreter is C |
| 8 | `Gauges_core` | 35 / 125 | A2/A1 (S2) |
| 9 | `RichEngine_core` | not in fork | D, stated |
| 10 | `Equality_core` | 36 / 131 | A2/A1 (S2) |
| 11 | `Multidim_core` | not in fork | D, superseded |
| 12 | `MemExec_core` | 5 / 34 | Measured |
| 13 | `MultidimGlue_core` | not measured | A2/A1 (S2) |
| 14 | `BitwiseOffsm_core` | not measured | A2/A1 (S2) |
| 15 | `SubdividedEval_core` | not measured | Measured |
| 16 | `Taint_core` | 36 / 141 | A2/A1 (S2) |
| 17 | `BuiltinsMem_core` | 8 / 49 | Measured |
| 18 | `SymbolicLocs_core` | 33 / 121 | A2/A1 (S2) |
| 19 | `LogicEval_core` | 16 / 64 | Measured |
| 20 | `InitScoping_core` | 18 / 43 | Measured |
| 21 | `Partitioning_core` | 1 / 78 | Measured |
| 22 | `Traces_core` | 10 / 111 | Measured |
| 23 | `Mthread_core` | 11 / 111 | Measured |
| 24 | `DomainProduct_core` | 5 / 48 | Measured |
| 25 | `BuiltinsFloat_core` | 14 / 36 | Measured |
| 26 | `EvalTransfer_core` | 5 fns | Measured |
| 27 | `InoutSign_core` | 43 / 113 | A2/A1 (S2, sign) |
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
| 47 | `Hptmap_core` | 36 fns | A1 (S1) |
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
- Negative tests for the gates themselves: hand-edit one README number, introduce one unallowlisted `Extract Constant` stub, re-point one core call at a constant, add a fallback branch to an `A1` site, and relabel one probe-only defect as soundness; each must make CI fail.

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
6. **Early `Extract Constant` realization gate.** Originally scoped to Phase 5 (`Z.sqrtrem => "(fun a -> (a, a))"` appears in 23 `Extract.v` files); promoted to a Phase 1 CI allowlist gate covering all `Extract Constant` / `Extract Inlined Constant` / `Extract Inductive` directives.
7. **Where freshness is enforced.** The ledger and generated-block checks run on `main` and on
   `align/*` branches (including PRs targeting `main` from `align/*` via `github.head_ref`).
   Feature branches may not edit root files, so they could not refresh the blocks; the merge to
   `main` rebuilds, renders and checks.
8. **Phase 0 gate is not met yet (updated 2026-12-12).** `fix/cil-clight-glue-hardening` and
   `feat/verified-clight-cfg-lowering` are merged and synced, but `feat/p384-case-study` is still
   open and `ledger/claims_inventory.json` covers only the generated blocks (9 surfaces pending).
9. **2026-12-12 plan-audit fixes (integrated above):**
   - Split Class A into `A1` (replaces default upstream, thin marshaling adapter, no fallback branch)
     and `A2` (opt-in verified domain/plugin with zero native fallback) to resolve the S2 contradiction.
   - Broke the cross-repo git-SHA cycle by keying fork coverage/wiring artifacts to the content hash
     of extracted cores + patches (`VERIFIED_MANIFEST.json` digest) rather than `HEAD`.
   - Fixed Phase 1 scope to cover non-generated root `README.md` prose, non-stage pillars
     (`cil-clight-bridge`, `wp-why3-proofcheck`, `realworld-benchmark`, case studies), fork
     `README.md`, `ci.yml` PR trigger (`github.head_ref`), and the Phase 1 `Extract Constant` gate.
   - Updated Phase 2 for all 14 fork core directories, the 2 duplicated modules (`bitwise_offsm_rocq.ml`,
     `inout_sign_core_rocq.ml`), `verified-*` domain harness execution, `.cmt` (`Typedtree`) wiring
     audit, generated `.mli` wrappers as preferred coverage counter, and early `upstream-reassess.yml`
     repair.
   - Updated Phase 3 to triage the 87 `upstream-filed` issues first, require UB-free ISO C
     (`ASan`/`UBSan`) in the soundness oracle, specify `evidence:probe`/`reach:api-only`/`impact:api-invariant`
     labeling, stage ablation (layer-level then cleanly separable issues), and deduplicate before
     opening new issues.
   - Updated Phase 4 to separate Frama-C API exports (`Extract.v`) from diff-only helpers
     (`ExtractDiff.v`) and require `-save`/`-load` + RSS checks alongside `realworld-benchmark`.
   - Updated Phase 5 to check section-assumption (`Hypothesis`/`Variable`/`Context`) leakage,
     distinguish soundness-breaking mutants from precision ("return top") mutants, and scope
     independent agent digests to the Phase 4 shortlist first.
   - Moved the unified Track B base image ahead of Phase 6 and scoped the ratchet to Class A counts
     and zero `A -> B/C/D` regressions rather than raw total extraction roots.
10. **Phase 3 step 1, owner decisions on the triage of the filed packages (2026-12-13).** The triage
    is `../frama-c/docs/upstream/frama-c/triage-filed-packages-2026-12-12.md`.
    - Batch 1 (close pub/frama-c!130, close GitHub #3, #4 and #229 as fixed upstream, `#277` and
      `#376` to `upstream-drafted`) and Batch 4a (tracking-label and link corrections, status lines
      of 80 issue bodies, `soundness` removed from 21 issues) were approved and executed on
      2026-12-13.
    - Batch 4b (`evidence:*`, `reach:*`, `impact:*`) waits until the ledger imports the triage runs
      and computes those labels. Batch 3 (upstream text amendments) waits for the driver reruns, so
      each merge request is amended once; pub/frama-c!115 is not amended.
    - The proved-false-statement, missing-alarm and floating-point rules are written into step 6.
    - Package 194 drops its `Typed+cast` item (`#178`) and its pointer-to-pointer item (half of
      `#177`) before pub/frama-c!124 is amended.
    - Where a reproducer does not show the value or the path, a minimal driver is written and run
      offline before the class is set. A row is downgraded only when no clean command-line witness
      exists (`reach:api-only`). A volatile access a native run cannot observe is recorded from the
      generated assembly.
    - Rebasing E-ACSL packages 24 and 238 onto upstream `a810fbaa11` is deferred.
    - AGENTS.md Section 1 stays: no severity label is assigned by hand.
11. **Phase 3 steps 4 to 8, closing pass of 2026-12-14 (`align/phase-3-close`).**
    - **Generated row cases.** `tools/ledger/row_cases.py` writes into a generated block of
      `ledger/package_cases.toml` one case for each ledger row that has an issue and a committed
      `frama-c` command line with an output check. `package_runs.py` stages them from the tracked
      files, runs them in one offline container (`framac-dropin-src:local`, the three sanitizer
      configurations of the hand cases) and judges them with the rules of step 6 (`judge_row`); each
      case records what it decided (`decision`). A generated case never meets `printer-diff` or
      `monitor-accepts`, and decides nothing where its stage's checks state no claim a run can refute
      or the stage commits no execution that could refute it: such an issue gets `evidence:cli` and
      no impact. Where hand cases classify an issue, its generated cases only calibrate them and give
      no class; all four calibration cases have the rule `run-violates`, so the other rules are not
      calibrated by them.
    - **Issue classes.** `ledger/issues.json` (`tools/ledger/issue_classes.py`, written by
      `build_ledger.py`) computes the class of every issue of the snapshot: from its cases, from rows
      that only a probe shows, or from a Rocq statement its body names (bare or as
      `<file>.<statement>`) whose stage's proof replay passed.
    - **Executed-run records.** Every defect row carries `run_records`: each run on record for it
      (the ledger's reproducer runner, a hand or generated case, the replay of its stage) with the
      image digest, date and outcome. Most rows hold only the replay of their stage.
    - **Dedup.** `tools/ledger/dedup_sites.py` resolves the first upstream reference of each issue
      body in the upstream tree at `438c6df4c2` and writes `ledger/issue_dedup.json`. It reads the
      bodies with `gh`; the repository commits only their digests, so the plan is reproduced from a
      fresh read, not from committed files. Issues of one function at lines apart are listed for
      review and not closed; a group with two issues filed upstream is held.
    - **Evidence blocks and the batch.** `tools/ledger/render_issue_evidence.py` renders the block of
      step 8 from committed files; `tools/ledger/issue_batch.py` plans the GitHub batch (dry run,
      with `--skip closures,unconfirmed,bodies` to leave a kind out) and posts an approved plan with
      `--apply`, then reads every issue back.
    - **Owner request of 2026-12-14, applied by the batch once approved.** `soundness` is removed from
      every issue whose computed impact is not `soundness`, including the issues for which no impact
      is computed; the computed `evidence:*` and `reach:*` labels also go on unconfirmed issues; an
      open issue carries `unconfirmed` exactly when the ledger does not confirm it. AGENTS.md
      Section 1 is amended to match.
12. **Phase 3 closed (owner ruling of 2026-12-14, recorded on `align/phase-3-bookkeeping`).**
    - **The batch of step 8.** The owner approved the plan computed on `align/phase-3-close` with
      `--close 93`. It was computed again, identical, on `main` at `1be0b6f`, and
      `issue_batch.py --apply` posted it on 2026-12-14, issue `#387` first as a canary. It created the taxonomy labels the repository lacked, set the computed `evidence:*`,
      `reach:*` and `impact:*` labels and `unconfirmed`, removed `soundness` from every issue whose
      computed impact is not `soundness`, and appended the evidence block to every issue the ledger
      covered. The plan computed again after the apply had no action left. `#93` was closed as a
      duplicate of `#125`. The other 9 closures of the dedup plan were declined. The snapshot of
      2026-12-14 (`ledger/snapshots/github_issues.json`, merged in `4681139`) records the issues as
      posted.
    - **Dedup rulings.** `ledger/issue_dedup_rulings.toml` records the owner's rulings on the dedup
      plan. `dedup_sites.py` lists a declined pair under `declined` in `ledger/issue_dedup.json` and
      plans no closure for it; `issue_batch.py --close` refuses it. A ledger row whose source names an
      issue closed as a duplicate takes the canonical issue and keeps the closed one as
      `issue_closed_as_duplicate`: `logic-eval-verified:live_inactive_behavior_invalid`, whose report
      names `#93`, is now a row of `#125` and carries the class that `#125`'s cases compute. Closed
      `#93` has no row left, so the ledger computes no label for it. The next batch would remove
      `evidence:proof` from `#93` and replace the evidence block of `#125`; nothing was posted for
      this change.
    - **Exit gate.** The owner ruled the gate met. Clause by clause:
      - Filed issues triaged with owner sign-off: the decisions of 2026-12-13 (amendment 10).
      - Executed-run records: each of the `491` rows of the ledger has a run record with an image
        digest (`ledger/summary.json`, `defects.run_records`). `279` rows hold only the replay of
        their stage, and `2` rows (`engine-verified:bug_alarmset_combine_noncanonical`,
        `engine-verified:bug_stale_status_after_tuning_revert`) hold only a failed record.
      - `soundness` label count: `92` issues carry it in the snapshot of 2026-12-14, and the ledger
        computes `92`.
      - Test-oracle attribution: Tier 1 (`ledger/ablation.json`) and Tier 2
        (`ledger/ablation_tier2.json`) ran on 2026-12-14 against `verified-main` at `bf6e752`. The
        outputs no ablation attributes are listed in
        [Unattributed changes](./TEST_ORACLE_ATTRIBUTION.md#unattributed-changes).
      - The gate names a scheduled run. None exists before Phase 6, so the gate was checked by runs
        started by hand.
    - The freeze of AGENTS.md Section 7 stayed in place until Phases 4–7 completed.
13. **Phases 4–7 closed and Alignment Freeze lifted (2026-12-16).**
    - **Phase 4** (PRs `#466`, `#469`, `#470`): S1 Eva value/memory stack (`Ival`, `Fval`, `Offsetmap`, `Cvalue`, `Model`, `Hptmap`), S2 built-in Eva domains, and S3 `cil-clight-bridge` corpus certification rate raised and synced with the verified fork (`403` Class A operations: `246` A1 + `157` A2).
    - **Phase 5** (PRs `#460`, `#461`, `#471`): automated specification scan, mutation reports, S1 positive witnesses (0 misses across all 6 S1 stages), and refreshed shortlist `SPEC_DIGEST.md` reviews closed with 0 stale entries.
    - **Phase 6** (PR `#472`, `d8b93b6`): unified Track B base image across all 52 Dockerfiles, Class A liveness ratchet (`tools/ledger/ratchet.py`), negative gate tests, and 3/3 consecutive clean 50-stage offline recomputation runs recorded.
    - **Phase 7** (PR `#473`, `6faff74`): 50 `rocq/verify.sh` scripts unified into `tools/verify/` + per-stage `stage.toml` shims with full offline replay, and extracted `.ml`/`.mli` files marked `linguist-generated` in `.gitattributes`.
    - **Freeze lifted:** Owner lifted the Alignment Freeze in [`../AGENTS.md`](../AGENTS.md) Section 7 on 2026-12-16. Permanent computed-claim discipline and CI gates remain active.
