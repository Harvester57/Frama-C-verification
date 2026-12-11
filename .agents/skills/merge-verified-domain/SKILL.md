---
name: merge-verified-domain
description: >-
  Audit, commit, and merge completed verified-domain git worktrees into main,
  clean up temporary worktrees/branches/Docker containers, and synchronize root
  pyproject.toml and README.md totals and defect tables. Use when checking
  worktree merge readiness, integrating a finished *-verified/ stage into main,
  or updating root README.md after merging domains.
---

# Merge Verified Domain Worktrees

Follow this checklist when auditing and integrating one or more completed `*-verified/` feature worktrees into `main`.

## 1. Audit Readiness per Worktree

For each feature worktree (`git worktree list`), verify before merging:

1. **Rocq verification gates**: `<domain>/reports/rocq_report.json` exists and reports 6/6 gates passing, `0` `Admitted`, and `0` custom axioms.
2. **Differential & C99 oracle**: `<domain>/reports/diff_report.json` exists and passes live Frama-C + C99 oracle checks.
3. **Required documentation**: `<domain>/README.md` and `<domain>/TCB_AUDIT.md` exist, use explicit `./` or `../` relative links, LF line endings, and zero emojis.
4. **Host tests**: Run `pytest <domain>/tests` inside the worktree and confirm all tests pass.
5. **Plan-deviation audit**: If `docs/PLAN_<DOMAIN>_VERIFIED.md` exists, compare delivered modules/theorems against the plan. Flag any soundness or missing-theorem gaps before merging; minor implementation deviations with candid TCB documentation are acceptable.
6. **GitHub defect tracking**: Confirm every live Frama-C defect uncovered by the domain has an open issue on `Harvester57/Frama-C-verification` (create any missing issues per `AGENTS.md` Section 1).

## 2. Commit, Merge, and Clean Up

1. If a ready worktree has uncommitted files, commit them on its feature branch (`feat/<domain>-verified`).
2. On `main` in the primary checkout, merge the feature branch cleanly (verify zero edits leaked into sibling `*-verified/` directories).
3. Remove the temporary worktree and merged local branch:
   - `git worktree remove <worktree-path>`
   - `git branch -d feat/<domain>-verified`
4. Remove leftover dev or exited Docker containers for the merged domain (`.\tools\rocq_dev.ps1 stop <domain>` and prune exited ephemeral containers).

## 3. Integrate Root Configuration and `README.md`

1. Add `<domain>/tests` to **both** `testpaths` and `[tool.ruff].src` in root `pyproject.toml`.
2. Update **all** synchronized sections of root `README.md` in one pass so counts never drift:
   - **Opening paragraph**: stage count and concise grouped list of verified domains.
   - **Aggregate totals paragraph**: total exported operations (verified + `_upstream` models) and total machine-checked Rocq statements (Theorems + Lemmas).
   - **Domain overview table**: add the new stage row with explicit `./` relative links.
   - **Concrete Payoff Already Demonstrated**: update total defect counts (soundness / crashes / precision) and breakdown table.
   - For companion case studies, bridges, or benchmarks (non-`*-verified/` directories), add a bullet under `Live Integration, Compiler Bridge & Benchmarks` and update the `Quick Start` test path list instead of altering the 50-stage counts or `docs/verification_map.html`.
3. Keep the opening and summary paragraphs concise and readable (avoid run-on enumerations).
4. Synchronize `docs/verification_map.html` (the `SUMMARY`, `MODULES`, and `ROADMAP` blocks inside `/* === BEGIN SYNCED DATA === */`) with the updated `README.md` stage count, operations, statements, defects, live drop-in counts, and remaining soundness-critical LoC.

## 4. Final Verification Gate

1. Commit the root `pyproject.toml` / `README.md` synchronization changes on `main` **before** running root `pytest` (`dropin-integration/tests/test_dropin_integration.py::test_root_files_untouched_on_feature_branch` diffs the working tree against `merge-base(HEAD, main)` and fails if root files have uncommitted edits).
2. Run root `pytest -n auto`, `ruff check`, `ruff format --check`, and `mypy` on `main` and confirm all suites pass (note: `wp-why3-proofcheck/tests` requires `MYPYPATH=wp-why3-proofcheck` when type-checking all test dirs together).
3. Check `git status` to ensure zero `.lia.cache`/`.nia.cache`/`.nra.cache` or scratch artifacts were staged.

## 5. Synchronize Verified Frama-C Fork (`../frama-c-verified`)

Whenever the merged change modifies any core, shim, adapter, or patch already integrated into `c:/Users/Florian/OneDrive/Documents/Dev/frama-c-verified` (or introduces a new verified block to wire into the fork):

1. In `../frama-c-verified` (on `verified-main` or a `wire/<subsystem>` branch), sync extracted cores, shims, adapters, regression suites, and `verified/VERIFIED_MANIFEST.json`:
   - `python verified/scripts/sync_from_verification.py --verification-repo ../Frama-C-Verification`
   - `python verified/scripts/audit_manifest.py`
2. If wiring a new block beyond the existing Drop-In v3 set, extend `sync_from_verification.py`, `run_fork_assessment.py`, `ptests_classification.json`, and `frama-c-verified/README.md` accordingly.
3. Validate offline in `framac-dropin-src:local` (`--network=none` + `docker cp`, never `-v` on OneDrive): `dune build @install`, `dune install --release`, and `python3 verified/scripts/run_fork_assessment.py --ptests`.
4. Commit and push `verified-main` to `origin` (`Harvester57/Frama-C-verified-fork`) and confirm `Verified Fork CI` (including the `:official` and `:verified`/`:latest` GHCR container builds) passes.
