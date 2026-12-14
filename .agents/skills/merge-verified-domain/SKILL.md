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
   A report file shows that a script once passed, not that it passes on this tree. Replay both scripts of the stage offline with `python tools/ledger/replay_stage.py --image rte-rocq:local <domain>` and `python tools/ledger/replay_stage.py --diff --image framac-dropin-src:local <domain>`; a status other than `passed` (`failed`, `stale`, `timeout`, `error`) blocks the merge until it is fixed or reported to the owner. `stale` means the script rewrote the committed extraction: read the listed differences before accepting them.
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
2. Register a new `*-verified/` stage in `ledger/stages.toml` (number, core, directory, pillar, scope, links). Do **not** type counts anywhere: the generated blocks of root `README.md`, `docs/DEFECT_CATALOG.md`, `docs/TCB_AND_BRIDGES.md` and `docs/verification_map.html` (between `<!-- BEGIN GENERATED: ... -->` and `<!-- END GENERATED: ... -->`) are never edited by hand.
3. After **every** merge into `main` (stages, companions, patches, or catalog edits alike; the catalog's hand-written rows are edited in `ledger/catalog_rows.md`, and `docs/DEFECT_CATALOG.md` is generated in full), run `python tools/ledger/build_ledger.py`, then `python tools/ledger/render_docs.py`, and commit the regenerated `ledger/` files and documents on `main`. Both commands must pass with `--check` afterwards. The freshness check is enforced on `main` and `align/*` branches only, because feature branches may not edit root files.
4. For companion case studies, bridges, or benchmarks (non-`*-verified/` directories), update the `Quick Start` test path list and add the companion to `COMPANIONS` in `tools/ledger/render_docs.py` (title and a description without figures). Its figures reach the root README only through the generated `companions` block: register the committed JSON report and the fields to copy in `COMPANION_REPORTS` (`tools/ledger/ledgerlib.py`) and word each field once, without adjectives. The build stops when a registered report or field is missing.
5. Run `python tools/ledger/check_extraction.py`. A stage that adds or changes an extraction directive needs a verdict for it: a probe record in `ledger/extraction_probe.json` (`python tools/ledger/realization_probe.py --image <a Track B image>`, offline container) for a standard-library function over `positive`, `N`, `Z` or `nat`, or a reviewed entry in `ledger/extraction_allowlist.toml` for anything else. A realization that does not compute its Rocq definition is not merged; tell the owner instead of recording it under `[[findings]]`.
6. Record the replay on `main`: `python tools/ledger/replay_stage.py --image rte-rocq:local --dependents <domain> --record`, then the same with `--diff --image framac-dropin-src:local`. `--dependents` adds every stage that compiles the merged stage's theories, since a change there can break their proofs or change their extraction. Run one `--record` command at a time (each rewrites `ledger/replay.json`), with a low `--jobs` for the differential scripts (some time provers), and rerun alone any stage that did not pass before accepting its entry. A script that still does not pass is recorded as it ended; do not edit a report, the record or a harness expectation to turn it into a pass. Then repeat step 3.
7. Do not describe an operation as "wired live", a defect as "confirmed", or an issue as "eliminated" unless the ledger computes it (`AGENTS.md`, Section 7). `docs/verification_map.html` takes all of its data from the ledger (its `dashboard-data` block); its markup and script carry no figure, and a test rejects one. Rendering also refreshes `ledger/claims_inventory.json`, which lists the hand-typed figures of `docs/`; commit it with the generated blocks.

## 4. Final Verification Gate

1. Commit the root `pyproject.toml` / `README.md` synchronization changes on `main` **before** running root `pytest` (`dropin-integration/tests/test_dropin_integration.py::test_root_files_untouched_on_feature_branch` diffs the working tree against `merge-base(HEAD, main)` and fails if root files have uncommitted edits).
2. Run root `pytest -n auto`, `ruff check`, `ruff format --check`, and `mypy` on `main` and confirm all suites pass (note: `wp-why3-proofcheck/tests` requires `MYPYPATH=wp-why3-proofcheck` when type-checking all test dirs together).
3. Check `git status` to ensure zero `.lia.cache`/`.nia.cache`/`.nra.cache` or scratch artifacts were staged.

## 5. Synchronize Verified Frama-C Fork (`../frama-c-verified`)

Whenever the merged change modifies any core, shim, adapter, or patch already integrated into `c:/Users/Florian/OneDrive/Documents/Dev/frama-c-verified` (or introduces a new verified block to wire into the fork):

1. In `../frama-c-verified` (on `verified-main` or a `wire/<subsystem>` branch), sync extracted cores, shims, adapters, regression suites, and `verified/VERIFIED_MANIFEST.json`:
   - `python verified/scripts/sync_from_verification.py --verification-repo ../Frama-C-Verification`
   - `python verified/scripts/audit_manifest.py`
2. If wiring a new block beyond the existing Drop-In v3 set, extend `sync_from_verification.py`, `run_fork_assessment.py`, `ptests_classification.json`, accordingly; the figures of `frama-c-verified/README.md` are generated (`python3 verified/scripts/render_readme.py`, checked by `--check` in the fork CI) and are not typed by hand.
3. Validate offline in `framac-dropin-src:local` (`--network=none` + `docker cp`, never `-v` on OneDrive): `dune build @install`, `dune install --release`, and `python3 verified/scripts/run_fork_assessment.py --ptests`.
4. Commit and push `verified-main` to `origin` (`Harvester57/Frama-C-verified-fork`) and confirm `Verified Fork CI` (including the `:official` and `:verified`/`:latest` GHCR container builds) passes.
