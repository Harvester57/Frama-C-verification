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

1. Add `<domain>/tests` to `testpaths` in root `pyproject.toml`.
2. Update **all** synchronized sections of root `README.md` in one pass so counts never drift:
   - **Opening paragraph**: stage count and concise grouped list of verified domains.
   - **Aggregate totals paragraph**: total exported operations (verified + `_upstream` models) and total machine-checked Rocq statements (Theorems + Lemmas).
   - **Domain overview table**: add the new stage row with explicit `./` relative links.
   - **Concrete Payoff Already Demonstrated**: update total defect counts (soundness / crashes / precision) and breakdown table.
3. Keep the opening and summary paragraphs concise and readable (avoid run-on enumerations).
4. Synchronize `docs/verification_map.html` (the `SUMMARY`, `MODULES`, and `ROADMAP` blocks inside `/* === BEGIN SYNCED DATA === */`) with the updated `README.md` stage count, operations, statements, defects, live drop-in counts, and remaining soundness-critical LoC.

## 4. Final Verification Gate

1. Run root `pytest` on `main` and confirm all suites pass.
2. Check `git status` to ensure zero `.lia.cache`/`.nia.cache`/`.nra.cache` or scratch artifacts were staged.
