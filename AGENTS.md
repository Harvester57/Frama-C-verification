# Frama-C-Verification Workspace Rules

## 1. Bug Tracking & Upstream Frama-C Bug Reporting

- Whenever formal verification or differential testing in this repository uncovers a confirmed Frama-C defect (soundness bug, crash, or precision defect), **immediately open a GitHub issue** on `Harvester57/Frama-C-verification` (using `gh issue create`) without asking first, for ease of tracking.
  - Check existing GitHub issues first to avoid duplicates.
  - Apply the labels `bug`, `unconfirmed`, and one of `upstream-pending`, `upstream-drafted`, or `upstream-filed` (create the `unconfirmed` label first if it does not exist). Do **not** apply `soundness` or any other severity label: until the defect ledger of [`./docs/ALIGNMENT_PLAN.md`](./docs/ALIGNMENT_PLAN.md) Phase 3 is on `main`, severity is not assigned by hand.
  - A defect is **confirmed** only when its reproducer has been executed on stock Frama-C and its control case passes. State in the issue which evidence exists: a C file and command line run on stock Frama-C, an OCaml probe calling the function directly, or a Rocq proof only.
  - Include the domain, defect identifier, failure class, upstream file/line references, concrete witness/reproducer, observed Frama-C behavior vs. verified behavior, Rocq negative-witness theorem(s), and upstream tracking status/links.
  - Once a bug is packaged or filed upstream on GitLab, update its GitHub issue labels and link the upstream package/MR/issue.
- Do **not** create ad-hoc upstream bug report files inside `Frama-C-Verification`.
- After tracking the bug in a GitHub issue, decide with the owner what to report upstream. Package, validate, and report all upstream Frama-C bugs in `c:/Users/Florian/OneDrive/Documents/Dev/frama-c/docs/upstream/frama-c/` following the `/upstream-bug-report` skill at `c:/Users/Florian/OneDrive/Documents/Dev/frama-c/skills/upstream-bug-report/SKILL.md`.
- When packaging multiple defects for upstream Frama-C, combine defects that share the same root cause or upstream module into a single cohesive upstream package rather than filing separate per-symptom reports.
- Run all mandatory validation gates (`python tools/upstream_audit/file_upstream.py check NN`, `python tools/check_generated_text.py`, and the upstream filing/docs pytest suites) in the `frama-c` repo before handoff.
- Never file, comment, edit, or push upstream to GitLab without explicit owner go-ahead.

## 2. Offline Docker Execution Under Docker VMM on OneDrive

- Under Docker Desktop's Docker VMM hypervisor on Windows OneDrive paths, `-v` host bind mounts can hang indefinitely under heavy I/O (`dune build`, `why3`, `ocamlopt`).
- For **final verification and differential runs**, always execute offline (`--network=none`) ephemeral containers using `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f`.
- Copy inputs into a writable container path (for example, `cp -r /tmp/src /tmp/work`) when running inside non-root `opam` images so extraction and report writes do not hit root-ownership permission errors.
- For **interactive Rocq proof iteration**, use `.\tools\rocq_dev.ps1` (`init` once to precompile sibling theories in a warm `--network=none` container, `check <domain> <File.v>` for incremental `.vo` builds, `stop` when done) instead of rebuilding sibling theories from scratch on every edit.
- Always bound incremental Rocq `dune build` / `coqc` commands with a `timeout` guard (e.g., 60-120s) so runaway tactic or reduction loops in `rocqworker` fail fast instead of hanging at 100% CPU.
- Always clean up temporary and dev containers (`.\tools\rocq_dev.ps1 stop <domain>` / `docker rm -f`) before concluding a session so stopped containers do not accumulate.

## 3. Unified Formal Verification Stack & Hygiene

- Standardize all verified domains on Track B (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`) with identical Dockerfile `RUN` layers before `LABEL` for Docker layer-cache sharing.
- Link C99 semantics bridges directly to upstream `coq-compcert.3.18` modules (`compcert.lib.*`, `compcert.common.*`) with zero manual CompCert mirrors.
- Never edit by hand the text between `<!-- BEGIN GENERATED: ... -->` and `<!-- END GENERATED: ... -->` in `README.md`, `docs/DEFECT_CATALOG.md`, `docs/TCB_AND_BRIDGES.md` or `docs/verification_map.html`. Run `python tools/ledger/build_ledger.py`, then `python tools/ledger/render_docs.py`, and keep `--check` of both passing. A figure enters a generated block only when a file committed in this repository reproduces it; register new stages in `ledger/stages.toml`.
- Outside its generated blocks the root `README.md` carries no figures (counts, rates, timings, sizes). Figures of a companion directory (`cil-clight-bridge`, `wp-why3-proofcheck`, `realworld-benchmark`, case studies) enter it only through the generated `companions` block, which copies named fields of a committed JSON report: register the report and its fields in `COMPANION_REPORTS` (`tools/ledger/ledgerlib.py`) and word them, without adjectives, in `COMPANIONS` (`tools/ledger/render_docs.py`). A companion with no registered report is described and linked, with no figure. `python tools/ledger/render_docs.py` lists the hand-typed figures of the other `docs/` files in `ledger/claims_inventory.json`; a Markdown file added outside the directories that already have a rule there (`*-verified/`, `dropin-integration/`, the companion directories, `docs/PLAN_*.md`) needs one in `tools/ledger/claims.py`.
- Every extraction directive (`Extract Constant`, `Extract Inlined Constant`, `Extract Inductive`) needs a verdict, and `python tools/ledger/check_extraction.py` must pass on every branch. A new or changed realization of a standard-library function over `positive`, `N`, `Z` or `nat` is run against Rocq with `python tools/ledger/realization_probe.py --image <a Track B image>` (offline container, Section 2), and the refreshed `ledger/extraction_probe.json` is committed; any other realization needs a reviewed entry in `ledger/extraction_allowlist.toml`. Both files may be edited on the branch that changes the directive. Do not write a realization that does not compute its Rocq definition. Do not add a `[[findings]]` entry (a recorded use of such a realization), an `[[unsettled]]` entry (a use the OCaml text cannot attribute) or a `[[libraries]]` entry (an `ExtrOcaml*` library accepted by name) without telling the owner.
- After changing a stage's `rocq/` or `diff/` files, replay its scripts offline (Section 2) with `python tools/ledger/replay_stage.py`: `--refresh-extracted --dependents <stage>` rebuilds the stage and every stage whose build reads it and brings the fresh extraction back; read the extraction changes it lists (a changed line of an existing definition is a use site that changed), then run it again with `--record`, and with `--diff --record`. The record is `ledger/replay.json`; the ledger counts an entry only while the inputs it names are unchanged, so an edit without a replay shows in the generated blocks as a script whose inputs changed. A script that does not pass is recorded as it ended: do not edit a report, the record or a harness expectation to turn it into a pass.
- Each stage `README.md` opens with a generated `scope` block. Its sentences come from `ledger/scope.toml` (what the model covers, what stays outside it), written from the stage's own Rocq sources; a new stage needs an entry there, and `tools/ledger/scope.py` checks every file and definition the entry names against the tree.
- `ledger/snapshots/external_surfaces.json` is the committed copy of the public surfaces outside this repository (the fork `README.md`, GitHub labels, upstream package texts). Refresh it with `python tools/ledger/snapshot_surfaces.py` after a fork sync or a label change; it is read, never edited by hand.
- The hook tables of `dropin-integration/*/TCB_AUDIT.md` (which upstream function is routed to which extracted function) are rendered from `ledger/hooks.json`: change a cell there, then run `python tools/ledger/build_ledger.py` and `python tools/ledger/render_docs.py`. A row records what a patch is meant to call. It is not evidence that the call runs: do not derive a class, a count of live operations or the word "live" from these tables.
- Enforce across every verified domain: zero `Admitted`, zero custom axioms (`Print Assumptions` audited in `verify.sh`), zero `Obj.magic` / `assert false` / `==` / mutable references in extracted OCaml, zero `.lia.cache`/`.nia.cache`/`.nra.cache` files in the repo, LF line endings, explicit `./` or `../` Markdown relative links, and zero emojis.

## 4. Context & Token Hygiene

- During interactive proof iteration, compile only the edited `.v` file incrementally via `.\tools\rocq_dev.ps1 check <domain> <File.v>`; reserve full `verify.sh` runs for milestone and final clean checks.
- Never dump full build logs, extracted `.ml`/`.mli` files, or `rocq_report.json` into stdout; redirect verbose command output to a temp file and inspect only errors or the last 40 lines.
- For files over 300 lines, search first and read only the targeted line range needed for the current lemma or definition. Keep new `.v` modules modular (prefer splitting before a file exceeds ~1,500 lines).
- Delegate read-heavy upstream Frama-C OCaml and CompCert `.v` exploration to read-only subagents so raw source dumps stay out of the main proof thread.

## 5. Parallel Worktrees & Multi-Agent Handoffs

- Develop every new domain or isolated stage on a dedicated branch (`feat/<domain>-verified`) inside a sibling git worktree (`../Frama-C-Verification-<slug>`) branched from `main`.
- Maintain strict zero file overlap on feature worktree branches: do **not** edit any sibling `*-verified/` directory, root `README.md`, or root `pyproject.toml` on a feature branch; perform root integration only on `main` when merging.
- Alignment work ([`./docs/ALIGNMENT_PLAN.md`](./docs/ALIGNMENT_PLAN.md)) uses `align/<phase>` branches. They may make mechanical cross-stage edits, but only while no feature branch is open.
- When drafting handoff prompts for **Claude/Opus**, do **not** use `/swarm` (unsupported by Opus); instruct it to create and work inside its own git worktree directly. Reserve `/swarm` for Antigravity sessions.

## 6. Verified Frama-C Fork Synchronization (`../frama-c-verified`)

- The live, directly compilable verified Frama-C fork lives at `c:/Users/Florian/OneDrive/Documents/Dev/frama-c-verified` (remote `origin`: `Harvester57/Frama-C-verified-fork`, default branch `verified-main`; remote `upstream`: `https://git.frama-c.com/pub/frama-c.git`; branch `master`: clean upstream tree snapshots).
- Maintain a strict one-way provenance flow: `Frama-C-Verification` is the sole source of truth for Rocq proofs, extracted `*_core_rocq.ml(i)` files, and audited shims. Never hand-edit extracted OCaml files inside `frama-c-verified`.
- Whenever an already-wired core, shim, adapter, or `dropin-integration/` layer is modified on `main`, or whenever a newly verified block is wired into Frama-C, synchronize `frama-c-verified` before finishing:
  1. In `frama-c-verified` (on `verified-main` or a short-lived `wire/<subsystem>` branch), run `python verified/scripts/sync_from_verification.py --verification-repo ../Frama-C-Verification` (updating `sync_from_verification.py` and `run_fork_assessment.py` as well when wiring a new core or subsystem).
  2. Run `python verified/scripts/audit_manifest.py` to confirm all `VERIFIED_MANIFEST.json` SHA-256 checksums, extraction hygiene (`0` `Obj.magic`/`assert false`/`==`/mutable refs), disjoint patched files, and LF line endings pass.
  3. Build and validate offline inside `framac-dropin-src:local` (`--network=none` + `docker cp`, never `-v` bind mounts on OneDrive): `opam exec -- dune build @install`, `opam exec -- dune install --release`, and `opam exec -- python3 verified/scripts/run_fork_assessment.py --ptests`.
  4. Run `python3 verified/scripts/render_readme.py`: the figures of `frama-c-verified/README.md` sit in generated blocks computed from `verified/VERIFIED_MANIFEST.json` and the assessment's own lists. Do not type a count into that file by hand, and keep `render_readme.py --check` passing. Then refresh this repository's copy of the public surfaces with `python tools/ledger/snapshot_surfaces.py`.
  5. Commit and push `verified-main` to `origin` and verify `Verified Fork CI` (including the `:official` and `:verified`/`:latest` GHCR Docker builds) passes.
- To advance the fork's clean `master` branch to a newer upstream Frama-C commit without pulling CEA's deleted 2014 301 MB historical blob (which GitHub rejects), always run `python verified/scripts/sync_upstream_master.py --push` inside `frama-c-verified` (and check `.github/workflows/upstream-reassess.yml` for automated 3-way merge and assessment results).

## 7. Alignment Freeze

- The owner approved [`./docs/ALIGNMENT_PLAN.md`](./docs/ALIGNMENT_PLAN.md) on 2026-12-11. Until the owner lifts this freeze (planned once the exit gate of its Phase 2 is met on `main`), do **not** start a new verified stage, case study, bridge, or drop-in layer.
- The branches open on that date (`feat/p384-case-study`, `feat/verified-clight-cfg-lowering`, `fix/cil-clight-glue-hardening`) may finish and merge under the existing rules.
- Do not describe an operation as "wired live", a defect as "confirmed", or an issue as "eliminated" in any document unless the ledger under `ledger/` computes it.
