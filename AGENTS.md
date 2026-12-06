# Frama-C-Verification Workspace Rules

## 1. Bug Tracking & Upstream Frama-C Bug Reporting

- Whenever formal verification or differential testing in this repository uncovers a confirmed Frama-C defect (soundness bug, crash, or precision defect), **immediately open a GitHub issue** on `Harvester57/Frama-C-verification` (using `gh issue create`) without asking first, for ease of tracking.
  - Check existing GitHub issues first to avoid duplicates.
  - Apply appropriate labels (`bug`, `soundness` for soundness bugs, and one of `upstream-pending`, `upstream-drafted`, or `upstream-filed`).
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
- Enforce across every verified domain: zero `Admitted`, zero custom axioms (`Print Assumptions` audited in `verify.sh`), zero `Obj.magic` / `assert false` / `==` / mutable references in extracted OCaml, zero `.lia.cache`/`.nia.cache`/`.nra.cache` files in the repo, LF line endings, explicit `./` or `../` Markdown relative links, and zero emojis.

## 4. Context & Token Hygiene

- During interactive proof iteration, compile only the edited `.v` file incrementally via `.\tools\rocq_dev.ps1 check <domain> <File.v>`; reserve full `verify.sh` runs for milestone and final clean checks.
- Never dump full build logs, extracted `.ml`/`.mli` files, or `rocq_report.json` into stdout; redirect verbose command output to a temp file and inspect only errors or the last 40 lines.
- For files over 300 lines, search first and read only the targeted line range needed for the current lemma or definition. Keep new `.v` modules modular (prefer splitting before a file exceeds ~1,500 lines).
- Delegate read-heavy upstream Frama-C OCaml and CompCert `.v` exploration to read-only subagents so raw source dumps stay out of the main proof thread.

## 5. Parallel Worktrees & Multi-Agent Handoffs

- Develop every new domain or isolated stage on a dedicated branch (`feat/<domain>-verified`) inside a sibling git worktree (`../Frama-C-Verification-<slug>`) branched from `main`.
- Maintain strict zero file overlap on feature worktree branches: do **not** edit any sibling `*-verified/` directory, root `README.md`, or root `pyproject.toml` on a feature branch; perform root integration only on `main` when merging.
- When drafting handoff prompts for **Claude/Opus**, do **not** use `/swarm` (unsupported by Opus); instruct it to create and work inside its own git worktree directly. Reserve `/swarm` for Antigravity sessions.
