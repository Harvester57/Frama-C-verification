# Review Instructions

Failure in this repository means any of the following. Always flag these as **Important**:

1. **Soundness or TCB regression:** introducing `Admitted`, custom axioms, unreviewed `Extract Constant` / `Extract Inlined Constant` / `Extract Inductive` directives, OCaml realizations that diverge from their Rocq definitions, manual CompCert mirrors instead of `coq-compcert`, or `Obj.magic` / `assert false` / `==` / mutable references in extracted OCaml.
2. **Weakened verification gates:** relaxing test assertions, editing committed JSON reports or replay records instead of re-running, adding unreviewed waivers (`ratchet_waivers.toml`, `extraction_allowlist.toml`, `ledger/review/*.toml`), gating a CI job behind a condition that silently skips it, or introducing pass-through wrappers / constant arguments / fallback branches that inflate Class A (`A1`/`A2`) liveness.
3. **Uncomputed claims:** describing an operation as live, a defect as confirmed, or an issue as eliminated outside generated blocks, or assigning an evidence/reach/impact class not computed by `ledger/`.
4. **Provenance or boundary violations:** hand-editing `<!-- BEGIN GENERATED: ... -->` blocks, modifying files outside a feature worktree's disjoint scope, or adding unapproved external-write behavior (upstream GitLab or public GitHub mutations).

## How to review

- Back every claim about behavior with a `file:line` citation.
- If a defect or loophole is part of a repeated pattern across stages, patches, or scripts, say so so every instance gets fixed together.
- When [`./tools/ledger/`](./tools/ledger/), [`./tools/specreview/`](./tools/specreview/), [`./tools/verify/`](./tools/verify/), or [`./.github/workflows/ci.yml`](./.github/workflows/ci.yml) changes, check that negative gate tests still fail on tampered inputs and that no gate can silently skip.
- When [`./dropin-integration/`](./dropin-integration/) or a stage's `rocq/Extract*.v` changes, check for pass-through wrappers, discarded return values, constant arguments, or unrecorded fallback paths.
- When [`./ledger/package_cases.toml`](./ledger/package_cases.toml) or [`./ledger/defects.toml`](./ledger/defects.toml) changes, check that the reproducer has a passing stock Frama-C control and deduplicates by upstream root cause.
- Skip generated blocks (`<!-- BEGIN GENERATED: ... -->`), generated ledger JSON outputs, extracted `*_core_rocq.ml(i)` formatting, and anything [`./.github/workflows/ci.yml`](./.github/workflows/ci.yml) already enforces (`ruff`, `mypy`, `build_ledger.py --check`, `render_docs.py --check`, `ratchet.py --check`, `check_extraction.py`, `specreview/gate.py --check`).
- Style, naming, and minor wording comments are **Nit**. Report at most five Nits per review.
