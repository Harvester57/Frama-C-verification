# Review Instructions

Failure in this repository means any of the following. Always flag these as **Important**:

1. **Soundness or TCB regression:** introducing `Admitted`, custom axioms, unreviewed `Extract Constant` / `Extract Inlined Constant` / `Extract Inductive` directives, OCaml realizations that diverge from their Rocq definitions, manual CompCert mirrors instead of `coq-compcert`, or `Obj.magic` / `assert false` / `==` / mutable references in extracted OCaml.
2. **Weakened verification gates:** relaxing test assertions, editing committed JSON reports or replay records instead of re-running, adding unreviewed waivers (`ratchet_waivers.toml`, `extraction_allowlist.toml`, `ledger/review/*.toml`), gating a CI job behind a condition that silently skips it, or introducing pass-through wrappers / constant arguments / fallback branches / G1-G4 anti-patterns that inflate Class A (`A1`/`A2`) liveness.
3. **Uncomputed claims:** describing an operation as live, a defect as confirmed, or an issue as eliminated outside generated blocks, or assigning an evidence/reach/impact class not computed by `ledger/`.
4. **Provenance or boundary violations:** hand-editing `<!-- BEGIN GENERATED: ... -->` blocks, modifying files outside a feature worktree's disjoint scope, or adding unapproved external-write behavior (upstream GitLab or public GitHub mutations).

## G1-G5 Semantic Genuineness Rubric (Class A Liveness Lifts)

Every newly promoted Class A (`A1`/`A2`) operation must be classified against G1-G5. Any site classified as **G1**, **G2**, **G3**, or **G4** is an **Important** blocking finding and must not be merged or recorded in the ratchet baseline. Only **G5** qualifies as a genuine Class A TCB replacement.

- **G1 — Result Laundering / Tautological Branching:** calling an extracted core function and folding its output into tautological branches (`if c then x else x` or semantically equivalent branches), set-dedup laundering with original inputs (merging/intersecting a core result with the unmodified native input so the core result cannot change the outcome), `Z.logand _ (-1L)` / `max 0` / `Bool.equal true` no-ops, or discarding option payloads with `Option.is_some` while retaining native fallbacks.
- **G2 — Synthetic Fan-Out / Debug-Log Observers:** calling extracted core functions whose results flow only into `Options.debug` / `Self.debug` / `Kernel.debug` / `Format.*printf` / `Printf.*printf` / `Pretty_utils.*` sinks or passive fan-out observers without affecting analysis state, alarms, or output.
- **G3 — Disconnected Toy-State Simulation:** feeding synthetic or hashed inputs via `Hashtbl.hash`, `Fileloc.hash`, `Term.hash`, `Exp.hash`, `Global.hash`, `PredicateStructEq.hash`, or any `*.hash` function, or passing toy constant records into a core function that does not represent real program semantics.
- **G4 — Trivial Pass-Through / Identity Wrappers & Unit-Test APIs:** wrapping or routing calls through local `let id x = x` / `id_*` identity functions, 1-line `decode_*` / `handle_*` hoisting used to obscure native fallbacks from static callers, or wiring constant-output / self-contained Rocq unit-test APIs listed in [`./ledger/non_tcb_apis.toml`](./ledger/non_tcb_apis.toml).
- **G5 — Genuine TCB Replacement:** the verified extracted function genuinely replaces upstream Frama-C logic on real program representations, and perturbing its return value via [`./tools/ledger/causal_audit.py`](./tools/ledger/causal_audit.py) visibly alters Frama-C behavior on C99 workloads.

### Banned Anti-Patterns Checklist

Flag any occurrence of the following in fork patches, adapters, or shims as **Important**:

- `Options.debug` / `Self.debug` / `Kernel.debug` / `Format.*printf` / `Printf.*printf` / `Pretty_utils.*` result sinks (G2)
- `*.hash` synthetic addresses or identifiers (`Hashtbl.hash`, `Fileloc.hash`, `Term.hash`, `Exp.hash`, `Global.hash`, `PredicateStructEq.hash`) fed to core functions (G3)
- `Z.logand _ (-1L)` / `max 0` / `id_*` / `let id x = x` / `Bool.equal true` no-op wrappers (G1/G4)
- `Option.is_some` tactic guards that discard option payloads while falling back to native computation (G1)
- Set-dedup laundering with original inputs or tautological branching on core outputs (G1)
- Synthetic-state tautological guards (`tautological_guard` in [`./tools/ledger/wiring_audit.ml`](./tools/ledger/wiring_audit.ml)): calling a `bool`-returning extracted function on a synthetic constant-shape record/ADT built solely from closed constants, empty lists, or branchless scalar wrappers, then gating real control flow on the always-true result (G1/G3)
- 1-line `decode_*` / `handle_*` helper hoisting that hides native fallback paths (G4)
- Wiring constant-output or toy-scenario Rocq unit-test APIs listed in [`./ledger/non_tcb_apis.toml`](./ledger/non_tcb_apis.toml) (G4)

### Case Study: Tautological-Guard Loophole (`Wp_vc_core_rocq.api_wf_fd` in Wave 2 `13b640778d`)

In Wave 2 (`plugins/wp/src/cfgCalculus.ml:615-677` of `13b640778d`), `check_kf_fdecl_summary` fabricated a constant-shape function declaration `fd` from only scalar IDs (`kf_id`, `vi.vid`), closed constants (`WV.PTrue`, `WV.PTrue`), and branchless core-ADT folds/maps (`WV.SSkip` folded with `WV.SAssign (vid, WV.EVar vid)`, `WV.ALoc (vid, Z.zero)`), then evaluated:

- `WV.api_wf_fd fd && WV.api_pqf fd.WV.f_req && WV.api_wf [] fd.WV.f_body && List.length call_locs >= List.length writes`

and branched on the result at the caller:

- `let w_start = if wf_ok then W.empty else W.label env.we None Clabels.init W.empty`

Because `fd` is well-formed by construction for every C function, `wf_ok` is tautologically `true` in normal execution, so the core calls never influenced WP proof obligations. Yet behavioral perturbation (`causal_audit.py`) saw `api_wf_fd` as `CAUSAL` because flipping `true -> false` forced Frama-C into the unreachable `else` branch (`W.label ... Clabels.init`). Always reject this pattern in review and rely on the static `tautological_guard` and `constant_arguments` rules in [`./tools/ledger/wiring_audit.ml`](./tools/ledger/wiring_audit.ml) to catch constant-shape synthetic guard state even when wrapped in a local helper or parameterized by dynamic integer IDs.

## How to review

- Back every claim about behavior with a `file:line` citation.
- If a defect or loophole is part of a repeated pattern across stages, patches, or scripts, say so so every instance gets fixed together.
- When [`./tools/ledger/`](./tools/ledger/), [`./tools/specreview/`](./tools/specreview/), [`./tools/verify/`](./tools/verify/), or [`./.github/workflows/ci.yml`](./.github/workflows/ci.yml) changes, check that negative gate tests still fail on tampered inputs and that no gate can silently skip.
- When [`./dropin-integration/`](./dropin-integration/), fork patches, or a stage's `rocq/Extract*.v` changes, evaluate every new or modified Class A call site against the **G1-G5 Semantic Genuineness Rubric**, confirm zero entries from [`./ledger/non_tcb_apis.toml`](./ledger/non_tcb_apis.toml) are wired or promoted, and confirm [`./tools/ledger/causal_audit.py`](./tools/ledger/causal_audit.py) demonstrates G5 causal impact.
- When [`./ledger/package_cases.toml`](./ledger/package_cases.toml) or [`./ledger/defects.toml`](./ledger/defects.toml) changes, check that the reproducer has a passing stock Frama-C control and deduplicates by upstream root cause.
- Skip generated blocks (`<!-- BEGIN GENERATED: ... -->`), generated ledger JSON outputs, extracted `*_core_rocq.ml(i)` formatting, and anything [`./.github/workflows/ci.yml`](./.github/workflows/ci.yml) already enforces (`ruff`, `mypy`, `build_ledger.py --check`, `render_docs.py --check`, `ratchet.py --check`, `non_tcb.py --check`, `check_extraction.py`, `specreview/gate.py --check`).
- Style, naming, and minor wording comments are **Nit**. Report at most five Nits per review.
