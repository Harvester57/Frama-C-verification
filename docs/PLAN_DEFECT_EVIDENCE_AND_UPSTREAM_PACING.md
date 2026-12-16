# Plan: Defect Evidence Closure and Upstream Pacing

> **Status: Proposed swarm execution plan (awaiting owner approval on public-write batches).** Covers Track 1 (closing the `374`-row defect-evidence gap in `ledger/` offline on an `align/defect-evidence` branch) and Track 2 (read-only GitLab status triage + Wave 1 P0 drafted-package alignment and next-batch preparation in `../frama-c`). Zero GitHub or GitLab writes occur without explicit owner go-ahead.

---

## 1. Current Baseline

From [`../ledger/summary.json`](../ledger/summary.json), [`../ledger/issues.json`](../ledger/issues.json), [`../ledger/issue_dedup.json`](../ledger/issue_dedup.json), and [`../docs/DEFECT_CATALOG.md`](./DEFECT_CATALOG.md):

| Surface / Metric | Current Baseline | Primary Gap |
| :--- | :--- | :--- |
| **Defect-ledger rows (`491` total)** | `117` tier `cli`, `0` tier `probe`, `374` `None` | `64` partial CLI rows (`30` no expected output, `25` not runnable as written, `7` absence-only, `2` not run); `130` `run-by-the-stage-script`; `180` `no-reproducer-entry`; `3` `probe` stages (`ival`/`fval`/`offsetmap`) dropped to `0` by `diff_probe.ml` blob drift |
| **GitHub issues (`444` total)** | `171` `evidence:cli` (`107` with computed impact), `211` `evidence:proof`, `62` `None`; `92` `soundness` | `337` issues have no computed impact yet; `32` ledger rows have no issue; `50` catalog rows cite no issue; `34` issues cited by no catalog row; `10` `same_function_other_lines` & `74` `unresolved` dedup sites |
| **Upstream packages (`../frama-c`)** | `86` GH issues `upstream-filed`, `358` `upstream-drafted` (`82` drafted/upgraded packages across Waves 1, 2A, 2B, 3) | Filing pause active pending `#2832`/`#2836` & open MRs (`!42`–`!130`); drafted packages need alignment with computed `ledger/issues.json` impacts and `master` rebase verification before proposing the next cohesive batch |

---

## 2. Hard Guardrails

1. **Zero public writes during swarm execution:** No `gh issue create`/`edit`/`close`, no `git push` to `Harvester57/frama-c`, no `glab mr`/`issue` writes or comments. The swarm produces only:
   - Offline-verified ledger artifacts + an exact `python tools/ledger/issue_batch.py` dry-run plan, and
   - A read-only GitLab status triage report + one validated cohesive 4–5 package batch proposal.
2. **Branch isolation ([`../AGENTS.md`](../AGENTS.md) Section 5):** Track 1 runs on `align/defect-evidence` (dedicated sibling worktree `../Frama-C-Verification-align-defect-evidence`) with zero overlap on `gauges-term-verified/` or `cil-clight-bridge/`. Track 2 runs inside `../frama-c` (separate repository, zero file overlap).
3. **Honest evidence ([`../AGENTS.md`](../AGENTS.md) Sections 1 & 3):** Never edit a report or expectation to fake a pass. Run every reproducer, control, and UB-clean `gcc`/`clang` (`-fsanitize=undefined,address`) execution offline (`--network=none` + `docker cp`) on `framac-dropin-src:local` and record results verbatim. Keep genuine OCaml-only defects as `evidence:probe` / `reach:api-only` / `impact:api-invariant`.

---

## 3. Phased Swarm Architecture

```mermaid
flowchart TD
    subgraph T1["Track 1: Defect Evidence Closure (align/defect-evidence)"]
        W1A1["probe-and-links (share)<br/>Refresh ival/fval/offsetmap probe blobs +<br/>reconcile 32 unlinked rows, 50 catalog gaps, dedup sites"]
        W1A2["cli-fixer-64 (share)<br/>Fix 64 partial CLI rows<br/>(30 no-expected + 25 not-runnable + 7 absence + 2 not-run)"]
        W1B1["manifest-wp-eacsl (share)<br/>diff/live/manifest.json + UB-clean execs for<br/>wp-qed, eacsl, eacsl-ext, logic-eval, logic-eval-ext, rte"]
        W1B2["manifest-eva-plugins (share)<br/>diff/live/manifest.json + UB-clean execs for<br/>specialized-plugins, cil, multidim-glue, mthread, taint, eva-infra, numerors"]
        W1C["ledger-runner (inherit)<br/>Offline run_reproducers.py + row_cases.py + package_runs.py<br/>+ build_ledger + render_docs + dry-run issue_batch.py"]

        W1A1 --> W1C
        W1A2 --> W1C
        W1B1 --> W1C
        W1B2 --> W1C
    end

    subgraph T2["Track 2: Upstream Pacing Audit (../frama-c, Read-Only on GitLab)"]
        W2A["upstream-auditor (inherit)<br/>1. Read-only glab api triage (#2832/#2836/open MRs)<br/>2. Audit Wave 1 P0 (110, 111, 202-227) vs ledger impacts<br/>3. file_upstream.py check + check_generated_text + pytest<br/>4. Propose 1 cohesive 4-5 pkg batch (no filing)"]
    end

    W1C --> GATE["Owner Approval Gate<br/>Approve issue_batch --apply and/or next upstream batch"]
    W2A --> GATE
```

### Zero-Overlap File Ownership Matrix

| Wave | Worker | Workspace / Repo | Exclusive Ownership |
| :--- | :--- | :--- | :--- |
| **Wave 1A** | `probe-and-links` | `share` (`align/defect-evidence`) | `ledger/defects.toml` (`verdicts` + `issues`), `ledger/catalog_rows.md`, `ledger/issue_dedup_rulings.toml` |
| **Wave 1A** | `cli-fixer-64` | `share` (`align/defect-evidence`) | `diff/live/manifest.json` for `multidim-verified`, `kernel-spec-verified`, `eva-glue-verified`, `cil-transform-verified`, `traces-verified`, `kernel-stdlib-aux-verified`, `from-pdg-slicing-verified` |
| **Wave 1B** | `manifest-wp-eacsl` | `share` (`align/defect-evidence`) | `diff/live/manifest.json` for `wp-qed-verified`, `eacsl-verified`, `eacsl-ext-verified`, `logic-eval-verified`, `logic-eval-ext-verified`, `rte-verified` |
| **Wave 1B** | `manifest-eva-plugins` | `share` (`align/defect-evidence`) | `diff/live/manifest.json` for `specialized-plugins-verified`, `cil-verified`, `multidim-glue-verified`, `mthread-verified`, `taint-verified`, `eva-infra-verified`, `numerors-verified` |
| **Wave 1C** | `ledger-runner` | `inherit` (`align/defect-evidence`) | `ledger/{defects.toml (manifest links),package_cases.toml,reproducer_runs.json,package_runs.json,issues.json,issue_dedup.json,summary.json}`, generated docs (`README.md`, `docs/DEFECT_CATALOG.md`, `docs/TCB_AND_BRIDGES.md`, `docs/verification_map.html`), dry-run `issue_batch.py` output |
| **Wave 2** | `upstream-auditor` | `inherit` (`../frama-c`) | Read-only GitLab audit report + validation/wording alignment of Wave 1 P0 packages (`110`, `111`, `202`–`227`) in `../frama-c/docs/upstream/frama-c/` |

---

## 4. Target Exit Bar and Verification Gates

1. **Track 1 (`Frama-C-Verification`):**
   - `cli + probe` rows lifted from `117 / 491` (`0` probe) to **`>= 300 / 491` (`>= 61%`)**, with `Tier probe > 0`.
   - `python tools/ledger/row_cases.py --check`, `build_ledger.py --check`, `render_docs.py --check`, `check_extraction.py`, `ratchet.py --check --base-ref origin/main`, `pytest -n auto`, `ruff check`, and `mypy` all pass.
   - `python tools/ledger/issue_batch.py` dry run completes cleanly (`counts_equal_after: True`) with zero GitHub writes executed.
   - All temporary Docker containers removed; LF line endings and zero emojis verified.
2. **Track 2 (`../frama-c`):**
   - Live read-only GitLab triage summary of `#2832`, `#2836`, and open filed MRs (`!42`–`!130`), confirming whether the filing pause still holds and flagging any filed MR needing owner-approved action first.
   - All `28` Wave 1 P0 packages (`110`, `111`, `202`–`227`) checked with `python tools/upstream_audit/file_upstream.py check NN` (`0` errors, `0` warnings), `python tools/check_generated_text.py`, `pytest tools/upstream_audit`, and offline `git am --3way` against current upstream `master`, with claimed classes aligned to `ledger/issues.json`.
   - One cohesive 4–5 package batch proposal presented for explicit owner go-ahead (`0` GitLab writes performed).
