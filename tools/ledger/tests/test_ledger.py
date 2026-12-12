"""Tests of the evidence ledger tools. They check the tools against small inputs with known answers
and check that the gates really fail when a document or the ledger is tampered with."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

import claims
import ledgerlib
import pytest
import render_docs
import testing

DASHBOARD = "docs/verification_map.html"
REPO_ROOT = ledgerlib.REPO_ROOT


@pytest.mark.unit
def test_strip_comments_respects_strings_and_nesting() -> None:
    src = 'A. (* one (* nested *) "*)" still comment *) B. Extract Constant f => "(*)". C.\n(* x\ny *) D.'
    out = ledgerlib.strip_comments(src)
    assert out == 'A.  B. Extract Constant f => "(*)". C.\n\n D.'
    assert out.count("\n") == src.count("\n")


@pytest.mark.unit
def test_scan_statements_kinds_and_closedness() -> None:
    src = ledgerlib.strip_comments(
        "Theorem a : forall n : nat, n = n.\nProof. reflexivity. Qed.\n"
        "Lemma b (n : nat) : n = n.\nProof. reflexivity. Qed.\n"
        "Example c : 1 + 1 = 2.\nProof. reflexivity. Qed.\n"
        "(* Theorem hidden : False. Proof. Qed. *)\n"
        "Theorem d : 2 = 2.\nProof. reflexivity. Defined.\n"
        "Definition not_a_statement := 1.\n"
    )
    got = [(s["kind"], s["name"], s["no_quantifier_or_binder"], s["ended_by"]) for s in ledgerlib.scan_statements(src)]
    assert got == [
        ("Theorem", "a", False, "Qed"),
        ("Lemma", "b", False, "Qed"),
        ("Example", "c", True, "Qed"),
        ("Theorem", "d", True, "Defined"),
    ]


def _git_repo(tmp_path: Path, files: dict[str, str]) -> Path:
    import subprocess

    for rel, text in files.items():
        path = tmp_path / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text.encode("utf-8"))
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    subprocess.run(["git", "-C", str(tmp_path), "add", "-A"], check=True)
    return tmp_path


@pytest.mark.unit
def test_extraction_roots_and_census_on_a_small_stage(tmp_path: Path) -> None:
    root = _git_repo(
        tmp_path,
        {
            "demo-verified/rocq/Extract.v": (
                '(* Extraction "ignored.ml" ghost. *)\n'
                'Extract Inlined Constant mul => "(*)".\n'
                'Extraction "demo_core_rocq.ml"\n  Api.api_add\n  Api.api_add_upstream\n  Api.helper_buggy_model\n  plain.\n'
            ),
            "demo-verified/rocq/extracted/demo_core_rocq.mli": "val api_add : int -> int\nval api_add_upstream : int\nval plain : int\n",
            "demo-verified/rocq/Api.v": "Theorem t : 1 = 1.\nProof. reflexivity. Qed.\nLemma l : forall x : nat, x = x.\nProof. reflexivity. Qed.\nAxiom bad : False.\n",
        },
    )
    ops = ledgerlib.extraction_roots(root, "demo-verified")
    assert ops["stage_operations"] == ["api_add", "plain"]
    assert ops["upstream_models"] == ["api_add_upstream", "helper_buggy_model"]
    assert (ops["roots"], ops["upstream_model_roots"]) == (4, 2)
    assert ops["roots_not_in_interface"] == ["helper_buggy_model"]
    assert ops["liveness_class"] == "unmeasured"
    census = ledgerlib.census_of_files(root, ledgerlib.tracked_files(root, "demo-verified/*.v"))
    assert census["by_kind"] == {"Lemma": 1, "Theorem": 1}
    assert census["no_quantifier_or_binder"] == 1
    assert census["axiom_like"]["Axiom"] == 1 and census["admitted"] == 0


def _report(tmp_path: Path, report: dict[str, Any], sources: dict[str, str]) -> dict[str, Any]:
    files = {"demo-verified/rocq/rocq_report.json": json.dumps(report)}
    files.update({f"demo-verified/rocq/{name}": text for name, text in sources.items()})
    root = _git_repo(tmp_path, files)
    per_file: dict[str, Any] = {}
    ledgerlib.census_of_files(root, ledgerlib.tracked_files(root, "demo-verified/*.v"), per_file)
    return ledgerlib.relayed_audit(root, "demo-verified", per_file)


_ONE_THEOREM = "Theorem t : 1 = 1.\nProof. reflexivity. Qed.\n"


@pytest.mark.unit
def test_relayed_audit_reads_the_three_report_layouts(tmp_path: Path) -> None:
    counts = _report(
        tmp_path / "a",
        {
            "theorem_count": 1,
            "assumptions_checked": 3,
            "closed_under_global_context_count": 2,
            "stdlib_reals_only_count": 1,
            "unexpected_axioms": [],
            "allowed_stdlib_reals_axioms": ["B.b", "A.a"],
            "theorems_by_file": {"A.v": 1},
            "lemmas_by_file": {"A.v": 0},
        },
        {"A.v": _ONE_THEOREM},
    )
    assert (counts["layout"], counts["audited"], counts["closed"], counts["stdlib_reals_only"]) == ("counts", 3, 2, 1)
    assert counts["stdlib_reals_and_compcert"] is None and counts["unexpected"] == 0
    assert counts["classes_sum_to_audited"] and counts["allowed_axioms"] == ["A.a", "B.b"]
    assert counts["files_differing_from_sources"] == 0

    nested = _report(
        tmp_path / "b",
        {
            "axiom_audit": {
                "closed_under_global_context": 4,
                "stdlib_4_axioms_only": 2,
                "stdlib_4_plus_compcert_events": 1,
                "unexpected_axioms": ["X.bad"],
            },
            "theorems_by_file": {"A.v": 1},
        },
        {"A.v": _ONE_THEOREM},
    )
    assert (nested["layout"], nested["audited"], nested["unexpected"]) == ("axiom_audit", 7, 1)
    assert nested["audited_is_class_sum"] and nested["allowed_axioms"] is None and nested["theorems_reported"] == 1

    closed = _report(
        tmp_path / "c",
        {"axiom_check_status": "closed_under_global_context", "zero_axioms": True, "assumptions_checked": 5},
        {"A.v": _ONE_THEOREM},
    )
    assert (closed["layout"], closed["closed"], closed["unexpected"]) == ("all_closed", 5, 0)
    # The report names no file, the sources hold one theorem: the report does not describe them.
    assert closed["files_differing_from_sources"] == 1


@pytest.mark.unit
def test_relayed_audit_flags_inconsistent_and_stale_reports(tmp_path: Path) -> None:
    audit = _report(
        tmp_path / "a",
        {
            "assumptions_checked": 9,
            "closed_under_global_context_count": 2,
            "theorems_by_file": {"A.v": 3, "Gone.v": 1},
            "lemmas_by_file": {"A.v": 0},
        },
        {"A.v": _ONE_THEOREM},
    )
    assert not audit["classes_sum_to_audited"]
    assert audit["files_differing_from_sources"] == 2
    assert audit["differences_sample"] == [
        "A.v: 3 Theorem reported, 1 in sources",
        "Gone.v: 1 Theorem reported, 0 in sources",
    ]
    with pytest.raises(SystemExit, match="fits no known report layout"):
        _report(tmp_path / "b", {"theorem_count": 1}, {"A.v": _ONE_THEOREM})


@pytest.mark.unit
def test_shims_and_dropin_references_on_small_inputs(tmp_path: Path) -> None:
    root = _git_repo(
        tmp_path,
        {
            "demo-verified/rocq/zarith_shim.ml": "let a = 1\r\nlet b = 2\r\n",
            "demo-verified/rocq/extracted/zarith_shim.ml": "ignored: not directly under rocq/\n",
            "demo-verified/rocq/notes.ml": "not a shim\n",
            "dropin-integration/layer_a/fix.patch": "--- a/x.ml\n+++ b/x.ml\n-let v = Demo_core_rocq.old\n+let v = Other.f 1\n",
            "dropin-integration/layer_b/adapter.ml": "let run x = Demo_cexp_rocq.api_step x\n",
            "dropin-integration/layer_b/tests/probe.ml": "let _ = Demo_core_rocq.api_x\n",
        },
    )
    (shim,) = ledgerlib.shim_files(root, "demo-verified")
    assert (shim["path"], shim["lines"]) == ("demo-verified/rocq/zarith_shim.ml", 2)
    sources = ledgerlib.dropin_sources(root)
    assert sorted(sources) == ["dropin-integration/layer_a/fix.patch", "dropin-integration/layer_b/adapter.ml"]
    # Only added patch lines count, and tests are not drop-in sources: the core module is named nowhere.
    assert ledgerlib.dropin_references(["demo_core_rocq.ml"], sources)["files_naming_a_module"] == 0
    both = ledgerlib.dropin_references(["demo_core_rocq.ml", "demo_cexp_rocq.ml"], sources)
    assert (both["files_naming_a_module"], both["layers"]) == (1, ["layer_b"])


@pytest.mark.unit
def test_registry_matches_stage_directories() -> None:
    registry = ledgerlib.load_registry()
    dirs = [s["dir"] for s in registry]
    assert len(dirs) == len(set(dirs))
    on_disk = sorted(p.name for p in REPO_ROOT.glob("*-verified") if p.is_dir())
    assert sorted(dirs) == on_disk, "ledger/stages.toml and the *-verified directories disagree"
    for stage in registry:
        assert f"./{stage['dir']}/" in stage["links"], f"links of {stage['core']} do not point into {stage['dir']}"


@pytest.mark.unit
def test_every_issue_cited_by_the_catalog_exists() -> None:
    summary = json.loads(ledgerlib.read_text(REPO_ROOT / "ledger" / "summary.json"))
    assert summary["catalog"]["cited_issues_missing_from_snapshot"] == []


@pytest.mark.unit
def test_every_stage_has_extraction_roots_present_in_its_interface() -> None:
    summary = json.loads(ledgerlib.read_text(REPO_ROOT / "ledger" / "summary.json"))
    assert summary["operations"]["stages_without_extraction_command"] == []
    assert summary["operations"]["roots_not_in_interface"] == 0
    assert summary["operations"]["liveness_class"] == {"unmeasured": summary["operations"]["roots"]}
    assert summary["statements"]["admitted"] == 0
    assert summary["statements"]["axiom_like"] == {"Axiom": 0, "Conjecture": 0, "Parameter": 0}
    for stage in ledgerlib.load_registry():
        data = json.loads(ledgerlib.read_text(REPO_ROOT / "ledger" / "stages" / f"{stage['dir']}.json"))
        assert data["operations"]["interface"], f"{stage['dir']}: no extracted .mli found for its Extraction target"
        assert data["operations"]["roots"] > 0 and data["statements"]["total"] > 0


@pytest.mark.unit
def test_ledger_and_generated_documents_are_current() -> None:
    if not testing.enforced_here():
        pytest.skip("generated blocks are refreshed and checked on main (root files do not change on feature branches)")
    testing.assert_docs_in_sync()


@pytest.mark.unit
def test_every_generated_figure_has_a_source_and_appears_in_the_documents() -> None:
    inventory = json.loads(ledgerlib.read_text(REPO_ROOT / render_docs.INVENTORY_PATH))
    documents = "\n".join(ledgerlib.read_text(REPO_ROOT / p) for p in render_docs.render_blocks()[0])
    for key, entry in inventory["generated_figures"].items():
        assert entry["source"] and entry["formula"], key
        assert entry["kind"] in ("computed", "relayed"), key
        if entry["kind"] == "relayed":
            assert "rocq_report.json" in entry["source"], f"{key}: only a stage proof report may be relayed"
        if isinstance(entry["value"], int):
            assert f"`{entry['value']:,}`" in documents, f"{key} = {entry['value']} is not printed"
    for claim in inventory["withdrawn_baseline_claims"]:
        assert claim["status"] == "unsupported" and claim["reason"]


@pytest.mark.unit
def test_integration_bullet_states_the_naming_fact() -> None:
    """Guards the template against a clobbered variable: the bullet must print two counts."""
    blocks, _ = render_docs.render_blocks()
    assert re.search(r"an extracted module of `\d+` of the `\d+` stages", blocks["README.md"]["integration"])
    assert re.search(r"class `[\d,]+` of `[\d,]+` audited statements", blocks["README.md"]["tcb-summary"])


def _integers(node: Any) -> list[int]:
    if isinstance(node, bool):
        return []
    if isinstance(node, int):
        return [node]
    if isinstance(node, dict):
        return [n for value in node.values() for n in _integers(value)]
    if isinstance(node, list):
        return [n for value in node for n in _integers(value)]
    return []


def _dashboard_data() -> dict[str, Any]:
    block = render_docs.render_blocks()[0][DASHBOARD]["dashboard-data"]
    found = re.fullmatch(r'<script type="application/json" id="ledger-data">\n(.*)\n</script>', block, re.S)
    assert found, "the dashboard block must be one JSON data element"
    assert "<" not in found.group(1), "a '<' inside the data could close the element early"
    data: dict[str, Any] = json.loads(found.group(1))
    return data


@pytest.mark.unit
def test_dashboard_data_agrees_with_the_ledger() -> None:
    """Each number of the page's data is a registered figure or a value read back from the ledger files."""
    data = _dashboard_data()
    inventory = render_docs.render_blocks()[1]
    registered = set(_integers([entry["value"] for entry in inventory["generated_figures"].values()]))
    assert set(_integers(data["summary"])) <= registered

    summary = json.loads(ledgerlib.read_text(REPO_ROOT / "ledger/summary.json"))
    registry = {s["core"]: s for s in ledgerlib.load_registry()}
    seen = []
    for pillar in data["pillars"]:
        for shown in pillar["stages"]:
            stage = registry[shown["core"]]
            ledger = json.loads(ledgerlib.read_text(REPO_ROOT / "ledger/stages" / f"{stage['dir']}.json"))
            assert pillar["name"] == stage["pillar"] and shown["scope"] == stage["scope"]
            assert shown["number"] == stage["number"]
            assert shown["roots"] == ledger["operations"]["roots"]
            assert shown["upstream_models"] == ledger["operations"]["upstream_model_roots"]
            assert shown["theorems"] + shown["lemmas"] + shown["other_kinds"] == ledger["statements"]["total"]
            assert shown["catalog_rows"] == summary["catalog"]["rows_by_core"].get(stage["core"], 0)
            assert shown["named_by_dropin"] == bool(ledger["dropin"]["files_naming_a_module"])
            assert shown["dropin_layers"] == len(ledger["dropin"]["layers"])
            for link in (shown["readme"], shown["audit"]):
                assert (REPO_ROOT / "docs" / link).resolve().is_file(), link
            seen.append(shown["number"])
    assert sorted(seen) == sorted(s["number"] for s in registry.values()), "each stage is shown exactly once"

    # Free text carries no figure: only the phase of the plan that measures the item.
    for item in data["open"]:
        assert not re.search(r"\d", item["title"] + item["text"]), item["title"]
        assert re.fullmatch(r"Phases? \d(?: and \d)?", item["plan"]), item["plan"]
    assert [w["claim"] for w in data["withdrawn"]] == [c["claim"] for c in inventory["withdrawn_baseline_claims"]]


@pytest.mark.unit
def test_dashboard_page_code_carries_no_figure() -> None:
    """Outside its generated data, the page is markup and rendering code: no number, no retired wording."""
    html = ledgerlib.read_text(REPO_ROOT / DASHBOARD)
    begin, end = (
        html.index("<!-- BEGIN GENERATED: dashboard-data"),
        html.index("<!-- END GENERATED: dashboard-data -->"),
    )
    title = re.search(r"<title>(.*?)</title>", html)
    assert title and not re.search(r"\d", title.group(1))
    markup, script = (html[html.index("<body>") : begin] + html[end:]).split("<script>", 1)
    assert not re.search(r"\d", re.sub(r"<[^>]+>", " ", markup)), "a figure is typed into the page markup"
    assert not re.search(r"\d{2,}", script), "a figure is typed into the rendering code"
    for retired in ("LoC", "wired live", "Live Drop-In", "Coverage", "100%", "Confirmed"):
        assert retired not in html[html.index("<body>") : begin] + html[end:], retired
    assert html.count("\r") == 0


@pytest.mark.unit
def test_numbers_inside_generated_blocks_are_all_registered() -> None:
    """A number typed by hand into a template would not be in the inventory: reject it."""
    blocks, inventory = render_docs.render_blocks()
    registered: set[str] = set()
    for entry in inventory["generated_figures"].values():
        values = entry["value"].values() if isinstance(entry["value"], dict) else [entry["value"]]
        for value in values:
            registered.update(
                re.findall(r"\d[\d,]*(?:\.\d+)?%?", f"{value:,}" if isinstance(value, int) else str(value))
            )
    # Tool versions, the `#verified-stages-50` anchor, "Phase 3", "SHA-256".
    allowed = {"9.2", "34.0", "35.0", "50", "3", "256"}
    stage_numbers = {str(s["number"]) for s in ledgerlib.load_registry()}
    for doc_blocks in blocks.values():
        for block_id, text in doc_blocks.items():
            if block_id == "dashboard-data":
                continue  # JSON, not prose: checked value by value in the dashboard tests below
            if block_id == "stage-index":
                # Rows carry the registry's scope text; their figures are checked through `stage.<dir>` entries.
                text = "\n".join(ln for ln in text.split("\n") if not ln.startswith("| "))
            text = re.sub(r"\]\([^)]*\)|\[[^\]]*\]", " ", text)  # link targets and link texts
            for claim in inventory["withdrawn_baseline_claims"]:
                text = text.replace(claim["claim"], " ")
            text = text.replace(render_docs.BASELINE_TAG, " ")
            for number in re.findall(r"(?<![\w.])\d[\d,]*(?:\.\d+)?%?(?![\w])", text):
                number = number.rstrip(",")
                assert number in registered | allowed | stage_numbers, (
                    f"unregistered number {number!r} in block {block_id}"
                )


@pytest.mark.unit
@pytest.mark.parametrize(
    ("path", "pattern", "replacement"),
    [
        ("README.md", r"`(\d[\d,]*)` extraction roots", "`9,999` extraction roots"),
        ("docs/DEFECT_CATALOG.md", r"`(\d[\d,]*)` rows", "`9,999` rows"),
        ("docs/TCB_AND_BRIDGES.md", r"\*\*Sum\*\* \| \| `(\d[\d,]*)`", "**Sum** | | `9,999`"),
        (DASHBOARD, r'"roots": (\d+)', '"roots": 9999'),
    ],
)
def test_gate_detects_a_hand_edited_figure(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, path: str, pattern: str, replacement: str
) -> None:
    """Negative test of the gate: change one generated figure and the check must report the file."""
    fresh = render_docs.rendered_files()
    tampered = re.sub(pattern, replacement, fresh[path], count=1)
    assert tampered != fresh[path]
    for rel, text in fresh.items():
        ledgerlib.write_text(tmp_path / rel, tampered if rel == path else text)
    monkeypatch.setattr(render_docs, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(render_docs, "rendered_files", lambda: fresh)
    assert render_docs.out_of_date() == [path]


@pytest.mark.unit
def test_gate_detects_a_stale_ledger(monkeypatch: pytest.MonkeyPatch) -> None:
    """Negative test of the gate: a ledger that no longer matches its sources is reported."""
    real = ledgerlib.build_all

    def with_one_more_root(root: Path = REPO_ROOT) -> dict[str, dict[str, Any]]:
        files = real(root)
        files["ledger/summary.json"]["stages"] = 51
        return files

    monkeypatch.setattr(ledgerlib, "build_all", with_one_more_root)
    assert ledgerlib.stale_files() == ["ledger/summary.json"]


@pytest.mark.unit
def test_claims_scan_lists_figures_and_skips_numbers_that_only_name() -> None:
    text = "\n".join(
        [
            "## 2. Scope",
            "1. Stage 33 and Sections 3 and 4 use CompCert `3.18`, OCaml `5.5.2` and `x86_64` on 2026-12-11.",
            "The `32-bit` case holds when `0 <= k < 32`; see issues #35-#179, 8/16/32/64-bit types and [a link](./a/9.md).",
            "<!-- BEGIN GENERATED: x (tool) -->",
            "`4,021` roots",
            "<!-- END GENERATED: x -->",
            "```",
            "timeout 1500 ./verify.sh",
            "```",
            "It wires `26` symbols in a 607-LoC layer, all 12/12 confirmed, 100% eliminating 3 of them.",
        ]
    )
    found = claims.scan(text)
    assert [(f["line"], f["text"]) for f in found["figures"]] == [
        (10, "26"),
        (10, "607"),
        (10, "12/12"),
        (10, "100%"),
        (10, "3"),
    ]
    assert [f["text"] for f in found["flagged_wording"]] == ["confirmed", "100%", "eliminating"]


@pytest.mark.unit
def test_root_readme_carries_no_figure_outside_its_generated_blocks() -> None:
    """AGENTS.md Section 3: outside the generated blocks the root README has no figure and no reserved wording."""
    found = claims.scan(ledgerlib.read_text(REPO_ROOT / "README.md"))
    assert found == {"figures": [], "flagged_wording": []}, found


@pytest.mark.unit
def test_inventory_has_a_rule_for_every_root_and_docs_markdown_file() -> None:
    surfaces = claims.scan_surfaces(REPO_ROOT)  # raises SystemExit on a Markdown file with no rule
    assert set(surfaces) == {pattern for pattern, _, _ in claims.SURFACES}
    for pattern, mode, _ in claims.SURFACES:
        entry = surfaces[pattern]
        if mode == "none":
            assert entry["figures"] == [] and entry["flagged_wording"] == []
        elif mode == "counted":
            assert entry["files"] > 0 and isinstance(entry["figures"], int)
        else:
            assert all({"line", "text", "context"} <= set(item) for item in entry["figures"])
    committed = json.loads(ledgerlib.read_text(REPO_ROOT / render_docs.INVENTORY_PATH))
    assert committed["surfaces_not_inventoried"], "drop this assertion when every surface is inventoried"
