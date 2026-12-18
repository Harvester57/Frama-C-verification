"""Tests of the evidence ledger tools. They check the tools against small inputs with known answers
and check that the gates really fail when a document or the ledger is tampered with."""

from __future__ import annotations

import ast
import copy
import fnmatch
import json
import re
from pathlib import Path
from typing import Any

import claims
import extraction
import hooks
import ledgerlib
import pytest
import ratchet
import render_docs
import replay_stage
import replays
import scope
import snapshot_surfaces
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
            "demo-verified/rocq/ExtractDiff.v": (
                'Extraction "demo_diff_rocq.ml"\n  Api.api_add\n  Api.diff_only_helper.\n'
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
    operations = summary["operations"]
    # Every stage operation has exactly one class; the models of upstream behaviour have none.
    assert sum(operations["liveness_class"].values()) == operations["roots"] - operations["upstream_model_roots"]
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
    if testing.enforced_here():
        inventory = json.loads(ledgerlib.read_text(REPO_ROOT / render_docs.INVENTORY_PATH))
        documents = "\n".join(ledgerlib.read_text(REPO_ROOT / p) for p in render_docs.render_blocks()[0])
    else:
        blocks, inventory = render_docs.render_blocks()
        documents = "\n".join(text for doc_blocks in blocks.values() for text in doc_blocks.values())
    for key, entry in inventory["generated_figures"].items():
        assert entry["source"] and entry["formula"], key
        assert entry["kind"] in ("computed", "relayed", "recorded"), key
        if entry["kind"] == "relayed":
            assert any(fnmatch.fnmatchcase(entry["source"], allowed) for allowed in render_docs.RELAYED_SOURCES), (
                f"{key}: {entry['source']} is not a report a figure may be relayed from"
            )
        if entry["kind"] == "recorded":
            assert entry["source"] in (
                extraction.ALLOWLIST,
                render_docs.SCOPE_REGISTRY,
                hooks.HOOKS,
                ratchet.BASELINE,
                ratchet.WAIVERS,
            ), f"{key}: unexpected recorded source {entry['source']}"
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
                number.rstrip(",")
                for number in re.findall(
                    r"\d[\d,]*(?:\.\d+)?%?", f"{value:,}" if isinstance(value, int) else str(value)
                )
            )
    # Tool versions, the `#verified-stages-50` anchor, "Phase 3", "SHA-256", "AES-128", "P-384", "ML-KEM-1024".
    allowed = {"9.2", "34.0", "35.0", "3.18", "50", "3", "256", "128", "384", "1024"}
    stage_numbers = {str(s["number"]) for s in ledgerlib.load_registry()}
    for doc_blocks in blocks.values():
        for block_id, text in doc_blocks.items():
            if block_id == "dashboard-data":
                continue  # JSON, not prose: checked value by value in the dashboard tests below
            if re.fullmatch(r"hooks-\d+", block_id) or block_id == "catalog-rows":
                # Hand-written tables: `claims` counts their figures as typed by hand. The two cells
                # `catalog-rows` adds to each row hold identifiers and class names, no figure.
                continue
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
        ("docs/TCB_AND_BRIDGES.md", r"reads the `(\d[\d,]*)` directives", "reads the `9,999` directives"),
        (
            "docs/TCB_AND_BRIDGES.md",
            r"\| `placeholder` \| (\d+) \| absent from (\d+)",
            "| `placeholder` | 99 | absent from 0",
        ),
        ("README.md", r"benchmarks certified `(\d+)` of", "benchmarks certified `99` of"),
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
        files["ledger/summary.json"]["stages"] += 1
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
def test_inventory_has_a_rule_for_every_markdown_file() -> None:
    surfaces = claims.scan_surfaces(REPO_ROOT)  # raises SystemExit on a Markdown file with no rule
    assert set(surfaces) == {pattern for pattern, _, _ in claims.SURFACES}
    for pattern, mode, _ in claims.SURFACES:
        entry = surfaces[pattern]
        if mode == "none" or pattern == "docs/DEFECT_CATALOG.md":
            assert entry["figures"] == [] and entry["flagged_wording"] == [], f"{pattern} carries a hand-typed figure"
        elif mode == "counted":
            assert entry["files"] > 0 and isinstance(entry["figures"], int)
        else:
            assert all({"line", "text", "context"} <= set(item) for item in entry["figures"])
    committed = json.loads(ledgerlib.read_text(REPO_ROOT / render_docs.INVENTORY_PATH))
    assert committed["surfaces_not_inventoried"] == []
    external = committed["external_surfaces"]
    snapshot = json.loads((REPO_ROOT / render_docs.EXTERNAL_SURFACES).read_text(encoding="utf-8"))
    assert external["taken_on"] == snapshot["taken_on"]
    for name in render_docs.EXTERNAL_NOTES:
        # Only the fork README can leave "unsupported", and only on what the snapshot counted in it.
        hand_typed = snapshot[name].get("figures") or snapshot[name].get("flagged_wording")
        generated_only = name == "fork_readme" and not hand_typed and not snapshot[name]["uncommitted_changes"]
        assert external[name]["status"] == ("generated blocks only" if generated_only else "unsupported")
        copied = set(external[name]) & set(snapshot[name])
        assert copied and all(external[name][key] == snapshot[name][key] for key in copied)
    assert len(snapshot["github_issues"]["rows"]) == snapshot["github_issues"]["issues"]


# ---------------------------------------------------------------------------- extraction realizations

_DEMO_DIRECTIVES = """
(* Extract Constant hidden => "nothing". *)
Extract Inductive positive => "Zarith_shim.z" [ "Zarith_shim.z_2p1" "Zarith_shim.z_2p" "Zarith_shim.z_one" ]
  "(fun f2p1 f2p f1 p -> Zarith_shim.z_case p f2p1 f2p f1)".
Extract Inlined Constant Z.add => "Zarith_shim.z_add".
Extract Constant Z.modulo =>
  "(fun a b -> if b = 0 then 0 else a mod b)".
Extract Constant Demo.label => "(fun _ -> ""a.b"")".
Extraction "demo_core_rocq.ml" api_f.
"""

_DEMO_ALLOW: dict[str, Any] = {
    "generic_lambdas": ["(fun x -> x)"],
    "constants": [{"verdict": "trusted", "why": "demo", "pairs": [["Demo.label", '(fun _ -> "a.b")']]}],
    "inductives": [
        {
            "rocq": "positive",
            "constructors": 3,
            "ocaml": [
                "Zarith_shim.z",
                "Zarith_shim.z_2p1",
                "Zarith_shim.z_2p",
                "Zarith_shim.z_one",
                "(fun f2p1 f2p f1 p -> Zarith_shim.z_case p f2p1 f2p f1)",
            ],
            "why": "demo",
        }
    ],
}

_DEMO_MODULO = "(fun a b -> if b = 0 then 0 else a mod b)"


def _demo_probe(shim: str = "s1") -> dict[str, Any]:
    return {
        "signatures": {"Z.add": "ZZ>Z", "Z.modulo": "ZZ>Z", "Z.to_pos": "Z>P", "Z.of_N": "N>Z"},
        "cases": [
            {
                "rocq": "Z.add",
                "ocaml": "Zarith_shim.z_add",
                "shim": shim,
                "points": 4,
                "differences": 0,
                "examples": [],
            },
            {"rocq": "Z.of_N", "ocaml": "(fun x -> x)", "shim": shim, "points": 4, "differences": 0, "examples": []},
            *(
                {
                    "rocq": name,
                    "ocaml": text,
                    "shim": shim,
                    "points": 4,
                    "differences": 1,
                    "examples": [{"arguments": ["1", "0"], "rocq": "1", "ocaml": "0"}],
                }
                for name, text in (("Z.modulo", _DEMO_MODULO), ("Z.to_pos", "(fun x -> x)"))
            ),
        ],
    }


def _demo_unit(ocaml: str, directives: str = _DEMO_DIRECTIVES) -> dict[str, Any]:
    return {
        "file": "demo-verified/rocq/Extract.v",
        "stage": "demo-verified",
        "directives": extraction.parse_directives(directives),
        "ocaml": ocaml,
        "shim": "s1",
        "shim_definitions": {"Zarith_shim": {"z", "z_2p1", "z_2p", "z_one", "z_case", "z_add"}, "Float_shim": None},
    }


def _problems(report: dict[str, Any]) -> dict[str, int]:
    return {name: len(found) for name, found in report["problems"].items() if found}


@pytest.mark.unit
def test_extraction_directives_are_parsed_in_every_form() -> None:
    got = extraction.parse_directives(_DEMO_DIRECTIVES)
    assert [(d["kind"], d["name"], len(d["strings"])) for d in got] == [
        ("Inductive", "positive", 5),
        ("Inlined Constant", "Z.add", 1),
        ("Constant", "Z.modulo", 1),
        ("Constant", "Demo.label", 1),
    ]
    assert got[2]["strings"] == [_DEMO_MODULO]
    assert got[3]["strings"] == ['(fun _ -> "a.b")'], (
        "a doubled quote is one quote, and a dot inside a string ends nothing"
    )
    assert extraction.directive_starts(_DEMO_DIRECTIVES) == len(got)
    assert extraction.short_name("Corelib.BinNums.IntDef.Z.add") == "Z.add"
    (bare,) = extraction.parse_directives('Extract Inductive list => list [ "[]" "( :: )" ].\n')
    assert bare["strings"] == ["list", "[]", "( :: )"], "the OCaml type may be a bare identifier"
    (unquoted,) = extraction.parse_directives("Extract Inductive bool => bool [ true false ].\n")
    assert unquoted["strings"] == ["bool", "true", "false"]
    # The count the parser is held to uses a looser pattern than the parser, so a form the parser does
    # not know is a difference between the two and stops the build in `collect`.
    foreign = _DEMO_DIRECTIVES + '  Extract Foreign Constant Demo.f => "demo_f".\n'
    assert extraction.directive_starts(foreign) == len(got) + 1
    assert extraction.directive_starts('Definition s := "Extract Constant a => b.".\n(* Extract Constant c *)\n') == 0


@pytest.mark.unit
def test_extraction_libraries_are_read_from_require_sentences_only() -> None:
    src = (
        "From Stdlib Require Extraction.\n"
        "From Stdlib Require Import ExtrOcamlBasic\n  ExtrOcamlNativeString.\n"
        "Require Stdlib.extraction.ExtrOcamlZInt.\n"
        "(* Require Import ExtrOcamlNatInt. *)\n"
        "Definition ExtrOcamlString := 0.\n"
    )
    assert extraction.required_libraries(src) == ["ExtrOcamlBasic", "ExtrOcamlNativeString", "ExtrOcamlZInt"]


@pytest.mark.unit
def test_extraction_occurrences_tell_application_value_and_match_arm() -> None:
    lam = "(fun x -> x)"
    match_fn = "(fun f2p1 f2p f1 p -> Zarith_shim.z_case p f2p1 f2p f1)"
    count = extraction.occurrences
    assert count("let f y = (fun x -> x) (g y)", lam) == {"applied": 1}
    assert count("let f = List.map (fun x -> x) l", lam) == {"value": 1}
    assert count("let f = (fun x -> x)", lam) == {"value": 1}
    assert count(f"let f p = {match_fn} (fun x -> x) (fun x -> x) (fun _ -> 0) p", lam, frozenset({match_fn})) == {
        "arm": 2
    }
    assert count("let f = Zarith_shim.z_sub2 a b", "Zarith_shim.z_sub") == {}, "a longer identifier is another name"
    assert count("let f = Zarith_shim.z_sub a b", "Zarith_shim.z_sub") == {"applied": 1}
    blanked = extraction.blank_ocaml('let s = "(fun x -> x) y" (* (fun x -> x) y *) in s')
    assert count(blanked, lam) == {} and len(blanked) == len('let s = "(fun x -> x) y" (* (fun x -> x) y *) in s')
    # A double quote written as a character must not open a string: everything after it would be read
    # as string content, or string content as code.
    for quote in ("'\"'", "'\\\"'"):
        after = extraction.blank_ocaml(f"let q = {quote} in (fun x -> x) y")
        assert count(after, lam) == {"applied": 1}, quote
        inside = extraction.blank_ocaml(f'let q = {quote} in let s = "(fun x -> x) y" in s')
        assert count(inside, lam) == {}, quote
    assert count(extraction.blank_ocaml("let f (x : 'a) (y : 'b) = (fun x -> x) y"), lam) == {"applied": 1}


@pytest.mark.unit
def test_extraction_review_gives_verdicts_and_passes_when_the_bad_realization_is_unused() -> None:
    report = extraction.review([_demo_unit("let api_f a b = Zarith_shim.z_add a b")], _DEMO_ALLOW, _demo_probe())
    assert report["directives"] == 4
    assert report["verdicts"] == {"checked": 1, "differs": 1, "mapping": 4, "trusted": 1}
    assert _problems(report) == {}
    (bad,) = [r for r in report["realizations"] if r["verdict"] == "differs"]
    assert bad["rocq"] == "Z.modulo" and bad["use"] == {"absent": ["demo-verified"]}


@pytest.mark.unit
def test_extraction_gate_rejects_an_unreviewed_stub() -> None:
    """Negative test named by the plan: one `Extract Constant` stub that nobody reviewed."""
    stub = _DEMO_DIRECTIVES + 'Extract Constant Demo.sqrtrem => "(fun a -> (a, a))".\n'
    report = extraction.review([_demo_unit("let api_f a = a", stub)], _DEMO_ALLOW, _demo_probe())
    assert _problems(report) == {"unreviewed": 1}
    assert "Demo.sqrtrem" in extraction.problem_lines(report)[0]
    changed = _DEMO_DIRECTIVES.replace('"Zarith_shim.z_one" ]', '"Zarith_shim.z_2p" ]')
    assert _problems(extraction.review([_demo_unit("", changed)], _DEMO_ALLOW, _demo_probe())) == {
        "unreviewed": 1,
        "allowlist_entry_without_directive": 1,
    }, "an inductive mapping is accepted only with the exact reviewed texts"


@pytest.mark.unit
def test_extraction_gate_rejects_a_use_that_is_not_recorded_and_a_record_without_use() -> None:
    using = _demo_unit(f"let api_f a b = {_DEMO_MODULO} a b")
    report = extraction.review([using], _DEMO_ALLOW, _demo_probe())
    assert _problems(report) == {"use_not_listed": 1}
    finding = {
        "stage": "demo-verified",
        "rocq": "Z.modulo",
        "ocaml": _DEMO_MODULO,
        "basis": "text",
        "sites": "",
        "note": "",
    }
    recorded = dict(_DEMO_ALLOW, findings=[finding])
    report = extraction.review([using], recorded, _demo_probe())
    assert _problems(report) == {}
    assert [(f["how"], f["applied"], f["live"]) for f in report["findings"]] == [("applied", 1, True)]
    unused = extraction.review([_demo_unit("let api_f a b = Zarith_shim.z_add a b")], recorded, _demo_probe())
    assert _problems(unused) == {"finding_without_use": 1}


@pytest.mark.unit
def test_extraction_gate_checks_the_quotations_of_a_shared_text_finding() -> None:
    directives = _DEMO_DIRECTIVES + (
        'Extract Inlined Constant Z.to_pos => "(fun x -> x)".\nExtract Inlined Constant Z.of_N => "(fun x -> x)".\n'
    )
    unit = _demo_unit("let api_q d =\n  (fun x -> x)   d", directives)
    assert _problems(extraction.review([unit], _DEMO_ALLOW, _demo_probe())) == {"shared_use_not_listed": 1}, (
        "a shared text settles nothing, so the case must be recorded or pinned"
    )
    pin = {"rocq": "Z.to_pos", "ocaml": "(fun x -> x)", "stages": ["demo-verified"]}
    pinned = extraction.review([unit], dict(_DEMO_ALLOW, unsettled=[pin]), _demo_probe())
    assert _problems(pinned) == {}
    assert pinned["unsettled"] == [{"stage": "demo-verified", "rocq": "Z.to_pos", "ocaml": "(fun x -> x)"}]
    # The same holds for a text any identity function extracts to, when it is only passed as a value.
    only_to_pos = _DEMO_DIRECTIVES + 'Extract Inlined Constant Z.to_pos => "(fun x -> x)".\n'
    passed = _demo_unit("let api_q l = List.map (fun x -> x) l", only_to_pos)
    assert _problems(extraction.review([passed], _DEMO_ALLOW, _demo_probe())) == {"shared_use_not_listed": 1}
    assert _problems(extraction.review([passed], dict(_DEMO_ALLOW, unsettled=[pin]), _demo_probe())) == {}
    gone = _demo_unit("let api_q d = d", directives)
    assert _problems(extraction.review([gone], dict(_DEMO_ALLOW, unsettled=[pin]), _demo_probe())) == {
        "unsettled_without_use": 1
    }
    evidence = {"source": "demo-verified/rocq/Api.v", "contains": "Z.to_pos d", "extracted": "(fun x -> x) d"}
    finding = {
        "stage": "demo-verified",
        "rocq": "Z.to_pos",
        "ocaml": "(fun x -> x)",
        "basis": "source",
        "sites": "",
        "note": "",
    }
    sources = {"demo-verified/rocq/Api.v": "Definition api_q d := Z.to_pos d."}

    def run(finding: dict[str, Any], files: dict[str, str] = sources) -> dict[str, int]:
        return _problems(extraction.review([unit], dict(_DEMO_ALLOW, findings=[finding]), _demo_probe(), files.get))

    assert run(dict(finding, evidence=[evidence])) == {}
    both = dict(_DEMO_ALLOW, findings=[dict(finding, evidence=[evidence])], unsettled=[pin])
    assert _problems(extraction.review([unit], both, _demo_probe(), sources.get)) == {"unsettled_without_use": 1}, (
        "a case that a finding settles is no longer unsettled"
    )
    assert run(finding) == {"finding_evidence_missing": 1}
    assert run(dict(finding, evidence=[evidence]), {}) == {"finding_evidence_missing": 1}
    assert run(dict(finding, evidence=[dict(evidence, extracted="(fun x -> x) e")])) == {"finding_evidence_missing": 1}


@pytest.mark.unit
def test_extraction_gate_needs_a_probe_record_for_the_shim_in_the_tree() -> None:
    unit = _demo_unit("let api_f a b = Zarith_shim.z_add a b")
    assert _problems(extraction.review([unit], _DEMO_ALLOW, _demo_probe(shim="another shim"))) == {"probe_missing": 2}
    unit["shim_definitions"]["Zarith_shim"].discard("z_add")
    assert _problems(extraction.review([unit], _DEMO_ALLOW, _demo_probe())) == {"shim_identifier_missing": 1}


@pytest.mark.unit
def test_extraction_gate_rejects_an_extraction_library_nobody_reviewed() -> None:
    unit = dict(_demo_unit("let api_f a b = Zarith_shim.z_add a b"), libraries=["ExtrOcamlBasic", "ExtrOcamlZInt"])
    reviewed = dict(_DEMO_ALLOW, libraries=[{"name": "ExtrOcamlBasic", "why": "read"}])
    report = extraction.review([unit], reviewed, _demo_probe())
    assert _problems(report) == {"library_unreviewed": 1}
    assert "ExtrOcamlZInt" in extraction.problem_lines(report)[0]
    assert report["libraries"] == [
        {"name": "ExtrOcamlBasic", "files": 1, "why": "read"},
        {"name": "ExtrOcamlZInt", "files": 1, "why": ""},
    ]
    both = dict(_DEMO_ALLOW, libraries=[*reviewed["libraries"], {"name": "ExtrOcamlZInt", "why": "read"}])
    assert _problems(extraction.review([unit], both, _demo_probe())) == {}
    unused = extraction.review([_demo_unit("let api_f a b = Zarith_shim.z_add a b")], both, _demo_probe())
    assert _problems(unused) == {"allowlist_entry_without_directive": 2}, "a reviewed library nobody requires is stale"
    implicit = dict(_demo_unit("let api_f a b = Zarith_shim.z_add a b"), implicit=1)
    assert _problems(extraction.review([implicit], _DEMO_ALLOW, _demo_probe())) == {"unreviewed": 1}


@pytest.mark.unit
def test_extraction_collect_stops_when_an_extraction_file_has_no_ocaml(monkeypatch: pytest.MonkeyPatch) -> None:
    """Without the extracted OCaml every realization of a file would be reported as unused."""
    monkeypatch.setattr(extraction, "targets_of", lambda root, rel: [])
    with pytest.raises(SystemExit, match="no tracked OCaml file"):
        extraction.collect(REPO_ROOT)


_SCOPE_EXTRACT = (
    "From Stdlib Require Import ExtrOcamlBasic.\n"
    'Extract Inlined Constant Z.add => "Zarith_shim.z_add".\n'
    'Extraction "demo_core_rocq.ml" api_f.\n'
)


@pytest.mark.unit
def test_extraction_collect_reads_every_rocq_file_and_every_target(tmp_path: Path) -> None:
    """A directive, a library or a target outside what the gate reads stops the build instead of passing."""
    good = {
        "demo-verified/rocq/Extract.v": _SCOPE_EXTRACT,
        "demo-verified/rocq/extracted/demo_core_rocq.ml": "let api_f a b = Zarith_shim.z_add a b\n",
    }
    (unit,) = extraction.collect(_git_repo(tmp_path / "good", good))
    assert unit["libraries"] == ["ExtrOcamlBasic"] and len(unit["directives"]) == 1

    # A directive that does not start its line, in a file with no other directive, still brings the file in.
    elsewhere = dict(good) | {
        "demo-verified/rocq/Api.v": 'Definition f := 0. Extract Constant f => "1".\nExtraction "api.ml" f.\n',
        "demo-verified/rocq/api.ml": "let f = 1\n",
    }
    assert "demo-verified/rocq/Api.v" in extraction.extraction_files(_git_repo(tmp_path / "elsewhere", elsewhere))
    with pytest.raises(SystemExit, match=r"Api\.v: parsed 0 of 1"):
        extraction.collect(tmp_path / "elsewhere")

    stray = dict(good) | {"demo-verified/rocq/Common.v": "From Stdlib Require Export ExtrOcamlZInt.\n"}
    with pytest.raises(SystemExit, match=r"Common\.v requires ExtrOcamlZInt"):
        extraction.collect(_git_repo(tmp_path / "stray", stray))

    two = dict(good)
    two["demo-verified/rocq/Extract.v"] += 'Extraction "second_core_rocq.ml" api_g.\n'
    with pytest.raises(SystemExit, match="second_core_rocq.ml is not a tracked file"):
        extraction.collect(_git_repo(tmp_path / "two", two))


@pytest.mark.unit
def test_extraction_gate_passes_on_the_tree_and_fails_when_a_record_is_dropped() -> None:
    units = extraction.collect(REPO_ROOT)
    allow, probe = extraction.load_allowlist(REPO_ROOT), extraction.load_probe(REPO_ROOT)

    def read(path: str) -> str | None:
        return ledgerlib.read_text(REPO_ROOT / path) if (REPO_ROOT / path).is_file() else None

    report = extraction.review(units, allow, probe, read)
    assert extraction.problem_lines(report) == []
    assert report["directives"] == sum(len(unit["directives"]) for unit in units)
    assert all(f["live"] for f in report["findings"])

    # A record and the tree must agree in both directions. With a record in the allowlist, dropping
    # it fails the gate; with none, a record of a use that is not in the tree fails it.
    changed = copy.deepcopy(allow)
    if allow.get("findings"):
        record = changed["findings"].pop(0)
    else:
        record = {
            "stage": units[0]["stage"],
            "rocq": "Z.sqrtrem",
            "ocaml": "(fun a -> (a, a))",
            "basis": "text",
            "sites": "none",
            "note": "a use that is not in the tree",
        }
        changed["findings"] = [record]
    lines = extraction.problem_lines(extraction.review(units, changed, probe, read))
    assert len(lines) == 1 and record["stage"] in lines[0] and record["rocq"] in lines[0]

    fewer = copy.deepcopy(allow)
    fewer["constants"][0]["pairs"].pop(0)
    assert _problems(extraction.review(units, fewer, probe, read)).keys() == {"unreviewed"}

    changed = copy.deepcopy(allow)
    if allow.get("unsettled"):
        pinned = changed["unsettled"][0]["stages"].pop(0)
    else:
        pinned = units[0]["stage"]
        changed["unsettled"] = [{"rocq": "Z.sqrtrem", "ocaml": "(fun a -> (a, a))", "stages": [pinned]}]
    lines = extraction.problem_lines(extraction.review(units, changed, probe, read))
    assert len(lines) == 1 and pinned in lines[0] and "[[unsettled]]" in lines[0]

    fewer = copy.deepcopy(allow)
    fewer["libraries"] = [lib for lib in fewer["libraries"] if lib["name"] != "ExtrOcamlBasic"]
    report = extraction.review(units, fewer, probe, read)
    assert _problems(report) == {"library_unreviewed": len(units)}, "every extraction file requires ExtrOcamlBasic"


@pytest.mark.unit
def test_companion_figures_stop_the_build_when_a_report_or_field_is_missing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = _git_repo(tmp_path, {"demo/reports/r.json": '{"status": "passed", "summary": {"total": 3, "cases": []}}'})
    monkeypatch.setattr(ledgerlib, "COMPANION_REPORTS", {"demo": {"demo/reports/r.json": ["status", "summary.total"]}})
    assert ledgerlib.companion_reports(root) == {
        "demo": {"demo/reports/r.json": {"status": "passed", "summary.total": 3}}
    }
    for fields, message in (
        (["summary.passed"], "is missing"),
        (["summary.cases"], "is not a plain value"),
    ):
        monkeypatch.setattr(ledgerlib, "COMPANION_REPORTS", {"demo": {"demo/reports/r.json": fields}})
        with pytest.raises(SystemExit, match=message):
            ledgerlib.companion_reports(root)
    monkeypatch.setattr(ledgerlib, "COMPANION_REPORTS", {"demo": {"demo/reports/absent.json": ["status"]}})
    with pytest.raises(SystemExit, match="not a tracked file"):
        ledgerlib.companion_reports(root)


@pytest.mark.unit
def test_every_registered_companion_field_is_printed_once() -> None:
    worded = {path: wording for _, _, _, reports in render_docs.COMPANIONS for path, wording in reports}
    registered = {path: fields for reports in ledgerlib.COMPANION_REPORTS.values() for path, fields in reports.items()}
    assert worded.keys() == registered.keys()
    for path, fields in registered.items():
        assert sorted(render_docs._FIELD.findall(worded[path])) == sorted(fields), path
    for _, _, description, reports in render_docs.COMPANIONS:
        for text in (description, *(render_docs._FIELD.sub("", wording) for _, wording in reports)):
            assert claims.scan(text) == {"figures": [], "flagged_wording": []}, text


# ---------------------------------------------------------------------------- root documents in other tests

_ROOT_DOCUMENT = re.compile(
    r"REPO_ROOT / '(?:README\.md|docs' / '(?:DEFECT_CATALOG\.md|TCB_AND_BRIDGES\.md|verification_map\.html))'"
)
_STAGE_ROW = re.compile(r"^\| \d+ \| \*\*`\w+`\*\* \|$")


def _needles_checked_against_root_documents(source: str) -> list[str]:
    """String literals that a test function compares with the text of a root document."""
    needles: list[str] = []
    for function in (n for n in ast.walk(ast.parse(source)) if isinstance(n, ast.FunctionDef)):
        documents = {
            node.targets[0].id
            for node in ast.walk(function)
            if isinstance(node, ast.Assign)
            and len(node.targets) == 1
            and isinstance(node.targets[0], ast.Name)
            and _ROOT_DOCUMENT.search(ast.unparse(node.value))
        }
        if not documents:
            continue
        loops = {
            node.target.id: [
                c.value for c in ast.walk(node.iter) if isinstance(c, ast.Constant) and isinstance(c.value, str)
            ]
            for node in ast.walk(function)
            if isinstance(node, ast.For) and isinstance(node.target, ast.Name)
        }
        for node in ast.walk(function):
            if not (isinstance(node, ast.Compare) and isinstance(node.ops[0], (ast.In, ast.NotIn))):
                continue
            if not (isinstance(node.comparators[0], ast.Name) and node.comparators[0].id in documents):
                continue
            if isinstance(node.left, ast.Name):
                needles += loops.get(node.left.id, [])
            needles += [
                c.value for c in ast.walk(node.left) if isinstance(c, ast.Constant) and isinstance(c.value, str)
            ]
    return needles


@pytest.mark.unit
def test_no_test_pins_a_figure_of_a_root_document() -> None:
    """The plan's grep gate: a test may check that a root document names a stage or links a file,
    never that it prints a figure. Figures are checked against their sources by the ledger gates."""
    sample = (
        "def test_x():\n"
        "    readme = (REPO_ROOT / 'README.md').read_text()\n"
        "    for needle in ('| 8 | **`Gauges_core`** |', '`3,955` exported operations'):\n"
        "        assert needle in readme\n"
        "    assert '[TCB](./docs/TCB_AND_BRIDGES.md)' in readme\n"
        "    other = (PROTO_ROOT / 'README.md').read_text()\n"
        "    assert '12 theorems' in other\n"
    )
    assert sorted(_needles_checked_against_root_documents(sample)) == [
        "[TCB](./docs/TCB_AND_BRIDGES.md)",
        "`3,955` exported operations",
        "| 8 | **`Gauges_core`** |",
    ]
    readers = 0
    for path in ledgerlib.tracked_files(REPO_ROOT, "*/tests/test_*.py", "*/tests/**/test_*.py"):
        if path.startswith("tools/ledger/"):
            continue
        needles = _needles_checked_against_root_documents(ledgerlib.read_text(REPO_ROOT / path))
        readers += bool(needles)
        for needle in needles:
            found = claims.scan("" if _STAGE_ROW.match(needle) else needle)
            assert found == {"figures": [], "flagged_wording": []}, f"{path} pins {needle!r} of a root document"
    assert readers, (
        "no test reads a root document any more: check that this detector still recognises how they are read"
    )


# --------------------------------------------------------------------------- scope boxes

_SCOPE_SOURCE = """
(* A comment with | bars | and a fake Inductive ghost := A | B. *)
Inductive tok : Type :=
  | TInt (z : Z)
  | TIdent (s : string)
  | TOp.

Inductive expr := EConst (z : Z) | EVar (s : string)
with stmt := SSkip | SSeq (a b : stmt) | SIf (c : expr) (t e : stmt).

Record cell : Type := mkCell { lo : Z; hi : Z; tag : option { n : nat | n < 3 } }.

Variant flag := On | Off.

Inductive wf : expr -> Prop :=
  | wf_const : forall z, wf (EConst z)
  | wf_match : forall e, (match e with EConst _ => True | EVar _ => False end) -> wf e.

Definition state := list cell.
"""


@pytest.mark.unit
def test_scope_counts_constructors_and_fields_from_the_source() -> None:
    def count(name: str) -> tuple[str, int | None]:
        found = scope.describe(_SCOPE_SOURCE, name)
        assert found is not None, name
        return found["kind"], found.get("count")

    assert count("tok") == ("inductive", 3)
    assert count("expr") == ("inductive", 2)  # the mutual partner is not counted with it
    assert count("stmt") == ("inductive", 3)  # declared on a `with` line
    assert count("cell") == ("record", 3)  # the bar inside a field type is not a field separator
    assert count("flag") == ("inductive", 2)
    assert count("wf") == ("inductive", 2)  # the bars of a `match` inside a constructor are not constructors
    assert count("state") == ("definition", None)
    assert scope.describe(_SCOPE_SOURCE, "ghost") is None, "a declaration inside a comment is not one"
    first = scope.describe(_SCOPE_SOURCE, "tok")
    assert first is not None and first["line"] == 3


@pytest.mark.unit
def test_scope_build_rejects_a_description_the_source_does_not_back(tmp_path: Path) -> None:
    def registry(extra: str) -> Path:
        return _git_repo(
            tmp_path,
            {
                "demo-verified/rocq/Types.v": _SCOPE_SOURCE,
                scope.REGISTRY: '[[stage]]\ndir = "demo-verified"\nmodel = "A token list."\n' + extra,
            },
        )

    good = '[[stage.type]]\nname = "tok"\nfile = "rocq/Types.v"\n[[stage.bound]]\ntext = "No keyword token."\nfile = "rocq/Types.v"\nat = "tok"\n'
    built = scope.build(registry(good), ["demo-verified"])["demo-verified"]
    assert built["types"] == [{"name": "tok", "file": "rocq/Types.v", "kind": "inductive", "line": 3, "count": 3}]
    assert built["bounds"][0]["at"] == "tok" and built["bounds"][0]["line"] == 3
    for bad, message in (
        ("", "names no central type"),
        ('[[stage.type]]\nname = "absent"\nfile = "rocq/Types.v"\n', "no declaration `absent`"),
        (good.replace('at = "tok"', 'at = "gone"'), "no declaration `gone`"),
        (good.replace("No keyword token.", "It has 3 tokens."), "carries the figure '3'"),
        (good.replace('"rocq/Types.v"\nat', '"rocq/Missing.v"\nat'), "no file rocq/Missing.v"),
    ):
        with pytest.raises(SystemExit, match=re.escape(message)):
            scope.build(registry(bad), ["demo-verified"])
    with pytest.raises(SystemExit, match="no entry for `other-verified`"):
        scope.build(registry(good), ["demo-verified", "other-verified"])
    with pytest.raises(SystemExit, match="is not a registered stage"):
        scope.build(registry(good), [])


@pytest.mark.unit
def test_every_stage_readme_opens_with_its_scope_box() -> None:
    blocks, inventory = render_docs.render_blocks()
    for stage in ledgerlib.load_registry():
        path = f"{stage['dir']}/README.md"
        box = blocks[path]["scope"]
        assert box.startswith("> **Scope of the Rocq model.** ") and "**Central types:**" in box, path
        lines = ledgerlib.read_text(REPO_ROOT / path).split("\n")
        assert lines[0].startswith("# ") and lines[2].startswith("<!-- BEGIN GENERATED: scope "), path
        for target in re.findall(r"\]\(([^)]+)\)", box):
            assert target.startswith(("./", "../")), f"{path}: link {target} is not explicitly relative"
            file, _, heading = target.partition("#")
            linked = (REPO_ROOT / stage["dir"] / file).resolve()
            assert linked.is_file(), f"{path}: link {target} leads nowhere"
            if heading:  # a link to a heading: the heading must exist, with the slug GitHub gives it
                slugs = {
                    re.sub(r"[^a-z0-9 -]", "", title.lower()).replace(" ", "-")
                    for title in re.findall(r"^#+ (.+)$", ledgerlib.read_text(linked), re.M)
                }
                assert heading in slugs, f"{path}: no heading `{heading}` in {file}"
        assert inventory["generated_figures"][f"scope.{stage['dir']}.sentences"]["kind"] == "recorded"


# --------------------------------------------------------------------------- replay and snapshots


@pytest.mark.unit
def test_replay_finds_the_sibling_directories_a_stage_build_reads(tmp_path: Path) -> None:
    root = _git_repo(
        tmp_path,
        {
            "a-verified/rocq/dune": "(coq.theory\n (name A)\n (theories Stdlib B))\n",
            "a-verified/rocq/verify.sh": "cmp zarith_shim.ml ../../d-verified/rocq/zarith_shim.ml\n",
            "b-verified/rocq/dune": "(coq.theory\n (name B)\n (theories C))\n",
            "c-verified/rocq/dune": "(coq.theory\n (name C))\n",
            "d-verified/rocq/zarith_shim.ml": "",
            "e-verified/rocq/dune": "(coq.theory\n (name E))\n",
        },
    )
    theories = replay_stage.theory_directories(root)
    assert theories == {"A": "a-verified", "B": "b-verified", "C": "c-verified", "E": "e-verified"}
    assert sorted(replay_stage.needed_directories(root, "a-verified", theories)) == [
        "b-verified",
        "c-verified",
        "d-verified",
    ]
    assert replay_stage.needed_directories(root, "e-verified", theories) == []


@pytest.mark.unit
def test_surface_snapshot_counts_figures_and_wording_like_the_inventory() -> None:
    counted = snapshot_surfaces._count(["It eliminates 438 confirmed issues.", "Stage 3 has `12` goals; 100% pass."])
    assert counted == {"figures": 3, "flagged_wording": {"100%": 1, "confirmed": 1, "eliminates": 1}}


_REPLAY_TREE = {
    "a-verified/rocq/verify.sh": "echo proof\n",
    "a-verified/rocq/A.v": "Theorem t : True. Proof. exact I. Qed.\n",
    "a-verified/rocq/rocq_report.json": "{}",
    "a-verified/rocq/extracted/a_core_rocq.ml": "let x = 1\n",
    "a-verified/diff/run_diff.sh": "echo diff\n",
    "a-verified/diff/diff_report.json": "{}",
    "b-verified/rocq/B.v": "",
    "b-verified/verify.sh": 'docker create --network=none "${B_IMAGE:-b-rocq:local}"\n',
    "b-verified/diff/rocq_report.json": "{}",
}


@pytest.mark.unit
def test_replay_record_locates_scripts_and_digests_inputs_without_reports(tmp_path: Path) -> None:
    root = _git_repo(tmp_path, _REPLAY_TREE)
    assert replays.script_of(root, "a-verified", "proof") == "a-verified/rocq/verify.sh"
    assert replays.script_of(root, "a-verified", "differential") == "a-verified/diff/run_diff.sh"
    # One script of the stage root stands for both kinds, and it runs on the host.
    assert replays.script_of(root, "b-verified", "proof") == replays.script_of(root, "b-verified", "differential")
    assert replays.drives_docker(root, "b-verified/verify.sh") and not replays.drives_docker(
        root, "a-verified/rocq/verify.sh"
    )
    assert replays.images_named(root, "b-verified/verify.sh") == ["b-rocq:local"]
    assert replays.input_files(root, "a-verified", "proof") == [
        "a-verified/rocq/A.v",
        "a-verified/rocq/extracted/a_core_rocq.ml",
        "a-verified/rocq/verify.sh",
    ]
    assert replays.input_files(root, "a-verified", "differential") == [
        "a-verified/diff/run_diff.sh",
        "a-verified/rocq/extracted/a_core_rocq.ml",
    ]
    before = replays.inputs_digest(root, "a-verified", "proof")
    (root / "a-verified/rocq/rocq_report.json").write_text('{"seconds": 2}', encoding="utf-8")
    assert replays.inputs_digest(root, "a-verified", "proof") == before, "a report is not an input"
    (root / "a-verified/rocq/A.v").write_text("Theorem t : True. Proof. trivial. Qed.\n", encoding="utf-8")
    assert replays.inputs_digest(root, "a-verified", "proof") != before


@pytest.mark.unit
def test_replay_record_counts_an_entry_only_while_its_inputs_are_unchanged(tmp_path: Path) -> None:
    root = _git_repo(tmp_path, _REPLAY_TREE)
    stages = ["a-verified", "b-verified"]
    empty = replays.build(root, stages)["kinds"]
    assert empty["proof"]["not_replayed"] == stages and empty["proof"]["passed"] == 0
    entry = {"status": "passed", "taken_on": "2026-12-12", "images": {"i:local": "sha256:aa"}}
    replays.merge(root, "proof", {"a-verified": dict(entry, inputs=replays.inputs_digest(root, "a-verified", "proof"))})
    failed = dict(entry, status="failed", last_line="probe exit code 1", frama_c="35.0~~dev (Bromine)")
    replays.merge(
        root,
        "differential",
        {"a-verified": dict(failed, inputs=replays.inputs_digest(root, "a-verified", "differential"))},
    )
    built = replays.build(root, stages)
    proof, differential = built["kinds"]["proof"], built["kinds"]["differential"]
    assert (proof["passed"], proof["not_replayed"], proof["images"]) == (1, ["b-verified"], {"i:local": ["sha256:aa"]})
    assert differential["passed"] == 0 and differential["frama_c"] == ["35.0~~dev (Bromine)"]
    assert differential["not_passed"] == [{"stage": "a-verified", "status": "failed", "last_line": "probe exit code 1"}]
    assert built["by_stage"]["a-verified"]["proof"]["inputs_unchanged_since"] is True
    # A later edit of an input takes the entry out of the count; it is listed as changed, not as passed.
    (root / "a-verified/rocq/A.v").write_text("(* edited *)\n", encoding="utf-8")
    after = replays.build(root, stages)["kinds"]["proof"]
    assert (after["passed"], after["inputs_changed_since_the_replay"]) == (0, ["a-verified"])
    assert after["days"] == [] and after["images"] == {}
    # A second merge replaces the entries it names and keeps the others.
    replays.merge(root, "proof", {"a-verified": dict(entry, inputs=replays.inputs_digest(root, "a-verified", "proof"))})
    assert replays.build(root, stages)["kinds"]["proof"]["passed"] == 1
    assert replays.load(root)["differential"]["a-verified"]["status"] == "failed"
    with pytest.raises(SystemExit, match="not stages"):
        replays.build(root, ["b-verified"])


@pytest.mark.unit
def test_replay_figures_of_the_documents_are_those_of_the_record() -> None:
    """The record is hand-run, not recomputed: what the documents print must be what it says today."""
    summary = json.loads(ledgerlib.read_text(ledgerlib.REPO_ROOT / "ledger/summary.json"))["replay"]
    stages = [s["dir"] for s in ledgerlib.load_registry()]
    assert summary["kinds"] == replays.build(ledgerlib.REPO_ROOT, stages)["kinds"]
    record = replays.load(ledgerlib.REPO_ROOT)
    for kind in replays.KINDS:
        counted = summary["kinds"][kind]
        listed = (
            counted["passed"]
            + len(counted["not_passed"])
            + len(counted["inputs_changed_since_the_replay"])
            + len(counted["not_replayed"])
        )
        assert listed == counted["stages_with_a_script"], kind
        for stage, entry in record[kind].items():
            assert entry["status"] in {"passed", "failed", "stale", "timeout", "error"}, (kind, stage)
            assert re.fullmatch(r"\d{4}-\d{2}-\d{2}", entry["taken_on"]), (kind, stage)
            assert entry["images"] and all(i.startswith("sha256:") for i in entry["images"].values()), (kind, stage)


@pytest.mark.unit
def test_scope_box_states_the_replay_of_each_script_as_the_record_has_it() -> None:
    fig = render_docs.Figures()
    passed = {"status": "passed", "taken_on": "2026-12-12", "inputs_unchanged_since": True}
    text = render_docs._scope_replay(
        "a-verified",
        {"proof": passed, "differential": dict(passed, status="failed", frama_c="35.0~~dev (Bromine)")},
        fig,
    )
    assert text.startswith("The proof script passed on `2026-12-12`.")
    assert "The differential script did not pass on `2026-12-12` against stock Frama-C `35.0~~dev (Bromine)`" in text
    assert "status `failed`" in text
    assert all(entry["kind"] == "relayed" and entry["source"] == "ledger/replay.json" for entry in fig.entries.values())
    # An entry whose inputs changed, or a missing one, is said to be so: neither reads as a pass.
    stale = render_docs._scope_replay("a-verified", {"proof": dict(passed, inputs_unchanged_since=False)}, fig)
    assert "changed after its replay" in stale and "passed" not in stale
    assert "The differential script has no entry" in stale


# ---------------------------------------------------------------------------- hook tables


@pytest.mark.unit
@pytest.mark.parametrize(
    ("line", "cells"),
    [
        ("| a | b |", ["a", "b"]),
        ("| `x | y` | b |", ["`x | y`", "b"]),  # a pipe inside a code span does not split
        (r"| a \| b | c |", [r"a \| b", "c"]),  # nor does an escaped one
        ("| `` `Both `` polarity | b |", ["`` `Both `` polarity", "b"]),  # a span closed by a run of the same length
        ("| a ` b | c |", ["a ` b", "c"]),  # an unclosed backtick is literal text
        ("| `[|`, `|]` | `f` |", ["`[|`, `|]`", "`f`"]),
    ],
)
def test_hook_table_rows_split_as_their_author_meant(line: str, cells: list[str]) -> None:
    assert hooks.split_row(line) == cells


@pytest.mark.unit
def test_hook_tables_render_to_rows_that_github_splits_the_same_way() -> None:
    data = hooks.load(REPO_ROOT)
    assert data["tables"], "no hook table recorded"
    for table in data["tables"]:
        rendered = hooks.render_table(table).split("\n")
        assert len(rendered) == len(table["rows"]) + 2
        for line, cells in zip([rendered[0], *rendered[2:]], [table["columns"], *table["rows"]], strict=True):
            assert hooks.split_row(line) == [re.sub(r"(?<!\\)\|", r"\\|", cell) for cell in cells]
            # GitHub splits a row on every unescaped pipe, code span or not.
            assert len(re.split(r"(?<!\\)\|", line.strip()[1:-1])) == len(table["columns"]), (
                f"{table['document']} {table['id']}: {line[:60]}"
            )


@pytest.mark.unit
def test_hook_rows_yield_issues_files_and_functions() -> None:
    columns = ["Issue", "Upstream File & Function", "Extracted Rocq Symbol(s) (Live Inputs)"]
    cells = [
        "`#12`, `#20`-`#22`",
        "`plugins/eva/src/values/offsm_value.ml` (`read_bit`)",
        "`Demo_core_rocq.api_f`, `api_g` (live `V_Offsetmap` encoded by `encode_slice`), `Stdlib.compare`",
    ]
    facts = hooks.derive(columns, cells)
    assert facts["issues"] == [12, 20, 21, 22]
    assert facts["upstream_files"] == ["plugins/eva/src/values/offsm_value.ml"]
    # Names inside parentheses describe the inputs; a qualified name of another module is not an extracted function.
    assert facts["symbols"] == [
        {"name": "api_f", "module": "Demo_core_rocq"},
        {"name": "api_g", "module": "Demo_core_rocq"},
    ]
    declared = {"Demo_core_rocq": {"api_f"}, "Other_rocq": {"api_h", "api_f"}}
    assert hooks.resolve({"name": "api_f", "module": "Demo_core_rocq"}, declared)["status"] == "declared"
    assert hooks.resolve({"name": "api_g", "module": "Demo_core_rocq"}, declared)["status"] == "not declared"
    assert hooks.resolve({"name": "api_f"}, declared)["status"] == "declared by several modules"
    assert hooks.resolve({"name": "api_f", "module": "Gone_rocq"}, declared)["status"] == "module not extracted here"


@pytest.mark.unit
def test_hook_matrix_of_the_ledger_is_that_of_the_recorded_tables() -> None:
    matrix = hooks.build(REPO_ROOT)
    summary = json.loads(ledgerlib.read_text(REPO_ROOT / "ledger" / "summary.json"))["hook_tables"]
    assert summary["totals"] == matrix["totals"] and summary["not_declared"] == matrix["not_declared"]
    totals = matrix["totals"]
    assert totals["functions_named"] == (
        totals["declared"] + totals["declared_by_several_modules"] + len(matrix["not_declared"])
    )
    # A name is attributed to one stage or to none: summed over the stages, no name of a row counts twice.
    attributed = [name for entry in matrix["by_stage"].values() for name in entry["functions_named"]]
    assert len(attributed) == len(set(attributed)) <= totals["declared"]
    stages = {s["dir"] for s in ledgerlib.load_registry()}
    for directory, entry in matrix["by_stage"].items():
        if directory in stages:
            data = json.loads(ledgerlib.read_text(REPO_ROOT / "ledger" / "stages" / f"{directory}.json"))
            assert data["hook_tables"] == entry
    # Every table sits in its document between the markers of its block, once.
    for table in hooks.load(REPO_ROOT)["tables"]:
        text = ledgerlib.read_text(REPO_ROOT / table["document"])
        assert text.count(f"<!-- BEGIN GENERATED: {table['id']} ") == 1, f"{table['document']}: {table['id']}"
        assert table["layer"] == table["document"].split("/")[1]


@pytest.mark.unit
def test_unqualified_hook_names_take_the_module_of_their_header_or_no_stage() -> None:
    declared = {"Hptmap_core_rocq": {"pt_find"}, "Taint_core_rocq": {"pt_find"}}
    facts = hooks.derive(["Frama-C API", "Routed `Hptmap_core_rocq` Symbol(s)"], ["`find`", "`pt_find`"])
    assert facts["symbols"] == [{"name": "pt_find", "module": "Hptmap_core_rocq"}]
    assert hooks.resolve(facts["symbols"][0], declared) == {"status": "declared", "modules": ["Hptmap_core_rocq"]}
    bare = hooks.derive(["Frama-C API", "Extracted Symbol(s)"], ["`find`", "`pt_find`"])["symbols"][0]
    assert hooks.resolve(bare, declared)["status"] == "declared by several modules"


@pytest.mark.unit
def test_hook_tables_stay_hand_written_for_the_claims_scan() -> None:
    table = "| Issue | Symbol |\n| :--- | :--- |\n| `#7` | `f` eliminates 3 of 4 cases, 100% live |"
    wrapped = f"<!-- BEGIN GENERATED: hooks-2 (python tools/ledger/render_docs.py) -->\n{table}\n<!-- END GENERATED: hooks-2 -->"
    computed = wrapped.replace("hooks-2", "headline")
    assert [f["text"] for f in claims.scan(wrapped)["figures"]] == [f["text"] for f in claims.scan(table)["figures"]]
    assert [w["text"].lower() for w in claims.scan(wrapped)["flagged_wording"]] == ["eliminates", "100%"]
    assert claims.scan(computed) == {"figures": [], "flagged_wording": []}
    # Line numbers stay those of the file.
    assert {f["line"] for f in claims.scan(wrapped)["figures"]} == {4}
