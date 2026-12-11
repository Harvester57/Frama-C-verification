"""Tests of the evidence ledger tools. They check the tools against small inputs with known answers
and check that the gates really fail when a document or the ledger is tampered with."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

import ledgerlib
import pytest
import render_docs
import testing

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
    documents = "\n".join(ledgerlib.read_text(REPO_ROOT / p) for p in ("README.md", "docs/DEFECT_CATALOG.md"))
    for key, entry in inventory["generated_figures"].items():
        assert entry["source"] and entry["formula"], key
        if isinstance(entry["value"], int):
            assert f"`{entry['value']:,}`" in documents, f"{key} = {entry['value']} is not printed"
    for claim in inventory["withdrawn_baseline_claims"]:
        assert claim["status"] == "unsupported" and claim["reason"]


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
    allowed = {"9.2", "34.0", "35.0", "50", "3"}  # tool versions, the `#verified-stages-50` anchor, "Phase 3"
    stage_numbers = {str(s["number"]) for s in ledgerlib.load_registry()}
    for doc_blocks in blocks.values():
        for block_id, text in doc_blocks.items():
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
def test_gate_detects_a_hand_edited_figure(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Negative test of the gate: change one generated figure and the check must report the file."""
    fresh = render_docs.rendered_files()
    tampered = re.sub(r"`(\d[\d,]*)` extraction roots", "`9,999` extraction roots", fresh["README.md"], count=1)
    assert tampered != fresh["README.md"]
    for rel, text in fresh.items():
        ledgerlib.write_text(tmp_path / rel, tampered if rel == "README.md" else text)
    monkeypatch.setattr(render_docs, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(render_docs, "rendered_files", lambda: fresh)
    assert render_docs.out_of_date() == ["README.md"]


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
