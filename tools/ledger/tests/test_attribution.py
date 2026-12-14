"""The classification files of dropin-integration are the attribution computed from the ablation records."""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import attribution  # noqa: E402
import ledgerlib  # noqa: E402

ROOT = Path(__file__).resolve().parents[3]


def _record() -> tuple[dict[str, Any], dict[str, Any]]:
    """Two steps. a/x changes at A and A's list credits it; a/y changes at A and only B's list names it;
    b/z changes at B, no list names it, and reverting #9 brings it back; b/w changes at B and nothing explains it."""
    t1 = {
        "layers": [
            {"step": 1, "layer": "A", "delta": ["a/x", "a/y"], "generated_delta": [], "cram_delta": []},
            {"step": 2, "layer": "B", "delta": ["b/z", "b/w"], "generated_delta": ["b/gen_w.0.c"], "cram_delta": []},
        ],
        "file_issues": {"A": {"a/x": [1]}, "B": {"a/y": [2], "c/v": [3]}},
        "unified_patch_issues": {},
        "final": {
            "by_key": {"a/x": {}, "a/y": {}, "b/z": {}, "b/w": {}},
            "generated": {"by_key": {"b/gen_w.0.c": {"case": "b/w"}}},
            "cram": {"by_key": {}},
        },
    }
    t2 = {
        "issues": [
            {"issue": 1, "status": "run", "cases": {"a/x": "back"}, "collateral_back": []},
            {"issue": 9, "status": "run", "cases": {}, "collateral_back": ["b/z"]},
            {"issue": 2, "status": "layer-attributed (entangled hunks)"},
        ]
    }
    return t1, t2


@pytest.mark.unit
def test_attribution_rules_on_a_small_record() -> None:
    t1, t2 = _record()
    data = attribution.compute(t1, t2, {1: ["soundness"], 3: ["crash"]})
    a, b = data["layers"]["A"], data["layers"]["B"]
    x, y = a["classifications"]["a/x"], a["classifications"]["a/y"]
    assert (x["attribution"], x["issues"], x["category"], x["tier2"]) == (
        "this layer",
        [1],
        "soundness",
        {"#1": "back"},
    )
    assert (y["attribution"], y["credited_in"], y["issues"], y["category"]) == (
        "another layer",
        ["B"],
        [2],
        "not computed",
    )
    assert y["tier2"] == {"#2": "layer-attributed (entangled hunks)"}
    z, w = b["classifications"]["b/z"], b["classifications"]["b/w"]
    assert (z["attribution"], z["issues"], z["category"]) == ("issue revert", [9], "not computed")
    assert (w["attribution"], w["category"], w["outputs"]) == ("none", "unattributed", ["b/gen_w.0.c", "log"])
    # B's list names a/y (changed at A) and c/v (changed nowhere): both are former entries with no change at B.
    assert b["former_entries_without_a_change_here"] == {
        "a/y": {"issues": [2], "changed_at": ["A"]},
        "c/v": {"issues": [3], "changed_at": []},
    }
    assert data["layers"]["unified_patch"]["step"] is None


@pytest.mark.unit
def test_a_category_needs_one_computed_impact_shared_by_every_issue() -> None:
    impacts = {1: ["soundness"], 2: ["soundness"], 3: ["crash"], 4: ["crash", "soundness"]}
    assert attribution.category("none", [1], impacts) == "unattributed"
    assert attribution.category("this layer", [1, 2], impacts) == "soundness"
    assert attribution.category("this layer", [1, 3], impacts) == "not computed"
    assert attribution.category("this layer", [1, 5], impacts) == "not computed"
    assert attribution.category("this layer", [4], impacts) == "not computed"
    assert attribution.category("this layer", [], impacts) == "not computed"


@pytest.mark.unit
def test_the_classification_files_are_the_generated_ones() -> None:
    generated = attribution.classification_files(ROOT)
    committed = ledgerlib.tracked_files(ROOT, "dropin-integration/*/ptests_classification.json")
    assert sorted(generated) == committed
    for path, text in generated.items():
        assert ledgerlib.read_text(ROOT / path) == text, f"{path}: run python tools/ledger/render_docs.py"


@pytest.mark.unit
def test_an_allowlist_holds_the_attributed_changes_of_its_stack() -> None:
    files = {p.split("/")[1]: json.loads(t) for p, t in attribution.classification_files(ROOT).items()}
    for layer, data in files.items():
        upto = files[data["tier1"]["stack_ends_at"]]["tier1"]["step"]
        expected = {
            key
            for other in files.values()
            if other["tier1"]["step"] is not None and other["tier1"]["step"] <= upto
            for key, entry in other["classifications"].items()
            if entry["attribution"] != "none"
        }
        allow = attribution.allowlist(ROOT, layer)
        assert set(allow) == expected, layer
        assert {v["category"] for v in allow.values()} <= {"soundness_fix", "precision"}
