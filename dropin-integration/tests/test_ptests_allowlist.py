"""The layer reports check the upstream ptests against the allowlist read from the generated classification files."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

DI = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(DI))
import ptests_allowlist  # noqa: E402


def _files() -> dict[str, dict]:
    return {
        p.parent.name: json.loads(p.read_text(encoding="utf-8"))
        for p in sorted(DI.glob("*/ptests_classification.json"))
    }


@pytest.mark.unit
def test_an_allowlist_holds_the_attributed_changes_of_its_stack() -> None:
    files = _files()
    for layer, data in files.items():
        upto = files[data["tier1"]["stack_ends_at"]]["tier1"]["step"]
        expected = {
            key
            for other in files.values()
            if other["tier1"]["step"] is not None and other["tier1"]["step"] <= upto
            for key, entry in other["classifications"].items()
            if entry["attribution"] != "none"
        }
        allow = ptests_allowlist.allowlist(layer)
        assert set(allow) == expected, layer
        assert {v["category"] for v in allow.values()} <= {"soundness_fix", "precision"}
        for key, v in allow.items():
            entry = files[v["layer"]]["classifications"][key]
            assert (v["category"] == "soundness_fix") == (entry["category"] == "soundness"), key


@pytest.mark.unit
def test_the_layer_reports_read_only_the_staged_dropin_tree() -> None:
    """A layer runs on a staged copy of dropin-integration/: its report must not reach for tools/ or ledger/."""
    for script in sorted(DI.glob("*/*_report.py")):
        text = script.read_text(encoding="utf-8")
        assert '"tools"' not in text and "import attribution" not in text, script.name
