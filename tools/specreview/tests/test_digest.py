"""The specification digests and their reviews keep the format digest.py checks."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "ledger"))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import digest  # noqa: E402
import ledgerlib  # noqa: E402

pytestmark = pytest.mark.unit


def test_a_claim_runs_over_its_indented_lines_and_is_written_once() -> None:
    text = "- [C1] first `a.v:1`\n  continued\n\n- [C2] second `b.v:2`\nnot a claim\n"
    assert digest.claims_of(text) == {"C1": "first `a.v:1` continued", "C2": "second `b.v:2`"}
    with pytest.raises(ValueError):
        digest.claims_of("- [C1] one `a.v:1`\n- [C1] again `a.v:2`\n")


def test_the_totals_count_verdicts_and_kinds() -> None:
    review = {
        "claims": [{"verdict": "upheld"}, {"verdict": "imprecise"}, {"verdict": "upheld"}],
        "findings": [{"kind": "fidelity"}],
    }
    totals = digest.totals_of(review)
    assert totals["claims"] == 3 and totals["findings"] == 1
    assert totals["by_verdict"] == {"upheld": 2, "refuted": 0, "imprecise": 1, "unverifiable": 0}
    assert totals["findings_by_kind"]["fidelity"] == 1 and sum(totals["findings_by_kind"].values()) == 1


def test_the_template_has_the_six_sections_in_order() -> None:
    text = digest.TEMPLATE.format(stage="ival-verified", upstream="0" * 40)
    positions = [text.find("\n" + heading + "\n") for heading in digest.SECTIONS]
    assert all(p >= 0 for p in positions) and positions == sorted(positions)


def test_every_committed_digest_and_review_keeps_the_format() -> None:
    # The upstream citations are checked by `digest.py --check` where ../frama-c-verified is present;
    # here only the citations of this tree are.
    root = ledgerlib.REPO_ROOT
    reviewed = 0
    for stage in digest.stages():
        if not (root / stage / digest.DIGEST).exists():
            continue
        problems, claims, upstream = digest.check_digest(root, stage, fork_present=False)
        assert problems == [], problems
        assert upstream is not None
        if (root / digest.REVIEW_DIR / f"{stage}.json").exists():
            assert digest.check_review(root, stage, claims) == []
            reviewed += 1
    assert reviewed >= 1


def test_every_review_belongs_to_a_digest_of_the_shortlist() -> None:
    root = ledgerlib.REPO_ROOT
    for path in sorted((root / digest.REVIEW_DIR).glob("*.json")):
        if path.stem.endswith("-verified") or path.stem == "cil-clight-bridge":
            review = json.loads(ledgerlib.read_text(path))
            assert review["stage"] == path.stem and path.stem in digest.stages()
            assert (root / path.stem / digest.DIGEST).exists()
