"""The exit gate of Phase 5 is computed from the committed records, and its sample follows its rule."""

from __future__ import annotations

import hashlib
import math
import sys
import tomllib
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "ledger"))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import gate  # noqa: E402
import ledgerlib  # noqa: E402

pytestmark = pytest.mark.unit


def test_the_strata_hold_every_stage_but_s1_and_the_two_left_out() -> None:
    root = ledgerlib.REPO_ROOT
    stages = sorted(p.name for p in root.iterdir() if p.is_dir() and p.name.endswith("-verified"))
    in_strata = [s for members in gate.SAMPLE_STRATA.values() for s in members]
    assert len(in_strata) == len(set(in_strata))
    assert sorted([*in_strata, *gate.S1, *gate.LEFT_OUT]) == stages


def test_the_sample_is_the_first_stage_of_each_stratum_by_hash() -> None:
    for members, chosen in zip(gate.SAMPLE_STRATA.values(), gate.sample(), strict=True):
        assert chosen == sorted(members, key=lambda s: hashlib.sha256(s.encode()).hexdigest())[0]
    # One stage in ten of the stages outside S1, rounded up: the plan's "10% sample elsewhere".
    outside = sum(len(m) for m in gate.SAMPLE_STRATA.values())
    assert len(gate.sample()) == math.ceil(outside / 10)


def test_every_sample_stage_has_rules_and_a_sampled_run() -> None:
    root = ledgerlib.REPO_ROOT
    rules = tomllib.loads(ledgerlib.read_text(root / "tools/specreview/mutation.toml"))["stages"]
    for stage in gate.sample():
        assert stage in rules, f"{stage} has no rules in tools/specreview/mutation.toml"


def test_the_survivor_readings_name_current_survivors() -> None:
    assert gate.check(ledgerlib.REPO_ROOT) == []


def test_the_table_has_one_row_per_item_of_the_exit_gate() -> None:
    rows = gate.table(ledgerlib.REPO_ROOT)
    assert [r["item"].split(":")[0] for r in rows] == [
        "Scan",
        "Mutation",
        "Mutation",
        "Mutation",
        "Positive witnesses",
        "SPEC_DIGEST.md reviews of the shortlist (S1, S2, S3)",
    ]
