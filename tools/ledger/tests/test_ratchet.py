"""Unit tests for the Phase 6 Class A liveness ratchet (`tools/ledger/ratchet.py`),
unified Track B base image hygiene, and scheduled recomputation sharding."""

from __future__ import annotations

import subprocess
from pathlib import Path
from typing import Any

import ledgerlib
import pytest
import ratchet
import render_docs
import scheduled_recompute


def _snapshot(ops_by_stage: dict[str, dict[str, str]], digest: str = "a" * 64) -> dict[str, Any]:
    counts: dict[str, int] = {"A1": 0, "A2": 0, "B": 0, "C": 0, "D": 0, "unmeasured": 0}
    class_a: dict[str, dict[str, str]] = {}
    for stage, ops in sorted(ops_by_stage.items()):
        stage_a: dict[str, str] = {}
        for op, cls in sorted(ops.items()):
            counts[cls] = counts.get(cls, 0) + 1
            if cls in ratchet.CLASS_A:
                stage_a[op] = cls
        if stage_a:
            class_a[stage] = stage_a
    return {
        "note": ratchet.NOTE,
        "taken_on": "2026-12-15",
        "manifest_digest": digest,
        "class_a_total": counts["A1"] + counts["A2"],
        "counts": counts,
        "class_a_operations": class_a,
        "all_operations": ops_by_stage,
    }


def _empty_waivers() -> dict[str, list[dict[str, Any]]]:
    return {"operation_waivers": [], "count_waivers": []}


@pytest.mark.unit
def test_ratchet_passes_when_class_a_unchanged_or_promoted() -> None:
    base = _snapshot({"ival-verified": {"api_add": "A1", "api_sub": "C"}, "octagons-verified": {"api_join": "A2"}})
    same = _snapshot({"ival-verified": {"api_add": "A1", "api_sub": "C"}, "octagons-verified": {"api_join": "A2"}})
    verdict = ratchet.evaluate(base, same, _empty_waivers())
    assert verdict["passed"] is True
    assert verdict["regressions"] == []
    assert verdict["class_a_delta"] == 0

    promoted = _snapshot({"ival-verified": {"api_add": "A1", "api_sub": "A1"}, "octagons-verified": {"api_join": "A2"}})
    verdict_up = ratchet.evaluate(base, promoted, _empty_waivers())
    assert verdict_up["passed"] is True
    assert verdict_up["class_a_delta"] == 1
    assert len(verdict_up["promotions"]) == 1


@pytest.mark.unit
def test_ratchet_never_gates_raw_extraction_root_pruning() -> None:
    """Pruning Class B/C/D/unmeasured operations reduces total extraction roots and must pass."""
    base = _snapshot(
        {
            "ival-verified": {
                "api_add": "A1",
                "api_unused_1": "C",
                "api_unused_2": "D",
                "api_const": "unmeasured",
            }
        }
    )
    pruned = _snapshot({"ival-verified": {"api_add": "A1"}})
    verdict = ratchet.evaluate(base, pruned, _empty_waivers())
    assert verdict["passed"] is True
    assert verdict["class_a_delta"] == 0


@pytest.mark.unit
@pytest.mark.parametrize(("from_cls", "to_cls"), [("A1", "B"), ("A1", "C"), ("A1", "D"), ("A2", "B"), ("A2", "C")])
def test_ratchet_rejects_unwaived_regression_even_when_total_count_unchanged(from_cls: str, to_cls: str) -> None:
    """Promoting another operation cannot mask an unwaived A1/A2 -> B/C/D regression."""
    base = _snapshot({"demo-verified": {"op_old": from_cls, "op_other": "C"}})
    regressed = _snapshot({"demo-verified": {"op_old": to_cls, "op_other": "A1"}})
    verdict = ratchet.evaluate(base, regressed, _empty_waivers())
    assert verdict["passed"] is False
    assert verdict["class_a_delta"] == 0
    assert verdict["regressions"] == [
        {"stage": "demo-verified", "operation": "op_old", "from_class": from_cls, "to_class": to_cls}
    ]


@pytest.mark.unit
def test_ratchet_accepts_reviewed_operation_waiver_and_count_waiver() -> None:
    base = _snapshot({"demo-verified": {"op_a1": "A1", "op_a2": "A2"}})
    regressed = _snapshot({"demo-verified": {"op_a1": "B", "op_a2": "A2"}})
    waivers = {
        "operation_waivers": [
            {
                "stage": "demo-verified",
                "operation": "op_a1",
                "from_class": "A1",
                "to_class": "B",
                "reason": "Temporary fallback during adapter refactor",
                "approved_by": "owner",
                "date": "2026-12-15",
            }
        ],
        "count_waivers": [],
    }
    verdict = ratchet.evaluate(base, regressed, waivers)
    assert verdict["passed"] is True
    assert verdict["unwaived_drop"] == 0
    assert len(verdict["waived_regressions"]) == 1

    # Removing a Class A operation without an operation waiver drops Class A count -> fails without count waiver.
    removed = _snapshot({"demo-verified": {"op_a2": "A2"}})
    fail_verdict = ratchet.evaluate(base, removed, _empty_waivers())
    assert fail_verdict["passed"] is False
    assert fail_verdict["unwaived_drop"] == 1

    # With an explicit count waiver, the intentional removal passes.
    cnt_waivers = {
        "operation_waivers": [],
        "count_waivers": [
            {
                "id": "prune-op-a1",
                "max_drop": 1,
                "reason": "Merged duplicate entry point op_a1 into op_a2",
                "approved_by": "owner",
                "date": "2026-12-15",
            }
        ],
    }
    pass_verdict = ratchet.evaluate(base, removed, cnt_waivers)
    assert pass_verdict["passed"] is True
    assert len(pass_verdict["active_count_waivers"]) == 1


@pytest.mark.unit
def test_ratchet_renders_active_waivers_in_readme_row(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    base = _snapshot({"demo-verified": {"op_a1": "A1", "op_a2": "A2"}})
    curr = _snapshot({"demo-verified": {"op_a1": "B", "op_a2": "A2"}})
    (tmp_path / "ledger").mkdir(parents=True)
    ratchet.write_baseline(tmp_path, base)
    (tmp_path / ratchet.WAIVERS).write_text(
        "[[operation_waivers]]\n"
        'stage = "demo-verified"\n'
        'operation = "op_a1"\n'
        'from_class = "A1"\n'
        'to_class = "B"\n'
        'reason = "Temporary waiver for test"\n'
        'approved_by = "owner"\n'
        'date = "2026-12-15"\n'
        "count_waivers = []\n",
        encoding="utf-8",
    )
    monkeypatch.setattr(render_docs, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(ratchet, "extract_liveness_snapshot", lambda _root: curr)
    fig = render_docs.Figures()
    row = render_docs.render_ratchet_row(fig)
    assert "demo-verified::op_a1" in row
    assert "Temporary waiver for test" in row
    assert "active waivers (`1`)" in row


@pytest.mark.unit
def test_ratchet_base_ref_catches_unwaived_baseline_lowering(tmp_path: Path) -> None:
    """Tampering with ledger/ratchet_baseline.json on a branch is caught via --base-ref."""
    (tmp_path / "ledger").mkdir(parents=True)
    base = _snapshot({"demo-verified": {"op_a1": "A1", "op_a2": "A2"}})
    ratchet.write_baseline(tmp_path, base)
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    subprocess.run(["git", "-C", str(tmp_path), "add", "-A"], check=True)
    subprocess.run(
        [
            "git",
            "-C",
            str(tmp_path),
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@example.invalid",
            "commit",
            "-qm",
            "base",
        ],
        check=True,
    )
    ref_baseline = ratchet.load_baseline_from_git_ref(tmp_path, "HEAD")
    assert ref_baseline is not None
    assert ref_baseline["class_a_total"] == 2
    # Lower the working tree baseline + current snapshot to 1 without a waiver.
    lowered = _snapshot({"demo-verified": {"op_a1": "B", "op_a2": "A2"}})
    ratchet.write_baseline(tmp_path, lowered)
    # Against tampered working-tree baseline it would pass, but against git HEAD it MUST fail.
    assert ratchet.evaluate(ratchet.load_baseline(tmp_path), lowered, _empty_waivers())["passed"] is True
    assert ratchet.evaluate(ref_baseline, lowered, _empty_waivers())["passed"] is False


@pytest.mark.unit
def test_unified_track_b_base_and_thin_shims() -> None:
    root = ledgerlib.REPO_ROOT
    base_df = (root / "docker" / "track-b-base" / "Dockerfile").read_text(encoding="utf-8")
    for pinned in (
        "ocaml/opam:debian-13-ocaml-5.5@",
        "rocq-core.9.2.1",
        "coq-core.9.2.1",
        "rocq-stdlib.9.2.0",
        "coq-flocq.4.2.2",
        "coq-compcert.3.18",
        "zarith.1.14",
    ):
        assert pinned in base_df, f"missing pinned Track B package {pinned} in docker/track-b-base/Dockerfile"
    shims = sorted(root.glob("*/docker/Dockerfile.rocq"))
    assert len(shims) == 53
    prefixes: set[bytes] = set()
    for shim in shims:
        raw = shim.read_bytes()
        assert b"\r" not in raw, f"CRLF in {shim}"
        text = raw.decode("utf-8")
        assert "ARG TRACK_B_BASE=ghcr.io/harvester57/frama-c-verification-track-b:latest" in text
        assert "FROM ${TRACK_B_BASE}" in text
        assert "opam install" not in text, f"{shim} should be a thin FROM shim, not an inline opam build"
        prefixes.add(raw.split(b"LABEL", 1)[0])
    assert len(prefixes) == 1, "all 53 Dockerfile.rocq shims must share a byte-identical pre-LABEL prefix"


@pytest.mark.unit
def test_scheduled_recompute_sharding_partitions_all_50_stages() -> None:
    root = ledgerlib.REPO_ROOT
    proof_stages = scheduled_recompute.stages_for_kind(root, "proof")
    diff_stages = scheduled_recompute.stages_for_kind(root, "differential")
    assert len(proof_stages) == 51
    # All 51 stages (including hptmap-verified) now provide a container-native diff/run_diff.sh.
    assert len(diff_stages) == 51
    for kind_stages in (proof_stages, diff_stages):
        shards = [scheduled_recompute.shard_slice(kind_stages, idx, 5) for idx in range(5)]
        flat = [s for sh in shards for s in sh]
        assert len(flat) == len(set(flat)) == len(kind_stages)
        assert sorted(flat) == sorted(kind_stages)
