"""Host QA test suite for Stage 43 (FromPdgSlicing_core / from-pdg-slicing-verified)."""

from __future__ import annotations

import json
import pathlib
import re

STAGE_DIR = pathlib.Path(__file__).resolve().parents[1]
REPO_ROOT = STAGE_DIR.parent
ROCQ_DIR = STAGE_DIR / "rocq"
DIFF_DIR = STAGE_DIR / "diff"

EXPECTED_DEFECT_ISSUES: dict[str, int] = {f"FPS-{i:02d}": 310 + i for i in range(1, 21)}

EMOJI_RE = re.compile(
    "[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e6-\U0001f1ff]",
)
MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")


def _load_json(path: pathlib.Path) -> dict[str, object]:
    data: dict[str, object] = json.loads(path.read_text(encoding="utf-8"))
    return data


def test_rocq_report_all_six_gates_passed() -> None:
    report = _load_json(ROCQ_DIR / "rocq_report.json")
    assert report["track"] == "B"
    assert report["tool"] == "rocq"
    assert report["status"] == "passed"
    assert report["gates_passed"] == 6
    assert report["from_pdg_slicing_build_warning_count"] == 0
    assert report["admitted_count"] == 0
    assert report["zero_custom_axioms"] is True
    assert report["zero_compcert_parameters_core"] is True
    assert report["unexpected_axioms"] == []
    assert report["zero_obj_magic"] is True
    assert report["zero_assert_false"] is True
    assert report["zero_physical_equality"] is True
    assert report["zero_mutable_refs"] is True
    assert report["zero_rdefinitions_extracted"] is True
    assert report["zero_classical_extracted"] is True
    assert report["shim_identical_to_fval"] is True
    assert report["extraction_identical_to_committed"] is True
    assert report["ocaml_compile_ok"] is True
    assert report["signature_check_ok"] is True
    assert report["smoke_test_ok"] is True
    assert report["exported_operations_count"] == 75
    assert report["verified_operations_count"] == 47
    assert report["upstream_operations_count"] == 28
    assert report["assumptions_checked"] == report["theorem_count"]
    assert isinstance(report["theorem_count"], int) and report["theorem_count"] >= 85
    closed_count = report["closed_under_global_context_count"]
    assert isinstance(closed_count, int) and closed_count >= 80
    assert report["negative_witness_count"] == 20

    witnesses = report["negative_witnesses"]
    assert isinstance(witnesses, list) and len(witnesses) == 20
    diff_ids = set()
    for w in witnesses:
        assert isinstance(w, dict)
        assert w["classification"] == "bug"
        assert w["live_status"] == "confirmed_live"
        assert len(w["refutations"]) >= 1
        assert len(w["fixed_theorems"]) >= 1
        diff_ids.add(w["diff_report_id"])
    assert diff_ids == set(EXPECTED_DEFECT_ISSUES.keys())


def test_axiom_coverage_complete() -> None:
    cov = _load_json(ROCQ_DIR / "axiom_coverage.json")
    report = _load_json(ROCQ_DIR / "rocq_report.json")
    assert cov["unexpected_axioms"] == []
    assert cov["assumptions_checked"] == report["assumptions_checked"]
    assert cov["closed_count"] == report["closed_under_global_context_count"]
    per_thm = cov["per_theorem"]
    assert isinstance(per_thm, dict)
    assert len(per_thm) == cov["assumptions_checked"]


def test_diff_report_five_parts_passed() -> None:
    diff = _load_json(DIFF_DIR / "diff_report.json")
    assert diff["stage"] == "FromPdgSlicing_core"
    assert diff["status"] == "passed"
    assert diff["seed"] == 42

    part_a = diff["part_a"]
    assert isinstance(part_a, dict)
    assert part_a["status"] == "passed"
    assert part_a["asan_ubsan_clean"] is True
    assert isinstance(part_a["oracle_lines"], int) and part_a["oracle_lines"] >= 20

    part_b = diff["part_b"]
    assert isinstance(part_b, dict)
    assert part_b["status"] == "passed"
    assert part_b["defects_total"] == 20
    assert part_b["defects_reproduced"] == 20

    live_defects = diff["live_defects"]
    assert isinstance(live_defects, list) and len(live_defects) == 20
    seen: dict[str, int] = {}
    for item in live_defects:
        assert isinstance(item, dict)
        assert item["reproduced_live"] is True
        did = item["id"]
        issue = item["github_issue"]
        assert isinstance(did, str) and isinstance(issue, int)
        seen[did] = issue
    assert seen == EXPECTED_DEFECT_ISSUES

    part_c = diff["part_c"]
    assert isinstance(part_c, dict)
    assert part_c["status"] == "passed"
    assert part_c["programs_total"] == 40
    assert part_c["programs_passed"] == 40
    assert part_c["unexplained_disagreements"] == 0

    part_d = diff["part_d"]
    assert isinstance(part_d, dict)
    assert part_d["status"] == "passed"
    assert part_d["programs_probed"] == 40
    assert part_d["programs_matched"] == 40

    part_e = diff["part_e"]
    assert isinstance(part_e, dict)
    assert part_e["status"] == "passed"
    assert part_e["oracle_passed"] == part_e["oracle_total"]
    assert part_e["negative_witnesses_total"] == 20
    assert part_e["negative_witnesses_passed"] == 20
    assert part_e["property_sweeps_total"] == 400
    assert part_e["property_sweeps_passed"] == 400
    assert part_e["mutants_total"] == 12
    assert part_e["mutants_caught"] == 12
    assert part_e["api_total"] == 75
    assert part_e["api_covered"] == 75
    assert part_e["api_uncovered"] == []


def test_dockerfile_track_b_layer_sharing() -> None:
    mine = (STAGE_DIR / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    ref = (REPO_ROOT / "wp-region-why3-verified" / "docker" / "Dockerfile.rocq").read_text(
        encoding="utf-8",
    )
    mine_pre = mine.split("LABEL ", 1)[0]
    ref_pre = ref.split("LABEL ", 1)[0]
    assert mine_pre == ref_pre


def test_zarith_shim_byte_identical_to_fval() -> None:
    mine = (ROCQ_DIR / "zarith_shim.ml").read_bytes()
    ref = (REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml").read_bytes()
    assert mine == ref


def test_compcert_bridge_imports_upstream_directly() -> None:
    bridge = (ROCQ_DIR / "FromPdgSlicingCompCertBridge.v").read_text(encoding="utf-8")
    assert "From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep." in bridge
    assert "From compcert.common Require Import AST Values Memory Events Globalenvs." in bridge
    assert "ClightBigstep.exec_stmt" in bridge
    assert "Mem.load_store_other" in bridge


def test_hygiene_lf_no_caches_no_emojis_relative_links() -> None:
    md_files = [
        STAGE_DIR / "README.md",
        STAGE_DIR / "TCB_AUDIT.md",
        REPO_ROOT / "docs" / "PLAN_FROM_PDG_SLICING_VERIFIED.md",
    ]
    for path in STAGE_DIR.rglob("*"):
        if not path.is_file() or "__pycache__" in path.parts or path.suffix == ".pyc":
            continue
        assert not path.name.endswith((".lia.cache", ".nia.cache", ".nra.cache")), f"solver cache found: {path}"
        assert not path.name.endswith((".vo", ".vos", ".vok", ".glob", ".cmi", ".cmx", ".cmxs")), (
            f"build artifact found: {path}"
        )
        raw = path.read_bytes()
        assert b"\r" not in raw, f"CR line ending in {path}"
        txt = raw.decode("utf-8")
        assert EMOJI_RE.search(txt) is None, f"emoji found in {path}"

    for md in md_files:
        assert md.is_file(), f"missing markdown doc: {md}"
        raw = md.read_bytes()
        assert b"\r" not in raw, f"CR line ending in {md}"
        txt = raw.decode("utf-8")
        assert EMOJI_RE.search(txt) is None, f"emoji found in {md}"
        for target in MD_LINK_RE.findall(txt):
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"non-relative markdown link {target!r} in {md}"
            rel_path = target.split("#", 1)[0]
            resolved = (md.parent / rel_path).resolve()
            assert resolved.exists(), f"broken markdown link {target!r} in {md}"
