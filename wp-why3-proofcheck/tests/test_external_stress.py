"""Unit tests for the license-clean external corpus stress-test harness."""

from __future__ import annotations

import json
import shutil
import sys
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from mlw_sync import CANONICAL_MLW_DIR, DEFAULT_MANIFEST_PATH  # noqa: E402
from smt_cert.external_stress import (  # noqa: E402
    ExternalStressConfig,
    classify_tier1_failure,
    discover_external_targets,
    run_external_stress,
)


def test_discover_autorocq_bench_layout_and_filters(tmp_path: Path) -> None:
    verker = tmp_path / "source_programs" / "verker"
    svcomp_a = tmp_path / "source_programs" / "svcomp" / "array_1-2"
    svcomp_b = tmp_path / "source_programs" / "svcomp" / "NetBSD_loop"
    verker.mkdir(parents=True)
    svcomp_a.mkdir(parents=True)
    svcomp_b.mkdir(parents=True)

    (verker / "match_string.c").write_text("int f(void) { return 0; }\n", encoding="utf-8")
    (verker / "match_string.pp.c").write_text("/* preprocessed duplicate */\n", encoding="utf-8")
    (verker / "bsearch.c").write_text("int g(void) { return 0; }\n", encoding="utf-8")
    (svcomp_a / "array_1-2_loop.c").write_text("int main(void) { return 0; }\n", encoding="utf-8")
    (svcomp_b / "NetBSD_loop_rte.c").write_text("int main(void) { return 0; }\n", encoding="utf-8")

    all_targets = discover_external_targets(tmp_path, subset="all")
    rels = [t.rel_path for t in all_targets]
    # .pp.c must be skipped
    assert "source_programs/verker/match_string.pp.c" not in rels
    assert rels == [
        "source_programs/verker/bsearch.c",
        "source_programs/verker/match_string.c",
        "source_programs/svcomp/NetBSD_loop/NetBSD_loop_rte.c",
        "source_programs/svcomp/array_1-2/array_1-2_loop.c",
    ]
    assert all_targets[0].include_dirs == (verker,)

    verker_only = discover_external_targets(tmp_path, subset="verker")
    assert [t.subset for t in verker_only] == ["verker", "verker"]

    svcomp_limited = discover_external_targets(tmp_path, subset="svcomp", limit=1)
    assert len(svcomp_limited) == 1
    assert svcomp_limited[0].subset == "svcomp"

    filtered = discover_external_targets(tmp_path, subset="all", name_filter="*array*")
    assert len(filtered) == 1
    assert filtered[0].abs_path.name == "array_1-2_loop.c"


def test_discover_flat_corpus_layout(tmp_path: Path) -> None:
    (tmp_path / "case1.c").write_text("int a(void) { return 1; }\n", encoding="utf-8")
    (tmp_path / "case2.c").write_text("int b(void) { return 2; }\n", encoding="utf-8")
    targets = discover_external_targets(tmp_path, subset="all")
    assert [t.subset for t in targets] == ["flat", "flat"]
    assert [t.rel_path for t in targets] == ["case1.c", "case2.c"]


def test_classify_tier1_failure_taxonomy() -> None:
    assert classify_tier1_failure({"ok": True}) == ("verified", "")
    assert classify_tier1_failure(
        {"ok": False, "stage": "translation", "error": "Unsupported SMT2 Prop operator `P_valid_str` in: (...)"}
    ) == ("translation_unsupported_operator", "P_valid_str")
    assert classify_tier1_failure(
        {"ok": False, "stage": "translation", "error": "Unknown SMT2 term atom: 'P_strlen'"}
    ) == ("translation_unsupported_operator", "P_strlen")
    assert classify_tier1_failure({"ok": False, "stage": "coqc", "error": "TIMEOUT after 10s"}) == (
        "coqc_timeout",
        "timeout",
    )
    assert classify_tier1_failure(
        {"ok": False, "stage": "coqc", "error": "Error: Attempt to save an incomplete proof"}
    ) == ("coqc_incomplete_proof", "incomplete_proof")
    assert (
        classify_tier1_failure(
            {"ok": False, "stage": "hygiene", "error": "hygiene_failed:['forbidden_rocq_construct:notation']"}
        )[0]
        == "hygiene_or_assumptions_failed"
    )


def test_external_stress_fails_closed_on_tampered_mlw(tmp_path: Path) -> None:
    corpus = tmp_path / "corpus"
    corpus.mkdir()
    (corpus / "ok.c").write_text("int f(int x) { return x; }\n", encoding="utf-8")

    tampered_mlw = tmp_path / "tampered_mlw"
    shutil.copytree(CANONICAL_MLW_DIR, tampered_mlw)
    cint_p = tampered_mlw / "cint.mlw"
    cint_p.write_text(
        cint_p.read_text(encoding="utf-8").replace("end\n", "  axiom bogus_ext_hole : false\nend\n", 1),
        encoding="utf-8",
    )

    report_out = tmp_path / "stress_report.json"
    cfg = ExternalStressConfig(
        corpus_dir=corpus,
        report_path=report_out,
        active_mlw_dir=tampered_mlw,
        manifest_path=DEFAULT_MANIFEST_PATH,
        rocq_root=PROJECT_ROOT / "rocq",
    )
    report = run_external_stress(cfg)
    assert report["status"] == "rejected_preflight"
    assert report["preflight_mlw_gate"]["ok"] is False
    assert report["summary"]["targets_processed"] == 0
    assert json.loads(report_out.read_text(encoding="utf-8"))["status"] == "rejected_preflight"
