"""Host QA test suite for the pinned evdenis/verker WP + RTE + E-ACSL + isolated Eva benchmark track."""

from __future__ import annotations

import importlib.util
import json
import pathlib
import re
import sys
from types import ModuleType
from typing import Any

import pytest

BENCH_DIR = pathlib.Path(__file__).resolve().parent.parent
MANIFEST_PATH = BENCH_DIR / "verker_manifest.json"
DOCKERFILE_PATH = BENCH_DIR / "Dockerfile.verker"
REPORT_PATH = BENCH_DIR / "reports" / "verker_bench_report.json"
DOC_PATH = BENCH_DIR / "VERKER_BENCHMARK.md"

EMOJI_RE = re.compile("[\U0001f300-\U0001f9ff\U0001fa00-\U0001faff\u2600-\u27bf\ufe0f]+")
MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")


def _load_module(name: str, path: pathlib.Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


analyze_verker = _load_module("realworld_analyze_verker_bench", BENCH_DIR / "analyze_verker_bench.py")
analyze_bench = _load_module("realworld_analyze_bench", BENCH_DIR / "analyze_bench.py")


def _load_json(path: pathlib.Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))  # type: ignore[no-any-return]


@pytest.mark.unit
def test_verker_manifest_and_dockerfile_pinning() -> None:
    manifest = _load_json(MANIFEST_PATH)
    assert manifest["schema_version"] == "1.0"
    assert manifest["docker_image"] == "framac-verker-corpus:local"
    src = manifest["source"]
    assert src["url"] == "https://github.com/evdenis/verker"
    assert src["commit"] == "8d2757738390fd5ab66b6d39335cc71466bb9d16"
    assert src["license"] == "GPL-3.0"
    assert src["vendored_in_repo"] is False
    assert len(src["archive_sha256"]) == 64

    dockerfile = DOCKERFILE_PATH.read_text(encoding="utf-8")
    assert src["commit"] in dockerfile
    assert src["archive_sha256"] in dockerfile
    assert "sha256sum -c" in dockerfile

    proved = manifest["proved_functions"]
    hard = manifest["wp_hard_fixtures"]
    assert len(proved) == 35
    assert len(hard) == 4
    assert {h["id"] for h in hard} == {"strscpy", "memchr_inv", "bsearch", "ctype"}

    axiom_bearing = [p["id"] for p in proved if p["uses_unproved_axioms"]]
    assert set(axiom_bearing) == {"_parse_integer_fixup_radix", "hex2bin", "skip_spaces", "strcasecmp", "strim"}

    # Zero GPL VerKer source files vendored anywhere under realworld-benchmark/
    assert list(BENCH_DIR.rglob("*kernel_definitions.h")) == []


@pytest.mark.unit
def test_wp_unsound_scanner_detects_all_patterns() -> None:
    clean_log = "[wp] Proved goals: 12 / 12\n  Qed: 8\n  Alt-Ergo 2.6.4: 4\n"
    assert analyze_verker.scan_wp_unsound_diagnostics(clean_log) == []
    assert analyze_bench.scan_wp_unsound_diagnostics(clean_log) == []

    bad_lines = [
        "[wp] Warning: Option might be unsound",
        "[wp] Warning: Feature not yet supported (skipped)",
        "[wp] Warning: Missing RTE guards",
        "[kernel:annot:missing-spec] Warning: missing spec",
        "[wp] Warning: assigns interpreted as reads nothing",
        "[wp] Warning: using unguarded behavior assigns",
        "[wp] Warning: using complete behaviors assigns",
        "[wp] Warning: Memory model hypotheses for function 'foo'",
    ]
    bad_log = "\n".join(bad_lines) + "\n"
    hits_v = analyze_verker.scan_wp_unsound_diagnostics(bad_log)
    hits_b = analyze_bench.scan_wp_unsound_diagnostics(bad_log)
    assert len(hits_v) == len(bad_lines)
    assert hits_v == hits_b


@pytest.mark.unit
def test_smoke_result_parser_fail_closed(tmp_path: pathlib.Path) -> None:
    ok_json = tmp_path / "ok.json"
    ok_json.write_text(
        json.dumps([{"goal": "g1", "smoke": True, "passed": True, "verdict": "timeout", "proved": 1}]),
        encoding="utf-8",
    )
    ok_res = analyze_verker.parse_smoke_results(ok_json, "[wp] Smoke Tests: 1 / 1\n")
    assert ok_res["status"] == "passed"
    assert ok_res["smoke_goals_total"] == 1
    assert ok_res["smoke_goals_failed"] == 0

    fail_json = tmp_path / "fail.json"
    fail_json.write_text(
        json.dumps([{"goal": "g_bad", "smoke": True, "passed": False, "verdict": "valid", "failed": 1}]),
        encoding="utf-8",
    )
    fail_res = analyze_verker.parse_smoke_results(fail_json, "[wp] Warning: Failed smoke-test\n")
    assert fail_res["status"] == "failed"
    assert fail_res["smoke_goals_failed"] == 1
    assert fail_res["failed_goals"] == ["g_bad"]


@pytest.mark.unit
def test_verker_bench_report_schema_and_hygiene() -> None:
    assert REPORT_PATH.is_file(), f"Missing committed report {REPORT_PATH}"
    report = _load_json(REPORT_PATH)
    assert report["schema_version"] == "1.0"
    assert report["metadata"]["source"]["commit"] == "8d2757738390fd5ab66b6d39335cc71466bb9d16"

    summary = report["summary"]
    assert summary["proved_targets_total"] == 35
    assert summary["axiom_free_targets"] == 30
    assert summary["axiom_bearing_targets"] == 5
    assert summary["wp_hard_fixtures_total"] == 4
    assert summary["dummy_main_passed"] == 35
    assert summary["eva_isolated_targets"] == 20
    assert len(report["wp_rte_proved"]) == 35
    assert len(report["wp_hard_fixtures"]) == 4
    assert len(report["eacsl_and_eva_isolated"]) == 35

    # Authored file hygiene: LF line endings, zero emojis, explicit relative Markdown links
    for p in (
        MANIFEST_PATH,
        DOCKERFILE_PATH,
        BENCH_DIR / "analyze_verker_bench.py",
        BENCH_DIR / "run_verker_bench.sh",
        DOC_PATH,
        pathlib.Path(__file__),
    ):
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF detected in {p.name}"
        text = raw.decode("utf-8")
        assert EMOJI_RE.search(text) is None, f"Emoji detected in {p.name}"

    doc_text = DOC_PATH.read_text(encoding="utf-8")
    for target in MD_LINK_RE.findall(doc_text):
        if target.startswith(("http://", "https://", "#", "mailto:")):
            continue
        assert target.startswith(("./", "../")), f"Non-explicit relative link '{target}' in {DOC_PATH.name}"
        resolved = (DOC_PATH.parent / target.split("#", 1)[0]).resolve()
        assert resolved.exists(), f"Broken relative link '{target}' in {DOC_PATH.name}"
