"""Host tests of the verified-engine drop-in (dropin-integration/engine_patch/).

They check the committed engine_dropin_report.json (produced offline by
run_engine_dropin.sh), the patch hygiene (exact touched upstream files, the
verified core copied from taint-verified, no forbidden constructs in the
extracted code) and the consistency of the report with the expectations.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

import pytest

DROPIN = Path(__file__).resolve().parents[1]
ROOT = DROPIN.parent
ENGINE = DROPIN / "engine_patch"
REPORT = DROPIN / "reports" / "engine_dropin_report.json"
EXPECT = ENGINE / "reproducers" / "expect.json"
TRACK1_CASES = DROPIN / "reproducers" / "taint" / "cases.json"
TAINT_ROCQ = ROOT / "taint-verified" / "rocq"
PLUGIN_ML = DROPIN / "eva_plugins" / "verified_taint" / "verified_taint.ml"
ALL_TAINT_ISSUES = [33, 34, 43, 44, 45, 46, 47, 48]

PATCHED_FILES = (
    "plugins/eva/src/domains/taint_domain.ml",
    "plugins/eva/src/dune",
    "plugins/eva/src/engine/mem_exec.ml",
    "plugins/eva/src/partitioning/partition.ml",
    "plugins/eva/src/partitioning/partition.mli",
    "plugins/eva/src/partitioning/trace_partitioning.ml",
    "plugins/eva/src/utils/engine_taint_hooks.ml",
    "plugins/eva/src/utils/engine_taint_hooks.mli",
)
NEW_FILES = ("plugins/eva/src/utils/engine_taint_hooks.ml", "plugins/eva/src/utils/engine_taint_hooks.mli")
CORE_OPS_USED = ("api_memexec_extend_bases", "api_partitions_must_merge")
ENGINE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_engine_patch.sh",
    "build_overlay_plugin.sh",
    "engine_report.py",
    "run_engine_dropin.sh",
    "verified-engine.patch",
    "verified-taint-overlay.patch",
    "verified_engine_cores.dune",
    "reproducers/expect.json",
)


def _report() -> dict[str, Any]:
    data: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))
    return data


def _patch() -> str:
    return (ENGINE / "verified-engine.patch").read_text(encoding="utf-8")


def _strip_ocaml_comments(text: str) -> str:
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth, i = depth + 1, i + 2
        elif text.startswith("*)", i) and depth:
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


@pytest.mark.unit
def test_engine_patch_files_exist_lf_ascii_links() -> None:
    for rel in ENGINE_FILES:
        path = ENGINE / rel
        assert path.is_file(), rel
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {rel}"
    for path in [*ENGINE.glob("*.md"), *(ENGINE / "reproducers").glob("*.c")]:
        text = path.read_text(encoding="utf-8")
        assert all(ord(ch) < 0x2000 for ch in text), f"non-text symbol in {path.name}"
    for md in ENGINE.glob("*.md"):
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", md.read_text(encoding="utf-8")):
            if target.startswith("http"):
                continue
            assert target.startswith(("./", "../")), f"{md.name}: link {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md.name}: broken link {target}"


@pytest.mark.unit
def test_patch_touches_only_expected_files() -> None:
    touched = re.findall(r"^diff --git a/(\S+) b/\S+$", _patch(), flags=re.MULTILINE)
    assert tuple(sorted(touched)) == tuple(sorted(PATCHED_FILES))
    for new in NEW_FILES:
        assert re.search(rf"^diff --git a/{re.escape(new)} b/{re.escape(new)}\nnew file mode", _patch(), re.M)


@pytest.mark.unit
def test_patch_calls_the_verified_core_and_no_kernel_overlap() -> None:
    patch = _patch()
    for op in CORE_OPS_USED:
        assert f"Core.{op}" in patch
    assert "frama-c.verified_engine_cores" in patch
    kernel = (DROPIN / "kernel_patch" / "verified-kernel.patch").read_text(encoding="utf-8")
    kernel_files = set(re.findall(r"^diff --git a/(\S+) ", kernel, flags=re.MULTILINE))
    assert kernel_files.isdisjoint(PATCHED_FILES)
    dune = (ENGINE / "verified_engine_cores.dune").read_text(encoding="utf-8")
    assert "(public_name frama-c.verified_engine_cores)" in dune
    assert "verified_cores)" not in dune


@pytest.mark.unit
def test_apply_script_copies_core_read_only() -> None:
    script = (ENGINE / "apply_engine_patch.sh").read_text(encoding="utf-8")
    for name in ("extracted/taint_core_rocq.ml", "extracted/taint_core_rocq.mli", "zarith_shim.ml"):
        assert f"taint-verified/rocq/{name}" in script
    assert "git apply --check" in script
    assert "src/verified_engine_cores" in script


@pytest.mark.unit
def test_extracted_core_hygiene_and_hooks_exported() -> None:
    ml = _strip_ocaml_comments((TAINT_ROCQ / "extracted" / "taint_core_rocq.ml").read_text(encoding="utf-8"))
    mli = (TAINT_ROCQ / "extracted" / "taint_core_rocq.mli").read_text(encoding="utf-8")
    for forbidden in ("Obj.magic", "assert false", "==", "mutable ", ":="):
        assert forbidden not in ml, forbidden
    for op in CORE_OPS_USED:
        assert re.search(rf"^val {op} :", mli, flags=re.MULTILINE), op
    rocq = json.loads((TAINT_ROCQ / "rocq_report.json").read_text(encoding="utf-8"))
    assert rocq["admitted_count"] == 0
    assert rocq["zero_custom_axioms"] is True
    assert rocq["theorems_by_file"]["TaintEngineHooks.v"] >= 13


@pytest.mark.unit
def test_report_issue_34_and_48_flip_and_controls_hold() -> None:
    rep = _report()
    rows = {r["id"]: r for r in rep["taint_replay"]["cases"]}
    assert rep["taint_replay"]["failures"] == []
    for cid in ("34-memexec-acsl", "48-slevel-one-sided"):
        assert rows[cid]["native"] == "Valid", cid
        assert rows[cid]["patched"] == "Unknown", cid
        assert rows[cid]["verdict"] == "fixed", cid
    controls = (
        "34-memexec-acsl-first-call",
        "34-memexec-acsl-no-memexec",
        "34-memexec-acsl-control",
        "48-slevel-one-sided-y",
        "48-slevel-one-sided-no-slevel",
    )
    for cid in controls:
        assert rows[cid]["native"] == rows[cid]["patched"], cid
    assert rows["34-memexec-acsl-control"]["patched"] == "Valid"
    assert rep["summary"]["patched_unsound_defect_cases"] == []
    assert rep["summary"]["controls_changed"] == []


@pytest.mark.unit
def test_report_consistent_with_expectations() -> None:
    rep = _report()
    expect = json.loads(EXPECT.read_text(encoding="utf-8"))
    track1 = json.loads(TRACK1_CASES.read_text(encoding="utf-8"))
    rows = {r["id"]: r for r in rep["taint_replay"]["cases"]}
    assert set(rows) == {c["id"] for c in track1["cases"]} | {c["id"] for c in expect["engine_cases"]}
    for c in expect["engine_cases"]:
        r = rows[c["id"]]
        assert (r["native"], r["patched"]) == (c["expect"]["native"], c["expect"]["patched"]), c["id"]
    for c in track1["cases"]:
        if c["id"] not in expect["track1_flipped"]:
            assert rows[c["id"]]["native"] == rows[c["id"]]["patched"], c["id"]
    assert rep["summary"]["cases"] == len(rows)
    assert rep["summary"]["cases_meeting_expectation"] == len(rows)


@pytest.mark.unit
def test_report_upstream_suites_and_corpus() -> None:
    rep = _report()
    up = rep["upstream_eva_tests"]
    assert set(up["suites"]) >= {"plugins/eva/tests/secure_flow", "plugins/eva/tests/value"}
    assert up["unexpected_regressions"] == []
    assert rep["summary"]["unexpected_regressions"] == 0
    classified = {c["test"] for cat in up["categories"].values() for c in cat}
    differing = {f"{s}/{t}" for s, v in up["suites"].items() for t in v["differing"]}
    assert classified == differing
    assert rep["summary"]["upstream_tests"] == sum(v["test_cases"] for v in up["suites"].values())
    corpus = rep["corpus"]["by_config"]
    assert set(corpus) == {"cvalue", "taint"}
    for cfg in corpus.values():
        assert cfg["programs"] == 20
        assert cfg["soundness_misses_patched"] == 0
    assert rep["summary"]["corpus_soundness_misses_patched"] == 0
    assert all(p["patched"]["exit"] == 0 for p in rep["corpus"]["programs"])


@pytest.mark.unit
def test_report_patch_stat_matches_patch() -> None:
    rep = _report()
    stat = "\n".join(rep["patch"]["stat"])
    for f in PATCHED_FILES:
        assert f.split("/")[-1] in stat, f
    assert rep["frama_c"]["native_version"].startswith("35.0")


@pytest.mark.unit
def test_engine_exports_probe_registry_for_plugins() -> None:
    patch = _patch()
    assert "val register_assume_probe" in patch
    assert "val record_logic_written" in patch
    assert "Engine_taint_hooks.register_assume_probe key" in patch
    assert "Engine_taint_hooks.assume_probes ()" in patch
    assert "Taint_domain." not in patch.split("partitioning/trace_partitioning.ml", 1)[1]


@pytest.mark.unit
def test_overlay_only_adds_hook_calls_to_read_only_plugin() -> None:
    overlay = (ENGINE / "verified-taint-overlay.patch").read_text(encoding="utf-8")
    assert re.findall(r"^\+\+\+ (\S+)", overlay, flags=re.MULTILINE) == ["b/verified_taint.ml"]
    body = [line for line in overlay.splitlines() if not line.startswith(("---", "+++", "@@"))]
    assert not [line for line in body if line.startswith("-")], "the overlay must only add lines"
    added = "\n".join(line[1:] for line in body if line.startswith("+"))
    assert "Eva__Engine_taint_hooks.record_logic_written" in added
    assert "Eva__Engine_taint_hooks.register_assume_probe Domain.key" in added
    plugin = PLUGIN_ML.read_text(encoding="utf-8")
    for line in body:
        if line.startswith(" ") and line.strip():
            assert line[1:] in plugin, f"overlay context not in verified_taint.ml: {line!r}"
    script = (ENGINE / "build_overlay_plugin.sh").read_text(encoding="utf-8")
    assert "git apply --check" in script and "cp -r" in script


@pytest.mark.unit
def test_report_verified_taint_overlay_sound_on_all_issues() -> None:
    rep = _report()
    plugin = rep["verified_taint_plugin"]
    assert plugin["failures"] == []
    assert plugin["defect_cases_unsound_with_overlay"] == []
    assert plugin["issues_sound_with_overlay"] == ALL_TAINT_ISSUES
    rows = {r["id"]: r for r in plugin["cases"]}
    for cid in ("34-memexec-acsl", "48-slevel-one-sided"):
        assert rows[cid]["native_engine"] == "Valid", cid
        assert rows[cid]["patched_engine_plain"] == "Valid", cid
        assert rows[cid]["patched_engine_overlay"] == "Unknown", cid
    track1 = json.loads(TRACK1_CASES.read_text(encoding="utf-8"))
    for c in track1["cases"]:
        if c["role"] == "control":
            assert rows[c["id"]]["patched_engine_overlay"] == c["expect"]["verified"][0]["status"][0], c["id"]
    assert rep["summary"]["verified_taint_overlay_issues_sound"] == ALL_TAINT_ISSUES
    assert rep["summary"]["verified_taint_overlay_cases_meeting_expectation"] == len(rows)
