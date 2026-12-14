"""Host QA tests for the standalone Non-Eva verified drop-in layer
(dropin-integration/non_eva_patch/): RTE, ACSL typing, CIL/CilTransform,
and WP/Qed/Why3.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path
from typing import Any

import pytest

DROPIN = Path(__file__).resolve().parents[1]
REPO = DROPIN.parent
NON_EVA = DROPIN / "non_eva_patch"
KERNEL = DROPIN / "kernel_patch"
ENGINE = DROPIN / "engine_patch"
REPORT = DROPIN / "reports" / "non_eva_dropin_report.json"
README = NON_EVA / "README.md"
TCB_AUDIT = NON_EVA / "TCB_AUDIT.md"

NON_EVA_CORES = {
    "rte": "rte_core_rocq",
    "acsl-typing": "acsl_typing_core_rocq",
    "cil": "cil_core_rocq",
    "cil-transform": "cil_transform_core_rocq",
    "wp-qed": "wp_qed_core_rocq",
    "wp-vc": "wp_vc_core_rocq",
    "wp-region-why3": "wp_region_why3_core_rocq",
}

EXPECTED_NON_EVA_ISSUES = [
    162,
    165,
    192,
    193,
    194,
    195,
    196,
    197,
    199,
    200,
    201,
    202,
    210,
    211,
    221,
    231,
    232,
    233,
    235,
    236,
    237,
    238,
    239,
    240,
    243,
    244,
    245,
    282,
    298,
]

EXPECTED_SUITES = {
    "plugins/rte/tests/basic",
    "plugins/rte/tests/manual",
    "plugins/wp/tests/wp_acsl",
    "plugins/wp/tests/wp_bytes",
    "plugins/wp/tests/wp_typed",
    "plugins/wp/tests/wp_tip",
    "plugins/wp/tests/wp_bts",
}

EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _report() -> dict[str, Any]:
    data: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))
    return data


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^diff --git a/(\S+) b/\S+$", text, flags=re.MULTILINE))


def _public_name(dune_path: Path) -> str:
    text = dune_path.read_text(encoding="utf-8")
    m = re.search(r"\(public_name\s+([^)\s]+)\)", text)
    assert m is not None, f"missing public_name in {dune_path}"
    return m.group(1)


def _allowlist(layer: str) -> dict[str, dict[str, str]]:
    """The allowlist of a layer's stack, generated from the ablation records (tools/ledger/attribution.py)."""
    root = Path(__file__).resolve().parents[2]
    sys.path.insert(0, str(root / "tools" / "ledger"))
    import attribution

    return attribution.allowlist(root, layer)


@pytest.mark.unit
def test_non_eva_patch_disjoint_and_library_distinct() -> None:
    ne_files = _patch_files(NON_EVA / "verified-non-eva.patch")
    k_files = _patch_files(KERNEL / "verified-kernel.patch")
    e_files = _patch_files(ENGINE / "verified-engine.patch")

    assert len(ne_files) == 23
    assert ne_files.isdisjoint(k_files), f"overlap with kernel_patch: {sorted(ne_files & k_files)}"
    assert ne_files.isdisjoint(e_files), f"overlap with engine_patch: {sorted(ne_files & e_files)}"
    assert "src/kernel/dune" not in ne_files
    assert "src/lib/dune" in ne_files

    ne_lib = _public_name(NON_EVA / "verified_non_eva_cores.dune")
    k_lib = _public_name(KERNEL / "verified_cores.dune")
    e_lib = _public_name(ENGINE / "verified_engine_cores.dune")
    assert ne_lib == "frama-c.verified_non_eva_cores"
    assert len({ne_lib, k_lib, e_lib}) == 3


@pytest.mark.unit
def test_non_eva_extracted_cores_not_vendored_and_shims_identical() -> None:
    names = {f"{m}.ml" for m in NON_EVA_CORES.values()} | {f"{m}.mli" for m in NON_EVA_CORES.values()}
    vendored = [str(p) for p in DROPIN.rglob("*") if p.is_file() and p.name in names]
    assert vendored == []

    ref_shim = (REPO / "fval-verified" / "rocq" / "zarith_shim.ml").read_bytes()
    for domain, mod in NON_EVA_CORES.items():
        ext = REPO / f"{domain}-verified" / "rocq" / "extracted"
        assert (ext / f"{mod}.ml").is_file(), f"missing {mod}.ml"
        assert (ext / f"{mod}.mli").is_file(), f"missing {mod}.mli"
        shim = REPO / f"{domain}-verified" / "rocq" / "zarith_shim.ml"
        assert shim.read_bytes() == ref_shim, f"zarith_shim mismatch in {domain}-verified"


@pytest.mark.unit
def test_non_eva_report_all_defects_fixed_and_zero_regressions() -> None:
    rep = _report()
    assert {"frama_c", "patch", "reproducers", "upstream_tests", "summary"} <= rep.keys()

    summ = rep["summary"]
    assert summ["total_cases"] == 36
    assert summ["defect_cases"] == 31
    assert summ["control_cases"] == 5
    assert summ["defect_issues_total"] == len(EXPECTED_NON_EVA_ISSUES)
    assert summ["defect_issues_fixed_count"] == len(EXPECTED_NON_EVA_ISSUES)
    assert summ["defect_issues_fixed"] == EXPECTED_NON_EVA_ISSUES
    assert summ["defect_unsound_verified"] == []
    assert summ["control_regressions"] == []

    for c in rep["reproducers"]:
        if c["role"] == "defect":
            assert c["native"]["sound"] is False, f"{c['id']} did not fail natively"
            assert c["verified"]["sound"] is True, f"{c['id']} failed on verified"
            assert c["verdict"] == "fixed", c["id"]
        else:
            assert c["native"]["sound"] is True, f"control {c['id']} failed natively"
            assert c["verified"]["sound"] is True, f"control {c['id']} regressed"


@pytest.mark.unit
def test_non_eva_upstream_ptests_and_classification() -> None:
    rep = _report()
    up = rep["upstream_tests"]
    suites = up["suites"]
    assert set(suites) == EXPECTED_SUITES
    assert up["unexpected_regressions"] == []
    assert rep["summary"]["unexpected_regressions"] == 0
    assert rep["summary"]["upstream_tests"] == sum(s["test_cases"] for s in suites.values())
    assert rep["summary"]["upstream_tests"] == 324
    assert rep["summary"]["upstream_tests_identical"] == 318
    assert rep["summary"]["upstream_tests_soundness_fix"] == 6
    assert rep["summary"]["upstream_tests_precision"] == 0

    differing = {f"{s}/{c}" for s, v in suites.items() for c in v["differing"]}
    assert differing <= set(_allowlist("non_eva_patch"))


@pytest.mark.unit
def test_non_eva_hygiene_and_readme_consistency() -> None:
    rep = _report()
    summ = rep["summary"]
    readme = README.read_text(encoding="utf-8")
    assert f"`{summ['defect_issues_fixed_count']}`" in readme
    assert f"`{summ['upstream_tests']}`" in readme
    assert f"`{summ['upstream_tests_identical']}`" in readme
    assert f"`{summ['upstream_tests_soundness_fix']}`" in readme

    for md in (README, TCB_AUDIT):
        raw = md.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {md.name}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {md.name}"
        assert all(ord(ch) < 0x2000 for ch in text), f"non-ASCII symbol in {md.name}"
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if target.startswith(("http://", "https://")):
                continue
            assert target.startswith(("./", "../")), f"{md.name}: {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md.name}: broken link {target}"
