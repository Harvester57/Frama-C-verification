"""Host QA tests for the wp_full_v8_patch additive Drop-In v8a layer
(wiring 44 remaining unwired live defects from WpQed_core, WpVc_core,
and WpRegionWhy3_core on top of the 46-core Frama-C 35.0~~dev stack, and
carrying upstream's own fix of issue 229).
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

import pytest

DROPIN = Path(__file__).resolve().parents[1]
REPO = DROPIN.parent
WP_V8 = DROPIN / "wp_full_v8_patch"
REPORT = WP_V8 / "wp_full_v8_dropin_report.json"

WP_V8_CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_wp_full_v8_patch.sh",
    "ptests_classification.json",
    "run_wp_full_v8_dropin.sh",
    "wp_full_v8_report.py",
)
WP_V8_SUBPATCHES = (
    "wp_qed_full",
    "wp_vc_full",
    "wp_region_memval",
    "alias_full",
)
ALLOWED_PREFIXES = (
    "src/lib/qed/",
    "plugins/wp/",
    "plugins/region/",
    "plugins/alias/",
)
ALLOWED_NON_EVA_ADDITIVE = {
    "plugins/wp/share/why3/frama_c_wp/cfloat.mlw",
    "plugins/wp/src/Cfloat.ml",
    "plugins/wp/src/cfgWP.ml",
}
ALLOWED_V4_ADDITIVE = {
    "src/lib/qed/dune",
    "plugins/wp/src/Cfloat.ml",
    "plugins/wp/src/cfgCalculus.ml",
    "plugins/wp/src/cfgInfos.ml",
}
REUSED_EXTRACTED_CORES = (
    ("WpQed_core", "wp-qed-verified/rocq/extracted/wp_qed_core_rocq"),
    ("WpVc_core", "wp-vc-verified/rocq/extracted/wp_vc_core_rocq"),
    ("WpRegionWhy3_core", "wp-region-why3-verified/rocq/extracted/wp_region_why3_core_rocq"),
)
EXPECTED_UNIQUE_ISSUES = sorted(
    [
        154,
        155,
        156,
        157,
        158,
        159,
        160,
        161,
        163,
        *range(166, 180),
        219,
        220,
        227,
        228,
        229,
        230,
        234,
        *range(283, 298),
    ]
)
EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^diff --git a/(\S+) b/\S+$", text, flags=re.MULTILINE))


@pytest.mark.unit
def test_wp_v8_subpatch_disjointness_boundaries_and_core_routing() -> None:
    files_by_sub = {s: _patch_files(WP_V8 / "patches" / f"{s}.patch") for s in WP_V8_SUBPATCHES}

    # Pairwise disjoint across all 4 sub-patches
    for i, s1 in enumerate(WP_V8_SUBPATCHES):
        assert files_by_sub[s1], f"empty sub-patch: {s1}"
        for s2 in WP_V8_SUBPATCHES[i + 1 :]:
            assert not (files_by_sub[s1] & files_by_sub[s2]), f"overlap between {s1} and {s2}"

    # Strictly under allowed WP/Qed/Region/Alias roots only
    all_v8 = set().union(*files_by_sub.values())
    assert all(f.startswith(ALLOWED_PREFIXES) for f in all_v8), sorted(
        f for f in all_v8 if not f.startswith(ALLOWED_PREFIXES)
    )
    assert not any(f.startswith(("src/kernel/", "plugins/eva/", "share/libc/")) for f in all_v8)
    assert "src/lib/dune" not in all_v8

    # Zero overlap with unrelated layers; only explicitly allowed additive overlap with non_eva_patch & v4_patch
    kernel_files = _patch_files(DROPIN / "kernel_patch" / "verified-kernel.patch")
    engine_files = _patch_files(DROPIN / "engine_patch" / "verified-engine.patch")
    non_eva_files = _patch_files(DROPIN / "non_eva_patch" / "verified-non-eva.patch")
    v4_files = set().union(*(_patch_files(p) for p in sorted((DROPIN / "v4_patch" / "patches").glob("*.patch"))))
    v5_files = set().union(*(_patch_files(p) for p in sorted((DROPIN / "v5_patch" / "patches").glob("*.patch"))))
    hpt_files = set().union(
        *(_patch_files(p) for p in sorted((DROPIN / "hptmap_kernel_patch" / "patches").glob("*.patch")))
    )
    v6_files = set().union(*(_patch_files(p) for p in sorted((DROPIN / "v6_patch" / "patches").glob("*.patch"))))
    eva_ext_files = set().union(
        *(_patch_files(p) for p in sorted((DROPIN / "eva_ext_patch" / "patches").glob("*.patch")))
    )
    eva_v7_files = set().union(
        *(_patch_files(p) for p in sorted((DROPIN / "eva_core_v7_patch" / "patches").glob("*.patch")))
    )

    assert not (all_v8 & kernel_files)
    assert not (all_v8 & engine_files)
    assert not (all_v8 & v5_files)
    assert not (all_v8 & hpt_files)
    assert not (all_v8 & v6_files)
    assert not (all_v8 & eva_ext_files)
    assert not (all_v8 & eva_v7_files)
    assert (all_v8 & non_eva_files) <= ALLOWED_NON_EVA_ADDITIVE
    assert (all_v8 & v4_files) <= ALLOWED_V4_ADDITIVE

    # Genuine live-data Rocq routing check in every sub-patch (no fake wiring)
    expected_modules = {
        "wp_qed_full": ("Wp_qed_core_rocq",),
        "wp_vc_full": ("Wp_vc_core_rocq",),
        "wp_region_memval": ("Wp_region_why3_core_rocq",),
        "alias_full": ("Wp_region_why3_core_rocq",),
    }
    for sub, mods in expected_modules.items():
        patch_text = (WP_V8 / "patches" / f"{sub}.patch").read_text(encoding="utf-8")
        for mod in mods:
            assert mod in patch_text, f"{sub}.patch missing {mod} routing"
        added_lines = "\n".join(
            line[1:] for line in patch_text.splitlines() if line.startswith("+") and not line.startswith("+++")
        )
        assert not re.search(r"val\s+[a-z0-9_]+\s*:\s*unit\s*->\s*bool\b", added_lines), (
            f"{sub}.patch declares a unit -> bool constant probe"
        )
        assert not re.search(r"\bignore\s*\([^)]*(?:_rocq|\bW\.|\bWV\.|\bWR\.)", added_lines), (
            f"{sub}.patch ignores a Rocq helper return value"
        )
        for m in re.finditer(r"\bthen\s+(\S+)\s+else\s+(\S+)", added_lines):
            assert m.group(1) != m.group(2), f"{sub}.patch has dead-coded branch: {m.group(0)}"
        for m in re.finditer(r"None\s*->\s*([^\n|]+)\|\s*Some\s+_\s*->\s*([^\n|]+)", added_lines):
            assert m.group(1).strip() != m.group(2).strip(), f"{sub}.patch has dead-coded match: {m.group(0)}"

    # Zero vendored extracted OCaml files inside dropin-integration/wp_full_v8_patch
    vendored = list(WP_V8.rglob("*_core_rocq.ml*"))
    assert not vendored, f"unexpected vendored extracted files: {vendored}"


@pytest.mark.unit
def test_wp_v8_reused_extracted_cores_hygiene() -> None:
    for cname, stem in REUSED_EXTRACTED_CORES:
        ml = REPO / f"{stem}.ml"
        mli = REPO / f"{stem}.mli"
        assert ml.is_file(), ml
        assert mli.is_file(), mli
        for path in (ml, mli):
            text = path.read_text(encoding="utf-8")
            assert "Obj.magic" not in text, f"{cname}: Obj.magic in {path}"
            assert "assert false" not in text, f"{cname}: assert false in {path}"
            assert " == " not in text, f"{cname}: physical equality in {path}"
            assert not re.search(r"\bref\b|:=", text), f"{cname}: mutable ref in {path}"


@pytest.mark.unit
def test_wp_v8_report_completeness_and_readme_consistency() -> None:
    assert REPORT.is_file(), f"missing report: {REPORT}"
    rep: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))

    assert rep["passed"] is True
    assert rep["composition"]["passed"] is True
    assert rep["composition"]["subpatch_count"] == len(WP_V8_SUBPATCHES)

    nat = rep["native_replay"]
    pat = rep["patched_replay"]
    assert nat["total_cases"] == 45
    assert nat["reproduced"] == 45
    assert nat["controls_passed"] == 45
    assert nat["all_passed"] is True
    assert pat["total_cases"] == 45
    assert pat["fixed"] == 45
    assert pat["controls_passed"] == 45
    assert pat["crashes"] == 0
    assert pat["all_passed"] is True

    per_core = rep["per_core"]
    # Issue 229 is fixed by upstream's own change to TacOverflow.ml, which calls no extracted code.
    assert set(per_core) == {"WpQed_core", "WpVc_core", "WpRegionWhy3_core", "upstream_fix"}
    assert per_core["WpQed_core"] == {"total": 23, "fixed": 23, "controls_ok": 23}
    assert per_core["WpVc_core"] == {"total": 6, "fixed": 6, "controls_ok": 6}
    assert per_core["upstream_fix"] == {"total": 1, "fixed": 1, "controls_ok": 1}
    assert rep["issues_fixed_by_upstream_code"] == [229]
    assert rep["v8a_defects_wired"] == sum(v["total"] for k, v in per_core.items() if k != "upstream_fix")
    assert [c["core"] for c in rep["cases"] if c["issue"] == 229] == ["upstream_fix"]
    assert per_core["WpRegionWhy3_core"] == {"total": 15, "fixed": 15, "controls_ok": 15}

    issues_in_report = sorted({c["issue"] for c in rep["cases"]})
    assert issues_in_report == EXPECTED_UNIQUE_ISSUES

    ne = rep["non_eva_wp_nonregression"]
    assert ne["total"] == 9
    assert ne["passed"] == 9
    assert ne["failures"] == []
    assert ne["all_passed"] is True

    v4 = rep["v4_wpbackend_nonregression"]
    assert v4["total"] == 33
    assert v4["passed"] == 33
    assert v4["failures"] == []
    assert v4["all_passed"] is True

    pt = rep["ptests"]
    assert pt["total"] > 0
    assert pt["unexpected"] == []
    assert pt["identical"] + len(pt["soundness_fixes"]) + len(pt["precision_diffs"]) == pt["total"]

    readme = (WP_V8 / "README.md").read_text(encoding="utf-8")
    assert "45/45" in readme
    assert "23/23" in readme
    assert "6/6" in readme
    assert "1/1" in readme
    assert "15/15" in readme
    assert "9/9" in readme
    assert "33/33" in readme
    assert str(pt["total"]) in readme
    assert str(pt["identical"]) in readme


@pytest.mark.unit
def test_wp_v8_files_hygiene_lf_ascii_and_explicit_links() -> None:
    paths = [
        *(WP_V8 / f for f in WP_V8_CORE_FILES),
        *(WP_V8 / "patches" / f"{s}.patch" for s in WP_V8_SUBPATCHES),
        REPORT,
        Path(__file__),
    ]
    for path in paths:
        assert path.is_file(), path
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {path}"

    md_files = [WP_V8 / "README.md", WP_V8 / "TCB_AUDIT.md"]
    for md in md_files:
        text = md.read_text(encoding="utf-8")
        assert all(ord(ch) < 0x2000 for ch in text), f"non-ASCII symbol in {md}"
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if target.startswith(("http://", "https://")):
                continue
            assert target.startswith(("./", "../")), f"{md}: link {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md}: broken link {target}"


@pytest.mark.unit
def test_wp_v8_cfloat_mlw_guards_issue_441() -> None:
    patch_text = (WP_V8 / "patches" / "wp_qed_full.patch").read_text(encoding="utf-8")
    assert "+  lemma real_0_is_zero_f32: forall f:f32. is_finite_f32 f -> 0.0 = of_f32 f -> F32.is_zero f" in patch_text
    assert "+  lemma real_0_is_zero_f64: forall f:f64. is_finite_f64 f -> 0.0 = of_f64 f -> F64.is_zero f" in patch_text
