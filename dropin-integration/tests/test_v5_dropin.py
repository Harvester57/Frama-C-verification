"""Host QA tests for the Unified Drop-In v5 layer (Eacsl_core, EacslExt_core,
SpecializedPlugins_core).
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any

import pytest

DROPIN = Path(__file__).resolve().parents[1]
REPO = DROPIN.parent
V5 = DROPIN / "v5_patch"
REPORT = DROPIN / "reports" / "v5_dropin_report.json"

V5_CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_v5_patch.sh",
    "ptests_classification.json",
    "run_v5_dropin.sh",
    "v5_report.py",
    "verified_v5_cores.dune",
)
V5_NOTES = (
    "notes/eacsl_tcb.md",
    "notes/eacsl_ext_tcb.md",
    "notes/specialized_aorai_inst_imp_tcb.md",
    "notes/specialized_analysis_tcb.md",
)
V5_SUBPATCHES = (
    "lib_reexport",
    "eacsl_ocaml",
    "eacsl_runtime",
    "specialized_aorai_inst_imp",
    "specialized_analysis",
)
V5_CHECKERS = (
    "reproducers/eacsl/check_eacsl.py",
    "reproducers/eacsl_ext/check_eacsl_ext.py",
    "reproducers/specialized_aorai_inst_imp/check_specialized_aorai_inst_imp.py",
    "reproducers/specialized_analysis/check_specialized_analysis.py",
)
EXPECTED_V5_ISSUES = [
    *range(182, 192),
    *range(254, 282),
    *range(342, 378),
]
EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^diff --git a/(\S+) b/\S+$", text, flags=re.MULTILINE))


def _public_names(dune_path: Path) -> set[str]:
    text = dune_path.read_text(encoding="utf-8")
    return set(re.findall(r"\(public_name\s+([^)\s]+)\)", text))


@pytest.mark.unit
def test_v5_subpatch_disjointness_boundaries_and_core_routing() -> None:
    files_by_sub = {s: _patch_files(V5 / "patches" / f"{s}.patch") for s in V5_SUBPATCHES}

    # Pairwise disjoint among v5 sub-patches
    for i, s1 in enumerate(V5_SUBPATCHES):
        for s2 in V5_SUBPATCHES[i + 1 :]:
            assert not (files_by_sub[s1] & files_by_sub[s2]), f"overlap between {s1} and {s2}"

    # Strict upstream boundary checks
    assert files_by_sub["lib_reexport"] == {"src/lib/dune"}
    assert files_by_sub["eacsl_ocaml"] and all(f.startswith("plugins/e-acsl/src/") for f in files_by_sub["eacsl_ocaml"])
    assert files_by_sub["eacsl_runtime"] and all(
        f.startswith("plugins/e-acsl/share/e-acsl/") for f in files_by_sub["eacsl_runtime"]
    )
    assert files_by_sub["specialized_aorai_inst_imp"] and all(
        f.startswith(("plugins/aorai/src/", "plugins/instantiate/src/", "plugins/acsl-importer/src/"))
        for f in files_by_sub["specialized_aorai_inst_imp"]
    )
    assert files_by_sub["specialized_analysis"] and all(
        f.startswith(
            (
                "plugins/inout/src/",
                "plugins/callgraph/src/",
                "plugins/loop_analysis/src/",
                "plugins/nonterm/src/",
                "plugins/volatile/src/",
                "plugins/security_slicing/src/",
                "plugins/constant_propagation/src/",
            )
        )
        for f in files_by_sub["specialized_analysis"]
    )

    # Zero file overlap with earlier drop-in layers outside sequentially layered src/lib/dune
    earlier = (
        _patch_files(DROPIN / "kernel_patch" / "verified-kernel.patch")
        | _patch_files(DROPIN / "engine_patch" / "verified-engine.patch")
        | _patch_files(DROPIN / "non_eva_patch" / "verified-non-eva.patch")
        | set().union(*(_patch_files(p) for p in sorted((DROPIN / "v4_patch" / "patches").glob("*.patch"))))
    )
    v5_all = set().union(*files_by_sub.values())
    assert (v5_all & earlier) == {"src/lib/dune"}

    # Distinct OCaml library public names across all layers
    libs = [
        _public_names(DROPIN / "kernel_patch" / "verified_cores.dune"),
        _public_names(DROPIN / "non_eva_patch" / "verified_non_eva_cores.dune"),
        _public_names(DROPIN / "v4_patch" / "verified_v4_cores.dune"),
        _public_names(V5 / "verified_v5_cores.dune"),
    ]
    all_libs = [name for group in libs for name in group]
    assert len(all_libs) == len(set(all_libs))
    assert "frama-c.verified_v5_cores" in all_libs

    # Genuine Rocq core routing check in every OCaml sub-patch
    eacsl_text = (V5 / "patches" / "eacsl_ocaml.patch").read_text(encoding="utf-8")
    assert "Eacsl_core_rocq" in eacsl_text
    assert "Eacsl_ext_core_rocq" in eacsl_text
    assert "Specialized_plugins_core_rocq" in (V5 / "patches" / "specialized_aorai_inst_imp.patch").read_text(
        encoding="utf-8"
    )
    assert "Specialized_plugins_core_rocq" in (V5 / "patches" / "specialized_analysis.patch").read_text(
        encoding="utf-8"
    )


@pytest.mark.unit
def test_v5_extracted_cores_and_shim_integrity() -> None:
    extracted_files = (
        REPO / "eacsl-verified" / "rocq" / "extracted" / "eacsl_core_rocq.ml",
        REPO / "eacsl-verified" / "rocq" / "extracted" / "eacsl_core_rocq.mli",
        REPO / "eacsl-ext-verified" / "rocq" / "extracted" / "eacsl_ext_core_rocq.ml",
        REPO / "eacsl-ext-verified" / "rocq" / "extracted" / "eacsl_ext_core_rocq.mli",
        REPO / "specialized-plugins-verified" / "rocq" / "extracted" / "specialized_plugins_core_rocq.ml",
        REPO / "specialized-plugins-verified" / "rocq" / "extracted" / "specialized_plugins_core_rocq.mli",
    )
    for path in extracted_files:
        assert path.is_file(), path
        text = path.read_text(encoding="utf-8")
        assert "Obj.magic" not in text, path
        assert "assert false" not in text, path
        assert " == " not in text, path
        assert "Float_shim" not in text, f"{path} unexpectedly references Float_shim"

    # Byte-identical zarith_shim.ml across fval-verified and all 3 v5 stages
    shims = (
        REPO / "fval-verified" / "rocq" / "zarith_shim.ml",
        REPO / "eacsl-verified" / "rocq" / "zarith_shim.ml",
        REPO / "eacsl-ext-verified" / "rocq" / "zarith_shim.ml",
        REPO / "specialized-plugins-verified" / "rocq" / "zarith_shim.ml",
    )
    digests = {hashlib.sha256(p.read_bytes()).hexdigest() for p in shims}
    assert len(digests) == 1, f"zarith_shim.ml mismatch across stages: {digests}"


@pytest.mark.unit
def test_v5_report_completeness_and_readme_consistency() -> None:
    assert REPORT.is_file(), f"missing report: {REPORT}"
    rep: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))
    summary = rep["summary"]

    assert rep["composition"]["passed"] is True
    assert summary["unified_cores_total"] == 28
    assert summary["v5_issues_total"] == 74
    assert summary["v5_issues_fixed_count"] == 74
    assert summary["v5_issues_fixed"] == EXPECTED_V5_ISSUES
    assert summary["v5_defect_unsound_patched"] == 0
    assert summary["v5_defect_crashes_patched"] == 0
    assert summary["v5_defect_timeouts_patched"] == 0
    assert summary["v5_control_regressions"] == 0
    assert summary["v4_compatibility_passed"] is True
    assert summary["unexpected_regressions"] == 0
    assert summary["upstream_tests"] > 0
    assert (
        summary["upstream_tests_identical"]
        + summary["upstream_tests_soundness_fix"]
        + summary["upstream_tests_precision"]
        == summary["upstream_tests"]
    )

    by_sub = summary["v5_by_subsystem"]
    assert set(by_sub) == {"eacsl", "eacsl_ext", "specialized_aorai_inst_imp", "specialized_analysis"}
    for sub, stats in by_sub.items():
        assert stats["defects"] > 0, sub
        assert stats["defects_native_unsound"] == stats["defects"], sub
        assert stats["defects_patched_sound"] == stats["defects"], sub
        assert stats["controls"] > 0, sub
        assert stats["controls_native_sound"] == stats["controls"], sub
        assert stats["controls_patched_sound"] == stats["controls"], sub
        assert stats["crashes_patched"] == 0, sub
        assert stats["timeouts_patched"] == 0, sub

    # README / report numerical consistency
    readme = (V5 / "README.md").read_text(encoding="utf-8")
    assert "74/74" in readme
    assert "28-core" in readme
    assert str(summary["v5_cases"]) in readme
    assert str(summary["upstream_tests"]) in readme
    assert str(summary["upstream_tests_identical"]) in readme


@pytest.mark.unit
def test_v5_files_hygiene_lf_ascii_and_explicit_links() -> None:
    paths = [
        *(V5 / f for f in V5_CORE_FILES),
        *(V5 / n for n in V5_NOTES),
        *(V5 / "patches" / f"{s}.patch" for s in V5_SUBPATCHES),
        *(V5 / c for c in V5_CHECKERS),
        REPORT,
        Path(__file__),
    ]
    for path in paths:
        assert path.is_file(), path
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {path}"

    md_files = [V5 / "README.md", V5 / "TCB_AUDIT.md", *(V5 / n for n in V5_NOTES)]
    for md in md_files:
        text = md.read_text(encoding="utf-8")
        assert all(ord(ch) < 0x2000 for ch in text), f"non-ASCII symbol in {md}"
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if target.startswith(("http://", "https://")):
                continue
            assert target.startswith(("./", "../")), f"{md}: link {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md}: broken link {target}"
