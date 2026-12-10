"""Host QA tests for the wp_gap_v9_patch additive Drop-In v9a layer
(wiring Stage 49 WpGap_core into Frama-C WP as frama-c.verified_wp_gap_cores
for all 9 live WP defects #422-#429 + #288 Typed on top of the 46-core stack).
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
WP_V9 = DROPIN / "wp_gap_v9_patch"
EVA_V9 = DROPIN / "eva_gap_v9_patch"
REPORT = WP_V9 / "wp_gap_v9_dropin_report.json"

WP_V9_CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_wp_gap_v9_patch.sh",
    "ptests_classification.json",
    "run_wp_gap_v9_dropin.sh",
    "verified_wp_gap_cores.dune",
    "wp_gap_v9_report.py",
)
WP_V9_SUBPATCHES = (
    "wp_gap_dune",
    "wp_gap_memory",
    "wp_gap_logic",
    "wp_gap_import_driver",
)
ALLOWED_NON_EVA_ADDITIVE = {"plugins/wp/src/dune"}
ALLOWED_V4_ADDITIVE = {"plugins/wp/src/dune"}
ALLOWED_WP_V8_ADDITIVE = {
    "plugins/wp/src/Factory.ml",
    "plugins/wp/src/MemVar.ml",
}
EXPECTED_ISSUES = sorted([288, 422, 423, 424, 425, 426, 427, 428, 429])
EXPECTED_ROCQ_SYMBOLS = {
    "wp_gap_memory": (
        "api_caveat_main_sep",
        "wg_refusage_param_fixed",
        "refusage_fixed",
        "tu_global_addrof",
        "place_of_access",
    ),
    "wp_gap_logic": (
        "api_ptr_subset",
        "api_ptr_comparable",
        "api_bitrange_land_leq_cond",
        "wprte_missing_fixed",
    ),
    "wp_gap_import_driver": (
        "rec_ddata_entries_fixed",
        "driver_kind_fixed",
    ),
}
EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^diff --git a/(\S+) b/\S+$", text, flags=re.MULTILINE))


def _public_names(dune_path: Path) -> set[str]:
    text = dune_path.read_text(encoding="utf-8")
    return set(re.findall(r"\(public_name\s+([^)\s]+)\)", text))


@pytest.mark.unit
def test_wp_gap_v9_disjointness_boundaries_and_live_routing() -> None:
    files_by_sub = {s: _patch_files(WP_V9 / "patches" / f"{s}.patch") for s in WP_V9_SUBPATCHES}

    # Pairwise disjoint across all 4 sub-patches
    for i, s1 in enumerate(WP_V9_SUBPATCHES):
        assert files_by_sub[s1], f"empty sub-patch: {s1}"
        for s2 in WP_V9_SUBPATCHES[i + 1 :]:
            assert not (files_by_sub[s1] & files_by_sub[s2]), f"overlap between {s1} and {s2}"

    # Strictly under plugins/wp/src/ only (zero overlap with eva_gap_v9_patch)
    all_v9a = set().union(*files_by_sub.values())
    assert all(f.startswith("plugins/wp/src/") for f in all_v9a), sorted(all_v9a)
    assert "src/lib/dune" not in all_v9a

    # Zero overlap with unrelated layers and eva_gap_v9_patch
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
    wp_v8_files = set().union(
        *(_patch_files(p) for p in sorted((DROPIN / "wp_full_v8_patch" / "patches").glob("*.patch")))
    )
    cil_v8_files = set().union(
        *(_patch_files(p) for p in sorted((DROPIN / "cil_acsl_full_v8_patch" / "patches").glob("*.patch")))
    )
    eva_v9_files = set().union(*(_patch_files(p) for p in sorted((EVA_V9 / "patches").glob("*.patch"))))

    assert not (all_v9a & kernel_files)
    assert not (all_v9a & engine_files)
    assert not (all_v9a & v5_files)
    assert not (all_v9a & hpt_files)
    assert not (all_v9a & v6_files)
    assert not (all_v9a & eva_ext_files)
    assert not (all_v9a & eva_v7_files)
    assert not (all_v9a & cil_v8_files)
    assert not (all_v9a & eva_v9_files)
    assert (all_v9a & non_eva_files) <= ALLOWED_NON_EVA_ADDITIVE
    assert (all_v9a & v4_files) <= ALLOWED_V4_ADDITIVE
    assert (all_v9a & wp_v8_files) <= ALLOWED_WP_V8_ADDITIVE

    # Distinct public library names across all 10 verified core libraries
    dune_paths = [
        DROPIN / "kernel_patch" / "verified_cores.dune",
        DROPIN / "non_eva_patch" / "verified_non_eva_cores.dune",
        DROPIN / "v4_patch" / "verified_v4_cores.dune",
        DROPIN / "v5_patch" / "verified_v5_cores.dune",
        DROPIN / "hptmap_kernel_patch" / "verified_hptmap_core.dune",
        DROPIN / "v6_patch" / "verified_v6_cores.dune",
        DROPIN / "eva_ext_patch" / "verified_eva_ext_cores.dune",
        DROPIN / "eva_core_v7_patch" / "verified_eva_v7_cores.dune",
        WP_V9 / "verified_wp_gap_cores.dune",
        EVA_V9 / "verified_eva_gap_cores.dune",
    ]
    all_libs = [name for dp in dune_paths if dp.is_file() for name in _public_names(dp)]
    assert len(all_libs) == len(set(all_libs))
    assert "frama-c.verified_wp_gap_cores" in all_libs

    # Live-data Rocq symbol routing and anti-fake-wiring checks
    for sub, syms in EXPECTED_ROCQ_SYMBOLS.items():
        patch_text = (WP_V9 / "patches" / f"{sub}.patch").read_text(encoding="utf-8")
        assert "Wp_gap_core_rocq" in patch_text, f"{sub}.patch missing Wp_gap_core_rocq"
        assert "api_refusage_288_is_heap" not in patch_text, f"{sub}.patch uses constant api_refusage_288_is_heap"
        added_lines = "\n".join(
            line[1:] for line in patch_text.splitlines() if line.startswith("+") and not line.startswith("+++")
        )
        for sym in syms:
            assert sym in added_lines, f"{sub}.patch missing live symbol {sym}"
        assert not re.search(r"val\s+[a-z0-9_]+\s*:\s*unit\s*->\s*bool\b", added_lines), (
            f"{sub}.patch declares a unit -> bool constant probe"
        )
        assert not re.search(r"\bignore\s*\([^)]*(?:_rocq|WG\.)", added_lines), (
            f"{sub}.patch ignores a Rocq helper return value"
        )
        for m in re.finditer(r"\bthen\s+(\S+)\s+else\s+(\S+)", added_lines):
            assert m.group(1) != m.group(2), f"{sub}.patch has dead-coded branch: {m.group(0)}"

    # Zero vendored extracted OCaml files inside dropin-integration/wp_gap_v9_patch
    vendored = list(WP_V9.rglob("*_core_rocq.ml*"))
    assert not vendored, f"unexpected vendored extracted files: {vendored}"


@pytest.mark.unit
def test_wp_gap_v9_extracted_core_and_shim_hygiene() -> None:
    stem = REPO / "wp-gap-verified" / "rocq" / "extracted" / "wp_gap_core_rocq"
    ml = stem.with_suffix(".ml")
    mli = stem.with_suffix(".mli")
    assert ml.is_file(), ml
    assert mli.is_file(), mli
    for path in (ml, mli):
        text = path.read_text(encoding="utf-8")
        assert "Obj.magic" not in text, path
        assert "assert false" not in text, path
        assert " == " not in text, path
        assert not re.search(r"\bref\b|:=", text), path
        assert "Float_shim" not in text, path

    z_ref = REPO / "fval-verified" / "rocq" / "zarith_shim.ml"
    z_wg = REPO / "wp-gap-verified" / "rocq" / "zarith_shim.ml"
    assert hashlib.sha256(z_ref.read_bytes()).hexdigest() == hashlib.sha256(z_wg.read_bytes()).hexdigest()


@pytest.mark.unit
def test_wp_gap_v9_report_completeness_and_readme_consistency() -> None:
    assert REPORT.is_file(), f"missing report: {REPORT}"
    rep: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))

    assert rep["passed"] is True
    assert rep["core"] == "WpGap_core"
    assert rep["library"] == "frama-c.verified_wp_gap_cores"
    assert rep["composition"]["passed"] is True
    assert rep["composition"]["subpatch_count"] == len(WP_V9_SUBPATCHES)

    nat = rep["native_replay"]
    pat = rep["patched_replay"]
    assert nat["total_cases"] == 9
    assert nat["reproduced"] == 9
    assert nat["controls_passed"] == 9
    assert nat["all_passed"] is True
    assert pat["total_cases"] == 9
    assert pat["fixed"] == 9
    assert pat["controls_passed"] == 9
    assert pat["crashes"] == 0
    assert pat["all_passed"] is True

    issues_in_report = sorted({c["issue"] for c in rep["cases"]})
    assert issues_in_report == EXPECTED_ISSUES

    v8 = rep["wp_full_v8_nonregression"]
    assert v8["total"] == 45
    assert v8["fixed"] == 45
    assert v8["controls_passed"] == 45
    assert v8["crashes"] == 0
    assert v8["all_passed"] is True

    ne = rep["non_eva_wp_nonregression"]
    assert ne["total"] == 9
    assert ne["passed"] == 9
    assert ne["failures"] == []
    assert ne["all_passed"] is True

    pt = rep["ptests"]
    assert pt["total"] > 0
    assert pt["unexpected"] == []
    assert pt["identical"] + len(pt["soundness_fixes"]) + len(pt["precision_diffs"]) == pt["total"]

    readme = (WP_V9 / "README.md").read_text(encoding="utf-8")
    assert "9/9" in readme
    assert "45/45" in readme
    assert str(pt["total"]) in readme
    assert str(pt["identical"]) in readme


@pytest.mark.unit
def test_wp_gap_v9_files_hygiene_lf_ascii_and_explicit_links() -> None:
    paths = [
        *(WP_V9 / f for f in WP_V9_CORE_FILES),
        *(WP_V9 / "patches" / f"{s}.patch" for s in WP_V9_SUBPATCHES),
        REPORT,
        Path(__file__),
    ]
    for path in paths:
        assert path.is_file(), path
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {path}"

    md_files = [WP_V9 / "README.md", WP_V9 / "TCB_AUDIT.md"]
    for md in md_files:
        text = md.read_text(encoding="utf-8")
        assert all(ord(ch) < 0x2000 for ch in text), f"non-ASCII symbol in {md}"
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if target.startswith(("http://", "https://")):
                continue
            assert target.startswith(("./", "../")), f"{md}: link {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md}: broken link {target}"
